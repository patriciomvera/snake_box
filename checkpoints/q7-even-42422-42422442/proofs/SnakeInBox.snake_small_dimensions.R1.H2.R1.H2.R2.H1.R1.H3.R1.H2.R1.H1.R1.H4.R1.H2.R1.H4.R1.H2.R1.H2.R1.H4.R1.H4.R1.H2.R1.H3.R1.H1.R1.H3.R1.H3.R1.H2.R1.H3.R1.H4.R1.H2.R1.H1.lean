import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s38867 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440975) (lf 1044949475510583358) (lf 90117)) (node (lf 10551960965571011592206) (lf 98962489376796) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744817) (lf 1004399485067329574) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 738678309751390228) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110510650499207) (lf 878307490117713936) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167038635) (lf 7600923344060025405484) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 130856045183086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 101166479573034) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892706439) (lf 954870336271843392) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176731336846) (lf 1144030862041153620) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5436465229) (lf 8707601867903835865096) (lf 5436465229) (lf 5436465229)) (node (lf 2056315) (lf 7010555471708161441828) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190675) (lf 711652306021744664) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416614552) (lf 1004392886789505044) (lf 12416614552) (lf 12416614552)) (node (lf 2023623) (lf 1153011673955860492) (lf 2023623) (lf 2023623)) (node (lf 3522833) (lf 127555698245674) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1071986469256413292) (lf 1335435)) (node (lf 106113677910169) (lf 927851479636181020) (lf 106113677910169) (lf 106113677910169)) (node (lf 46734412161093) (lf 1004399485335765034) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 9002749779680795328532) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 107212987154460) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 7600923348458071916596) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1071979320820219984) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1098975076840013872) (lf 15906480301) (lf 15906480301))) (node (node (lf 10035389090457605734408) (lf 116554675683395) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105564995944592) (lf 1004407179635572744) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436416017) (lf 936849886690279432) (lf 5436416017) (lf 5436416017)) (node (lf 17248985309) (lf 1071957877390688292) (lf 17248985309) (lf 17248985309))) (node (node (lf 253975) (lf 7822194189957278826520) (lf 253975) (lf 253975)) (node (lf 1126004372998078634) (lf 140751649538068) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368537) (lf 1044931879968833548) (lf 14564368537) (lf 14564368537)) (node (lf 3408159) (lf 7010564485504485965872) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 7084360459103108497438) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1004400585250062384) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1153025968144105492) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017453136196747268) (lf 6442737692) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304007577765) (lf 7822320309438543102010) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 720652915320127496) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449747505) (lf 17181376672) (lf 7449747505) (lf 7449747505))) (node (node (lf 114910844559501) (lf 927820693310242832) (lf 114910844559501) (lf 114910844559501)) (node (lf 3557187621) (lf 1004392886252634124) (lf 3557187621) (lf 3557187621)) (node (lf 1728659) (lf 6493893502061884063756) (lf 1728659) (lf 1728659)) (node (lf 141304358953199) (lf 8781713118765142343716) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88520954929289) (lf 7822338305145354944536) (lf 88520954929289) (lf 88520954929289)) (node (lf 1423172670513905708) (lf 122609506451536) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1810587) (lf 8707745985290935238668) (lf 1810587) (lf 1810587)) (node (lf 3162419) (lf 1044949474571059248) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 126455045701766) (lf 7822338308443889827870) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614661) (lf 950363986925699122) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 1098968479770247204) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789811215) (lf 1144021519279570988) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583345) (lf 927847082797678656) (lf 16040583345) (lf 16040583345)) (node (lf 61028331806735) (lf 747685508200841224) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852564565) (lf 1071986464424575084) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403094675) (lf 7600896307069098344464) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 140752454778892) (lf 134702591025317) (lf 134702591025317)) (node (lf 729159) (lf 801728703997820940) (lf 729159) (lf 729159)) (node (lf 3293443) (lf 1044939578295173158) (lf 3293443) (lf 3293443))) (node (node (lf 7969822186296669536392) (lf 1144001175226662940) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117051) (lf 116010826104868) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820701) (lf 792721504877281294) (lf 6241820701) (lf 6241820701)) (node (lf 3522881) (lf 1153025970157371442) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 1153051259730493502) (lf 155659)) (node (lf 86441664369572064459407374) (lf 918836583665713180) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197695649) (lf 950363986120392742) (lf 141300197695649) (lf 141300197695649)) (node (lf 942187) (lf 801728704534691860) (lf 942187) (lf 942187))) (node (node (lf 110511187370117) (lf 107212584484888) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 127557510348862) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 127554758639658) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 107215269396544) (lf 9346855575561) (lf 9346855575561)) (node (lf 401453) (lf 122606285029384) (lf 401453) (lf 401453)) (node (lf 44535523123217) (lf 1044926382142177288) (lf 44535523123217) (lf 44535523123217)) (node (lf 2089211) (lf 8707655926492527198244) (lf 2089211) (lf 2089211))) (node (node (lf 117108257235077) (lf 864774695634042904) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228341811) (lf 1004399483859370004) (lf 4228341811) (lf 4228341811)) (node (lf 1777753) (lf 828755799320117260) (lf 1777753) (lf 1777753)) (node (lf 3293461) (lf 8707718980185845383210) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521290481808) (lf 927853678659469340) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111747322053) (lf 950367284923760682) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1153014973027663892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 107214463729692) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 900818887963639860) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 129757943062636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735119) (lf 936846589766008882) (lf 8523735119) (lf 8523735119))) (node (node (lf 114908697059469) (lf 684626310076760080) (lf 114908697059469) (lf 114908697059469)) (node (lf 7718002739) (lf 936823495659749384) (lf 7718002739) (lf 7718002739)) (node (lf 114912858284177) (lf 140749837500424) (lf 114912858284177) (lf 114912858284177)) (node (lf 140754267570412) (lf 8707718976887310499876) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10671546515) (lf 7822230218754297856024) (lf 10671546515) (lf 10671546515)) (node (lf 9224227823600260169882) (lf 116009618112550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 1044932979480477708) (lf 1007709) (lf 1007709)) (node (lf 3522847) (lf 855785096081817648) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (node (lf 6778298373) (lf 7600896314765679738910) (lf 6778298373) (lf 6778298373)) (node (lf 13893181639) (lf 950367285326413872) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 1153052356423565332) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835723) (lf 139648916504604) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693907620) (lf 918836585008037946) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301325) (lf 1044912088490803208) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317522141232) (lf 936856485370658884) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 114910844690577) (lf 6862900443329807499280) (lf 114910844690577) (lf 114910844690577)) (node (lf 64324987412501) (lf 1004399483322499084) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 1152999579327774732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445881521099734106334) (lf 7010528451209908797478) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101715631349909) (lf 954846690329395224) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592315) (lf 129757338665068) (lf 4362592315) (lf 4362592315)) (node (lf 1728715) (lf 9002947933666353479692) (lf 1728715) (lf 1728715)) (node (lf 3359031) (lf 1071984266475061296) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 3288637449) (lf 9371900839435329765406) (lf 3288637449) (lf 3288637449)) (node (lf 128106595147913) (lf 1062965522482430002) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 801732003874881574) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113809185431691) (lf 98966986031156) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040419495) (lf 1144019866924875840) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929432590) (lf 101165808287752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662517) (lf 828753601907441700) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 7527136352371890192400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 950349690858405902) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12617996333166321254422) (lf 127554087387148) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 3547567) (lf 1071984265803972646) (lf 3547567) (lf 3547567))) (node (node (lf 2080612379) (lf 900814488306286620) (lf 2080612379) (lf 2080612379)) (node (lf 12819325087) (lf 950367284521107492) (lf 12819325087) (lf 12819325087)) (node (lf 1810637) (lf 936836692953399310) (lf 1810637) (lf 1810637)) (node (lf 3260741) (lf 936853188446388286) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1153035866970128452) (lf 1204357)) (node (lf 105014166282391) (lf 1144016568389681180) (lf 105014166282391) (lf 105014166282391)) (node (lf 1153027620231119008) (lf 127557510152230) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 1062937482922655764) (lf 1990885) (lf 1990885))) (node (node (lf 900799099506311300) (lf 878307490654584856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416811) (lf 1144008871808598060) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 950373883738456132) (lf 15772262603) (lf 15772262603)) (node (lf 7315693645) (lf 801737501433020464) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361898505) (lf 109964249792584) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 1004393985495842824) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 828759097586614280) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114816755) (lf 7674647265562168016932) (lf 17114816755) (lf 17114816755))) (node (node (lf 954846693886673028) (lf 83569326391320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 950363984912433172) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 1044928581433901068) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 1044949474168406058) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (node (lf 105563922038928) (lf 954876376337989660) (lf 105563922038928) (lf 105563922038928)) (node (lf 117111478853765) (lf 127558315491370) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 828760197903564820) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 107215269134364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 9371900851529957670964) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939107644646129676) (lf 17181769951) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943823) (lf 140749435043890) (lf 16040943823) (lf 16040943823))) (node (node (lf 97317584773263) (lf 9371630615761105649680) (lf 97317584773263) (lf 97317584773263)) (node (lf 133602810945683) (lf 1062965519663857672) (lf 133602810945683) (lf 133602810945683)) (node (lf 941365585509941392) (lf 8707800026287440527368) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753864851676) (lf 8707745998485074772004) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10330573011789929414664) (lf 7822257240352062128152) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3959857197) (lf 116010289201200) (lf 3959857197) (lf 3959857197)) (node (lf 1007691) (lf 1062950676525318156) (lf 1007691) (lf 1007691)) (node (lf 3309861) (lf 1071957878195994672) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3309941) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 7379562407478526738462) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893165191) (lf 127558315540528) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 792723705108496420) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 89620801650718) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879669927) (lf 1144016568389992506) (lf 11879669927) (lf 11879669927)) (node (lf 130305886822541) (lf 6493893499862860808200) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679219) (lf 1062963872007028816) (lf 7852679219) (lf 7852679219))) (node (node (lf 7674638256168252850316) (lf 7084324422609508073488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987297813) (lf 950367282910494732) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 7674512144379207122956) (lf 134704738771093) (lf 134704738771093)) (node (lf 9408965512754617893054) (lf 1044931881713664038) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119309428007061) (lf 810734797835190300) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523358271) (lf 17181696160) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 1099005861823414284) (lf 1663131) (lf 1663131)) (node (lf 3178813) (lf 1153051258790969392) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380184383522) (lf 7822230229749414133804) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 119310502109321) (lf 122608298688574) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 936839992696242214) (lf 1925227) (lf 1925227))) (node (node (lf 10671497359) (lf 918841538850160698) (lf 10671497359) (lf 10671497359)) (node (lf 12819161231) (lf 954873078608461896) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297862) (lf 1062937482117349384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1103514964915290292) (lf 6567806592340562624548) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004497941) (lf 7527172381168909221904) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228276263) (lf 950357387439915022) (lf 4228276263) (lf 4228276263)) (node (lf 2023641) (lf 6272631652368769122316) (lf 2023641) (lf 2023641)) (node (lf 3260685) (lf 7674638261661448142890) (lf 3260685) (lf 3260685))) (node (node (lf 10671579275) (lf 94564442800156) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287689374) (lf 127558315442212) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 778271) (lf 7674638246268285353998) (lf 778271) (lf 778271)) (node (lf 3424585) (lf 1071971072872398928) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 140753059315792) (lf 1204359)) (node (lf 8191210140627843104910) (lf 954868679756480540) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 1098994318696153126) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 6567779561946705330196) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 89620398997528) (lf 1006739467) (lf 1006739467)) (node (lf 3020251149) (lf 7822257255745224917044) (lf 3020251149) (lf 3020251149)) (node (lf 8634004080183119200394) (lf 127557510496336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726061) (lf 936845490254381104) (lf 15906726061) (lf 15906726061))) (node (node (lf 44533509398541) (lf 1144026468625399884) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460909) (lf 950357387037261832) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395921) (lf 8707655911099364409352) (lf 53331750395921) (lf 53331750395921)) (node (lf 17249034485) (lf 1153019372147982372) (lf 17249034485) (lf 17249034485))) (node (node (lf 954862087250813060) (lf 7084261376612771282968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138001528610987) (lf 127558315311124) (lf 138001528610987) (lf 138001528610987)) (node (lf 729161) (lf 828759097855049740) (lf 729161) (lf 729161)) (node (lf 3391773) (lf 140753059004458) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 1144030862041055260) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 1098994318964588586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1153019371074240532) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 112163272884252) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 7822284280641524072506) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1099009165123027054) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718415) (lf 15570763936) (lf 17114718415) (lf 17114718415))) (node (node (lf 97316510998665) (lf 837748699420655632) (lf 97316510998665) (lf 97316510998665)) (node (lf 1089970077883973778) (lf 950340894631034892) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 696403) (lf 1062977064535949320) (lf 696403) (lf 696403)) (node (lf 1720444884026638398) (lf 1062977066414997540) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1261056275853246472) (lf 7600923333064909127704) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4362510365) (lf 14966784160) (lf 4362510365) (lf 4362510365)) (node (lf 1827037) (lf 8707718963693170966540) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 7674728336952530599984) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 1026919682161262724) (lf 864777996316704798) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 1099000916437008432) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 936838893184614436) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401546) (lf 878304193461829676) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819243175) (lf 7600977398250670227520) (lf 12819243175) (lf 12819243175)) (node (lf 8707800064226900869260) (lf 720657313366704136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846315699) (lf 129757942644844) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 7084360451406527102992) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1062965519932293132) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 738678309214519308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3187075) (lf 127555698212902) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007049) (lf 918821190502694940) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216705567) (lf 1004396186398179364) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 1153052355886694412) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 140749837844530) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899086345) (lf 89619861569552) (lf 4899086345) (lf 4899086345)) (node (lf 12550774955) (lf 7822257251347178405932) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035209) (lf 15570985144) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1098969579281874982) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955787) (lf 1144021520219095098) (lf 113810124955787) (lf 113810124955787)) (node (lf 855780697633505422) (lf 9371900864724097204300) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092016033906830) (lf 6493992579054663139336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 25233883224) (lf 1044928583044513828) (lf 25233883224) (lf 25233883224))) (node (node (lf 83417800140907063963435012) (lf 918813495263854608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1396149972701069334) (lf 140752454795278) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1728663) (lf 7010501415318493364236) (lf 1728663) (lf 1728663)) (node (lf 3375377) (lf 1153018273038991402) (lf 3375377) (lf 3375377))) (node (node (lf 837756402512576650) (lf 900818886352863260) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691389105) (lf 1099000915631702052) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 140749837549582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440973) (lf 130857454469230) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 1153035866567475262) (lf 155653)) (node (lf 10551960982613777399830) (lf 1144013269854748700) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744801) (lf 950357389050527782) (lf 141300197744801) (lf 141300197744801)) (node (lf 876645) (lf 747685509006147604) (lf 876645) (lf 876645))) (node (node (lf 110511187370119) (lf 900827137522073616) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550758539) (lf 7822284272944942678060) (lf 12550758539) (lf 12550758539)) (node (lf 8560262138234951729288) (lf 130856850489454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 855777398426681386) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892837519) (lf 105559559241763) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176328683662) (lf 950336496316022792) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523155985) (lf 1153011673687425032) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523833459) (lf 7231916400593078714404) (lf 8523833459) (lf 8523833459))) (node (node (lf 117108257235091) (lf 774702701744455704) (lf 117108257235091) (lf 117108257235091)) (node (lf 12886417560) (lf 950350790772703252) (lf 12886417560) (lf 12886417560)) (node (lf 1630359) (lf 1044926382410612748) (lf 1630359) (lf 1630359)) (node (lf 3178773) (lf 1062950678538584106) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3408225) (lf 140753327947884) (lf 1597579)) (node (lf 106113677910161) (lf 954873077803057180) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681079912863791333380) (lf 950357389318963242) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1153011674492731412) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 94568939094044) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 7822284277342989189172) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 1098994321514725456) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 140749300826160) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 116561319559252) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 950367282642059272) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 127555697967112) (lf 6510223377) (lf 6510223377)) (node (lf 17248919773) (lf 1098979475154960420) (lf 17248919773) (lf 17248919773))) (node (node (lf 10268893331) (lf 774702705234247704) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 140752454844436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 8707655913298387664908) (lf 14564270233) (lf 14564270233)) (node (lf 3440927) (lf 1044932981896396848) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 7822230222052832739358) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 116010826203184) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 1153035863748902932) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017453136398098436) (lf 10939531292) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577741) (lf 900822186498523194) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 6493884492663606050824) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315529777) (lf 936853186835775550) (lf 7315529777) (lf 7315529777))) (node (node (lf 97317584773257) (lf 954842291477118992) (lf 97317584773257) (lf 97317584773257)) (node (lf 3557187605) (lf 950352989259120652) (lf 3557187605) (lf 3557187605)) (node (lf 1744981) (lf 7010402336126691033100) (lf 1744981) (lf 1744981)) (node (lf 141304358953151) (lf 9003074047650059616292) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 101715631349911) (lf 918817893310365720) (lf 101715631349911) (lf 101715631349911)) (node (lf 1423172670513905692) (lf 15570985120) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1827019) (lf 1153029266142167052) (lf 1827019) (lf 1827019)) (node (lf 3227955) (lf 8707800048277673082928) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 3288653861) (lf 918821191845249054) (lf 3288653861) (lf 3288653861)) (node (lf 128106595147973) (lf 950367285460631602) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 140748495519780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961376916589078724614) (lf 837768497676632116) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040468623) (lf 9371873836529263165504) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929465414) (lf 765699906710355976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852433461) (lf 1099008062188847212) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 837748701971038224) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 950340894765252622) (lf 134702591025301) (lf 134702591025301)) (node (lf 729111) (lf 101165808320524) (lf 729111) (lf 729111)) (node (lf 3318163) (lf 1044942876830105638) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 810742494416699420) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575583) (lf 122607895871524) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 801728704132038670) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1044949474705276978) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 9003083069142965534782) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 927843783054671900) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197630113) (lf 1004407181648838694) (lf 141300197630113) (lf 141300197630113)) (node (lf 106994141370981130044981282) (lf 101165808386068) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 878296495538143256) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 918828888426643500) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 127558315655230) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1062942981286101034) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854093) (lf 1144021520621748288) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 950349690455752712) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223439) (lf 1153012773199069192) (lf 6510223439) (lf 6510223439)) (node (lf 2056435) (lf 9002803831672416895012) (lf 2056435) (lf 2056435))) (node (node (lf 117110136316053) (lf 900803493189877784) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228341803) (lf 950357387842568212) (lf 4228341803) (lf 4228341803)) (node (lf 6510288981) (lf 7010528436916257636364) (lf 6510288981) (lf 6510288981)) (node (lf 3326229) (lf 1153025969620500522) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 105563922088088) (lf 954875276826345500) (lf 105563922088088) (lf 105563922088088)) (node (lf 125907840344261) (lf 950373881993625642) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 828759098391920660) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 102265520603164) (lf 13624270987) (lf 13624270987)) (node (lf 3020201997) (lf 918833286473154612) (lf 3020201997) (lf 3020201997)) (node (lf 100344237589254090412032012) (lf 130857453862995) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538450182222) (lf 127555295510578) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 88520417992841) (lf 6862873421732043227152) (lf 88520417992841) (lf 88520417992841)) (node (lf 92487031319405306755432466) (lf 1004417075240370184) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912724066449) (lf 7674701293364533772296) (lf 114912724066449) (lf 114912724066449)) (node (lf 140754267570396) (lf 1153025969217847332) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 10671546503) (lf 810731502253277208) (lf 10671546503) (lf 10671546503)) (node (lf 4362559541) (lf 122606687879206) (lf 4362559541) (lf 4362559541)) (node (lf 761883) (lf 8707664920497642422284) (lf 761883) (lf 761883)) (node (lf 3178789) (lf 936849889374634032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 7822257243650597011486) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 1004410480854859824) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 1153055654958497812) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743109) (lf 139651063988252) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 927843784262795322) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323533) (lf 8707493781512778776584) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317387923504) (lf 127556503470148) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 6493974569610265067656) (lf 7084261372214724771856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3557072917) (lf 950357387305697292) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632852) (lf 720657313635139596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445881521099733975230) (lf 1044928583178731558) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119307817394325) (lf 9371900836136794882072) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356244511) (lf 130856044986478) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 1153035863212032012) (lf 2056403) (lf 2056403)) (node (lf 3424567) (lf 1099005864239333424) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 162730942431240) (lf 1144001175227203614) (lf 162730942431240) (lf 162730942431240)) (node (lf 128107132035269) (lf 1071972721737187378) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 101166211137574) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365063) (lf 107214464090164) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819193999) (lf 7600977402648716738632) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300615) (lf 855771899257929736) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443547861) (lf 1044926384021225508) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 7600923328666862616592) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 950350790370050062) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777875) (lf 1062937482385784844) (lf 1777875) (lf 1777875)) (node (lf 3227913) (lf 140753058971686) (lf 3227913) (lf 3227913))) (node (node (lf 3959660571) (lf 918828887084204060) (lf 3959660571) (lf 3959660571)) (node (lf 17114325179) (lf 950373881590972452) (lf 17114325179) (lf 17114325179)) (node (lf 794719) (lf 140748226936846) (lf 794719) (lf 794719)) (node (lf 3293509) (lf 127556503666756) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1062977069367787600) (lf 1335429)) (node (lf 105014166282383) (lf 900825483422728220) (lf 105014166282383) (lf 105014166282383)) (node (lf 1153027620231053472) (lf 127558315458598) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1876163) (lf 1098966279941685268) (lf 1876163) (lf 1876163))) (node (node (lf 900803497552822404) (lf 900827138058944536) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3020251173) (lf 7084387492795500675124) (lf 3020251173) (lf 3020251173)) (node (lf 13758980235) (lf 127557510398020) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 101166882226224) (lf 7315497005) (lf 7315497005))) (node (node (lf 44533509398543) (lf 1144024269602144328) (lf 44533509398543) (lf 44533509398543)) (node (lf 532529) (lf 950352988990685192) (lf 532529) (lf 532529)) (node (lf 5436448841) (lf 7010555456314998652936) (lf 5436448841) (lf 5436448841)) (node (lf 17114816699) (lf 1044932981091090468) (lf 17114816699) (lf 17114816699))) (node (node (lf 954862087250813074) (lf 1143997876691763224) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911276699) (lf 950367283447365652) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 8707628891700623392780) (lf 6510288969) (lf 6510288969)) (node (lf 3490073) (lf 8707800044979138199594) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 113256140750876) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1062965521945559082) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 7674647256766074994708) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 109962102112284) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1144013269855109172) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 1071986468652433516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452495) (lf 104465953980478) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114909770817679) (lf 711647907975233552) (lf 114909770817679) (lf 114909770817679)) (node (lf 133603213598867) (lf 1098994316682887176) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912791199888) (lf 8781587002582412951560) (lf 114912791199888) (lf 114912791199888)) (node (lf 2089087) (lf 1044949473765752868) (lf 2089087) (lf 2089087))) (node (node (lf 1261056275853262868) (lf 837753100017549336) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 3959857181) (lf 122607358967856) (lf 3959857181) (lf 3959857181)) (node (lf 614427) (lf 140749837533196) (lf 614427) (lf 614427)) (node (lf 3326245) (lf 1044939578966261808) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 810742502000967812) (lf 7527136360068471586846) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503777927) (lf 1062965522348212272) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 801730904363253796) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 107212987695134) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243179) (lf 7527172407557188288576) (lf 12819243179) (lf 12819243179)) (node (lf 130306960629901) (lf 7010402333927667777544) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 1071971071261786192) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850312) (lf 7527046280379342618640) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101716973740197) (lf 1004417075508805644) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 1044916486805815308) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249067201) (lf 1153018272770555942) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715631349897) (lf 837756396002066460) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956063) (lf 950350791846445092) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 140753058758668) (lf 2056347) (lf 2056347)) (node (lf 3244349) (lf 127555698311218) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 10994736873683535806474) (lf 810742497369554988) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595131529) (lf 116011631575108) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 127554490204198) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124972175) (lf 954870335869190202) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040583335) (lf 1144024264971386952) (lf 16040583335) (lf 16040583335)) (node (lf 8191291231262545068174) (lf 1071944681372106760) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783987) (lf 828755800930730020) (lf 17114783987) (lf 17114783987))) (node (node (lf 46731190542357) (lf 7600959357463881646096) (lf 46731190542357) (lf 46731190542357)) (node (lf 170428463464486) (lf 116010825924622) (lf 170428463464486) (lf 170428463464486)) (node (lf 1777815) (lf 6493992581253686394892) (lf 1777815) (lf 1777815)) (node (lf 3293453) (lf 1044931881982099498) (lf 3293453) (lf 3293453))) (node (node (lf 12550660251) (lf 1144008871808172060) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 1062965521542905892) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 9002803819577788989454) (lf 1827023) (lf 1827023)) (node (lf 3457353) (lf 1098992670636671056) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1153051260938453072) (lf 1335431)) (node (lf 8191210140627843072142) (lf 105559559241756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630403) (lf 140751649685542) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 828752501322055700) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 107212585041944) (lf 2885787659) (lf 2885787659)) (node (lf 7315234859) (lf 837768493180338228) (lf 7315234859) (lf 7315234859)) (node (lf 1679437) (lf 1062965524495695952) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 127555161292848) (lf 15906676941) (lf 15906676941))) (node (node (lf 44533509398537) (lf 113262784675918) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686289) (lf 116010825875464) (lf 11879686289) (lf 11879686289)) (node (lf 5436448785) (lf 1153018270757289992) (lf 5436448785) (lf 5436448785)) (node (lf 17249034477) (lf 936849888569327652) (lf 17249034477) (lf 17249034477))) (node (node (lf 1237015) (lf 7822131139562495524888) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 1062965520469164052) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 7010555458514021908492) (lf 5973286937) (lf 5973286937)) (node (lf 3440925) (lf 1153051258388316202) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 139646433230876) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 140751649718314) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1098979474081218580) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 113262784528412) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 864793389479493690) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 140753462091886) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983758) (lf 129754721419372) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697043081) (lf 864770297587531792) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061900174174208146) (lf 116009215295500) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 1071984263790706696) (lf 1745107) (lf 1745107)) (node (lf 14093884496544365527102) (lf 1071984265669754916) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88520954929301) (lf 7822284261949826400280) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362444829) (lf 122608298491966) (lf 4362444829) (lf 4362444829)) (node (lf 1810643) (lf 1153025967607234572) (lf 1810643) (lf 1810643)) (node (lf 3260715) (lf 1044942877501194288) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 9371810767442782191646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095364) (lf 140751649767472) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15638257831) (lf 127554355986468) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 918841537910636588) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879637135) (lf 7822338327135587500096) (lf 11879637135) (lf 11879637135)) (node (lf 8707854109071898132620) (lf 7674512142180183867400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224480056519836713138) (lf 130857454272622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812111379) (lf 810727104206766096) (lf 1812111379) (lf 1812111379)) (node (lf 134702322573477) (lf 1062972117002059788) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 747685508469276684) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 1062950678270148646) (lf 3227907) (lf 3227907))) (node (node (lf 6789122479188201341064) (lf 927828389891653660) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341855) (lf 950356289404665892) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 1153055654421626892) (lf 6510321741) (lf 6510321741)) (node (lf 3375425) (lf 1044939579100479538) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899151881) (lf 79169333723152) (lf 4899151881) (lf 4899151881)) (node (lf 11611234443) (lf 837764095133827116) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 15571083448) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 140748629737510) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706443) (lf 900827140743299136) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731369638) (lf 1144026463994642508) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1712209) (lf 828752500516749320) (lf 1712209) (lf 1712209)) (node (lf 3080308) (lf 8707628904894762926116) (lf 3080308) (lf 3080308))) (node (node (lf 83418980840614172431630340) (lf 927820694518611984) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288703129) (lf 116009215361044) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827015) (lf 7674584201973245181964) (lf 1827015) (lf 1827015)) (node (lf 3440913) (lf 1044932981493743658) (lf 3440913) (lf 3440913))) (node (node (lf 1946329101) (lf 918833285130780700) (lf 1946329101) (lf 1946329101)) (node (lf 106115691389089) (lf 140751649669156) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 7674701296663068655630) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457357) (lf 17181769912) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3490127) (lf 140753059168318) (lf 548869)) (node (lf 10551960982613777399822) (lf 864793387331960860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288670369) (lf 116010826121254) (lf 106115288670369) (lf 106115288670369)) (node (lf 942181) (lf 765699907515662356) (lf 942181) (lf 942181))) (node (node (lf 84122371432581) (lf 107212048171024) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772115115) (lf 864785692898099244) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443769480) (lf 134154580066420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 882798996190953514) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600770206283894702214) (lf 105564055797824) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 950340894362599432) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 828753600028393480) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523833451) (lf 7674638258362913259556) (lf 8523833451) (lf 8523833451))) (node (node (lf 117110136283283) (lf 810731499300290584) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532881048) (lf 950352989795991572) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023575) (lf 6494019602851450667020) (lf 2023575) (lf 2023575)) (node (lf 3227925) (lf 140749837778986) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3440993) (lf 140753462165614) (lf 1335443)) (node (lf 106113677861009) (lf 109957605818396) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681115941660810297348) (lf 116010826154026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1044926382947483668) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 107213926793244) (lf 13624254603) (lf 13624254603)) (node (lf 3288702989) (lf 864790090944610356) (lf 3288702989) (lf 3288702989)) (node (lf 51132458639373) (lf 140751650029648) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 101167016443954) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992845) (lf 139648916504672) (lf 88520417992845) (lf 88520417992845)) (node (lf 3959857203) (lf 936823494854443016) (lf 3959857203) (lf 3959857203)) (node (lf 114912858317001) (lf 1062950676256882696) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443613405) (lf 140749837729828) (lf 16443613405) (lf 16443613405))) (node (node (lf 10671562903) (lf 6862999526919656341528) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998013082) (lf 116009483894820) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761939) (lf 9002803818478277361676) (lf 761939) (lf 761939)) (node (lf 3473695) (lf 8707664940288851722288) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 3557138469) (lf 810734800788160542) (lf 3557138469) (lf 3557138469)) (node (lf 6912811079) (lf 122607895969840) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 1099005862360285204) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 6442999836) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 7600977394952135344186) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 7010393326728413020168) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522370640) (lf 127556100816958) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 114909770817673) (lf 79171279880208) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852171315) (lf 1004396184787566604) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 7674485122781442850828) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304358887615) (lf 1153051257985663012) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101715094462601) (lf 7822347312344609701912) (lf 101715094462601) (lf 101715094462601)) (node (lf 1423169371576303644) (lf 15571083424) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 2056415) (lf 1044949472155140108) (lf 2056415) (lf 2056415)) (node (lf 3277107) (lf 1153035865627951152) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 2617548809) (lf 927828391100006430) (lf 2617548809) (lf 2617548809)) (node (lf 110514274869385) (lf 950373882530496562) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 765703206855852070) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365067) (lf 878304193998700596) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819194023) (lf 954868680561950784) (lf 12819194023) (lf 12819194023)) (node (lf 100948774286038799349235726) (lf 792721504474628104) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724904574675183108148) (lf 140753327358060) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013723795) (lf 9371783738148436525072) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 116009215311886) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 882793497290637324) (lf 680007) (lf 680007)) (node (lf 3350935) (lf 1044949473899970598) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161560200) (lf 837764092583575580) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114341567) (lf 950363985986175012) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 101165808336910) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 1153035865762168882) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1153052359242137662) (lf 1106053)) (node (lf 88521357615247) (lf 954865381221548060) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194036617376) (lf 950367284655325222) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892581) (lf 936836693356052500) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 878304192119652376) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288703019) (lf 927836087681400876) (lf 3288703019) (lf 3288703019)) (node (lf 7181279307) (lf 1071972722542493758) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 1098971778305130538) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 918844288233209928) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477613) (lf 1004392885984198664) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412305) (lf 6494019600652427411464) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056427) (lf 1153018272636338212) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283269) (lf 918817891967795224) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959840811) (lf 116010825973780) (lf 3959840811) (lf 3959840811)) (node (lf 5973385289) (lf 7231889365801174908940) (lf 5973385289) (lf 5973385289)) (node (lf 3375385) (lf 1044942877098541098) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 105563922088080) (lf 112156629106716) (lf 105563922088080) (lf 105563922088080)) (node (lf 112713432342661) (lf 1004417077522071594) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1044931880505704468) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 107214866432028) (lf 11476885643) (lf 11476885643)) (node (lf 7315234853) (lf 927840485727911988) (lf 7315234853) (lf 7315234853)) (node (lf 100344827885064449117683724) (lf 134155989573748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773485263) (lf 1062947379332612146) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97316511015049) (lf 7526956208386795044880) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816485367955) (lf 127557509906440) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912791199944) (lf 7674728314962298044424) (lf 114912791199944) (lf 114912791199944)) (node (lf 140754267504860) (lf 7674728330355460833316) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1253401) (lf 9371756720948718764056) (lf 1253401) (lf 1253401)) (node (lf 4362559533) (lf 116009886548010) (lf 4362559533) (lf 4362559533)) (node (lf 680011) (lf 936849886958714892) (lf 680011) (lf 680011)) (node (lf 3227941) (lf 127555698294832) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3228021) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 837756398552432670) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 950373882396278832) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 747687708834709540) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787525) (lf 864780749256523806) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 954865382027067450) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 1152998479547695112) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 1062957274937262148) (lf 1990771) (lf 1990771))) (node (node (lf 7674566190327676371080) (lf 711647912404434960) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852171301) (lf 116010825908236) (lf 7852171301) (lf 7852171301)) (node (lf 134704738771141) (lf 6272559594774731063308) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445881521099197104318) (lf 828759099599880230) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101715094446217) (lf 1143997876692320280) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956091) (lf 130856850292846) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 1062977064804384780) (lf 1728667) (lf 1728667)) (node (lf 3506487) (lf 140753059053616) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 6862999537914772619308) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1098994319501459506) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638249672) (lf 855775199403425830) (lf 15638249672) (lf 15638249672))) (node (node (lf 9731956871) (lf 878307492936286266) (lf 9731956871) (lf 9731956871)) (node (lf 16040583339) (lf 918844281589432392) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 936836692550746120) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547829) (lf 1153012775078117412) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496403) (lf 864770299735310352) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098977826827436180) (lf 950352989393338382) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827033) (lf 1098966279404814348) (lf 1827033) (lf 1827033)) (node (lf 3178765) (lf 828759099868315690) (lf 3178765) (lf 3178765))) (node (node (lf 3959676955) (lf 927836086473162780) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866527) (lf 1004417077119418404) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 1153011674090078222) (lf 778319) (lf 778319)) (node (lf 3342661) (lf 127557308973136) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1071984268622544976) (lf 1597573)) (node (lf 8191075032088930599054) (lf 918839882200645660) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027619828400288) (lf 1062965521677123622) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1876131) (lf 140748226986004) (lf 1876131) (lf 1876131))) (node (node (lf 900803498022609030) (lf 918841536568459288) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 7379535397975390371892) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 1062965523690389572) (lf 15772278987) (lf 15772278987)) (node (lf 13429720636300764741676) (lf 855780696961564720) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175837705) (lf 954875284275494988) (lf 26939175837705) (lf 26939175837705)) (node (lf 401425) (lf 950356287525617672) (lf 401425) (lf 401425)) (node (lf 44535388905489) (lf 7674638242969750470664) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315707) (lf 8707664933691781955620) (lf 16846315707) (lf 16846315707))) (node (node (lf 7822230218758660702340) (lf 6641539518842936737816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138001528610995) (lf 950373880517230612) (lf 138001528610995) (lf 138001528610995)) (node (lf 794713) (lf 9002776796880513089548) (lf 794713) (lf 794713)) (node (lf 3522841) (lf 1153035865225297962) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 1144027563506122780) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 1071972721200316458) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1044932980017348628) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 109964249595932) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 7527136375461634375738) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 1099008065611399276) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 107764488863812) (lf 17114718439) (lf 17114718439))) (node (node (lf 114910844559503) (lf 774698303697944592) (lf 114910844559503) (lf 114910844559503)) (node (lf 837768498751226002) (lf 140751649439752) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912791167120) (lf 9002947931467330224136) (lf 114912791167120) (lf 114912791167120)) (node (lf 1720444884832075870) (lf 8707800041680603316260) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10330573011789929414664) (lf 9371783742546483036184) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3959791645) (lf 116010423418930) (lf 3959791645) (lf 3959791645)) (node (lf 1007643) (lf 7674701295563557027852) (lf 1007643) (lf 1007643)) (node (lf 3522857) (lf 8707718983484380266544) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682631049378) (lf 7600923336363444011038) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486430125394151096454) (lf 1062972119417978928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 101166076919844) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 810742501865848876) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879669903) (lf 7600959383852160712768) (lf 11879669903) (lf 11879669903)) (node (lf 8707854109071898132676) (lf 7674485120582419595272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 1098992669026058320) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674638256168252833928) (lf 774698307187736592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973740181) (lf 127557509939212) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 8707529812508821061644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249059008) (lf 1044932981225308198) (lf 17249059008) (lf 17249059008))) (node (node (lf 119307817394313) (lf 864777994168942620) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341791) (lf 1004393987374891044) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956932425629850) (lf 9003074034455920082956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277117) (lf 1062950679075455026) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1677860873) (lf 3539327) (lf 1677860873) (lf 1677860873)) (node (lf 90068884532266470469812234) (lf 7527109346167288709164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668971721) (lf 122608701341764) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 1062940782262845478) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892722831) (lf 102265520914490) (lf 13892722831) (lf 13892722831)) (node (lf 16040386703) (lf 927853679867445324) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297806) (lf 140748226887688) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783975) (lf 7010528450110397169700) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801155093) (lf 900799096754339856) (lf 46732801155093) (lf 46732801155093)) (node (lf 170428463464470) (lf 127557509955598) (lf 170428463464470) (lf 170428463464470)) (node (lf 1728711) (lf 6567779557548658819084) (lf 1728711) (lf 1728711)) (node (lf 3326221) (lf 8707655929791062081578) (lf 3326221) (lf 3326221))) (node (node (lf 12550627475) (lf 837768490630152220) (lf 12550627475) (lf 12550627475)) (node (lf 4362592305) (lf 1062972118612672548) (lf 4362592305) (lf 4362592305)) (node (lf 2089183) (lf 1153018271159943182) (lf 2089183) (lf 2089183)) (node (lf 3375437) (lf 140751448506448) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1153052360450097232) (lf 1597575)) (node (lf 8191210140077751713934) (lf 1144019866924613660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 140752454991910) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 7674584206371291693076) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 1144021517937393688) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 7379562419573154644020) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 1062972121565462608) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 1062946279820984368) (lf 15906676909) (lf 15906676909))) (node (node (lf 82209907429028706310520840) (lf 116554675683363) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12953460881) (lf 122607895642120) (lf 12953460881) (lf 12953460881)) (node (lf 6510223433) (lf 7674647250169005228040) (lf 6510223433) (lf 6510223433)) (node (lf 16846332141) (lf 127555698196516) (lf 16846332141) (lf 16846332141))) (node (node (lf 2080579607) (lf 711652310450946072) (lf 2080579607) (lf 2080579607)) (node (lf 138001260109995) (lf 1071972719723921428) (lf 138001260109995) (lf 138001260109995)) (node (lf 729113) (lf 7231916387398939181068) (lf 729113) (lf 729113)) (node (lf 3522845) (lf 1153055656434892842) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 6862963501421172195358) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 140752455024682) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 140749837598740) (lf 15638241477) (lf 15638241477))) (node (node (lf 80999653353768227677749252) (lf 116559171977244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 9371810782835944980538) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 140753864745076) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976913) (lf 130854233047150) (lf 7449976913) (lf 7449976913))) (node (node (lf 97317584773261) (lf 900799095143366672) (lf 97317584773261) (lf 97317584773261)) (node (lf 1089973376418857106) (lf 122606285062156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728707) (lf 140753058725896) (lf 1728707) (lf 1728707)) (node (lf 141304358985975) (lf 1099005863434027044) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 84122774184073) (lf 864774697781821464) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557138461) (lf 116011631378500) (lf 3557138461) (lf 3557138461)) (node (lf 1810635) (lf 7674728317161321299980) (lf 1810635) (lf 1810635)) (node (lf 3309867) (lf 8707746005082144538672) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3473785) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 900806793335734302) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095304) (lf 140752455073840) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040911015) (lf 1062939682751217700) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401540) (lf 954870334929666092) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468647) (lf 918839883542921280) (lf 16040468647) (lf 16040468647)) (node (lf 8707854107422429315212) (lf 1153002877594271752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 134155989155956) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 7084387473004291375120) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 1071972719187050508) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 765699906978791436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619))) (node (node (lf 7969714099905612644488) (lf 954849988058529820) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575611) (lf 1004399484933111844) (lf 12953575611) (lf 12953575611)) (node (lf 6510321693) (lf 6493920524759159963662) (lf 6510321693) (lf 6510321693)) (node (lf 3440961) (lf 8707718984583891894322) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760533807327459983364) (lf 107212047613968) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15772000427) (lf 9371783753541599313964) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 129756533555308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 792727003643379754) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 918839888039215168) (lf 10671480967) (lf 10671480967)) (node (lf 1071953479747289230) (lf 954876377143345230) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523156041) (lf 7674584199774221926408) (lf 44535523156041) (lf 44535523156041)) (node (lf 25233883224) (lf 1153014974101405732) (lf 25233883224) (lf 25233883224))) (node (node (lf 83418980840616371454885892) (lf 954842292282884112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12886417588) (lf 122606285127700) (lf 12886417588) (lf 12886417588)) (node (lf 2023647) (lf 1044925282898968588) (lf 2023647) (lf 2023647)) (node (lf 3457297) (lf 8707664936990316838954) (lf 3457297) (lf 3457297))) (node (node (lf 10478164980977407000588) (lf 927840484519739420) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197744825) (lf 140752454975524) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 1044949472289357838) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3539277) (lf 1071986466035187820) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 9003074061943710777406) (lf 155655)) (node (lf 10551960982613777367054) (lf 900822184887795740) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197695665) (lf 122607895887910) (lf 141300197695665) (lf 141300197695665)) (node (lf 827459) (lf 792721505279934484) (lf 827459) (lf 827459))) (node (node (lf 110510650499205) (lf 1144021517400522768) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633913990596238000266) (lf 900814489917128748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443753096) (lf 17181696184) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 936842191719497770) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 105559559266368) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 116009215262728) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 7674593206973476683784) (lf 5436465225) (lf 5436465225)) (node (lf 8523833403) (lf 1044931881579446308) (lf 8523833403) (lf 8523833403))) (node (node (lf 99516071190661) (lf 837753097467166744) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 950356288330924052) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 6567806579146423091212) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3277077) (lf 1044939578563608618) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 864779649745617040) (lf 1144024264971190300) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 97926681115943859833552900) (lf 950363986388828202) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 6494019607249497178132) (lf 1597603) (lf 1597603))) (node (node (lf 10403045515) (lf 98966985670684) (lf 10403045515) (lf 10403045515)) (node (lf 7315267629) (lf 7600959377255090946100) (lf 7315267629) (lf 7315267629)) (node (lf 59928551661581) (lf 140752455336016) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735143) (lf 855781796473192498) (lf 8523735143) (lf 8523735143))) (node (node (lf 97316511015053) (lf 139651063988320) (lf 97316511015053) (lf 97316511015053)) (node (lf 7717953587) (lf 950373879711924232) (lf 7717953587) (lf 7717953587)) (node (lf 114912858316945) (lf 1071957875511640072) (lf 114912858316945) (lf 114912858316945)) (node (lf 1153058959936815324) (lf 1044939578160955428) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10268893319) (lf 7084360455804573614104) (lf 10268893319) (lf 10268893319)) (node (lf 1126002723126591642) (lf 122606553661476) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761931) (lf 1153018271025725452) (lf 761931) (lf 761931)) (node (lf 3490079) (lf 1153019372953288752) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 6778429477) (lf 7084387480700872769566) (lf 6778429477) (lf 6778429477)) (node (lf 98531217785703672605851654) (lf 1004407182319927344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 140753058824212) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 13087014940) (lf 112709673787531) (lf 112709673787531)) (node (lf 792728653582860428) (lf 7822338323837052616762) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306960662733) (lf 7674476113383164837896) (lf 130306960662733) (lf 130306960662733)) (node (lf 1657385143260282928) (lf 140750240350270) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 114910844559497) (lf 1143993478645252112) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 950356287794053132) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 1044913188270882828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310388927) (lf 1153055656032239652) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88520954912905) (lf 927825092565123096) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 129756533358700) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 8707800028486463782924) (lf 1826971) (lf 1826971)) (node (lf 3309875) (lf 1062977067220303920) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 3288653833) (lf 954849988864278558) (lf 3288653833) (lf 3288653833)) (node (lf 128107132035271) (lf 127557510250546) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638249700) (lf 792724804620124198) (lf 15638249700) (lf 15638249700))) (node (node (lf 9731956875) (lf 864790095440904244) (lf 9731956875) (lf 9731956875)) (node (lf 11476983951) (lf 9371900858127027437632) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465358) (lf 801728703729385480) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662549) (lf 140753461575790) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013756563) (lf 7379562399781945344016) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 122606285078542) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 581655) (lf 936836692819181580) (lf 581655) (lf 581655)) (node (lf 3514795) (lf 1062977066549215270) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 864785690750451740) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 1004407181514620964) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810645) (lf 855771899660582926) (lf 1810645) (lf 1810645)) (node (lf 3227973) (lf 1153055656971763762) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 8707800059272789360708) (lf 1138821)) (node (lf 105014166282395) (lf 102261024309276) (lf 105014166282395) (lf 105014166282395)) (node (lf 1153027620231119024) (lf 950373881725190182) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925349) (lf 127554087452692) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 864780748853870616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 954857685445673004) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 140752455188542) (lf 13893214411) (lf 13893214411)) (node (lf 7315742797) (lf 140748898172970) (lf 7315742797) (lf 7315742797))) (node (node (lf 26939175854089) (lf 954873085252239432) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 950350789967396872) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 7674611221371986198536) (lf 5436465169) (lf 5436465169)) (node (lf 2056379) (lf 828760198977306660) (lf 2056379) (lf 2056379))) (node (node (lf 810731505810817156) (lf 954846689523630104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8254873651) (lf 122607895740436) (lf 8254873651) (lf 8254873651)) (node (lf 729173) (lf 7674611223571009454092) (lf 729173) (lf 729173)) (node (lf 3408153) (lf 1153029268155433002) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745617040) (lf 1144026463994478620) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125908377215173) (lf 127557510185002) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 8707655917696434176020) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 105564055535644) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 954862083492184116) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 17181769939) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 1071954578587369522) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059465) (lf 684626314640162832) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213615283) (lf 127558315212808) (lf 133603213615283) (lf 133603213615283)) (node (lf 941365585509941392) (lf 1044949471886704648) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 137455329968348) (lf 1044942876695887908) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1261021641035644936) (lf 7084387477402337886232) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362559517) (lf 122606956314666) (lf 4362559517) (lf 4362559517)) (node (lf 1007699) (lf 127555697999884) (lf 1007699) (lf 1007699)) (node (lf 3260709) (lf 1062950678941237296) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 9371783745845017919518) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 1004417077924724784) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 765702107344224292) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 878307491057238046) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 9371900854828492554298) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793800333) (lf 720654014831771656) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255348851) (lf 127557308776528) (lf 8255348851) (lf 8255348851))) (node (node (lf 7674638247921714299016) (lf 6862963493724590800912) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7852171285) (lf 122607895674892) (lf 7852171285) (lf 7852171285)) (node (lf 119311307415701) (lf 6493920523659648335884) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445881518900173848766) (lf 7010555472807673069606) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 119307280490633) (lf 774706000279355420) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 134154579869812) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 1071984264059142156) (lf 2056395) (lf 2056395)) (node (lf 3522871) (lf 9003074054247129382960) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 10994520700901422022666) (lf 7084360466799689891884) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668906181) (lf 116011228921918) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638233288) (lf 882796797167697958) (lf 15638233288) (lf 15638233288))) (node (node (lf 113809185431687) (lf 900827140340645946) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040419471) (lf 927851480844189768) (lf 16040419471) (lf 16040419471)) (node (lf 131405532717199) (lf 127554087354376) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443416757) (lf 6494019616045590200356) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801122323) (lf 9371810759746200797200) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098979476296204436) (lf 1004396184921784334) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777863) (lf 140748226920460) (lf 1777863) (lf 1777863)) (node (lf 3244301) (lf 7231916403891613597738) (lf 3244301) (lf 3244301))) (node (node (lf 10671579283) (lf 954857684640038940) (lf 10671579283) (lf 10671579283)) (node (lf 17114325151) (lf 127557510135844) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 7231916388498450808846) (lf 1040479) (lf 1040479)) (node (lf 3293511) (lf 1062963873617641552) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1099005866386817104) (lf 1138823)) (node (lf 8191210140627843104918) (lf 927847081589604380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 565315) (lf 1071972720931880998) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 6493992585651732906004) (lf 1925351) (lf 1925351))) (node (node (lf 900803498022609028) (lf 954870333587488792) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403964965) (lf 7527109350565335220276) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 140752455237700) (lf 13893197963) (lf 13893197963)) (node (lf 15906726093) (lf 882802294725836848) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361882121) (lf 112163273048140) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 1004399483054063624) (lf 4362477585) (lf 4362477585)) (node (lf 6510223437) (lf 1044931879700398088) (lf 6510223437) (lf 6510223437)) (node (lf 16846250171) (lf 9002812838871671652388) (lf 16846250171) (lf 16846250171))) (node (node (lf 954862087049461892) (lf 6862900447727854010392) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911211163) (lf 127557510004756) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 1153014972490792972) (lf 6510288921) (lf 6510288921)) (node (lf 3375389) (lf 1062977066817650730) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 116554675683356) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 1071979318270083114) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 9002812830075578630164) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 112161125400604) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 7600923351756606799930) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 140753327874156) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911055) (lf 114361558630480) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 810727101253779472) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376486105250) (lf 140752454746120) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 114912656949392) (lf 1153035862943596552) (lf 114912656949392) (lf 114912656949392)) (node (lf 1720444884831944766) (lf 1153035864822644772) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1261056275853262856) (lf 7527136356769936703512) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362510381) (lf 14161477792) (lf 4362510381) (lf 4362510381)) (node (lf 104576584825608356753915930) (lf 1044939576550342668) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162411) (lf 9002866888664269963312) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 1026915284114751620) (lf 7822284265248361283614) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1098994319367241776) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 882795697656070180) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 837764099630121004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468651) (lf 900825485033406528) (lf 16040468651) (lf 16040468651)) (node (lf 8117504253868195217548) (lf 1152999579059339272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 140751448309840) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 6862999522521609830416) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 127558315245580) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 1153002877862707212) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3162371) (lf 936849888703545382) (lf 3162371) (lf 3162371))) (node (node (lf 119309428072601) (lf 900806791724777500) (lf 119309428072601) (lf 119309428072601)) (node (lf 8523341883) (lf 950352990869733412) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 1153051256375050252) (lf 1810525) (lf 1810525)) (node (lf 3309885) (lf 1098979476094484530) (lf 3309885) (lf 3309885)))) (node (node (node (lf 40133852274697) (lf 878285499884830736) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 7600896322462261133356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311039013001) (lf 116012436881488) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 1071947981517602854) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671480971) (lf 107214866743354) (lf 10671480971) (lf 10671480971)) (node (lf 16040583311) (lf 954875277631717452) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125265038) (lf 6272631650169745866760) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654554599654) (lf 7674611236765148987428) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 46732801187861) (lf 7600977371862391160848) (lf 46732801187861) (lf 46732801187861)) (node (lf 170428463366166) (lf 1071972719321268238) (lf 170428463366166) (lf 170428463366166)) (node (lf 2023635) (lf 828752500785184780) (lf 2023635) (lf 2023635)) (node (lf 3293455) (lf 9002803834970951778346) (lf 3293455) (lf 3293455))) (node (node (lf 12550627467) (lf 864790088797028380) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028272) (lf 1071972720797663268) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826975) (lf 127555698016270) (lf 1826975) (lf 1826975)) (node (lf 3391821) (lf 129757942841452) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1153055658985029712) (lf 1204363)) (node (lf 88521357598865) (lf 918844280247222300) (lf 88521357598865) (lf 88521357598865)) (node (lf 1613893) (lf 950356289807319082) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 1044925283435839508) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 89620801110044) (lf 9597722763) (lf 9597722763)) (node (lf 3288703013) (lf 7527136372163099492404) (lf 3288703013) (lf 3288703013)) (node (lf 59928820162629) (lf 1071972723750453328) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1071953479075741744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389090457605750796) (lf 116559172075604) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766673) (lf 950363984107126792) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 1153019370268934152) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248985325) (lf 1062950678135930916) (lf 17248985325) (lf 17248985325))) (node (node (lf 204823) (lf 7084324427007554584600) (lf 204823) (lf 204823)) (node (lf 855786745484361882) (lf 1098994317488193556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368585) (lf 7674638245168773726220) (lf 14564368585) (lf 14564368585)) (node (lf 3359007) (lf 828760199782613040) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 774706003769131038) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 950357389721616432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1044939577087213588) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017446539126980612) (lf 116561319460892) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 7600959380553625829434) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 5239505895649074839560) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976881) (lf 134152767930484) (lf 7449976881) (lf 7449976881))) (node (node (lf 114909770817677) (lf 918813493921284112) (lf 114909770817677) (lf 114909770817677)) (node (lf 1482805) (lf 950349690724188172) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 720654015100207116) (lf 1990867) (lf 1990867)) (node (lf 141304358985919) (lf 140753058955300) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 101715094462613) (lf 900803494800850968) (lf 101715094462613) (lf 101715094462613)) (node (lf 11658630516849915559964) (lf 116012436684880) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 2056413) (lf 1044942875085275148) (lf 2056413) (lf 2056413)) (node (lf 3326251) (lf 1153029268558086192) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 7600977379558972555294) (lf 15503515783) (lf 15503515783)) (node (lf 12101460473106039078920) (lf 116010826219570) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16577781927) (lf 1071946882005975076) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 107213927219244) (lf 1171471) (lf 1171471)) (node (lf 12819243151) (lf 7822347334334842257472) (lf 12819243151) (lf 12819243151)) (node (lf 8707854109071898083468) (lf 738678308946083848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679253) (lf 17181769888) (lf 7852679253) (lf 7852679253))) (node (node (lf 10134659219) (lf 7527109330774125920272) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1098994316951322636) (lf 101716973625493) (lf 101716973625493)) (node (lf 729171) (lf 792721504743063564) (lf 729171) (lf 729171)) (node (lf 3285391) (lf 140749837746214) (lf 3285391) (lf 3285391))) (node (node (lf 7969822190145161576596) (lf 86867861291036) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691405471) (lf 950357388916310052) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 765699907113009166) (lf 6241820749) (lf 6241820749)) (node (lf 3506497) (lf 8781505960878864318514) (lf 3506497) (lf 3506497)))) (node (node (node (lf 84122371432583) (lf 878304191582781456) (lf 84122371432583) (lf 84122371432583)) (node (lf 102815948431499) (lf 7379562415175108132908) (lf 102815948431499) (lf 102815948431499)) (node (lf 7969930299079227113608) (lf 129757338861676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 801734202898137130) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955783) (lf 918841539252813888) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176731369614) (lf 1144027563506270286) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412365) (lf 1044925282630533128) (lf 53331750412365) (lf 53331750412365)) (node (lf 3080280) (lf 828759099465662500) (lf 3080280) (lf 3080280))) (node (node (lf 83418980840616371656237060) (lf 1143993478645809168) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565532881048) (lf 950349691261059092) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826967) (lf 8707601870102859120652) (lf 1826967) (lf 1826967)) (node (lf 3490065) (lf 1153019372550635562) (lf 3490065) (lf 3490065))) (node (node (lf 1302559) (lf 954862082686615580) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 950352991003951142) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 140753058775054) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359055) (lf 1044942878440718398) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p38867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae466381fb006a1d8c2a185451a5a106421f85e90e5e173c26d47638dca05f43b1885090970aa469a90df1a6218b487b8cdb04a6212c37285451a5a192c85150dfa1ee336c69082a91a6a094c11d864504ae096415d83531a1e347411b838d0da2057419590df0f86214c3dc50e78782439c3e050f79a4208ec1af8731a16e0962394c7290b7e1cc287ac2f119a943ce20c843ea1e301bc2c350ed8bd2136a875c417084e1b943f4883f109d43a686d83c0a1cf218c3e850d58cb6199a851d0a521cd254e24d80d485530aa432490a512a60aec87349538c9208ec4a942a98c9208ec154895392a60952154c649214a439c687864904760aa41c3838d1a3a0d6c859801104b10aa6154895386c23482154cd0f0c9208ec12c82c5198e013c66d81fb0056026c11b8253214a345486f90dd0f6e0c443ac876d0179094e11d833f12a6094c1c390ed0552096400890a31a6a43a485982bb1a3a0e3468750a3867e08ec1548259009e428a154c95304a608ec32282a91a1e0e3468e8387067e0cdc19a86d502c634d4851c34f19b5254e11b8d0f067e08ec154864505760952154d0e921da43ac69a4253867e429468a823b12a60a2412a82530c8a012c69882a9198d254e19f823b12a6191412c804f19b60d3c86a4953867e43bc6968417047634c48748d350c5a254c87690eb1a1e42dc12c802b0096013c6638cdb0136129c85190bf04e943be11d80530c960962876c33f047642dc12a4953a1d234d4698833f214a345411d86730cea34cc68790eb215e094c696804b198e136417784a712a543ae19f823b068a0d3c68e8cdb009e058c12c861104f20cea874d0a50c92439e81a8d2f106b195433347658c161d9441a50e580960a9466350e38cea09c233dc67b0cfa175286fc289214a437c68a50e18476192436a825b00220ce286fd0b104e2331c33a82c51a6142c604d828f04dd429685290b11a411f163e0886310951d7e3af87c4a1af08ec86b50dd83f6026c14c83bf04de436e85f87d0a1b308ec12b50d78096095a86acd350e3e34da869d0bf0ed9434620c80530c9610ea867c7450ea91e2620c80530c9610f23b1c7630f11433635190cb8c2e199a85fc8630f6d42e633f86a289bf08ec12944d989be16f426c50a584760b0415f82b31a62331c68790b9214a34b432590bf04b143262d18484a187084c11350bfa14a34b432582c11a620afc66382b31a1e42e433a8289067e42fc66d90c11a3a0d6c69a862d19b600d40fd809b0cea0a2459390c30d2a0304863c83b218b207c3b950c38832126c21d843f0b3e179c2ac50c1806a07ec20c809b046e0e340ae82750f6e1d643b68783018205f424d8543087d42fe1af8d20a14b0afc66382b31a1e026c1608d310cea08dc144862f094e429485f8d1d071a09d43db8759106e1a5285fc039082e0d641ad8cdb1a6a07ec2a280c1084e42f63b790bb90a61f9a852c2bf198e00e41608d31094e18bc20b82b31a1e42e404d8675046e0a2411d82590c22192469a8695106e20e43ac875d0f6e1f9c13a8427070e0e342a28d1d214a336a85cc09b0cea08dc144823b002200ac029824d009e34b466d84170c5e129c0fd80c10eda1dbc3ac875d0f6e1f9c13a8427070e0e342a28d1d1a6a42ce36a833aa16308ec8578d2d216600ac025804f198e336c85b8255067e0d4c1b08d1d1a6a08e40ae86d10a8a07ec0be90b10f0542de31f8d2ea16b07ec06050b3a15e34b411d825304ae0cfc1af835306c218ac66d8d1d1a6a05742a282390da21b9442590b18eb21f04195838d0712343c1698d2aa15f08ec029864b04ad42b641c90ab90a61eb2854c6310076092a853c689015e0a1a852c1630675428e3b687e5018205dc21350a18eba20c43054953998e0c1466a814f0216254a84fc779213b21ac3cf509b8caa414284cc6550cc9425e31e8664a12b190c39350938daa0d6c378509186ae0dfa847ccfd0696336a4b9c9730a42144c8474973a122423c2808972a123146c2878aeaa11f25dc28389709c3f0d341a78e1ea11b02bc2ea508b8dfe0fdc42c885b0fb91fce42e866f908e1fca336c66f0c1a19b2844c26319fd417e2f9905ea10f028c15a80d2a10b11bc23185869897312c6248586a1073eb43618ff6a1031a0435d507f874e1c5638b87150c5141f6829821d090f07c40144481890e15bc240507b8832154c323843ea0f31d0c3aa46818d061a042ea50778b46078283ac5a303c541ce411907190ce2022837c1f10161202e0fe880b10b61e6a836c5dd03fa17ec835c79910ce208a834c48b0955419e24b84f8900b17d42c3873d0ba91d9e3b38804a0cb17cc224848f0a4a13ca831c70f20c309e41d2505f889213da82ec7130e99416e387872ea0b30bbc1d250578f3e21ac3c650558e6e0e863d3882b10e5079634485d483b707942b981da873f0e842e9839ea0a706a40f7821ca0a318ec332504f8d2e413634d8628a097412c50783ad13e1412e1d783bb14f5412618b851b016e047a823c5f103d240f2822c6990d3a18a2821c1f3042d41061928374a07f167437e503d879e40da81dc37d03bd40e62f5858b0bb217f281bc1a1040540d66998d310d7e3452819c5eb0a46165c30050318b2e17e2817c0a1014a1752816c6230c1e013c12d502b846e0e2c138502982c60ce2813c04901a9) (ReplayFast.packedGroup 6 0xd4604e827282f7056467e83511a620ab40ac8cfd084e331c01b867121ca34d431a817b070e0904119875904961eb43d78853107e1f4c42783c503f6441c66d854306aa40a436686e4884f0d44698815919fa19c48728d350c6a05ec1c390df046610fc15a8d0f0eb2109c1a88d3121be10fc15a8d0f0cea19c43ac815919fa05ec1c38233000200ec13a8cdb0f6e0d5443187d107820fcc1be443f86a219c4872824102b233f4847802b007e00ec6968cdb08320d5481486110db21cbc2f485e7087d442e2ea902f2215423e3388759211d442e25e80daa11f056467e867121ca34d431a817b070e437c119824b0f5a214c3e983c107e633b4595c13d0641109e33a908f04950d460ac8cfd0ce2439469a863502f60e1c86f82331656109c0fb839b0726343c69587590526442c12587ab10c61edc815835104dd442e0ac8cfd005600fc01b8d2d198e134416180daa1cb09041ab86d506712cae387817a884f19c486f815919fa2c9c59590e50936094c3678d2d198e18dc01f910b22264444889815919fa00fc31b84170ce208cc3ac91070496150c3d884270fd7207c3f5511382b20aac67e511182b233f411980c10ede214c3d687590495442e04d80991a1e0b5466a510783f6336c67683550392064a872c17b070e437c8838289056e0b0c1d28d0f198e439488547598482056467e833f069a1d6419c50e582b233f401b82330f72214c3d68d2f22220cfc1ab90e4a22319c412090f70671442e0ac8cfd04660b843b48270a20f34bc866c6392199439669a86350495423e3d588630f6e09c2338c01f0022059c338828902f6056467e8b2716560aac14982ad198e343c698839d0e63036c367c4bf09a61752338c15919fa058c66d803b02f60cb40b38157004e004400f838721be08cc5938b2b211e19c469886cf0e6234d4320870f078a1f4c42987ad0f0a092c0be86370a864392398c15919fa00ec119863504961eb43d78853107e1f4c3c3873092a7112c24246cf83f633b4663813d0586034a338c16302b2423c66d8011003e05ec1c390df19fa08cc31890a90f5a214c41c87d3078a07ec6768cc7027a421c06a8d0f09361f021a8c09d1a660b8c66a417ba1be442c86f815919fa19c412083370daa34d419a816319b60d444a982330c6a00ec12587af107e1e1c0b38157220e0dfc0fd81ad198e1b3c0bd510f82c64436024818ea217101c69b510792a619c4120815919fa08cc19b83350daa055c0b18d3519b618d401d835104961ebc41f878702f206b41bf495382b233f4120895321bd19c686f824102b233f4338895385560a4c1568cc71a1e34c4051867f221119c61ab8d3506aa336c86f8241220e19c419e815919fa08cc31a833f0076092c3d688531072007c0088ced027a421c06980d51a1e0b0c88546cf804e004400f815919fa08cc31a803b04961eb44298839164e2cac2a185451a5a443468786cf0c8634c46768675027a254c34a510d856a4424853860f0d0e10fc26785d48d9f15146968543004e00440ac8cfd0c6a10fc367910b893634c43e0c6750d2919c6883815919fa08cc1ab8d350c6a0cfc1aa8cdb0076092c3d7883f0f0e1eb4429876f107209045938b2b198e07ec697833d0022009c0ab816502fa150c2a28d2d0ce218f421e90850cae18a2338c60f0ce2126c21f46718ce2056467e86350182026c687867f0f81442615a8286a20f43dc6975105889a00a287bc6190c22199a86fc24102b233f41198b27165634541318d071a5e196c1308017003201b487b8335067a0cfc1aa83570c22187c36b8cdb1a6a437c01d863504961ec4335881f08ae42143f58d2d2207105c2a28424a1ef34540ac8cfd04c6341c1208d2f0cb609840348cd500da01bc00e801904662c9c595838722060ce419f835506ae336c69a803b0c6a0a2c14f8d0f04960a143d587ad0c52218c42986390f6e1f4c87b8d30851708cc145809d04de1ee442987ad0495440e30886d7065e161c1c085a30cd5440669790ff8c72435285bc09d216d43f600c833ca05719dc81550fb82c6065a252c64102b233f4015803f007600dc6968cdb198e10642a984a4a1f3026408580bca1ef0e1c0ac8cfd0466438c68783911a560fd41e050e59a5a094c21f50df82b233f4144828b050e343a85bc233051609ba852c59f0b0d428e31c8666965342143344b2580de0982428c05120f5213619f823d02b233f48478341069a347469a86d52051212e0fb81f5005120761ee839e8fcf08dc1c583f521b91f0634a8d308f2b21ac42a47698cee34ca3abc75700151d760fa83a28eb31b5469a473182f20efc0d683f306fd1b3e2a185451a5a133620c84a589a210fa24ec4170c66151421342a98b3e1562129c4cd097617520acd0a51a2a08ec0ac8289216e439412b4159855234d439880110056012c029804f198e34b40ac8cda82b7218c3e041598a8a18cc0fd8d2104a608ec5948b2502b20f141c3815b0ec6057468e83530669056e11d86cd0da234741a9833882b3151431984170fa61d743c287e7109a05f40bf8425084e1b940ac815b0b36129424e86cf0b6e20740db87690f291cc61548d351a4208ec3ac86d10e611d66690823b0eb21cc668e83530e611d6685b825321ee336c0ae823910961d643e0832b071a343c1548d3521be34c4316823b04ae)) (q (ReplayFast.packedGroup 6 0x1e4654285eb0b2a25444cf819f14de1e4442d882522a929be0d981b702d605c40b9807b14de2a0c53f82a98a76179c37782a892a30fb42fa884d043e25440f981a5043a16542ee85eb02062a0428691b90bfd344e6898f4f04ca3c028e7c61b0051410e0f985f72086454c10e51cd90d61f6c1fb51738b2245ca8b5c53b0bce45aa8e0c1a50bee087c10a81e303be03948e051c7808a0dba8e1c5e90e5947060c0918ea36b46d454891bf8b2a46f62f591bca36b17bc8da91c323821c3c0f983a306460f442f791c7237e268c2ce819f06ea1f263e491cb90d6472642a86fea38f17dc2f7884d043e46fc4aa831107ee1f6c43587c906ea47162b1908aa38717bc1f491c1947e46fe2ca91bda37245ba8ddd17d22dd46d68da8a84a37320a441591b790be1bfa8dac5dd0b2a17bc8d9c5fd236320a4415885f235f165437f51ad8bd21cba8d5c53b22d546a61ec90558bde41528ccc59d233146468c886fca34f06340c28028a34b179c39751a3816e07f28d0c48f0ba9467e2e884dca33b165481c86e319f9466e3cf8869040616d439b51998366181c37e5055a0aa080a8cbc5a103bd45de2fa875322ed46562df85c1074533561018cd507ed464e0459074a32341c442b518f810a01fc014518d8dc61bf28c5c86b0f91462635791829a6314e42ec90390dc634c23cac7950f91461e85b8854a30b110c408c86b102215a28c1c6f30dea18a28c0c72b0e5a19e432086a2a2ff0c8c1ba517da1ea0fda8bdc5b51a6915662d085588fc31f8c3f0517990e2200e4238802a2ef1c243a551758dde179c395517382e606ca8b8c3e1082545be2ca85dd0bf9441e2f5870707ae441a82cd059226145b62fb83ed208545ae0c58558a2d3166437f45f98b2614742fc516781e641928b2c53f0ba9458e32d8668a2c340bc014515f8e161caa8aec63f04a945662fb9158a2b7164c28f85faa2b30f7c821515781ea41928aac5dd1a65454e0788230a22b1f6c3ef886b10561e7c4149115040545462e085d30e5d453e699819d105a080c3d4c7e30f5145362e9872aa2970d3478c51498f46451e1ba914590b61f2a8a1c5dd0b2e34cc0d99141904a44fe42d8790a27b1c3c395513b86460e8a89cc7db0fbe21ac415879f1052080c2d585fc998f331c43451378bee0fa482151358bee0fa44265111a2221e7a899c049031e007c06d47118a7e1c4436d51318bea1c4c1f68750a25f03cc279512d8a7617942ac512b8a761562894c4290aa9449e293848f09ad449624484dca24714ec2aa5121905620a288fc67904ed44760b18334812f415c0d94095812a003404b511b8caa446631c8668a22f1a9436451158ac617f2889c6af0d6a18a2888c86b1041441e2fe882110d644064348736a1fb07c407282149a2b164429c8d148f9f1f8c3e750f5905220ac3ef50df904242de4358868a11f04240fe507b8bde0f4439b503583e617dc82183a303520ce269ac5ef07b61cda699c5970bf934c6839854a9a5b17c41e581ed0405347629c858b0a9641cc81c4d158a9606cc404c80910ce1e3a687c3eb0e95341e32a87488f4f20ac3d3479990ce1e6267ec6fd19b720a4415885e99ab1e7c663c86b0fb52ca61e78eb2964b1e7c4358796909b069482148318bca10a42ab47ad8b3a06da3c9c6610cbe161a3b9d0e50daa009c3144247847a1984592400582b233f41238d15053e00123b4c04901b51d6613e86288c0f217c252c82b0f2505ee05180d281bb056c3d54005848e34540ac8cfd000a33541318d0705ea1292002c2471a2a056467e80dd000a214c426817a800b00141238d1502b233f43dc90b71a1e0ba4252cd2f21fe40d20bdc00502f634740ac8cfd04661eb43e18d2f0cb6181469a86350da2092c001832a800b0014695817b071234721a3c63d165109de31c86a2848f0014695817b1a3a0e240bd8d1d094a34d4368815919fa18d41a38233048e343c3ac8d0705b6181c66a809d04ee1ee442987ad0f860cac001824b052e4404698475982f6347400283711a55181e16882dd0ed2343a302c63b0ccd091e0bd8d1d000a34ac1688246894b34bc31d80051a5605ec68e86670cb6091a124c12701a5091e1b88d06800b056467e82471a1e0a4c002424782b233f416982e51a2a03761318d06800b056467e8233000a214c3dc80dd1a2a098c68382f305e21d62002c17b1a3a056467e82330f5a20c4123824905b20b846838d330cee194469083f9000a34d4302837d1a620cfc252824a800b08cc1a386d1000a092a302c15919fa08cc3024249848e1f0c3d6815919fa34541318d0705e6092481a460586fa0cfc1b190a919b509260bd8d1d02b233f411982491a6a0d1c368824b0006181a124c15919fa08cc252884d0495091e3e1875b02f634740ac8cfd04661814123824919b60574303c38d065509260ac8cfd0c6a34d43188d310c6e34b412486070c0608cc028855320f6126c2688cc7013609cc3de881f0ee602fc8478d1505b20b7c6838cd500b63484005836302ae065a847c15919fa098c08590f51a0d0016002860a82f705ec690484f8cfe028c15e82868f6f02b42ea40dd85c21da40ac8cfd04660b7c3db40d981b2003c06e47d584821b5c87e82608f6f0d4466a44278482109a3accd3319aa19dc1a84671907e1f5221fc7090e55109e0b1835d2165) (q (ReplayFast.packedGroup 6 0x36a8a1c685050d44e6029864b04b5449666d8600a22b208430047498e121d22884c48b09c543ae3ff84e2a1c7448c895818d0875437624784f2a18312dc2ea50b180161dba4f3c77b13cd42a602180470aad42260328586a0fb12a427187ff0fe941b62f691249a3b0d0c86048678b42488a217c53b085d17ae2f5914290cb17ac89c48638bd6445242dc63321d5216611b90dc90a717dc83e48478bd641b241fc5d91a3920ce2ca91068ee709043b9482f8bd6456a415c75322e1207e2f5916e903708fc8844351846a0d4240cc2672111205e11b90b08fc708dc8714233846642a2102c5f1040918062f58600865708e41954273846e09ca137c23704dd09d611b827484e308dc1384423882e108a212c4170849092e119824a89cb17b4272454b8a72152a2a3c5390a8d17fe2f585fe8e6f17bc39b42098be20822100c5f10401081e2f882068e6b17bc39a473b8bde1cea274c5ed09d1138e2f684e289cf17b427347b58fc61ed22dbc82b0b6d1fbe41587ee8eff20ac3bf400b90a6002a3c2c8530f091dae429876a902b219440a47fb908e1fea3bec8470ef915a642d85689027216c42c47f790ce204a3f6c8670fed1f663ec87ec888f207c2234777903e1dda3c3c83f0f0d1d5e43187568c1720cc3054815905e182a2dbc81b0b6d204e40c85b68ad320542b447ef902e15a23adc8130ad1111e3f7844680171d6c00551a98e0e07b48d445f98bd617e291cc1a1040717c410145fb8bd617ea91bc3570daa48d60b283389507167c2f28a82a467069410b47398bde1ce281ec5f1207925462f389509a0f17d468352098b46482288ec24122391f5632f87d4893b00f424e50938c92424a859c241216543861ad90e0a0bb17d482e50678be6419a12dc23b04b5096611d8258886f106421b443d883210f236dc53f0db505a62a0816884ab08ec12a4261847a09822aec53b0ab9155e29d85568ab714ec2ad4499883a126221cc419087110ee20c843a89e717cc279445588361152143c23f050d13d62f984f489e317cc27844f78be613da27cc5f309f11d462fa87508e9317d43a4474d8bea1d3219dc24106750cf6120833c8673090419c433584820cd219bc241066d40a61209028843717dc10d42158bee085210bc5f7042d08662fb82188e9717d43a5474f8bea1d3a388c6f30e21213e11f884ea14f08fc85350538bee414a918c1a303b908762fb821ca45f11242948484a063067c2cb85eb036e4504818522d891e136a915d1870df948a6020808ca44f051404a41b580e606d2912c52b08fd254629d86eb12a1341e37a8d06a447077c0f18183231d43f62fb90fca44301cc20f847ea43f151462b521d862a1b2290dc63f0cd1486603983150241343e2fa87131a1d34ce2f58d33105320a4415885f23d945562f5915481cb03940758028a42f120423f863b0cb2199a90ac1a522d917f62f585fca427167403d9211836e181e30386fea2bb17c40ce8202950b08ec8ae477b950a0ebc3bd91bf14f5331e66383f6a41f05ac89551d18b1e4742906c70d0e1618a2905c52709a91fc642d87f08f3b1f8c3ce514d8b824532904c1a5043e022c0ee520784ce0dda880c6ff10aa21ae43585ef22011f0e42987c2a4071c1c2f79202a40b02dc6b348698bde1c1c37f885510d621a4901c3d70e6d48062f5859d237245528ffc13f09a9449636284e30d1a4492542d1bf150944be2fb84490a5244ba8fec42108bd47a62d091e8a3f702cc25751f9819a00a22a4c5390a9115560d2821f0bee0f1c078821a885f1554541842f0d4534560b98d14a3ef07a418991f5a3e2158c1e78cd58be233528f8c313079e422a8e6c85b10b21bfa8cdc5f107a60c4c8f88563239a466a8f9c679230547c61e991ef8626422a8f6c59d0dfd476603d844308b946ce0f491b2a347178c8d151cb8d96216442d8842a36740dc3cfd1cb0f3d45ae18983f68f9708ec1b4425786d2095c1b5477b8ef647648d983cf03d20ee453985f1207a06843cf87a310d6216c3ed88550f1a1f2c1fb837704ce1bfc37d87ad0b12163c36e89a322d62a3a3b0c00b103e1d828f5c5dd03d2453e2f8914ea3d31bbc8b551e78c7218a28f2c19d0365478e1318e928ab314ec2f38558a3c307dc24985d4a3bf17c48b7882110d61e7c82351dd80ea06da81bc5f107b640da8edc53902d6152a8ecd1b31509095e0278256a36716542ee877b0be246ca8ebc37d03b547562d1808b02aa054c04f80db009a012423f91d38b0607728e8c3d1211546ee2908fc0a36b1bfc354899f10b944a63368ede8f031f8c3c047ff90d61ffa0dcc04101a506be0dc8563035d410e89f87dc9e9f14e42c781770dc617842a54a838a7644a2540c0b70a06047a418c53b106129fe2cc80790886142422e4a6f809a034a4cfc6c9108b211c422477ba36a1dec8df8a3e8f2317ac8dd477b8bea1c3c1f681f307460e941208791237e237c3bd83830506410c2c281ab035244c401482ef0d6a0b5c1748219062608c47d68f4d0cda199c31f80871dfe21361328d108ef71c3c1f691bf03e60e8c120879111be0e942fa81a5109a087410f80df12aa0c44142810305de2a3489885710aee460c287877b10b6216437f86fb0b32163c36e8a87151e179c4a8c42f0aa91dee3bd884320921b2c1dc8a8b0d1a29cc2f486ed0e5d) (ReplayFast.packedGroup 6 0x15c489553c7809201342ab53c581da052a072d3a501ca121e9d2821b043206ac24353c381ce03b4014480f8096203a9e0d1890e994efe2cb85fca77b184419b53bb84464e12926c4210bb241a43f6924ca7731c1c9aa53b79d220e3473e53b58b9e13529d9c3df03e60e8a9d8c1f304314ebe2b9858309054c6698c9238a75b40fc66d9154a7571d4c39453a988a203bc279531fa63e40fa9bbc61f0de13826704834326ed3826704834b1ca54cee901933f26754e9e177821ca74b07bc0d48216a47707bc91d53a387aa068482081ed0f9a1e9c1044f4f835245623e7cf4f0f9e41029d0c2790595413633c904ca73f17a49cec6a10e594e6e2768532a733010406a53978916139a9cac2e90591466636e9198a4ff163c93f537ba0824dec953539384f20e7a9c8c70f07454e3e2e7874ca71b1aa439c538b83ea0ce297dd1770e121bcc39592fb0e59492e0d5924aa71303c410c459182e616440f48096a70f0f74209538587c64e0e078821a8fdf1fbc37f538187c6086a8c2c5ed23094dfe2c792929a2b17840cf8d14a0830684820537d8c3e1a8a9bdc7a70f994de61ba87cd0f4e48e29bbc3411c0141061ea9040a6eb0c3c7515373a1561dba9b8c9730a6a3f929b7d36f053e0a4c1558d84a6df4dbc6b982991ddd4dbe14682a51ae14db630c86f09eef369414c8f76a6d7013c9b4c64904b54d8e2ca9362812f067404b915ca6cf014487953658b5217f29b1c58f0b3a27229b0c47508ce161a9afc6590cae161a9aec5950b3a16644df535b8e521c2c9acc6490de14d5e3f684aea64f18ec993514b85260a7c7bc4fe79fce0d148a54fe79fce3d1a9aad08f0bf5203e32293548f9f1f3c4075355858a096a9a9c19f20814d460cf81b2a69f163c97fc5df25fd15262108548a69b1bf49a5ccdb0bf54d2604e826ea68f16ac2d490549fcf0d047f3534587ba41829a1c279058d4d0613c83a6a67f1f3c43a533d833e466299dc3d720814ce68c39202a66f163c99ac6e3245748ac90153339a7e333c08a8de0a603148c2ff518182e206ca847c86b104106660b98e3c832706640088192908f146405b88468bd705cc2f54807820641923cec70907c24c0489e454b8e120fec8c091770e561cb434b8641230506c60ce81e90b2205cc2f081b10a96201c407909d0f3a423c10052ff8dc64a4a97ed29920ae40da975d2ff25fa4bac8de8a8ea66346e42fe532f8096034a996c82920714bf697592fd25fd4cae0548028a5fb4bf44d193298c0e4a62993c6390e514c961c483c0a64749d44105321883a175298fccdb20714c761ee840ea63717642fd5319a22240e298bc3a10e71460638483fb23021d3298ac48f09b94c4e84e92a6a623161410e530f80ee49ba986c6550c7618a2921c1ed24854c2e81c930987aa07b4410909d24714c1e3218482a60b1f348a287a722f721bc8bd53038096096a97fd2eb25fe27c2980c72d0c8245dc8f9874ca5ff27bc97ed1b920714bee32086f0a5f3190497bc6790c514bd638983a2a5e742f421152a581c24a9427352f1850a0e92977c0e104014bb60068260a5d74bac4d08597151d4bae2c8858b134540c603a90308f67092c3ec87b2a5d31acc3568628a5cf190c21d40f983e203e410a503783d240da972c1e904054b8e22a85868ff706848d445478bbe41a43fd8546a32346442a347ef8fde217a955d2ab04014b861e090a10fa54b7e24984dca5bb1ea4430506ba0d617f296dd1210bf94b6604f80d2a5af1c4c3a852d58b021212828c65920a14b4e384872ea5a314a4967c44909e14b362d884aea597204c37c52c9a24217fa963c5710b0a0772962c04d08714b0e2e884daa583013495fc64708794af621e864309b54aee10e80f781ee03f401452b9a5121cba95bd1110bf54ad62b7858303c14ace24784f8a563192c87952af8b0a078a956c1a503c54aae2b384e4a55313fc88452a787aa07b491c52a58b660802951c4490a654a8623f841f0a914a7e33c86a2a53b1e640fe529b8b0213e2255c0b709554a660cf9172a52f173c3975295900621c439c5293a322152a948c04d08754a3e27191790e694a36838854a836306c42a5528b8b361b742ae841f08bd4a262e784dc8e971c4c3a547a590061e92943d20d0ba9476e36e91daa50b1aa439a4a6f89aa027c53751c78086471a255c5e30f321fb40fe85b309554a0e02480d2a5031244314527f9e9e1b8c8c8527da09e1cba93dc4e324f316c439a527785060e9293ad09d216e45ee8bd9036a4e70e742ea52719a6a461c81f475b8a7212142408441083e1d6c8388546a4df181c0db526d83e60872935c01f031d49a634686c6a41f1c1c39b46818dba483a277c68109de1262933c44909e549963848754a4c7124c26b41b7833e06da930c44309c9497e0238438a4bb15cc10e525b87de087292cc4910ba9495e04f80daa4ab03d427a525381ea054a928c5dd0bfa07a4410909d04012c965928200901b437c2fe47fb8ff62032927c5d90dc641ca926c8230bf51d9e27186c50ece2122925c1a9005149262e884f8a48f165c3005245816200a2921c3d504054906323843aa47f123c278523d8b661392839c5fb20e6152a91dc1a902d1488e2ae90d106dd182e384874c888f111c30551718c7a10ea8b7c59f2255202640991ec836320240d8515b8146)))) (q (q (ReplayFast.packedGroup 6 0x23948518003056e24341b88fb304c63c9a486d1770de61bd43a9870900f61cb446a8e2521461cac472869d0d421bbc3a68679280643cc144833f07e63d847b18eeb007e18dc4869324800745dc37986f50ea61c2403d872d1c4a428c0018f4b06e23e2a001d1770de61bd43a9870900f61cb446a8e2521461cac472869d0d421bbc3a68679280643cc144833f07e6000c1b88fff9ffe3c9a001cf6300063baa7ffcfff000718dc1c683c100061f4c3e890ab217e092c00082749c4b08f4130801d2089000e3048603071a0f043e990ab0f86092c001832a921b1f4c855824a91cb0b041b0840e80f7235419191770ea61c243a68e2500f6093c8c488d500f60c8c8ca85d70ea624341b0840f056623941c49409871a3e2a486c07b22ee1bd419191950bae1d4c39482bb21463bd4472cdab11ed01ee2f388d506461d4c384874d22ee01ec33c87250d3a500ca0488e480f723548bb87530e121d3439486ed00f61abca01407b91aa1d4c39486ed0dba0c8c71285e90bce175c8bb85710e121d3487983190826103c16482cf06f61a14051918301aa1ae409b813f242e01ec9ae851d0a2e24329aec9110a0e246a03dd35d000a4d3444d807b12214cc60119182a0e7162c8394e258bd2179c0108013047608fc712872505920b3418f80d49c4b08ec012801311cb0da41b6837b032123568bb86f30ea623542eb85e711ca18543788e251b5623a2712c23b06463f9a472ce2522ee1bd43a9941f11ca3bd61c4838d1f0d38fe3c0882c91cb1d4c8bb86f5064623548ca85e70bae3bd437988e494db088410b48e59c7e23949bf83432845239636e86e30e5229b447290449c7f36ac5664e25864623548ca85d722ee1bd43a987090e9a4f94209840f23e60e0411081c9283e4cc417483431c7e0dc47125331a83e36ac54d895b148a0c5499853e58ea61c2416b874ca56f02dc09048d5a2ee15c43a987090e9a4bec396867911aa08fc41584190aae0b5c7bed1770ea6104c20781c91e292356191839f22ee1d4c384874d0e5a19e42b892fb212a50242bb85850bea23544158f15004610742ea81f90442104c171821a91ab3df48bb87530e121d3439686790ae24bec84a94031dea008411d92b711aa1a849f252b786460e7c3a987090e5a3bd495b86a10ea64bec8bb85710e121d343968679212a500c77a8323073e4adc11d80211efa4f9606a8319058d4ade19288d69efb0c8c1cf91770ea61c243a6872d0cf215c497d909528123bd42bb85f51efa0c7c3508413044a088c78a823d004207e4a0582f89efb0c743a987090e9a1cb433c92fb22ee104c1128f152822235277ac32322ee15dc2b887530e121d342fa82890f3a506497d872d212a19e4a0d940328124f9477a831d0512104c9b78223205e07e43984ef5a2ee1d4c384874d1efa0a24a0c872d28364adc77a53e58ea61c243a6872d0cf208fc143802310553bd61c4838d1dea0a7c1558d9b05ae362a77acd791dea0a9416b8f009efb0a24a0c87090ea61d348bb83230f3a1cb4a0d93e5284e20ac11e83411ef9509ea0c83230f3a4f941de88aca7cb4f94472882aa84b192412a541fa64e199aa0cd41f0bd2179c2eb83230f3a1d4c384874d0d4a509454d9419152d50961de834506864dfc50654239b562a6aa10cd5d05263562a0fc5e905121d4ca0f91f3256e0ec41c483b5126e27ec05c83071b35507e2f482890ea61c243a682d7063a4adc1d88389076a0e3449b89fb0172362aa0cc5172831507602584dea3e7104c2078225070120ae8bb85710ea61c243a692fb0e5a42548f9479da2ee15c43a987090e9a0e7c8ca823f0d0a4bec3ce8f1508320b5c2ab882b0392103a95bd1770aee15c438487530bea03642f4940f25f5080695b8200a83719e4322940304b53c562b887090bce425478a5413a05e4a0a84ac5e70dd642548914f159e2a008ca0954198b2a1bfc42e940d908a0c24364534ba6961bfa998c3d51f653df679583711dd93c562f3870923061baca0687269b57165499842959efa3c5414b82951b553c5678a829d1ae93df67be8ef1055e361aa0bc01f032d505602781dca82715c4a019409230600749fe541191ae0ecc451540fa05e4f1c069540d8ae24f5c89186432811502e27785d4a70b1b3c069938503f1502601280272305501e3228254a80b01240cb5403802600548c15401816a258a9ffc6570ded24b6291851712594ff60c780290832155a9fdc05100514fe62ca85fca7ef176c2fd53f58bb6145c2fd53f3813e03529f8c6dd15054fbe05180d4836f165c28f80770c0245040db53ed809e15729f5c04f00a6155a4d6c9ad268f06842ca83db268e4c8e99185fca7d33f1409f8da68d03204c89f8680a67b165428e9125a24a1bfa418c59f150620c436e816b26794f9e42286c6a6af4d5c41145ad8b5a138a9f2c241047e0e7c47153e38d72417294ec7a1016e178c94e53e18b3a06ca987c59d261d1a062ce8681207d4f7e40991688d031a040d953d7a2464f5c895454b881245dc384854b0de61bd49eed0450e594f6e0f98228a7b344ac891816327af01440c753d58b7e17041d253d384f20b2298bc3db262e40da8c3c6fd230e1cd29e8d05327a2087442985d108a213ca9e8c583035613cc24b8028a79f13dc27a85830ba208729e6c59f10614f2e2cf8484a793) (q (ReplayFast.packedGroup 6 0x428c4729063067923962eb88e51b56231a472c027002a06446d5889b124605cc71a479d867a0db23b9c79d1056152c8bb84190c42184c2b887530ee64bec2ab88e51ef91dce3b9879d1056152c31086130ea60dec20788e586321a8a3b9c79d0e121d4c39585f51056152c20e91770aee175420c80150c42009c0118613003a000c37a86f30b0215c43a68773067a3c5497d86a311ca428c0fc819106ce3f942028eaa9fcb104c111808d090614dc35c89731fc93c56415854b22ee1c24310875322ea3c523b9c82b0a9600540138023003a45dc2b887090ea61dcc8ba93fc8ee71d4c97d882b0a9645dc384879d0e5600543108613003a1bd435188e504c2507c3b9840f063e02347aacf1d1aeb348c1328f588ee71884309877327251e7638487530e5617d4415854b083a45dc2bb85d50c26000c3a686a11aea4c941cd82d70f3a103c8ba83611eaa46227d3c89b118e34544914f559f4e0a7c78c4d758d4220ac2a580150c26436435087090ea617d4415854b083a45dc2bb85d50e561a3400a8621004e008c30986f50b0a35d47aa84110ee60e7c9c24f5581a6088c09e81f9081e1dcc1cf4d758e121d4c2fa882b0a9610748bb85770baa1cac20c8621004e184c00186f50de616142b8874d09ae13ec7aa8d7526de1dcc19c833d060a10441ae814903e61a949ed81e100e63dec35288d3118e22140d080b502421de484e87ff254a1ae448d4f7b8b2a3dec3004fdb908a209a7aac82b0a9645dc38487530e56188401386130e9a1a9437a86f31eaa1dcc19c840f22ea0c1446e88a50b1e178446f85fb1ef74f9c4134f559056152c0018753073e23647bf838b1fc13c4e2f385e921e53c0609282f89b1717a406d482ba2ee1bd43a9941f1055235e22b866491ab004c01080d29057000c11f8241073e08ec11e8f131eaa3f6c7bd82930716235c13183191f45152e8bb86f50ea61c243a6854b11aa104c207882b1e02507c6c58ef10d72506ca0c852d28461bb48f9838112e6074c7e088191ec9508e3a987091b163bc43a688d5081e104c35c91770de61bd4415941f283650642968f010a961ca4822942312e63f047b282631e65508e20991f323124f9409b94231ea33d4478382651a2d508e14f8cff04ce3baaa0cc5810ae25062a0dc6430c8e1ca2a0cc48308fa0514299524d8a224932a08d4111e1a0aac6d35411853e0a946c04f018dea1bcca0587290cf24114780540b8c920d843785403a8060a3414f8ef8a8073c1c1498f72a7cb4f946d0829f1af94f9615582a51e0d20ae38487530bce45d441553c19b5240a46a9539588ae108a46ac7530e12362c778831d11a93bc62f4869b0e59361e6778e7304ca396a46acd8b1b0e1d4c38491770ae24c9c00185810e9a3bc432388d49de31d4c38491770ae24c9c00185810e9a1ca432188d58d7214cc23e88d49b0f4f946c591770de6361c41593d5066d361e3a9870922ee15c499386f30b021d34376872b0e524f54322833d1f120064008836f080a0dec35c808d0a6612144b98ece9aeb35d414982ab1b0d35d677882991ae942568268efd0556365a826c299052636027ffc299052635ea7f1cd8f05563bda7ccc36f1f13058c19e4f499ade0aac7314d8ba2ee1d4c38493c08d5f1abc14c82ab1df51abe6c982931afd152e3a987090e9a1abc8bb86f50de61d4c384874d2306152c82287290c920c649ca454b8ea61c243a682dd0ea61c248bb8571212a4c9c00186f50de616043a68413081e0ba4130800d002e006403186b90a9617a49ea80db067a362c26f83611e5319143944d8ba6de46248f98533090a23564b98fe2800745dc37a87530e121d340018f990cf223547808d8b05d20984794800d002e1a6c16e80db26dd362e7a487530e121d347cc82d722ee1bd485188d51b160c247a84f4b83220db27a4c7530e121d348bb86f51f32428c00186791e0223546c58eeb05263d2a53cc127028213ca53ac00f003e064246ac7530e121d346c588d522ea000c8c482d71e920c8c38487530e9a000c7cc88d522ea462416b839f22ee1bd43798f8914ea29e42ef8dab14f53d2616e8f489f331d4c38491770e9a23546c587290dda1bd479486671ed53e1e2ca851726993d261c683891e913ca637a82610d5e3ca26c5c3711b153bd67cc82931e7d362e00191770dea1d4c384874d1b1619e477a8f871e02428c7d9829f1e4d3e1e6c58ef50ea61c243a68679000645dc37a82d71f0e500ca084f87a64e1914a054ef58ea61c243a688d522ea000c19f83f323120b5c77a93270c8a190c7ff8f869deb45dc3a987090e9a19e4191839f00061bd437986a31f12428c77a4f8991ae23648264d8b800623543a987090e5a179c6c59189063a3e226c5d1770ea61c243a6800306461cb48ca88d50e521bb499286f51b165046a0f90d92815362e6c591770dea1d4c025941f28173e1c1498f26a663008c00a80daa64b08fc3429331050d3e2600187530e121cb42f480d911aa1ca43768323232a179c8bb86f50e9a46246dd82d71f120e343338f86a313103c1bd92ea9f13253c4f280b714e9362e6c58f89053236e26c5c29b0562362a7dac4cb0a653d8e0e3808c9e53006c00e91829e031914a0190d8921b243414f82a71e51243678082ad1f6901ee32290d8800723548bb86f50ea61c2403d872d0e56) (ReplayFast.packedGroup 6 0x17d43aa8b0d192f307462e826304ce2ff459b9445196131c611f82870c4200a2605c01301b52c862fb85f507e60fc45904bbb987a0a4c5fe4b2b8c8a1924a324b2197460fcc5868b2118e22cac5dc4b2197460fcc586943b177651240e98b21192e2f9c1348c47027a302a64bcb0d0b8a16e4025836121b21914397407b809601ea647c13d045931c66508c70991718fc86b4c7f826e08b263ac67704e13006368832a968330045a4829f1681300615582a517b92e8e63a945118fe0fcc6008c5d191651c459b8b61161a170c2dc856d27ce05246538c8f17fa0d7c1b090af174632f48958c9709ae07ec2a284a11455323e13282d91839322e1f985f704560fcc6478b61161a171c2e285f7039250d45d183a303f60d4c64582ab17f951c62fb81d3028608ba600d45116c22c342dc856d054a30045fe835f06c242bc5d1912b197a310464b4c0184c609a460e8c01166d514663a8c86a867171c2e293e702864ff41ac9432a89b07b48ae524d8b324932a22c63f28814ff62bf85f70ada4ff2a20c04521b150cea19943985a60e9aa19c5f50bee0fc2a11c4a313d54e2630b86a2a39f152c85784d699170f3c4e74c7f97a231d61f9942c988b2c341904c4183f615144f74c0b87e60c825eac63528a12d3e2e385c520c12c365868b4f17a12c36586831928592d3e586831928652c366058b4f17aa2c341b08c4128e2102459b826917f9301e13e827b28de50e41304b57965e09a45f84b0d969e302c2dc85c50e5610241fe872f17662c3487f8bd516ae09a45974b0d969e302c2dc85c50e560ff43978bd5161a090c6038b5697ab2f54620cc0b289a2d3a5eacc0b169e3114a2c8c4117aa17142dc8c7507fa10243978c07174d31d65ea85c50b721caa622cc45169e51046054c4598822f545ab4b998cba09825abcb4f067e2fc4645835f28ca2e6415d82c516ad31066058b4f04862eac2048c3097ab31045a7836118622f525d5cba704c62eaca2c8bc498832d3c60583fd06c615fc2e3835702d20d841bd86ed0e3e0b24167823f2712473ca218835060130c65fe8263183a3006a2c8cb097ab2d3c1ab8c0b18822f54628945906e230025abcc310fce2d5a603c2bb28460bea5a7cb4f18f6516c32d945716392f8e26a80d4963b31145f1826916392d3e6058b4f057631ec6039445190d301ea1190ff05f52d3e5a78c44971f1ba43144b4f849e2d3c86a8c7a969f51941b2824f171e51d45a78c0718f60ae49c4883505f92d3e63a8c7f0b8617d42fb85b9169e137425381fb145a27649a38a2ea8eb301ca338c7aa8d324cc4a393471289301e60382671639519e239866ca8cb17142dc872e9817302ca3394650bea17dc1f88bba9817519ca3285f50bee302c1f88c46981751a4a3394650bea17dc605944903a60fc46458b210cb609a45f3824f0ccd51ce0e4822aa6e74dcc1254c0ba8d2519ca3285f50bee0fc460582671642074ca245469a8ca519c2fa85f707e231c2a33c5c70b8a09e41d3946706b6518aa33d46728d151c65848269174d51be30d825f0051473e0208063011a098406291cea8db196c130546b80c6017c17e546984f231ec16490ff28b5519e2e385c504f20e9c1ab9462a8cb171c2e283c720c250d2a31c5c50bea16e4a30c7550e552df62fb89d514ae26640b98b7ca8bf295c2108a50a8bb03845b354358bea17dca1d9431a86a50c452d545b988a301c1318be2a8b3196ca2bc06304c1515633a8272a8a704dc1175211833a4842a28c0370495513e5d58ba704ca2c22a26cbb3081231725eacc4707f62eca3ebd0c50fad2c5e1ff840117a12c465868c01162e09945ee4b0d9622098c1338b0c96232c441348bd4a897323c2058bbaa89317dc115544780860242a1bc03503f650daa22c4031771510e6288c1304c62fc2874d0e9102d51061fd83fd17a150fe22b852ca87b50b46474ca187ea31125e6c6a90a162f340a48ca0a8770f442fa85f707920f3c5275373a6e602f29a0c5c70b8a17d42fb934107e150e600e8628a86f431405e543587b60f5c52354338bee0c6c116543187aa2af2a17c09d04e550b62fa8754a71317cc2fb809f271150ae33b8272a713048c9c45429820e0352a13c0630051508e32a85f30bea19e435d541983d217740fe53fd83c208aa9f9c5950c014c6e2c5931aa7cf17dc116538980be04129c2c3650e5d4dc61b0872ea6ab06841ed930506f14c961b4855306cd38c69928e3106963c3a992c3430682386a943c3e3250d4bee221850509c94a9628584e6a50f088c9c451f3863a089420651898daa0ce28bbc04102464fca575c51715d53f96280850715d92bae285851d15d53e9e2f492869efb11cc31e804708793c560b080a7005138d62c9860091cb1664965482b90e221cc401912109c615842fd47738b2614749aa474d808e18f4239843a8a9719fc32282bb0d450a5615c804b01b5000e8bb86f30ea61dcc394882b0a96184c384872d0bce1bc436e85e90bae000c3a6829506f636ac7d34295881e0c642eb8015004e008c30980db21b20b5c9ea833d052a36ac46f47738ee617a4415854b0c26188435191770b82239420c802700061bd437987530e121d3485186b90632418c209833d044a50649b848e58ee617a4415854b0c42184c35187730bce20ac2a580270b82000c8bb86f50de6))) (q (ReplayFast.packedGroup 6 0x3da637983389ec703d435c84f69ea31aa428086c6933f1aa439c899f10e13cee2ef85489dd7187411e823f0c461aec17d4d3b8bba4c8a684d0831fd910fe3a9843e9977067c8c04cb78b3a477264ec59d24dd325e2ca924e961b19fc5864c87847a51ba641c50b1fc9317631d883498b3010c7b14c558bb241ca573c64715cd314632a90a294db0694536429581460a52627c04509bd30c60d28c3098970d949b549518b3e2542623c707079a1cda622c70f22e930f61978710986f17e428e8827108a1b2a618c22122b130b629d90a489df141422184e288ab175405584ee80cb019423284549827122c83e4bf583e617dc38785e90ba92fc60f9821497cf087c0d281e321fa463a5eec48b25f52f661f28002975f106420d861b0c26167c5d74bd19f260a347e14bcd87ba10325e4c61b0c26199a5ddc0f509e52ebe333847c975714ac5904ba7a0263f0435f90149713174c3964b7d9a763da41328f3a96f3176c7c348199ea2206477582691a112dbe20c841b0b46120a5b3d3af20e92d867ff8fe296af0c7c20a4b5384860ab43574b3d872e175259bc70f0e592cae2ed84ff09164d5c98d4b218832106c58ec08b162f168c23f4b0d856e1a8a40dc0a310352c26074849709e52b9e2a9843c95c7437c9014a778b5216d48a74a3d8b3a21a24a7c94f051a0a7c5ec494f97ba0a4c61048cd87ba213a2e1c22f09c2170ca2d8b11119a10245d548cd961a138464b85c3919a13842e1822f163a10244a748cd89c2170c466494f974e2c245d948cd97fa2cdc1348c5c8b8708bc2e184e1175610246188c5c8b87516463d457d8afa0a7c1568c548afb2f741538bf4845f13845908b0d13ce170c5a08b1718a208bc53b8ba3026e2c445ab943b0cb60a3414f82a7065e09845ec8bf5003a0a148f3422f89c22c3459089e70b862f741498c21045e0b9458884e1161a2c844f385c316822f741498c21045e0b94a2d88cd174508be2708b0d1642279c2e18b4117ba0a4c61080a3055a315458b8c510b8e17141d18a3d065a2b8c1178ae7231e2c741aa857c845f13845868b2113ce170c58b85c50b8e0e8c5a08bdd0526308405193e7045d15f65c48b210af615f42bf85b90ada0d5c8958c59129e151462584cd809a190c266422f9642138458689e70b8608bc5a0857f0ada2cac1aa81b903b92cae58681b90afe15b49f381e2845f17dc1178ba2962f17d42fb83f1286a28f2573c5f704562e8a571c5f50bee242c1ed88ce94ef170c5868b2113ce13849f38ba2947b2f9c14f8c4692df313c5f648cd8bee074ca2945c38b8623324a7c5f50bee2b9c572934714ad23365868b2113ce138459590d90096013c02293fd17660a9459e45c386c2518a270c5f50bee1384466894f063a170c60983f08b872c34590894f063a279c46684e105a650cc2e1494f89c22c5c62245c3975e0a642e148cd89c22c5c27082d3161a2c844f3942d17751dfe1498c3c89c31dfc270943c8eff1384a2545c3975e0a6c1498a3c89c32c8458685c70b8a17d41e3894f13ce233427082d516c1138659085f5129e17cc4668ae30bee296c3bf84e112de4f9c53b44e196de138459085f5129e17cc4668ae315d22c344f3850b0b862d9a270cb210efe253c46684e10bea17cc5718ae9161a279ca24850b0b862f040a3944f143a2ee41da8c131579170e2e185b9027a05245a982b1055632748e78bec96df2c844a788cd0bea2c344f383c70b8e17145b0c3a5157a0ed450e44e18bea17cc57182dd05b60b445b78c37289213845d78149185923364a7877f078e2c842e385c5119a0b7416d82d1074a2dbc61b9439179923364a783c7164217cc2e385c50bee0f6c52a943507460e9416b8283119a1aa464148cd865a17dc59088cf119a2c342dc856d18260d541ab912b16c20c842fa918f0eaa2fc25b0c5f704562df253ec3d512c929dea2e82d5175d29262ca807524dd253e4a78c8708162ee24a7c407080a2f423bfc3c70b8e17142fa826d074a514418e838b0efe253c4b0c3db15a1253e58685c70b8a0f1c13683a528a20c741c5877f1492102c4a78299053617cc53b89610a162d8253bc52316c1253e2f985f5129e29f453b80e10d522de41718cba9493171c2e283c704da0e94a28831d07161dfc58685f514920f6c53e4a49961a0a4c14d8299147b2e9c59e807b17911dfe1828b0d0be617d42bf85f70ada293c51e8a49149a252414d82990a161aa4363884922421dfc819899706f62d8420581e300e604825b0c5f3194e32dc7da8b60a8a3171c2e283c704da0e94a1a54498be617d42fb8a5b15c603844b754398be617dc1ec86a914a92f362f985f50bee2af45238abb156e03845e6895c99430d641d14b2196425142628c5c70b8a090411f83a6983b1a2c3144ba397660a7c5d34b2198a22e8c1f985f7191e31445d183f3161a2c8409c832096432c845d18b0d1839304e2e385c506a6304a60ed44f19162f1206ec0dd0655304ea1c83a297e330745fe8265166d2cbe5f88b2f04ca304a590cc511642171c2e282d905a20e92584c26916113146650944916420fcca1d8357070631440e98bab97562eca628cb570cb617142dc90a30e5d2d5e5ab8c50a877171c2e2943aa8932c842e385c506a650ee1d182e5074d313e14f8c4e997b317414f8bfc996321941fb4ca187e6) (q (ReplayFast.packedGroup 6 0x12a625489bf2a9e2892658c60722e512a62548385298912a6ab584a923be262a2f5c3bb0ef512a699685eb23d6067451186ef0bce416c25486a113d20c341e78cb08953179c377905b0d1a287ca3785db0a2e20844118825213a1fb489f91e502d6157420f84a90b6640f22f5c19d2a6640e42f58821213a34b45035533aa660674ab783ad1a5a0ebc4f4909d1446289c41086ef0bce1c24a37872f0d42287aab7ca0723d70f3c8f5556d875e2892ab5c5950b3a26fa3f9c7f322d155a6039816b03b5559e0fd8d6eaacb4ea4425556385fe55860348260aabf190c3209122aabb01240c8555b8636279aaacc31b0295555e2ce87eeaaab4f341b18a82a1bb149c86e54cba51e0b1a55fc51d0a162afa8e6d3c302951b7e87784dc8d1f49bca658443239a1b7c347555380be00a2a65c59929954d969b287369b4b07d46d251638c7e458aaa8c0e702954af695e84d6aa9f54e4823554d86ea0c8caa05277a4ee00a284fd09f0409552e1f59082aa93184c01455478a3e0482aa2c48f0a4e136aaa1c3831d8155061f59392aa7f081c1fb80df060a054aa9ec637049554ee8178498aa7320243d15537a78e0352a9ac43121524f1c9f58054aa6716541e9819d289229dca98c8212a424152a97c5750ba954b629c87eeaa572a0c214808b0a56485aa94c0cf02a9548e0d09522aa4f1244142868aaa470dd43e691210f4e548aa92c6fd10aa217c84e91212a4740f4a90c5ab0bf94d362ca934caa3f0fac830551d9d4633d41348e62a10709e49ea481586220fda355c31321051a3e34788150d5552f60d394bcaa3751e42ea551998ee310c0898b729beb369c68d81091be9545e58091e91565545615c80d6aa27204c8bd55118c8610da8bcc4490a5245e25c7c6ed171d543e37c86cb0dba1a3482d550d8d1a472aa85c4890fed542618693568ffb146c05c87fd29f947ee16482c70d1a47eaa3cc71328f2541e1d295058d121262834c50320d14b2e96583f6a0870fdc82193e0a20b106c8825503901245ea3fec11f0f021ff2a80c70f074a418c14286a28a93177c2a4907110ae45a2a7fc779023d20f636e92dc8d5720f435554d58b3a0f4ca6a54fd8a3602e434984aea13f427c08f45658aca1fdaa2dc31328b553ee40487dca9f3099c1fb54f78dda1ba488954f58dd61a7439741b38b3a1f6c3ee918b102644fc1ba903f069206caa79c52920bd473628986c88d8b1b148e68842a9e30554276814aa9df012ca4954ed86963c8aa75c5c909f153a63c98260a9cf186c31286f726d51996309861b0cc953969af8664a9c7185430e8666a9c318349b351b5862a46d2958c0532561537e38383d92201341e683941ea197183c86554dd86be536e0278258a9b31a4c36554d7a60a0f6c1ba54d58dfa2154a1ed09d216e50f2908c0752421534e23c866ca9a3013ca4c4f999f320da2a67c1630675533679282931f09532e28991caa993185431186a2a98f4d7c85154c58cda3ae2a61cfcf053e3d0aa60c693061e02e46d154bf8e1e0e9c1d188cd07fa1cb27f8c6bf1fe152f62268c2ca6fb18449be54bb853e3d12a5cc67f050d12ce11d823f058d12b625685a7096525861ea8960a5bb40fc96e92a6a9171d4ca454fd986863f62a5bc6ef244552d61a18f9e993b01d464e517188d645c2a59c16306aa0ce2a58c16307453ff615b93d49fdf3ebc7fe86c11fdd52be3228258a95b03842724a7d87b629f2a55c05f011952a632494a7857e435aa52c31512b5528e2b685d4a9431904321855ca93f0c6420646e18b1e166457844478dc2111aa4ec4ff27ed526e0d0946f22824f82a4cc64504b534d61ed8d34a92f03bc0a940d78146035aa4ac27f0749524e3248258a2f71e8c8bd54919026451481f83750dba0c8c1b5548f9ef20a7c77e548d88a213e2a45c7090e59522613c82faa4df177c210926ea90f04040145485849a0b3aa41c3d9241d52067ca829b203551fe1fe840712194a8e24192a309012c262248b08a8fb314440c547b89ea13e42248536a8f317d4389908d074951de18c840ea44744ac2cf9222a8eb14649fb53778c1e4ddaa38c23b06cd10be397859f085d51be2ed93bea8c71924397545da1520772a25c19d2351293e1e883c9149d4b2e96587dca38b0f4c8e2944aa8b70f2c8e29452a397472c37f5451833a5144a24d09d216e512269ac19f0366025c3c685b5216e34d2a29c1ed07963352966c5a9259951462ce88550f1a1bf41a793e0a8970f4c1fb8cd50fb616d4435544987a650f639b85b522b92056348868f102950ee1e68cc7188d415e1e5819d289a415c3d652118b3a4842a1cceb307163a028c8c5990bbe10843719190a86b110c7c354339e120a4c7ba53fd850e183c12d536b883614f42c353578d261b1a97dc5f50a76179c384902ea51f03140658028a46316840c19230a4df163c8c8526785ba0b643a84da5865a05a26a7cda50a8a353a0b4c1a302d13c0e78182ad1f79493e0d380708e4f501c12a86490e4d474e2b791d2a39f1134038518d811646065e48b6ea2f3121423f863d21e540ee2d1903aa29f163c8c650eb8a36145c280897aa14b22f445f8028a1071aa48da86c90ac243ac420507d8d521ce48bc9396a0e70dbc1b386d506793ffe0d3808303b93f961f493b09fc703d47dac52924cd3e1e38386a9251d) (ReplayFast.packedGroup 6 0x2092408c09723d201749fb81e910222b4c93b8ae515d2163c1ed81a12392427485b82090e72037c35286a929e62b8293bd1bf27ed20469fb805d15a620448df8add00ba025c04585a323d22b942c789051212560c38486ff10ba21141f5958124ee53644f3954104f20c6c1aa83531ffe532a93bc08b0b46560c8c981db034e061c903c84b24ed204604b81e923d201748df8ae51576163c1ea81a110221e7c104481180ba025c8df8abb07aa47a4572858f2392037c02e80970116168c0d091e915ca163c29c8add2b0617c48c588110882068402e89051212025c04586ff06ee217412e88452b02493ca6c89e70636481aac1c1a303020772ac0c4fb0a0255bc5704ad3a7ee0174569954315ad55fe3548a16a7ef017404b87910b1e285450d851727ee2094abec8132a491e468f48a18812f025c02e87912af746fc4de553faa7e2a92abcc6b50ea155d61da8abaaae746fc572556d802600940c74cb18b3a32c2aa8c7551889550e2f18daa8c0f40bc06d4097812e1d54aa14097833a484c2ce819d0f22017404b91bf19622b9204bc7090b3a07a48df8ad712a2181c1c28aa51d7205c433380970dea1954aa2c3c70ea1181e2ce82a902d6181c8f2553f87662aea8b7c6dd22dd54e6895855d0b3e4342a91c51d0a2e2b4a91fc64321e51e46a9183850f220174a9183852a7228542f48a1b1d7219b42958eb70a16285c224923f091e1acc62884d50856199aa9cd4491435548e02e8a1b2892548c1c78a18aa4728543778a83267a284aa6cc30929b14d960b192db809e065a949c3b9075e2a6a903d28f02952b9e0288ae6a3ef114c03848c58a3a1802435c6fd0ca72154329885e8953155c920912a891b4b6c3ef405d80ba16648f844478bd2033c35095448653115c223405d8952017419488c5091a022c8fb886b03d24a4c1e9837d19d206848fa9305240d4a4e1dc8ab2a29f33d473182651cf5267e014884b205e1754055814c90d7022c8fb91d702d628ec50083d3133e28dc2c786e3229e4a4c42a85a910d5267e2f38eb3011648c429d8a3b11864634387837d232615fc0d380291096039c81785d50626053424b84fb133e28ca8fbc3cf23d24d9451d8a370b1e068437f8855213a42dc39b87390b6a1a9435482091466037ca794da583023692246d1f7091953e62f3853b0bea1c3c42580290baa4bec055814aa253022c2f392311d6644a401440e9a2f203a4832448d918a12a402e83cf29f20df424654f9879e47a451b93438b1e47ba462c4a9118a4d0c9b2c75506260eec751831b0ef54d0e9a193472a46280a946c5952a72280c51c88230bb21b8c9465343a3d24d1c1c78a3896530c6c13c82f8918b12a402e8329118a2ca42ca85a301164d0c8c981db0b06068c0cb805108fe13ec892534380ba12a41948b2906f94c1e0d083cf040d2ca698383eb16514c1e2d1808b231a0fac983800d030e4b1c0ee92d703361ad41308595079e33ac43294f91cd94c1e2fa85a30e1e0fac9a18181037e0d541b183a3232a0e7c2e681f720b608fc14291050b0e1bd48c190a3260d4d0e2ca85a303ba066c8b9c3cf10ca45aa462c4a90652017438791e912a22312894d2fb2aa13ace2d181892a692316045837d19d2464c0ed85850312096472a826504d239ac9338e9291830c6c9a1432989520ca4512904707721e8c554881323d21b8437f47918eaa3b02329d0b722424d92223c75522510ca61948446891b0fac7594447a3be288c1c7c5d91b550ca625491e92a46477c4fc405d89521e448b9953f075e0f2c0f6808b0be2230446281a1254e4dec8fa87a10f462804182904b102645148f4932d06ea0ddc51b8a2d071e0ca429c858f0bbe1fdc2b486fd091a122c329805d088d54fe507904707721e8c54d881323d22b34a92c58f0dfd45ce8b98790a9ab36aca28c5a9220145cea2d95230952022c8b991e928925354410882d213a1f84a28852b079e0684a9f54d5903e40e45065451a3be2822a24c5db1b5545ce8ef89f4952b444440f47918f222a541d783ab13f12a5654a83b9140d218e7ed86c88f2312a48f483cf22e61e440f683af14461764431916a8f23281c1898790a2e755b456149ad83d205c404b48998d823ada254c9ad113212a44d583b9132112a644c89ad095206742ce95752a4a5354a2494510dba1e3450091e522e605ac8b78aaeaa4b2acc1dc8a3aa96f28041db89f0913326b4a9294b7132207a444c889b0e1e55cc4e683cf034240f48fa930529ae0eec3d4830506ee0c8c4d1887504ba09e439c83a70d4a07d417e80ed10964a3c12682c6a96f26b4aba8809296e45ec0f48a3aaaeb5494ab9c3eb079e0e0c75955338776237aa92c9ad2a4a26cc1d78990aa4b06741e7831328a633540f48a0e935b55cca9295332aea548c4d6557587d60f3c1c28eb2aae754cc25491b12ae946be40991aeaa4b54cc25495732a4a0ebc1d58984aa4b26941dc8986aa4716541e79525068a548aabbc0df20c955ceab995758b2a207c81c85fd131e176c3778a83131955ce41687e12ae60f2c8b55573904242748238986aae30c4c364556f88923d8aab5c241047e0e7aa9cc81f207228e2a37c82528dd54ce41493bf0b5652daa94c693061a1b2aa5bd53920794cb62959528a2df179c8b751a58dde46928f5c5e7296d34b650584ff1411))))) (q (q (q (ReplayFast.packedGroup 6 0x8948c9837b0116168c0ee9497063e4cb49b382592b8e112c241865b2b9e2c449af55cf8a82065aae3c22523260dec04585a303ba525c0cb801904c20964045831f2b8d57360458667275d525ea4b95c981160c7c11d823d0c3a1854ae3c6671031525e8c68225011648c418f932d2b92032c062928f220a3ffc4a885e72b8e21440458225063e4a3ca4b81a72326032c06291052786493c643920d0e5e1cac34c82bd0ea60ff435d82fea83316549a54b2583d22c94a0c54978a52525aae5c5dd28321e6441185fe840307a42ca85dd040157260458225063e052c91885e71d664f0aa63cb11298e2062ae3c08b0b4611fc24181290cce196c92753a78a3202e42b0905d9c7e047a3a5c3ed03e61d2c82e8585274d5716a5782cb09bd570e2c78595155d0f9e1f38002ab83165467e85f8aa9308ecaa48258ab7f0114adec63f04b156ee2a0853b032d56e67e686c12031493605c924ca70306941109380a8bb16840c4945cab6f1b5419b55b5834a4eeaad9c1ed03420f5410454db86ca536aad8c1d3011956bead782eb058d56be02794af1aff0bac1654d739afe35caad6c3ed03e6546e38985f52a3541660f9871320b146ae2d091aaaa6b167ca9a55ab87ae44020bec1fb02f93f5e34382869e473f5c1a08f2289cf1ffc85b84e6ab5300d40fd80bcab4f0d84a4955a580c6024aad1c1fb13d535fe14f82ad0556368a6b9cd7f054e0ac46b94d7f9e120a946bf4e579cc238042a28e56ab431e4c9715055a0ca037c18b90548ac3176c28c85fe89c7210442487ff224217fc30085a70ac2138aacfc161031d56761f9805c89cf49e427354538022003419c861904c1470614d87e2a0af0aeca4c4e3b820e4fdc2908ad69c3738ec1a68e1a97cf47040f78be687970f2c0f6859520ae4574a29909d02364452acdc5dd106556662ee85fcab2f04049df44e9900615842744f3b8a1a081610388210409293e1e78a4e8dc31654370458d8b1a3cea7ffc5a31ffd301e11e8c06a81f14eca074d1d8532347281ad56b20691d3e94d874eab2b1244345558fa16e520aac4c3d3295b1aa4ac451098d6a1c3ca7b832f24f9415608f80b322111e960d09054840b0384286958f0c0216ac2d38561040a1e94a5655938d72562aac2d2752b09564628f8e34ab1f14342ff82071041563635b84f8ab170fac96b5589a16e1ce2ac3c2cb295e0b1aac2c8210bfd444688885feab03013c12d556faade10142048f0caadf3c942058efeaab709e418d82ca9be3107420c84dc9a8b351408a8df0aa8b150429f8338aa631b7441f552f850602c2a95d06505c635d29dfc48f29194c8e8328aa095ab147456a52c9a2421e9c9df85ab22b929de2cb819d07b64c8c53b85ab20a948f69648872840f1ffc84e80e1040e08142b3923c8ca716543295515853e3cdaa1eca77033a1654a1e9530a9f314a4ab74b098a522c22a6cc04b2a29532e1e783f6a90f069c0f053218a7a4c82a29c19d28a551c62918600a7ef14742918966a7a714fc3785357848251c297fc08320ed4bee07a92af8a4e4aae24784f4a5431a8439751738b2a06848b952958a8214fc19e5277891e54bc27c51a18be64682934c4350aad475e3528441256546669e68a8302d646628b2c4cb097e13c207dc0fb290d45861879356a213123c2928d7509b61a949344f65862a01e468b445d80f211726bac48f0a4a4b3a697c6290e2a4592074c48b01c24aaa02ec05d1aea03a2222c6e3088a4c6a5ddcd2f1e660ca61328f6480bb03a42cc8097065201742f891e922122b940d085390fde11042218ae10a4e123c5dd510981d216649fb809723d203a402e8a190bb241ae56985f8920f0c244f347918bba41aca0c40e981d20ca4483852b012e44248b040e98652241c29580970b46022c884805d0be203a43c88ae5034217848eb805d012e0ca404585a3120a560c2958bab1ffe474c23f842d0052031c073814c8f2346fc074c097120e022c2d183290a56442402e85f10f22286c2ec81a101d2475e0b5858f0a721bfc3f78857088241c495040e98b1e22bc50d808b0b46560c2958bab1ffe474c23f86ff085a217c014912101d24c6c2858a1695ab142c56a51618b46022c1be91d72326160c0d1847f085a065a884c09706521684a95890780ba240e56b91bf14250ca602e890315ba241c884890300ba0ca4552919115c944a62bc81a722c14426483809723d235d622b837d298934c618d93d299b71aa494a910887430e84104499fa6be199a483c90706521d541be8ec0920f0ca402e890315ba2b5c5528a1b120e2b942c7817725fd241e04b85e71d66254404592310a7601741948add0b46241448487090bea0df412c854903c6069c01492fb120e1bec36e912319b6267ca7c91711e3a499c6ba4cdb954a2aec19a832527463f4c06f846b0299241e482890910ba2114ac0912929b2556a481d44900ba46fc50a48118b2a34c2222ccdb0df50ca6222832910211a3e3839100888b20442cc809723d2017493b8add15ca1084289844500e61fcc22f444580ba025c8f4927715ca204456e870908890de619183788a9315c495744458a2606842108539120e240c39985990be245a442a885d0a921fbc8c5866f108a05ac221844508be4b1c570868f04ce1ae4aa28376a7ef177456985fca3930e347444ad3a7be) (q (ReplayFast.packedGroup 6 0x10b406684d6abbb10b4043847ea57317a435092b8abb718fc4cf54db8c92536aaecc1f30e260fb41d255d78af615bc2c1857526be11a433455d58bca10a426a55d387de040c3a885cf0ba613e42c1821caba34dbc16389e6ab9f03dc17593a4ab9b1b8c9bf55c9a14e19fc3db8286ab8f07a48fa55b38cea026c06090d304e556be120823f075154ee29f833aaa5b166422185ed2a5953b60d28214920f0c4c48354e19abe042467250bda17a03029b9d53b0ba90abe157863126e5531e11e823f05f944a60d19128a943195ca4bd0850cd9525609e81270429519606c85e9205d50be008833c8f6700fc3d984229a0f1c246834e1b9c360d3ca765415869a3c3a9ffc3451e454f3e014884b2929485610f9214a75717a4350905a9e5b075c0e1858692fb25f479a862f1e5925f631b8631201d0f861f08002928725f42ca86ff10be4484acc8942a74718241d35387878e1cda623c1f3188d496692c8628988f0fa4831480d8b2a20346235075834e020c83a5311a6221d429b3c7610f794d8685484a8a69f03240688028a2a7085c8a9821c8c130f7414346038c063a4c206828d054e0a947408ebb119a358a301c6031caa0a4c1558e811ac60b4418e8e6b210e01041328ce88c07182470581fb1ac6012c3014609809e180e86c86451d760a6c1588e811ac60c7484340dd84de09c400080090c06182406e824aa69752842ae912b09a2167c9484c1d8a7a14fc2e485cb18394cee33a942ea46f19b431d923706ae1b54333935f0b3e1bc2996c2c309a24332951c2890d454a369b0866c9d0715cc036424787120e34741406d848e09840368586a3a70f749c94233855a08ca78bc297046535c614b8d709c6f005c00780909c430aeca224e199c320d2c1a683411c6d386670c8343069e3c5a70cce19068a388287dc10d1abd41f600b800f011935c6318824b0f5642fc33a83508d5f1abc158829b1ae1401e36986d706d93ffe02090869fbf11d43364fdd801e09ec86c4fb787de1ae408193ce9f43168c8828029010611fa7a9c1ef042903a63ff909d03d203a278cc08b0b46179421493cd0a563acc23f8183220a031c9314e39852e1f020bcc15d02f135fe13282691ea534c6951853699b7336c71183431e31336e1a583411c71325e225848285f70d748144165844a0c7c0b2938705f6059464b83fd27251e460068019032e3ffa17dc165192e46341bd95c9292e089404585a305f61e440ee81a30672184430c95cd21de23023c8c225292e572464b837b231a0bec0b28163032e013c46042fb819643ec3c84165992e0dec17d843f044a0c7c045932d292e57240b280cb231a1e440b58cdb15562abc2ef85a3032e00646988541037e4dfc36e8729101e531a66dd18d06f608941fe80e5148a2a6cae1875329be2aca3e7c50119b50bee1128c972b9246340b28791037e4eec112843f292e022c18f932d05f628b45318ac90f9e2bda17dc22502ca525cae4918d0f2205ac21f82fa8f23022c2d18fff03ba068c94742fba69e28dc1d98acc82cb0894045831f265a525c21f8c9706f6052c06f81550a5256d47d085a302ca1e4417d84130e3e0b3cad3940b21de192402786192b9a077217dc08b044a0c7c64b837b02964cb4a4b843f01be055429495b51f4256bc17d8d7e9f4329145568aab155e2a6c2f8928d091614e42ef81ed0f421fdc3838bd91565059619a911d02ca07723c8cc9706f656d40458225063e055429484fb0296037c21f9497265a3e8417d816b2b5e000c3c88961200d1e46531934f14cd0bee18f82250116052c64b837b0b463ffc17d879105ce43bc16342fb8116168c11281dd0346066c8e98fff063e325c1bd814b1f6e57248c695b502aa10fc9968fdd08d60bec163805526550bee0aa852909f6052c06f854b05f60f1c1f28fdf200f401c51d900b87662b42803d3a3159241f45654fdf949a4cec5354fdd890643bc40c4fb78b46314417a881921de52bc9d794149f434eac39482cb07fa0bbc7db8a4d14d60f5c7d04fb792c23e867d08fdd1f6e1afc1a2900a9f6f0d147db4fdd868a401a7d0cfdf1f421afc7ee528dab662a6a698c26129c21e42696c16103f1325eae4822501160c7c83a81db0346069c8c6928f02964f0c0c395af23e520461ee949e887f1654112808b063e4cb4a4b95c9231a10fc0d381a3251e158c0aa84fb2695158e2ec85db0bba28aa21fc22501160c7c2d181dd0ac6032c02782cf0b46022c11291930ac600340ee80510f220c7c065815509f6013c0b59497102210fa592c71f0db51e4612382610cb6120a21fc37b1032531c31c85bb0a7e172c2e695450de210fc39583fd14da0e8c3c845638ac60894045831f265a168ca4b917903ba05ac8c9837b063e4cb459285172b8d2c9652f8a2b192e27ea52fc5db2831158e9b3860d044a464c1bd808b0b460774a4b8197003209842ee8563063e2064877848109f650622b1c22523260dec04585a303ba4d9c308831f265a525c8bc816b0c7e18e431d819728ca4ffc233815302aa037c0598d310e524eac1fe93a50ac61e44408c5dd28311e463c889dd102227423c8d28d0b2a1e44a6f89f48f23165464b94df1419158e3c885631a5a56cc3d488752406142c51a47918a16145c52f45638f22158c59255c78a1628a29ffc5a30a82161c9d593fea6cf) (ReplayFast.packedGroup 6 0x20a4444488b97ba07cc44583e920c60eec46e488b903e209489f81f30bee539c0d2929907d2418c1dd888a97bb16542fb88ff11622404a4e8825227e539c0d292991121243e20e853d17e9224e2c2915291070bbcaec47f78b2a107429e8bf50fee46f445c47f78e264c842f383ed03e6165445d84ff293a2094413913f108a220c9369311034a1a943fb8893121e4a6445895091149243e480950911b9224e44895091115220e45d8595293a20b43c08825227e20843ff84ff0e264c842f3841d0a7a2fd406f8bdd272e1a9489885710b0a45b4b1a88fb121e22d494c90491126485444156358832106cb1a8133025611fab1ac533164208c2a0ac33923294d768818e9ca4f305cc8f2482b8bb6122c4158734a43357ec7f2506d82e622b25e4c6a924f12dbe06786a12ab524462998d508fef1c4c99083ed21051646a0a88bb0b22244428587f710424fca3fbd09d216e1fdc46583e7254e2282488c591282a177445d85950a1617ec41090b70fee24446998bd911392446a0a8bd9122222ec2c885dd0b2a142c2fd8821216e1fdc41287f1110e2dbc53f891296df22ec2c885dd0b2a142c2fd8821216e1fdc4888887076a238441687810c36184c59085330bd21a846f880b30cce48645b74b218b46106420d8bc908f924468c68911070e505429685e9164240562fa966496430e1ca0a89110a5a17a433282250c42186c35d831d2b6a3b7c76d8bc51d3658d435f871b1db12446a0a8225117616442858b210cca3b3a3fbc707250916462c888c7282a2f643fb892323d2597a3fbc8c70bc214e42c881eb0c4222ec2f684190c361aec49387070d524a1443688710fee200c422848b122e17a4b3e866526ba244480a8443076a14d483680cf11bd59f65d588850a1e48722c8d415070e22ec44d8591124e1c1c942880910dd15962f687070ac9164646385f507ce000c38488d3078e58d42f385911245245694c8914acf70f8c209566587ce5992b3cc59f2cdb179c20c8015004e59b42ab56779ee20a7c77b5675802a00740468818ace71d5477354159176505428596718b2a44929c1c21f034a4e0ab37c3c925955056a0a88c6acdb59ac89148a9875622a29c1c3ef2705555e0cf9556acd71bbc0c75669834a539ab33c0e1110d59963849634a82b0ebca0a56638b42179c2ab541592123a9e8df88b096a7091c75346af96a61aba791d4151e4548f691e9202acc30f8c536565f876623aab2ec3cd0e0e1aa439d561b83da4c6248dc70f264122ee45d891aac2f16842ab53218bee07cc99048bba37e22ea2adc5a10ab54b96b0b961aa53b07a494e92e4acb7234c8df88a0acb316e42dd935e971317045c456578e1e465439656558bce448ab29c13f01b1594600881f8ac9f1904314564dac1635a2813c35f204e0b1ab25c10b19814fe6671838d19cd465e1bd90df8316465a794c7070e6e437c9fc4325864a3ac2773c6a91dcd1d961b08f2921b1095e3e582568ca308d43288764a77b4ef412c514387c6088c2fb80f12bca4a1c9dd831d228617340f885730b0a01b430b865d050e0bfa8a1c22301e25794943831d05f20c040f89142ac93142ca0c56478bd246828d7d203235e21ba99fc3d7267e480a897c2150ba244bab22c19f242549ee22185070d5249eab21c3f30ef559068668dd2ac7f0bbc278563d87562792b1dc5d109a94cfe99f9352a27744ec1ba455b8316156ab1bc1a5043e44da3fac7f5095d159635485650e693e1e0d280f1042915967c3856510d956860f9916d07da161482c8218a1e358dc92f81da9eaf43c4ad043a986860dd20f2c1e507510bee36a82fa9a2316fc3454d059f563d5c1318f1a99f73444682826319f53e267c4833d06de004486c53fb8116464c83a81db03464feab1cc52b09b539361348e4cac6f014421c51dd8b2e32ea0e8c597033e47720dfc1d1037e161ab1ac023004e07e499056338c3219aab18c3fb000558be28c9030ac5b501ca128728ac5750949f684de8e971d2caec562988d619a2b13c4c522e1442e026910a80fb06b403e56258b42448ab10c04102724b62881c29b2c4100f601e9102ac470a248575621ac42393c34682891d12322cb0456218d1a585ab0fc061038a0232b0ec457098a4a42600c15d1801092604f8248ac1358246ae829b1ad5586e727829b1cb958662a28eccac2f0ab41498e8aac2b07341c25613808e4b9ab08c2990556393ab07c361280d583614c8e8eac170a64744560985620a647455607ac0a581c152828d1ab9581eb028e7d0532357ab02c28901b1580e2a2803d0ec7057436883490ec55806748885b8a8a00f4368834910b5571e18b95c68367067c0d955ff81ee214a340c19f0d0157f62cf8094a7db014c9f655fb846208b40d2926cabf3492c2c35279a4f213baafbc5e90d422cda04bc22b012d57d611195e4a15303c407293c72152052aaf9c31f044610329c7c1f30ba949ce1cd92728e9f4e3c3a755358dce1c3c81483a2a517179ca9a5261802e0352284c50924c141a62f180b720d106be945816b035d57c62f385d4abdf06941f4926cabdb17a493b55e9873e57a41d255eb808a076aaf4c1f523114e8635093a0abcf09e4aec505da0ba17faaa3c68b171d1a0e03b954689331a0c24c55e581e23f92af1cd7505ee4192af0c58108fd577e2e885c10a56))) (q (ReplayFast.packedGroup 6 0x34a62c28e82855f00dc1574cfb87da41620bec03502f9243e289890e99571654a6a4801851a2002600c59d26a12f761f09014979307fc1154bab8c66580a590c5db2c5d24b63188e3885230a4499d434986923002119c34b046500f6319803c92330114ad34915857e322a03dc2c500f502be05795048df3166437c4913833e5242217c5e7085d24462de9478921f163c8fe47fd861e1ff2480c5f324ed23e628d9160918b0684a6b47df8b2623122d5c31723ea0fdc2d587df22424c02479c04125b123c633a88ef8fd620ec34a4839809e0d7c26f4837809a133426893cb25cd000641b8839217e42aca2a8001049523b61338cfa91c3179493448df9eb23eb41338d2291b33d6478e82631f5922ee11f93a5111a31c400e80fd090d227669482651e49225e2fb85d50af2085a44ac92d125e146c4e1488d847e003c01180a9090d221e12a84df0c1e003c143487f9db63a6c35f8ed890ef168c04481dc900319dc1c682708f1f45b42c291308e7b0f7c07993b08ccb1ae4ae9461b87de1ae4081874f2ba61cf4988443f8d7206941f781032ba608741e9c581249108060cb8029034e219a0cec3dd23e5035621f819d07c20f4c06a88bb00ba080448488b11102165407081a124a1080621f819d07c203540ff83d300ba007401181051176080407083eb079e379a100c0d522e622120cec3d301aa07fc45d86210046186c00e86bb033a0fcc3aa805d020a37ac7739666833b188430d86bb07a622ec0ce96731215067645d80d50cca06743549316833b22ec06a843f0c42186c35d8665124e142c3c7831d1002037c100819d267a22748c6891290030f7430d801d0fef0984180478f924e165445d80d50cca5664410909d03d2225c4434665918e14be9a388ca87a710fc06a86650a5e0f4c46381a1079e411c3d183bb228a553446f43d38a5e199406a88bb124e0f4c9c688730f4e411c463452f8cca14bc48446658a5e3a9c8b980d48a5f035429793470a5e10fc1f091bf1195164605a811e8a5f14bc310861b087e0f8435d8927087e22ec35480d507ba0f6c806452f8812188430d843f07c21aec45d852f124e1aa430d86130cce3fe2297c40b0806188430d843f07c21aec06a81ff1176008c00e852f0b22089408280150046186c309934705fe09e447080d30cce43649f24591a68e2272297c59507c206b40ce852f2cf2164441495988b2319942f688cb116a1aa4221866b195615a2297c015004e008c00e91bf071e429221fc591087e23e445d88f70b2a142c3008821216e4a142d48daa887f10fc3a980d50b2223b429788f6840b14341e78204887f164447b8591087e23b406a852fa3be22b221fc591087e23bc45d85070b3219943fb816b01aa23dc80c8535115a56642978825044a44fc3c7443f8b2222b406a87f702d6164447b85952b32209489f843f0f1f4794446443f8b2223dc06a87f702d622ec28595cb164220043c7852b087e23c405d88d89003071c8c047f78b2203540ff88bb11ee165428588ad03d25664410909d0fee200443b8895175621fc44bc1a125dd22569e688f3115a223411481730a56390a43bc7f70b2223dc45685dd1176142c33290190a6a0894699888c900316544569599104a44fc41090b70ffe142c47880e910fe08945ec880111f22f244774801911a22b4b3c927911e51fde2c886211176186c5ec88f90d763b9a3c7c0d503fe164445d8023003a041443f80e11bd514be3328ede81ab164406a852f11ed0356297965b10ee14bc400889b2cb61fdc463892302e607cc48d85d7083a14f45fa89170b3a22ec9a88d150f1e1b743f69287110a140c06a48018a5e596c4008c3110ef24244638c472a652006297859111ed19ae400886f24f514beb2d85f70b22189430d852f0cd630c40d2887711de168c9b583e70ded21de3358c310b2a164445d95b510fe22b42ee85fd104a1fc453f466b8b2219ac4469201115919ae43b8897044619ac44b87f7112a1c3c00a822308161024013819103e6008c309934525d6034c86c8d7311bb1c7c1b7489587be07cc3128027112919ae45d861b0c2619ac29a850b2031236e89183650aad225e1ef93b12bea07cc43b86250e1e246c1d1903527aa0b9c16a840d06a61994b3a487791b607cc9438876912b1c3c19c83a290ef236c3fb88bb0a1621dc00a80270046007444a90a510fa1764818489591b621dc46e9155104a44fc44a9299128522568aa8825227e208c3f685dd0dba107429e8bf5122a035600a802301aa22ec24580b7095e1a343948533240a10246d6487791ba236c45d8015083a14f4013802310ee14343fb88972636208c5fa87ed112a03540c8888920d202dc2a2891091bb236c3fb88dd263e4eb445f48dd91b6107429e8bf50b2a22ec44a949d104a204c2ca86fc91b71644446967911e641b42c888f32072209489f888d0b2a4d42445c5c10ba65182297d65b0a5e16448df88ac8a5f14bc3fbc5e7123514be445857303e622ec20e853d17ea14bc47f890107d2418c8a9963713ce168c440924d11f514be20e853d17ea222c3fb88bb11ba14bc45c83bb188e236a297c8bb09fe107429e8bf50ae615c40f985f708360f441f4913722a63cb410f85a30a5e3fa246ec41d0a7a2fd42ca891923725272445c90f0fee22ec2ca85f7111622e4a4e94e7034a) (q (ReplayFast.packedGroup 6 0xa3c04d833f04de1ef486280e310b20c44ad440e386e2097413683051722038c1338b050eee2dec0e982fd0f07084c3c140e381c61dde1fd8b7a81c70a3c04d80e3020e04540858b0516c62dec0e990c281c70e3413787bd0eee172c2e6826d06460e9c17b8b6300b6038c0ff83f10e8a2e823c1c12b044d1dae29f853d25f11d7e109822a82f31e140bc464f8f721f0c1a4427585e62e42139d0bf04dd01f61a4875f0f7609ba003c63f000e02cc043828f060a0b2c05985bb083e172426e853b21b2013c5c6906d18f9001e11d9015010e0a3c13986330072105c04d833f0c7e08dc29d854104ea2c6c5c68c81022a013c1ac86772856317c3dc838d0da21f0c3b590a10656193c003866908ae01f40c84275851e026c58d8c81022a50ac86995a884e7021c04d833f04760114a2282890f060b0480a827304ea21ec250878b8a8a00e4043809b03f61e2c3ec803d08ae2a5cad4876f0eda1e1485f817f285606b464f922717952a5e083946b01211e2e04d87750f161efc87c817f28562f2c5bb81ad16d921ee01c809b093a1f643ba90b484eb00e40fd8275217a127213ac4a129a63132139c7830c66105c13984a104ea5114144887b06b2534c5ca487b810e026ca2c942b0f721efc33b823710f61b4462f487ba14219443278c0f08f2446213ac23b202a534c64f427384761e0c80a944505820a2402286330072107c043809b016617242dd827304ea135c23c887b0eda42fca158c8090f702fc08380950122071c02f8bb102162d92139c03901362e745c3867704e61ee43de90bb218a108c05f8457020e042c048805f16c509d611d8783202a511414486330072021c04d85cd0b960d641d38275071a31ac33b82730f721ef485d90c5084602fc22b8107012a071c5da4275851218cc01c809b0b9215d4336845708f2108c27887e50fb22b1485f877504ea02fc33b850f193d1e0e36e90588eaf0114ad841958b9616ec9b84087984a0654615808717ae172c2dd836100f61cba0cacc2b010e2f5c2e685cb0b9214ec2dd8b430eae1e0c612819506a60d845c28c23074e30e40fd8a9718524ac443d8788952f14ec2a28a0d071230ec1fe8c268f072c4c0438bd718562a5c60f8783049e30bc86a90308f072a5c60f808717ae099c6178bff0c7e196c97690d88eaf2a5c60f808717ae1d5c00680451626099c7ac47578a7615043c181910ead2db609594aa8eaf30945a18b8503f616ec615808717ae172429d835306c2308c61c8bab18524ac43c4875710f711b426d86a1215d1d5e29d808717ae2e145a181fb18560d4c611836118722eac61492b109361e24368815d047200d43c18a97183e0a9419f823b16260454061876f0eda1f0c1958389184e1d5c8068bac8eaf2a5c60f8b43162604545b6805701321d5c43d852b029d403629e854104264f0c1134783952e307c5a182a518560cfc0438bd7035a40345c2803503f630941a98361184630e40ae81790da21e0c3c3815b0ee20cac87c838916da309c8248b1305e240c61338bfea01b021c5eb8c2b06be3092615c5410a7e172c2e68c2b186b0ce41d34c2b98562d0c0438bd7009656f46174c2b952e021c5eb80b318562c4c02295c4985702cc29f85410676308c54b808717ae30ac5ff900d184a30d40279587107130d654b8c1f054a02cc5c281fb13c6561c0068c34986714ec2a092da98572a5c1338c1e952f021c5eb853f0a82309454b835306712a5e612808717ae30ac16085cb0b764dc40438bd71856308c80685cb0b9a0e9c61282c118660afc5a185c90b7643bc61484dd094e2a5c8188389153e0fe461350318b76172487784dd075e27ea806c08717ae0d0c1a28b8529b630e2615c08717ae30aca12836118493d665ff8c35a8da30ba615cc391856021c5eb804f21b218fc6174c2b810e2f5c5c28c25215e30a46178c8b150a2d0c1a98c2317c707ec5d54195808a14ec2a0835f039a0652043c087185d14c6023923e810f14c40438b848a6340c40218f58810f40348188c25010e30ac23c90490129021e04382430a62307c1648c51186914c627d8087051240c429d8f7d185200fc31b834b04961ec43f590c5201a17242dd853117c62d0c26b81fb094224fc290842297c717242dd80410586027c5f1453189f630a414485c90aea16ec5b684f322c22d0c1618c3309aa127c21184570a61458608680992b5140368068bad0486021c8188143058d40368069030a263115c04a50598b9616ec3975031a062307c0438319162609945ff9031183e172c2bb92670eaa30ea61ac6c1186940c61348b12a02b195480a4087985e30ec82c90310b9a172c2e4853d0a8215dc33694e30eaa0c849338bff04ca2c4c040812d0272021c922506d8a8a129c5445059a06230942028baca093074c5d65031983e30bc818826317fd40c613494591625405629f853d0c724bda806c13717593dd62e4853b0b764af421c4f599eb22eb24b9c0410a7a150404f95528a6314c44b98c2a9eb314ec2a081c70321364e2b594a29b0b36147ac82a7051a364a7acc2a51b0b3d64158829b1b093d666d182991ee93c9686894db22453c8e2518c949d4f3a9c28d851712e93a9e4b8852315d93a0e1be8e1a9c734ffc7914b3d8c761bc21ccc3991679379e0b181909a9f353c6ce4d3383e64bd22c8c30f0b21) (ReplayFast.packedGroup 6 0x1c043853b057642bc6068c1b0e3e310460c40bf80ae14ec5e982a104d230445878f7d181a02fc25094d3181d02fe19f8bd3170600d431b824b0f621fac43d842280af015c05f80e3000e021c19f82a50472183432d81fb04ea00d42e5857705ca1d445f7857905ce1734172821d0a7e15045ba8c8921f20efc3b78c072156011c1258637192509d65f78269165908e602b82a50b9a02cc05f80e3000e021c18285cb0aee15e417382e50ea20874130806304ea08e40fd83be847314fc2a0827904721e721dfc9f307b6273a13acbe504d22c7a11cc23f0a7e14f413e964f059d015e003808704ea02fc11f8057077e0d843248fdd04722c6a1dfc29120b108e629e8541008a509a02bc2910b9616ec39781fb054a00d4059835b06c2317c63c823902ba0b9c1578b7318e6026402b90f9082e42c2157c5c90a7616ec958878908d6136a148c23f0a7e14f433f86450c5109d605f8007010e14ec32d8c7906c232b415281fb20b20aec85789ef0a8a324a137c53b215e27bc2a28b22817f02fc32d8b96817f0cfc0038087017e08fc2e5853f0a7a16ec5c68b9706c218fc314867f0e5d02fe11f853f0a7a14ec24e8b7f054209a45cb8b0505ce196c7be8b6317260264085863704961ec486280bf04de19fc8f340e3800e021c13a80e316fe098c1748b8281c7001c04382ef01c50a2e1318bee81c7001c04382a503f6038c1458275093a001c043833f0132042c87c876f21560a441748bd3055e3052148c23f202a0a443b5865d18210a4619f84a305d22f4a145c2e916d5038e13a8007010e08fc342826317de172c2dd901501c61cba13ac007010e0bb41458353000e021c11f868504ea0cfc17782e9054a0a446048b8318062dac1fa803503f60e243e190f8852332245cb829106e22dc2148c3f503f600d415290f90ee219c41df838918cd0a2e0038087047e1a1463c82758a7e14f432a863f0c5109be5cd84a71725038e29f853d2619001e0718241051609b418280b3000e0b1c1658353202a31e2003c28f01c609bc13a800705160cfc29d829117c21f9c0fd835b18de27bc17b877716e64ac43c4810b0a5624d2148c28f01360cfc29f854106a60c54ad487e70eda2f9485f82f7067a2da41c3934884eb09d45bf426f81c60a2c147833f006e0a445c68357173e18d412587ab217e09ba148c03704820a3c04d833f05220d5c3ab9015062a56a43b790ab1e2e092c31a8cb48eaf0d5c147803704860cfc25187b1218a0a3c04d826d060a02cc6578bc32b52102418b95d08947092c31a8cac8523026c19f87e703f631bc17b8b7302160abc1488c7c84df038c147809b0a7e15043c1826e893b00dc01a8b7e86e714ec2ba856b0939001e07182410516001c1b99015172d127691f9511008e12121b9cb950d862e6a003c1fb051e02cc2dd826d060a0dcc16585c909b627ac071833f0a7612741a9835b2562128c64c8ca3000e3242251c4a11e45127604d853b093a12842518bf3192a32a47be82691661127629d8c9919362fac15784a7022a32447be8b2686e7038c145833f0fce0a46120901519120a445f7826305e63042148c35318f1038e14580e3051e09b418280b3171607ec1488373093a0b1c11d8784893b228c3c2437398ca02cc2e485bb18d20b2c26d94228523038c19f8b8b05161f9c63081fb051e026c05987572b521dbc3b690bf093a31a41488372893b42ec5c5878b0f9a14ac24d84c318c6127463686412132319a3e6c26d060a319c80a823b058e53223c5c8790f0b4054633475782160dce17b8b7085170dcc14580e3051e026c3c28c6b1716300ca15803503f61ef486282672b5243e458c8bb5020e2dc402f875718bd1e161b9828b051e026c1368305067e14ec1a9835b0f0a093454b8c81180a321401a81fb28561ef486282672b52030458d811909361e2c9588c728f0b0dcc1ad8353152e320429d828f03f627bc01a809b28561ef486280c109364ac43bb4783870e0cf23bbcc850a8a31ca1b9c28b051e026c1368305067e0dcc5bf8bf717f61f9ca158be50f7a0bf486295a9174a041c201821304590dce18280b304da0a2c0718777058e0a3c29d837306ae2a5c13182691832304458781fb1efa27bc2a28c0c8eef300c1318bde86e7098c602428b81c60a3c04d878507e60fd454b803503f60a2c6358c6118be2ed4a1587bd218a56a487c811516e22c640e98782851707ec01a83f504ba0a3c136830501660cfc3bb8c8d0fae32045e5838706a60d5c1638bf7197218d41b9828b0f9a2ddc3d38213260e273a3bbc28f01361ddca154a9781c60a3c04d833f17162e745c6942b06a60d5c3dc8b7f173e42ac5ea48598c6a092a3ebc53f0a822a5a3c2c0e3067e1e143eb838710b12a5e19e8c6a8faf07ec19f87e7006a0a3c04d929518d63184a1587bd218a43e41788b708f0b038c29f854117160cf413685cd0b960e941ee80e3171609b418280b32ba209d61a98b8c81c70e343c28b8d071a02cc1368785051e0c1429f853d0a76038c5c1823d0fae197413a8ac506f64bac54b82c6958b14fc29e89e72ba22a5e12792f7059509d63eb838d0f0a038c5c183f504e91f5e1c6878501c61f5c5c1487b88ae19b23ebcb9d0d7e2e5c87f8b9a8f0b0cfc3c247c38fae0efa3c2c28f013609bc42c87778f7a0c44a1b40e3871a)))) (q (q (ReplayFast.packedGroup 6 0x39e063849303ee039ca974a4381a25212515c6a52911270627c80d49353123c35c929b2b1522fe35093ab27260c6413c88bda1260b22432c0c723f11cf626282ce8bfb088c39e448d83a217a44e088650bfa165c51588bf117a2864506848d1472290c37e86dd187a26a2521d33d1446217c89093f328e2142c4a194f91461123618983d10b2e1232515d2010bf926a682d86b5209d17f64c789b1137617749b185fd104a204c37e83bb0dba4eac4d04865938207444d48a2b13fe2864506886514862772538d1671461290e1db8c4713dd21960cf8597079e16ac43283b712860fdc4f780cf060a4e82515c9c113524554412913f23ba2a648aa8825227e208484e91dd1546411c52183bb188e29c24d4c98f135226ea4e5c99b0776311c4d049a9877226a24e0c9c1237e28324e0c3e11382272c38781d10bd24d8c5158223128629868dc947094570f7c0f98219112e037c244848f237e28c4354850b1456139c401882110e217ec2d4928494571aa495249c187c227044e5d1bf147127068df934713b91fce4e583e1136107465e48af915ee28ac0e8959b158d07465158cb515ee16543f989431932209489f81d11512298461891591382066c65b47f383a21fcc544caf717924d1c57c47f3abca2982246c7f307ee16a424641d195122b6c5e48af915ee16549a38a611862088c4e08943193245040e84bc9998e29845e48bd915b5333ea3890f510292a265448a2a998f28ac1f38cb595122b6a335d3df0cd52a261d78ac7179229841dd8c4715111cee045873a979345cc57b43cb835a0fcc5e483cb00ba250a3f9ccc720f5166e28387f30b352f9e1bd8be6995332d46544cb999720ab41588d7c997337341558f38996b434446d4cad9eae1e4c37b459b8b364762654d3eb1e4a524ca9c481d847e090440e4ca38bee0ce419a95450db24e3a64fc3391c3109d602595bc82ef05dc13a89888a23144471a4c9b82a601040a84c998ac617f264ad3a9091e3192649cbd728093246387913d191b17041d34c899c2e0d3c7854c818b4207349b04c6f8a764f1c3034c39acee0a4c61c46d38da61bda636cb9905f131ae308963298d352649b4872898cf0984632c00d002e036a631c2931a193186149829f0696389a620c56f0ae2198a61dc70f074d2d2661d8b491ef130ee14682a51b2d30e6b3b828d1e0930ae6158c2f85260a7c73e4c2b9ca20a347274c29a91e452c1468f0c89e3106c20e84f101a9309e6138c29051a0a9c77d4c299e120a6c7774c27853e0ab4a194c25984a36641538db0984b0ac41528fae98470cb43ae4c218146213c60fcfd70e59306e4b08a4d07ae29aa60ccc1907660ec44f84c1994f60ef45074c17876a2a6a5d4c0a3175130560518286982302a40a84c0f8e1e0cbc37490070db530366cd829f1af1302e0518608981330247b6829f1de53026149828d1dfd300e2f3870b0dce1caa5ffc013004a06449ab40218042302a5fbcf77054a0a346ca4be99b06099c6644be5a96a38aa5f0c65b06012d2614c8da6968b2d145a4829918412d1614682a516892f5e00f801101b52f5629d95f085473e7c78782a31fa92f4e07b848696c708ec9c0810301aa2d8c07b4bcb8b422e6a5d6c52923a912b6289842109592ea602080da9743440c7454b9d83ce16d49c38a6c9737179c5764b958bce15725c9d43d13092e460b381f88e6300440b38730970b007c00880d29707003ca0b4b778086063a5bac2231a592dce182811b021e35125b8c36128491ad635a86f52b152db629186ca96d707cc1d24b69922621ba5b1c04f2bd52d4e2e985c127392d0e72a834b1c152cd675f834d1ca92cce2f492a08dbf17442e082bf0dbd091e5a98247071639fa598c225010a076a596c1a725fd2c9e3879206964714ac35084d8963f3eb41348f1c96330d3c37e473b8b4648ba1d0c4f109e61a9406f83a10e752c4e2e885c1019a149c07984d7008e0532587c48f24152c2e2ca934d0b52461a582c1e103b60694116490faad2243a576d3eb09bd244e89f891302d63002562ca33075e2b2a477c62f11de1e7254bc6bd0d823a7243cd59d14cd20be0c98de706d11f9e817876888ab115410e47d78d3613723e6c3ed1a651f0e1ad94928f3b18bc01c84228f0b1e14089811b199d1e1667281111bc11dde74c8ced022a359a3abc7570b0e1ddc09a81270b9216ec26d87850f170b04857478585b604c40968b0702622ea4098826517491dde3ab81310b0e04b429d92b1160e2e9416d877184ca2ea23b7c51713211d5e09881350b0e1d5c5df476b8c1a4e223abc5870eae049c09a85c90b76135c096847f02622c1c5de845909422bb407a8aea8eaf049c0988b3a8c6b1a8429844a38bca468224ec63f0ccd0fd62f484d68543386ca678e3882ef05dc0b889ba8517003c935427582ea2862137c63d0c76448a11cc0110121084e2ee882e832b1504a9d40e3842604cc11640bf88da497a02bc71f06d9001e0718007010e15d42bb8057017e099c152819504720a4415d8663288a2cd458281fb0e3e09bc5994239817e0a2c13182671616038c5fb94d30d822faa0cac2a5017e099c13183050166172429d85bb032a2dfc1458b0b17e63df426e8be9094e0b3cad1419581c6065464086bf18f902fe1528057017e305407186bf182d02fe05f80571706) (q (ReplayFast.packedGroup 6 0x23e4ac54f51875e258a791c1f307d23c8a792c71111f13c8ead792ba9e2f1c5492c4f0f843e3e1a77dc05309013bbe27980d49d7f0ecc5594e2b847a08fc17c4db181aa4f0a6cac6dd11152abe557836881db03b49e1928f049a230264cc95b0766258a61ec5bb0b9213725cecc4714e52d8e8058ab29633033c95c4abf830e2afa580c65505f92bc60d3807f03c52b3e1dc8a4495830ebc5684abf849a0dba558c5e9224d10ae26c84db08564a02557d1db06cd2a660f983e920c12a3e08195ee94e307cc1f4915294d31ba461e4a4ba9ee551a518d5632911272e32184809393414c19c49c587de26c49d280d517a526c61f786650206161410d49a18e121d423a4c7490d32460a3fac5030fe9248e25c84c90ba9248616482750595247e00c81a325c5247616494ef059523e635c80d5222521e6856892c90eb05aca9847fd828e13623d6c3b314891ea655f8ac3157e141c56547a181e64aba382c0f321b91a9e1d78a4c8d230ebc4d945ed8e26547c51f43cb8a1e1aa4ab840eb81d601c2073c5ed01ce0f2c2f186a70d221c146d589430bc6048453381a5226e0fa4afd80df0206311c57e8a8f09161ff2348c5e30d211e5638983eb20c607d490346919b561a42353c5ed0796178c3538dab23362c02353c6a7237e07a481e83cf03421e8c1dd91452a9a2a3a1e5c5ed079607443ca89432b8e299c1d787a115991a4653396370d211e561d78acd16de1e521ecc3ed2431039e2f6812101ce272440f8a31104226c484e90471395039e6ca80e70bc636ac2f680e70e0a0f643d0cc470f291c162f18dab0d211a9e8df869081cf17b409081d107961a9c38280e70eaa57dc3cac3bb151d039e48f89230bd204841f680e704621e3c1dc8aaf22121f32073c9c9123e248c090964515e214ac0f9915301ce15cc2c195dd24951c161e585ed07b2299cae389428d4f0f2c2f68691875e2b322f6c1212ae516b603987ac891b17b4283916908862154aab87ff0b590f660908ae5045621e2090c12109190ea624a868a824338ac09043758b46022c8bc419b834240dc1ed929d0f460d0c8a3412187b20484618819b03a20f845338b0103420f6c1ba8943206e4a743d191450d220ea4557469183a20f84580833f206e1ea443a87a10fda146c05b83db124224741c385e307e61cdc98b85b10e0a1c0c96686a729fa1a44970437582420f6447c8aaf07c22c046188a6707b606841ee83bd151e4e4c0b2832315e20dd43ca916891f30f640cec37b033922f645e905a908f4fbc1644799830e2cc2090c8f903360f6409083e7138a2b345678943193220b43c088251026208485b81d1016e145c0d28595173a211c0b58b1915320dec4d0412187b223e40cd81d11496250c090959b123e248c1d98aaf04422d8a090c3e70a3602dc0f5822116023264411882d0f321e048d1816b07662ac41bd81db00e604841828a70949723e44e2d5b507b1268618a812100e601e483b8ac091f323e40cd81d10bc626845258acd0a2e56124d0c8f9033607442f189a114ce145c91e8a6693431fec47ccbd903362b3c5ec8b0103a2145c2f1911111f1266e00692608feb02dc2f1848b01d21fd22b2c48b0ac923e69538a688fe7375c14d8d9687b30f64246c48d146d0f661ec83871b621fcc4e4819b03a2178c28b899b2bea250c64c8823105a209c3f68781108a311c4d0830f0d2623e4a7e85911ea21a9424480df28f627124cdcdb11392066c0e8851707b20e1c3f985e32b0a266a745d47b0a6536c61ec8db12bea365273fc149027a372a6d8cdb11c57066caa181d09b63299c1ec83e12a062c02699c5cf0ba20e8a1bcc25d06f132de2de87a78b9e1caa1ecc3d9091b066ca2481d087b32b345ec848d16010e860f6870707b20e820cdc19b09360f2c51b87a7159a32dc6998aaf07ba38aa699c37b1022180c5474cb78336126c1e58a370f4e2b341f08b010bd208944a18c3114ce0f7445f8a8f061e49d498b885510821a943548afd1aea2bc437085212a1d066e3d3849b07962b346d88d3313924d8c8ac819b0dfe217c2528cb72bca250a715c8bf077a2a3a6d8c49b079634cc4e482231b2b32744a14d3389360f2c6998d951601366e1ed891322f5365624d83cb14ce4d8c6bcd5130dfd34ce24d83cb0f4e0f8456647a78f4e126c1e58d3296c70dec0d2966107c632d40f7818716c641ca699ca37076a2a3a3d3cd3309360f2c51b87a706f60ecc55747a789360f2c51b8d3315b635e4580920310e61e9c58090371472299a6bcc22114ce1fec56d8b009a672b6c24d83cb1602126c1e5848c94e30f8c2064a3987c6527a246ca3d13910f2e0e8848d237e28e41e58a7114320f24667894322e64e0c4ee4ccf8b2a333a511d30928e10f2e4c78a2313ba0f2c538cbd91471288e5388a190792288c686c82d0fc245aa511c59720661f7c3008a23128529c61f38a389447142c5388a22947346bc51c43cb87962862663c27d2b2932d69d280f7043532662ee9300979316fc2e784d695f3022c3344af7822a3a4a56dc5e90d42522a518c3af1375123624691bf141a165456d8a1915ee250c2d589dd03e606941f4821d020628c428691248b570f3c2d54af7ac6e45cc4ee4adb986227749a383e1147113a628683d1295a4e34354882110e213a4a384ac78bae4152544cc470ef5) (ReplayFast.packedGroup 6 0x358c0848de495ef33a457b8d62a4c316648804bd3a74a2f4a715c6b507d628c2243c3ef01e2494471580cb090d49661d7830d062e24d2928c0f12ab1081e2878206997f044c08c8cbe9a83045c6a0524d81ce2862924c51712d1036626580d8993f00440248c9e9ea7061415448c39ea6230a577d20d0db64112575caeb15dd3d4e1d78904835306a47a94eef88361074777433580220cd2922c39906011e9e2f487a707e948f69ea872a8e931a743a4516388f2458a917c063038a0764a745147ab4e014c1b094db228d489e006801701a5488609b9398a417028c15c932ea40f1c249cf51fd88ae14da844c061211147e60229492a3e70a2406951f182d2463a85cc5c12c7541a6022906908f214d404890b9277d479e87786ef2561477e2df9288a3bb05dc4d351db8b824b0a8ecc5cf21d947560d2821ca3a308c410c51cd8a6a4efc29b518d8cb612724e0c625083a23e44e04ea78a423a9a8c3cf99066d46062b895e0a17b016c9b383508133026485e51798a8a04828b6c4a7217945ae0ea81c10b0d458600b800f0125456631f8834a2ab17dcafc5153a49608728a5c39d0db20cf28a4c04b00a613728a3d40b2cc60e1223bc063008204ec23b49c1883627028a2c457087519e611f87151fad0c8633c86390caa0c84aeb8bd909e61aea8a0c09b053a030285cc05f217141a623c9068a1fb074c11840d982820b0c06c50f988d6434223bd61f012211dca7449718a4625c2869c64505825102061c0390232128497980c2a17b00e485e8422a17304bc04850698caa486a4b8c5170a3a25c2823c643252140d63b690bf102d40c656e8ae508422b5a805d57f1439320e64183c907a228426b6c2890641320e50283d714392bbe6418aef0a262bd26b2c51312f1352e6a58d650a8a35b2446c88d29713d46a2f8a529e9f0a2482d872f1fae309a776c18f2b3e52c26cac491214e18246994c4f84ce3bb2567cc4f09be013c0ed490f8512243a566c70f07be3d3c8ac90350ae61b9c9eb4a898a4e123cab291a094ff2a7c2108a9c94970ebc05a80bb12d1243e6b9936f2abe42e21ddd31707764d522c6c90f0b1928ae3128f588f4b0f6c3d248098a7640c22b2c5010ac91dee1f195f28e670f7caf946c582be4f5a2f5d2030d0221ba22ac57323124f621ddc25d1455047606f811c875f0fcc1d785ea877317dc22a43af875e0eec90083bb033e0ee465880e687730a241dc83bb2a9e1ccc52683ef0ef623dc47a87090b3a1bbc8d28b330d1a1a7434c8ac9230619943a88acb0d4a1404362477b8776553c5448a4c8e671c2413c83eb188e4f541d2956b11a617445678a690d4d0ee61dd920107760fcc3998ad1077243d454d880901ce21bc83d87010eaa45d2399c3bb2a9e0fcc62383b921ea2914aa880e68d4f1ad43878279208a292a1ddd1bf077517b60a7822c877717b48cd83ba8d2334b42ea45ed8e660eec34883d1159a47a49a18a6687771a442f686a7077647a4073858f23e10eee1f983bb0ef64a4caa083cf0646402a353c5ed07760ee41d7869107e62b44a8b8a910e1e163c13c83cf208e402c3d18323102629fc1d345ed877217b43998691129a29148f48a6b075e29341dc8a45077628fc533858f14d20c4c37f885d108a1ad4aa082792a960c6c35388bc94bb29a435a85e9209e416ca7b90d3171d1a9e46988d10d1a413c3658a630a26140452e94f914c917b6ae385ed0e661a9a5ced37b15a117b6ae38b9d0e1e1ccc46888d314d61ad453483bb147e17b4aa58279208a1744525ca4b20b52e76ae38acd959e1cce8df873294ff365437e473394fe1ccc3484a89973a4a4a399c3bb0e6606941f98a89043e43f4b1b8f0f01e207bc1d792932096222c47b88f523d20c6c36e918f159a052c2f080cf26fe2b240b5926f24122b0a544ca89075e4a4c4b191e921f22b3253fc3bb237e29fa560c75517112a261f98a8894ff4504560869127063d44348929307de10fc9c191e901ce163c1d7904b158a1bfc42b885d0fda19bc3be88450a1e0c5c47a870901aa29fcab88ac30d961a942d1868d1342160437a9145159214cc8349221256d45165998cc7998e2e3a560cac122830fcc8a095e70ef545066238a90973b0ee45ce512981b21794a075127a5ce0b3a889c1c71d7144469af826f0ccd1a461dd9643237e1a4488883f3188e08acace91bf2b8e24ba888cc47237e2672884cce91cd6099472a50f9862e47427bbc5071eed43d62c79328a1bb4ad423f4f778d521b2442087ff216e49ea415d20d1eed0a5e1bf8ffa80030a5c00044ff89fe20aa3b2c76509bd24462e88910a1a71c5ca9350c38c1a4db23ebc5e90fad2c8e0678b22a16b18f4b144d298af234a2074c50301d11e661bd87988f3b129c3ce48f3824623ca858c2c12c1d28660908a1891c3168447050ad809a589a7c4cf89066d42a63779534a14355ac903509988324fea836c57f2251180e1448602922317244885061847e573a82ac5f32bd905d60ba95cca0934ccca70810f2c9540f6a5e884aa06f038484f5031a05e54da66bc10b19ad40361ab839ea01706848a490469fbb03c471590a89fab1c7c8914f9f815e0e9265ad45d19693e1e20d841d13813c8e3878f229eef41148d241e58e2a07943144a3184f228c27b6d18f239923860c488e09eb30e7c9c583a49eaf))) (q (ReplayFast.packedGroup 6 0x2f644b285950dfe225442a918b216e410490189e092cb0c9407689d314220f6c53b898702ca24c6503859528a241aa19ac335277924ae65a8992912b280ca6f89d089571c248ba432592ca0c941bd80ed126212ac51e889510d235fa44ad1bf12c512ae1bd892b1c921c1c8df83d724064404436858926c616642f386ef137e448c8959555083e05ac44a84ab138539268df89b2925724ac8d7892e92630c944b28bd906f624c464e8dd892632734434893092cb0c9407689649c4b283c524c5d9283125961bd8bd912ca292451e8cb58e0e39244c84a49947621a44a34965941e24e45248986864b0c64192495ba8123f82192c381064a2f64076896512b60884b3d496587fa10244ad85f7237e069453685c10b9a25941d98ab3294a0f5c38391011f66162488895c292cb29b42e081a5237e23d447b8a9b24fe32d4090495b92ca38944ad8eeb10d21eb2775c70703d61e924adc70712b639262ca95aa92b70ecc4ad4e259bb238944348a6a9c4b4dec4348ab29bb346fc4bf496592922594530886914992986a8986fb0dfe16549708a9a92cb46fc568494992c625949a3894890d31654530432587022f6407683250812075c0e482211ffa409c2f38c030aae0cdc8778cdb126e280451189d0864b2f64076886908260f8c7fe902718063a8c19b83251bb121a61fe8e25034a4e9453693810b8203f408180d51dd657fca2e81211c9221a45009337147521a62c590e510d2176450186e3220f148c9a650e5926e4cd44a34e499422283c49c8a0b0b1e148c8da4e259ffa3894850937b140138964f08e251c91428693b8a238b2a288a813cffd02420e3c4ef87fb14753ff65088a0f268e274a724c3d71d29389618a89329bb30c5449b4d7f993a26ca68dc597220d342e99f8928967b43dc59e4be99bb207ec7244101a5ee396a076c3dd01da1c3c97840ed87ba418c8a881f5272609e438792e72ad6040418f8be907020cbc1a988c10196313c17c80f501aa03b2627cc871c492fa683191510d32453420481f504f21c3c973956b1666040418f83e106f605947ac86832a2218643128a310d76463ca789405058a048433692f89337032c0c7934a8d071c3c59985e72c4a156482d904700a21a0a080c70f0202266c1fc8407184657dc7fe90e50dda0e7c586965697330d7ca9c499b8202266c1ab91d293370f74623810125da04041bd82290e1e4b9c599812120c609e49c99151204e0d4c16384cd27324be487f8c51291113b66858d1b1afe313a080c70f07c2311c1ee906304f20c649c992f125ce07d47ac8b33229a186430f862521ee102451886a50d76266c17c84ed020242845cc82c721de4a745f484811d9e3a6c08c8971129a25fc98b89449733012c9cc881893372e64a29899b2b0d3ff689e8ffd0e514c3639495a7059d342e68d8d0304c6342a68dcd1b1afe3c3239ec4c30e794c2636b94b2a60f2acc93a8a44a5ff010c77652e78046005c007801f25cd4be672b92f79d3609a467752f5932232744a252f38a16148c4a052ed86324bb2978c279268a0e7c0fa90e48ebb4f643ae93d6a5df4fb446052ed87ba09e48e9908306ae0d541a9912b0aba0b24163859f208d4b9eab593cea5c755ac38989c1184642824e0c0d501ea27027eec4891fb908e611c81e080ef01dc41251bd8e1e4d1245fc3dd117d34ee2c591bc8eb30b3c165824f0eb126d669d89b48473006411c52e1868a231296dc3dd28ed49f62f4927c9383184c4e052cd830e471c0ed52c38a822a2295ec31d26392d5e1128b56a56f0f5c3b952af8a2e4ee294dc35d06ae2cb222fc07908bd492694d81daa08b148c9244cc7a19e06ba3a0c6f50de64114384939f16661d0466347cb84821f2a423c847059d4416014910501d544be079912ea54b0f8c5e952a18cda168caed529d808a552294dc1df0b460244008804520e54a1ea2e8120a24f559c70a4e3f98523084a0844a38a76128a1b5c38306d51a0e86891268427084c71f86828f6b088c1f193bb0f6a4a1a93dc5a124f536562498d94a5270ebca5b45df9dde4f4227ec4fd0bbd3a9e0838ea6992b325491348ed860a23b2000c6310001277609089dc979747a45e54d298afe34a2823c4d1208d0806100818e885737c42154731803e1cc248fc541123d23c614e88f097d32fa46d046df85821b7a477c4a711dd23b612e88ec81ef040c06a80f6a52309341b78049058d1c5e38b92f0a5134dbca5c8d7299373bbc64d80e483df123c29393a9234207c40f78b13005129be247852520ca29bc916510b8b16165c4c74909918e0ebc4844a5b93c20ebc52d44cf899e442a942c3af1421465e1109196a50329641d789dea33f17048cf5197834a465a7eec6b928f5304e7178fbd0a8a3f3a3dac5c10ae63f7237cc7b510c1025e0ff8096835f03cc3828583043501de290807710261fc489f81af0df11d3e1f786b902061d3a2efc4210bbe304a66bcfc51f7e12846d34b1587d64f8a08fc315023d2c0e58180071629333666b8ccca3bb150c1d7817323b9304e2218c12a4f7071c9b0527983da281293bd37b126d293e527943094af1a9424648fd830205a245bc8fd075e22da4eeca57075e2772935c3af13a525764ae83af1271252e4a583af1265294652883af13ad259e4b383af127949a60f48a4695ef2bdc16f8de599d2) (q (ReplayFast.packedGroup 6 0x27841c781210dde4eac51791eb02d6526a399c31901ca1cca24cc70f067e0c640728b6f237a0f7413c81f52bd21f22145c0e51806179c19f85f50e122b6ca458bdd066e1a744df956d051634b42b2874917aa1acc24c47c98e1e179c19f905b1596266c9778eec81db46fc07644a98b420c640728b3109511eb618c831f0bce033c35083bb059d194e1f089ac81db0c6407685a584461ed2076c9310b4a194c3ae80ed14ee274a329c5a51262194c3ae933d14ee275a3aed3471301194e38785950b4a24c419f8319063e039437f885510be42dc890919d0242179c2cf86531b5618041e385a909f6103c3ae87350e3e1a9435e8fee8b4b24c418c80e50b4a0f9caf983df0f5a0f1c50885970f924d4a2d2cbd912620c644c985a5233a067c09091990bce167c517868128dd24c618c82250f6a28ac18c80e5063e08942068a3502ca0f1c2ca868f126128d618c80e516ae05943a985a593c2289c0d0859520d645a42d285db10aa28bc8c28447146929f61eb83d513c129ae2f2962494cf145c50449ad935a261a530c319063e03942068a610295298e07a8db094c312ccac3827b05d60bb47c3918e94570c640728225063e2f322d7c5af14d526ce2948bae8f47165448987a3104a548491c49ada54e26024cbd5c1140d25c64e88a011726280a4b1c6271381252675389711aca25d219bd5b722be0cda499c1a126f124be317916c9253232c8df892691a332648df8936917f172c2e2935f2419225649f91bf12f11cde4c889b3076626aa2b2d20d27b90666090819303310eee2d090ef27d6524cb124379a2be3e6218cc379193a0c621bcc31912660de41dd8bd901ca2bfc2b291bf132e24e42d483d71a161cdc49b431992660de41dd831917b20394341822907c61eb444a89b307ae0c547d448958b2a46fca388ae3130d1eb64e691bf13251a0e49791bf12510eee9ed91bc86f324cc110889514560de45ec8a6b077624ac3d643bb912a0de4499822117b229ac51587ad06f2225449984030632088446888d3129a28ac072870f237a09e49c98683117e4b9c2e081f5117a299c531869d0d321c7c93f851b148a0cbc55f8629190e0be4a448c5127363fb21bcca2b112a0de4499822117b224ac60d83bb23d2326c9bd8a6117390eee4958bd901ca252453e43799266100c18c8bd91456225411080e506f20eec60d8a7d0ff625248f48a609293544c4a443bb86322f6407291bd04f24e4c40e8683117e17040fa8323117a0484346869d0d321c7c93f83bb04f2249c55989ad25220cbc59380fb0c52097c17c4379834225fc98287fb07b64c5c4b186a527260de4a444c9b95363bac5594a2b912a24cc11089df17b20c6451d917b0ff6204c50783dd0d062526a928120912b46fc51580e50632103c1e3892b17b224cc1108895193625244f04c9b92660884515892b17b23ff40728319081e0f1cb0d812123d24282515d1bf12661d4c110886911291a0e8f4870f2ad609e451591e90bce1c3c8de827927262d3c7ac95e90dae1a0ca5e8eb31095326664c894496d31d4c6838ffa8f5b29343d6920323d221bcabe8a66952b1654a28941892672a5449949498b2a148c4e9920f277221bc2ed85d91026276409093df0dfa4fc44eb4933929203944998319081a0f8c4a649339292039418c840d07c646fc4994aff9bb2251a4a4c949152b039418c83151d2529f60f492390f46204c5688b9d1d7e244c4e695252a2d25265ec80e5102229f40ff9469129207a43fd9239152a25fa565d5391c3528e66fa8ccd021e04546a44995a07e26524e1ce39223a386a4dfcfd91c7926d61ed89d0935b29ac57d87f515fd225644a8932932f24e44a38d1b125125961b7816306d125864b0858308a2214a4b0d06709f217448a9473796d21cda495c0e525b524964628a3a912b4d1c4a347b581ca28e239cc0e5102116de2b7858303c515964b18a3d12fd0dde2ed8f28864b23e43a8425d949a26cc2ce89ad078e000c4b040ed97b203b20dac9b3132e16544da40eda6f64cfc4f040e592560c9412e95b501da0c7c0728a3d0e0e226c1eb91010f6a4d8a072c92b17b20c9411180e5063e249449381b5139903b619280e512560974ada8223063e03b447a88f7136606d62ce86ff10be12940cf87b5254a04840658173036a494212ec92b17b20394076825d06ee15945358a3d1339159619280ed06ee25842afc5f103d616bc38394832b1e512c43988550dfe1bec8b4855f26c61b744df8a831386178c2b285b7138e12247f145af939a16743cf944c86ef2b445269503136509764958bd901ca0c941bd816504ba3afc1d9870707ae4984554425d92562f64192816506f6039418f80ed15a2293444a8ac303420f6c0f481210b3244048b485e70b4216bc42a909d231642dc8c2820906ee1ce456580df04ba1a942238301190232a41fe84ec925746fc0724895a4fe2a6a072cbd901da22541bd80e5141e28ec51e899081cb0c945ec889506f60c7c0768965193624ac2ce8a3d064a088c18f88c911961bfc42f912127ea28bc35080cf148603941fe930c9937088c45588ad07c603c43da8c9b024213ec712496592ca24ac2ce8cb5947a27840f683d50f3e457244acbd901da22545078a3b07ae0e040768a0f17b228ec383832502ca49845124895864a2254ada8380912b) (ReplayFast.packedGroup 6 0x24d44f689f1040a279c25184ab844212aa251c6a9114a228c95284e513ca30c47f2898301be128a272c6a90a1a1c1c1eb84ff295a27ac41090332636260c470881089630884975420593da24d44f8850d07e608144e784b113e64fcc410918b0ffe42dc83d920307a216c438089e503e60fa490c80df09ca159c89d44b1926a27c4667893513da27c410289cf07e60f244f283d9110627c43c78455071e2042255c45525d5128e286859709ce445222ac45513e224d425184ab23d208c2255c2210956260c59089ea894711544f88595126a128c4f58561104a204c89f84b10442260c60081b70dfa05ac8b789e8896311544f88935094627ac2b08825102608c40d289e30b2a229437e86dd179615640c181c903123c8c4e144a388aa278c49a89f10956279c118963d03e616842ca89350bee14ec3878bf5094644a424489ed0a1a180441088250ffe204c37e86dd0ab229ac54181c9038e12d44f48dad1a42042428444ab8442260c0db883113d111561d791bf13ce255411089a30b3a12ac53983e70bce2a4460c83df0e1e4ecc22a8a8d0a1e46d222ac10320a6115493644ab903e46fc1d789e70442268c4aa91bf10622a2c05b88311516178c2cf83af13ce12ac15485e70dde2a440b586812caa17ac3cd87f9083e29ec0fe905b0b661a34258481fa37e0ebc4f38221134625549878a86902304844f383af13dd19ae182866a8fe30a341538f9a8f93119423885868f6b1a4c3d147ad8f5a3d1414d8efc8f5b0a4c1568f9a8f472b741d78a2c88670ebc514426f8bce1bac13784330c991dee2f394f48ebb239c1d788a68e731af479c8f6704ca34e239bcf6b1e7e099469e4733877a0ec41db8a048dc3031c24990ec8d2356e4812468f9f823f1c35e8fc88cd72e9c36086c3204116be0a485368b5316a415682ab1ad516a66ac82b11cb916961468d4d0a8a36322c9c2a50532389c2a28f6e8b1b179c29d936f184e253c063871f0e3612fc348934a8abf429c051884f03f23f5c2be8bd489534d741468ba089333eec71685451f950c7e203840906330c6414f82ad1d390c6672882a71cb90a2e58f8d22836b0ac47e841999abe0a7c6ac417b9ae605ec6134185ac2250820bac2d705aa3e1a0b2cf3f0556374a076c5970b26262a072c0e5030a05d4076831917b206640da81650b3a28f437f9513149906d660d85af15a106662d2831882cb306c4ce855f0369039618c831f01ca089420683c7033247a40908b570ea605943cc818501da20448f490f10dc20a2c37f910110ae217438390710cde2b242c68ac285172bcc57d84210cda3faa12ec71f06d106160cc828b0bce1bbc9d580e5244606140c687cb0e1e469462283190e72100c973939314c60cbc12e428b945606640728bff06320c7c8de892b07ba09e49c9908303ee07d419788bd0e3e4a44531825d989e2ca20ccc499095205d4076819905161cdc5b1825d147a2a6a12ec17501da0c6407283b30ef60972145c5e701da0f9c3a9870905161cac54d89ab107a29120ccc499095205d4076831901ca04840c981990e6e16a40b982231c150666090875324fe06644d5449982ea03b41f08733095216a4073866b09322912335c17501da12a41f087330b52039c24c8ab3118a0c8c8e945a9a4fe2acc4d592fd148912a651585a90632059418c80e5044a168457885e702ea03b43d684a90312060c34783b311d223ac335468f8632089407688f711ea19ae94789308b5303b418c80e516ae1d4c0ba8a2b16c60894090927f0b521ed452245a9a4fe06848d48a9a82eb03b40ba8a0f0cd626445ec8a3d147505d60768a2b13220f8439989df147605d40728d9a82eb19ac0ba80ed1402283c4c885a9267e28ea2d4c0ed07ce4dec4ef417581da2804335899107c228ec39989df02ea126409041758dc605d42d492708cd703b418c831f01ca08945ab8165081a1d4c51283c714761664515868f141d12ae3a984aa8ca729dc4c340eda37e194c33580ed0f920c64072877b0f461fc41ed943d0eb91fc62ca89d3196a26023d1c99313c2284453e87a28ca719ac07680e50e121d4c8ba91bf0242000c1e383e720722084412909d1226194a335c319044a1ed407691e9024217648df831901ca0c7c112840d078e1e640b285950f9219ac40887f113a64abc4ec4811819e17a43508df110211fc62ec8595103e20844118825216e41c43f89483140e1634504481f8bf24fd450f4811a3d2033c2f486a109660b3c165878904f62c6426e8f6d06b60d942e881688cd703b48f481210bb246fc18c80e516ae1d4c0b2906b144d03b68df80ed102219ac46048118cd620442f387c901da0f9c00187530e120f1c39586dd12e2207c4108825213a204c4ca81e9247125c64fa89d125ba2612335c7c901da0c6418f80e5044a2d5c0b2840d0ea60f1c8df866a92634f0c530466b93ea280c4fc87070ee619ac2ed89fd088e27ea408c81117b246fc07688c18632280c2d28930902346fc3e480ed06320c7c072822516ae0594206875313ea048450189f9078e1c1c2ec87728f9346fc4b885e70f921ccc515870f07c203b418c80e512621bbc8d287cb2756488c34e818d030a46f440883dd2726298c0fb832f06b22ca44608c87027e3bbc4154971871e0482498c9b512e11f263998a2b07c203b407289931406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce433f907f0b8e40f220dc70f01ca05b4396913d26fa190435186f10cfe2e6c61495e907f243347fd441981ca05b41f08c1686570ebc5004175802a0cac2f4845711d203940b68bd914020ed454d870f02ea2ab4293848f2752106443280cd258510662938ab10832014402391271662101c0aa41759566141c7bb82a702e9106600a870f0bd22a242938f7515610f9e1558ef886572aac5008513075e2a94072816d0d2605d61d78aa501ca05b42cc83092395035607294cd02d901de7cc8257285e436200ec077044230c40ba801d0b4656d406a893882eb01dc1f38027235e280a06ad6610ba617041f180e502da0c3c29185950442069461885f72832472c2ec868d02425174b15912911761aba03bc015044201dc952919702420dec9ab88750f95009e07283b102d900760ba8c31004e0054072816d07620072013c015004e04848cb8175114e4a92013c0271862176406a819d065641ac503432b802a1c1c1eb8773065622cc29185170a1624f450f8a210e0a15bc5f34175804e0694618807702ea04842ec80d5033b27d44fc8707256d05d62f3945c81ab16542ec86e32456265a013c1a5004e0f9c513906b0bae17649434077801a0694618837b030e1e64924402787ce005446492a4803b22ac952401581aa17cc00a85e7004e2f7403b88c7119605d4450891b003a22b443e920310e6448481988890b4259a20bac077004e231c00a85e717ba14ba03bd1bf002a179c0138bdd0832249c03b88d302ea47a4377966d11362e542c4816b1a6905d601380e5096205b203bc0150bce009c072816d12361392013c5b3004e107400a4027802a179c01388a1123622b445891e91151009e06a841902ea0ebc03b802700ba23ec2b38ab111fe178c2899419121101de1d780150bce106428680772c4a1b7448485dd220d01de00a85e72cf2155447d8077121105d60ba88b1033a115420d441dacf222d499e89088837107400a80d50be61c245ea81e723e906764b1817582ea4d1c484417592160ebc4654027802a26cc06a4015804e0ebc00a85b502ea24244679347121505d601380150b6a048449491bf11a603940b6927f262e1fec93a88eb0d4a23dc3bc878d09e23e1c94c84fb01be226c0ce85911109009e00a85b5119622849a388c680471eb4613840b25c900562da8015083a14f401185eb01ca05b40908929003a034c01391bf110a05d45fa84e482eb03940b691bf09ca245c072816d0c42184c38783df03e60e9435181752981009e07280150046034c0b6841d0c4214f430988c710fa009c98d8821216e480c4568bf50e1e0f7c0f986a3074a05d427340278832107427d851907ea22e200ec0e501aa005431080270836008c309801d0e0a17f499886a3063a31c416545eb921216d400a8027004600748df88cb214a17648df88b101aa40e440688ad10522a3c44445b58b6a1894313861311f20054013862701ee3e1a2dac5b5118e009c00e8015004642945ec88b10c4e228481c882d0fc2270422a94ca8b6b2f642d9d1bf121116c61ef8b6a86370c6c0b64567827e0494777455591220ebc444450d90fa0ebc4404509855a3c32273c87d298222e2272c3b511ed12c61de88ea89570d940f042cb9b0a0b2c0b644a38fe23de414d8fd088bb0fc45278e9488ab22c418b887c877f0af48ad42cd859a1abc0b643a18792205203bc0772b210cae2ca93b883db1c1c0d081ed2a160e82102c411257a08a20b6c205075e279c5ec832b08ba05b45398a9124ea231442a83450df50cae22e816d040a0ebc4f38a73147e49fc40884550bce30646188acc82db0cfc10283af13ce0efc22e89a30b3a128c51f81e917b22a44a2587a51a6a2314381816d21ce0caa251c45d077e08141d789e71346450c64e895488ab08141d789e70446115222ed1bf04090efe10283bf237e12c41d789e706f6163c5b486ff26722a421dfc205075e279c8f48811237e163c53d83e115220ebc4f38c31236628fa104c52108b9081610284a304120efc04b89ce877f128c4c189f10b2e12ac8924209840a139c10483c703fe000c1df44a3841208142518555077d128e10284a32706273a251c209078e000c1e789e6841327c42ca84e5139e068425189f30dfe440454a88550b6a142c28b851d213a08244f689eb2aee27a2251c4a307ca000c25144e589ca260c25195b504091396251820509ca139e8a189ce89cb165496491b6894727c425189e7095645cc4e744b1a3d22042255c2050a16145c28e89ed13d6459c4f444a393ce34349f9420593e208144e7934713e6128c5ec822c840b128c22a84b1094627c422a88110bb212ac4f9883313ca081454782308957128c10284ab07e610fc11844a3894613944f9820509ce1d3c4e744e789ca27cc251820509ce2c544f244e7926a288c4f844e593e213949a389ce89cb128c4f88595040a24d40818fe513ca480c1eb8873224251d4763959113d6578c4f444a393e224d425189eb0a32297a251c4a3126a27c427289e923625642272c9f1040a24d46ba86a50bd229bc346852324b23dea251c4a313d227c44f382050ea627cc9a38807139d128e4f889e7126a147c0db89830ea627cc9a389cf186227941eb8a94840b27b449a89f1040a279c25189cf1e762f641df44a3840a279c2518bd913e512ae25589e68947) (ReplayFast.packedGroup 6 0x1c523c7c01510a51e3600a904e8c5300543144029802a00a23b9c0e5061205b23adc0e5228501fe18e807e8e4f0ab469282651eb51bf62b5857903c5178e1588dc48b132bac5b0441b8bc60ab41588d7a883313740a084d4882b04e43fe43e58c7a133a112d1df0e4d01fe11280e500fe19b404583e5082a4334295815487cb03942c483e506f601fc542816d1ae6028c8658287186208943a7841321ee2f6420c841b167a3d3c64f8d8a80ff16241f2837b01ca01fca12888709bf137ca038255002218441ee83390b73465482d407f81ca05b4042807f06670ccc14f82ad1f8d0cce79c82a71e0d021607293e502d901fe00a858907ca0dec013822501ca213c051877300fe02148c7884b0a821bf41ce83330b72510c39845b98116411c0ec81cd06f603940b6875b28ae16e430685570de210641228bf9069e2e023b9c0e510320b9c0a984cb0ed6319a3adc01506f6009c072807f245e515c2a088650ed51bde1468cf68b1303940b683e506f611549b780d52806105685190cd0cda112c26884cb16390f9611280e502da103420a8acf0f32436430786450c7e0f942c486f70e9e1d6c3aecfc705363dca3adc2a71fed1d3e0728c0a8def039437b82ca8b13237c072816d027630922adcfc70562368220ec29b054e3dc21f2c41501ca0894567879921b2191420682e50596183417890af0c92156c1e3816d07ba450c1f2826128ae005c00c8af102a6036c0fc856b0ada162427d84c909721754380841d0e9e0ed48808ad08e9f440451d441d9492048220ac225081a03940b6841501aa35cc05186090c1e185c051823f05ca23643348af9232642640ed86d30ed11056112840d082a1c7c1ee841d1386106220ec225081a0f7420a87230e3e1c6c072816d0f32170c4b283690f963e6453192950c324df487b95c911b24dbca2b841c8e7726d450147039e860a9c78546fd802a07348f846f798221822371c26111b11b4e2c18573244909e613c816c8d630b3416b8d728d5f294c1d789d88d472b5456b850715c11a0682991888ca74fdc71d896c8c4f312490f8b868c4b376c6e185451aad18867ce8e290a8a3e3a309c89d1ebd17f607285f102d917ae2f58d8105623d122f5c2ad0bd517c673182931d1d17ae1558dd68bc73cd41558dc68b6b0ac46b345b385ce052a2b3cbeb17da17522afca110ca6274a2aad0eb0aaa142c28789788aab43ac4bb853d8a462bd2278cf73054a36421fcd1031da1009e01384f107f246fc457452f847e090425944f189e214bc1d783f911924d1c44f44f1875e08fc12084f1096622aa297c4f1075e009c3ae88ab04820edc286d54102d913c601383ab0eb9139e5a9816c896707cc61d43f9804e230a164c23f047612cc9b7816c81ab0b24613816c804f009c273823f047613c420083f901a913c6072816d047e08ec6138c29047609041fe84f0804f08fc120839f09ce03940b68027077a22aa013c02709cd13c638f8e3889cf207447180e502da0ed445344e5a75605b2267c5bf276912c600a823f26551156a0384df00960b2a20ec4cb02a5106620e84550cfe08fc11280e502da0c740ba8419280e179c2d0955f0d463c6433693e5119a13447ea841288ab10740ba80e502da0c7420c94070a76179c2d08c29129e4dbc38d871f278e181c2688a6a883b03940b6831d02ea106420e85a11736309a20ecbd92b6a0c740ba80e502da10642f385a1173635cc20d8b371c7d106e00a857d0b42179c29d823f01464f1c7a780db0dce1c643758f1920da106c656841d050a18a422a918f278647dc01444558b4214ec0c181f5099e155a20ec0a30b420a1c2af86170da6247a20dc015047e2a2497d86b1050d106618e822501ca46fc4ff85d92c9241ac4fe89f922ae2eb21bac427299e1b64397417582ea0cae112832b154905d61958aa501ca05b450083b5153605d46188a4482eb28041958aa501ca05b40ba8aa908320ed454d870f156623a42f881a107b60dd478c852b0bd21e4407395c30a72178420d872f280e06842f8808b0b4603940b683090fde110418e83dd090a51b4689441b8116168c36e8b3d0eb50dd61958aa502ea2aa40458a0108322acc1ed80e502da0ed454d85a315561a4c05d83750bce106c772841d08aa076c12a947e88ab03940b69581192635cc2008db8883b179c2e080e50c1e184420e8b83205246543048c3a883b07740ed81a307fa505220dcaab0116168c072872326fa1c9420d86a328364c9c241873b08821f3c556441b8cfe324491a902903b90dd61958aa501ca05b45008aab01761a4c0ba8aa90116106455983db076a2a6c38785a311d2106c20e837526fa1154351867f07ba3d6222ac5a301ca05b431c86430c8a2d9c9d7840707fa07746498c0c86eb0cac55281751552168c0458a0101ca05b41da8a9b08361c3c39783750c76191c324947f16cd0dd6474832b154a03940b681751552280420c83b515362aac34980bb0b46106c20e870f0e5e4ddc3c886f106ea095422a437581ca05b4555869306ea003c304831d1b72435c4864375802a14fc30c8ab311d20dd44258aad015e1aec3548cb30ba91076387808b0b4603945cd8eb312a248c420e872f231212c42bf85c716b652fc8c944b181ca05b4637831d121d1156072816d184e1004af4441d802a1dac9be86a30dee)) (q (ReplayFast.packedGroup 6 0x32c0b6427f84fe05b23facb3302d91de61da86a18d4205b22b2c56502d9033e067816c8eb31d640b640e981d21fd40708779054e2a02341c5cd0b8e174c05094130372076a310d13d06ae103a301cc4702d9034e91380d30ff2028c1d245b5810e0a341498bda8b4b3d3c05180d48b2704e40dc44e391b62bb21e1c2a5054e3732102ccbd0d9d05e6072816d05560a9403b956f1ca101de072816d0b2601dc32490d702f21c7c1028c24860f357c1538d6a840b01dc0bc871f01ca192486b859302da102c6b182b11d7505e60bc80e500ee192486b859302da36cc14c8f8482f3039403b94250dde424c271870f2766312c1f083870c92510418390d900560cfc86b859305aa0f7495e8205035a36cc072816d07e6169405a83c30b6a1f4c68f817919b916d60848df88b4b51a40fd8e3c89c70c1c03b864905ae039486c800f2972429c14382d51fae0c74865872d0bd251ec74585552031137ea5c8c1e860f0c1c07280770c92436400790d702da137ca5c8b4889bf0c1c2c9840f01ca01dc32490d9001e435ca2082cb050e0b9486588de860f164c98e40778b260394857816d09be16d4322807b21b2095c007804f172a01dc183840f024216941c894b8860f01dc2c980e50b6a191486c800f02da42bc027807b172a04842d294b909be095c1c8840d0ea60c8c183807f044604841c784e3124a277a271c4e321ea2672271c8c5034232c44e6430780ee164c07285b50c8a4364007816d215e013c03d8b9502421694a5c84df04ae0e441cd875306460c1c57f84e328d246fc462894c89c704845368683033e0e3c6588944860f16d4072816d215e191486c804f00f601dc5ca81210b4a003c2c984df04ae52e41c8839b0d1a138c53683071a9e02d445444e38b26039426f85b50c8a095c86c816d215e013c03d8077172a04843a983230d1a138c1838d4f016a221c49244e38b26039426f85b50c8a095c86c800f02da42bc027807b00ee2e5409085a52972152c1cd871b0ea61a3418386271a9e591c05a89db13be278428786a909c62db203bc4df0c06164c07285b50c8a188438580768c4316d432280e50c0605b4857807b21b2013c00794b9172a0484457840b0e5617a431080e500f65902310c40b172a0484072816d05321882301c0e5215e16d432290d9009e2e5403d816d0e1e048430188af08160ffc91e460381ca42bc2da864521b2013c5ca81210b26137c12b83e1060a1a340b6831d05aa0e6c16995010bd244f420592cd2762180ca3488a9a5ea221e81c8827108a2db22dac23b01ca1ca48a885b521ae322c306860f0c22221c205840111521c3c44e8295074922a6072816d182a440c76c488781ca16d486b860f0c1a18444438c15191603940b6875d8eba0a341538f96910f1ca411d80e502da1c3c82d889d052a12a420193d48b6b454439484df01ca42bc0b685b5110e100c454870f234a328445548a98b6a0394857816d1152013c45648a98b6a0394857816d115222b65ca88ab8eca0482454c0e50b6a0b2c86c860f050e005c31f860d0b2622a403f8a7512a2458413088de915303942da82cb21b2183c1438017110e316407290d90b6a164c16590a7215e1f5c454863f05d2237a454c2cb01ca43643078287015218fc853816d28f63a2c2aa85e38bc6404a443c5b50596164c07290af081a221c02790d90c7e0bb443f45b58e52454426f80e5215e102c2008887009e0d6486c939101ca05b4b0490af05ae0b54853831d0fae51ec74585550b6a3b42443c0e502da2e540908d4b05623b8cb0c8e1089bf03940b6962d280e507426f88872c12102c16544df81ca137a3b2c8a9054a0a9c6e08dd50a8a35522dcc70f01ca4e8c9c8459381ca42bc41c8b710b26501ca0e88aa8b2703945b88353115a164c86c87650c8a0ff42dc459381ca20e48578b71172a22b4090835302da012c455859307ba465489e84070812152c6a5849b054a3a8474b96011c0d164e456835301ca2dc42c98c90915b039441c90af16e22e540b688ad001e012c45594b90242169420288af9a960a647428e050a8a3a322d2c5a517ed164e0728839215e2dc45ca816d080e10245fb81210b26352a455cb9501ca05b43948407081222aa456c0e5107242bc5b88b9502da43643b2860f0c8a101c20484a9182a22ae0908d4b054a22a660982b11a9d16962c985a51a9d16c638785b0844b42bca03941d04490f6e52283db1565229e072831902d92296072816d00fe229445382a707023bfa453c7731e112296072816d0632229414f8faf08123f42452c0e5055a05b2451c6850c51005600a88be8acb00542b24759802a1d6207dc01501f5228600a8960913f00549a7489d802a49f244dc0152549224600a91048e8300543a041ef802a07ba243c015090d222600a8bd2910b00545774679802a19e2440c015151121f600a915490eb00548a94867802a2972353c0150d4d219600a8f1683cb00540f2482b802a20aa3a4c0150e911e5600a879490af00544324853802a2c9a425c0152575080600a8200907b00545c74833802a492a418c01520c1207e00a906c903b00547d04815802a53da408c0151a5d201e00a928e8ffb00547d347fb802a3c523fcc01510951fc600a92e88fdf005443347cf802a48323d2c015231d1e6600a91a68f2300548c14715802a) (q (ReplayFast.packedGroup 6 0xa7c1568c528233017c25841139152044c69f81191bc1044e08990fa8f0b1e1474c8de9021e33b2380d6050bd505663808159147e27b46684a619d323a7424f8e96946b1c0400289ed146a33424b5ca611f851c06380896a94db29b415382ad19f129b668c829f1a0129861568f0494bb0a7c797419994ba0a940cc4a5d83320aac7284a5399c233941318cde949b24c415d4a459b8e0a9c6cf409f8d421362034c09f00d200a2521c7f9074d28fe51a8b7302b128f6186830f145d28d65b98cbe9147195445147338e660f141da83ad13ed28be4b691bf1275288e6b382ab1cb1287622b80928a33071c118450383a2250c28c850315f9045608a80bc93db044c0868cc28e030444380496b9a8a046c6a04955898614da475c4c7218122a674c8d67021637a2401c86d1006194a436c5170a3625b2401c8030f8235d4822480395ba35d43e0475b8f22562a219c5170a1610cc3ad47c18f822b84287896c8f83148c285896a8ef31a8c1d78a208eb7145c2858ad88e6b1a2c31441ed834221b40f6886e89df59743548871100613ba1e2c9f5075e2a4a1e0c3c5075e0f02380cb731a8a04246cf46858d0a0a1a34acabb075e283a075c83301d600a226fd0c70d2912ce35084dc888f22a45114225945e089438084de852f18bc3e04225945e17a41128a2f052e1d6c322868d0bd212cc223830d0e6a0ebc1d687790e5623ac5038c370bb228349f6888691d714ac4f688868ef30ebc36e83650dde28342ec95c1140e482498f89868eb717a411d872d0e522e242518a3d292a031c06688328e6b111c14b85e9145e1cd425988a90e011cd62238a2f11d6137e35080cf09be266a223c75b145e111c50d8735154a27cc1de890e8e6b111c3ad8a1b052e17a451784b315761cd43bc87288e6b111c3ad8a2f0bd20a5c2598abb0e6a033c51e899a8e6b0ed450d44b38e1e07cc61d835b0e5512260f991891875111e25985e9145e0894259875b237e28742f48a2f0d42033c223890f142e281428590ef12aa137450984892869137e87791de89671d6c8df8a1d052e17a451784b309be1c0635080cf133628f439444b38e021c1c3958a0506b612ca26fc75b237e17a4b1184df0d032ac403d8b0e89bf28748058a170e6a142ca068870852f0a5c07885e9145e1a0451a870f0e1a278c26f800f147a1a3c3944a3d8b9e17a438e86ef09ba58e43c44a35945e17a407882970d021cb4778872b06b626544988a31801e221a4cac1f307d24e42340c995001e137c38781f307d21cac34083a2852f17a43ad8a2f04761a84067827b0e52266c5c486490b9e477c787963900a61e2441986ef0a9a005414b4a2f8eb61d52510ca211466141c5124a218a3a142c5104a2d8d963f6c3004a2b94761aa451940ed81da1802514c8330429288eaba8a1a8d1f1914443466b8cd61a3a4f9c3af237e54fa3fec61709221ff24f8c5e92c46221c267946293df52a439749eb847600a442b89ea93db173c2df804b13d7014c26b49e986be0d4c91d456985f630ea0f6c569088207b2435c59510d5279e1808303126a0ada341d3c705990a26144868281a70a2406945938512164a271c28909c5137e14484de93cb0a245b849e385123052112c2890449115614484548ef70a24a0e416d8ef605b24f0c289251105ee144817a913f227c0b649df948605b2423c84702d91cf639e816c8e831d040b640e581ca05b24ecc2891c7d06e614481b8890f121c0b649d79c5605b2442c88502d9273e1448ba891ab0a2446a49cd8512489a4e0c28921ad26fe903816c936b0a246ca49b38512447a4d6c28925050c8614483208cf30a2433c488d851222324d5c28922511a9e353816c934728c40b6482b905605b24ceca9902d91d263a4816c924324840b6491d923a05b23cac79502d9266e9cf816c8c0f0a2430349978512495a4cac28918d1264e1448bd680430a240104983851232524bcc28918c925de1448c208ed70a243b54971851251923f3c2890fcd258e144941292c30a2499746df8dbe05b2479c28911e5111e223816c92ab2c8c0b6494d85122e12398c2890e6118d631a816c926b0a24ae449078512241a498c289297120e6144883892570a24b294277851209da124c289049124a6144929e924f0a24a2049258512588248fc2892271246e1448f88922f47ec0b64913a57205b2487d5f702d9242e1448a8492130a24a1248ff85124c0a304c2890c1123ee1448fd691ef0a249b448f5aab605b2217c289085d23ae144929291d34e4c0b648e7aa9605b2471c28929a1236e14494c881af0a2406b4807900e05b2469c28927f9233e14490cc91970a24a2248c78512322a462d34102d92306603816c917f2d3c0b648bd85124b6245dc289280d22e61448c4a84af0a2412b48b5851244ca3b4c2890ed122c614490a6915f0a2487048ada0c605b234cc69902d922ae144902c858b0b140b642c1858205b2126c24d02d9096e144825a85730ae40b642bf857e05b2161c2c302d90af615e816c81a303440b642bb857605b2159c2b302d90ade15b816c856b0ad40b6427d84fa05b2140c28102d922a6144904a84f709ec0b640c9819205b212ac28904a9221e14490d881b70a2406d428785120a1a167c2cf02d91a7e34f816c8d3b1a740b6424f849e05b2163c2c702d90316062816c8197) (ReplayFast.packedGroup 6 0x10240a98997009a12045758c3905ce206235dc0e500061dac03d89792c0a104c0928c290cfe1aec3fb46f794fa0a7c37b491b97f60a7c62d46f78dee33e22dbc087051a31322b0c08705262fea217c25f0cc50e56217871f048a03942da82c7129e10bc1ca85b70ac22b0c12280e5058e581426584d10082012495a891b162e19b248dc245280603922b0c24501ca16dc21782c70e460e542da894f1236158438d896292370e5411448498e4619ec56592a28ac30dbc2b045b7881203942178245058e1c8c1ca85b5129e58144a684d10b6e0dec38d89632696163616380e5024255742c645b781ca09142db4395848a0b1c21780e510920e541b784090e464d2c09084cd0b1b30bc72b43959092246c1fe8369048a0b1c02480e50b6a253c21789250b1a0e541c9c3930d9d163603f8245058e012448d83fd105e0394217894f0b6a163248dc245058e012442480e50b6a253c217891b081a0d541cf8925018e34b4565491b80fe09141638049081220bc07285b5129e10bc48d858d8b1a2496391871b0c0d246e072842f048a0b1c391807f00921024417884912ca0da43e58125026e16d44a7832f0e361f9c2688857113a448c56c865b2805212607282450ac2102460445b788121582283c33f1c72443c70d442f848a0352205c975237e24f2203c4591b7d100621792f30a1e28ca190cbbd16f615145e74245880e102c03b80e5048a4b9438f8b350e361c8c0c2832109f62ac418e84011d722ee433690a318a218e487b932d0cb20c0c492847f0ad6168c4b1836f1eb2246c1238957193a2692122c40b00ee101c72a840b080e039415582451ac60394203840b064201dc283831d0ea616dc4468ebb0e3e3ae4467866d2a561004424823f09f6028c996897f12f62ab453288dd12ca4844024881d138d25fe29191bf085d2236287850b0d5225fa2dbc2d70816101c75e45078d7a440c16b82ad1cbd13868698480898f131c283851d1559131e554850b154d10be979894486430c8456a840b080e03942db888d130a18e4336846b159219fc03b8b0d098e12dc38f871b085e0484577819314ea13841b48931073617545d282ab16752bbe72b82ab1a9526162db840b01ca01dc579488d8b6e102c07280771445212616a93b1111916de203840b15aa036475b44ef9d0e0a4c72c432195aa2ac418e84010816101c0728aef0b6e13bc84391f3117a581406c83030926134438f8a6b10922e0c0ed8e370642168c23e858303bd212638f88d509c22b0c29f85cb01a63e622dbcaf105aa4e0456a867f05ae0394203840b15de1a34558831d060a288c57982770b6e1c8c3a9871f0e3610bc25b8479289e2cd409086fd0d9626142ea884110920e6c890836920724c1a579ce5b055635a22dbc535239a14dc959856f0b0616dca2381de95e3102c072840715aa0614577d0d3157e076a576d08901192b5603b840b080e2b540724ae39cb20ab47684adb91f61752537c5790aea15045374ad98ade15cc0384ad59caa0ab475d4ad195a20a6c1568ef695a33e4c1498f3495632ac4168840b01ca01dc9724acf9b8e0a647c94acd863a58140724acb8e361b3a558c0e505a2102c87f8ab09593102c072807703092b1e1498ba4958758148f984d30e3640ba55fc6451567013c4434ab1ac163a246b4829300f6396a555caab1b220ac47cb4aab85360a646e64a999f020a641498daf00f63c721f3c3e705322a6254dcef30556362254cc2931af92a4e33e8cb70c824a8a3f9c7f305620a647cb49ff80ee27624fdc28d1b4127e66c482931aed27de8268d96930b061449a85a890e703cc4fb487182422a8a1f3c3e71b21169e33f86088ac312a42b082a5053e0a34727880f1ab9158673e82990526357c4078e5088ab115406a45118332039227fc4cb2c0913be020804903b513a605181b8836b06d46d343cb8cfe4a8a079c3af01e627448b98a0081e70ebc07989851402165c07c819d9052180207cc5170a46147428589fb126e27e48b389fc81e70ebc1f980f9078a13a4501920310e221cc3be8845224206744fe80f3126e28041d785230ac2564498089fb158e27e2079c1a5075e087c8978a0101e627e20cec0f9075e13a450183cb126e05d435483f3078a0ebc901887322421c1c013850b09fe4c6c4fd89ff1e3206744fc85a709dd0f2e1f980f9078a0ebc2748a03240621c442283ca89d303e41d79383126e28041f983c502f70f2466740f9875e009c0f995ef2c6e0fa4547871701be24dc4fe8a01062e13a450187092bb21f3435a899d05de0b5467d93a70eb61b5c7b489fb113a192434d801102f503ce07c8027075e5644288893713f603cc293848f042a06a49d48b1300511ff630787fc890f0c6c24342a1867e0a824e1c33f1385117e290845e95230fac9714a8d80ee451a545d5c5058d00768df801c84df1a6c13749b5936a0392462c0e511892a2601f953c80d308f403448a3847e228a304c60901c90b1e9b782c68f971f2c0134a87a6ae009a542c2410daa18a2100c0270401221634e88849117039444547318a821cc2167cd73059d16fe2df8c8c94fb318c67c4a7b810e29de146829b18a529ce176821c94df01c401448e386b2238a51fd02f12c127b6877877b11761362454c8a91de60ab47c148a985260a6c78f44b189622f6c1538bf28963)))) (q (q (ReplayFast.packedGroup 6 0x24c416983a280d3173429d80090f12172c13683a70a760a645a88b3916be2d2c2a2838d14190026034829102ee0024235853b1efa09cc958864b047605fc350827118ba307432d8b1b0c4e310a148c06918f209ce29d853f281509c629d92b10b9216ec3c582bf09b505fe15c82bb055d05deb11800880d30024b11853b2562172c3fa400980d205dc004835906ca0d7c19f85cb0b761cbc15d82c5010e317c5a6838d01360f0413987d082fb0b04397406982ee00241ac836506be15d42b5806902fe120c869817c82ff18fc12b417d82ee00241b2905880d301a40048abf02b7056c5ac82a7168d056e15282b118a501a614885750ad601a40ad8a7b29b209c409d88c70905056e14885750ad62454241847d02765812034cabf00130024324817d138205f4034829102b62d1c25982b1010e152c629415b82fa00240ad856b0aea11fc324829100ee35b40a48b3b056227e45e3417d82ee00241b0806902fa05dc004836100d205fc0bb80e500120d842bc815b20ee15ac2ba847f00d2021c62182c1125e0524118415b80d205dc004836102b6434c621415b80121924493806902ee00241b0815b010e05fe1598c4282b705dc004806906c2056c0bed4a91885056e22b8b4d18e631f431784a711e21e72034c17700120d8411d8541060a01a40be808702fe25cc33b8a7702b631e423c8177010e0d841ad849f071a317a24fc177060a172c2e6835b074e0d841488c7318ee546463e849f12bd19de14682c482ff05dc004836113f505f60348177000e0024324817f02fa2d6449382ba82fb14fc2ba856b02fa11f445186bf16b905f623c8b5480d305dc003800906c201a40bf8b4c80d305dc0048361000e2d340bb8087051a093400483610a8205f40348b1b0c4f099c602417d82ee00242b58575090611fc1b0857920ee0d6c043828d02fa189c14680e50461189e043828d01ca172c2e683a716ca2c1c5da810f071a25720bec23b0a8215d42bc880702524634038400982fa002414885750ad6245415f8483027258120bec00902fe05f403d8a7a84e308ec2a085750ad611fc23e88cb02b505fe148829482fb172c2dd82c50e5d056e0408806801305dc1488457047614fc2a085750ad6265c241862713762c0c4fb800916722d445a39059007a40542a587e516ba021c85f8677100212cc1388783169500264fb833f0a76001c0168b87189200f40fd87e90fb228640ad87870eea28340be817f075a002403a95a893ef2d7c0038c56937715ac2ba899709060a4482c88cf0581189e2b58575132e120c31f8177052229d44dd829102ee15ac2ba8997090618fc4fb8a650c4d29d64fb862716be299682c89f9961a0b0414c808693ef0c144fb499782ee115c82c90d313f2265c31389f793ee001c5af4997a1a614ec50c8a75141a0eb415d8087071a265c5324a758b9a434c32280450b96056c0038b4d06a6221c15d83a682b70e1c62b8b87189200f43f2815b0692299661f8353188527ee0038b4c93f305dc82c90d3052e27dc29d80e693ef189c00389bb967215145a841778a7e14ec9ac8177008a52bc82c4297973e07ec5af4177852e03940bb42978ad615d414b41778ad615d4241863f0a7e14ec3788c3306fa05dc4398c85069e2e320bbc37d0b9616ec3978c330af241dc15d808702ee17342e5853f0a8230d20bbc3af0a7e14ec2a0833b02ee249455183c502e60e345c54177875e14ec0bb8b8c934b039c4cbc313143124be22b8b3b178e2ef45bd809b03f624ba26bc77b01c90a5e485848285230a5c26b852b0b9216ec4cb84dd052201dc6b642918c8a12cc043829100ee221c483800f12621ad43aa8c5a932f0a5c46384d709960a5c2958997241629ea4cbcd6d048a32ba4c7c08709670a641468b46852f17242dd8297096520ee50d831712890a5e11d85cb0a8215e42dd804b058a227c14b8083107641dcad3872e90770b142e5853b0a8216ec9c29404852f0ae404382c501ca135c295849b08ae14ec2a082312aba263c5e38bbd16f62c1c317802f08461fac41d8296931f08c48348bc289af17242ba85bb0ad6135426b847f08fa232c1624985824226ec1d7898e92ff14ec9e9492581e6269a3b8c771241624940438645051a529c5d84771974a2b1c043829f0ee22ec2492d20b22062f1a3b8c0a305a206e4583877117491aee4fc8299153517f61498b3e89e30a64278417982f203942fe89250d75259628b8523127d05e60bc896492eb27ec6c8496580ee24942fe80e512ca17f449282c692cb09144fb495797f62ff42ea493d968e0a7c59f49258cfe17f4072854b254618e4042867f01ca4a8c31c854b0bfa09140b247f78fee0aac1528efe8fef366414f8d768fcf0aac78246e3848a144235dc24500ee42522fec07b01ca58142fe8137004201044e786bb11360e5235dc0e50bfa58144e7813900f630a22fec07b01ca1dac35d960512f217f433f831d254618e437145fd81ca581403f89930bfa253c2da87f70e461c6c38f8395124a1f9c9a58223009a16323fbc0e5185217f612280e52c0a04f42fe46bb959a039403d96050d7604fc08088cf01c91aee072876b21462b34072807b2c0a1fdc35d893d08262a4c614812509ea0ba440c493d8812494a35dc6bb0fef2b3403d80e507f6233461546bb959a039403d96050d76) (q (ReplayFast.packedGroup 6 0x37bc2a28ddc831b01dc04240fd9aba0a346af4085848a021440380850e3e091445380e501fa09140bc80d52c0a049420180850daa088431d88a317c2199a07ec4090806021436a8241048a03940c680d50afa12c410b839d0736248c47387fd044218ec4518a850cb6257c18088f301f9088607282450665085e122818d01aa03944f1860f0c2e091407286670665063638f808481fb1c9cab74093909e0e743674085863e05e412280e5064214ec2f28217080602142fb822301260b1c268934b0092258c89188bd0ba64972049c217010a1024201831f02f20c8454185e50482091407288a512a2024c2ae912302c615cc10e80a901fa1e641448338810b0c8418f8395010a024e07288a502f2179429d824509a212ec5a0871b0ba9021618f871b06420c7c0bc85e5224615b42ae80e5072a22941108217045210242018a830a76091447586cf126a0f8c0c6814f25fe471c04980630602446c042418d82c60904531818d20510f8e18f817906422a0c122828998d6021210bc31f02f20c842f2853b044209140728217072a0ff489183e30ada103414483910db224d21fec4d103310f8e2f2855d02c60d548868198842f05e42f280e507fa22941f18219042e20c42b9843522450ff60bc85e504820b1c9a5804911350c8618f824501ca141c2888321081a23346044321863e05e428884d1097e134c28381210442091407283fd072a213c1ce88a517461cc42ea955d06410ff61fe831f02f2144426884bf09a6141c110824501ca4e942c688a5109e0e7444b45118dc6141e110831f048a10242888507048a1fdc072450781ca22940bc84d3097e13442658507109e0e746c989510452033409b882f06de551436791a10af625bc23f84c692a305e407288a5109e0e7405184bf09a617dc11185d50e6226b429f836f067114462048221063e05e412280e5072a0b1c11184d3097e2534aae836f19450a262068391230d088618f872304420914288824501ca10243fb4221863e08840bc84bf0512213c051839d1b26283c367857f12a1283e2bc895180fe03940dc89ad03ba10240f0428982f2088412280e5129e16d4565422180fe091407285c10ba2059c4528395058e0884144837b194522962e985c70b9a17041cd89348e07028c93145a58e06530a18fc0e5063e1692381c2ad0e05169612280d5059e028c07285a50bd21da4b02836f114924e630788fe912b3d841318fb28b673fe435e8fec8abf46fc50c43b98392443a0d7c2d10b6500765ec8a0f1422007449c807f130e157c1dc81af14161aa4285848d1616281c36e8a8302421764b2443b99412299c52f401d941e3ff400e83b8835f088c1f181ae877332744c341e590d2079499e896683cb1d54434942d0b4607941d5919d12ba250c1f681f30bce5954854961683cb0cfc3848027034a0eac8ce895d12860fb40f9853b0bce254421483b9112a1d445bc86f30dea1b740f290290ab12626abd898894ef0124419855114eb4d7c3024a6994d207ac9344a69a4f22752532c2651a4d292e98492c693f70584a0249f99e4a0a124fbd2810a2e1aba29bc5352c8e14da4f8ca131432464450a40eb8ade03aa4f7c07f032520ee9c1883a937709141be499b854a0a9c6eb4997932e38cc1a58f10932f0d0c1a08e1c92e710041d787c092d72a84287895892bf1b0c360829f1e8124f603f910c925f120c29a4911805202b484648e986c60df2353c2eb05de26822ddc0190a82057ca74458993361a848ef45678482004c0128f4a850708ec11f80d484a3541c2ea401787d655ac00b8a691ead005eac59593065e0facab58867102a162414180170ae61a9cac9832f07d655ac3898c230b46072c0eb81d50a5a0dbc1288a9114c625e40a74283845a08c467d95ee802f0facab5958b102a1c4c61185f5050609443228a9114c6416c8a8801710ea16ec8ca8ca1045642241a9948685070fac19795932b1655ac43388150b12343c38986b50bea23a41418567234a0b3c09f876901b6239c0268309125e10cc4888ae4925f0ebc2198a3712231ed460945678e4626cc3218567052e56b4a8d839b06d251cc1b6456792221c4c09f8769139e0db4240839b15d6546c2b3829f189923a62da82c700da3c022c4cd6d05ae050c0a4813d27aa416c4d986450c8612042c448e792d60a9c14f8f348fcf1f9c6cf46a794e208aa197c3eb2ad61c4c473827911d20e9419785d10d4d03ee07d948d005123c61de8958909b0a1c18d48078e3e0b3a400c0451df502e652580b88fd3473c0388659212d1f9638788fa8fb30fbc425479d87061aea3c5cdeb021a35ba05cc93b017228523c3cf370556372a3c1c1a5042a0b7c9194285847e0a143ad47758b7e416a33bc22d0be1189e229924e8b974e441698c3a89bf16f468844db845a16a2259c2310b51127e02589f088230504b0242ed85da2e2c1a58bde85db0d0c1a08b7e855f3bfc4268f4c852f24f415282ab17b50a4617680d484e71044122840c80d301a4004866d18f109c686d83c082ff19d43178039094e137c8a0406980d201ec2e585bb13dd01a6034817f0a7e14ec9ac417f80d241640bbc8bb058101a629d80090f1217342e5835f06a60d8482c82c102ee021c1d38069052e0ebc29d8299076a2d4459c854502422ae20bbc6450582221c00785cd0b96) (ReplayFast.packedGroup 6 0x1a8407281910d420b34021808f113e0394067822d01a21f040d38183032e56ec2d0826f0dce00042fa870911f223a4aca811503c5000607286a1059a033c0c185e9093600043aa890f06e9060e35082cd01a2010c3e0808f113e0394067822d06c641d40c146698ce20f020c1c6a1059a0394067822d2989023e35082cd0086023c0c184fb01ca230c013801b02d6034406488f10316241c36e8c550cd1241e35080e5032123c606886a101ca1f040c8c72924ca1fd2047c0e51186006c35082cd019e010c06880c911e21f040c88a83011d23c6013801b02d6062c0e687cb0dba235641f866981ce42920c1c6a1047a187430a801b01ca0b34067822d019203540c181052a5619a46c341839186060c28e89730a4641944b34183804e0cfc11e8ed11d0e39646f48ced030639c2447c0e506f90d0635082cd01a2032406a8ffb1eaa1c6411e82dd190e56543144183806235c2021c1610a821a8416680d1019e035407283410bea1c243fa96471246060c116804300320394474910904c21bd4933404381ca08b42fa815f0a820064474804314ea3ae20c1c0d501ca060c28c889a830703940c145bb90e603cc8df8aa4830717d401289c50462072c2dd8181030625cc59e8bba86831a8416680cf01ca126c06a815f02c61d54000888f113500063aa822d1d1e398c7728eb1125a0d04000489b83520b7c9d2488f913608c40e580151ff51f06b3581908f3736943d24781853e3cfa049c8a501251dc6a8a8fc48bf73f9c1028cda851b3efc1468f8e8b233f141468f94839f1684afe40438086073c046455d85e6177a297c45715cd13fe46382b882e718ec5424171875e287a074c295063102d607483af0e2617d405a960511aa17a405c822d0ee225c44b1896103724b1cac5959310ce1f040b9830f02e20b5c97284ff09dd05c611688ab09fe3a6205cd60511aa25341ec87cd19f6219c7b440b581d20ebc05c8a2f237e0f64aec852f016a0bbc51e8803087e0b546cf8533077a219c55240b9875e08b40b880b9120e35b46af4171845a05c443383af02e602d41de8aa51482148c18785dd20ba037c07089a9154105ce1d788f082e308ec11f818481d308c4ad080e9237e4a02074c93b016a0ebc0b889bd0a46572c1d7893b02e226f4291816b02e626148ee858b075e05c44de85dd111e24ec2fd8823105a1fb43c08867136e164407494fd01be3f744dc4173875e26f42ee80b50bce0c3c291905d077a03844d389b90dde4f24ac94171927602d411883af0e2648042ce879b02d605cc0b88ae5154a179c8d286ef0ab91e6e4aa879b227e47924aad201118607a449d83af077a468c552886715b91576154855d2696194c4aa8d66927724ec1d78a2e92770f84118893b128a56848b9894a840b22e4102871f28211f9e3f3829f054a35ea4bac22d0331081645c864100921c7439282050ed64a8c4ba867f129e181a102c71d117208143a789ac92f7253c2da89628e9f028c050894f0b6a1b3a102c6970e3a1c7c02488b91852278c102807f0e9e25ec6118eec840b30a411f80c7099613444e0854102c208124e0c049016625ec0148a63103a1e944c181530ef254549f4497ba21a45d4aae49758a7e16d411f867f0c51257e1ca822300ad2546093813915b1250679b82931f2924e61168c2a91e727cc439834b1e7d00563948605264e538cb2c80150e5923b635b91648cf318ec33c8a850745234e0d3908903c122f66b680d4915708b418c48a79e8a0a7c7e844098812015a44ec5a1278e207a44dc1c90461106624884188d5b1ab41d4489784d223b477441158f224222016c09b005a045244ac18f14d6065a418c1a514e520be81290230d7e3f323f9c9ef13591c9e458891f2292137405188d28dc708ac11282308db3186430887cf0fe918262b892d48bcb38bc1568e1681af131402680d68ba7039c4ee85a7946e45cc50c41b5933606d2195c149037607040e185830ae601fc18d85a708fe588c70d836f10e646fc19545a78cda169a14dcacf05620a6c6c745a7863601fc0e181490382160c8648131027a169c2e983af14423fb22e9c6a31fd9169e279848f1ec613dc16b875515261fca2c6d17314490f5e64183af237e2ba41eb86948a232254793450787322b6a278c6e70dd618a226bcd33116110361528cca88170a9c1588cc287fb0a6c7b843e392f646fc4a0439d89e225d21b8c5230a3a102a1b2c36d004d0c7e2fb84d309a214ec9a5912312c615bc382430780962b0a02bc24501ca0c1c18f823f01461dcc02b804906ca103406d89ad00fe0e740c6884f09963a443878e9500923bb41b18c232aba298c54181532b4a0dc4733439d848a0d942068057063e0c1c07283e306310d9612280e5063e0c1c05185a70632015c1ce83650c121a1c30f8617047e227414a4057860e0c7c051824501ca015c1fe85a70c1224e418c43fd80ae091418f830701ca135c18c867f00ae0914183877309ae021418f80e50632278c8ca871f02f2134474b8e071d424d2c8bc405780ee0914072808500ae0c621f1c0e50146258403f804b06be567c45588d3221e16e21cec0e50b4e182445583188643183c4e0431f848a0394254830700f630aa07ec0fd054a0a6473e4307848a039403b819885130a2474e82a51ad50a26158830684430d649b242179be6))) (q (ReplayFast.packedGroup 6 0x1a5c01380010bd2425426584bf1282010c090853b17aa13c48178213140203e469681b08093080400090950bd2080489e8cb703d2008c00a80010996081c4a084d1099617a4090934b1506595402484c70ade09242794121824214e41098a0313ea28042f780f90bb2142c2c589d113fa07b49014213a37e305a103c5e9040244f44ec8000840307a401183f3000217a438f895f048a015c0c683950e36253c163874f0b6a26b49d986cf099613440dc934b11a249341068c390dee0c3c088821683d307a4000820107620072100c3bd000107a600083bd0bd2000438780230b620e5484a84bf0086132c4a0913d0d361a5c013897f0baa40bc0fa81ab09e206c449e89ac836313449e68557144215bc47641ab8de21fcc36a8cda8047008c0004191a5ca0002021c5c70efe255a00ac0150006010c000875303070ffc2f84043802a1d4c012cc29000100563848001002a0b1c06a85b5099630e40c1804318521c7c0c880f3148230ac04b81250049064606684d10bea1b3c0c888951d05064639881611c31010e0c180151272000200ac37d000217d438480430322005435d88a90272033406381db0dfa08040b086ce8323010c000837f1d020a4c72a40438086060e00095d90e65010e021822c82eb0b7c4d04043800204f41be86ba804b05d4079851d0a164c8c54e401b8286061200acd6d0003039435082cd01aa033c000801b002a010c38487f5004a323c118818301ca16ecadb837d1c61060e38487f50dba039421f897301fe081c46140ff8e121fd437486ed0e820c92012c6a1059a000400d801500861c243fa80ff0dda039406781910a8200940d585f50192060c1b38b910ffa1e44abc883c8323033c072819083574e940c8d07303070d5c1238115822a257207fc0010d42039424d837d01fd03de120836481c347a41be404381ca1d5435084e7002a000416680cf01ca126c07080430322040c8ea40e18d42005400d8001059a033c072849b01ee3bf47148f9b007618c411987b10fd625cc07084c50a6a4e547c740f781ca03dc1c5895d01ca0456434869481ef39047958f8b01ee4022021c2310305005602189bf0d420354000801b002a03942f4872d0e1a173c39483c705be0b8495984f5089e13ec0d88605107a23cc72340158d42010c39485e90e5a1c3427389bf078e000416680cf01aa039424d811509f6131416f82d90a6a06440d582110462168c0d8801503d243f47fd42078b2a33f49f941e98b4641dc64b883d06f906c607288c3237e2a5446441ab842a53b40d59229229d064611681839d1e385473180f71dc90456350804300020b3406780e5093625cc070cf951e6e406c07b8e428087010c1f7811480870394350801b00860b3406480d501c21d5438487450d5a1fd416f85e92566240422781f9004a20f2070c0e50d42006c02180d5059a033c0c183f101ca29a417083c7060a033c05986a10e12200c8d2819101c225b498c894281c30f1c84f80e115be2adc9858ae0832303944ea92811a7627720c1c0d501ca0f1c16680b30306252c667928083070ebc1e3830501ca516c4ae8a0b0a1e038410394fe8087006c00086a101aa0b340728183191e033c05983c7060a039486787550e121fd436e819110e603cc0218aa51aea1774ae08a9c8307006c00080e503061d5407287090b761fd40c8d5b71c11060e2fb801b00021a8416680cf01aa039416f820f022a1c243a285bb0fea56dc82a82ed12e6248c4cb411581ca1d5200dc90f01ca006caec875480371a84166801b01aa0394647401b8036243c27280e5022a0d5c2868754822b0004350849b01ff382c75d8e551d0203de43c823280371c3c00086a101aa0c1416680cf016603942f4801b0a8207d41d291a1078e03fc44d888f01ed03fe350890f01aa26ec07f85e900021a84166801b03ea1c3c2a080cf01ca4f9c2ea84bd2c2e248c06a83a5004e034400c8a4309ca1b5437882e10c76045207fc70f003607d41d283c7004e1a8416680d10032290c27285e90a82468400080cf01aa039484880ff0c06089a08ac5b31fed03fe18280b3113603de5a1804390e603cc4ac8a41154225ac0f490368037139436e80010d420b3406780e50912006c021822701ee2d0c439892501e6256452081b1154503de07283848087006c27286a1059a009c44f870f0002035407291892bd230ec021837d1659010e27280d1019e1a8495f90b905c20b7c8e6401b89ca122435082cd004e227c387890f0002035418280cf0166039429d93cd231257a4462801b0b420df483c88d28037089c7048873124a03cc4ac8a9d04262a92000c001003613940f985688037006c07280430b75023e3c889a08087006c01386a1059a03240688043032e443400085f72b76039406780d506fa17a41ba8e3914ee1b9c04785190b4209bc1a0408f938a2b043c1401b8002010c0b586a101aa0c1416680d10192033c05980e5120e1b7437783630dda1ba41ae808f0f9a006c44f80ff12e603dc08a869515ca286c0f585e10b1e202c5574115a37e315450c40f781ee0ebc34a8a370b1e59ba07fc0ff0fe24efa07bc3af107e28342ca966e811f1bbc36e816b01a20324072808f0037006c46a88c2811f17a435080e50eaa1cb438684e701a21f0406480cf113e20f422980f7190e1e0c28c924e8003) (q (ReplayFast.packedGroup 6 0x15602a81bb080a01dc072941100aa06ec202807701ca08040bc84bf09a603ac33f80a3003a01540d581f30d362fd489e85b906ae25fa0d5c0eb014603948f98179037608a4470805503ae070c1bd81b9139a132c26884d3003a0fec20280772c621a6c89e897f242e06ac65e877129d20dc4a5281b11a2506ee075801d07ba104c16880e500ee398c73d82ab1ade3ffc1328cf481d701dc02a80e501d630a202ac01d00aa01dc072870f0481015600e805507ba09ca02ac01d049205e403b80e50e1e1a6c00085e9227a01549d989b5045206ec4bf81c1081e2d041cc41c1803a1c3c00080e507fe0e8c2e382d10c2607040ea81cb26be05920e5d41f04b906ee0bc8001047e1a5c38780e50b8620f41b38205038e06ec0e5818707fe0b541d185cd0ff21e4c3134055803a05e42f4913d00ee00041f0870f04920e6c1c8840f05aa0bec11c85c300aa49b42bc91a105ae23ac00e8c3100ee03943c38401237e2fa444683e3193a271a02ac229003a05e42f4913d00ee00041c8840f04720cb417d823f049209bc94d8853085a022402a426f80ee19b412ec16501c908e600e81790d3601dc00082d505f60e4436a86f113924f3411485a10672068c11c424982f201dc00080a3119a103c16880e5037201dc30941f983f252ea120d1c30e0108ceb11883913ca1d92113c66b259e19b210bc07b0951084e1ee801c81f314cc07c41b18e7646fc1ed41758816346207cc555004b00941588a44804b3f0c1528dc6803b01dc0728025010a03e41228409004624340ba801d07120a8a0bac025048a03e406a80e5059e278c34380a3116202142be84b100ae10240ba821306d20d9c39089ad16ea1752012c0f901ca06c414181b50946278c30786170c3e0094103c2950403229c0fcc2a70a1107b619089e2836301dc0d841e9a0120ac46dd41b181f203943d685eb014623ec18e91c32c0903e60ba80f8831b38c41028e3882eb03941d883bd003904867ca82991b9503e60bc80e50bd203e4122871b00ee0004427893111620a5c5a087b681f305e42f480e513fe05e407280f9080a01dc000884f1e9103e603b80f9060a05e434680e500020b4c18e82d1126209cc00f81210c2641f40e3907282430ed449b8a010a46165451640f9803a05e4072807700020c7442791bf280236ca069c5e90f9e0094374872a804b1f3c3c691c28047100c02b40018036008c02b85f10001008e00d800100460b1c12290948047006c00a85e9004603dc012913d01a60fec80640d3803617a400a802301ee009489e870f0b86000407c80d30b6a0e4c31040d38046006c2f4801501ee009489e800101f2090438783ff027a273406980410c2651b47fd40f986ce0e7c1ff820481ef10240c6825c804b000400a801b0046170c2f480f7129a0094202907306f21c742b0896281ef000409e8c288047008c00d40eb880a17c2024c13d09dd006e07c869b002a000407b80490e3e1c6c00d81210996134406680c701d605d45418481011602042b3802882eb000400a80f90d36012438f871b024203ac07b84cb0bd205d40d884ef03d2215c4c1877881d7170c2a080eb109107a6461805d0a3a29420d8c7550996576427781b1198e1e820c8cf9105263cca0bac755018e033426585c3027a04942da8c39109203ac0ba821f2bb2083c0c881b18f520eb4351419189960c7c2b385de82eb07e43bc88812556433cab5412180020f9c00dc0f918a203e400d90a2810f0ebc8df8ae08037064402480f701f20054000861d0cda048400d8001002a03e407b80490322187433681210cae1964043852b029a05d43aa40878002005407c80f7009206443368121010e14ac38d871f0b8606c42e883f5210a0cac3ce41b1810e094c23f85a30f39048629590ff0d36170c06680c70272049c0908a6f1091064607c80490e3603dc00a85c300020b1c2da81830e9e1b3c33681218e3e0334a71871b01d6134454181212aba0e0c46e40eb8b86058407541218b8620740c080eb8e620db2024c001185203dc07c8001009203ac84a84cb09a204e424088c3128214748df88b281d7538c024c0f701f21a5c00a85c3000217a4075870f0e5620f484a8561099612fc2688049019a04e436789410ff2114c77a90ff12a211fc3bc40eb81ee03e434d80150b86000422390950ac203340638139024e04f402e91bf1dea43fc07589d5075a274a075c8330352224407594e481ef0004090819101f21c6c38f869b0d2e005400085e91ada1d542e185b512f61b3c07b879112722734615820f041a31b44d04191800235b4614418583e60fa41d241219ada0b1a047c8f9011d03e606a82cd032204f445e800080872d840a48184802b00540214049819a29e42ba8880808703e4024804300021eb484a8c290282049c25f8941076e0ef450d851d0a16284c7da8a1681f303e40d885e90e5601240218001212a04844a684890ced06c600080f900921c3c38587ad212a1c747f3894d067504861db83b1145e2aec29189410f5a132c84a40f98092010c00085e901f21c7c38d8121036228f46308c88836325ec16340f9800203e406a4183858e132c06a401580860052043c087053217f200ac0150ea9048600080f9808635b2024c5bb00870004011820100921c740218c29030657a2021c02300921c7410081e9002a) (ReplayFast.packedGroup 6 0xf4a1c1c421070a148c1c1455586f60ebc4ed4365931a0ebc1b2402da06a00b22a9c0d502720b32001c003219d038600180e087af000c1eb4539800622aa28cc0030dc5142600185ba8a0b000c4ba44f1800627da26dc00313e1134e0018b04898f000ca3044b3800628ba246c00312e5122600184b2890f000c26d445d800621ca229c0030e65111e0018694887f000c357443380064a02217c00313e51086001886c8827000c21943c580060f12207c00308b9102600188c2880b000c3d1440380064f9a1ffc0030f690dae001836a87f7000c52d43f38006402a04bc003012d0fc60018a4e87db000c4ae43e38006252a1f0c003116d0f7e001875e87bb000c7a843db800629fa1ecc00314e10f4e00183d881c7000c07143d1800658521d8c003207508be001822e8747000ca16437d80060df2116c00304590e660018904872b000c6b6422b800608aa1c9c003153d0e160018adc8707000c4b443818006285a1bfc00315410dee0018a5486e3000c570436780062b921b2c003136d0d760018a0486af000c55a4341800626ba196c00314350cae0018a14864b000c552432180061d5218fc00314b10c760018a46862f000c4cc430f80060fc2151c00315d10a4e0018abc82d3000ca6e801104b2569c1a9816906d509ce322892684df58346b7425d8506134416442559882254a124c53b00121e22122c2451cc20d3c7004245869a0d2c70940b98006034c05c819c8483022c0ce423980060e12118c0031ada0aca114c00314160ebc55b42238b7a173c39641bb8376084e73f93e883773a8c76b81411add045600187551dad03b624792cf03390176001805c810f000c8ea91d0802f000c00b819d0b32075c04384430dfe166c42e89890cde4e0c1048a2e802f005c0ce83af01da045451b83af037626440cf952d03ae28ca0ddc0030b321bfc43087e107920ebc41d83f6822b4cf40ce40ed8bce0ebc3848017070e06741d683ab02da03cc8f486ef234a1fd4871868d0ae203b44c883ef03ae1d4452b8ac481db14742cc8313145902e681884210abd02d61d580f2802f005c07680b5075e067408a9215128a148405c4115816a06748b4885d108a03b40f987130c06075c0dd830d00ee445a00bc0ed022a579400180ed022a485405a860314e2161400b8205876e03ca08ac0ed033a147405cc00307da4864ab595d903e6180c0eb871705de0b5429a80b90fce1d6c322802481db000c08a80b5075e03b40eb8a0a81db000c05a83af040a087c4c3819d0d2a141441480ec840b4e0c05a83af040a26c45054205800602d434a83af033a141456980ec816b000c05a8a2f040a084c35c8003033a084c3529215131212340434213a42a07cc38981ba816b000c0ce810704261c4c0f983ed2bb202d48ea865311064b5c2bb85370c060b5414280b9061e009431c8fc0810f000c0438a16816b02d40dbc003131102d600195d9020e02d400181b71435084e0018205940a46fc34a40b5816a09e20f7c24d059d0796495831883af040c11141c3a2fa491a0cec003040a070c1d78a2703de29440eb819d12ce0c5c45982130792281c1ec87132bb207cc4ce80df05de1d2c9d381bb03ca287c43388728427000c0e1819d12ce333c0eb41ef800606744b381d70a46070c18b93f3105a1f84a65419d8006070c0ce8a51075e16320cec1c3075e075c2ca81ef043e262c109819c8447199430d86b907a5084e001820503860ebc51384fb1f6e1de20f7c00303ae08140e183af144e1c2445982130ef202142f487050aea07ba109c1d703860ebc111898b04260f24af28a06844708140e183af2706289a109c1c30b2a08141d78a27248e067c8458825061a44fc2d68486840b070c0eb83d11955075e0018ad7075e28920eac0030461072e265884f057a24ac7f241c38006240a0e0c5c103e624d20ddc00307de224c3a841b180060e0a0d5c0030a1e285a0c6c2cf13c603520bcc453085d03de0018c7e81d703dc0754171a166336a07bc34d0696392a075cf47069e388a072c27b20dd034e0018a15237e1e8a049c1a303020782042c0032a46145c28e817080ff000c223407780061de202bc05716921c7c165405780ae1924443800f04aa0d6c493962313ca01dc0da8a4d132a01fc1fa800300463b04336852b045901fe00181b5096e34cc17585ed1d8101de00180572c46192412a82c90bd21c7c26e875510ce22c202bc80728210156001822d01f9008e6e982a51f99006e001823b047e006a001c07700050076174866a8007008c18e8213003a015400180e500fe03dca08801d00aa000c03f8179000217a407b8621272202b4011956b0d36034c3878c2300ae04dc09280cd190e51f4180407f803a0154001870f1846008c03f82cf234a5574042840f2cae0d5c3944085881202141b3405580460f7c1118056800700741ee8003003a01540498057004601fc0728409010a4654699818d1c7238c416781930aa647fc45a409381ca30a4100891b197a50442fd809302f1015e02b841280ab01540728309004601fc1c08fa9237e1cea02ac0e50612008c03f83db07023ea2011c0550ea6102400e8077010a008c07280eb01ee1c3c9d98245031a06c43b98fa881d7015400e8077010a008c9c8839f015a1c3c9d987530812091407282cf121a26b41b38e310361))))) (q (q (q (ReplayFast.packedGroup 6 0x108410987231b4605246e340e7861a179c2f481c307b607440738693084335ac0fcc7230375070e2e08f0f03f20c342f485c10376359c6af8723026a35ac10c8693078e070c1b243db8b1617a41ed9173087d07e6073931b104a44fc2c581f902d617a410f83db26a20d92073c1f902d6179c2eb80e7146e17fc412913f0842087c4c2910b26a110862f380e713ba179c2d343db8d260c3451641f98bce17a40fc81d10bae0f6c51b8a190bfe209c422952887b7179c07341f983f20f6c1828149037637246a887230a8a106c2108dbc87b7179c2f483db0e460b3c958876487b75044958862483f317a4392872104260c140fc83db13350ede1db845c86d745fc1b5456784fa159a2d2c7910f91166e4d083210d2116562d1819c8ad3293451882ba8acf159ca01869901a9159e30b90a301a914de06a80d704f90e4632c865509ed0cce1d7898084633b4476986bf1d31079602e84f081af0b3c06a80d714da028c2b381b8803b035400e8818831b07cc29c40d781aa0b3c05187e5234a035c0c6819d03ca158422c833311ce08c437686e90b5908c606a82cf01461f948d284b122a216948d685370ed224ac094836d07224ec42cd41e584624b048d6418d81ae035416780a30506079402680db10ce06320f2c0d701aa0b3c05180730b2a1da460781e5090215a437685ad91460a140c6456980e6035c2ca81e50902035416780a30ed258144bc85610fca46942d2946d0b3648242b4459b8ba6151418485e483cb0794167459581aa0b3c05187e5096208bc8d686ed0dd2163425c852b17ea14e22c6c0d5059e028c3f291c30bd212c414190b909021ff443286550eb60c822b4c0730362225c15740d780e6035c0c6c3210401035e0c682cf01aa028c3f290cb059e035445880a30d0a206417382e50ea215c42c084f9063219ac09f80d7125d159e09b83188ac33c0c1538f03053e3cc22afc5950b1e28da280c2c7059e1c6c49a44b38c8a20e444388770361120e87b83212196023a210c72900a6192c7898350882705242d4440789060672200c413080a14041f6c371075e28ca1f1ca6f24890f7e3e791ac87b70a542514231809a434411843cd8456052a1e5c2c7168a263c0a781550da60f2c24e82c687972f2432a8657254214641ef875084b7191433f8287126a003c117825a878b18e429592a2871f17a43f2872e86a34b4c190433b83aa0a22193c36117310bd61ed887084e31fc427c411382a2044c0c2426da78a06120a5c14b04d906be0d782e704db41240c24217842e30aa11bc639079508c606a816f8146036a02dc2a71d7500ce1a688588017002c1ca96230066050409c813d0902067402d815708b23b2a0abc00b072a00cc0a0813d1d9d016e0058395006604e409e8cee806700cc6c8800b072a055c6e682d71b9e1af402d41578066364400596231b7e22ec55f8d530a96126c6d7836106a6374442d8da88067002cb11826d1556434c66480331b8a12041e24033801600cc1ca400b8636002a02dcdc5006705246b4400b85660afc6c883271a8e02741608dcd05ea43bc6df862f082e19d411b81850462360c138805b06a21ee485d833b1992055c019804f0016354c0b7807908490cee15f82311b0609c417a91f91ba20d3c6d783d11aa50c9e17a90ef057e0b046e682b31b220f8c1188d83079a0c9c1c78cc8864f0fb415f82f521de0f8c1718dcf056636441608dcd0cea08c46c18dbf082e18bc1e687bf0ca21b34138815700220cec1938da887db0afc17a90ef07c60b8c6e782b31b220b046e686750462360c6df84170c5e0f343df86510d9a0b7c1cf838f1992055c008833887c704d40968dc5090233241e2c40703390bd615f82f51b060c6c11842f5867e09c615f8271056636441608dcd07c60f32138c2bf058237341598d91079a1eec33482b3057e36441c3838d066a36a2118c395057e08c416082d904e20fb46d4833f05ea37441a78daf1aa6537430893c085eb0cfca2987c284e337346c88db707160c8c138839f078a0d141a18dd129b6354a138c38d067e09c463a933b1b9e0bd46a343ed872a0afc1188d9105b236dc1c583c10fa242fc63a82dd1b9d0f8e1f1838d1b520d4c6d74157872a0afc8778dbf0066105c12c86110462364411b82c11b9a19d40c283ed070e0e2c1c68db71b520b7c16c833b1a8e360c0ab809d21790fb68778dbf0066524c6e882590c5636448e087b90f7642ec33883c1069e0d146a98da900f210942a19364871f1ee485d8395057e08c46c8804500be52ac0488457071e0f8c8fc90ef1ba236fc01e8d53039a36ba1f1c7bb0ce20cfc1e0438f87160e3a1e6c6750fc60d441c58d47071f0b7c6db437785821362128c4490339061620084b3075e2514190838f22e60f8c0c281d504723b020c2c185226a0dda0c2c40109660e3c0798321075e0ddc3878945080608b48ce81f3128614ec2f385a117aa2674af783e9151e061439580ab1356094416a8056871f100419083770e1e45d44a184b3075e0e3c4a2437789660ddc07983ab07d90dde1f6840109660ebc4a2837712861764406894686ef100425983af128e0f344a2842106ee24fa210c40109661bbc1d789470e0e0f34541819d211e12cc1d787df1289100625983af128a10048b983e2880312cc1d789452ce2075c20043d399f6) (q (ReplayFast.packedGroup 6 0x70c16b8175197213ec09392ab00ed05d627d816f0dc2070c1c78003009e05d432484d9083242e447f881b06b6172a0e1c1bb09f605bc000849f155506ee001866c82df05bc3878003033a147403f41758f121bbc48f416f82de000c27d809700ee591c247856b0af215dc2ba875709e505be2e8800309f605bc00082d724aa01da0b7c69b294e174427d962307e9025e2f9822f02e9000e001839509f6013c04b800103860b5c168853f21ee1c2c0dd8b2f090218245be873909a212ec49a816524e62c9204bd623012e434c20a409789f627b4117962300d254ac24091810da64564950816f012e562c1ec855507f60c8428c8ee683870e54001801b09f6013c00082d705a2070c3c686e108560e3c09c86050e722df20e1c00300020b5416982d1072a54ac00d84fb009e183430b844b038607e4381884d039604e40a184831e91072e00d84fb08fe1b4c2d183d90906072c11580cd1e9107e627d8003072a00040e1844b0c1a0b5416982d12a56006c214842d1efa072a0f2c71b23b1072e241816f02ea184c3878c2310a6493c0d841c385a20b5c12a81bb8272050c5794175840a05d41de837f0a160c920bac3810a160cb20b7c07f0a1608a41da83ad070104c609080ae825b268419041298892013c82f84f312521ae42e78641098d048616a82d720bd000e0018394810b143c28d853c800713ec0278401010a04c40a18fb520be173c2e8849505ae04840018321074a1acc229807f0a2e0f8441e872f125226cc4e541219526088a042c40109f602147da905f0ba20b8410c81e4810b03d4200404f8b7a17a4027808508023f8c02e40e78786156a05cc0b908b205d4205840c81730c2c15282b11f79021605c85e70bd20214958804f09f60614b0280e7033a0e540da833b0e42168c09088cb0c7e11fc224850315661d92090c18501ce0674b0284fb25620e5419d85a308fa112428182331849039e28f8515080902e62f480850b7a013c32284fb12521004967805c810b013c2f485c10b7a02e4042872301ce04a4092812082534254a0882d5024310047da805c81cf5814116909528220b541698086810b013c2f48085017706141c1851b075e259420240858172013c2f485bd010a0b3c14180d5132625e40928137014600a4536804d0ac211640ce8fb5080102e605c83190172013c27d85e90e4650446149605139e494c20040b9809e13ec2f485bd01721c8c05d840100ba4b3c7da8929136604b4a0d848081770614b02909505aa1e2a05cc04f0bd217042de80852c0a121c3c18488810b13ec200805d259e3ed409386b080bb067404285130809013e2f485bd00ba02cc05c80e7009e0b3c166841303f1013e05c80bb009e05241ca404f80ba0ac4073804f0e423b92027c05d0562039c094863f1216221c0278ebb0bce17a49588353024104a602e80e705623b62090cee31d9a38445f18eac8177017405980e7036a1c842f385e9256202ec15282b11f9e3ef40598e2f03f60d3c5d5845d1f4a0d4c61240bb8bd2179c02e82b1054a048405d840503a2162c516412180ba02cc07381b50e420a941588fcf0bce08847d2834508ba0d7c61240e78172017405985e90b7a1c8c0738273282242540a381f881cf01741558723017202cc0739411212a340c16a8ded021206140a48f4881cf017439180b30bd2039c2a58b4881cf191402e8723017202cc2f48b0d072a052413740b980ba02cc2f480b90e461e1c2a5812081730174158901300ba0ac480d80b30836009414d823f0c7e0b4c241405d8bce17a42e080e70386581402e80d3025206ec1848139292a05bc2b985830d2611fc05c900e8377039c0e1805d0252179c2f48723099a404415680b91282164448a84e0825317a4b0285e70b8204fc208813b025208540dd8723039613341468c290172231c9d741bb8bd20caa02ec5e90386581407381bb04260c3409f841100ba081c251405d8bd2017433f92a3264e3b7a02ec5e90bce4b14b02828d00ba0f72186c2ad1282164448a9018855b0ab44e782950cfe34dc3b88f3705a209dc19442ada036520415682951e6d084e39185e9038606ecb0280e704260c2409e830c85eb04f41fc42138e4617a4b0285e7027e10442548411258a0a5406b856105ea0ef426d41bb8bd2070cb02821303761c8c184813f065703a4254430991ce0a541ed41bb8386084c2f4960501ce179c0dd804b052a036c251859116121a3409f805d063e277421f8b2b06f506eeb028771040230a433f83c50f0206ea109c5e92c0a179c0a0813904261c8c2668481122a18e458689408427581409c8141027a05bc240891515c505beb028141256201340b78ad08387084c1ca8213060a039c2f385e90bae16f40e18a1906560cb498d86931046209c3f68845095e12b4363848b033a1a9496883808387084c18281c30bd246fc1ff421381ce17a410983091b461a4c069430b9b3a0a9c6e042138bd21c8c5a4854b2821039e2f480e72c0a084c0c2830b1b4e1c8c19d8da30596175c2e085bd01f20ffc82e8d5f01be08b4418947a8427039c1ca41f98a660b5416b947a81cf17a40738213027a05040fc830d95c60a541fc41f9861a07e2109c0e7061a07e41d783b7061a17a414a821307fa2f421dbc0d7076d0f6e20e8bd0842704fc25440e78bd20c3407383ff0387) (ReplayFast.packedGroup 6 0xc00e82cb059e01dc32486e9114608bc0278025036a1c6402e815b0a520c8405785d5050a02b48658286804b000c00e82cf00ee192402e82cb00b6067486880e7119602e4012813301d2036422940e9809e1c3c396832121360a1206cc003033a0b3c86888cb0172009432482cb0506013c37488a301b21cb4190852d20a209c406dc285116103660018719036901de001801d0596013c39787e5001e0b3c03b863f110d01de001801d01cd0176001801d05960b3c02d804f00ba1cbc82d85cf0e12477c3939639044a1e248f4822a80bb000c02b401d80b6000c09f805d003a127c06a401d80ba007402d813f093d007602d8137027e000c00e805b00060174063838f027e01dc25e866d01ae575459e407780ba031c1c7863b00b604dc00180d708a629b409f88e70afa158422c819d21ee163202ec05b026e04fc001804f0612017405187e5052a036c3b4872f01ae29b4026856108b20674945805b027e04dc59e848080bb000c06a88c70eb9016e0018077095201dc02e805b000603a202dc07700ba000c06380d901ae04541c7836100b63a4a08ac077000612a206cc05d0006033403b80c7022a03641c7411580ee000c22a40d991ee0c6203bc05d0006036409480c700ee24c43f2807b027a04542a081f517461b3a08ac0c7022a215c3d2808100c608e4001866d11b104f6027805d022a03640948077018e1f9403d8931097e000c3cd813d10ae0204031866d0362236209ec22f0a8207d42838c22827301ec000412980ba036402080db077e01ec001804f129e16d4817871b1851036602e807702520a5433f8003254618e406c412980ba045403b80a30fca24c400184cb019a054c53182eb0a8207d461186cf20ae025e04b896e822b006c010407780ba01ec03b40d99cb60a7c74d407f9e660a7c7e04077800630aa02ec0030512000c07e867f00ba000c03b827302aa06bc03f815711bd01fe322800302960bbc142870f009e2794263407780ba19142b44069924e052a02ec00303310126261923e808713148794003872a010c03b800300920bd414d4049808601dc0a081492c11010e03b80030086000434d806921a60124117805d072a14ac06c89152c46221c36995df022a4a8403f411581e2496c11240d980ba010c1ca852b00ee000434d8801110d0176336805d00ee010c000807b2c99017603b8395029204f433680030375012603b804302ee0002021c04f008601a446d876b0c8a1f3c024807700060e5402e911902c90176021805d072a014c869807701b2052408a88cf275e12ca08ac8cf1531036602190d300ba014c467848080ff08ac74382991acd0176347804280970834107878e8093012c407822f0c0d010e03b805d000601fc02180d90091010e001805d00ee010c03fd6050a662d8203bc39500ee0b4c168823f000601fc0948139022a2eec683863909050456094800302de04f408a416f800601fc09483210f0d04e6001807f025204e40a18a2282af0f14336412980ee05240a3807f0cfe0b4409482771b0d04a62958149028201fc3368af280ff01dc16b804f00d2152c32288bb0ad208bc387828500fe12dc0a49273025242c4263412984ae1c7c760407f80ee1914b1188bb00f6152c169823f00060fd426b835306b63fb424187a680ef01dc03f920b052a050424f407f872a01dc169800300fe178c11f804f0c7e221c00787e509061cb203fc07700d20b5416982d70292013c03f872d03d2182c38783d680ff0c8402787090ea21cbc45785710b0a160432484d7043620144438285015a594203bc2d3047e013c03b8cb90bd6120c190863b25a501de02780a30fca1cb439783950146164c16982d1047e000c0a08bbb0c76120a02ec07f072a01dc00181390282012c02e82d1024219b45dd405d80ee012c1ca814100ba000c568876b025244640c8407f872a017403f81570ed604a488c839500fe000c1f38165801606ec14c81491d1104a607a85290251055e001829b0a5205ba03fc39501ea01dc007805d0006013c16b87e529e619b403f81570a961cbc4f282b11fed01fe1ca80f505ae53cc33682d1000601fc0a381491b0d01de02e807702ca05d41ca41bb9b8a0a647c84175800605d43b5911903221a3c1f3419181b201ec0c84175800605bc059814115a219b4005416f8cda2aaa0b2c07700ba000c1ca80f50a522c2409480db053501de02e85f30006013c11f82d705a60b5445080770b92173c26b860702ca1cbc0b7841b02ea14a424341758006013c303872f02de106c2d785a882df0d6c47b416585aa0b5c0b284f700ba01dc11b854b009e17cc2e785c90c0e08fc16988a102de14a41168af282df017416b82d500ee17242e7854b046e059427b804f0be6181c2d78af282cb017403b82370a96013c2f985cf0b92181c275800300ff3ccc1558dc480ef0b5416982d105ae08fc02e85f3009e01dc27c84110aea114403f854b161a18e40b7871b02c905be0b785d480ff017403b841105aa0b5c03f841300ba51ea03fc2d705aa13e4224844f0ade017402790d12436138c0ce8305009e221c324800b20b60ac403f8563186d05be3fc89e680bb01742938394824f219c190405d891e013c03b8001072a588c34040038006067402e8521030901de16b82d509e9017603b800300b901de001816f0376))) (q (ReplayFast.packedGroup 6 0x24010864b2562013e78991e907750086004874d008e0084428864724823c4c879808b08da11c402b804f0e3e015202bc71900ab02ec80c404fa3d2009c041804f076214ec2bf889d03462444166404f8006022c42391e9004e14ec0418403045a202402582cd02621752012c2792b6d00860048047004247a421c808b017e1d3405d802503a63b3a012d11306dd0086004874d0006009c01086990d3a14c4b09853b0ab2022c23681bd017640641d185a506410086004874d008e000c0128021009e022c0c2884727320b3409080850a123ccc1a69016809f0094010802700121d3492f85e71902156493d81bd0fde252476740258012011c23680bf0876179c640861120b60a8428440218006015c71b8047003e1ca401081970bce0d42010c465008e00242ac90f30c22061400f800304f60b348bb80a509e602142848339132d00263a6804700060084012804f001243cc05f86470326015483e805784f6154a02ac05500b648840a182ce80ab06149cc81d5048a117407980bb00a90026027874d0012015c09b805b84723ae202bc021004a0024001831b059d00262f3804f004a00843a680470006061483e8847012a073ca9b846d059a08e4090800880ab48141c9404f8042011c02790f303621bb41b48de706dd013e0128021234a1bbc387870b03623e62012c1b10a62584c012846d008e000c34e8f1300421d3499286ef0f960aa402780810f322c242008fec809f013c38d859f1ea608bc4048055067a02ec1c386ef067e000c78d8ff31b5a0f0401b87d3215600ca02ac22f0b3e14ec36b8aec809f1bbc6228378804b584c02380030d3a3c4c29880210e9a009438f82391ff5009611c859f27b238e428440238d8a54e2010c00300420aec16282c12562011c3258f130e9a479c5459539067e0c9c1ac8daf1f023eb47e98313071a43a2010c047003b192c78991e706a21ca2006c709064100260428fec80070074001800d00120b3c46580e6801b00840518009001a06e2010c009003a000c06a88cb0eb9007600e8645124e002200ec01d00064f9401094d300110086010870f003a000c00488cb058e19fc31c92a30fce2d0414b800d0a0a0704b23848c80430074001800911962d0414b804f0a02504200ec009001a13a409c802080130074004800d030a000c0278023185225dc100891b2c0a12fc5fa822d26e9008e00e8009001a013c01180250e3e0154b02801b00021a6c25f83210bea1ad44fc88a51021015600e800d0d2e5812012c0230e1e00240068003009e12c406a857d004a1a240c685d4804b0074004800301aa028c011804f20b6003401280d50a7220640f983e905ce021a012c0d506421ad41f5818d0cf1008e00e8009001a000c011884f00025812011c0d708a50076004800d0006013c167829716820b1c33f801d254618e432180251a6214cca08857106421c6cac98934803b000c00482cf058e2d0414b804f003a24d438d89d8803b000c00482cf003a12dc14b800d17ea141200ec00300120b3c34d82c7001a061451a80a905de2784142832100b5005e6728777022e357a004c05d003a008c11d800d0006013c38480570e5e191434b87910012015411686a70295002611d86450f22005c004807707a6096a03bc017001208ec32287910bea57642298077034a168c2c3844b0c521b6c471835309a501de0ea80fc803b01dc00e8645254619f4494800d00fe14cc0818e8a80ff007401180030a96003402a4077803a008c001854b168a263c0278645254619ec006818502b2581c1068054803b008c001801d001a03e40818289001a08b200ec01d009e01dc324835080ef008c0068003030a056407c80770ba23a2c35c805c80ef008c006800301f217cc0ad82cb009e017438486b901b61752011c00d2c0a007400681850006008c3bd822f00ee132c18380090b6e14840ce40778ef608bc011801d001a000c0278a7b00ee1c6451f4077809e1cbc384805d86420072011c00d2415007600680232416008c00681850006013c02e854b0e5a00743f2405d8046016e00681850006013c02b8a390e5602a43f2402380062d2403d8003094500860069604803b02a451c400d8006008c00682c72c460084465801d0cda432c46783c507950036011801d0006013c00682971682016c49a871b2821016e02e801d0046000c0068b41052e008431c867f2546016c38786670cb2195c32d865506020e5c475814f22d606c43fb405d8046000c006801d05d6008431c82c909065042006c01d004218e433f92a30006008c164805b009e232c443890b001a003c008805d02660bac4f584d706b6120c65b405d829e14ac336402380b604dc092813f003a0084001804f0046187432d865500f6233c0008097018e12fc06683e3109d008e00e90a30043007402d8023027e04dc02e904709a20134321883706e615ec2258021009e1f3c303405d803a016c0118137027e000c03d80258902067403f802508b2345c14f8cfe804b29747dd402380064f9401280030045012e105804a804b000c1ce8025003a000c16486450ad2049c45d4025803a000c2a5839c803b000c00e80e700ee000c00e82cf1212000c00e82cf119601dc0278025036a1c6445c805d0596056c02d822f06c21bbc95880ad029e03d405785d5041a08ac2d190dc815b) (q (ReplayFast.packedGroup 6 0x1f40a581130532036a03ec31500d208f400180cb020218f431d831305ca22240f680ad057a0b9c32d945700fa13ec43d80f32a3a0c84384872f2caa175c4d2858f0dfe506442a9313063d040686a806880fb1e140a940699d3601a40f28e7300fa01a40808eb91d36079473982c7178a2f0c23b8ecf28ae19743608eda83cb098c72d410f82c607341aa8b7680fb000c172807d1d8a042e13c80ad0712042a03ec0690202515c17286190cbe19747628279067a4e944d083f080d309a403e81e500f6191408780fd05ce01a2087c2bb021d079603e826910fe0bcc174824680fb09a474d8eb900fa0a7c0f282a71db10a7e75c8e9b04d201f414f89191dba43bc76c8eab1d960d1418a83130d863b3c09d8d6903d2129c1c941e59d723a6c134807d053e246476e835f049e383c76c8eab03ca0ae4744838d0c9e47020f2ced90c5a01146b4803503f61ca45d587631d96150c789800d02de1cbc09c81e480fb0a7c48c8edd00f61914a6e89271c1e0aec6b48e891d56026c1c6807c84d309a475c429f9ce6099c677429786a60cd2134c35306f907660ec81b083db000c13c410f848e043c17880ad047a0b140a58063008a1c3c521410f870e091c1788297015a043c1c68dde821f0a5c05693b7053e4fe40878269071a3a2472781ed1d010a7e056945923910a761c680ac852f091c17882970cb63aaa123c24705370e7c05641ed8cb618fca6e8d2903d90a5e6f18e911d4a34a4a2b8ce7021e09a47558e530c7e53740f6c1b111ae02e2085c2e71d5607b41748eaf0cb6378c74882971ac2042c0a880db22c60a66167863911ad0a5e748884f0d7e3ab20f6ce9119ce052c13481ed1ca5082618a820902ee475c364415982b200240ad4295891e041a149c003019e027a147c0f5050d0a360318090851342242c38091022d0a1e128812709ed02b622380ad237e0d7213bc003019e073a136c64702dd0856122826c841b03342c340ad888e21a405640bb834a09da05cc59504820772057c20d042902b605d80b9088e45cc057821f034a09dc10f844707ae02b410a886b0dba083205dc0bb088d08560d280f1042909de1f780f1043509ce12884f6835b075c07a83cc817709c44348003035a091413b80bb032245cc05780f103624cf4094805b013e342409b8f7c817709c405d859704e509de13888690006165c06780bb04e746e49fa42718792165c8f7426f81ae04dc2ab425b803603fa083c25109e50246083809084af041c8fe4177820e05da046c107011909560838532820b041c082422d820e44c20eac1070459061608381d482ab05540c2414d829a06120a8c1510309054e0a98184825304a40c24127824e0612040c081030909061208184819f033c0c242458636061211bc527030904ce0998184827f04fc0c2414982920612092c125030904d609a8184828305040c2412f825e06120a2c1450309051e0a38184827704ec0c240f581ea0612078c0f10309048e091818481df03bc0c240c5818a0612065c0cb0309087e10f8184825704ac0c2402d851e00b207fc00301fd08ce14e95b28453000c3ca422580061d02110c0031109085e001882a81fb085c07e421383220f7a107c6230ff90836001888a8417000c3a44043809a010a0f6c1ed0571081e00186d8840b292c2a4420186aa0ee20fcc0030b11027e001809e83eb000c28641e98006244a0e7c19121d9072e00186348387000c45641c18c7e53720dec00309c906ee00186028373000c48741b58006139a0cec1912385066600187f482db000c0b64197800626fa0c9c0030d31064600186a0831b000c34e409188ae02420bbc4570a6905d622b843682df115c21e416588ae10e20adc4850339056623e819c82af11fc0ce414f886206720a1c525033904f6235819c827311b40ce413788520672098c42d033904a6295819c824f14a40ce412188de067208bc46503390456231819c822311840ce410d88d2067207cc47b033903ce23a819c81d3119c0ce40e788e6067206dc47903390366238819c810302040ce408381060672044c0890339035e2cf819c819b11340ce40c78896067205fc333062d02ee1ab83af141102e61a083af130d02be935831c815b4a1414940ab85061d62052c0030ac9025e227958c812b09e41d3408b8b9e17447cf40878aea53aa03fcf5d14ca3c82033c0030bd21a84969405591ea0612027c04f198a0434669404f8222045c6a140239bf636d40848d2a803b0b5c450400d801a4ac4029864b1e260c9c877400da3ce43bc95880530c963c4ca9c802321f20074868859f04920024001800d0e5e0b1402e822f0476576c03380550f310036006804e80ef1b0c35e8fb0809f434401190f9196e456496784011fe9008e7fd91e70476192c0298f13003a0024011804f0e5e1f3c32f88de809f08ec00186990f220c82011c00900a64ac4868864b1e26013ca9c83510e360e8c03b8023064101de001859f0476254c442835927b101760ac805b829e0612011d2b100a6192c7899539047643442308c2d02be008c03380550051008e95890d108c230b400182c500a6192c78995390476167c00e804f0012052c011822b06b2084444289a10cba237a00ec0030582014c00e404fa562014c325804e80af17d437a858680ab1fec055872b00430e8c5ea4009808e) (ReplayFast.packedGroup 6 0xc540058498803f00fc03483af237e0e6401e808d015a163c2fa9295067a007c00881a302ce026c03383850dfe215442e909d0efa4a9c21983ef03ae271410e8401043e037c05b811e8137000c41e835b041e159c166942904890236001832e80fb2094409858b0dfd01a68df806880f716f494b4069875e0a8c03480ad240621bc4099525007d01a601f858f075e0a8c0dd8d79086501661228006807f00fc01ec3af007a06da01fc3af237e0e641b3805923d20c94384816d00d21b9c47c803f07d60a147ac406982da179c2fa85a10a761564033872f2caa06248a28193001a1e4402f8229223a270c11080c7037d017e0d3820c80b347a41d7832500b210cc1d782a3262e1aa41b8927510aa1a941d980ad064206e48b4838503360a3a02cd1e9037610ba027c1bb015901160018191019e0152020c441080d00f68df803c807f0ecc056403d875e16740cf91ed1962484c42f836701ae12942f38cbb27c214240b5912b075e1b743778d1506cd00e61158006806307240c24023809e008a017c0c702b500b62619144802f3adc02087b10fd61ebc3388039005e39640188ec9005a13bc767887b007e3b541a6803d078238340878016807f00bc72c80311d9200fc02087b10fd618dc43d84250a861eac85f802d09de3a1c5df8bc1246e2cf400b8ea9067e0372020c039005e39640188ec9005a13bc544833f069638341e88eb68073001c0178e5900623b2401f802d09de33b476782651ce2196c85186051da23b540208032806b035426882c6806300b401780011d9e00b401784ef1cb21d3401c8ced006200d406a8ed10c62092c020c7ab217e00b401784ef1d0e51543f1809d071637a416f8ec2806b3b3c3a68ced005a00bc2778e59000e0b0c6b380351bd20b6c1328e70807300bc72c834d06963b544288e0c805f000c75b800705823b4415f8d67005a3a1c0178ec91d9e070470681fb02fd00be003802d1d0e0b047688675057e359c029864b21de53741a98e0d1a3a3aa2016c02f005a359c511800705aa0adc16b82451bd23b4476981090ce633b4767887b01ce23bc764403581be04240a6402f80060acc003402d800e000c15a40179d0e0e34754400780fa00d4039805f005a001c1338e710236055403d8044800f00b4034803500be00e40398007002e010403d827500b202b2016c069006a017c01c800701fa00b402080ad005e248402cc36106a61dd2017c02d008202b401a806900be00e40e08e07005e01f47338059046a001c73e80fd00f63f7c6af809b03f6023474885bf0686057422e824d06c23a84895834900921f1c74b84170ec10236034803500be00e40e08e0717622ecc1a9923708ba0d3c7504041800e00e401a805f070e0a5c9db402d80d200d402f8039038201cc00380fd00fa099c7328e03008239d403d814b1ab60c5404d81fb2b5200b43b6838b217e39b4a1582f71ced010603e8069006a017c01c81c11c06001c73280fd0d1a2484165833f06c20d4c8568e791cd239bc3168545071a1b4437287c5069100e601a807d1d26099c7354035800e00e406a803500d24564a698231152e3a7c3618ee0807301a443d8039008200d403483150276314405180c2808300e401a804100d218e45d98bb11d26534c74c80a901f2199c32b935f014642240e2808c815300e40348639006a001c03e852111ae048c580403980d200d4054887b000e39f46af809b00d20b1c07e80e701b63a5c74c84a1007250ac6288e9e807300e40038e7d013603f43dc87bd2176431421180c10c6607ec75094db1c0d02a603483150152314418a80bd0187226475e40bd806a001c03e812f05f902a6034803510f6028e12081b0806b001c07e807d00d2338c0518ce5062a33a40e08cd9015201ec0a58cc1013600d40fd80bd0eda42fc40b942b071633cc17b8cea8153339403e8069014618fc67886bf106a33ca003c07d00d2001c05184ff029602a46728cc1054a0aec67882ef0d7e33ca054c00700d201f405184ff029602a47338d5b054a0aec73a82ef0d7e39da054c2670006001c034807d014613fc0a5801705de3a7c6af82bb1d3a19cc43d813d11de3a5a00bc01702a9028e529805f80be09941338e5080bf01f47268e66800f001c001806900be028ca6980a91ca23a64061887b01ce3a5c01f863715121ec43f5842314c2128415e8d5e81870cfc1a58239039a381a054c069000e017ca6982631cb21b043618e5f18a23972051d1e31ca90186051942880bf01f4034805f29a639c202fc06900fa399c02f8c510d8239da02fc07d1cce01163618e74800f001c02f8bb70089017e034887b01f1011603484ff008a56fc003863f045e02a4030805f0232534c089406180d228740308100815301a4adf822f09fe011406d8113023202a40af95da815301a400384ff1c4201a406d80e711963a4c75d8eb51c16358c75b862f03f6030a02fc1810346077a003c0692b7e011427f863f0382001c0ec810b021a036c089805f023202a44f481b102d209042e8963f0209042e022810b038a018450e410bab7e08bc31f8101a6be235a079d0891439001e5d88007167501f6034918d003301f4034865b1a5203cc173800305ca3a5410d810b05d209844d180190faa103c8a5875081e703cc034407d80d201f4079d0ff01a901f6034865b05ce)))) (q (q (ReplayFast.packedGroup 6 0x36c09484c1096a03040b785d503e61fe4070822b042903f6ad394dd22590386029864b004a069c8d5818b06c2078206dc0cf048a036c02d405580aa04d4099800681b70154060c145028e001a02ac0c1019e08bc124870f04a60152060c5d104ed02f6291850f07d9007e00f855e816f007c51540b3803e1dba051c01f1321026600f832c812b007c51d40898536256c1c583891efd00ae51a805a8043075400b400b801606440108027013e073c03d802b003e06440058021004e1174001809f21de000413c80ad0bd248b402283ab03560df47f640278006028a010c021001606440cc84cf037a009c103801f08ba43bc1be82a08043007c022845d00160644001891d062a09e40568089012a18ec59e8835004201da04ac01f1f820eac0d54089891e089c35b82ef0c0a46ec14a40779fde01dc7f88faa808b002c0c88003019e0a4c12280c080572cf443d81368043038411c4015830a005a005c01f0016000c07c86dd08ba008437d94db0566005427d8045005604a2022c01f08ba0c541be8be48043007c04a80f90dba002c27d81910006009c24d80b700421c6437d885d0cde1df4422921d0d4a011404482cf05a60b5413e817706420df43a886f50f22181431586471b5e37dc04c8fea811303e404a80b70dba008437d885d0cde1df4422804507461c6400580150bd2000c01380c901a212e415a80890baa27ec0b0959f113a154444f802702ee0c8403480cd00ae0df4302828a808b0c5427d814300f201142cc80b3023a0822010c0f90dba002c27d819100061bec42e8845243a1a9405e8143008a21ec01040bd803e065c0dc80ad08ba0eac1f940b78322000c067809c812b005400f845d06fa38c2044c01f08ba56ec17640458bd206440bb852f262900ae00f885f22421664300832d075600fa012c5950b4205ba005c01f0bd20644000800b00f64524012801509f6000c12c95bd21de1f5c06782bf08ba007c0158311065a111450c402b9f960d147d1400b801600042f48191000653bc877891d09ba123c08040258a7600942b685710ae64a3407c819100061b9c0008015123a2a3436f8c3b1f020a747e94025800200948779654804b06442f480890089002e00085e90016035c09b826f29b65952005c02501b6007c094800109f60644001849b0dba011401580d100a60b2c59e83050df621740058845243a1b2c339823311de3e32022d49300010096000819126b6067200ac5e9032203e4022801503720dd413780b701f200540dc8195008a050c36a819d0b8a065c0c88223036a17a400186f1218618eca0d87d72102008615a882e802b011407c80030042035c8498025002900860108015017a03e2010c04501f217a40c88021012a137409b9092812b03e42f484b521260bec2ab402181f21c6425c80950042424a04ac1672311011607c85e9032201142e8816721660e6c00a91492925011607c80450e1e56da022c19d008a12d40108094818343bc167409581f2191c001816f0022014c06090b2808b067402280f90daa17a401380950a761bac2ab83a3084e0434432409581f2000c07e8095084d03f600f845d033a03e41d193772186424c0b98105172e0d2c5f7404581f21b54013856b0ada03f4085804502ce083c0868628821f0614003410d86421ad4adb404581f203f438c856b21660434b2381770089043607c90b30daa042c378854d0bd2064400185d10736137400a80d12925042e07c80fd0e3215b42b58649002a04140b3839b216504160c880031246591c167810182ee091207ec5e903720cda07cc19101bb1ca406dc0670641030e70f8e4506963cf2060c279002902f60018024816f424c00a409585f60252044d3eb0d0501a6044806881573f3462d9327133d02a6950815a81470ad415f8000813b0914167409b83620fc41878fe8811b032c0f7408387d602b2034c083005100fe13c80ac807b0c840da401f875e46fc00f832524fe00fa00fd1bf00d200fc2c7808d015a026c1d791bf0732007c0c98069031a1e440c883850d1a00f42fa803f034a0fbc0eb808f13420dc4200853f0d4a122c27e85950b0e11043b3401f80d246fc01e808d015a07ac00f809d0dd21bcc38891510d4e0c8c051843307aa24ca051c1a524b50276001801f04fa00fc03483af237e0e6401e808d015a163c04e883d00ce45441c286ff10aa217484e877d254e10cc0d283ef03ae08741b880df01e20c54540409d84fa02b4306809c803f00fc03483af237e0e6404680ad0b1e007c30686170c32027604783ef013710cc3cf92a6803f01a41d791bf0732023405681eb0006007c30886e90de61c44198821322a20c8c04d824501aa0b2c1a9849d1d7204fc684409b875e0e141cc803d0a36026c4d086b904aa005c0ea81a5043a212c171824d01a9026e1e383ef126610ca00fc03f007a01a42c783af237e0e6438480030a86007c04d86dd102a20f4aca83a90d16137c1c283710802174493788fd0b2a027405b82550a8e005c20f81d5034a0fbc42589a1011216040ab409d8b2a091412080ab01aa032c40f940b0955026e00f8069075e46fc1cc808d015a1c24001806722a201ec04d824501aa093c47c8734813700f447e83af070a07ac1cc803f0bc202dc04d816b030e07f43cb909d254e10cc0d287d88137150c1b692b1093a) (q (ReplayFast.packedGroup 6 0xd643d800f0086199c08a80e70242097402980350026003c021865b09da0c84241873f00ba17a402840578af2150429f80290c52097c03884ed05d6120a009c00f0086014c009804d008e012402e848309d9014613d82eb00a229bc02b881f036201da02ec00f00a60b3c1638051857a0bac015402f8cb600ba024c04d008e0b1c173802a8087190c31e866a80630b84148402d8ff2070a00cc04d285202849b9401181aa1334163400f805a003c09e813900a6006400881d51b0d00b60298011001e04f409c801910321cdc024803105ae010c016825480930b5408182550087130c26282cc8063003c09e813900a6006439b803107de0c82018c00f027a04e4029801900221cdc088830320a608fc13d802d04aa04c4014883300e100b60eb832080330044007811100a608f401882db05ba0b4416c8019005a06148ea85d109f20122016c111043222242e8813109f2095200cc031001e04e409e801105b20b7401681d5003233bc03a80bf014616ac0db4019a58e0062018c053001e04f400883151e0e014c0078139027a004418a873d04aa00b47e68e2d0696043c02e85090c8647a40218321003a075c0ea402d80a20044007813d0272014c01681d500623d54145823d05ba0b6c16882d9114201260008254805b0144008800f027a04e4029802d021e0174145804903160df2016c139027a01446c382dd05a20b641238163005a063c1aa8eb8805b081400cc12d1dbd004600c800f027204f400880531b0d0066122801100a6006200ec1af058d0046029813f02920b3c00780110c860b1c0c982c9027a04e4190879110320ba4172812c8023014c0078139027a04fc0a482cf05920b1c40c82e9041609e417283d72009003e029800f003a04fc0a4873d058e09e409f8149059e00b402880110c8605d41648133028a50fc2f380671806029404b85cf22ea01ba033c71f064215640d6401d801e014c0ea807300ce00b40b2816f00ba131430a801d0599019e034800f03aa014c0268257098612d439e82cd05aa05dc0eb8097216a0c84033407380e610d412b407384ae00b402e800f03aa014c26282cd047e007616a801c80d3003c0c28053008e071c0e9802d00ba0184323961d059a0b540238053001e06140e381d300c2191c016961d059a017454381d5003b00740bb40619c360dbc284401d85a60072007c06900a6003c030914502ca45c432380c30a120dbc2ac81b080c3003c016806101b9003e27d841f001e130c06e86dd11ca209471a859909f61bec42e866f08be116c11b844307d9003e026805304ae027400782b700e5003e00784fb00a6020402682cd058e1a3418286cb27be210a040c02d01aa0b340a084c5285101ce023804d00a61cf40a5825701ea50fa037c50902e203aa007c053001e00b4037800f005a014c040825680d301a40298051005a01cc040c4c504f60b32039c06900a200b4029825700df031404e406980a200b4029806900ba095c26284b5059a08fc16882d505ae05dc2f980fb2b2e025c04392b302be02442c083471b0d0176029873d00b901a60348141000d01a6028802d00a60272016c6430059019e6e98dff021234f2030c64704da4514377800a80bb0b3c06a804d00c1015607a805c80a743bc006803d80aa00f4039822b01e2192c029808102de0154039851900d2153403340698c96014c040816f00aa01cc28c823b00d21bcc37a821680d30154039822b007a033c034849301c901a6029824900aa08bc04080f30c9605bc07e8073045600f4067823b106621f4053804b00de01a4160814923b501a603488de814f014c02a8073045608ec419925b0a31020601e805500e608ac28c824501e204a409b80cf00a6092411d805b1efa036404081170096029c2498276814f08ec43e88750e8606443a3882e80e700f402c40698492525a02fd4db06b648ea01ec03d015a01cc159805500d2017c0c280a705be06c46f240a7848e0d4ca1c407380aa043a034c2bf021d017e02a822d026e4d8c0398243021e0c14034405580be0154120813700e6090c18a801f00d309ac37c86fe80bf017c2e780550c96014c012823b01f20d84a6d809303b607840d381a5113e075409481ce80bf192c02980250476017c06782bf098a01a404980a9113d01ae16f82ca80bf01542f4864b00a60094124806900be069c0f094db033101a6ad3819880bf08bc11d80930052124c2ea80a703e2017c0ea81db0296536c0be405f8252016c16091da80ab192c0298104807b1c3c02a803d1b4a017c15f82b300d216f42e093d5133a0b7c0ea80b101b501a601e8da5045e1c3c12491e101b601544ce81d480bf00f411d80531b4a0924117870f01c200a40d3864b004a015418a810100d60a0403480c100be1e44950810b86423f32034c23b00a6192c0348105a3d205ba080c3151b4a08ec0298029098a0404054c1a70c96014c012822f0492030406680a880d700f411d80531b4a0924117870f01c200a40d3864b004a015416584c3020a0174060806b0151041618a810180d2519c8dd40e183ee032413f82530595036e3258053004a08ec01481a701b601a40b780fd21bd036e0ee94dd03c500f601e810f00a9030618a807910f6345a01ec2b30e1e03041d3850d007903061ad81bc80ab0154067870f045e014c32582490476) (ReplayFast.packedGroup 6 0x512404c400f8026011c00880f10022009400d821f004e53b42e8801f003a01f4007401f8022009400d81a5043e007c01a400f804e0074010931b0bf213ec00740258022009c138804e80230044013401fa3d202d2008d173002100560d2821f006d003e083803a800321a41888001009e10cc0d083cf238a335404a81e701060092000c311001e0e84a1d87db0fba025484e8813254e10cc0eb8001002a0eac28491e9003e1bfa023c027008e16ac008404782f6013a000c00104a900f60008158801b000400640098002002201dc001080100c600084f0805f0004910402780021012010c0010ac5007600081d0803700041b240138002034a008c001087d003e000851b0a461012005c5d100410016120803880030644000800b004e027c001802f059a0b5c002400b832203740c88001002619ac2f4801b0016205400784d50642088a007c1910002004c335801b0016003c41e865d102a1bbc001803d002200c401f803b0a21003e0c885e90016000c0008491001e14da009c01b0016004c32a801d219620f200ec1910bd2006c000872f07ca084a009c0030002064400589df0bd2007400984d500f6123c023887b062a02f4005833f0322000c000849b12fa3c143d98fb8808f569c03b400f807a1352000c001004e003a022c9d70159010e0fa80ac80770e1c1eb4037a26e02b201acbf1015900960e180ac80471c4c0564019874a02b2007c025001e21ec012800f001608bc00e80030002043c265828301a21324064859501d2037486580370c0a008c32d80192b4e060c27680570e32207c2c34019804a003c00084cb05060374302865b006e03a400e8003021e165418a800b045e024c44f81a700e202ac0f180e30031003e005801d062a0cfc0018001021e132c14180d10192003c24d8f651f763f1c2ca84070c5e03343d980291e0e560c04989e903a9009600084cb050600740128035062a534c085403580160fbc07f402581ee001a000c00300021a7c012800f23be00d432680378dda002a01ac63b033100960008003049e002a000c0250006003c00e801b0322002c0f481f923be467c61e822f0dd2591c10786290642023c0bb8225102a00d4063803705b20b4c331800129a60d8457b403790fe534c0a540358016064400d80ff044a1a9c03540258006003c0fc800b003a075419083ef04b5007601a801d0006011400d81910bd2033c007919f23be1cb426e92df03d2124437686e9107a0c8437a824511f202341678179004a00a201ac01d10f604a2019c1d3045500be0298376805b000c122401d83220072015c5950482055a012c35b00be23f401c401d8006033c122801d09b1008e32b86668043114407784f2803b014c1674005803a091400780050a42146c2878523080a03b41f64019a9c6120a002c00f003a006416a82df00420094002805300450096010801d00320b5416f800f0c2218f401280ad0e1e0cbc7ac402393421bd4000866700122eea010c321003a006416a82df001e014c6528ca71e6e407480180891f2a40ac3dc90ab20323fd491b901f006600ec01b8ed71c8608046e54019803a09140078019005a008200cc01d048a003c00c800f003a0914011802b002e06140e98fec805717dc31e80e71efa235c116853b034a5282011c005003a003c015802d00460c0c01783ef002e17dc31e800f0422199c1908ca5294100be00780210489008e007802d00560014011801d048a08fc13d82d3004221d441988890fd2012a016c01d048a003c00c402b800a0074122800f00a62eec00cc5210a1e148c13983ec800b0074122800f00a60b6c16880050a4209cc0008084800b007416882d9047a008c122800f000a018c14680e7004a00b40564005803a0b4416c800f000a02b4012863d0cb6235c007801d05b20b4400280ad004a0b6c01180190ccd0096800838b1f21006611e825f0cbe00bc2b985950f1e268404d4005803a0094013801d05b6003c0128005005609cc16882d927aa22fc161823d00460914045803521e614ec06b802f0e2a1a2c00c4035803a009416882d927aa0b0c323905a8057007403c8244804b0074007805305a20b340128053003a0b4401582cc804b0b6c012824480470074122800f00a60134023802305b60b4416680250a4204c41398084804b001487f8dfd02123712011c047009a00741228305001e014c012800500f2053c00f80232a1a0b32011c035003a18f4122800f008e199c32b804d04f20b5416989a107ae008a01ac01d048a003c029804717760096290851b0a4604c4202401d801e014c009801d008e012440c401d801e004c335804300a6009430c805d0cc2197c032803500a20a2c41b81b11e5a0072028c00f00260142032c0530a8214ec460801080bb003c029881900a319ac015c1910011009600780130cd6010c02985670056510c40c88d900a206c401281c500ba14ec0e5405d8b0e0a2408b8065228a03d4955405180860df40d881cd200e18a416494c704ba45da015c00f002619ac02885812ac2515c41b802a80a3014c0078013006a010c2b3823d0c5214fc33580430b360b9400882c70dce3c4c9a5854f00d900d6117837d18f5004e00780430cce004c0078043006a43cc29d874d00a6187432d8b1109da0c84a5084830e7e0174789889d0362341403f86c1055d))) (q (ReplayFast.packedGroup 4 0x79c1919378805700e4017802b012900f6001803f01060bfa01cc003003e000409385990342001c37f8855213a490c10181e70025008e42080228023410c0084037816a004201ad2cb002100ce3558010805f45cc008400f8166003a016c917001d00ae8cd8010805356240084027a9960042012d45b0021008eab8801080434aa4007401ba72e003a00cc48b001d005e2ed800e80170c4c008400987920042003c3cf002100161fb8010800300440008005005a0092002c0f5005a00140a88017000d001607a81070016088c001802d000a00241628497005e032c14384ed047a1572004c01100b600241898022801703d414386b9064100160088313000a10cc07a82870d4a0062003c0050866000c06580c503521024014800b14510016002801f005900160128251000a007c0ff80390b2a00ac003803d0c7a04940104005803e07fc00d80f5001e0b3c0a8805b0456001401981c70a26018438f8ff48047335c007401b801a003c00f81ff0046006c0028154804b21ec0124023803e07fc115802304a200aa011c023004b003c008851306263f02011c01f0c7e008c095839111ad008e00f8054804320d4143401f8002004200ec2412559005e0078517002d006e28980168033003c28b85db10c617fa009c023007e020c00c4011801e) (q (ReplayFast.packedGroup 3 0xd43ed81b302d61b748c5836b0a110026004804e801b001c21994fb004d000627d80010075001e00180a3002e003ca0c4003800e007400a8433267a007400a84330062007c2ca8241003e004c2aa80170bfe208441187ff0fda008c1fd80030032005c122803f005a003406f801b0d4a0112006c003001a020c01f803d05f21a948c680410041008e00c8032802b007c00a401d803a000c00f821f00b1007600e933d0865007600f8013007600dc8f4801d086629244ee401d803e165410f81a5003a02e41b180bb015d004e0938000800f00ac01783ed0076001c04a80b70052008a003c0250006001c0d080130086) (ReplayFast.packedGroup 0 0x2c0009671000e16740068009000e000c0cf80050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38867 : (runProg 6 (evenMask 217) (s38867,get4 s38867 0) p38867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h30 h56 h60 h64 h78 h84 h87 h91 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u20 Z1422 20) 27) 60)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38867 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R Z7803 u52 52),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),(R (R Z5122 u78 78) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1660,Z6356,Z1660,Z1660⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7173 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z4012,Z174,Z174⟩,⟨Z1077,Z5466,Z1077,Z1077⟩,⟨Z1886,(R Z6558 u28 28),Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R (R Z7322 u16 16) u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4568,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1199 87),(R Z5856 u112 112),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2052 56),Z6789,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3105,Z7426,Z3105,Z3105⟩⟩,⟨⟨Z488,(R Z4904 u78 78),Z488,Z488⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),Z6176,(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2238 107),(R Z6945 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3399,(R (R Z7592 u28 28) u52 52),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R Z7843 u52 52),(R u65 Z29 65)⟩,⟨Z809,(R Z5158 u78 78),Z809,Z809⟩,⟨Z1742,Z6404,Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z7200,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4124 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,Z5610,Z1107,Z1107⟩,⟨Z1956,Z6664,Z1956,Z1956⟩,⟨(R u126 Z2780 126),(R Z7341 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4675 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1253 u84 84) u120 120),Z6000,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2068 56),(R Z6842 u28 28),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 Z3196 126),(R Z7450 u28 28),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4960,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1514 u94 94),(R Z6230 u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2272 107),(R Z6977 u52 52),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3462,Z7635,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5237,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,Z6452,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R Z7271 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z272,(R (R Z4169 u78 78) u112 112),Z272,Z272⟩,⟨Z1134,Z5719,Z1134,Z1134⟩,⟨Z1980,(R Z6715 u16 16),Z1980,Z1980⟩,⟨(R u56 Z2850 56),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z395,(R Z4761 u78 78),Z395,Z395⟩,⟨(R u30 Z1312 30),Z6044,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6889,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3242,Z7483,Z3242,Z3242⟩⟩,⟨⟨Z596,Z5030,Z596,Z596⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z6272 u16 16),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2317 109),Z7018,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3553,(R Z7673 u52 52),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z5286,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1864,Z6502,Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R Z7305 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z309,Z4368,Z309,Z309⟩,⟨(R u87 Z1183 87),(R Z5769 u112 112),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2006,(R Z6765 u16 16),Z2006,Z2006⟩,⟨(R u60 Z2960 60),(R Z7392 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u65 Z437 65),Z4852,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1348,(R Z6100 u64 64),Z1348,Z1348⟩,⟨(R u43 Z2212 43),(R Z6921 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3325,(R Z7541 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z615,(R Z5072 u78 78),Z615,Z615⟩,⟨Z1602,(R Z6310 u28 28),Z1602,Z1602⟩,⟨(R u45 Z2336 45),(R Z7056 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3619,(R Z7711 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R Z7814 u64 64),(R u1 Z12 1)⟩,⟨Z750,(R Z5140 u78 78),Z750,Z750⟩,⟨Z1670,Z6370,Z1670,Z1670⟩,⟨(R u49 Z2499 49),(R Z7177 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z182,(R Z4052 u78 78),Z182,Z182⟩,⟨Z1095,Z5482,Z1095,Z1095⟩,⟨Z1890,(R Z6610 u52 52),Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R (R Z7327 u16 16) u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z354,(R Z4572 u112 112),Z354,Z354⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5968 u16 16),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2056,(R Z6801 u52 52),Z2056,Z2056⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7430,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z500,(R Z4911 u78 78),Z500,Z500⟩,⟨(R u30 Z1467 30),Z6188,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2242,(R Z6961 u28 28),Z2242,Z2242⟩,⟨Z3418,Z7608,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z5165 u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1768,Z6422,Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R Z7226 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4140 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R Z5620 u112 112),Z1111,Z1111⟩,⟨Z1964,(R Z6674 u52 52),Z1964,Z1964⟩,⟨(R u56 Z2795 56),(R Z7347 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z383,(R Z4733 u78 78),Z383,Z383⟩,⟨(R u27 Z1267 27),Z6007,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2082,(R (R Z6847 u28 28) u64 64),Z2082,Z2082⟩,⟨(R u126 (R Z3206 u94 94) 126),Z7464,(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4985,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1518,(R Z6238 u16 16),Z1518,Z1518⟩,⟨(R u45 Z2300 45),(R Z6987 u52 52),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3467,(R Z7644 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z899 20),Z5261,(R u20 Z899 20),(R u20 Z899 20)⟩,⟨(R u107 Z1815 107),Z6466,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),(R Z7291 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z283,(R Z4186 u78 78),Z283,Z283⟩,⟨(R Z1143 u94 94),(R Z5727 u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1984,(R Z6726 u52 52),Z1984,Z1984⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z7377 u16 16),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨Z399,Z4773,Z399,Z399⟩,⟨Z1317,Z6056,Z1317,Z1317⟩,⟨Z2177,(R Z6900 u64 64),Z2177,Z2177⟩,⟨Z3258,Z7493,Z3258,Z3258⟩⟩,⟨⟨Z603,(R Z5042 u112 112),Z603,Z603⟩,⟨(R u27 Z1573 27),(R Z6280 u16 16),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2322 109),Z7025,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3572,(R Z7679 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1001 20),Z5302,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1873,Z6518,Z1873,Z1873⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7309 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z330,(R Z4450 u112 112),Z330,Z330⟩,⟨(R u87 Z1187 87),(R Z5782 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,(R (R Z6769 u16 16) u28 28),Z2021,Z2021⟩,⟨(R u126 Z2979 126),(R Z7401 u28 28),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z455,Z4860,Z455,Z455⟩,⟨(R Z1355 u94 94),Z6110,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z6927 u16 16) u52 52),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z3339,(R Z7558 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u45 Z622 45),(R Z5093 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u87 Z1612 87),Z6322,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7062 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3637,(R Z7742 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7822 u64 64),(R u65 Z21 65)⟩,⟨Z756,(R Z5147 u78 78),Z756,Z756⟩,⟨(R Z1674 u94 94),(R Z6382 u52 52),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2508 113),(R Z7184 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4084,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1099,(R Z5502 u112 112),Z1099,Z1099⟩,⟨(R u109 Z1924 109),Z6630,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2746 56),(R Z7332 u16 16),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z360,(R Z4604 u112 112),Z360,Z360⟩,⟨(R u20 Z1218 20),Z5976,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2060,(R Z6819 u28 28),Z2060,Z2060⟩,⟨(R u109 Z3143 109),Z7438,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4916 u78 78) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1503,Z6202,Z1503,Z1503⟩,⟨(R u43 Z2246 43),(R Z6966 u52 52),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3434,(R Z7618 u52 52),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z829 u78 78) u112 112),(R Z5172 u78 78),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1772,(R Z6432 u52 52),Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R Z7238 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,(R Z4152 u78 78),Z244,Z244⟩,⟨(R u30 Z1115 30),Z5642,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1968,(R (R Z6688 u52 52) u64 64),Z1968,Z1968⟩,⟨(R u87 Z2829 87),(R (R Z7352 u16 16) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z387,Z4750,Z387,Z387⟩,⟨Z1290,Z6014,Z1290,Z1290⟩,⟨(R Z2098 u120 120),Z6870,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7470,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z587 u16 16),Z5006,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1524 30),(R Z6246 u16 16),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2309 45),(R Z6997 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3495,(R Z7649 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z929,Z5268,Z929,Z929⟩,⟨(R u107 Z1828 107),(R Z6476 u52 52),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z7295 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,(R Z4234 u112 112),Z292,Z292⟩,⟨(R u87 Z1175 87),(R Z5746 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1988,Z6736,Z1988,Z1988⟩,⟨(R u49 Z2902 49),(R Z7384 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z403,Z4803,Z403,Z403⟩,⟨Z1327,Z6074,Z1327,Z1327⟩,⟨Z2197,Z6911,Z2197,Z2197⟩,⟨Z3263,(R Z7507 u52 52),Z3263,Z3263⟩⟩,⟨⟨Z607,(R Z5060 u78 78),Z607,Z607⟩,⟨(R u27 Z1579 27),(R (R Z6292 u16 16) u64 64),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2326 109),(R Z7029 u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3598,(R Z7684 u64 64),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R Z1064 u23 23),Z5437,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1878,(R Z6540 u28 28),Z1878,Z1878⟩,⟨Z2681,(R Z7314 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z334 87),Z4524,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1191 87),(R Z5802 u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,(R Z6775 u16 16),Z2043,Z2043⟩,⟨(R Z2996 u124 124),Z7412,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z471,Z4868,Z471,Z471⟩,⟨(R u27 Z1371 27),Z6126,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2229 107),Z6933,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3376,Z7572,Z3376,Z3376⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5097 u78 78) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1621 u91 91),(R Z6332 u52 52),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7112,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3654,(R Z7756 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7836 u52 52) u64 64),(R u65 Z25 65)⟩,⟨Z774,(R Z5151 u78 78),Z774,Z774⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6394,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z7191,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4102 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1103 30),Z5602,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1939,(R Z6654 u52 52),Z1939,Z1939⟩,⟨(R u126 Z2769 126),(R Z7337 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z369,Z4648,Z369,Z369⟩,⟨(R u87 Z1229 87),Z5986,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2064,Z6825,Z2064,Z2064⟩,⟨(R u126 Z3185 126),(R Z7443 u64 64),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R Z511 u78 78),Z4927,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1507,(R Z6216 u52 52),Z1507,Z1507⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6972 u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3452,(R (R Z7626 u52 52) u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,Z6442,Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z7247 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,(R Z4160 u78 78),Z263,Z263⟩,⟨Z1127,Z5711,Z1127,Z1127⟩,⟨Z1973,Z6702,Z1973,Z1973⟩,⟨(R u87 Z2833 87),(R (R (R Z7357 u16 16) u28 28) u52 52),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z391,(R Z4757 u78 78),Z391,Z391⟩,⟨(R Z1304 u91 91),Z6034,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6874 u52 52),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7479 u52 52),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5014,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u30 Z1531 30),(R (R Z6256 u16 16) u28 28),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2313 109),Z7012,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3521,Z7667,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z933 u84 84),(R Z5272 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,Z6488,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z7301 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4328,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1179 87),Z5761,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1992,(R Z6748 u16 16),Z1992,Z1992⟩,⟨(R u113 Z2937 113),(R (R Z7388 u16 16) u52 52),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4828,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z6086,Z1341,Z1341⟩,⟨Z2204,(R Z6917 u16 16),Z2204,Z2204⟩,⟨Z3318,(R (R Z7526 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨Z611,(R Z5065 u78 78),Z611,Z611⟩,⟨Z1588,Z6300,Z1588,Z1588⟩,⟨(R u45 Z2330 45),(R Z7035 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3613,(R (R Z7696 u28 28) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3978 u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u87 Z1070 87),Z5458,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1882,(R (R Z6550 u28 28) u52 52),Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R Z7318 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z341,Z4552,Z341,Z341⟩,⟨(R u87 Z1195 87),Z5827,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2048,Z6781,Z2048,Z2048⟩,⟨(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R Z7418 u52 52),(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64)⟩⟩,⟨⟨Z480,(R Z4878 u112 112),Z480,Z480⟩,⟨(R (R u27 Z1386 27) u59 59),(R Z6168 u64 64),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u107 Z2234 107),Z6938,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3392,(R Z7577 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z665 u78 78),(R Z5118 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1656,Z6344,Z1656,Z1656⟩,⟨(R Z2456 u64 64),(R (R Z7136 u28 28) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3674,(R (R Z7760 u28 28) u52 52),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R Z7807 u64 64),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),(R Z5126 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1661,Z6358,Z1661,Z1661⟩,⟨(R u49 Z2491 49),(R Z7174 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z176,Z4016,Z176,Z176⟩,⟨(R u87 Z1082 87),Z5467,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1887,(R Z6560 u28 28),Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z7324 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4569 u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1200 87),Z5954,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2053,(R Z6792 u64 64),Z2053,Z2053⟩,⟨(R u45 Z3117 45),Z7427,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z489,(R Z4906 u78 78),Z489,Z489⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),Z6178,(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2239 107),(R Z6954 u52 52),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3412,(R Z7593 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z7845 u52 52) u64 64),(R u65 Z30 65)⟩,⟨Z811,(R Z5159 u78 78),Z811,Z811⟩,⟨Z1754,Z6406,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z7201 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4130 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1108,Z5611,Z1108,Z1108⟩,⟨Z1959,Z6666,Z1959,Z1959⟩,⟨(R Z2783 u120 120),(R (R Z7342 u16 16) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z380,(R Z4676 u112 112),Z380,Z380⟩,⟨Z1254,Z6002,Z1254,Z1254⟩,⟨(R u56 Z2069 56),(R (R Z6843 u28 28) u52 52),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 Z3198 126),(R Z7451 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4961 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1515 u94 94),(R Z6232 u64 64),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2277 107),Z6978,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3463,(R Z7638 u52 52),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z5241,Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z6454 u28 28),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z7282 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z273,(R (R Z4170 u78 78) u112 112),Z273,Z273⟩,⟨Z1137,(R Z5720 u112 112),Z1137,Z1137⟩,⟨Z1981,Z6719,Z1981,Z1981⟩,⟨(R u56 Z2856 56),(R Z7371 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z396,(R Z4762 u78 78),Z396,Z396⟩,⟨(R u30 Z1313 30),Z6050,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2155,Z6893,Z2155,Z2155⟩,⟨Z3244,Z7484,Z3244,Z3244⟩⟩,⟨⟨Z597,(R Z5031 u112 112),Z597,Z597⟩,⟨(R (R u30 Z1542 30) u62 62),(R (R Z6274 u16 16) u52 52),(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u109 Z2319 109),(R Z7021 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3557,Z7674,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z990 20),(R Z5287 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1866,Z6506,Z1866,Z1866⟩,⟨Z2626,(R (R Z7306 u16 16) u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z321 u23 23),Z4426,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1184 87),Z5773,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2017,(R Z6766 u16 16),Z2017,Z2017⟩,⟨(R u60 Z2962 60),(R Z7393 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4854 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z6102,Z1349,Z1349⟩,⟨(R u43 Z2214 43),(R (R Z6922 u16 16) u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3326,(R Z7547 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z616,(R Z5089 u78 78),Z616,Z616⟩,⟨(R u87 Z1606 87),(R Z6312 u28 28),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2338 45),(R Z7057 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3620,(R Z7718 u52 52),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7815,(R u1 Z18 1)⟩,⟨Z751,(R Z5141 u78 78),Z751,Z751⟩,⟨Z1671,Z6372,Z1671,Z1671⟩,⟨(R u49 Z2505 49),(R (R Z7178 u16 16) u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z4064,Z185,Z185⟩,⟨Z1096,(R Z5483 u112 112),Z1096,Z1096⟩,⟨(R u45 Z1892 45),(R Z6612 u52 52),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,(R Z7328 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z356,Z4588,Z356,Z356⟩,⟨Z1215,Z5970,Z1215,Z1215⟩,⟨(R u56 Z2057 56),(R Z6805 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7432,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z501,(R Z4912 u78 78),Z501,Z501⟩,⟨(R u30 Z1468 30),Z6190,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2243 43),Z6963,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3420,(R Z7611 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R (R Z826 u78 78) u112 112),(R Z5166 u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1769,Z6426,Z1769,Z1769⟩,⟨Z2522,(R Z7228 u28 28),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),(R Z4146 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1112 30),(R Z5627 u112 112),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1965,(R Z6677 u52 52),Z1965,Z1965⟩,⟨(R Z2813 u23 23),(R (R Z7348 u16 16) u52 52),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z384,Z4740,Z384,Z384⟩,⟨Z1279,Z6008,Z1279,Z1279⟩,⟨Z2088,Z6857,Z2088,Z2088⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z7467 u64 64),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4986 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1520 30),(R Z6240 u16 16),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2301 45),Z6988,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3488,(R Z7646 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,Z5262,Z908,Z908⟩,⟨(R u107 Z1818 107),Z6468,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),(R Z7292 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z285,(R Z4188 u78 78),Z285,Z285⟩,⟨(R Z1145 u94 94),(R Z5733 u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1985,Z6727,Z1985,Z1985⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R Z7378 u16 16) u52 52),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨Z400,Z4774,Z400,Z400⟩,⟨(R u30 Z1324 30),Z6058,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2178,(R Z6901 u16 16),Z2178,Z2178⟩,⟨Z3260,(R Z7496 u52 52),Z3260,Z3260⟩⟩,⟨⟨Z604,Z5046,Z604,Z604⟩,⟨Z1575,(R Z6282 u16 16),Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R Z7026 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3575,(R Z7680 u52 52),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R Z5306 u112 112),(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨Z1875,Z6522,Z1875,Z1875⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7310 u16 16) u28 28),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z331,(R Z4452 u112 112),Z331,Z331⟩,⟨(R u87 Z1188 87),Z5789,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2023,(R Z6771 u16 16),Z2023,Z2023⟩,⟨(R u126 Z2989 126),(R Z7406 u52 52),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z459,Z4861,Z459,Z459⟩,⟨(R Z1356 u94 94),Z6114,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2226 107),(R Z6928 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,(R (R Z7560 u52 52) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u45 Z628 45),(R Z5094 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1613 87),Z6326,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7067 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3639,(R (R Z7749 u28 28) u52 52),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R Z7833 u52 52),(R u65 Z22 65)⟩,⟨Z758,(R Z5148 u78 78),Z758,Z758⟩,⟨(R Z1675 u94 94),(R Z6384 u52 52),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2509 113),(R Z7186 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4088,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1100 30),Z5598,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u109 Z1925 109),(R Z6634 u52 52),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2750 56),(R (R Z7333 u16 16) u28 28),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z363,Z4620,Z363,Z363⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5978,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u56 Z2061 56),Z6821,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u109 Z3147 109),(R Z7439 u52 52),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4920 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1504,Z6206,Z1504,Z1504⟩,⟨(R u43 Z2247 43),Z6967,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3437,Z7619,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5173 u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,Z6434,Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7242,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,(R Z4154 u78 78),Z247,Z247⟩,⟨Z1122,(R Z5646 u112 112),Z1122,Z1122⟩,⟨Z1969,Z6692,Z1969,Z1969⟩,⟨Z2830,(R (R Z7354 u16 16) u28 28),Z2830,Z2830⟩⟩,⟨⟨Z388,(R Z4751 u78 78),Z388,Z388⟩,⟨Z1299,Z6022,Z1299,Z1299⟩,⟨(R (R Z2099 u112 112) u120 120),Z6871,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z3211,(R Z7474 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5007 u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1525 30),(R Z6248 u16 16),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2310 45),(R (R Z7000 u28 28) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3496,(R Z7662 u52 52),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z930 u84 84),Z5269,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1830 107),Z6478,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2591 49),(R Z7296 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4236 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1176 87),Z5753,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1989,Z6740,Z1989,Z1989⟩,⟨(R u113 Z2921 113),(R Z7385 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z404,Z4805,Z404,Z404⟩,⟨Z1335,Z6080,Z1335,Z1335⟩,⟨Z2201,(R Z6912 u52 52),Z2201,Z2201⟩,⟨(R u126 Z3294 126),(R Z7511 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z608,(R Z5062 u78 78),Z608,Z608⟩,⟨Z1582,Z6294,Z1582,Z1582⟩,⟨(R u109 Z2327 109),(R (R Z7030 u52 52) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3601,(R (R Z7692 u28 28) u52 52),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R Z1065 u23 23),(R Z5438 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1879,(R Z6542 u28 28),Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R (R Z7315 u16 16) u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z335,Z4532,Z335,Z335⟩,⟨(R u87 Z1192 87),(R Z5810 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2044,(R Z6776 u16 16),Z2044,Z2044⟩,⟨(R u107 Z3037 107),(R Z7413 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z472,Z4869,Z472,Z472⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),(R Z6130 u28 28),(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u107 Z2230 107),Z6934,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3378,(R Z7573 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u109 Z660 109),(R Z5101 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1625,Z6334,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7116,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3656,(R Z7757 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7839 u64 64),(R u65 Z26 65)⟩,⟨Z775,(R (R Z5152 u78 78) u112 112),Z775,Z775⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6398 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7192 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4104 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1104 30),(R Z5603 u112 112),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1943,Z6658,Z1943,Z1943⟩,⟨(R u126 Z2777 126),(R (R Z7338 u16 16) u52 52),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z372,(R Z4656 u112 112),Z372,Z372⟩,⟨(R u87 Z1230 87),(R Z5990 u28 28),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u56 Z2065 56),(R Z6828 u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 Z3186 126),(R Z7447 u28 28),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z512,Z4931,Z512,Z512⟩,⟨Z1509,Z6218,Z1509,Z1509⟩,⟨(R u43 Z2251 43),Z6974,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3454,(R Z7629 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5186 u78 78) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,(R Z6446 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z7255 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,(R Z4164 u78 78),Z267,Z267⟩,⟨Z1128,(R Z5712 u112 112),Z1128,Z1128⟩,⟨Z1975,(R Z6708 u64 64),Z1975,Z1975⟩,⟨(R Z2834 u120 120),(R (R Z7358 u16 16) u28 28),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z392,(R Z4758 u78 78),Z392,Z392⟩,⟨Z1305,(R Z6038 u16 16),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6875 u52 52),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3237 u59 59),(R Z7480 u52 52),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z592,Z5015,Z592,Z592⟩,⟨(R u30 Z1533 30),(R Z6264 u16 16),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u109 Z2314 109),(R Z7015 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3522,(R Z7668 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,Z5276,Z934,Z934⟩,⟨(R Z1858 u52 52),(R Z6490 u64 64),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u113 Z2605 113),(R (R Z7302 u16 16) u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4340,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1180 87),Z5762,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1993,Z6758,Z1993,Z1993⟩,⟨Z2942,(R (R Z7389 u16 16) u52 52),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z411 1),(R Z4833 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1342,Z6088,Z1342,Z1342⟩,⟨Z2205,(R Z6918 u16 16),Z2205,Z2205⟩,⟨Z3321,(R Z7527 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z612,(R Z5066 u78 78),Z612,Z612⟩,⟨(R u27 Z1591 27),Z6302,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2331 45),(R Z7036 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3614,(R Z7707 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3979 u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u87 Z1071 87),(R Z5459 u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1883,(R (R Z6552 u28 28) u52 52),Z1883,Z1883⟩,⟨(R u113 Z2712 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4556,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1196 87),(R Z5831 u112 112),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2049,(R Z6783 u28 28),Z2049,Z2049⟩,⟨(R (R u60 (R (R (R Z3074 u28 28) u52 52) u59 59) 60) u64 64),Z7419,(R (R u60 (R (R (R Z3074 u28 28) u52 52) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3074 u28 28) u52 52) u59 59) 60) u64 64)⟩⟩,⟨⟨Z483,(R Z4884 u112 112),Z483,Z483⟩,⟨Z1451,(R Z6170 u16 16),Z1451,Z1451⟩,⟨(R u107 Z2235 107),Z6940,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3394,(R Z7583 u52 52),Z3394,Z3394⟩⟩,⟨⟨(R u30 Z688 30),(R Z5119 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1657,(R Z6346 u64 64),Z1657,Z1657⟩,⟨(R Z2457 u16 16),Z7146,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3675,(R (R (R Z7762 u28 28) u52 52) u64 64),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3686,(R (R Z7811 u52 52) u64 64),(R u1 Z7 1)⟩,⟨(R Z748 u16 16),(R Z5138 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1668,(R Z6362 u28 28),Z1668,Z1668⟩,⟨(R u49 Z2492 49),(R Z7175 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z178,(R Z4032 u112 112),Z178,Z178⟩,⟨(R u87 Z1083 87),(R Z5468 u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1888,(R Z6562 u28 28),Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z7325 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z348,(R Z4570 u112 112),Z348,Z348⟩,⟨Z1201,Z5962,Z1201,Z1201⟩,⟨Z2054,(R Z6796 u28 28),Z2054,Z2054⟩,⟨(R u45 Z3119 45),Z7428,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z495,(R Z4908 u78 78),Z495,Z495⟩,⟨(R (R Z1465 u84 84) u124 124),Z6182,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2240 107),Z6959,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3415,(R (R Z7596 u28 28) u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7847 u52 52) u64 64),(R u65 Z31 65)⟩,⟨Z820,(R (R Z5160 u78 78) u112 112),Z820,Z820⟩,⟨Z1755,(R Z6410 u28 28),Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z7210 u52 52),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4132 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1109 30),(R Z5612 u112 112),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1961,(R Z6670 u64 64),Z1961,Z1961⟩,⟨Z2787,(R (R Z7343 u16 16) u28 28),Z2787,Z2787⟩⟩,⟨⟨Z381,(R Z4706 u112 112),Z381,Z381⟩,⟨(R u27 Z1255 27),Z6005,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2076,(R Z6844 u28 28),Z2076,Z2076⟩,⟨(R u126 Z3201 126),(R (R Z7452 u28 28) u64 64),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4980,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1516 u94 94),(R Z6234 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2298 45),Z6980,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3464,Z7639,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z894 20),(R Z5242 u112 112),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u43 Z1792 43),(R Z6456 u28 28),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),(R Z7285 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,(R (R Z4171 u78 78) u112 112),Z276,Z276⟩,⟨Z1140,Z5725,Z1140,Z1140⟩,⟨Z1982,Z6723,Z1982,Z1982⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R Z7372 u16 16) u52 52),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z397,(R (R Z4763 u78 78) u112 112),Z397,Z397⟩,⟨(R u30 Z1314 30),Z6052,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2175,Z6895,Z2175,Z2175⟩,⟨Z3246,(R Z7485 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z599,Z5036,Z599,Z599⟩,⟨(R (R u30 Z1544 30) u62 62),(R (R Z6276 u16 16) u52 52),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2320 109),(R Z7022 u52 52),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3559,(R Z7677 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z992 20),(R Z5293 u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1867,Z6510,Z1867,Z1867⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7307 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z328,Z4428,Z328,Z328⟩,⟨(R u87 Z1185 87),(R Z5774 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2018,(R Z6767 u16 16),Z2018,Z2018⟩,⟨(R Z2971 u62 62),(R (R Z7394 u16 16) u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4858,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R Z6106 u16 16),Z1353,Z1353⟩,⟨(R u43 Z2216 43),(R Z6925 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3328,(R Z7552 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z617,(R Z5091 u78 78),Z617,Z617⟩,⟨(R u87 Z1607 87),Z6318,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2360 109),(R (R Z7058 u16 16) u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3632,(R Z7722 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R Z7816 u64 64),(R u65 Z19 65)⟩,⟨Z752,(R Z5142 u78 78),Z752,Z752⟩,⟨(R Z1672 u94 94),Z6374,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2506 113),(R Z7182 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4080,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1097 30),(R Z5489 u112 112),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u45 Z1898 45),Z6618,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2734,(R Z7330 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z357,Z4592,Z357,Z357⟩,⟨(R u56 Z1216 56),Z5972,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2058,Z6806,Z2058,Z2058⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7433 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z505,(R Z4913 u78 78),Z505,Z505⟩,⟨(R u30 Z1471 30),(R Z6194 u28 28),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2244 43),Z6964,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3432,(R Z7613 u52 52),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z827 u78 78) u112 112),(R (R Z5167 u78 78) u112 112),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1770,Z6428,Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R Z7233 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4148 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1113 30),(R Z5633 u112 112),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1966,(R Z6682 u52 52),Z1966,Z1966⟩,⟨Z2827,(R Z7349 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z385,Z4743,Z385,Z385⟩,⟨Z1286,(R Z6010 u52 52),Z1286,Z1286⟩,⟨(R (R Z2096 u112 112) u120 120),Z6863,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R u126 (R Z3208 u94 94) 126),Z7468,(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨Z565,Z4990,Z565,Z565⟩,⟨(R u30 Z1521 30),(R Z6242 u16 16),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2306 45),(R Z6995 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3491,(R (R Z7647 u28 28) u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3845,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R Z5263 u112 112),Z926,Z926⟩,⟨(R u107 Z1819 107),Z6470,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,(R Z7293 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z286,Z4214,Z286,Z286⟩,⟨(R Z1146 u94 94),(R Z5738 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1986,(R Z6730 u64 64),Z1986,Z1986⟩,⟨Z2893,(R Z7379 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z401,(R Z4779 u112 112),Z401,Z401⟩,⟨(R u30 Z1325 30),(R Z6062 u28 28),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2195,Z6904,Z2195,Z2195⟩,⟨Z3261,(R Z7502 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z605,(R Z5050 u112 112),Z605,Z605⟩,⟨Z1576,(R Z6284 u16 16),Z1576,Z1576⟩,⟨(R u109 Z2324 109),(R Z7027 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3578,(R (R Z7681 u52 52) u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z5432,Z1042,Z1042⟩,⟨Z1876,Z6526,Z1876,Z1876⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7312 u16 16),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z332 87),Z4516,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1189 87),(R Z5791 u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,(R Z6773 u16 16),Z2032,Z2032⟩,⟨(R u126 Z2990 126),(R Z7410 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z460,(R Z4863 u112 112),Z460,Z460⟩,⟨(R Z1358 u94 94),Z6118,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2227 107),(R Z6930 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3372,(R Z7568 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u45 Z634 45),(R Z5095 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1614,Z6328,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7081 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3641,(R (R Z7754 u28 28) u52 52),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R Z7834 u52 52),(R u65 Z23 65)⟩,⟨Z772,(R Z5149 u78 78),Z772,Z772⟩,⟨(R Z1677 u94 94),Z6386,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4092,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1101,Z5599,Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z6638,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2759 u62 62),(R Z7335 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z365,Z4628,Z365,Z365⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5982,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2062,Z6823,Z2062,Z2062⟩,⟨(R u109 Z3150 109),Z7440,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z509,Z4924,Z509,Z509⟩,⟨Z1505,Z6210,Z1505,Z1505⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6969,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3439,(R Z7622 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,Z6438,Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z7243 u52 52),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z261,(R Z4156 u78 78),Z261,Z261⟩,⟨Z1124,Z5709,Z1124,Z1124⟩,⟨Z1970,Z6694,Z1970,Z1970⟩,⟨(R u87 Z2831 87),(R (R Z7355 u16 16) u28 28),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z389,(R Z4753 u78 78),Z389,Z389⟩,⟨(R Z1301 u91 91),(R Z6026 u64 64),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6872,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R (R Z3232 u59 59) u64 64),Z7475,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R Z589 u28 28),Z5011,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u30 Z1527 30),(R Z6250 u16 16),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2311 45),Z7010,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3515,Z7663,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨(R Z931 u84 84),Z5270,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1833,Z6480,Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R (R Z7297 u16 16) u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4318,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1177 87),Z5754,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1990,Z6742,Z1990,Z1990⟩,⟨(R u113 Z2928 113),(R Z7386 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z405,(R Z4808 u112 112),Z405,Z405⟩,⟨Z1336,(R Z6082 u52 52),Z1336,Z1336⟩,⟨Z2202,Z6913,Z2202,Z2202⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z7517 u52 52),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z609,(R Z5063 u78 78),Z609,Z609⟩,⟨(R u27 Z1584 27),Z6296,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2328 109),Z7032,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3602,(R Z7693 u28 28),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3886,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1067,Z5456,Z1067,Z1067⟩,⟨Z1880,(R Z6544 u28 28),Z1880,Z1880⟩,⟨(R u49 Z2688 49),(R Z7316 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4534 u112 112),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1193 87),(R Z5818 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2046,(R (R Z6778 u16 16) u64 64),Z2046,Z2046⟩,⟨(R u107 Z3042 107),Z7415,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z475,(R Z4871 u112 112),Z475,Z475⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R Z6150 u52 52),(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u107 Z2232 107),Z6935,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3380,Z7574,Z3380,Z3380⟩⟩,⟨⟨(R u109 Z663 109),(R Z5116 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1627 30),Z6336,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7117 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3671,(R (R Z7758 u28 28) u64 64),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R Z7841 u64 64),(R u65 Z27 65)⟩,⟨Z776,(R Z5156 u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6400 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z7196,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4120,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,Z5608,Z1105,Z1105⟩,⟨Z1950,Z6660,Z1950,Z1950⟩,⟨(R u126 Z2778 126),(R Z7339 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z376,(R Z4673 u112 112),Z376,Z376⟩,⟨(R u87 Z1235 87),(R Z5992 u28 28),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2066 56),Z6833,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 Z3189 126),(R (R Z7448 u28 28) u52 52),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4932 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1510,Z6222,Z1510,Z1510⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6975,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3458,(R Z7632 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5211,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z6448 u64 64),Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z268,(R Z4166 u78 78),Z268,Z268⟩,⟨Z1131,Z5716,Z1131,Z1131⟩,⟨Z1976,(R Z6712 u64 64),Z1976,Z1976⟩,⟨(R u56 Z2843 56),(R (R Z7359 u16 16) u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z393,(R Z4759 u78 78),Z393,Z393⟩,⟨(R Z1306 u91 91),(R Z6040 u16 16),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6877 u52 52) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3238,(R Z7481 u52 52),Z3238,Z3238⟩⟩,⟨⟨Z593,(R Z5016 u112 112),Z593,Z593⟩,⟨(R u30 Z1536 30),(R Z6266 u16 16),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2315 109),Z7016,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3524,Z7669,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,(R Z5280 u112 112),Z936,Z936⟩,⟨(R Z1862 u52 52),(R Z6492 u64 64),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u113 Z2614 113),(R Z7303 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4348,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1181 87),(R Z5763 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1994,(R Z6763 u64 64),Z1994,Z1994⟩,⟨Z2946,(R (R Z7390 u16 16) u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),Z4849,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z6090,Z1343,Z1343⟩,⟨Z2206,(R Z6919 u16 16),Z2206,Z2206⟩,⟨Z3322,(R Z7528 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z613,(R Z5067 u78 78),Z613,Z613⟩,⟨(R u87 Z1600 87),Z6304,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2333 45),Z7041,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3616,Z7708,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z163,(R Z3980 u78 78),Z163,Z163⟩,⟨(R u87 Z1072 87),Z5463,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1884,(R Z6554 u28 28),Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R Z7320 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4558,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1197 87),(R Z5838 u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2050,Z6787,Z2050,Z2050⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7422 u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z484,(R Z4889 u112 112),Z484,Z484⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),(R Z6172 u16 16),(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2236 107),(R Z6941 u52 52),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3395,Z7584,Z3395,Z3395⟩⟩,⟨⟨(R Z693 u16 16),(R Z5120 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1658,(R Z6348 u64 64),Z1658,Z1658⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7158 u52 52),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3679,(R Z7763 u28 28),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,Z7813,(R u1 Z9 1)⟩,⟨(R Z749 u16 16),(R Z5139 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1669,(R Z6364 u28 28),Z1669,Z1669⟩,⟨(R u49 Z2493 49),(R Z7176 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z180,Z4048,Z180,Z180⟩,⟨Z1093,(R Z5476 u112 112),Z1093,Z1093⟩,⟨Z1889,(R (R Z6568 u28 28) u64 64),Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R Z7326 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z353,(R Z4571 u112 112),Z353,Z353⟩,⟨(R u20 Z1213 20),(R Z5966 u16 16),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u56 Z2055 56),Z6800,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u45 Z3121 45),(R Z7429 u52 52),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z499,(R Z4910 u78 78),Z499,Z499⟩,⟨Z1466,Z6186,Z1466,Z1466⟩,⟨(R u107 Z2241 107),Z6960,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3417,(R Z7607 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z824 u78 78),(R Z5164 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1756,Z6418,Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z7215,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4138 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1110 30),Z5618,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1962,(R Z6672 u64 64),Z1962,Z1962⟩,⟨(R u56 Z2792 56),(R Z7345 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z382,(R Z4708 u112 112),Z382,Z382⟩,⟨(R u27 Z1258 27),Z6006,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2079,(R Z6845 u28 28),Z2079,Z2079⟩,⟨(R u126 Z3205 126),(R Z7463 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4981,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1517 u94 94),(R Z6236 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6981 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3465,(R Z7642 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z898 20),Z5258,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1807,Z6464,Z1807,Z1807⟩,⟨(R u113 Z2556 113),(R (R Z7286 u52 52) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z277,(R (R Z4172 u78 78) u112 112),Z277,Z277⟩,⟨(R Z1142 u94 94),Z5726,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1983,Z6725,Z1983,Z1983⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7376 u16 16) u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z398,(R Z4767 u78 78),Z398,Z398⟩,⟨Z1316,Z6054,Z1316,Z1316⟩,⟨Z2176,(R Z6896 u52 52),Z2176,Z2176⟩,⟨Z3255,(R Z7488 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z602,(R Z5037 u112 112),Z602,Z602⟩,⟨Z1572,(R Z6278 u16 16),Z1572,Z1572⟩,⟨(R u109 Z2321 109),Z7023,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3560,(R Z7678 u52 52),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z995 20),(R Z5298 u112 112),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1869,(R Z6514 u52 52),Z1869,Z1869⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7308 u16 16),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z329 87),Z4430,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1186 87),Z5778,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2020,(R Z6768 u16 16),Z2020,Z2020⟩,⟨(R u126 Z2978 126),(R (R Z7396 u16 16) u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4859,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1354 u94 94),(R Z6108 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2223 43),(R Z6926 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3337,(R Z7557 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z618,(R Z5092 u78 78),Z618,Z618⟩,⟨Z1608,Z6320,Z1608,Z1608⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7060 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3635,(R Z7732 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z7819,(R u65 Z20 65)⟩,⟨Z753,(R (R Z5143 u78 78) u112 112),Z753,Z753⟩,⟨(R Z1673 u94 94),Z6378,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2507 113),(R (R Z7183 u16 16) u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z4082,Z189,Z189⟩,⟨Z1098,(R Z5494 u112 112),Z1098,Z1098⟩,⟨(R u109 Z1918 109),(R Z6628 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2737 56),(R (R Z7331 u16 16) u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z359,Z4600,Z359,Z359⟩,⟨(R u56 Z1217 56),Z5974,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2059 56),Z6812,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7434 u28 28),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4915 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1473 30),(R Z6196 u28 28),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6965,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3433,(R Z7617 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z828 u112 112),(R Z5171 u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1771,(R Z6430 u52 52),Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z7234,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4150 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1114,(R Z5638 u112 112),Z1114,Z1114⟩,⟨Z1967,(R (R Z6686 u52 52) u64 64),Z1967,Z1967⟩,⟨(R u87 Z2828 87),(R Z7350 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,(R Z4746 u112 112),Z386,Z386⟩,⟨Z1287,(R Z6012 u52 52),Z1287,Z1287⟩,⟨(R Z2097 u112 112),(R Z6869 u52 52),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7469 u52 52),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5002,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u30 Z1522 30),(R Z6244 u16 16),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2307 45),(R (R Z6996 u28 28) u52 52),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3493,(R Z7648 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z5267,Z927,Z927⟩,⟨(R u107 Z1827 107),Z6472,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R Z7294 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z289,Z4216,Z289,Z289⟩,⟨(R Z1147 u94 94),Z5742,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1987,(R Z6732 u16 16),Z1987,Z1987⟩,⟨(R u49 Z2898 49),(R (R Z7383 u16 16) u52 52),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z402,Z4802,Z402,Z402⟩,⟨(R u30 Z1326 30),(R Z6064 u28 28),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2196,Z6905,Z2196,Z2196⟩,⟨Z3262,Z7504,Z3262,Z3262⟩⟩,⟨⟨Z606,(R Z5058 u78 78),Z606,Z606⟩,⟨(R u27 Z1578 27),(R Z6286 u16 16),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2325 109),(R Z7028 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3579,Z7683,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1063 u23 23),Z5433,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1877,(R Z6538 u28 28),Z1877,Z1877⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7313 u16 16),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z333,Z4520,Z333,Z333⟩,⟨(R u87 Z1190 87),(R Z5797 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2038,(R (R Z6774 u16 16) u52 52),Z2038,Z2038⟩,⟨(R u126 Z2991 126),Z7411,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z469,Z4867,Z469,Z469⟩,⟨(R Z1359 u94 94),Z6120,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3375,Z7571,Z3375,Z3375⟩⟩,⟨⟨(R u109 Z657 109),(R Z5096 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1618 87),(R Z6330 u52 52),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7111,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3649,(R Z7755 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R Z7835 u52 52),(R u65 Z24 65)⟩,⟨Z773,(R Z5150 u78 78),Z773,Z773⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6390,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z7190,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4100,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1102,Z5600,Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R Z6652 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2768 126),(R Z7336 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z366,(R Z4632 u112 112),Z366,Z366⟩,⟨(R u56 Z1221 56),Z5984,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2063 56),(R Z6824 u52 52),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u109 Z3151 109),Z7442,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z510 u78 78),Z4926,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1506,(R Z6214 u52 52),Z1506,Z1506⟩,⟨(R u43 Z2249 43),(R Z6970 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3451,(R Z7623 u52 52),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5178 u78 78) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,Z6440,Z1778,Z1778⟩,⟨(R u49 Z2532 49),Z7246,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z262,(R Z4158 u78 78),Z262,Z262⟩,⟨Z1125,Z5710,Z1125,Z1125⟩,⟨Z1972,(R Z6700 u64 64),Z1972,Z1972⟩,⟨(R u87 Z2832 87),(R (R Z7356 u16 16) u28 28),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z390,(R Z4755 u78 78),Z390,Z390⟩,⟨(R Z1302 u91 91),(R Z6028 u64 64),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R (R Z2101 u112 112) u120 120),(R Z6873 u64 64),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7478 u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5013,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u30 Z1530 30),(R (R Z6254 u16 16) u28 28),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2312 45),(R Z7011 u52 52),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3517,Z7665,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z932 u84 84),Z5271,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,Z6486,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z7300 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,Z4326,Z296,Z296⟩,⟨(R u87 Z1178 87),(R Z5756 u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1991,(R Z6747 u64 64),Z1991,Z1991⟩,⟨(R u113 Z2934 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z406,Z4827,Z406,Z406⟩,⟨Z1337,(R Z6084 u52 52),Z1337,Z1337⟩,⟨Z2203,(R Z6916 u64 64),Z2203,Z2203⟩,⟨Z3317,(R Z7525 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z610,(R Z5064 u78 78),Z610,Z610⟩,⟨(R u27 Z1585 27),Z6298,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨Z2329,(R Z7033 u64 64),Z2329,Z2329⟩,⟨Z3603,(R Z7695 u28 28),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z159,Z3976,Z159,Z159⟩,⟨(R Z1068 u23 23),Z5457,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1881,(R Z6546 u28 28),Z1881,Z1881⟩,⟨(R u49 Z2694 49),(R Z7317 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4536 u112 112),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1194 87),(R Z5823 u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2047,Z6780,Z2047,Z2047⟩,⟨(R (R Z3047 u91 91) u124 124),Z7417,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z478,Z4876,Z478,Z478⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z6158,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u107 Z2233 107),(R Z6936 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3388,Z7576,Z3388,Z3388⟩⟩,⟨⟨(R u109 Z664 109),(R Z5117 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6338,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7132 u28 28) u52 52),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3672,(R (R Z7759 u28 28) u52 52),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7842 u64 64),(R u65 Z28 65)⟩,⟨Z808,(R Z5157 u78 78),Z808,Z808⟩,⟨Z1731,Z6402,Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z7197 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4122 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1106 30),Z5609,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1955,Z6662,Z1955,Z1955⟩,⟨Z2779,(R Z7340 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R Z377 u16 16),(R Z4674 u112 112),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1241,Z5998,Z1241,Z1241⟩,⟨Z2067,(R Z6838 u64 64),Z2067,Z2067⟩,⟨(R u126 Z3195 126),(R Z7449 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4956,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1513 u94 94),Z6226,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2270 107),Z6976,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3460,(R Z7633 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5217 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,Z6450,Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z7267 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z270,(R Z4168 u78 78),Z270,Z270⟩,⟨Z1133,Z5718,Z1133,Z1133⟩,⟨Z1979,Z6713,Z1979,Z1979⟩,⟨(R u56 Z2844 56),(R (R Z7360 u16 16) u28 28),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z394,(R Z4760 u78 78),Z394,Z394⟩,⟨Z1307,Z6042,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6885 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3241,(R (R Z7482 u52 52) u64 64),Z3241,Z3241⟩⟩,⟨⟨Z594,(R Z5024 u112 112),Z594,Z594⟩,⟨(R u30 Z1540 30),(R Z6270 u16 16),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2316 109),(R Z7017 u52 52),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3525,(R Z7672 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z981 87),Z5285,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1863 u52 52),(R Z6494 u28 28),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u113 Z2616 113),(R Z7304 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,(R Z4352 u112 112),Z300,Z300⟩,⟨(R u87 Z1182 87),Z5768,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1995,(R Z6764 u16 16),Z1995,Z1995⟩,⟨(R u60 Z2949 60),(R (R (R Z7391 u16 16) u52 52) u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4851,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z6094,Z1347,Z1347⟩,⟨(R u43 Z2210 43),(R Z6920 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3324,(R (R Z7530 u28 28) u64 64),Z3324,Z3324⟩⟩,⟨⟨Z614,(R (R Z5068 u78 78) u112 112),Z614,Z614⟩,⟨Z1601,Z6306,Z1601,Z1601⟩,⟨(R u45 Z2334 45),(R Z7055 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3618,Z7709,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z172,Z4008,Z172,Z172⟩,⟨Z1076,Z5464,Z1076,Z1076⟩,⟨Z1885,(R Z6556 u28 28),Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R Z7321 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z344,Z4560,Z344,Z344⟩,⟨(R u87 Z1198 87),(R Z5846 u112 112),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2051,(R Z6788 u52 52),Z2051,Z2051⟩,⟨(R (R u60 (R (R (R Z3077 u28 28) u52 52) u59 59) 60) u64 64),(R Z7424 u28 28),(R (R u60 (R (R (R Z3077 u28 28) u52 52) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3077 u28 28) u52 52) u59 59) 60) u64 64)⟩⟩,⟨⟨Z485,(R Z4897 u112 112),Z485,Z485⟩,⟨(R (R Z1462 u91 91) u124 124),Z6174,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2237 107),Z6942,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3397,(R Z7587 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z724,(R Z5121 u78 78),Z724,Z724⟩,⟨Z1659,Z6350,Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7166 u52 52) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3680,(R Z7798 u52 52),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38867 ok38867)
