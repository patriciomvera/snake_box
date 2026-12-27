import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s28315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 113261241024540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100949364644900102929465414) (lf 122609506648144) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638241481) (lf 9002812838871671652388) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731907719) (lf 878288798419763216) (lf 9731907719) (lf 9731907719)) (node (lf 130853293572238) (lf 9371783745845017919518) (lf 130853293572238) (lf 130853293572238)) (node (lf 8855446076609772716176) (lf 936823494652854280) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856913489) (lf 1062963873617641552) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 1126004372998078618) (lf 8265069185507607035956) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 679963) (lf 936849886958714892) (lf 679963) (lf 679963)) (lf 2056427)) (node (node (lf 12416376981) (lf 810727101253779472) (lf 12416376981) (lf 12416376981)) (node (lf 57729259987013) (lf 1004417075643023374) (lf 57729259987013) (lf 57729259987013)) (node (lf 876611) (lf 1098968479770247204) (lf 876611) (lf 876611)) (lf 3440927))) (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 12416508041) (lf 954865381221548060) (lf 12416508041) (lf 12416508041)) (node (lf 8781650092566125265038) (lf 1071986467847127148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 140748628820006) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 89620801110044) (lf 2885902347) (lf 2885902347)) (node (lf 1089970077883973778) (lf 9372026940224896368670) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 119311307415701) (lf 8560226073697495678984) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363537) (lf 1153049061109858372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10035389090457605750796) (lf 878304193998700596) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8523341883) (lf 8265069188806141919290) (lf 8523341883) (lf 8523341883)) (node (lf 2056395) (lf 1098966279539032078) (lf 2056395) (lf 2056395)) (lf 140753864851676)) (node (node (lf 972878685320413320) (lf 8264852992934283558928) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 114912455598217) (lf 14966587440) (lf 114912455598217) (lf 114912455598217)) (node (lf 1597603) (lf 107762877497392) (lf 1597603) (lf 1597603)) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (node (lf 1342130965958639626) (lf 1008919572671741980) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62128917192781) (lf 6124958618387998687240) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 134152767569968) (lf 15906676941) (lf 15906676941))) (node (node (lf 95117487743115) (lf 116559171977244) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 918844286689706056) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 747685508469276684) (lf 1777863) (lf 1777863)) (lf 16846348531)) (node (node (lf 936836693155217544) (lf 1008908582051905594) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1613893) (lf 9371954907919625748556) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 1153049057485979662) (lf 1810637) (lf 1810637)) (lf 17249067249)) (node (node (lf 10551960982613777399830) (lf 7822230214356251344912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13758980235) (lf 1004396186532397094) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 130854233047150) (lf 16443613413) (lf 16443613413)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 1080958479173025822) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178595473) (lf 1062937482117349384) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735783) (lf 1071984262045827120) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789811215) (lf 810737553727979550) (lf 43432789811215) (lf 43432789811215)) (node (lf 170428463366166) (lf 1144037462198173792) (lf 170428463366166) (lf 170428463366166)) (node (lf 729173) (lf 8560027917512914272268) (lf 729173) (lf 729173)) (lf 134705544077493)) (node (node (lf 14295408787) (lf 1008918479804039244) (lf 14295408787) (lf 14295408787)) (node (lf 8412634141899923931268) (lf 1044957718224109576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474257) (lf 828760197903564820) (lf 141302345474257) (lf 141302345474257)) (lf 3227913)) (node (node (lf 123705863954577) (lf 9371900831738748370960) (lf 123705863954577) (lf 123705863954577)) (node (lf 130306155323589) (lf 122607492284464) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257863) (lf 1062977066146562152) (lf 15638257863) (lf 15638257863)) (lf 3375433)))) (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 12148056197) (lf 139649520484380) (lf 12148056197) (lf 12148056197)) (node (lf 100949364644899552838074382) (lf 1004417078864248894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 140749837729828) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490004103) (lf 837748699420712976) (lf 13490004103) (lf 13490004103)) (node (lf 167133284016144) (lf 8855337962174994251806) (lf 167133284016144) (lf 167133284016144)) (node (lf 1745107) (lf 7674647250169005228040) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 1071986466035187820) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 107214867365946) (lf 1187857) (lf 1187857)) (node (lf 483381) (lf 8855446060660679245876) (lf 483381) (lf 483381)) (node (lf 104576584825608356753915930) (lf 8781532961585907662860) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816699)) (node (node (lf 14563942549) (lf 927820693310242832) (lf 14563942549) (lf 14563942549)) (node (lf 44535120437257) (lf 140752454795278) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 882796797167697958) (lf 1990885) (lf 1990885)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 15637880997) (lf 918844280247222300) (lf 15637880997) (lf 15637880997)) (node (lf 53331750412365) (lf 5239505895649074839560) (lf 53331750412365) (lf 53331750412365)) (node (lf 1639371844329750604) (lf 1153025969620500522) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 11476770955) (lf 98966985670684) (lf 11476770955) (lf 11476770955)) (node (lf 3557187621) (lf 927840490828185652) (lf 3557187621) (lf 3557187621)) (node (lf 9003002018649834406084) (lf 1153035862943596552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419314385) (lf 9003056057440805912656) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520417992841) (lf 1080962874132037667) (lf 88520417992841) (lf 88520417992841)) (node (lf 17114325179) (lf 9371900854828492554298) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 7231862345302922264590) (lf 1810525) (lf 1810525)) (lf 1720444884026638398)) (node (node (lf 2080595987) (lf 837764098355052560) (lf 2080595987) (lf 2080595987)) (node (lf 128107132035209) (lf 116011228725310) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852597349) (lf 130852622024752) (lf 7852597349) (lf 7852597349)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431499) (lf 1080980466318344220) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750363153) (lf 8781289765007005958152) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855504637150434525356) (lf 140750239547440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112709673787525) (lf 123151745310748) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025301) (lf 1144024268058640456) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023635) (lf 855771899526365196) (lf 2023635) (lf 2023635)) (lf 2007157)) (node (node (lf 10134659219) (lf 1080971125435793466) (lf 10134659219) (lf 10134659219)) (node (lf 97926681079912863791333380) (lf 9371954912317672259668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 1044923084413141012) (lf 1040479) (lf 1040479)) (lf 141304291786976)) (node (node (lf 88521357615255) (lf 7379535378184181071888) (lf 88521357615255) (lf 88521357615255)) (node (lf 59928551661581) (lf 1044957720237375526) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547813) (lf 1071961175657136190) (lf 16443547813) (lf 16443547813)) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 12819194023) (lf 7527082316872943042590) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353741) (lf 6125057697579801018376) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 140753461166128) (lf 16175194319) (lf 16175194319))) (node (node (lf 87420906365067) (lf 878304192522305566) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228341811) (lf 7600896326860307644468) (lf 4228341811) (lf 4228341811)) (node (lf 15101272277) (lf 1153012773467504652) (lf 15101272277) (lf 15101272277)) (lf 139654554599654)) (node (node (lf 14295670933) (lf 1008919579315667022) (lf 14295670933) (lf 14295670933)) (node (lf 5302198343) (lf 140752454746120) (lf 5302198343) (lf 5302198343)) (node (lf 141302345375905) (lf 1044936278552674324) (lf 141302345375905) (lf 141302345375905)) (lf 3244301)) (node (node (lf 319523) (lf 837756396002066460) (lf 319523) (lf 319523)) (node (lf 130306155323533) (lf 122608700391472) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911015) (lf 1071986464424575084) (lf 16040911015) (lf 16040911015)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 927840484519739420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912858267791) (lf 1062972120760156228) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040960235) (lf 8781532974780047196196) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187977) (lf 900827137522073616) (lf 1187977) (lf 1187977)) (node (lf 7718002739) (lf 8855355976573503766558) (lf 7718002739) (lf 7718002739)) (node (lf 1744981) (lf 140749837500424) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 1153029269497610302) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 26939175854089) (lf 123158389948512) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564735) (lf 7822320309438543102010) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1153035863212032012) (lf 2056413) (lf 2056413)) (lf 17249034477)) (node (node (lf 12416458889) (lf 1143993478645252112) (lf 12416458889) (lf 12416458889)) (node (lf 99135164195684672269221896) (lf 1004410478975811604) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 93469226172458) (lf 1990887) (lf 1990887)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 127555698213028) (lf 1080973869248479260) (lf 127555698213028) (lf 127555698213028)) (node (lf 62127843434569) (lf 828739306377019400) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726093) (lf 101167015542832) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624270987) (lf 102259078152220) (lf 13624270987) (lf 13624270987)) (node (lf 3557072917) (lf 1144013272942362676) (lf 3557072917) (lf 3557072917)) (node (lf 729159) (lf 639588116121894924) (lf 729159) (lf 729159)) (node (lf 1153054011731804368) (lf 1153052360450097232) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114908697043081) (lf 900827140340645946) (lf 114908697043081) (lf 114908697043081)) (node (lf 516145) (lf 7822338331533634011208) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 882783596853985294) (lf 6241820749) (lf 6241820749)) (lf 141304358985919)) (node (node (lf 12550660251) (lf 954857688666898448) (lf 12550660251) (lf 12550660251)) (node (lf 8560262138234951729288) (lf 129757338665068) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693605) (lf 936846589766008882) (lf 7315693605) (lf 7315693605)) (lf 3227955))) (node (node (node (lf 13221666949) (lf 3277173) (lf 13221666949) (lf 13221666949)) (node (lf 15772115115) (lf 1144046255204073500) (lf 15772115115) (lf 15772115115)) (node (lf 123709085573325) (lf 747685508200841224) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897103) (lf 1071964470836232240) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 918813498284261508) (lf 139646432731164) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098979476296319124) (lf 1144026467081896012) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1826967) (lf 1062937482385784844) (lf 1826967) (lf 1826967)) (lf 7852433461)) (node (node (lf 7748434236364146507923) (lf 927851487487967304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 1004393985495842824) (lf 125907840344261) (lf 125907840344261)) (node (lf 2089183) (lf 6567779561946705330196) (lf 2089183) (lf 2089183)) (lf 3227907)) (node (node (lf 105014032031887) (lf 8264979093723850162192) (lf 105014032031887) (lf 105014032031887)) (node (lf 100344827939109294114947084) (lf 122607895920682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944167) (lf 1062957274937262148) (lf 7449944167) (lf 7449944167)) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040583339) (lf 8855247890182446678046) (lf 16040583339) (lf 16040583339)) (node (lf 123709085524113) (lf 8781388844198808289288) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 140749837844530) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956871) (lf 918841536971112478) (lf 9731956871) (lf 9731956871)) (node (lf 3959775259) (lf 9371783757939645825076) (lf 3959775259) (lf 3959775259)) (node (lf 1843417) (lf 882782497342357516) (lf 1843417) (lf 1843417)) (lf 206715971502168)) (node (node (lf 253975) (lf 1080980469741125716) (lf 253975) (lf 253975)) (node (lf 13893181639) (lf 1044957718492545036) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397716005126304) (lf 1153055654958497812) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457297)) (node (node (lf 1368227) (lf 954849988058529820) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898132676) (lf 129757338239024) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 101166076002340) (lf 1908841) (lf 1908841)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 1892519) (lf 1144013269854748700) (lf 1892519) (lf 1892519)) (node (lf 131405532717199) (lf 1062977070374420584) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 1153052357497307172) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 1008913528579162128) (lf 1138699) (lf 1138699)) (node (lf 133602810945683) (lf 8265096195010743402526) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762974726248130400632900) (lf 8707718961494147710984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 8560226106682844512324) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361882121) (lf 139651064365182) (lf 44531361882121) (lf 44531361882121)) (node (lf 516127) (lf 8265060181606887161914) (lf 516127) (lf 516127)) (node (lf 1826971) (lf 801728704132038670) (lf 1826971) (lf 1826971)) (lf 140754267570412)) (node (node (lf 972865490509791368) (lf 7379409277394614468624) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 128106595147973) (lf 140752454844436) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925315) (lf 1044928582776586282) (lf 1925315) (lf 1925315)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3260781) (lf 2483134469) (lf 2483134469)) (node (lf 127555698196616) (lf 1008918473160097820) (lf 127555698196616) (lf 127555698196616)) (node (lf 62127843434513) (lf 8781280757807751200776) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823917) (lf 114361557975088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 112161125400604) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 954865387127341114) (lf 101716973740197) (lf 101716973740197)) (node (lf 581655) (lf 1152999579327774732) (lf 581655) (lf 581655)) (node (lf 8255332403) (lf 1153055660595642472) (lf 8255332403) (lf 8255332403))) (node (node (lf 7674566190327676371080) (lf 927848738104918074) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 581699) (lf 8265069198701746569292) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 1153025967741452302) (lf 15101305037) (lf 15101305037)) (lf 9445881521099733975230)) (node (node (lf 1946329101) (lf 6862999522521609830416) (lf 1946329101) (lf 1946329101)) (node (lf 5302231115) (lf 1004407181514620964) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 107764488863812) (lf 15906709733) (lf 15906709733)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 918828892587393054) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595529) (lf 855771899257929736) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541573198) (lf 1062963868517138480) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 918828891648401540) (lf 94568603475998) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3422871575) (lf 1008922876307046484) (lf 3422871575) (lf 3422871575)) (node (lf 9076798002143725928598) (lf 6125057699778824273932) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134706483601589)) (node (node (lf 46732801187861) (lf 1144024269602144328) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747289221) (lf 936823494854443016) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 1153011674492731412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 8191210140627843072142) (lf 9371864802941729341456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130306155323595) (lf 1044957720505810986) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449927719) (lf 1062963872007028816) (lf 7449927719) (lf 7449927719)) (lf 3293509))) (node (node (node (lf 1188989884648439812) (lf 113262784528419) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16040386703) (lf 7600896314765679738910) (lf 16040386703) (lf 16040386703)) (node (lf 8265082710607389065360) (lf 8560054936911655288840) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1974385) (lf 1098982775032021054) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 1008895937332641822) (lf 13892722831) (lf 13892722831)) (node (lf 102816351084699) (lf 8855337974269622157364) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 7674647252368028483596) (lf 1007709) (lf 1007709)) (lf 8523833451)) (node (node (lf 10671546515) (lf 1144037463741677664) (lf 10671546515) (lf 10671546515)) (node (lf 13893165191) (lf 122606285078542) (lf 13893165191) (lf 13893165191)) (node (lf 942181) (lf 855774099891798052) (lf 942181) (lf 942181)) (lf 3375389)) (node (node (lf 1315079680977813508) (lf 98967589650460) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8707854109071898083468) (lf 17181696048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404873) (lf 1098968476816900132) (lf 132506789404873) (lf 132506789404873)) (lf 3375445))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 116559775957020) (lf 12148121765) (lf 12148121765)) (node (lf 100948774286038799349235726) (lf 130856850489454) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145161) (lf 1153019372147982372) (lf 16175145161) (lf 16175145161))) (node (node (lf 110510650499207) (lf 94567664214032) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635782286) (lf 7527172388865490616350) (lf 130854635782286) (lf 130854635782286)) (node (lf 696403) (lf 1044909887320358920) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 1071971072872398928) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706439) (lf 102266124582947) (lf 13892706439) (lf 13892706439)) (node (lf 1126004372998013082) (lf 8855364995867386429492) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007691) (lf 1098979473544347660) (lf 1007691) (lf 1007691)) (lf 2056379)) (node (node (lf 12416458903) (lf 837748699420655632) (lf 12416458903) (lf 12416458903)) (node (lf 57729796874311) (lf 1044957718626762766) (lf 57729796874311) (lf 57729796874311)) (node (lf 106994141370981130044981282) (lf 140748495519780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695))) (node (node (node (lf 1335435) (lf 3195235) (lf 1335435) (lf 1335435)) (node (lf 15637880999) (lf 1008908577555300380) (lf 15637880999) (lf 15637880999)) (node (lf 8781650092016033906830) (lf 1099008066416705644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722662989) (lf 1153025969352065062) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5033517067) (lf 107212987154460) (lf 5033517067) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 837768498280611892) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134705007206597) (lf 8707800026287440527368) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347177) (lf 1153052359644790852) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724190736521) (lf 927848737702264884) (lf 79724190736521) (lf 79724190736521)) (node (lf 69823216705567) (lf 9371873833230728282170) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 140748226936846) (lf 1663131) (lf 1663131)) (lf 2089087)) (node (node (lf 1269787) (lf 8855148803294062952464) (lf 1269787) (lf 1269787)) (node (lf 128107668906181) (lf 12349341779) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 114359947362352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 12550774955) (lf 1080977167783411740) (lf 12550774955) (lf 12550774955)) (node (lf 53331750395921) (lf 639585917098639368) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676909) (lf 17181376560) (lf 15906676909) (lf 15906676909))) (node (node (lf 112709673787531) (lf 116561319460892) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 927851485944463432) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 765699906978791436) (lf 2023641) (lf 2023641)) (lf 16577880243)) (node (node (lf 1204243) (lf 1008908577555374138) (lf 1204243) (lf 1204243)) (node (lf 46734412161093) (lf 9372026965513663807564) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 738678309751390228) (lf 1826911) (lf 1826911)) (lf 17249067233)) (node (node (lf 10551960982613777399822) (lf 8264952072126085890064) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893197963) (lf 122606686961702) (lf 13893197963) (lf 13893197963)) (node (lf 15906676933) (lf 17181376672) (lf 15906676933) (lf 15906676933)) (lf 3244349))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 129753983303820) (lf 1144008873956327454) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085556937) (lf 1071944681372106760) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194343) (lf 140753058463792) (lf 16175194343) (lf 16175194343))) (node (node (lf 43432789794827) (lf 810734798842003486) (lf 43432789794827) (lf 43432789794827)) (node (lf 1396149972701069334) (lf 1144046258291196016) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 6510288969) (lf 8781388846397831544844) (lf 6510288969) (lf 6510288969)) (lf 1103514964915290292)) (node (node (lf 117110136283283) (lf 1080976073842098252) (lf 117110136283283) (lf 117110136283283)) (node (lf 8412670170696942895236) (lf 1062972116733624328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345441489) (lf 7010564470111323176980) (lf 141302345441489) (lf 141302345441489)) (lf 3293449)) (node (node (lf 15100813457) (lf 9371954874934276915216) (lf 15100813457) (lf 15100813457)) (node (lf 114912724033677) (lf 14966784048) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257831) (lf 1071984265401319528) (lf 15638257831) (lf 15638257831)) (lf 3408201)))) (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 15369412773) (lf 837768490630152220) (lf 15369412773) (lf 15369412773)) (node (lf 114912858300615) (lf 1044957721847988286) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255299691) (lf 9002866882067200196644) (lf 8255299691) (lf 8255299691))) (node (node (lf 9731907717) (lf 837759150552727568) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 9371846796239801221150) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1153019370268934152) (lf 1728707) (lf 1728707)) (node (lf 62129722499121) (lf 140753461772398) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9346855575561) (lf 112161730093132) (lf 9346855575561) (lf 9346855575561)) (node (lf 483357) (lf 9371954894725486215220) (lf 483357) (lf 483357)) (node (lf 1827037) (lf 1153029266142167052) (lf 1827037) (lf 1827037)) (lf 16846315707)) (node (node (lf 12416360585) (lf 954842291477118992) (lf 12416360585) (lf 12416360585)) (node (lf 57729259970569) (lf 122606285127700) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 936839992696242214) (lf 1876163) (lf 1876163)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 927851479636181020) (lf 15637717129) (lf 15637717129)) (node (lf 62127843434573) (lf 720652915320127496) (lf 62127843434573) (lf 62127843434573)) (node (lf 1639370194860933196) (lf 7674728333653995716650) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 13624254603) (lf 107214463729692) (lf 13624254603) (lf 13624254603)) (node (lf 3557187605) (lf 954862088592457780) (lf 3557187605) (lf 3557187605)) (node (lf 8117540287063797563540) (lf 720654015100207116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011731837160) (lf 1153049061915164752) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114908697059465) (lf 1080962877555081268) (lf 114908697059465) (lf 114908697059465)) (node (lf 140200551866527) (lf 8855446063959214129210) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 7674584203072756809742) (lf 6510321749) (lf 6510321749)) (lf 14093884496544365527102)) (node (node (lf 3959676955) (lf 900814493138354192) (lf 3959676955) (lf 3959676955)) (node (lf 8560262142083443769540) (lf 122608298491966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 134151156957232) (lf 7047258181) (lf 7047258181)) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 1144030862041055260) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843385361) (lf 1152999579059339272) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 936856480001851440) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 123158389325852) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 927853684967718988) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 882793497290637324) (lf 1728663) (lf 1728663)) (lf 7852679253)) (node (node (lf 10403094675) (lf 1144016570873266234) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115941660810297348) (lf 9372026969911710318676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 1071944682177413140) (lf 778271) (lf 778271)) (lf 3187075)) (node (node (lf 88521357615247) (lf 7527109330774125920272) (lf 88521357615247) (lf 88521357615247)) (node (lf 100344827939109294114947140) (lf 1062972118746890278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15369543845) (lf 140750240350270) (lf 15369543845) (lf 15369543845)) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 11476983951) (lf 7600869293167915466782) (lf 11476983951) (lf 11476983951)) (node (lf 123709085556881) (lf 738665108900970504) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485263) (lf 140753863868464) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731956875) (lf 900806791724818462) (lf 9731956875) (lf 9731956875)) (node (lf 4228341803) (lf 7822257255745224917044) (lf 4228341803) (lf 4228341803)) (node (lf 14564368585) (lf 7674611223571009454092) (lf 14564368585) (lf 14564368585)) (lf 206715971502168)) (node (node (lf 117110136283269) (lf 1080977173353726030) (lf 117110136283269) (lf 117110136283269)) (node (lf 6912811079) (lf 1004380791624548364) (lf 6912811079) (lf 6912811079)) (node (lf 9445746397716005191888) (lf 1098979474081218580) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293453)) (node (node (lf 352291) (lf 900806791724777500) (lf 352291) (lf 352291)) (node (lf 130306960629957) (lf 122609505796144) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 140753327358060) (lf 16577781927) (lf 16577781927)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 954862082686615580) (lf 1368103) (lf 1368103)) (node (lf 131405666967695) (lf 1099000917779185732) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726091) (lf 8560226089090658467876) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490069641) (lf 927848735286345744) (lf 13490069641) (lf 13490069641)) (node (lf 92487031319405306755432466) (lf 9371864810638310735902) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972254741) (lf 7231979435594699227144) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488242360368) (lf 8560226103384309628990) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44531361898505) (lf 131952938975267) (lf 44531361898505) (lf 44531361898505)) (node (lf 516155) (lf 8265042167208377647162) (lf 516155) (lf 516155)) (node (lf 1810587) (lf 1153052355886694412) (lf 1810587) (lf 1810587)) (lf 16846332141)) (node (node (lf 14563942537) (lf 774706006990241808) (lf 14563942537) (lf 14563942537)) (node (lf 99135754527527676485877768) (lf 1044951121959649300) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892547) (lf 801734202898137130) (lf 1892547) (lf 1892547)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 127554490237064) (lf 1144024264971190300) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535523123217) (lf 7010393326728413020168) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726061) (lf 855781789896425520) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476885643) (lf 107214866432028) (lf 11476885643) (lf 11476885643)) (node (lf 7852171301) (lf 900822191598796858) (lf 7852171301) (lf 7852171301)) (node (lf 729111) (lf 7010402336126691033100) (lf 729111) (lf 729111)) (node (lf 1153054011597586640) (lf 8781713156148537688168) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114909770817677) (lf 918836589504331834) (lf 114909770817677) (lf 114909770817677)) (node (lf 21475344432) (lf 8265069196502723313736) (lf 21475344432) (lf 21475344432)) (node (lf 6241820701) (lf 936826793187737614) (lf 6241820701) (lf 6241820701)) (lf 141304358953199)) (node (node (lf 12550627475) (lf 1008900884195442704) (lf 12550627475) (lf 12550627475)) (node (lf 8560262142083443769480) (lf 17181179987) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564549) (lf 1044932980823097394) (lf 7852564549) (lf 7852564549)) (lf 3277107))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 810742501530304542) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595533) (lf 765699906710355976) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 1098986069003108400) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046280383705464964) (lf 139648916504604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098977826827436180) (lf 1008919577772163150) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 1071944681640542220) (lf 2023623) (lf 2023623)) (lf 13724904574675183108148)) (node (node (lf 1220629) (lf 1008916280780783688) (lf 1220629) (lf 1220629)) (node (lf 112713432342661) (lf 1004396184519131144) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 828752501322055700) (lf 1826975) (lf 1826975)) (lf 3252619)) (node (node (lf 8191075032088930599054) (lf 8855274904083629555728) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100344827939107644646129676) (lf 1004407181917274154) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047274567) (lf 1071964474192019524) (lf 7047274567) (lf 7047274567)) (lf 3522881))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 16040419471) (lf 9371756724247253647390) (lf 16040419471) (lf 16040419471)) (node (lf 132505178546321) (lf 7674593206973476683784) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040911055) (lf 9002866889763781591090) (lf 16040911055) (lf 16040911055))) (node (node (lf 113809185431687) (lf 927848736225869854) (lf 113809185431687) (lf 113809185431687)) (node (lf 8254873643) (lf 7527172400960118521908) (lf 8254873643) (lf 8254873643)) (node (lf 1777865) (lf 936825693676109836) (lf 1777865) (lf 1777865)) (lf 25233784920)) (node (node (lf 1237139) (lf 1080980471888609364) (lf 1237139) (lf 1237139)) (node (lf 15503794375) (lf 1071979316256817164) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397715736690848) (lf 747687708834709540) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3522833)) (node (node (lf 1400995) (lf 1008893184392282140) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 130856044576816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161895) (lf 882795691481890852) (lf 7584161895) (lf 7584161895)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 900822184887795740) (lf 12416508069) (lf 12416508069)) (node (lf 8781650092566125297862) (lf 1071984268823871592) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 1153055656032239652) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 1080971122617221136) (lf 1006739467) (lf 1006739467)) (node (lf 133603213598867) (lf 8855392005370522796062) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762089264516544363790356) (lf 8781505937789120135176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 8707800059272789360708) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44533509398541) (lf 837768490630152227) (lf 44533509398541) (lf 44533509398541)) (node (lf 1040447) (lf 8855355991966666555450) (lf 1040447) (lf 1040447)) (node (lf 1728715) (lf 101165808336910) (lf 1728715) (lf 1728715)) (lf 140754267570396)) (node (node (lf 972878685320429716) (lf 7526983229984559317008) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 110514274869385) (lf 122606553661476) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925283) (lf 97867272699952) (lf 1925283) (lf 1925283)) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1080976068271767580) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 1152998479547695112) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177933) (lf 127555697705008) (lf 16175177933) (lf 16175177933))) (node (node (lf 42333143965709) (lf 112163272884252) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973740181) (lf 1008908582655885370) (lf 101716973740181) (lf 101716973740181)) (node (lf 12617996333166321254422) (lf 9002677717688710758412) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 16577896691) (lf 1153052362329145452) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 954865386523361338) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1614019) (lf 8265096220299510841420) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 8781532962685419290638) (lf 1843421) (lf 1843421)) (lf 9445881521099197104318)) (node (node (lf 10478164980977407000588) (lf 7379508356586416799760) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7181279307) (lf 1044951123033391140) (lf 7181279307) (lf 7181279307)) (node (lf 16443580645) (lf 114361558630480) (lf 16443580645) (lf 16443580645)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 927836091842150430) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858284177) (lf 882793497022201864) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584176538450182222) (lf 1071971067906097200) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1171471) (lf 94568603738142) (lf 1171471) (lf 1171471)) (node (lf 170428463464486) (lf 1080980470345105492) (lf 170428463464486) (lf 170428463464486)) (node (lf 1777753) (lf 738667307924226060) (lf 1777753) (lf 1777753)) (lf 16443547861)) (node (node (lf 10182836931262867980292) (lf 927853686511222860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 125907840311429) (lf 950373879711924232) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348696) (lf 101165002260500) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3449251)) (node (node (lf 8191210140077751713934) (lf 7822347307946563190800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912724082829) (lf 1071979318270083114) (lf 114912724082829) (lf 114912724082829)) (node (lf 6912794663) (lf 1071971071261786192) (lf 6912794663) (lf 6912794663)) (lf 3342661))) (node (node (node (lf 1188989885118226438) (lf 139651063988259) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16040583311) (lf 7822257243650597011486) (lf 16040583311) (lf 16040583311)) (node (lf 8855378520966094717072) (lf 101164196954120) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 140750240546878) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480971) (lf 1008913529518686238) (lf 10671480971) (lf 10671480971)) (node (lf 138001260109995) (lf 9371846808334429126708) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 9002812825677532119052) (lf 761883) (lf 761883)) (lf 8523833403)) (node (node (lf 10671546503) (lf 1144046259834699888) (lf 10671546503) (lf 10671546503)) (node (lf 15503777927) (lf 122605076348942) (lf 15503777927) (lf 15503777927)) (node (lf 876647) (lf 882795697656070180) (lf 876647) (lf 876647)) (lf 3391773)) (node (node (lf 1315106070263537698) (lf 102266124582940) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1695823) (lf 1004410480989077554) (lf 1695823) (lf 1695823)) (node (lf 16175145191) (lf 140748494602276) (lf 16175145191) (lf 16175145191)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 123156845821980) (lf 11611185285) (lf 11611185285)) (node (lf 100949364644900102929465358) (lf 17181696184) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992019110461640) (lf 855785095276511268) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1122439) (lf 810737552788455440) (lf 1122439) (lf 1122439)) (node (lf 130854635749518) (lf 7600959365160463040542) (lf 130854635749518) (lf 130854635749518)) (node (lf 942163) (lf 1071931485487235080) (lf 942163) (lf 942163)) (node (lf 62129856716849) (lf 1062977067757174888) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892837519) (lf 102266125443130) (lf 13892837519) (lf 13892837519)) (node (lf 1126002723126591642) (lf 8265096207105371308084) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 614427) (lf 140749837533196) (lf 614427) (lf 614427)) (lf 17114816755)) (node (node (lf 10805747849) (lf 900799095143366672) (lf 10805747849) (lf 10805747849)) (node (lf 57729259986953) (lf 1062972117136277518) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 91270202916902) (lf 1892581) (lf 1892581)) (lf 3490079))) (node (node (node (lf 1597579) (lf 3228003) (lf 1597579) (lf 1597579)) (node (lf 15637733513) (lf 1080966172666970140) (lf 15637733513) (lf 15637733513)) (node (lf 1712209) (lf 140753327874156) (lf 1712209) (lf 1712209)) (node (lf 1639371844329750628) (lf 140748897255466) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9597722763) (lf 11544059932) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376418857106) (lf 900818893063913524) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330671253) (lf 8781587002582412951560) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 8707908152260916215888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88520417992845) (lf 1008905283517022260) (lf 88520417992845) (lf 88520417992845)) (node (lf 8523341855) (lf 8265096210403906191418) (lf 8523341855) (lf 8523341855)) (node (lf 2056347) (lf 6125057700878335901710) (lf 2056347) (lf 2056347)) (lf 1720444884832075870)) (node (node (lf 2080612379) (lf 9371657637358869921808) (lf 2080612379) (lf 2080612379)) (node (lf 128106595131529) (lf 14966784160) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876069) (lf 127554087092272) (lf 1876069) (lf 1876069)) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 1144027563506122780) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418129) (lf 7010402333927667777544) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307497500845) (lf 936853181466918960) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 123151745048604) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 1008916279237279816) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777815) (lf 87970325856268) (lf 1777815) (lf 1777815)) (lf 16846315699)) (node (node (lf 3422724115) (lf 1008913531397734458) (lf 3422724115) (lf 3422724115)) (node (lf 55530505183301) (lf 8855446074954330406990) (lf 55530505183301) (lf 55530505183301)) (node (lf 794719) (lf 87970862727188) (lf 794719) (lf 794719)) (lf 141304358904033)) (node (node (lf 10551960982613777367054) (lf 8855247882485865283600) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8634004080183119200394) (lf 1004410480183771174) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676901) (lf 936853186835775550) (lf 15906676901) (lf 15906676901)) (lf 3277117))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 6862999530218191224862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579145) (lf 1098966279136378888) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735759) (lf 1071986461069115440) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43432789794823) (lf 878300893987373086) (lf 43432789794823) (lf 43432789794823)) (node (lf 1515701) (lf 7379535397975390371892) (lf 1515701) (lf 1515701)) (node (lf 794713) (lf 1153011673955860492) (lf 794713) (lf 794713)) (lf 17114783987)) (node (node (lf 12147925125) (lf 1144026468625399884) (lf 12147925125) (lf 12147925125)) (node (lf 8412670172895966150788) (lf 1071979315988381704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709622460577) (lf 9002812830075578630164) (lf 123709622460577) (lf 123709622460577)) (lf 3326217)) (node (node (lf 123156108132496) (lf 94568603435036) (lf 123156108132496) (lf 123156108132496)) (node (lf 130306960662733) (lf 122608297689136) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577847527) (lf 1099005863165591656) (lf 16577847527) (lf 16577847527)) (lf 3424585)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 900818886352863260) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912858300559) (lf 1071979319612260414) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449960491) (lf 1153025969217847332) (lf 7449960491) (lf 7449960491))) (node (node (lf 110510650499205) (lf 837748700024881168) (lf 110510650499205) (lf 110510650499205)) (node (lf 3959857203) (lf 7600977379558972555294) (lf 3959857203) (lf 3959857203)) (node (lf 1990867) (lf 936849886690279432) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 7674728344649111994430) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854093) (lf 112163273670732) (lf 26939175854093) (lf 26939175854093)) (node (lf 434205) (lf 9372026952319524274228) (lf 434205) (lf 434205)) (node (lf 1810643) (lf 8560226075896518934540) (lf 1810643) (lf 1810643)) (lf 16846250171)) (node (node (lf 14563844233) (lf 1008885487810871312) (lf 14563844233) (lf 14563844233)) (node (lf 57729796874249) (lf 1004396185324437524) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876131) (lf 1044926383753330726) (lf 1876131) (lf 1876131)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 15637880969) (lf 954873077803057180) (lf 15637880969) (lf 15637880969)) (node (lf 44535523155985) (lf 6051162634893771505672) (lf 44535523155985) (lf 44535523155985)) (node (lf 1639371844329701452) (lf 8560172049193664806954) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 10403045515) (lf 102258473984028) (lf 10403045515) (lf 10403045515)) (node (lf 7852171315) (lf 1008905284121002036) (lf 7852171315) (lf 7852171315)) (node (lf 9003002018649834406036) (lf 6051171644292049518604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 8781713142954398154832) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114909770817679) (lf 1080962874132160564) (lf 114909770817679) (lf 114909770817679)) (node (lf 17114325151) (lf 9371954898024021098554) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 8781388847497343172622) (lf 6510321741) (lf 6510321741)) (lf 141304358985975)) (node (node (lf 10671579283) (lf 918828891647868944) (lf 10671579283) (lf 10671579283)) (node (lf 7969930299079227113608) (lf 122608701145156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258149) (lf 17181179952) (lf 7047258149) (lf 7047258149)) (lf 3326257))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498123) (lf 1080987063388209180) (lf 129204227498123) (lf 129204227498123)) (node (lf 62128917192721) (lf 7674512142180183867400) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929871) (lf 1044942872669356080) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552835717) (lf 131952334995484) (lf 112711552835717) (lf 112711552835717)) (node (lf 828761849185206420) (lf 954875282731991116) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827015) (lf 936836692819181580) (lf 1827015) (lf 1827015)) (lf 7852679221)) (node (node (lf 12013707411) (lf 1144021520219095098) (lf 12013707411) (lf 12013707411)) (node (lf 97926681115943859833552900) (lf 1004380791356112904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 1098966279941685268) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 105014166282395) (lf 7600896307069098344464) (lf 105014166282395) (lf 105014166282395)) (node (lf 100344237589254090412032012) (lf 1071979318001647654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9003074085041038983332) (lf 936856485370658884) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 16040419495) (lf 7822230222052832739358) (lf 16040419495) (lf 16040419495)) (node (lf 132505178579089) (lf 7231862342004387381256) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718443) (lf 1044936280565940274) (lf 17114718443) (lf 17114718443))) (node (node (lf 113809185431691) (lf 900806791725080606) (lf 113809185431691) (lf 113809185431691)) (node (lf 3959840811) (lf 8264979113515059462196) (lf 3959840811) (lf 3959840811)) (node (lf 1777877) (lf 1153014972490792972) (lf 1777877) (lf 1777877)) (lf 25233883240)) (node (node (lf 954862087049461892) (lf 1144027568137027662) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4899528711) (lf 1004393985764278284) (lf 4899528711) (lf 4899528711)) (node (lf 8302034753247350751392) (lf 140749837598740) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293455)) (node (node (lf 417827) (lf 918821190502694940) (lf 417827) (lf 417827)) (node (lf 121509793800333) (lf 127557509644336) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 140753461575790) (lf 15503777959) (lf 15503777959)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 1008905279020367900) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 131405532717255) (lf 1062972121565462608) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726059) (lf 8707800041680603316260) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490069641) (lf 954852740864573456) (lf 13490069641) (lf 13490069641)) (node (lf 102816485367955) (lf 7822347315643144585246) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327672045589) (lf 7674701293364533772296) (lf 64327672045589) (lf 64327672045589)) (node (lf 13577312604388730732592) (lf 1153049060707205182) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44533509398543) (lf 131952938975299) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228341791) (lf 9371846811632964010042) (lf 4228341791) (lf 4228341791)) (node (lf 1827019) (lf 738678309348737038) (lf 1827019) (lf 1827019)) (lf 17248985325)) (node (node (lf 14564139169) (lf 6641539514444890226704) (lf 14564139169) (lf 14564139169)) (node (lf 99135754527527676485861384) (lf 1044957719029415956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892515) (lf 855777398426681386) (lf 1892515) (lf 1892515)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279761125512) (lf 927853678659469340) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 62128917192783) (lf 7231754255613330292744) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307900154029) (lf 140749434142768) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 109962102112284) (lf 13624500363) (lf 13624500363)) (node (lf 7852171285) (lf 918836590108311610) (lf 7852171285) (lf 7852171285)) (node (lf 680007) (lf 7674485122781442850828) (lf 680007) (lf 680007)) (node (lf 1990771) (lf 1153051262549065832) (lf 1990771) (lf 1990771))) (node (node (lf 114909770817673) (lf 918841538850160698) (lf 114909770817673) (lf 114909770817673)) (node (lf 1597507) (lf 8265096218100487585864) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 1044913185855242254) (lf 6241755165) (lf 6241755165)) (lf 141304358887615)) (node (node (lf 12550627467) (lf 1080958478233501712) (lf 12550627467) (lf 12550627467)) (node (lf 8560262142083443753096) (lf 17181696160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564517) (lf 1098976176351641650) (lf 7852564517) (lf 7852564517)) (lf 3326259))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 837764099294576670) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858316945) (lf 87970057420808) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503584177088541573222) (lf 140750642249776) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 918828891648401546) (lf 139646432993308) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098979476296204436) (lf 1080977171810222158) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1630359) (lf 1098966279404814348) (lf 1630359) (lf 1630359)) (lf 16443662549)) (node (node (lf 46731190509587) (lf 1080973874818842696) (lf 46731190509587) (lf 46731190509587)) (node (lf 125908377215173) (lf 122604673695752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 7010501419716539875348) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 8191210140627843104918) (lf 9371783738148436525072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100344827939109294114897932) (lf 1004410480452206634) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047274535) (lf 140750643003460) (lf 7047274535) (lf 7047274535)) (lf 3547567))) (node (node (node (lf 1188959098322862084) (lf 3539327) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819161231) (lf 7379535385880762466334) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353681) (lf 7231889363602151653384) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 1153025970157371442) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671497359) (lf 954852741804097566) (lf 10671497359) (lf 10671497359)) (node (lf 94905178124557991190806554) (lf 7600959377255090946100) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761939) (lf 1071933684510490636) (lf 761939) (lf 761939)) (lf 2056315)) (node (node (lf 1302679) (lf 1144030866671910996) (lf 1302679) (lf 1302679)) (node (lf 13490512007) (lf 140746884276236) (lf 13490512007) (lf 13490512007)) (node (lf 843877) (lf 90170691289124) (lf 843877) (lf 843877)) (lf 3178773)) (node (node (lf 1466531) (lf 1080950779503951900) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132620) (lf 130856849883184) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584161865) (lf 936838887815643172) (lf 7584161865) (lf 7584161865)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 918836583665713180) (lf 11208532105) (lf 11208532105)) (node (lf 8191291231262545068174) (lf 1071984269629177960) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 828755801064947750) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 1144021517400522768) (lf 2885787659) (lf 2885787659)) (node (lf 837768498751226002) (lf 9371900839435329765406) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762974726248130400632852) (lf 1153025967338799112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 8781587035567761784900) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44533509398537) (lf 837768497676632116) (lf 44533509398537) (lf 44533509398537)) (node (lf 8523341855) (lf 9371864826031473524794) (lf 8523341855) (lf 8523341855)) (node (lf 2056403) (lf 855771899660582926) (lf 2056403) (lf 2056403)) (lf 140754267504860)) (node (node (lf 972878684649324680) (lf 7600770206279531741200) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 119311039013061) (lf 122606956314666) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990851) (lf 12349341744) (lf 1990851) (lf 1990851)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 1342104577679573002) (lf 1144026463994478620) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 62127843418185) (lf 720654014831771656) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 129754720993328) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887580933094851559428) (lf 113260637044764) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702591025331) (lf 1080966176693944378) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777875) (lf 1153002877862707212) (lf 1777875) (lf 1777875)) (lf 16846332147)) (node (node (lf 936836693155233932) (lf 954870335869190202) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1630403) (lf 8855392030659290234956) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 8560226076996030562318) (lf 14832804045) (lf 14832804045)) (lf 9445881518900173848766)) (node (node (lf 1302559) (lf 7527082309176361648144) (lf 1302559) (lf 1302559)) (node (lf 13893214411) (lf 1062972118612672548) (lf 13893214411) (lf 13893214411)) (node (lf 15638241477) (lf 127555698163816) (lf 15638241477) (lf 15638241477)) (lf 3506487))) (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (node (lf 95119165653132) (lf 954857689606422558) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353743) (lf 936836692550746120) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 140751447654448) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 17043571204107) (lf 107213927727134) (lf 17043571204107) (lf 17043571204107)) (node (lf 170428463464470) (lf 1144030865128407124) (lf 170428463464470) (lf 170428463464470)) (node (lf 6510288981) (lf 7231862344203410636812) (lf 6510288981) (lf 6510288981)) (lf 16443547829)) (node (node (lf 83418980840616371454885892) (lf 954875282128011340) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8412670172896167502018) (lf 936823495659749384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348688) (lf 1098959680723877908) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761)) (node (node (lf 10805829777) (lf 8265096187314162008080) (lf 10805829777) (lf 10805829777)) (node (lf 130305886871749) (lf 1099000916034355242) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927463) (lf 1098992669026058320) (lf 16040927463) (lf 16040927463)) (lf 3293511))) (node (node (node (lf 1188989885118226436) (lf 89619861569552) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 104465014505614) (lf 8264979101420431556638) (lf 104465014505614) (lf 104465014505614)) (node (lf 8855446076609906966672) (lf 855758700152225800) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856946257) (lf 936856486981271620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113810124955787) (lf 1080953531370700830) (lf 113810124955787) (lf 113810124955787)) (node (lf 855786745484361882) (lf 8265060178308352278580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 680011) (lf 1153019370537369612) (lf 680011) (lf 680011)) (lf 2089211)) (node (node (lf 10805764245) (lf 711647907975233552) (lf 10805764245) (lf 10805764245)) (node (lf 8486430125394151096454) (lf 122607895691278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942183) (lf 936838893184614436) (lf 942183) (lf 942183)) (lf 3359007)) (node (node (lf 1315106069256880132) (lf 109962706092060) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028331806735) (lf 1071979318806954034) (lf 61028331806735) (lf 61028331806735)) (node (lf 15638257865) (lf 828760198977306660) (lf 15638257865) (lf 15638257865)) (lf 3473749))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 15369347237) (lf 131952938975260) (lf 15369347237) (lf 15369347237)) (node (lf 100949364644900102929432590) (lf 1004410481794383934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 1098979475154960420) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004103) (lf 878300893047848976) (lf 13490004103) (lf 13490004103)) (node (lf 7583703057) (lf 7822320294045380313118) (lf 7583703057) (lf 7583703057)) (node (lf 679955) (lf 140746615554056) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 1071984267011932264) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600770206283894702214) (lf 102266124656698) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227823600260169882) (lf 8855392017465150701620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 1153025967607234572) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 12416458901) (lf 918813493921284112) (lf 12416458901) (lf 12416458901)) (node (lf 57729796874309) (lf 1071979316391034894) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 855775199403425830) (lf 1925349) (lf 1925349)) (lf 3522847))) (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 1144016568389681180) (lf 12416491657) (lf 12416491657)) (node (lf 44535523156041) (lf 140753462091886) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429734148749317144652) (lf 1153019372550635562) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10403029131) (lf 13087637532) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 918833291573428276) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 9002947931467330224136) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347153) (lf 8781695128555888640080) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059469) (lf 1008913530995081268) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819325087) (lf 8855392020763685584954) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 738668407435853838) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1720444884831944766)) (node (node (lf 3959660571) (lf 810742500590780432) (lf 3959660571) (lf 3959660571)) (node (lf 128107668971721) (lf 104464342736958) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726437) (lf 129753110380592) (lf 7315726437) (lf 7315726437)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 1008922871206674460) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192777) (lf 7674485120582419595272) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906480301) (lf 1098982770468175920) (lf 15906480301) (lf 15906480301))) (node (node (lf 95117487743109) (lf 123156241842204) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 1080973873275338824) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728711) (lf 101165808320524) (lf 1728711) (lf 1728711)) (lf 9224480056519836713138)) (node (node (lf 3422740499) (lf 1080966176089964602) (lf 3422740499) (lf 3422740499)) (node (lf 42336097181701) (lf 8855446078252865290324) (lf 42336097181701) (lf 42336097181701)) (node (lf 778319) (lf 936836693356052500) (lf 778319) (lf 778319)) (lf 17248952545)) (node (node (lf 86441664369572064459407374) (lf 9371756716550672252944) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1679437) (lf 1004417077253636134) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 1044939577892864062) (lf 16443547845) (lf 16443547845)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 129753983254668) (lf 7379508364282998194206) (lf 129753983254668) (lf 129753983254668)) (node (lf 114912724066449) (lf 140748226887688) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114734831) (lf 140753326932016) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593097067773902854) (lf 837759151492251678) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1531963) (lf 7527109350565335220276) (lf 1531963) (lf 1531963)) (node (lf 729161) (lf 7010510422517748121612) (lf 729161) (lf 729161)) (lf 17114783975)) (node (node (lf 14295408773) (lf 954876383787122766) (lf 14295408773) (lf 14295408773)) (node (lf 1630279) (lf 1099000913752653832) (lf 1630279) (lf 1630279)) (node (lf 141302345441441) (lf 1153019371074240532) (lf 141302345441441) (lf 141302345441441)) (lf 3195149)) (node (node (lf 303139) (lf 810734797835190300) (lf 303139) (lf 303139)) (node (lf 121510062301325) (lf 116011630624816) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911047) (lf 140753058922600) (lf 16040911047) (lf 16040911047)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 918833285130780700) (lf 125906229502117) (lf 125906229502117)) (node (lf 131405666967751) (lf 140752455188542) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 7674728330355460833316) (lf 7181262891) (lf 7181262891))) (node (node (lf 1122437) (lf 878304191582781456) (lf 1122437) (lf 1122437)) (node (lf 7717953587) (lf 7822338308443889827870) (lf 7717953587) (lf 7717953587)) (node (lf 1728659) (lf 1098979473275912200) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 8560172060188781084734) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361898509) (lf 113262785298510) (lf 44531361898509) (lf 44531361898509)) (node (lf 173726729928732) (lf 7527172404258653405242) (lf 173726729928732) (lf 173726729928732)) (node (lf 1810635) (lf 8781587004781436207116) (lf 1810635) (lf 1810635)) (lf 17249034485)) (node (node (lf 14564139157) (lf 1080943082922541072) (lf 14564139157) (lf 14564139157)) (node (lf 99135754527527676485877828) (lf 122605479002132) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 140748629737510) (lf 1925351) (lf 1925351)) (lf 3260709))) (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 1008916274136809500) (lf 101166211170440) (lf 101166211170440)) (node (lf 53331750412361) (lf 630578717843881992) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177963) (lf 8560226092389193351210) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 102265520603164) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 1080962878159061044) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 6124958620587021942796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837136) (lf 1153051260938453072) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 88520417976457) (lf 1080971125033140276) (lf 88520417976457) (lf 88520417976457)) (node (lf 139650796044446) (lf 9372026955618059157562) (lf 139650796044446) (lf 139650796044446)) (node (lf 6510321693) (lf 855761998687109134) (lf 6510321693) (lf 6510321693)) (lf 141304358985967)) (node (node (lf 10671579275) (lf 927836090902626320) (lf 10671579275) (lf 10671579275)) (node (lf 8560226109437932765320) (lf 122609506451536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693637) (lf 855781796473192498) (lf 7315693637) (lf 7315693637)) (lf 3195187))) (node (node (node (lf 11074183301) (lf 3195253) (lf 11074183301) (lf 11074183301)) (node (lf 12550758539) (lf 1144037459110920220) (lf 12550758539) (lf 12550758539)) (node (lf 114912858317001) (lf 1153002877594271752) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574823) (lf 1062957271447273520) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 774698310208405636) (lf 131954482479132) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098979476296319140) (lf 1080976072298594380) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023647) (lf 1044923083876270092) (lf 2023647) (lf 2023647)) (lf 7852564565)) (node (node (lf 12013756563) (lf 918844288233209928) (lf 12013756563) (lf 12013756563)) (node (lf 117111747322053) (lf 1004384089891045384) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 738671705970737172) (lf 1827023) (lf 1827023)) (lf 3219847)) (node (node (lf 105014166282383) (lf 7822257235954015617040) (lf 105014166282383) (lf 105014166282383)) (node (lf 100344827885064449117683724) (lf 122606955397162) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1892455) (lf 1044942876427747396) (lf 1892455) (lf 1892455)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 12819193999) (lf 8264952079822667284510) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353737) (lf 7674584199774221926408) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452495) (lf 1098979476094484530) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365063) (lf 900827138461597726) (lf 87420906365063) (lf 87420906365063)) (node (lf 8254873651) (lf 8855274923874838855732) (lf 8254873651) (lf 8254873651)) (node (lf 15101272265) (lf 855760899175481356) (lf 15101272265) (lf 15101272265)) (lf 25233883224)) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 98531217785703672605851654) (lf 122604942131212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005191840) (lf 8781587009179482718228) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375377)) (node (node (lf 1351843) (lf 927828389891653660) (lf 1351843) (lf 1351843)) (node (lf 130305886822541) (lf 129756532932656) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 7674593222366639472676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 1368199) (lf 1080962874132037660) (lf 1368199) (lf 1368199)) (node (lf 113813078204559) (lf 1062977069569114216) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846282987) (lf 8781587017975575740452) (lf 16846282987) (lf 16846282987))) (node (node (lf 1646729) (lf 954870333050617872) (lf 1646729) (lf 1646729)) (node (lf 133603213615283) (lf 9371873817837565493278) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 8560145008904202862600) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 1153052359242137662) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 139649520787582) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341883) (lf 7822338323837052616762) (lf 8523341883) (lf 8523341883)) (node (lf 2056415) (lf 87970460073998) (lf 2056415) (lf 2056415)) (lf 1153058959936815324)) (node (node (lf 828750302433935496) (lf 6862900443329807499280) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 114912455614661) (lf 1062972117538930708) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 936842191719497770) (lf 1990891) (lf 1990891)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 127555698213000) (lf 954875276826345500) (lf 127555698213000) (lf 127555698213000)) (node (lf 53331750412305) (lf 7674476113383164837896) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177957) (lf 104465953177648) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 109964249595932) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 927843789363068986) (lf 64324987297813) (lf 64324987297813)) (node (lf 778263) (lf 8781289767206029213708) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 1153052362060709992) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 927843788759089210) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 565315) (lf 7822347340931912024140) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 140747018207246) (lf 15101305045) (lf 15101305045)) (lf 9445881521099734106334)) (node (node (lf 837756402512576650) (lf 1144008873016803344) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663051) (lf 122606552743972) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 104465953980478) (lf 6778560549) (lf 6778560549)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 900814494077878302) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 101165808287752) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666995278) (lf 1044949469739221040) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 918828891447050372) (lf 139651063988252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228276263) (lf 1144027566593523790) (lf 4228276263) (lf 4228276263)) (node (lf 2023575) (lf 140748226920460) (lf 2023575) (lf 2023575)) (lf 16443662517)) (node (node (lf 46731190509573) (lf 1144024267454660680) (lf 46731190509573) (lf 46731190509573)) (node (lf 117111478853765) (lf 1004407179635572744) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 9002749779680795328532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293443)) (node (node (lf 8191210140627843104910) (lf 7822320286348798918672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912724082885) (lf 1004417077522071594) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927751) (lf 1044949473497514064) (lf 7449927751) (lf 7449927751)) (lf 3227973))) (node (node (node (lf 9740205138888510980100) (lf 107212987195422) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583335) (lf 7527109338470707314718) (lf 16040583335) (lf 16040583335)) (node (lf 8855446076609906966728) (lf 7674611221371986198536) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372026984762366017742) (lf 936853188446388286) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124972175) (lf 954870333990141982) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911276715) (lf 8265042163909842763828) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 140746883989516) (lf 761931) (lf 761931)) (lf 8523833459)) (node (node (lf 1237127) (lf 1080987068958376032) (lf 1237127) (lf 1237127)) (node (lf 15503843527) (lf 140752454778892) (lf 15503843527) (lf 15503843527)) (node (lf 876645) (lf 801730904363253796) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 1351717) (lf 1144001175226662940) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 134155384815664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960349040712) (lf 1071946878650023972) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 15637733541) (lf 927843783054671900) (lf 15637733541) (lf 15637733541)) (node (lf 8781650092566125297806) (lf 1099005867393450088) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 936839987327270950) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 86863767650332) (lf 2885804043) (lf 2885804043)) (node (lf 1089973376486105250) (lf 9371954882630858309662) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 134704738771141) (lf 7674728314962298044424) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074449) (lf 9003056050843736145988) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389073414974177288) (lf 837768491234181172) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228341791) (lf 7822347331036307374138) (lf 4228341791) (lf 4228341791)) (node (lf 1728667) (lf 936836692953399310) (lf 1728667) (lf 1728667)) (lf 137455329968348)) (node (node (lf 972878685320429704) (lf 7822131135164449013776) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 128107132035269) (lf 14161281072) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 104464342564912) (lf 1990819) (lf 1990819)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 1342130966965346338) (lf 954876376337989660) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535388905489) (lf 6051171642093026263048) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057627309) (lf 130854232637488) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797112474035109892) (lf 113262784528412) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 99517816152213) (lf 1144016571477246010) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827033) (lf 738678309214519308) (lf 1827033) (lf 1827033)) (lf 16443662515)) (node (node (lf 936836693155233928) (lf 1008908577555300387) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1663171) (lf 9371900864724097204300) (lf 1663171) (lf 1663171)) (node (lf 1810645) (lf 8781695092272004923406) (lf 1810645) (lf 1810645)) (lf 9408965512754617893054)) (node (node (lf 10551960965571011592206) (lf 7600869285471334072336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15772262603) (lf 140752454975524) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 129754721419372) (lf 15638241445) (lf 15638241445)) (lf 3522871))) (node (node (node (lf 2617434119) (lf 3506553) (lf 2617434119) (lf 2617434119)) (node (lf 129753983303844) (lf 1008900885134966814) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085573265) (lf 1044923083607834632) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194347) (lf 1062977062656868400) (lf 16175194347) (lf 16175194347))) (node (node (lf 17043571204103) (lf 810734797835231262) (lf 17043571204103) (lf 17043571204103)) (node (lf 170427658059798) (lf 1080987067414872160) (lf 170427658059798) (lf 170427658059798)) (node (lf 5973385289) (lf 7674584201973245181964) (lf 5973385289) (lf 5973385289)) (lf 16443416757)) (node (node (lf 12147925139) (lf 954875284275494988) (lf 12147925139) (lf 12147925139)) (node (lf 7822338331541218279556) (lf 1004417075240370184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457315920) (lf 140747420860436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211529)) (node (node (lf 15100813471) (lf 8855391997673941401616) (lf 15100813471) (lf 15100813471)) (node (lf 112713566560397) (lf 140752455024682) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577798375) (lf 140751448309840) (lf 16577798375) (lf 16577798375)) (lf 3342663))) (node (node (node (lf 9731907719) (lf 107212047613968) (lf 9731907719) (lf 9731907719)) (node (lf 130854635782310) (lf 8855274911780210950174) (lf 130854635782310) (lf 130854635782310)) (node (lf 8855446076609906933904) (lf 882780298319101960) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946225) (lf 1044949475108126800) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13892706443) (lf 1080971123556745246) (lf 13892706443) (lf 13892706443)) (node (lf 1126004372998078634) (lf 8855355988668131672116) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007699) (lf 882806691430170636) (lf 1007699) (lf 1007699)) (lf 2056435)) (node (node (lf 10134659209) (lf 94567663894544) (lf 10134659209) (lf 10134659209)) (node (lf 1646665) (lf 1004410478573158414) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 1071946882005975076) (lf 942187) (lf 942187)) (lf 3408159)) (node (node (lf 10773348927598900822020) (lf 112161729380380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028197523471) (lf 122608298688574) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175145189) (lf 7010564478907416199204) (lf 16175145189) (lf 16175145189)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p28315 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1adc10885c9194d002e6398883028a002c64485b30f421d4c3d8879f0e9e21043cb879d0e9620b46398c7703d60a346408b5d16b2085479782d705b200240308c47191a325407d822904f6328465286830c1a1954391832f05ce0a4c2bc86b70bee139c25d86ef0ffe21ac42a45b3828a31dc0f582ed1e99002e04c814518e631dc0f58f690016328c1318609014a09047a48c4680173da41018207013200940108011028a31cc63b81eb03de2d6c5af8f6b042a3cbc0058c47053a0a8405880ad05ce1c2c18186b50d7e149c11e827b194e1e8465287530c1a20942c185b3193e0f7429f83649ed7080c0a28c7703d607bc3cb874f0f3e3d34173829c9ed331cc441c5d5194208a464647af8c1a32920a2c14519190b1661b828d1902311c09d810d134d056e0d98300828b320476f821b18e607a41148ca11902329434187af04060b1c15c8ca7191216a435b81450c2a328c35689150e4105160ad82b919120ba464a82c5189a051410182e70452328410d8c730baa07a464081ef04a63d9c137809901521e5c623813b186e1d3c02e810d110600dc3a6800e8f5f08a46508c81194a1a0c0ad82e7051a07bc3d78aaf0d5a171430a82110022094a3d7c22919423204652868302b60a3412b825519461ab461b87af19120ba464a826f188e04ec08689c48f5f0a341148ca119021a0c49685a705ce086c63981e903de1c8435a829e82b7056c64482b91ed208a46508c81194a1a0c14687af04ae090c3568aee8f5f08a46508c811ed23294341815b19120ae414681ef155e1ab42e282110096013c3d78c369ed3320476fc2711e9d056e10d8c73045232842ea815b0e961e547b34775839e31720adc7751e72086c63982d7192a08a4650828d190207bc0ad8edf009608442e28ca304e21a243568aae9e73086c63981e9051a0b1c1628ca7189a1adc0a282929dbf30dc650828d1dbe013c3d7cc4d037227e20adc28d04aa30dc0ad8f388eeb086c6398229194217543d7874f0f2e3d9a0adc775028a06e401b815a9ecf07a410a82d700ba32541378c469ecb214c41b484f909e21944174f638922125c64f8f6186760fae1f7836487bb0fac1ee85269ebf1b4c1e38f5e8e43181c2e886250b0620cc43188208e331c6428887209ebf124424b8365193d3d7619d83649eb701bc26c4f57908621427a8c27719293cd62c1879710ca208a654c1ef1e6920f613d8c46851b3d5c6548f51051a32223acc75910793d467ab8ca905ce0a9c0f78f51029a313415a8ca70d7e0a7a7a8cf5719520b9c7a84f5990c61e527abc1e918e63d5610d8c8c995332346548c8905563ce67aa8c4c9e671e543a588330c491e663a987989dbf07bc10885cb193e17146518c81186e0fe41e48f391e6520ae2c18759105532a615381ef195231340278edf0422162475f4f538c1208fa76fcca9189a053402782a703de3b7c63b8f53191a086c1148c7319423d342ea8ebf0f3e1e842ce86b50d7e1c2c3a78753194e1e5c41285a9042a3cbc0058057188e160c015860d036a329413d83029eab061c62e4f53995231340a68f51854e07bc14e4edf995231340a682a703de090c14e4ca9854e32046548c77056a329c76f82f785ee3d3e1988c949dbf1afc0f7829e995332046468229194232a465186090b4e1a2411f879d0e9620cc76f4ca9856a32a27a6cf4b047e30dc304825b19453d2e04e823c8f671e5c432879e8eab1d543d94ca9994e1c546544f498f3e1d3c3cb8f2e9e8f0cec02985cb06c13d1639a87489e870cec02985cb06c53d06431879c9e7f1e5c43287ae87f315041fc476b8c5602fe05f883b10221daa79ec6bf05453cee429878c9e7317c448582110b8a328c13986890d5a2b3a79bc753104a160a79ac29d053e004c2c482109e6730dc623813b021a26b2798c53709d215b2797c1eb00ba0852796c86b0ef93cae2de86049e53170c38b4f2789761e0442d88029e4b1afc16086e29e4731bc1588c4c9e43016c2ea82149e3f02d42934f1d8de60ccc78dc85910b61f322b2c54d0ace159439b852108353c6642e87e7909a1f9a78bc54d09de11c42b64f158a9a122427484d89e27153422883bd08393bbe2a78eee97d30e8c1cc84d897cf2fa45f384d89e23186433b4f0f89b2149c36085a30e0e1ba2786c3050e1b1c3438585a29e173b740ed83b5835e00aa1d7c3b509820eba784c33b094e171c1b246198c32185c2934f0789e60672782c4f3033d3c0e40a8f0190ce1fea77fc30d16013bf629781bb0ab21dec43388149df70ee41e64ef98786108a25bc4b70e4d3bde2a78371077a113c20e4ef58e063bce12183029de3153422b8eef86e21082776c7090e753bae2a684630a7215aa774c7030e3d3b9e1de83f09dcb09cc1814ee38a9606ac37d81c31dc31c9c17fc785103a21ca0d0c61d0a4d065e0d084c5032d0bf617f852505f93b7e30486249dbb05e40d681da8c8316ec30246318c6219042d14abb940a0c2c55d4edb850e111405d81209db3152c0d28ecc9daf18cc32185a29dab06c40ea4ed3851a0b72768c4d309863b3e04b83b09d9b0c647634ecb81220662764c54509ba14ac2ad4ec782e20702762cca5194619fc6404ec3814e02ac2934ec183d60bac11f4ebf829a0a8266ec1e703f930d666e8039006630d266eccdd005e31b275ec04901a1) (q (ReplayFast.packedGroup 6 0x3b7e24484a89d8b207440d4ec1829a0a72654c551065a1ce2653c53b0e35328e33686710b45328633387368cc3197433085a2993f1524644c55b102621ac639c8690e4d31360d780e903a51efe3ea87be988f206c40e87d0986f204c5aec86b10d12d6e2a0863b0e392d662a4831b0e4d220e2a483250e4d21461b883b29083152c18a81ab03811fee3fd87e390ce1f8a41ec3290e7120962ee87368f0b20743c2477b90ce1dea3ecc6ef0f8b206c40e885e8f731df43d7c86b0f911e7e18c8db68f3b05d476a47958a9a3cc23c6c1af03a907f601f81fc8eeb14f41a784aa8e9f01dc2f6c79510c61d722f5c5ed0bd613622bec5970b36053c151400b9902002c7a741f98b62189a06cc2470b45002e0058c89001231bc0f381f918e609a413b827518ee329462385750f42214c3c680d883f3002c644800918de0aa43a78c77001231bc0fc81ff0f12311c431827b0af91d3e0058c8904e232942ec8f670f2a218c3c4800b1912002463780d9855207e2005c00b1919035606a801101b11d360fa874e8aeb18343a641f9801231bc0f381f883ff01740f381ff042a15d42bd81fb0e421d320ffc1e70f2a1e5c43188650f121e7c0fd85770e9907e60fd814303f216c465381ff19451d9e03484d88acb130426185648eb7210c3e2474f829a0b0c79e474d813e09023a5c53709590d3619b83c906991c867a087888e1707d415e86bf0541195e40887d88c1f3d643c445b386e60eca2bfc3ed0a4d125633d836487d719ec39042b786ea00aa005c00b056e320400582691e9d0b6604f874a856f31dc15b878910c61e7416c809f188e09e413a8ca5192a0bc63068ec085b3002463781e704821d2c30682eb1ea23292005c00b10c61e2415bc00918de079c0a18ca7057a0adc65185b103f607f4791802d007e053416c8c9e856f07d435f82bd001231bc0f381ff03f23afc79141ff8b820024637802d007e00f401c8c9f189a30dc19d84a707d5050e0f385b5056607ea005cc73051607d40048c6f03ce1e543ce8143054e0aec15e8c4d194e00f40fc878d10a620dc15b865718ee07fc17982eb05e2325424a800a8afb32942ec860d0ecd12560048c6f03ce00f40fc878f108621442da8b5d16b215f4120857b0afe183c10a86d300be125416e85090f72219c406457d801231bc2da81e7000e027410a8c370afa17543698ca1092e16e464f804d1ec5002e0048c6f0b6a079c6518609001616ca32bc00918de079c01e81f90f1a214c41b85b50cae186c30a85b28caf002463781e7190200f40fc878d10a61da43858c3703720bdc32b8c468e17002463781e7190200f40fc878d10a620dc2da80a904a6096476f85b39946329476283658c0e189217bc09b021a02f215bc00918de079c6408c7305ce0ada0a1cc73190207d40a1829d001231bc17381e7056f0bdc0ffc79d0f2a08fc11e857b000e08520a1c79d18e632040fa800918de079c01080130052050c0a7814d189a00f4385874d053e16242cb86b50d8a1afc65385b5056e07fc3c6878f10a6210c41b877710a216cc129800918de0adc2da836519463d7c3154365801231bc15b803d16b62d7c12c8c37037205742488497193e0f741b245b3801231bc0f3879d18ee1d9c11f82410bb2027c65285b3188d1d36173800918de079c11f82f68e170024637879d0f2a31cc0f3857b042a001c02e870b188d0bde17b8c768e97079c11e470b9902002463781e70cae31dc3068ca50b6608f232bc26f1e9d160627584d885b3129c0b642c583ce07e2146c5ad19b9073e0288f0880133d540044145836a06cc0154009828a31dc0f5828d19022d746398c8d045232842ea877505160ae41628331192a002465482e7064e08fc529879f02e21d3c16e87970f763cbc3ad8781038900260a28c7718e632341148ca10baa0b143b3874b10663204004825b19461a242d386248013320462e8331192a051463b8c73191a08a465085d5058a1d9c3a587a7001207ac61b809d04821e7c3a78797108208547978057188e073c16c8ca50d060a2432b810907f6041a16ccc73191a08a465085d5028a31dc0f582c5186e0274120879f0e9e1e5c7978c4719020cc416c42c5991a1dd415c8c810b020b147a74581828a31dc3068ca50c12328c2c0877518e632341148ca10baa07ac12d8c37013a1ebc64a827b188e017479787971ed61d3c0a1814d0e9a1c2a3d7c33119011dd66398c8d045232842ea814518ee3224412879f0e9e1e5c79782d7188e32543d78c8918e6051463b81eb191a08a465085d5104a1e7c3a7879705ae32547978c47042a015c420879d0e961e9c0048c8104f6329434182890cae04241fd8775020d20966398c8d045232842ea814518ee0a341768824858b051463b81ef0c1218346518ca50b8a0b123d7c27b0f5d20960f5823f047a15fc003800d042a3cfc14942c5842209ec02582c48ecf07ac3ca879d042a001c120475390ca1d9a385c00f006e31322d9c2eb05b309ec64a400b8482027c41e4009991a0024644800b004200440f782b90422162415040098132051463b81eb00121e5c3a7879f05da08f2004c0991ed2002c008814518e631dc0f5828d190207bc10a8f2f05ae00246238c8d192a03ec114827b19423294341860d04821e7c3d0874f0ea621043d886550e460cbc17382931e72) (ReplayFast.packedGroup 6 0x151477e483589ca3222418c3231dc520a62a78f7083fb16dc0fe48278a8a3e1a24ac5a709290d362d7834c83d707ac7a5481d83d63d4a0e1c54b0385157e2a2855e852707b4149421583d20852120c1eb048108f60f5823c847f07ac11f4349866e0d221a5c337069507ee0f381fa8403079c10044038a8e100a24ec4830939126624184988abb15142ae47278a921c9a0e3c54b038d06fe2a581be838b152c0e247258a921c92395c5490e5510262a38408880f151c20344018a8e1002202c5470809142640e85088fbf20743ef400f90a6003a3b0c8530ec1202643288088f1721943c5482390ca20d23f6c84d0fd91dc642687709003216c400480790b62162402c86710091fae43387ea8f8f21ac40347518f8e1d42410c7c7108920463e388308fb71f1c3ed436f90220dba3b6c8110ed91d8e40887628eef210c3bb480d90c62032407c863107d160e4138582901b20842c1480b9052160a404c8230b0514264078508900f202c2844805901a142225dc8050975200e40484ba9003200c25d47df900e12ea3eec80109750dbe3ee836e8ea31f7c1b7400f8ea2003a7d5c6fb03563eaa2abc5450aad40360b881c18a9607022acc5450ab13cbe275853d1e5d402e0ba81d48e5315243944ecd8a963b321aac53f06a920962a888249ed715347b54f858e8e3e123c6c5530f193b060fa8ec09f0715447c1457583d615d2792c5c91e493cf60fa8f3c9ddb15447764ef98a9e3be2108c1ef04210d7619d835c86c70cec1b146c7891a1b1a0a8c48f02a115c62a685708adf15342b7456d8a9a15b22b5c54d0ad512be24484ae8957122425543c5867e0f121afc33b06bd40260538ebc86c30cec1b0441d8a9e10722b9c54d0ae50df619e837c84a707cc129441f8a9e107a20dc54f083510862a784208847153c211473f8aa21cfa39bc5510e6d1cee2a8873a98df002463742a383ea0a8a152c1f505490a860fa82a0853b07d414e429f83ea0a7a75fc1f51d7d07662a981d883a7154c0e941d58aa607520ebc55303ad1ce62a887388e7b154439e4f6589de3d927a7c6e51e9d3bae2778eea9dbb154c76e500782e606620edc55303b540160df85050805400e1de83f4a0031c541fc435589121b6c1aa48258dce2092330c6db0daa1982317c62f1f3131362a98c4c9ecb153429c84630ad91f5e7b287d69edf15347b747e386d23bec1c887e30fd520f62a8870910791fee3fd838e9fff05d476a455b8a8a156a7fec4d507653fee1de853908a20fc23cec54d03be1e723d7c7af06653fe638086ff0b451f9642d87e49feb18dc7fa4ff78e821bf45ad4fc18a763f027c2c53b1f093fd631785a29fe70c2c4d44ff18e821bf46504fb98dfa0cb47dc4fef8a9a14ec3a3856e9fdb1bcc42a8c7390d615246394f818a9a3e02650c55119411ec642987b09fd71f143794fe98df6152419087269fcf12cc7704fe583ba05d42a980f5027e074c03f808b035a0ed27c2c54d03c23e127f1c5510cca1cdc26980f91ee1327e27286fb0646327a7a4c55306e2116c7a44fe18c421c72378c5f10de13dfe2768f7e9fbf02e41e84fdd8aa6144c19681d49fb71fbc3f0449b8906126a7ecc5530a7613c40ef856e9faf0ee41e84fa38a963e8a7eac6111f310e4e1b483929fa71fbc3b74fa98a6a3ea234ac6951fa3216442d88489f9f078c78b477d8efa21ac42a86f29f9b0d0c1c74757801e20443ab4fc98e063f227bfc6df1efd3f2e1868aae895b122429f84ac9f930ca47dc4ec78a960c947634fc78906054c24e4fc589aa06627dbcd5f030e390a3eac6f30ca63edc42e47738faa1dca3f7c86b0fdd3f0e2ee86769f831d1c7c84f558a9a077c7aa4fb98aa23ee27dfc48309c20564368853309393cbe2448f2e9f7b02ec21681208eeb12243ba4fbb809a033a7dcc7410cce1cea7dbc693109721344254f978a8218ec38b44a98a8a3e5a1aac35509513ed636e871e9f671f241994f7f891214fc7bf4fb18a821c727d7c30d15613e5e7cb8f869f5b18ec2a0871e9f570c8c770c5491dc11b867cf86ee85a31b2438d416b82c60b4436c86e10b45058e0b5816300553ea605d81ba9f4f0ef42934fa589ca3b2436887d89dc33b840e04fa383821ee63dc83329e7313b479c4f0981b63c227d0c0931e093e7e78088569f3b1b4437747c190ce1f023dbc86b0f6d19b63368f989f372d7442a47ff90d61ffc25d4f998dca1b9c2d14f97988e0cca7cac507110512b627684ac9f271b243774f918a9a11bc277856a8fa71f543e94f8f90e21fd642687f49f1b02ec1e84f8b8dbe3e2629f871a9f0f1394297855a9913151437d832119113e1623a85709dcb3b947a6414785b60b840a382929dab154c1958ed49f071d0c7c0c53b0add3dfe0b484ac9efb139c7bdc5f50de5155e27184470aad3de607b8ef69eef12342934f759d8600aa7b9c6ff0e353dc623084209edf14e4234856a9edb144c292871e8e9712243a547878faa1e1a7b5c53908d615b27b4c78105ba1eee42d87ba9ecf14ec381871a90d30a2c180481b8f921f44435881d0efa206c0e084fb0ab51ebe3d788689ec7154c1938ed49ebf154c7aac3270f393d4638387050b453d3e24687050d8d3d362a8870906561cfa7a4c0f708393ce6244853d09593cc624484ac9e5f0d3c2544f2382e22102784c0b9026d))) (q (q (ReplayFast.packedGroup 6 0x254e4a9918712aa11044a75187888e10ec4b1495392ee254c2188968a30b1dcc40f518388a215aa794c53f0db63ca476f47c58f8a1bca8c0cec3228e033a8bfc04902d945f629b84e90add45ee2ef86e8a2f313942ad44598c0611628bbc52d0ab145d629684410ab145ce026916ea2e30444691516f814a03428b6c6c91e5d45ae3818526a2d309ac119501fa03e17da8b3c1f103de08ca8b2c04f00a612aa86ec17109ca0c9486e886ba17e156a330c71d0cc21c6a16fc4e5088e21ac7bd41ed83d207b416f516390961a426dacdb5102945863c187f50f02152c0708369100213f4201515f8cea3bb2827c77f017614d4827515d8a0610028adc8071ef9456676b871ca2af090c12f5155864a42cc763515388e6180c1d94f9b8dde3e6c39251518cce1cf439d84c30dce14442558f310b8e3d428a7c6fd0a4d05ee26a817b083a45361e1802a8eeb13ac3ba46138c260f128a5c4eb076545262f886f2a28f012402684aa960317d475b46618dfa18bc33043b588c22c020ebd12903b2075c0bd83b4a28b3e6439e514381d603c4015466d8e7219b439d5141812a04fa89fc5f710221e4a378c6c90de144f629083f0a0e704fc09b83e308e641ca89dc1b103ad44e62898ef4a26f131426a83b0a26b09b4119513386f203cc20e5131812a0eb2897c5ad19ba183c10a512d8b2e1b8a895c27303b5438602590e0a25306b40bc81d4a24f084c170512588e60502405c1ad1015448e1218262a243150488fc6470e39447602080d0a2370ee420251198c7a1c7288bd0830f013b4e18f8ed31e45445612182fca22721d439451118a421cea887c6530e5144360d982a0a2171b14150500582f6401242dc43d07720da442d510982b214cc368904789c2411a6b1c2a91ac5441e3648f66a20b03d40ec508fa11e1bca881c4ef08e20eca880c6670d5543fe31e8718a1fb14ec2b846e18dc2126218fc171063d3b4e3c287bc863f0c7c7694d218222348287dcf3b0ed143e631e8266a1ef164437142118b92084287ac63d04bd43ce0288f5ca1e313e42ad50ef8e5230dc2ac449d8a621272876c5e10bbe1362875c41d04f6106a870d0e10e3a1c6437f85c90dc536d63f583d08b7316ec2dc4d779aee36d2863d0c70ab135de1568d76a1c3171412d82109b6b43846da50e989c21b442989046a1cf0d0c24d50e58dde1f163e28558a1c7027c11e50e1855236026bbc2b31aed437e22e8570a1bb13ec27c8ee0a1b7090c12e50d984860c1286bc24b0b4543561908ed2a1a70e2c6ea50d1995630f408b8d1688b30dc422c83b2a19f11342ae50cd8dba1c62865c7590c4d40ee7e0853b08d218ec81d8b5aa19302ec1a18d0a9dcf18ec77350c798e6204a862c5410c760fc241fc443017620fa809c4df2025430e057802a8b7316e438c50c1820a108a85fd02b102542f619f8526a17742b42ad50b98cce3bb285bc52b0ab142d6332841aa1670bfc39450b189ae076a857cec9215b0c7c0d588131e5a4032855c7bd0f761e14854c86f1f29429e2fe86010b45429610b822e8cdf03840df466b8cde19ac2d150a38b860d82850c02b01fb06bc07e81d2a13f17d427383b906d2194c2009097a12e1fca763c1a51d8d42760d281c0a13705c47d5509981c24082808c5311df6404424c4f9f89323e7c3755097900e1bca84ac2e5033d424e0d780fb03a542463fb87870385423e3ef885e9fc320141e886f51fc142361bc81031e25422e7de867f07a142263c38860a10f217c762855aa10b18ec31b8360a107201c37750818e121cfa83fc6fd0e3d41f61b8841aa0f702140bb8198a0f3140c1e850779d8a1572317c6370c5d41d626184d7033141ce026835ea0e3135c0cd506f8a460fd2836c0e1038541ae1b48864a0d314ac26e843b0686403a833c0f3005541960ed906381f60404015501588a60ef480a4ee788a63b9a414c6691051418610b8070a0bf02440cb505d86863a6a82dc2e5198d41662e58f5ca0af1fd440c505582ea067a829c42910c941461b8847ca09f1dec0dd504d89a6108a825c5210e3d41263fa88710e51411e370849ca08b01341b0504388023e3c3924ca98dfa32a2820c32d207f1c2439c503d8fea1e0a7e3c6c91f8d047e06d811ea07714841fa903987e201341b1503787e23eee0528fbaa06b0efc2d150338c621c7a818c401205f140c392502d8a0e1c9a127c24f060540ae7968b5d1f2b3e54763484d89d22132411c823105d40a62f886ac85f70bec29350198362076a40dc7810fe6206a441c3252032220a813c6210d21186637d87268833186420c83c4a04b0dc420e502387820fca810c3690805407e404882ea03b011c1af501b877e149a80cc8730f0a0712800cf2f069e400280bc0f9027d4056334841e9e073c0c24c50138686126c1e590118fda1ff2807c49b1e0220542ac47fb8a620d0c3fd849a8a131424439500582f200aa7c3c52308453dc62e383609ea70ef420d4f4b8772100a785c5050805202e0bc81508eaf1d5c405436f86de202a77ec5bd06c13b8e02985cb0421322637e873890d71f142af48678dfa1cda330c6610e6d21961dc8400870b0e14379486381720f321ecc3d90a4d216e329840090b3010c02384aa90a7019c26c484d8a6e15aa422c3cb08021fbc3f4481b8a8e40122a2c5451035210e2a98f0a907f) (ReplayFast.packedGroup 6 0x2845c140a3977e07fc5e482770146302c3d382eb1e820b62016c5ad03f61e247a0802d16a6048c5a681ff05b22d44175827716ad048e198827b16ad00b62d681fb0f161ea42a785530146048c01680a1814a0282091c54f0a9a0fa434d813108f900b62d681fb0f161ea401682890d1a2f5c5c081ff178d028e308854f0aa209e42f486770cf21a6c0168288813302641368b6c8133175410a805d04e62daa01ec03d1645001633c854f0aa2186c136867704e6173c2ee80050d122e148e28bca800b2f248e28b8280072edc5918b6f0006001401ec243066215442a9832f17562d5c0c88bfe805b00b408a8b7903222df2016cbaf03223002002c259054e2d8c002802d0512044408e8b81066209bc604402d8d0a19fc60a4005854e00cc16287930eb21e443b1865704b22d8c002837f102200b401e8109024e0a2403b867f00b22e1201ec2a700660b143c987590a9e153423e8679007a16c41b2403d98321aa4612402d878e032c1f180330a9a154c0f28bb1175a16c41a440058a9e15342a98005078e032c23f867903ca2ec430381f8800b153c2a68479014611da001c2a7176e2c8c5b78b630406097c00287890f223d647a0880f0cae1d8c001802d0b6e00fc01e809905e60e2417883e902450bc65eb860d0aea0bc41208b811812001c5dc8275178d0bce2a7855306920f1c09182f30212044408e8b81014a041c02b806b17722f1a179c28900ee1a140038bd70c1a0902091c54f0a9a11dc17980a38cf20424144409980e6153c266854d097e0dfc1d683b107d21a9423e81090266049c03b805916f100f6016803f0b6e18845b1809906fe204401e409982460d241a5868501460fa406580988697048c2a7854d051204241798099086611245a2863f16710bce2a7854d07d211e204cc54f0aa60262091c54f0a9a154c1e380a30512042423c812301332f5c5af860d0aea09045c08099236d048e2a7854d088610b421f8b328147153c2a685530cf21a1423b8bd716be18342ba824117020264050c123236d00f6016837f06960d2424185310a8600f43068575047e090405180a10aee1a141e887e905e61f1a2bbc543099a12fc14485a5084a15dc1d545a587a21fa43f787c70df6196432a85d7080515de2a7854d088610b43018b44807b2d4c5ec822d17a100b62bb860d17a9000e00282a7009a0fbc2e1836106fe16944088002800b0a9c162800503f5000e2e1804d07de0d8401e860d1ec20a9c3c4878f1e821ddc1208003005a05a45a745a5854e0dfc408803d0c1a00cc2d28721058900f65ec87b1007920462d686830ba244fc0fd45a586fe0a9c01982c50f221e4c3b188110b4a16b434185d10bed16962d28bd90f630e7c5eb8685023a0a222d2c37f009a090404c800700ee15e608480d08aef2f542ba824105e22dfc0038c07177209d45e2402d809a0fbc7b08361092200b401ecb53074a2f62016c23f04820034185815c800b16d42d685b70af215dc2d282a7005a000c0028033007a2ddc12087a10f622d9c5c88c1305862fec176829296cf0fbc1b08b4f039e307c8ce8b66969f2d3c1d28b9496c7079c3d587a71e763d040fe82c503f6000c019803d0b4a15dc2d685b50b622d8c12c824116ef2f545c68bdd07de129c8794b6396c630625b7c20321f215442a6874916ed2c8e5918bb704060a9c5b78be51742097c5e78b8f0f123d647a08be117ea09dc13d8bc303fe2dea5f0c60d0aea09045bd800704ea2ee45e14ba196462f945b78bb7054e09645f885b103f61e247ac826f04d209c45bd8bc317ea2e5e02e8bb89647146428b83111de62e5c5db85170a162dbc12c8b2317862f8c16b8be116ab0af438f4b2384b22fc4136826b17ea2dec18982a70b6207ec3c987590f221d8c2a8855316460c6c5404b238aa22e845aa8b2301c20c944ea4b238a9e15441928b2296ab181c2d8854f0a9a0424097813316aa2fac019805900ee19f41fe862708762c825cbcbb704060a9c5b7825f179e0bac5c787891eb23d041788bf5047e08f42bd8007013e08545bd827917852e3e0f384cd099e134425f81fd058a050c5f3803d17ee0fbc0e78b8e96c72d8c5cb8c231822129c8d351c580ba08525dfc5dd0a9e154430886970ced2ef63cc82149773176410a4bb784062edc5dc8bbc8c6b18d42d14bbd84062ef42a8854d177e470e31e8748a38302940834bb98c42097a5dbc2030aa2154c5db824306620cbc5dc51bf80ba46f62ea8214a377069429781baa16f137485b51b98a9a154c0f251b780c6041a2b7c4f10add0b8e0b8832521560b8a8dac03919b935868da8d61056237f28dac2ab0552354a8d9c4f103c63daa8d8c369085e100a8d7c435080946b64af895d005546ae26b873704ee1ce28d4c6bf054145be020812322dd469e1d285bd008e0d8a8d2c14b015a00aa8d1c4e30abd0fae2d383ea8e4b1c9443888730fea3b1420084b10ab1216e329904910b54686276808b02ce06628cfc4e3088e431a8cec0470b7a0e941b046158c2a171412b8648a33737a46d486891bc5466646785f5116d458e272855f22c620628cbc53f0a823d728cac37f0c09464626984c32321464e2e185c70e3146461d883ab026a11f28c7c01301a1463616a82a5829a0a928c5c4e5088243928c4c20b0dba0b3a8c3c01d003e3e62714c2ed1c51)) (q (ReplayFast.packedGroup 6 0xc0a60bc44322ed161e2c3912c982b054c5bf4c1390b20662608c84b0f9d303e18d831315012146277845710a11ee63dc81c4981b420c3e64c0b863a30042598f1c8d2b1a543794c0997fe3672603c1ab062a3e8a602cda70ad23962601c4f920f1300618e83331f461f242838c728f5f0c5c3d78fe897ff38e42b48e4297fb3cb45ae902d03852fee3a18c8897ef0ee41b48ba097df2fbc60b868318412fd619e848b09b12f965f2842914552fc62a884890a7e1bf47614beb8182031c0154be789da05848034be5884e10ec5204be1852a2f825f1c4c309ae3b2a5f0c17302a12f76261907097b705dc0384bd981e22f5e1ba906097ab118480b4bd395f2194c57a4bd189823f125e7c37500e12f362de8f5c979713cc04b8198979313847ce4bc7890614c44024bc59182230c015407d8eaa160a03dc07b000201f2311c43d0c460d141e54bc38ca61ca47c7911a97830b9482f4bbf81fe3be25dbc177010e0662370c4e70a620d0c36886e09763025c1728196975f0c9c89d4bad9f02130c6544ba581f2116c8124ba18df62e5632990428e731bf439c866d09863ca25c8c4ef08ae15b25c7c4c10ad92e3607c867508412e1e2399140970b15245ae87ff170713fc3934b8188be15b426084c5083a148c0e94b7f8a62439a5bec74720752dee2718f7a910705c444147fb89be1fea3a8c3390ea114662e3851883fb14e48c141e783ce07f21a6c03b06992de626e852b201d15de274857686ab13ac1aa4b778e063e2a5b9c2971e9d2dc6329915d0e552dbe210841f06f245322c0c4890b011066217836908010e6e29380b10831019e033839b06f921161dc884496db06c42a987030a82149a5b5c1b103a52d9e1dc91b096cb36dc1988d9c96c703e42114b6189d214dc76f4b5f867e0cf422f80f908392d5e19d833d09de11c48984b5588ce1ea20bfc17f09b12d3604b8b4c96a73a9472b867f1d4d2d46292871c969f14b48c54b4d86760cf427983b0968b1c0c38e4b3989e60cec19e86031d9d2cce191906c901f114c4074b2389da12aa4b6c96d085210ec4a8496d92b610bc4a7480f86760cfc86247b18a5a10a41dc8db5216d1ea619d833d012613cc1d64617840608e22ebc96512b20d0c4ba43c384060b3a076c0ed078610722bbc5370955150e05d8a588a33129c1b143fd8bba185c2d1436589e23e0a171c8131e5a05c40df42d7809a170c7b0408181024292152c6630cbe168a001c2e5174a0b943d48c05054a46e409781331802000c601836504ee08da069c1f503e60c12001c2e50f52000c0698269164608da069c7b10c96109400186ad05ae0a9428c8517060a07d414b80d3004a029414082191fe9034e16b85170a320c1414a828b03ea0b9415280d3237204bc09282390bae150a069c54f0aa6007c0698125020d034e325854f0aa2154c5be828107fa084c4b682e311e5000e21287b105ca301416b82a50006153c28c85170a2a15442a685530a161a8c2ff85fb0e3e1b5c59983050aee07d42d18025002e0cec1f880d3024a203a599c2e5180a145c28587b10d461c7c36b85fb0bfe1ea416b854f0aa215342a981f304a209bc2d1880f96fa0ff44b4896d21ba23ca3d8c2e501463012313c1e91e41175e26684d120c10b5e2a98551065e0b5a2a1c04b00550b5e17287a8858304bc0f242a585ca2e9415282e505822df42a182d717fe146428b8627057e175a313c54304ea08ba152c2e50549175e2a88553065e09bc18242c185ca0b0460242cb8ec21e82160c5d70f52036c16091b9012246e42a8854d05950b5e26884bf03390b2e09d86a70e910b063d880a323720b04354822b02750b0605191b90aa213442a984bf0c4e0b04165832f101e0b5a3d8c0a323721ec4591c0912371203e28b851904e20c123d8c13b0d5208e23d4c2a517fd1c8603b86598ec61e42313c5170a161c7a2ebc2e51749169628c85171de515ee062802a8aef145c28a865f0c3d15d601c809b013208022a1c12923710d9634e80a28697091c12f42f38e36470c38f42f18eb2189215cc2b906010b66303862685af1ab409a819c8247080c12e402d86fe11da001c0030172080c12e802d0486048a016c203000602e42a8855304ba090c1978203000602e40168c0e854b0cc45f141ff83ea085c152859d005507e610c823082470c6c2a8855306260c645404099a1f602f201ec5190a2e15442a990d9065d00b62a8854d21f21d22002c05b1771000e5db8203054e2c8c001802d00660b143c4878b1eb23d043d4803d000a099c5b98bbf01322dc2002c203176e2c8c001802d054e00cc16287891eb23d043c587a9007a096400240a38aa215343a440058aa2153405182890cf200143a48c268147145c2858111023a028c139826b04de2f3460682d717fa2d5460140a38aa215345c38b8117121a843a4403d80e6079c12f803d0246028c5df8232814715442a98bcd00b608542bd80a3047d048e091827904ea0cc460641238aa2154c0fc8123170d07e62a785510c2217a433b86790d360a24088811d170100f65ed8bbf17b23c845e0827706622f4a016c00316462edc10182a7007a097c12e802d17b62d940508b8703fe2f342a88553044a30742d681fb0f123d04091c2d901470b9c175832f181902862a78553014100b62a78553177e00b45ec8b610146) (ReplayFast.packedGroup 6 0x22ac0a28300958b0b941948b648c2b0eec1488fc90c290156279816700a918560498109065248c429f84e50e060c648f991f11b3e1b241458f2f0e3e0bf430a881087770eec517817106323b64186878115ee2b1440387bb1efe0b7479b828b11931bbc3648f3e918b0c3457d480596ba3b1487843bb8776489486e8a3287770a441499231244a283211ac2e504690dbe0bb8bd885df04dc0a080db084a100a148d2272176431418583150356024c2a588c5119205c47918ed30efe1e0450a8abb100e1eec7bf91fb05ba0b845238a3905de0a4424184e10a62201440086ef07760ee42ed806106dd47fe1848a14a18b288c27980930a9605c476c8abb061a1e04576880723f63dfc592848309c2200437983670be20ecc1d882e5218942ee85d9226a2db201c8a450bba3fe48dc18484e5217614ac297852d1426283c8b691f2a46f024c7bf9237061648e47918f2d102647ec7648a02a47342bc51b523789ca14b42ad88131e5a21040b782e51f4147fe9188093246e3dfc91c923d10263cb491d8467063205c48ff523d904e3b24510523ba44a287291cd237178248dc7bf84e50a5a156c4098f2d24722054780815309360d0440b880701260b947d09149226d48e676c8a20a46f48945055227a44e48d691a830b0612283291acae5061a286a919c315063a2c52913cf7f244e48cc18590af145948ce5888a1b24463b22913d227162515c629d874708ea15c26e4c6df0e9535e61948f8309862fea408cdb71af2316401982c50f221d8c03b805b00b2361c68e822304f2371c4088dc8a0531ca4379864b20511ec605c87b0a463139418c91f3055a47c2917cdcb066236b2916c1f503e60bf28fdc46723f548ae50692298612286a913c30b145d4896413922390263cb476c482981f220a278cc38f1e323df2910c63f04cd0e461b484270721487e5f3802aa43b1fdc3c381bea437080c8ab521997d6097290bd143026d1d9e0368766a42b1a9c6dd521380c600aa908c4e10bb2200437780610d9e483e79a8bb8a41b0b945b250f1a1e21c9a5f0c1b317c1482e0478165032d482618c81711f45481e2358794a40b0b741459200849f093c0154f3f85ca0f0a427c6d3109e17da149c2e506521e7a0d4c1a900ba17541498f3f0429480e1949138a4030ca488a4b3383562cca8ffc1c501b604fa332cec307890d5e8a380d080ab0d5c42c914722ca01522b2c5650cca117428785110836134c39b506b884e41aa8fec0cb07f147ee0658140a3f3152c5778ae515d217d427391e4971f14e42288b8f1ea547de228856ca3eb13c42b651f182e20b743de8ec50f0a47c28f9c6ef10aa217c7968ec523e33b3427d855aa1cb139487251e582e24792207c40f09b147be1948ef2a3db11cc3594c0387d6300a88bd1171db147ae2148f4aa3d30ab437751e786d247528f1c31d23c547961b4908e9f3f14c41a185f51f3d41b6172906ca25b0b9430b458182ee16023fec7fd0966301a3fec31518191fb63fc87fd16ba1fb489687269a6f33dc643810b1a6d478e60084b3181947860b88c00a3bf2d247bf8b0aa3ab03841dc91d49f3f139c7cf43859002201c1c251dd8dba1b5c2d151db8e8e11744264825904a18128ecc7990ed13f3621e8fcca12313bc22b856aa107038484890989fbf097c12e86211fbd3eae7f48fab10de12cc84151d5838a40f48ea4c198e123064181861d8c3a0f128ebc42d1df51ee618c817101b61ee28eac42d0805426621f83b9213130366068332a1730ca485c474b89d21d2a8e9c4ef06e2115c1d642b7867a0ada88cc74722311d463a8879aa1cf14c48738f0110ae3df28b8cff922e147463a390fea39f054c364906ca39b1d4c3af51cb8cd21ab286fc0db0c963bc22b2c7450cca117486f85650ad512d625a8804a393117c3ca51c78c7a3ba25e3c3b9178d1d3e313805b0e9d308637e874118423fc28e2c6dd0dae328a8e1c6db1e61463636d86430e3d462e36d86370e3d3bbe22d8eeea3071bf43a091188a131bec2848fe8a2e31c7438d86d51dad3f463768fd10d1d1f1e1dc87ef0f8e12d4432515d8562381a613c1ef184d45362c9859d0dd22fd289fc58b0b26181289dd0ed0c0944c62c6859503e207bc3028230a25b140c1e6512584d208c287dc2130be2025c11b50f38126449286ccb5d0e5143161d0839f047241660299058a153464c1ae42f58df60c8c7f6423b851608ec17a5079a1560c9416e507184120b52836c20305a9417e8c682cea0a305341515043820601c281dc4e90e963dc42bb502d8cfe3a0a2c0c3750b0119060f781f304b90f5611c90a70c810f3e1e784f707a939c61558e70a04b0aac7184641847208bc2f18640a02f080c1334efd873e3bf2807c14d05760a82744c14d06013a0671e8e890d0a3a02206c40d0a4d401e63391711b593f1610b82329f3b03842014e859c7a3a143418e889ec337b46d686831bcd3cee2e085c3095d3cde27084e716693ca61ba83b2893b1b2424e445989d611621b7c6cf06dd3c8621491769e07090c556407d85ba0b8414985db00f93b3e3c090a89d4b0de42114db58dfa1c72654c5d11e6d3226121827e98e7040c0154c1d89ca14b43688c1c984f07cc12f4c25841a099a611c3230c313086317871c983f0ec482883ae983b10ec1a18f030ab130662a887091e3e)))) (q (q (q (ReplayFast.packedGroup 6 0x13ac7a343ff83ea07bc16682cf02a612721dacf5d1f6a0e162e18f5c81db1d0437e8fe280f701ec076879f070a03b40d2807b09ce152c18683ff076a14ec27885710ada2c3422f817106323b645818ee10f0e0da427f8802876b0ed458490dd16190ed60d284e70a96489457b8319155a05c476c8ecf0c7a3b843c3880709fe21d4401902906d20ed21ffc30d01220d941ff922516110ffe37e830d09ce1d045ad83ff155a3b6431e87810e32201c7c943ff9b5a0cc463384e706fe04241ff871703720e2c66b8dd523264112027c14d009e05b21c2c09101da01ec172838489370d0c4b043ff834a209c40988151e5a1dec0e18f0923750e16273854b02e23b6462b8ba3070a1e021b5c30d16190c7e7ac821485eb18f490d428f8b6207ea0f6c30d06162bb2076c07b09ce0ffc24d80ed063e176c17a853b236613c42b68319084a117c0b88f7d10aa1edc16e828f03da28f451a8369170907b60b88f7d10aa1edc17081ed10ba1f9c42b87eb16ba17d427386151fda2e1439484f90a061be419c836d06d6188c90746158bea139c2a588d50c2a291428084ff09ea13f43e383930c4619342ec8f3500090bd62fa84e7149e0bd418e8f7d10aa1edc5ae8729140a192c3298a4101f2090c140821302e20b822edc07b07fe126c18f80ed0c5214ec8d984f10ada0c6422f85db1432283c42d8a108bb714ec278807b07fe126c07683192366153418f809109ce0dfc0de8f7f05ca2f04905815f033e054c26581771b6e0cbc38185db22622f1401590e7117518a624d8a1505ca126c03d83ff01da2f8218fc0ed09ce152c5268a510a7646cc278831d147615b422f817114860da45c2862910aa1fe416e86ef063e0ab450b431f9efe2f0460a8a4881db0d9452680ed142a05c418c8f7d10aa1edc18f82dd14460a2c9008a0481db17d41b288c71196139c2a58f7f05ca2f04905815f148e054c2418171211e439c1b383691472290422a83bd01da419c20e449ba46201ec16f809107fe01ec2738a171efe0b945e08a4918ae054c764852b102a205c780880709360e2c379451980a214624abcf7d118b201c76747df944a0c2450b47bd888e157a148c6c90a820a42314c7bd0f761f7c4378b8287ff15c403d84e707fe18a44628fc9149e28540b88ecf20f2201c8f448c58c5202442b8807b09ce152c1728dc3174605c43a08a4f1d9e2f544008369148118a61ff807b1f9218a46c348398dde201642a880510bd18a61738091054e3dfc172920d1b86315c31482371b7a09d41c590731b711c5e6e18de70452088c6c18d8f0066016c03a875f0f16050c8f943ff8ae20ffc38b91ff14451c5e1ff8d87012201ec1bf86fd0e82319c7f88be3107237540288519210a3e5c38b853f06bd20e6273838907163fac8d143ff837a0b946e1874107fe0cbc6db46298cf21aa434e86a31b7637046df843b0c0e18a4187875b10712046410879a8f3f3b648448f7c8ea312ac7b88f308c2b139c2a591e514890bd652782f5144514267f686f309f2421a1ffc315063a289a1ddc30d15dd0a4631d8ee880f70a4429d84f106ca15c478b856d08be0eec03d88c5063a3b64186878717a6444a03dc29109e20d942b8853b1e2e15b422f809107760ffc38182e7034a15341728bc124162b140cf815302de132c0bb8509063a0704770877f0f0e13e437c877b10ea06ec39480b9021236dc62b807b0eba04dc7ac8f4104de09d4002823f1c3914264ac8957028a00ac2938ec31f410ffe0de9233065e2e9c1ff82e50f3d0ffe185830d23f10eee14884f1012214ec2b6845f084a3c5c2b8836523660eec38188b7116a28cc5188a2914560c645e1865302e2036c394886f10e21eec3fa813713fa0b8416e8865018e090c109828b06ce0c145ed81448777152c1dd8a1b146628a45158a2d03560ee429884830a110eee7bf922a8523152c14887030776024c279861510220c6457d83ff034a2bdc3a881711db23b3c9048ee1061a1e1c40384ff160a21d427087290de62004341836722a642ea3a8cb970ea2024c244853f17ce01545c38749176a0dbc2ed802a972f0c344924751861a249a2edc0eb1d8604da1ffc3bb0c2a204457d83190a96293c50a81711d96291c24184e11792215479687b716ba1ffc17087270e5201842ed8507038e0ffc3a88b969d97024c29f8be700aa3b2a5c3c4f301262e1c8799153014a0ada765c8c71196024c1b7802b01d604dc5f58a0497c31d246e14af7861a2c2a562c15f17c1204630a83bb05223b2c56281a501260424194836f063248241868925124e2ab44088af71de942ee1868b089f4302c409b436f81260dba765c61505220c640b88329140a3bd412181a305fa3a26766828b1ed118561dd8615244a2bec6c3d0dd2462286257dc09309e60b947d08dc309aa454c3a44615a44a185257bc2050289185614883bb0c2a2b1427284f301262bdc7d0819709aa05cc0b68051226e0eb42f884251fd6157a57bc29107761854562809309ca0ca457b8afb0092050409b842501b6157c4098f2d17a305c418c81c495f70a441dd832909ca13cc04981090a962f8c7658bd1210205bc57d8319174e31646c3807b00b61d747ac82150c4e176c8474afb844609e41d8804d026d2bde3818af702da052c7444af789ca13cc3818bb7063247c4918828b1152) (ReplayFast.packedGroup 6 0x2eba898cb8704f63bda895c3e322e53cee0ba8f3aa19b0afc7604d6b8b5635aa7cbc1b10e120cac1814e2b87723e5c2014d3f9a7e34ec1c58c4898ef38ac1c58c76986b00d461a50b18a7a0d3c1f85089865a041439f85210a4a108c26a81da8e731d0c39c504585ca025c7824fe7a0c609bc8944fd5847208dc1048217049d1f5623e8f2f08fd12a621c87d485a30c6c19987c916ba2d6437a8f9d0e521f3c3b887cd100e12a452f853b1faa29843a38fc114ae139c16886ee9fab297c3258f7d0ca6295c52d8ef1170e036c07c8a591db6264a7cec1a524113e3e05380d09e7f07d40f9830689fb0da427e4e9b891a0a8a546ca83151a2a3c54884e70bea0da42a38483211d38560ba81d289fb151c0b886ef10aa1fbc3ff84fd1f3937f67f581c68e6b1cd41404d65998a042c62a46658cca149a3e3c1f103e60a02206c1730f8d07460e8840c9aa7112c2fa8e5697f702ec65c49e1835e074a4efcd53056a45724eec2b31bf9276e1568e068c6f18dc86649cf83ba3ffa4d8c5410c8e3ba24cfc195030613624c5c98b1c2a16bc707498b8b6e16c474d489782ea077c5b548958a7247da42cc85913162774413889713c2262c4098f2d16ba40ac7f48b59133e273c37a83271129225e37e889710b22774272855b10263cb44eb899f065a262c44ac30b139e22544d849d79d9a06940d449c183623f9a44bc85913ba14bc4c5489584860c0c76c81b1133d21664c5830b139e21644f08897112a0ca4817853b0e861c0c38e85c117f63f54776485990b2277c6b2899f063a3e3c4eb89c10be23cfc19987c91f6a21444ed4f3f93820c74341872910e61e140b8909d131527064d88171205641e442a828b0dda1b241568f3f13813e3e42c89df1aca267c3cf898a8fef152c3f987f710021e1c7c74fdd9fba15ba80dd01b0b4535964c5904503623592822c9b1131635947f3c3271de93cee0ef84f120ce42240ea4e01a0e6204a6cac177010e3c12611cfe71846204a6c3d0b10e7d2df6234863b0e8e14ec38e871916fa14846c34859931621646b2c30b139d216629d8703223226c23a8c8590ea12eae06280cd005512be79d84af1e620fbc275904497532eac5d484d89aaf0ba41768d949aa3354415882b3055235926a8cd5105560ad47004d519aa20ab46ab47a3821e3312169c6bb0d860b4a32cc0350cb201da3b6c76d0f451e963cd87a5042a001c12041c582e20712889c4ef0ad543ce0f1856ea1e313cc15b802b010e0eb2811c1ad03a52e0622f8b8081df05dc0ee80ef03a5380e04984f30a7a0d3c3ba846700aa0eb40b082b70186408a6b3cd671ab20aac7014d6785620aa46b350d986e60ec2161c2c31d7d431634186891d751c5e2158716978710ac5e150bd829606da85ac52b0a5a14bc51b509f8a5a1f1232cc65903cd1f1627287c49e2f078478b508b9fa604868c28120a07f0cac0d8903f1dda135c8955089833e066c03180432349421e247848902d9304e27681671825421635f829e9dcb0164017810b00ed39be0d887091dc9381e73782a91c0d420683b8c371fd141de272855ea0e71fbc5ae8404a05f1bf429d87430e352e5e77b80db050e2e5a7e9c52d1f7b110c2ae4f979fa63ef2428c09710a110168178404970303dc5c081e10a1e144c20e84d503a51ade33486b69f1f14040e34409838a070c25c85050a0e10247c7872a837f0ee421680e10a6a02ec0d281bf1f2e1dfc3c187eb0ee2422a833c17503be07626b5c38b0691354e6b582b31aa54136297855a97fb0c745fe4fe783561bec7f3855ea0931fd425884069e1731cc4098f0a97af02245eb4bd9812a2f625d6c7431759303e18c8c0e970307845c04f3789ca3cda5bfc4df16fd2ede2798bb6a05310ac84f5027891246020ffc14d03fd3fae219916082f705e40bd47e3884e1f8a39ed04d0e793f8e1df861e98472d746114fb5863a3e9e32990d8972f048405c8b969f4305c47704f0b81c210dc785855f09f613dc25881c3207a3e727cbc0e1243a10127bac6751e0d3b2e8158eca9e6b11248d14f0b886e157463988129e1319cc2114f07865242025dfc377177d3b2e409855c996b32d408b8d329c3b123c24682a09b7b41dc4394d878b8e0fc2441c0e1110531ce3f78f2d01c230560e281c309723c2a402c4e510092ed61728bb4876b17943744383809a0ed20d4d231070606a230bc2e5012e185a5f1c31906652f5624590bc977b061411b484f889a157a3e1c48d0dc51df60438f068d6f03e42e9c4550a8b0ef420f44f58c8e1c7a1c1c4e502e20c642a283330706156c2af84fb0d1a1df4766438382e2204c40b8f2d0f6e201c79181c505c21bcc187805d0baa2ef43e141a989ca47cc18c91f10d6e05c42a581a90ab63b242af84fb09ea3b343c0880710021bcc1c185a90ba6213a0d4c31902e2204c40b8f2d0f6e201c7918ecd038a0b840d486f297a7085c5ed4bc18dea1c7a5dac0971e0d2e9e2a78fa697470d6425540ff81fe31ca5cbc3bd089e2e1c1fa864b204d2e1e1de844f20f92e0e194866c9607168c3868f7695f70ef422990b495db0dc44144a298d923ba24b0c64704c52196172920a90b72f041b481530ff51f1e26581771ee91c5e329904910c9093e0a2824e8c5305cc0af819885df02e417746158c8e032c80b45db812a47ea24ecf31095e)) (q (ReplayFast.packedGroup 6 0xc6c78e42e183fa0b840ef874312fe28240e187470636281c27385f5060e3fb444b86fb13f50c1e0e184e7050e17d42548fed0df63d7c0828ab685c33f640fec2af05c207f414383071f3a13c429d856b084a0a1c18c8f1b17c627f43e4845718e62802183c28702e21d0c9138c01141107f618c81710a9607f43a38743122a244c5038ae3034a3b648158ecf1f9626bc83c8ee10f0e21547bf86b909fe1be443a8adb24221ca20fec17109e20c1c7b781fd1dd6281c5638ad51db20c345578f7f15b6137c7f5430782120354278853b0ad60c1c5a1838108ba150c503438194020c3405d838115510c1e08480d509e214ec2b583071f82281c5678543861a02ec557838185ca3412183c319084a31cc3f480e1182a0fec08480d50a9611ec18389fd1582069429a80bb07722dd47f0430781c22f443c388750f061fd41fd831902e204241b490990806242c486850316b230848f342e187020abc183830d1006269c7bf88590a8626d418689a705ca3b643c087bb100e0c640b8879f09c226ac17090fb0de5150e18689a71efe216417284f11db21dfc7808fc10e8e3dbc4d589ad01aa2dfc0dc8d04860f078c4bf42d186521ce2157c38110060c1c1bf89930a76279427882d114c21d1c7b78a5901aa150c682818705ca32f452986e114ba1d2c81d86d50422004c1508ce5055e33f2168c993050e112c33c89e50a76139c2fa869505a2188453189b78e8636d24abc28706363e9c7d94307860e19e452b88031326279414382d114c61d0c775854301aa33da401c1e30703070c1c0857100f629847be885516ba1fbc2b88a61038614ec1b284f114c615b4818845f14b50e062788fef06ca070c1c08993136e255c4da438189e23fbc1b2838113ca0b445314381863205c42a5853b09e215b47f7836503860dfc2738f1b140e2b8c0d28ed91f9640ac83c8ee10f0e3fac7bf82e510aa0a2c27f880315aa1bcc8c4838108a20d746dc4f1b850e3df478d8be2a0b70c2c55f503186d210c432990309c57041480a4bc381b63b6a5d0c7471edd2b5e18489fa95a315a47224acb8a460fc2434c86905b92b0e1a091d68acb1d142b24ab582ea07747b149af82e242ac17041d588722e820e1c1c31eca13c456881d5156a2b5c29d8fef172215b421289af02e22b0c56a8ac9850e3002561c30d01aa2e845678aaf0176416a4d7c31d136a26bc76c865321652ad60ea8fc115ae25fc7b280d513fe0c7450384450812280422b8e2a83ab075429d8ad715923d944ff872309e215b42378ac3140d075656b81d5156a264c0d88ff2956b07547e08ad71eca2ad40ba82d0956b2ad41438a61208a06c4557830915792ad606a82d1036248f41858ab483ab3f047b28ad701aa46ec22b8bc3247602ec2a18acf159605d40e981d5050e194c86a523b85a233147af82871f5f0c2c55e42d194c20a1c1684bc3935a264c4da89af02ea074c0ea80db06222f0a568c1c315a22b5e29d8fce95a3070c5688f6509e214ec7f78f830ada282448c891714c63a747d74ad19eca2b5c1b28ad095af14ec56b4e2b999a368c05d8287140d2b5e2788b911f9e15b4212846f06ca28244db8ad715c606fe0708287037e12e471550d584f636a25d0c31d08112b267af89e4958727ec7b2853b172213c42b68679114e22945048a0113ca3fa418b871710de12e43dd90d51d3a27e225ac17501ea074a202cba1096a21b20e1c9fd03860c2c55941c383862b041b28ac924822b1c202921d14ae1e7444b8b810622036c5e18ac2880b2b04563923b13f9070e1b28ac924822b1c4fe84f10a7246cc2b689ab084a1144561830b15663d7c52b81a5063a038420281c2a48313c47f744098ca610140708408a47f04145d7523b878e26ac06a923aa47b02ec662523b81760a1c662501f8d9e1b2c80f42ef872201cc177466f9fd62004280866e84234594108523994c217d452b430794c23f0452b401d803a008c08387c6834306841834ee78a823b9a161c6bf05853af60528ebc9ad700d46b5465d8cba187a3f1c3430fc548de0c7818109b148ce0128029036e2f52918c1e321f9479e4db8ac915a2479c56b503fa07e3e5a850c4e71fd5198629f86fd0cc12d0e567845d15952d060b891d48fb70f8c77e476589da3b7a03cc7db0eca01e2307c60f00092c7602390a2952737841c58dd0947b1b1415149d9947a428454989d9244a2d024ecc53b13b22d0c3a3830b15a22c74915c63d168927668508a93243a2764913c2871f3948760f1807aa41f418c421520d90ca00aa850ca3d06162b444e08b1c9d3b05d443282e5208a067c0cd847b010a057c8504841994a0e2c74e44058f0e21d43c187f501c2194c20244b790da1dfc37d84b7108130563f8877f182944468888b7ea417079480cc175203147fe80284d885df0da41dc82ef1df537f60b883251bf9380670090b6a363139421791ff23621fbc3fa881310e2156427c8726a3ff139428184f7218d306e33f8689183547ee2a08647168944463fc87ef20d50bee17c82fa8e7b444439e51f98daa1c0c75f8300a3ef10cc81051d78a6a02ec8eb51f38a7e149a8f8cf2d213947a60ba81dd16d547960ba8327203146ee27891938a7615b28c2c08f0339460617e8303036646a28b0c64722450486090855c9fbb05d40ef8fdca2bb187c8ee513781ea) (ReplayFast.packedGroup 6 0x2a3447b849305dd080606788e90e0614ec100911911b9080606788e912320a9c15789010e0614ec43b800f06760cd42cc859311fe19dc329896912de441c7b38b770e3a3a2c75182c711ee188470c84e11fa200fc2db82011f3617cc3c486f70df220324b7c54d0b3a122c19e85930ad23a0c374899e92d325a447f49199232228a4b4c439086222045ab88ee855f033c47488a3001e1d0c278856b084a0abc7bf8918855f441c45187030a7623dc27085330dde411c38e88570c421fac0dc82af23f63f5c47849678a9a0cfc245853b22d5102621c8408926b22cc05d8934872701cc2f8839292a70c7478547258a5a0ee43924951a4162eba43cc901001e16642c9867710f223fa48cc30d11c922fe06591609157078c1b248198e12037419591388d1f13cc19d833d012e0eb22accc8b0556313a285c89b16ae25da129c2870665055e21b84351135033e0678b39019e003c12981570616233c21a833b067a13cc0498b55076222ec2f8909e82af033c1298b5702ad126e0ee817512d1094e067800f04a60c2c46588cf10fe10e414382e712ce235c18b8fa70ca6211c34984778be22d32129c0cf04a60c2c27288c3119e21fc275884f102e201c272833b0a7e3e4c76f4253801e14ac18588cf10fe10d4143855d103e1f4c1898332819f033c29f833b09da3dfc76f86c904a61394377885f1d8a209c234c3091155094e0678f7f117e0c2449340cf917e11a4067895308ee0cec129895512ee25cc4b18343183a24bc1728e7c84a722fc23480cf12a611dc79b913f12a20cec2fa8e9904a6142c24d91748a17005c0148025003e46b485b849b902e201c5bd4253893625ba067c50b12a222fc2348f37001e0c2c52c852b085e156440988191096296c06788cf16ba3fa4007842f0a820b9c19d833f0bea094c1fb80cb114d094e2cc80250c42191c34782530c9626ac48c40cf8a820cec00b833f004a11fc0674a5b917e003c52c842f1e6e15644098b5d1fd21504173833f091600a401283091156235c0db8003229d296645f88ca94af038469e4969865a441245fc969117d277675c8ea90ad2379245fc469117e0c2c46749b582ea453245fc8bf1fd221bc8ad895091e7038444e4469801e23cc4a8830b135a21fc23488bb12d2235c7f488710fea1d1c84c8fd9114526b623a8747246111a619d8017067e009423448f391e6254618588b691e70c2c0ab8951001e138c79088131e5a26b447988a3062a40324d6c4e31e42204c5ae8fe91f72235a4a8c951061622ea4a8c30b001e055c21782e72102235c2a885410dfa25424d5c32d01ea0a0a4b5c1e1240d25a617389678aa214ec37e87431fb248ca4adc20320bd033e1f983f10c8e033a366c6cd07d511a629c846907e20fcc31f80ce92a33ee491949399aae36ba491c9dd1c0d243e6de8fe891e706ac0d388a28e570c5c39548bf8616235a449d0d31bcd1cae37d86530e5521e63298d4a8a170c2c46141578616232a06fc70301b9003e007815712d5003e06f8967001e25a443c81e3112622fc278833b002e00943a38fc11ede25444ad80d12191055e007896910f222fc0ab88f303c6142a06fc8bf1efe037a43cc8bf02ae23cc007896909e23fbc4b5921d0a173e74143889282af055c007896902b313c40ba854d2299055e007896909e2055c0ef8f8282af003c4b488bf0676055c4b3857702d2037a0abc00f12d222fc4798ed90f02201c2a684e10a761d0c37e92331f263d9a06fc30d1245003e45f800f061624e2007c8bf0e06003c06e922511e503762a981b117a9003e45f8827102e201c40a8f0110263cb427285410a7e259c7df8923001e3b6447986ef092e0b9419d8017004a36e40dc81dd01a233fa007c8bf104e2054780853f12ce15542a0895b001e142c40b880710263cb42728b7f12a213cc5fa80dd1db223ca06ec33b0b3a164c3748fff0de617c47e49190801f25a4297817511e6069406e88930632003a06ec3c712d2037406f88131e5a3b3206fc55d12d1037621287a912d9003e0b788bf213a3cb440983c7002e009408480d1001e14d47de8968801f05bc48a8153017642743c18771067615dc4b3815502ae0564491800f19960d0c5d88950801f02ec43c83350616243c49c87030a7644644b584451db6037c06e8243001e1e848718ceb0ad233b248ac1a5209e4272489c51d0a2e1362485c51316a1225e29f8ede8ad714ec2b5465b87f6196a401cf0509e63ff23f0c3e301a1196e306865a8fbb0434615439186d20d0c1dc83911fb6100a25dc6fb0e4e30dc8bc42ef884e0da4241853106861f743ff84bb0fd61f843fa82ee8e73194c6f641e983d2176441542e194120b840e18a05226e27ec7f488731d8a21bc40380f5061227e47bf8a031efa42dc4fe84252281150e21a86531c010b861708a0708da22944538fe4860f074c2918f4885c3070c5028a0714120b8489b89fa85c327fc29684e50df60c8486384290876280457689fc838707f41708f85060e281c8d981e1060e150c0e18b81226e28042188a0113f628245fb89fe8a8707845d6430783c22eb47c28b8103c20c1c0e1905b06363ebc2738f7d0bea21547f687ef16ba1bec8188ab6860f078489b42e183fa0b840ef8f5f03be0c1a1c0c5f51fd90c1e0e18ff306163f6427387470e862af455f82870bea))) (q (q (ReplayFast.packedGroup 6 0x6ea4b3c74121fd25962fa844b0d2512ce520830b16410d262d784b30691258e33e86851b4d256e1cd81da92b314fc8e1495585ca461216cc67b05b10d262d7803b0691254e4a98115023a30f24a9cc550226345a4a7cda318ba045c66645ed80ea17b400249358a820fd23a7c02f0e9d24c62de8be90c09248e29e8ba6923314ec5c847078e0a1c1c6519144921b07c40f9827e91e723cc411490986e6267a479c1871aa123c62de85bb1dbd23be0ef856e91d3117c535489d891e3a6a44dc0910471224622883bd2072400a447c32720c922068ec91be90f71f5c01545f78b5a17542fb487980b2044403b448b8082122c24780a5242521de8f8881290772bfc57c843f1389208e4ed892290331d64315460d86fe428a120c60d04811ece306809d048300143d98240901f169c2e88495104617da406c70917051fce1958e6e862b0c54611450989ca142232ec7070cb91f5e0428bd280e701cc61a47d1824e44aa30ecb5f001d02d605a861c8f7b203c007407d897201f23d8c50f18311e7627090e68ee710ac5fb473982e241e2396c55517c9195e29890128c5b032c91045f389c61ef204ac09522a5175e29d91188b5714fc8c545998886422a285c28724120ccc27d87d11d8a433a259c657107618aa1a6c5ab07920d3434487d70c59124e02682d707de452c85144798a7a2e8a1bed19b06fa19fc3418de086fb369c33d8da483fb0dfc1be41bf9daa135c7a6416f8cea42220abc32d0cea041439e90890e5a361a06ec67502ea0cb4082908903b6134c7c340cf84060b94117400f801e033c06e81bd02ae07f40acc53b0e0644620abc0cf01ba003c0ab815921ba139446b922320990566465830d124e0bd44884157819e3f24007c0cf02ae05bc06e81bd02b201ec00f8025020e003c0df80e106520c6468e41bf81ba2264912887e82af05bc0ac80dd037a003c2cc80250b26007c33b874900f6041c0ab8d230e7223ca0abc97712f6226c0ab895282df05640678967034605bc06e81bd001e009400f81bf06323b3479687870f9221d423c807b061a041c44d892f01c20b9468d447980f6443c129889c837f233c46b807b03aa21fa0b7c1591af2033a0acc0dd019e05bc0ac81bf063205c44b381a31d9a1e043dd82dd066b0a2c90081c2837f232c0b883191db21e043dd9205122105be0ac80cf01ba003c0b7897712f6259c0d181bf0ad21a3c4aa84e703c6226c0708dfc837f05bc067815912ee14ec0df90f309e215ac23d91fb038506fe467897701ba06f40078017004a007c7758b570a16258c068810701c22fea0b7c5990b2619dc0ac80cf01ba003c0b7865312f2235c19a84250ad211e47758b5712ca06fc44e447981ba06f40078025003e44fc4ac85f5243a041c44e80e11a810cd600780dd019e05642cc85930cee05bc32989790d1e44fc4ac84310bea487406e81bd001e009400f810714ae22720b7c33512f2235c23c856902de1a3c4ac447988f23bac5ab868f12ca227421281be88f344fc5808958866b0c747da81d5221e21544398785066a11e476c88ca88f31c0c29d89670346070438d84b31f2511de278856a866b1d242b4896702de068c0e084b90e2e1a3c44891b3129d05be1bf84310bea44fc753415989ca003c06e816f086a05642af416fa44a233a0acc8131e5a275a067c0dd019e05bc90e8159128905be067816f01ba003c4478335128a101e21b83191e150cd644783350e86253219ac1d50e8e25220b7c0cf02de251406e921d01ba033c0b78945037a003c012801f020e223c07084f1066a3dbc7758949126244fc2fa8d40866b223c00b802501a224d465c416f819e03740acd225116503760b7855302ea0cd406e84f12299037606e816f02b22704488433582de056406e832b0f3a2064488415982de0374067894509e2077c7c1815885df1fcc4379030855f1f642ad40dd82de033c06e890901ba033c4598827102e201c27286ef01ba033c364833b055e24847d2893d0a7e1d92157c59d05ca256a06ec0dd0a7e037a06ec0df067e122c5b682af0a52037400782ef066a27044864335801e10a419f848b16da131426185550aa60cf418d83271ec6267c0ee84f308f239da177c33f09162db4272833510f625d44b283b908523c844098815102e1fbc3f588070dde1bcc36584f30bae25641e583eb20d50abe06e8553136908061398f9681bb139419f848b16da03743a082011176258c4138817100e2dec3798477129d08061959019001e1394790881f0ee6204c3f7842901ba1d0419f848b16da155406d8b672236192c7a684c309ae3b5410088b712aa3b6c4e7889084030cec19e8201025a04a41d6420188fa1a3a06ec33f09162db4384832b0e76192c0d8904109ae076c06d80dd0a52139476a855b10261fbc1008817100e155419d86f30be242e48c84201801e25b488d840706d2253a0b7c20102de24040678fc911d105be00780cf11d205bc10088fb09ca21dc19a831b1146209c1868813100a14244728b5d0dde3dfc393872911ba1b2447b86f70c7a26c41f588f10f62448a100c00f02de23ec47f843511fe0804451852f0f8908062fa847711dd05be2a6853b001e151c19d85990b260abc48089190402490447f867712d2194c6ed8ded1b82374c2b1914d12ae05bc0c088811f9e3dfc43c8f6b11de) (ReplayFast.packedGroup 6 0x135c0ec4b278dfa1cfa58fc8670c663e621f3c3db07ce149a588c30b061a2992583c675001e328a575c30d13892b6e186899495730c2c18689b895370c2c5774a99861a29c21ddc30b07752a5628981d28ba703dc2e94a87861629f253dc30b14fd25ce38491ef14bd25c631c85ff0d6524f60ac81c291ef0c2c59446f18c7a43fc37886aa8837086420d48f5827216662cc88f515363d541858b2691eb166409c88f516960c7490e830b164e0c3439c89af160e0a2c1098adb24360b9410182430c8e2dd412e8f8f160123d64b9897106162c9c1868a7b160d166609c859915360c2c56d89c1164d16669128b46827304e449e85991eaa2a6442c88f5153a0c6c4ab8253152a1f243e687cf16ba201c3b887291efa192c5438b871de22f0c43b48f59eaa2cdc47a88f714f52a667aa8bd894f70ca43a18eed238a3d9a49ec139127a21641438599061629ec0ba81df14da2ca418d895706662c7c3e68105100e074c7be851317222c42536c1df175924f62cc8bd1127702440f184f102ea03d45b3905503a604dc17281ad22fd166690e8b48827304e459a8ab910b20a1c05d893b127a166406d91e510b20a1c18681e514da0b946ce493d97622a6249dc859017611141438535078e0c2c592893b127a29ec2cc87c505be230c0ba80db0be22c44188830d012e13cc5eb8aeb183e210c0288bb495732ae455a8bd991ee23d452e8b95166d2f4e38483291dea06cc1274b9584862b14172808095732fd44138817100e0c2c5bd893b127a29ec5888ab9012205d407a81dd17b204dc5e981d2966b2cd45a4d22710b12cd65ca81a906322d24186879f135e2c1459a821315b2080c1728093045d2e565ca81a9034a3b3418c81710f021eec9028ad8972b06a45ca4139827221dc5f28859244e2a641858bb116492fd654c8ab517292f961858b25117e2b625eac32b12a12f4e0d68bea97a30c2c53d4bc78f6e21a25d8c9c115b12e561858b24880b1bec2a48404967f10ac88d4b338e2a486a58bcb171dd1257e0bb819e9183426481e8b328bb71a246eb457388ae15ca040c2030102486209cc87702722f1c4608a490bb60c4c46188590352126c4f848c389ca257a3b7d0ad109d176e4608a4914961bec4618fe910de21cc5ae88071d8a1dbc42c81dd1efa28b42ed8a028edf11343b790cf109e28fc27b84b11729230e4f8909b149523064608fb91761230652586fb16b221cc76287851e4627c4460885920ee10dc7158a3e918323044618b3e978f0c2c09c4aab8dfe13d2148c1171b3904e643b8aab14422304461855509ca2f1c42c8bd113e206c40ba832703b6036c0828a3f086e41dc40b88070de617c41488a4905be2e5c5168a4b1f2e094409c87f306a23b42148cbc710b22f444f88175064e06c40ed8105147e10dc83b8817100e13941484bd1863243742858a4b1fee29225e3cab5176306a44f84b97886e0c6c7d3910f0ca6204c4389049109d1dbe226876f1026211c79a90cf145a2e0e2948b96945328a43774aab95562e0c59384e5104e205c16f880716221bcc04b85f115720c348968aea97072aac43b8b831652209c4098f2d1db23ee453d4b838636150431d84e5104e201437788130d922d745e08b58967f11b47f2478d82ea1e349064aab90ee48942aa8b3f15562e0c7af8ab5064e482c082800f02020c9c0d88ac50e063cfc5d3c24f17470c0c135820985ca08245ba4b8395362e0c42c852f219e205c40384e50dde1b244d88a5c970722fc52e4b3f967e21da5bbc0cd18492cfe2aa85410e0618ec3de8fc915562b1477486c9167e06c40ba8f5f156a0c9c0698301111e482c1818f250e1609ac5bac08f045d2cfe54e831b16792aae59b89c115552cf6402896c95570c345554b3b819a0512211c423001d0a4614886ee966f0c345364b31886a41ca58bcf2504bd0ae611b82b904652b761f18266959b191c90d4a8f93822b7251bc653235d257e4278c4704a521de43b8a3692bb456c177487786162c5c43b8a8f13822b3243bc95d167621dc86e8b3e92bb2dd459f887792ba21640d4921d167506a618c8171035221dc413495d96622cec18c895f12ba142c59e87411fe2199c610862f0d561abc29485f1084a1f12598c31902e228dc84e8f2d0f92094c59e85651f822cdc8508b3096eb487442c909b23c22c5c1438b3d02b22b32202c72b077210125b3c4f103be05d40cc4b5f8a722e9a5abc57707c621325aac50f20952d4621d91a2969b144c1824b439a9e0ad46fc4b3989da062c3a84b218d761ba2580c70306092ade19f8ab695db0e2c3a7441b854a09fa14ac33d067e106c007415b852a056a571c2a50d552b562fd85a2959f14fc37f86d50e352ade19e8ab7001d0a96334800f05492b1e31e91568a8f151c5e34ac1a04a356a55fc48923e52ade230841c831b0054013816c82ff0634843817e83af418c0eb4a5b89da296a546c43d06860f3a52dc53f1dc6084476f4a5981aa341232bc3b90cad295e08e81111969276e33b837c93af19c43738f06939f14e48fa49ab8042463a4bdd17d02d925de2928513223d25d6423869092df0bf4885830289eb150427a496d89ca1bba49cc9391aae0bac6c9477d82ee1df21f9c703049d04e60ba8ed50656273c7cc87f32415032629185130192115407b83f3008e04e24b4c4970a0a)) (q (ReplayFast.packedGroup 6 0x45544d785d91d9e201c27086ef17621b3c19c806103d21e6c10a44a99a96070a24bd00903a5101605d831b0a6613846068f1d06661b2c3e487cb16ba1dec3f58b590e52141c28183eb092e3ea21b5ca9511dd0d5e06988f50e8e3f647e48a9c81a73dfc069835706d6487455c436b86ae221418680d31efe14dc41d84a9110e069c1b58fcf132a26f40ef85350f2a24642128405137d0dae4428f7f01a60c341ab883b0952221c7f4886f100e0dac4788b811efa26ea478cf7f10760d5c442830d06d6077c3ca842501a612a44438fe910de201c0d388f10a6a10147be8af491e33df457948878a6e26e45738fcf1c022b948148ae889533dfc8d989b9132a3fa40ef886f1eca456c4dd435786ae489c4428357063a069418680d31efe12a4185853715de2b9c3a38f9123b62b948418ae889530c340698f7f09d22e8454d43578212221418680d31efe13a429b883b061629940ef879509522b9c05d83570d272e444ab8ae886af077c0ba86791efe13a429b84890a9a2b9434985f501fa0d5c4788cce8953077c1438463112a2b9457484e70bea12a241dc30d01a63dfc29b830b107522160698f7f110a487455c8885244e3dfc18680d306162bbc5788921123a1982442c30d01a63dfc29b830b0f9b29943e68af090772994577874711dd1f3e8148a788f3f1d1c3cf47cd8e8623ba3cfc74315411c5e0ef8aa08d2714dc47781df0e8e11ec3ca43d3863a443c38b887309721e140e0436b932a299c8d98e010f9e29a2168c6530d26211c3f78b5d2061034e0698f7f06d64874168830d07a6455439c879f0386192c329828b1376090c4df8b0108ae148c83e42d186d648747bf83d3061a271c442888705a10f4e1b5922701a50dae0698f551efe14dc1b583d30f9a0c3453489951f9e380453387cfa05229aa3e6c3d31eaa3dfc29b830d132a29cc3a190f287a70dac7bf8f5501a60f4c623830d14d20c6c4ab825314d61f243e687cf16ba456c3b8872914ce437c76d43d39eaa3dfc18688e111ca0b421b5cf7f1eaa46cc56d84791efe3d54069870309120f4c1b5830d11c223944ab8b5f14d50f4e3818ea686d73d547bf8c4681a720ec7e085371f9e034c7bf84e9145206941868ed9063205c4497892b125224b44e28aff0efe1e0448a853501761fac40382d102a60dac798857722aa3e8436483410a061bdc1e9483b907624f47bf8a29243a2baa514c93d1eaa3b3241dc10901a624f47aa8f7f14520dac18d8a99034a0c34767915520563e84494892d15f22bfc41d88070fd21bdc27380bb18061bca514c93d1efe0c34497892b05a1034e3818a290eea3cbc2318eeb02c21a3c38a8e6f2162148c0694ecd9efe2a62514c1c31d9a13a45d08f551efe14dc3238a99061a3b3c57c880709ce28a2766c4e917421c0c7bf836b1d4f1d0c7534ec797ae483a75cd0d706053aa61858ae49d4f44840e1472588521c92407c67b101d1f8602687e0935f0c944d74b6f852a2dba68dc1dd1a353a8e2c290f685b3169c16c4ced867a33b2146c03305193a762d691b488f313b423c47db809a1f6a74dcbc31fa93a6668d8e9c87ab2f0c1ea44b78dbe47e2127d22d049d1036268840c83a3153c0e84323864612da745c1f31fcd1f768688d6502221f7215bc2b707650f4e1e983eb0dd91fde3fb8dbc9897043462548f191e244ea19ac319066a3a0e0b88f691db132863728ca09cef0cb4336481990321e4a737c53709121534775834f00aa118c8008ec321e138ae31d8e0788ca381c8584e1988221362130d14722ca0982703c3c10eea0d3c232816121e136f61dc8dbc99db162c2ce8cec95ab3d4439f42b99e7e0ae42ff8ad48cc31d043304959867a0cfc21147078e063652336c7070cd91ec66bc853f12b2149c79887b10daa40d20d0c70d0342168a5afd08d028a2d7a700c1e3239137f61868f03160137961e184f503ea3fe2285c3190a153706271855a9b7b109c810447982ce11e231ac2fd221a0c0a108c53d1fc618d410849d5861627526d7c30b13a136560d883271b2930de7bf8c369b2b3cfc8324d938e1a406a6bcc16102ce418a25ac1dd0969355e20e800e9a9f11d49184c01952a15b21c8c4df084e0e4259dc5230486191c8468b3b180115ee0cd90550c8e057c042857b04cd224636e88909a97090c56282e50101350600791429a370b94048905485e7144c29282f29a0b47742fd81f8983b30741674cff8c7a448a487c43b121d08360b2820d059933b6152833f2182003a675c9c1155933961858af092c303dc8f441bb9f5206ec57e80b912c1332e1858a80994736541f94c37861630da627c1651849311e1868a72987b0c34537408181222f0c0404c37861a2bc261ac30b1659309610682d4912314e444849758872194c7d389749847080c1e18c1d9f8e0b3260cc4511ea5305610190da980314e413283f707ea118c7a14545820a15125fdc1b1064e3bca5fbc10523c92fd676c89a497cb151c4364bd988d647f25e1c1f103de08ba5d8c5491d8e05c47934bad86d2109c3f78f4a96eb180c8f64b37966e40ba5b9c6dd0dae19165838b1e8c6b191431a4497892e0f4a5a5c6d716e52d268e2915c968f1fcc26189548ff70da421387fa92ab05944aa4b378dba471458f871c966b3b5c90d4b29865a05bc894800f03ad05be196816f020a) (ReplayFast.packedGroup 6 0x209c40b880709ca01f482d83bb13aa0fce25a8f9305e50eee41388151e0230dc47b8fbf19ca209c40b880709ca05d418586ef129a252c36481b902a605940af83bb20ca068c292883f09ea27621ddc827102e201c27286f30be20c2c18888c3165e080c172912521e906e64138817100e139437786c920d904860ba81b1156a2fdc8f28327001e04041dd87091e7e27047dc847711ea04845628b4707e5048641388151e023efc06d8817100e14bc2728aa9134e2abc21b828705be1bcc0908aa50be206e43f98b7906823b4223bc32703621c2479f89d717ee003c8f28553091213b43d843bba3ca04045fb800f064e209c40b880709ca270448b86ef0d920eec547910915622b1417283f30863059483843bb97ee003c8f284ed0a7e35e4798438f871e0eec24d807d1b5e0f3c06e849b02ea01f47dc86fd1efe23d4270853306162aec2598b2b050e10e421888571e020b941018e39183a11fc23e8bb5058613d2218c6f31efa2c4c2f88616879f01f40f643bb871e01f461a438f97ee003c0ba91e507062b141c78709168e36521c7c07d13822b821c1c07d061a33aa1abc5d9042a204432a4339a342487a06ac0d50a7a409a177c1871779034e236863b0d5902ee3298b3080fb01f490e807d0176034c17781c300fa02ec18e81a50bae1bd47d042ef91ea07a6241831d034a455439c8fa10c161ae40f442bd8a6614d443b41398e8e117423b40bb80fa06f429d854d017604e415e87430dfa48cc18581c3157240bc38e888b16e50af61778139857a04e2177c0bb13a904e60e1807d037a04e43a180bb0a76153437e923305de460c817871d0dba1b5c18589470c890bbe09c86fd01760c3418585d715dd04e605d81c30272138403e911706161b248e88b2e8273034c47b40bb817619e4069813909c201f4177902f066b1b2488b42ef866a0bbc05d867901a604e4270807d037a2fd43c083191d06201c14588c903850cd6177807d061a0cd44e342ef81760af6913807c817701f406980bb127a23d427085331db20c64741877f03860a2c780815985ca308a05dc07d061a24f419a8b0c80fb056403e80bb09e20af429d82ef1f9e46cc0f1856d08be0c2c53a87cf14ed0bbe0ac807d057a0c2c4cb80bb050e0c340ac807d057a0bbc1728723181e0cbc71b42ef8616299215ec2bd05de187425442ef83860bbc15e80bb0cf2034c09c815900fa2b3419c87030a760b9404b8203243630545e180cf047218cc1c1821923a6003c85391dd052e0f0a19cc99911da23ac541828708090bbe15e80bb0cf2034c09c815900fa0dfc7be885710c2201c0e187eb0fa60bbc1ab838f2436305431080b9151a0ce44cd438f9362191c4484357933a0ce618d8252857b13c405d815900fa14ec18682bd1f9e46cc0f18a6714d215b481488e8857b056403e830d132a070c05d8287061a056403e88e111ca237c471867901a604e4299833914ce0af42028a68857b1c0c270853b08c626c415e86c9036630341888ef486730a1c47088e509c214ec2fa844b05a23c7434a8a6b0622188477a8ee916761b247cf8a68834f0c6c88741558c663b5c85390d88177056403e81a714f6069c278815900fa034c3a38fc1174215ac22e8bd1017629d45418155150902ee0ac807d034e13c45d087471a9e15ac22e80d317a20ce421284e70616265c53b8a7901760d0c80886c921fe0b9452c433982b201f458841a782b201f4186893d14e223fc47e81a7172a070a0d3c30d02b201f449e8a71034e2a240e188fd11fe0b9404b921b0406033c31982390432429c8ee8297059d0af627084f50c8e1b2437788571e0212641a083f107f20f0406690f0834f070c069893d11ea056403e89a3034e2a441a1843f01760c34538853309c20c6c3f68b7f09320b948e741a7927a056403e830d14e22b340e14155834e1bec5f28fe880fb0ce4186817503be3d5415e807d061626e482289c880fb0c3429d81df09e215b47ec874701a623d42708f55057a0d5c21285f51efa215442e88070f6e2d743f382ef1fd227344468889112a272c18d8f9f06861e747f686cb0d9e0e3c0aa86f900f90af61ab830d0a76077c278856d084a034c7ec874711ea3d54143830b057a0eec1728c0887770c2c7aa81df0a760c343498ea8857b138414382bd0bea077c78e831120ce44a40828101001e2ba449b878c86af3d541ab8fd90e8e14ec0ef84f10ada05d418589471292070c1728e9910ca080c2bd43579fb21d1c1dd42d188620af62fa82d082b314ec18680d302b20af447a84f11f9e46cc0f190f30ada0d94212845f13b20ce43cf8a7315162a5c2fa885a8673034c49d42bd861605643a384750ad6130c7f881591f0a24f4540415986160af437e81590a7615343a18fd924660c343e688e7166e070a15ec15913aa056418582bd0a760c343e68b2f150205d40ef8339208a2c5219cc94d12963df443087d304a60c441728f3a857b1d1c7ec8cca82b314ec38181590e860ca44eb883d0e761b9433a800f03862d149168ed682b3070c7aa89a5061a29cc1ab853b02b22a8414383cf0622445477a8acd13b20ce460a90091f1e1c5c15e8b3317fe370a38bc2e518490f3e0ac853309c21c0c29d8c0d06661b243e58ee909ea1dec3f5862113b202ec19c83d112d20f3a19cc4f1084a111438b856c83d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b640908827102e201c27286f3028e01f40808121104e205c0dc870302462d2c188922d05ca2b142f8808103ca024444d8e9b04160cf419f800f160e2d8a040c07d020204844138817028e06e438181231f920c44916808105ca2b1443288dd194648e2091c2e506222b1440384e516ca0794048831106361bcc48085f11d3502061728ac5048630545b281e5024602040928ab68373048441388131e5a3b64381814705ca06ec0dc8ac50242209c40f87d3102e201c4098b5d09ca040403e86f3066607a42f881e511ba29840488e9b0d060ca43948a6283d3370c6db83290e9106ee090882710263cb476c81471f923dfc1728679037206ec0848121104e207c3e98817100e204c5ae84e502020ccc53188db11b2297414486ef0e4e1ca428487ab0d9e1b2c37c8ca88377040403e81e50cf204844138817100e204c5ae84e51b86298c46d88d914ba264c37787270e52142436586f90ba20fac80f8dbf089248520dcc147158a040403e824303720b940918b6506522f82091c12304060b940f281330102226c3d4913e83730bd40a341a585e63bd20a3c121104e204c7968ed9028e040458841478242209c4098f2d1db20c341738121104e205c403881316ba1fbc3db84e50202238c46f8a530de61bbc36485a9034a29cc18d805f96b21ca437c86f70ba220242c187970eaa051c02f8214834b26c4534870312ce29c422082430652480431a830305161b947b68b270c42192c33a916314d60cc482984b905b904860d281b9024207a47bf81ed00fa06ea0f6c2e50122080c1178213135d07a6080807d03ca069417281b902420c743918db7065e069403e81b90e460484172810103ca370c7bf874900fa0bd40ddc1e915b106960dc812103760c3403e8aad124a249c0f681a503d245544d78b050c96084c12188bf05720a0457e8b0901f20f4c77f41bb83720484186807d155a270c0f68243020207944928927063a069481581e91f3a3a0c7d08779160a0a1c14584f909da14fc5848dfd037618f40da81b302a6098483d802a8243040403e8a8702420b9403e810111f623e40dc829300fa1c8c0f28dc30e920bd452f42b981221c0c29f84ed0486471c563863d0b561b541029123054a103415c8be7033e450c10d8280857304940998281043e1ab20dcc1b905720b6c186830b00fa0cd44e881ed15763b6418c86151efe0b941018e830efe0af4592828b1e02138460e43358dfa01f41948fc9066a3dfc1728ac511ea13841a589b31222024476c8e9b22da1e021a5cb4b065248b44eb8b35182a2d9419e800f113204cc5c6433580fa2ab4900831905163a0a16dc30d061606e403e897913c62cb45858d4b15c10ae6186830b0372040403e88f911f6268453e8a6f05272e5452f42518e2a0d2c8ee41b980fa06e4128829306162aec5968f7f164a138403e8ed906321e0479688070f92094c59586670e821bc2149c1b9020201f45434251879e06e60dc82a7020201f408481e504a20a4c381807d0632477c5708e8309c2090c1458305066a0bca128c1b90e06040403e88f911f62a7c4eb8b4b14be25cc90182431dae148c5a48ee8837301f40908af71f92489c85d412180fa30f4080c121037213942978827106a204c40b88070202094415382b884a309440808827102e201c297883509ca1c8c03e830d15720fcc551425189ca14bc41a88271026205c4038101061a094415cc2e5052f2d743db831b16b21bbc37987290df21bdc36485f10b52174414b8907120620ac3cd87b5028e017c5dc429784060f0c118828b04260b6a128c30d020214bc41a8aa31236247c4138817100e20543f5881316ba139418d8b590dde1ca446186f31536140c37a86f70d92192c2f8863d09ea0fac3568ae7084a3e32080c1b117ee4794193800f02021c0c79f8251158a2e9a128c9c104a22ad418689a684a30c6c5fb800f064e47940d8882710262d740ba87270dea3cfc1288ac51746223a128c82710262d743938503061a479406d8bf7102a1fac3f789c1155210dc51b91b108062abc552836709e6025c30183b107660d0423291d7154d018611c81851b85017e030805f170906e6090807d04a22ad418581ed128a25040dc425180fa094418d830b03da2aec4e8894512823dfc59282e504060a5c1438b2b21f243d412382451a0a313c82f8aab01a10a5e270807d128624fc1998405181a1f2458c86c916ba13d437a872684a306c40ba8bf7001e0e0c5628327245a223c8f2807d138226cc569870312ae0c0c180808f15be09441358297057106e625a81ad01ea07740ba8c4d1a362194260887a82430e3c09083bb1f72126c4138817100e139418586f30be206e44d489d31efa272404b912d157106e64138817100e139437786c906161bf47dc80dd001e0cb424d88151e0205d423b8f7f11ea06e40b2815f07fe120c27a8abd120a3df4831920f17ae2aca1ffc15f02ca054c06e800f065a05d441f81a3201641940c383fe89072c6c4998f7d20c6483c5eb8b0e83730c2c4138817100e06e455e8bb51efa2aca23bc827102e201c27286f30be21bbc364830b102a3c043f5807d08ee23d47df8aef15d22a8c7be8ae509ea13cc04b8ae71586307a23bc827102e201c27286ef0d920c2c40a87eb09da14fc44b8341061a1c7c5748aa30c8e475c57343bb8242) (ReplayFast.packedGroup 6 0x126c0ad41bf82b622940df84dd09c6239c4fe8e0313fe14b4391815b1d9605bc4f241bf8e46056c0b7855f217e27920b7c1dd05c1056e0e1815b03ca05ba0adc16f038628141db88e70a5606fc504883513f62fdc0ad41bf81ba056a0b7c16f037e28240ad82010e7a2792100c1bf141205bc0ad82010ea227ea100c16f12fe070c5028bb3037e2824272815b0ede3c8c3658a071e5a0d9c4098afb182e27fa0dfc1c3140a06fc86e89e4837f05bc0e18a0509ca056c4bf8105175e27ec7f4832110e63b1460b8dcb1e6a27fc89889fc82df070c0df89ff02b608043a4840302de2792201ca070ba2070c502897f088613948bb881f0fa62f8a100c1c3140a25fc0df89ff088613948bb881316ba3cb43a08a09210227ec1008f9513c9080691f815a837f06fc35b815a837f25fc0e18a05037e27f479a8817100e13947bd8a06837f070c502815b12fe2e1c32585410f6a188431d8a07089a17448b1415b838628044bf8a05086e101c4f2815b141241dc40987b70fde2d745ac8fe90636140c37a89fb03620c9c4a880db080612e4434415b92fe2804502840713ca3ee44bf8a0502b6230c503415b92fe2804502840713ca10dc18989fb17aa0804384832d140a229c4528f4d037e41dc1db881711ce201c5e489f902b61ec21dbcf7f00fa28144bf83b713fe3f4c40b880702ea27e427288a70dde1b243e784ad02c2061c0b3870710a50ede03e89f9140a2b5c0d884ed09ca25fc2a984890e062db43f180d5076e280421b855f1026205c3f788070dde1b2425688d91e5e061c0c283d713fa3404646810b23ed239e03e8a028493092446d48e580fa28e2471c07d1469238629f918c91bf01f446648a980fa22a21b0c53f0e923f3c29f87150c8e0d843b240c381860f0449a48dd8fda395c72f867d1cc11fb63f686870d0239923f6c7ed1cb1236e5a986850d163aca124c6830d1a3ab20dac1b504922c0246cc53d0ec9232651284411439231e8cf8a16917f03e46a048b98b421fca44dd0851ee60a7a44cc8991116221a44cc5410c8e309c443489196fa13a45d0488f8a7e45c2446c51d0a2e43b47fc488b804600540688640911301f44c348879ff24562442c4f9037121ee1568e3090b7294486e8a4c8e4334dc3908111022e32e2429c8231d82277a422ce711ad90c060448f2882431f9c386814500560c0414d8120907f02144af483d85aa0534167483b8e120514181419f898213540cf482f89ce3fb2416ce291ce920ae221844d1475209e7248c9d022e341a40dc3e115b919be070866e8fcf06d401087e690231b0c80747f3801e03e416c40d984ce098c10780d88673150481942d98b160b62077c1b102ea077462680ef01220ce2183c0f7060d1fb633d8e5a8fd3319c6d6811719ad1f9e124896e8fc7122449147cb8d923e221f5c63d01960faa378c21904da2b5235bc6b70f95137e27686f089071d04241449989be3f320bfc7bd02fd05ee24c817a8e2f109c38b40bd805e02f23e7cf7f14b511e62d08cec8423163c108417f88f238aa021c04302fd0d261e483488f9b041400790628f9718ec2a0901508a63b9c7dd90028f6b0ef42278ef7206e400a0b2c175176a057c0b290631d8d1ec60ba84c309a6255483187d7241d1eae4328b2887e718fc065846d07e51ea603e88ca8f3f01f44fb479d80fa289a3c6c27b0d591dfe03e89f28ef701f44fa47799d9229223bac21904651cf61968675020a1cf23aac9eb1e46286a38bc3430a621c5a3a8c32922bd1cee5d687e88aff137c2bf4721989630ea38bc36910891bc60c287508d9f45bc66b46cb8a9605c47938f228cdf0da4273854b02e219bc40d46b980fa22e234ac07d13e11a4e03e89e88cab01f44c1464580fa25f2317c07d13d5185e03e89848c2b147c3b3460b9b3e332408b8c588523315c1488cc68bef045c680438189ce0e020ebd12903ad174603e828712fd16ae21c8c728b07046c63d457f8a621f8a2becc551b420e2c6d2457b822a046c6144573823232c229ac033071a1c84146453380fa28c2037c06f092514be03e88c689673fe43638ed6895305e48114499867a0cfc6ab44838c5e219a240c643163d0d5e303835688f70d3c79542158baa001c10a44778dfa4482211c37f0901101603e898e80cb019442943ff8a262b2a1f9c51320dd0fae5ad83cf8a4224d20edc17503b50f0e03e8a4c86970f7c2bf42d98b3a0cfc583834a817f02fc16c43bb8aa647fa1c7d00503b50e0e1c588788527077c149436b86fe11ea1a5c33d08450cd61bf8360864b182486587a4861b00cc04c828c861727fc2148a0085eb0e7c7a342db8b5a17542fb882d105e3d643c5821500023372165c00700ed0af643c82cb21c502f604d810b01790ae6189831b144d0a5e2778572852705d41b542618686286a105c57d0a4d07b60a6917e83d311e470341bb81622afa0dcc3251f41051e73781610ee9048e3298b3e82431c3475c4101822e32f2040c55312b501f618580810242209c4098f2d020201f476c8a5480fb051c172807d0242209c40b880709ca080c8a4889a80fb0c2c090882710263cb476c810100fa07940918081028e265c1728dc31b3a0a1c3a08a7e8247048441388131e5a3b640a382e501020a9c0908827102e201c40984e502020c2c14b8a808103048441388131e5a)) (q (ReplayFast.packedGroup 6 0x120407648a5962e03b2451c97101d91d963b280ec914344840764899958e03b2447d12301d9033e06780ec911b3f7c076488ba3f603b2443cc8901d918b631680ec90ff486c07645d78bae03b231ec63d01d900f601e80ec8b4b16940764843a1f203b23fccef501d912e625c80ec8c6718cc076425b84b603b2102c20501d9095612a80ec84b3096407640cd819a03b212bc25701d9091e12380ec8497092c0764245848a03b2126c24d01d9031606280ec8407080c076463f8c7e03b2133c26701d9190e32180ec840f081c07646398c7203b2107c20f01d9097612e80ec8183030407640c7818e03b22ccc07d0b320b6407689c10ff227d227ac4f501d9191e32380ec8b332b340764159878616643d5884302b20b643fcc8c5179105662cc87ab108601f451d853109c240ac39c87f90516056407647f38fe603b22ccc599149121a620283c303c60f0c03d88428197032c07640d981b203b2421c07d0fbf27d405b8fd88f5701f452840b780fa02dc52889f50e861f7c16c807d1efe292452684e51d92205c40386f30dde17c4364807d119a03b43d582e5040608e40c2906c8fbf1f7c41cc9c101d91f7e153807d0fbd02de41c807d13ea1c8c05b8748907705d41728955033620fc0af87cd0783278401540b78a7613c42b6807d016e3d7c51240b782ea01f4466830905b203b4172873d12aa066c41f815f00561f8c12283c1035e03ec05b48398e4601f44fa81df0e9120a647a8a490bea28b2007c00f11192036007888e8fe7003c4434121801e048206cc00f01b103fe00780fe8fc7003c5d54339801e0ce2077c00f01dd059600781648de3003c37841d7801e075a259c00f0965120e00784828777003c1dd438f801e0e3a128c00f04a107a600781e882ab003c0aa47cf801e364a3dec00f1ced084600782108343003c0d04147801e051a3dac00f1bc91ec60078d788f53003c907476f801e352a240c00f09011d960078bd28cdb003c3364751801e3fd239ec00f1d31198600786608e1b003c8ee4707801e4012365c00f1d151036007840c8d6f003c406424f801e093a347c00f238919ae0078b028c93003c90b4641801e30821eac00f07a918f60078bea87fb003c1fe4631801e46920a2c00f0289187600791508ba3003c85345a3801e19aa2d0c00f1ff1058e007816282d7003c0b5459f801e3e622cec00f1ea1164e007870c8b1b003c787458b801e210a2b8c00f1e19157e00786308973003c76b4479801e168a015c00f005511a6007883a88bb16f414a44379c820acc6f84243848603b2203c07d13d9082e44e820a880709ac09b43b78e320d8631e80ec867701f4457418d89ca0c7441c40d5a1ea03b2013c0d5067601f401388d321ba228206ac07d03e607d406a818d115d0cee06a807d067622ba19fd20101d9035618488a8804f14bc06a87431152009c0f781f511e614ec19f80ec86770ca4916432192ee03b20c6c1b11601009e8be81ef004e00540fa816d0676354206bc07d11a5035606a859f03e607bc2c681f5115214bc12f818d1aa21c5419086e3067a00540118b5701ad063619e81ef03e6097c2cd8027002a16340c3897b031a1e543a383e90c920d8444540d58a5e0cf40f781f304be15340fa853b1152208c38a8713076e063427490f3067e03521dbc1ef03ea358206bc84d01ae04cc445433f801e07bc0f9825f0b3e16542c6871521e6226219ec64101d9097e12f80ec8677167c2c686e28643167c2c6917d0dc50b8e4d880ec85b301f450b42958a2244f2132c00f03e6430a100c7410d65070e50590af1425037e3a690510d8a1c7a012c01f00fa285200fc53b09e2078c1b291b30ae215b47e7845f00fa28645068a11141e40a450b40179416283437d8321118d003e03e801f0a7e003c45180df11663dfc234400f80fa009400b820103860cfc00f800f0a9e1bf455f81a32411080645c8025802e009403e8265038618741004265804a007c29f833b0eca1b248f14201a1ba1ea2012c07d11ad005e19e800f105203b41008017004a1ef4068800f003e476c29f854f19fe19a423c89592466079413782650e1e48ba132c01f0a7e0cec3b24201802e00943de80d101da18f413140298876417200fc07d003e0b6414a88d711464374465401f801e0cec00b8029004a164c2c5801f0402099422884570c0a01f45e288bb116e46641a18dcf0ad23a82132c2d904ca01f44514265852a080430e800f067e0cf4875807d11ae01f418e82650386233c722844b0d1e22da100c00f08ba080216cc295001e153c16c87a909e226d216cc295002e00a4012801f00fa235c5e2852b00fa003c41a8bf711650a5614a859d0b42162c5838017005216843e68958852b0edc03e88cb0052007c00b8025178a16844518ec9103e1f4c14a87f31f92070c5f14295914622cc0d5800f0b4219d416c829501b610941719076876f162c00785650e860c2c81786c900fa005c2ce80290b420cf4012801f119e2f1445b8f9f11762c1c60c430b8a764242170c387192d099603e887e84c7098c07642018cd20a520e1c87f050e233a0dfc26501d905be189825282b738141598e7881db01f407681c3140903b60df815b035227941008a0702de056c0768ff7061508060ad84350882111c50089ff1ef227f20dfc1bf141208040d489e48403) (ReplayFast.packedGroup 6 0xb361668016898b167432e859f0e6d0dee1bd8bda86730b3c00b4235812e08d20abc157065a1bf42a8871f0c42458c3258b271b0e132437286e701f6149c19c86128983018c0154497810a00aa0aac49702aa12242e5848d04061b8a25ac8bf0275125e244815520b2147427a41558406025c25e84c7076216fc24684890dc61474286871f097a07bc246815481cf1db40734455931a0a1c1e1443589121f0a20dc441089a261a20cc2d5107a0534411801685770aec828431582d22c8a16ac2d513be005a03cc09706c500d61c58d6b006a01e2124c38d049239f2183c48f02960f72081c3790206107216cc4cb098e123c31641e98982131403841c38d4a099a0d5c71b0a921c62064c41b0b25007e05a861304bd005e03e801713ce007c4c080c905b20a1c0e184b1035648220e1c07d003e260406482d9050e0094194807d002e279c01286fd063205c45f192090f92068c5e340c980fa009400b89e7004e032450a86611f92070a064c0250dfa175a00fc07d002e279c00f81a91429009603e80c9004a07a416c807d13020a1c03e8a1900fa005c8f089e683d301f450c801713ce009c0f484b1060e285418a8c9f0a5a14ac5078a131062036c0bf8a0d085e4054508430780fa005c4f3889106463f045078a0d0272230450841e980fa07a449e8a1483d301f4064ca1900fa005c86e89e6802f10d403e8307143212c47f488731d8a07a425a80c90a4a28444398ec510de201c03e801705b210643a38a1509ca1bbc79086c91f5a283a21ac1b1096a07a220cc1e9002e0b6425a8361121507a603e898100fa0c1c50c88390962005c16c807d06c207a450a87471fb107a603e8fe910e63b1400b82d9004e3f4c79a8ec9141e28340f48a12860f005c7dc82d8824717043de401782ea01f422a84b10626200450c86fb1fd221c4439877110963b1400b8a11020a03244c08123142a077c2788c0108ae0e04506412380fa11347e98f35219e283c5c18a0c819305d403e81dd17020c1c50a80c91419005e22a807d100228640918981004a194c258807d1fd221cc76286fb0cf2009c21a8725216e283c5098e03002e283427b8418824701f44008a1908aa12c47f488731d8a10e409190771429048e143810908aa12c403e880114323fa443887f502ea077c1688a0d1eca2f2c04b8a0f0246036c24b8d649003115403e849b130220045368a14900312c418988c288ab01f48f28ab517ee3d5406d8981142228545cb8a1901fb1bf445340c981fa009c03e8f3516a2260450780f708aa0ef40e984a92266032401541b982e206e2337c83d10a50fae23683ea8b2b10cc337441b8b2a106a32bc4270cad1cee01385a08b3707c4467443185ca10c22bfc1f50d7e11e2108c59b042112ce32184b284c309845104391885a0d0c1c8811702221cec77d4323935a0c8c3a38fd90c890c8e4d6807d127a260c37d81ab06460c244c0889100fa261c7bf813910b2151c4c445498dfe1d42280c5a10e390e461c8810d0afd06e62a4850109fe06e22a4c54910023b3a06cc75101b1231e87685b28a2314445a6458580fa28aa207c0cd081d160e00485831861106e2c8858508351e8e121825e8c5b01c401540c3818618b23bcc06304c915ee3bc857b1956046c68b457b822a1e8a089c9531b46347c0888c5c821f044c00488c7021e310a207c20504cd002e089800b021e15ec62141138226103a46bc75108f217fc35648d38c8e0fe2467c0a500d600aa466c1450609231e2bd8a57001115ee52b857a90b7216c342868b1d75216e757867f1d611f7e3ef8e3d1c7619ec71f47df9d0a19fc3448e868f9738441c58c70831f06040c785ea8ae7167439f424987160e1c646410f822a043c617411382260922207ccb5023a15ca04cc09919b90f962a7840e87b30f941ec47ab897e13440cc47799b4633340868d1e8e57110421a88e28e2f058401546058c961c5a2ccc0910c911066395865310e21fd420c4297852e1812162c033058912c603e8a0a861f01f4187424994ae32d40858cf2836b01f451140c3818615040da8f170e9106d60da80c304921d221f9c70703a5092632388c6836b030c7a1896b0e91056646e82490d12236a069c271071d030e1f981ef01ea11b40ac863f01860e3c065813b0456034c138826282b3012c022813a828f168425c871e80c301f43d5806110d20c6c0a38159144a3fa44398ec51efe1de20acc07d00c221a40d489f5156a10120a3c06110d20b642aa87ab0e9201f42728309100a3e9451286ef14921c0c3e54061828e018416c807d061228942aa885b107227d2030c7ab0636051c2aa87490a12201427285f10dde1b24172820300c222ca0a3c7ab0786056403e88df063606d451287030fbe3dfc81581710e720b6442a82ad0dde1bb425884e70be228c442881471486475451d41b580fa0c247bf8a1682b30f0c03e87ab149205642cc8a2521361f7a076c1b501d9232e47080ec901b20340764121824203b2463cbd901d91f8e3f180ec918b2ddc076481b903603b23f3c7e701d922ee80b80ec87d70fac07643f387e603b2259c4b301d911de23b80ec84a3094407642f385e603b20d2c1a501d905560aa80ec9173471c07648b799fe03b2106c20d01d922ce83680ec915348ac07647b58f6a03b2453cbfb01d91dbe3b780ec8903))) (q (q (ReplayFast.packedGroup 6 0x167631780bb00fa28cc45a8123a05e14ec3a18123136d150e2ce807d0a8618bc05d8a33116a06a444280efa05e14ec3a180ef136d167600b80bb00fa28cc45a859d0d6e48a22cec543111116160d488848a8702ec03e849b146502ee2a1807d14363fa443983090f0a005c3aa80bb110a01f445a859c8177155405d45438a863d7c2a1807d0c5e02ec2788fef00f628c42c286168a8702ec0ef862f017601f42a18a1b03c6185c03e893d146216160b88ac88a8702ec0ef909b0c5d12ee3a1847681df1a3c24040bb80fa221425d8a1b115a02ec51880ef115112ee03e831709760c2429580171efe28b205dc617110a139403e88ad1462213c40988a917ee02ec8f240ef916a03bc8f48961145a036c2a185848177036c05d8584915b22c40de8fc9115922c641c862e915b221444a88a9a1ba18ba44ac07d1465222644281a90c5d221603e8a2e90df1d0c2b5404580820114133486b8afe15c22a4cb8b05622e6a1f5c54907d520be79e8d668edf09b412f454985660ac46b843eb9c360ad46ac40c9864e090c06488a6854305cc15043d382ee3d6a163c17302be06720c6c1cd20a9009603e8025037a06a4527831d058e005c184818d036a0f0c44587031472090c39c902b051621541828f7d0346148c51783d3174a2902163c2e51cf61dbc197402580fa0fac01282c70352293a1f5c30903520faa22ac2290d550fae03e8455036a0d841db88a90e06242c29f824311323c9418242c7837a01f40f28dc3035211541db86c9058e3eac44c81b4831b01f418e8091031a0fac01282e50406324411c8e090be2180c162882f0f1e0b9c3ad830e87d701f418481b507d60d844548a3916ea14fc51786e1148d06362a4818c90d307bc0f987048f871f0c723437b9d460dec0b34823843209f20c4c18905de05f42f548098a8216842af86d70e35157e2d0855f1f611f660ef91f48fab01f418d831913ed1efe12e83e904bd1e963d28d55055637fa3d2c2b11ac51cf630388188e4f167c59347058c8e097a241c70519410076333801d0905181644887270aca3f04396861700fa18844c3887d13121984241860510b1125e56284968d5f199c357472d8a7626da393c07d10dd14661bf85188df316ec2bf45ed80b617b235bc7090a761d0c65389b70b821ada37bc329245a1ada327c07d1322193c03e8f550caa077c19184f110fa14ec8fa873d0ca70c2400b464f83be01f44c883230aaa21a427888951eca26244ae86168673208c19c463b991e390408b8d028c4713b48a3840c8887111422183c2870b0f741c245d3a0ae2d42178c5a70c12175417887a48983010405284c08b5309cc13881d88a7b1aac27d80608a031a2c6d644fb89f63adc75a867f1cc5026601c809889f74314733867b0d1239a226ec5910b1213da263ce1f1c4215a46c244b78afe131a24cc14f0a4d0ff629d8500879723d434a81a9148d0e5603e872c86db1d0438c42b980fa0ae21aac1870316182a170c5bb07f90afe15f8c951d1a0e2c74942bf857e324c1c68e8e857f0e24170426197de306c5f6867b17e506c636a86db08f1013e15f804e82af1c4429340c382ce13b441f405f8a9e386201bc7bf006e28742968a27057222b445884e50a1220148bc86ef0b52204c5ae805e806f030c51084dd144e0ae401b8ec91026205c5ae88070e4e1bd47c98fac806f030c01b8a208187289c0ab8983018628944578e03143606c427c8b5910e63b142f941b189c6030c512844702ae260c51382b921de21ac325865313d2174c50f40c382ae030c4c141578a7a289c15c88af00aa139440286ef02ae18ec3648bc0806f289476488170fca20543f5881316ba3cb429584dd092201544c188ad116206c451382b91f2a1c9c0d3872913d2140c37c86f7143e192c32780f50ba63bbc50e88c9143609848348623079a0f2c40480370cf61d7c24c839506da01d20d8c9830352126c4f44055944a015428589e880ab2894226828720ee205c40f88070fa60ccc18882b90362042451288af02ca015450541b196f6286a0d0cecb09f622120bfc4e50fb23cd2061c891144622bc33083eb018606a44f440d384e6034a0abcb5910e63b1403e8f3502fe286a040c1bd016e068404082df0c2d02060de80b70aaa1d240d080a309e602041848fa50caa216419581b102ad06862aa8749037a02dc41c830900a9055e29f8897096e2c8a02ac44d050e1554153802700fa139483b881705be3e9406e8807246a288404b896d0de613cc29f86c90be2015425681570faa05840d782b681030a9c37e802702ea0c247d2865510b20cac0d884890a7e0d541a7808111121cfc5a786e50dce1b240d08ebf09591c5e2fa84e71e31059e0b3871691bb024488e48db902241d2417c1b5149e28bc37d882e91b3052c8bf48cf82ea0cba460c77f0882101a3b5c03b0b5e0f243b548bf89361152437c3231321216e05780a5037d214e0ac8060909700ac059c0b31e3d20ee1408f4504f920c642d8e671cd219f472e4801800e19622dbc5b50b6e3a7a3e1c2ad1c651db63b68e0b055a37fa3b6c2b3055239ca39bcc9b101e3262392cee901bd19760f781f304bd063e0c7837a8c5b0f0c0d480b681ff03fc752802a8b3b077c278883a8a931b241db451d8e2a099a27bc5a109e9132e3a38718899303fc5b744c79ac2) (ReplayFast.packedGroup 6 0xd8412b80a30b02236c8c3874900c2440c42880170102184c55f808705fa09ec0db8d9b055a36aa0dbc19f0d0627741568db2833f318c08b8cd2810f021c0db418182c213ac00c82b7107e05dc43086fd0e06060413183610e2245f42cc882508f90606365826f0c92303c1aa808082af41647bf80530b96465c7a381cf06fe05540f7809702ce067c114821b0302130412d8255018245cc1958bf10e4a1c6438f8ee90102213c0e68c0f0a2e1bfc2d08373246e0ed40ab80170f860ab40888d18898306040b084eb026e02bc05680b104c60d8423985170dfa1bfc2d08711118e0dcc8be9237076a16645df847c88e71c6c0ddc0a3157d067e0f7905902ce3d1c27580971e0a1344260819f026e02b40dd419f9e0a41540cf81ef0e021bf438186ff0ba2233c60788030a36440c2398be08a37182c04044c1a0b23d1c04b8f0503de059c02985cb232e073c12d8255018245cc3118bf11dd216844678822812f130404b8f468983011c26080971ee1137e24484d10c4605cc42581be8983011c2608f7f012e0d7a260c4c1012e2c72260c0970982009c80e853f167212b426f80c28983091412f411998aa253c08c8cc4896f146c0aa83f08357164436b81aa871b31dc1c3838d18e9122e7178e2d071231e21d7c3af003a122c25b8645190112de1c3838d18fd122e1d7848b0039073639a832e839307240e6441b8e8e106a245ce5719060e247264457880608ca0e6c1cb039a162a20dc7430bea018220ccb270e911046040844300fa239420d8784875301f437842c1889210fc47240fd875e03f20cdc1a9080d021e0ba909300561f3404381368327115c00e40a183c60202031c5651c910116123872a80871974022812b045a08ac133825f10b61304050848b048e090c137827300c6075c8db8411032642f40af8ebd07ce010c37e86c122f5064e0b9819b17ba13c40c98b270e92303c6e541938bf60b02031c22b04ce02840228779075205cc247822d048a091c0c9818521da018c160c5ff096e1062031c12b0fc2018c88e82c11ff6077c8e042c1825611fc08282c082b71e940e7815a90c30dd45ed485999c232b48df8cd888ab11546e1484f98ca34846d54835991638d408b8cfc90530d8410185fb0dda1c32279c4f3003920961bc90428fef0da43fb47fd841e18e412f47dd9126319a39bcdad1bbe1a346f3472b8c66097a378c445087228d2376c24704bd1ade2f085dd084119566ec8ddb0cfe368a280cddf0a0237aa1dbc70d076d01ee24d807b1181109e301801c872b0dfc1ca84270b4d0afe15f864089c313942708a46892f023c24b464f84d21bc21abc67f06ad1916725838b1cad18162e886c117d1175633a902f08f9159e2b385fd0b41159e2b385b30b410ec61d8801c88571cac472842b0b4f01f4520446588ca00722bdc6070b4e3ccc313410b98fa33bc0858d2e8a5704f42bd8080878309bc12e4137826e0f02201c40304d60f063ee808086e31754897433382ea084a195c019014a084a11ac4730039084e25483c082af1cdc64b401f84be007c0ab41c190f6390207ec38b00390226044801c81df0dc400e408181fa195403e80ef1322020484d8644810303bc327808081df03f432a807d10fa020418480ef002d05962f885f510a2007207ec0fd0102193c03e80fd13220c6c0408605080a191481581710f9221540b280170e720ccc121828b055a2c040d181c10f0e21d439486830dd905960408605080a40ac42a8f7f10b23df427089af003a1bcc10182130be208d207ec07d10fa1adc040c0810e0601f44c681a9114e1912040c081002e0c2432a40818caa020403e898d1efe216429588351321020603e898d010206a4322408180fa03f44c68fb90ffa1954195816510b23dfc00b8081207d059603e887d1f4a059400b47fd81fa01f443e8309002e0cb40b244ef89de00723fdd11300391f4e1018016880b126c2024249849239fa3bdc07d13dd126e3e983c300c206a424d877a8fa722ac030478580fa28ea3aac07d14891c26356867b84e6098a336c65d07de0cf20aac48902aa3d0a330c6611b020ad46a1466185660ac46a640938126007232bc657222219ec3fd4641875e007231ac07d143d18be28785210e39185e6f38ddf070e37522e0c09700391676135825c8b0b40bc39687430b8219b22b2cad11b3d155e12381b0898b0d8433388670c82440424186e70a1e16e423c824709890b7e38489d70652090c16f86348a67080c11c42df84061d4412f40fd9f7229b407e801d05be0f0c2fa84e70de621843e9831300fa22fc19942df803a0b7c299454386123dfc00b45338a663ee40de80b68a671bf407e85331f16194a299cfb914da03f400e807d0a6617d4414831308ee42a451d8343065a3a42299c07d0a660074273847721523a84379885f1d8a150c4728a3b216a155a2a1c34316a2291a299c6fd0b722092285c7410dfa3e2c013866081fb20e403e849b0caa03f40da8fb900a903f603e88af024502ee1438e44803b03f405d801d1f7218ba07ec0fd0a65007607e807d1462161405d87451a9e02ec2b281bd003a1cb205dc0bb112903f605d807d1466142c3178543062603f450d45438a86185c2ce88c31109142e2ce85430c2e142c442459d8a86185c143859d017601f451988b5205e1adc36487fd1435)) (q (ReplayFast.packedGroup 6 0x3dfc23b90b51056439436487190c861ef2091c18300c2237c091436b81de1072084c10906d5108e084842286ff04241bf41e5821211f2083c109020d050608481e481030504040413d827a020209fc13f01010d561aa808086a30d44040408d811a020211ac2350101020e04180808127024c04040cb81960202208c46d01010ed623580808767118404043ad88be0202093c127010104b60968080826704cc0404125824a02021d5c475010104ae0958080826b04d404041318262020207cc0f9010103d607a808083c3078404040f181e20202079c0f3010103de07b808081d303a404040c181820202063c0c7010104be097808080ff01fc04041dd83ba0202045c08b010103ae0758080825304a404042498492190203dc07b0821063e0c5818e81a707cc06943a790d220221d2c8690abd0e462988390874748b4234420186c208021d0c50d096d0b8635e82e0873f16b42db439d8c8e24d21cdc673177d0e661b084ca86db0d841b6437f86fe11fa1aec37f06b90d8e1bf836286bf0dfc1af401d876600721cbc3ab00390dde1d6801c86eb113c00e4373873e00721b7c3a100390d3e1a7801c86a70d4c00e435588ce00721a8c45b00390cae1d1801c811b023400e430b87320072180c39700390bd62fe801c857b17e400e42b786a20072157c60100390ab61d3801c85430e9400e4297873a0072041c08300390936275801c84830dd400e423786e60072108c07d1439078e03e889e83a301f446841cb80fa22f20dbc07d11a9067e2cb8210833b04e414b419783e2193a0c4c3771e11060e0c180610e8618b20c1c1830e32191c46f849b080a01843c2902f0902110c0f285d51bbd060e03086c90306005c0c483c30a76237c347818083131bf47c58477032d060e23b86c9030606240cbc4e5216a0aba0c4c07d07861cb432183090dee28920c1c2a7004e1bf429f88cb101a19c40c0c4811b690586121830482af0074238808082ab11bc00e40918122020209dc6f50bad043e2a0864720fd0436231801c8217042c0868111022e32ca086cc33021a3112080c19f1b510346345867d1c7d0256087808782760202018c09700a6055482c8f470b96465c0438031093a1b547bf84eb03de02540ce877d09a205cc150802b01a2098c311870f108a005a068c0b3049a1bf4387873b0ba208dc2f4853c812b040404b805302aa41647a385cb232e021c01884eb01a2133428b871d014602548dc40d1812e07bc02985cb02aa41647a39197010e127401881010452086c068815704c61b540c0861b076a05820c0c09703de014c2e5815520b23d1c8cb8087093a00c40808229043603440ab818302fa0e5c4cf8b210b1e14f413184eb0e1e02cc2b4874908b202541e28abf03ca07240e58bce82fb1ab4429415784c636d40ab85510c361ccc0b0c9090361055e0b0855681a3055c052812501a105861b986e70bdd055e12a818304361274114803103de2f3c0ab802102c206c440689ab02663f3c41d865f0d59058627585b3026603420abcf7f09d600ac31e8f8f01562fc48dc8abf0e1e1cec1b989130bca14f2080c09700a6055482c8f470b96465c043803109d63dfc24e81ef176e2f9c0cc81970e1600ac076809d04aa03048b9862317e2233c411873a813b098c13281368063127436a81ef0c66096c38984b90ba20dcc01887ab176e2f9c83a8197026e00ac10d80ad073617ba018c49d0daa07bc25c83730c66174438a825704b600c47128cf7013a040410d8e4282032fe464382371c42267c12085e51cd100c624e86d503de12e42758f7f0c6617442d983730e261c5412b825b06c2055c10d818302c2040401841618aa21b9c26c41018aa607747ec84d9010211f42f2872103a209fa018c4eb1efe1b541b087150e2612e431985d102ae16cc1bf816100620dbc00d80810e1620d400b855905560402018c2e70e261c540a288cd23520084018808103ca1c84185810680630dfc22d812d0c262afc5b48b9917122f7c01882bc82c30cbc6078827193a3a54683874f1c45055e0ce877d046e05d415088cd235617a41978c0f00c23a543418e96810f014c2e591971e8e05540f781cf010e05840ab871e82c305f428b87010c0a0d520abc157010e05f40e7905900a6172c8cb8f4709d605540f7836102c20e7c17781b7101a1c6c28b85ea82c341640f7815706c2096c0c08087030e058402981f7012e062425a80808313042420885f718dd055e043905902c2073c02985cb232e3d1c275815503de025c2a68fc103c6055c040825b055a062440685a10ad20c0415b810f0c6202c423942ad812e07bc2e58f4700a6465c82c8f7f039e021c0c3815704b618cc0c081e30102005c2a6817d02aa0bd45f485d10d8618ec2c182ad023a045c67c4181810e061c0be9059039e3dfc02985cb232e3d1c275815503de060400786030bfa1c7c38d84b901462fa436181c1002d0606043818720b2073c02985cb232e3d1c0aa8181065612ce02985cb232e05540f783610e3e145c1aac1890b410cae0a98fb70e9241fc0dbc63303de028c3a481890b3e1604259876521990606428902f1f82078c030808107522ffa0abc7190e3e15a42b34087a0b205840e78f7f00a6172c8cb8f4709d607bc04b815700320dd441f82290436218415b87d1084a060438f871b0c66) (ReplayFast.packedGroup 6 0x12541a6883318b63d6419a91bd078e000400380be83ef181c407849506c620cc03e8c5b1eb208543b541eb98be3154615811904ae314c6338137067a1a9c03086830202104c13d860b05d600dc0f587a10f321f9c8de80570056065e8948106823b04dc137860b0662315208dc2432109046607e833b0232047404041158236065c03080fd1b5a228c213821d1b0607dc6f5863f022a08fc12ac335018e10b210ecdad01fa08ac1028c67023a0e240408dd501960cd20fbc6210cba046c0cb8061084e17ec45180fd03ee099c10e823f9baa0e24633822d1b850876026880d06c5046e0cb811b00c218fc359411b832e018407e8dad07f618e408a811b010210b430b8092823703f46d6811500c20fec31c86b11bce096c0638d8302360b6c0498d8f04f2044a08dc3350c2d045608e81150236319c3678d22832f1cdc07e81971bda1a146d641978a02191c07e90fd085619e403d85b90bba46540cb8093033b03dc09f4197889a10e422288e3033a239207ecda3043a35f40cb8dcd03ce1e443b1823f00c200fc1438dbb01fa08b41118c5d1b16016c03a40fd847e01840cb8dd701fa17d4049423f843a095406a4197843a09540cb81f584be0fbc12e419784aa087412f8197233a317411f85bd04aa08746be825d058a013416b878f066a12443ad8f5705ea377c38a830f1bba0bb42da86d303ea1ad425c419784aa08746be8dd70b5a097c12e82d70b860fbc0268335047e07ec3c78f57012e459c6ef824d092208746be8dd70b5a18cc38a81971bba08dc36986b508f10bc61758036847f08746be82b3056237740e78d4681fb375c62e80fd1b99087610e825b078108766d182551b2e376411f821d0456362c6eb840905e108fe12a8d970c1210fc0898c5d04f609e46e28d8b05d608fc3d087991b76189c1148dd6887f0f0412d8159045236ea1e0c43f044e36ea12ac255076614ac21f827307210ece12a8da30a560f041988dc48723095c115815884ab368c12c825508b209cc1c883b288b3044c22c82551afa0ac46a3818b1b75116668f811304aa09646be8dd9051e1e247ac84591b1646fc6eb822d1b7511661108dba887f253c040442d8102024c04583348767090c1d944098d16176a1fdc7370d6601821e1c42700c10ece01b825f1afa376419883090b62371414787930eb2189430382711bb50bb66cb82ed1b610e4632a89631b521a2c6f4433b98563154040811b18b9046608c808085ff02a42bc4113822604fa15ec40304c50a4e1d9806082b30564108c6ad00c1075649c81c585fa00da0dac0ef06a20dda0cbc397012e00720aac10d0ff504ee277810d0ad904e6023835e820b13bc1e140ff83c21162073cec30af1038604986408177080c022409f8b3e065a01bc037036a02ec03081390c6a027c3ce87450676119c3338fdd09061a4c2ca81550d5e1ac415e8750817700dc0da809f0f3a0cec05d86350a761d0c33a8180817700dc0da80e70d2602ec10880e1013e1e7419d84670a761d0c2c2872d03020c44310864b0b56211c143869081cf00dc0da809f14da1e7205dc037036a027c25d879c813f00dc0da84670e46027c05d88910a72043403087d90d26303c204863501de3064789864b01b61ca417f81c48177027c01b81b508ce084407080bb02aa064c03089570c69038601b81b508ce11142168061027218d205dc0bb0e46303c19780e700c2038472240e7806e06d43498467027204ec441863481c30a1c23340bb806e06d429d87d8813f00dc0da8467013e02ec0ef8795139e11bc1088343087e3734073835e8177027c391832f181e119c01b81b501c218d409c8061089602ea070c037036a1a4c0b88723181e119c1b4843301c247540e282110f061e1c44887f510ea2dc4030409f806e06d4233809f0c6a0da4082869301fe0754108823d91220182082c037036a027c31a846703be0414108889112ae0182082c037036a027c31a8467078e04243a38dad22fa0e4423740ff8e46119c3498c0f1681027e01b81b502720184212872308ce0c6c143809f065e018a04fc467006e06d409c8061050e114410883fb084a0cec0ba81df2126041414984a903a61584291809f01fe304c23783431b42039e023805116cd027e01b81b520ce077c0ba81bd0b5209dc6c884c71a2e027c02e80e7047900de2aa8036884303bc1a8842088df01f451043b5876a3bf2236c2350c8111ae11a806088d319a40304467806e11a40ab83ab08ce0182234c0a12375119e05084f11f0614ec3ce856d12ba0eb431a446181960e721b6c07f011605d407a821281d303a410940558b8e0d8a01bc1b508c2015403e803709ca119c5108ec906da205a233c50b00a900de0da846100aa0cec03e82b90f3a0d8486e8b3d0a121a4c36485f11eda00dc51084ed1efe12b444b84b11d821ec470a84b311e500de0da8ec91f4a00da22dc17508b50db64038f9306d9118e27980930331117e179845e88c306d40d4869303ba05d422d81dd036a0ae43ce845f167a1b241794037806e207a22fc17501ea074a22dc32d08b303d40ec444f812604fa02ac07d00a9110e7fb8060880b03bc21043c382ae15b20c1c707005609048304123849a0d3c25540b7803a2f341bb4061830606f405b8061030640fc03e8a2502460f0c46f8061080a01f40c18309002e)))) (q (q (q (ReplayFast.packedGroup 6 0x172436a802703da150415680c507c612ac0b38085001e1c3c125837b0362067c32586a100c2456c424828712c900d624487050b921b5401380df03da150415680c507c612ac0b38085001e05dc125806d00d600d478a8767058a00f413f40358a821c1401381ed055a03141f184ab02ce021403582ef0912172436a800f0e1e015c05c84e704961b24377885d0ee200d40d886e90e66067a01ac4250c8e0f1c2e785e506fa0af408f8035152636242bd8dd2857b36346e78d991bc216bc192400f82ee191c01388a1074a145c00785eb06f604742f28766855b191c131429f87c6098a130cd69055639b2125c6470196098a0f6c465021a037c08d888b067e1d220ddc14902d9048e08787490e31046e329803681bf150432381ed0236222c06f81230496046c445889d03da11941ba86bf1142145c23b8647064215043718ea30b763c4408e411b83da092c0dd824d1e4a046c382420b84863cf20ddc1bb0e0a046c12541bb83da092c2a086470376082c1fb834f1e49082e125854107ae0b0c79241bb84961c3c0f6846507b6082c0dd8f2483db092c0f6820b829e46a20f6c24b03da1c0c84241ed849622840f683e307ae082c0dd88b72109082e12585c706c6004c02982611e7907b60f688a1053e092c35f820b0a82009c15684890db612ac051874d05b61f3a156c24b057a0ab43a642bd83da005c03088a10496028c2c38ea31e4a17d437c82bd17260ac45dd41ed853e387420880170496082c32382ed1e4a099c1f381ed0aa605042a442ed8a820b0e16184aa853f092c35f829f09da1b8a16dc74913ae4212162c6a108260dfa14fc24b053e1c3c25f84bd0b921c1415e814f05f23cf215ec64707ce099a14fc5411116226a125c0270495082e013820b04971374171829e84174214105848904960b0c2bb426184861c12125c54d0a82191c1f183d705f6098a105cf250a9a15043828261077e1c04125820a84c31c1422884bb1122191c75186f90cee099c44880610a9a150432383db04c213ec17d870f09323cf2156c2c302c10a8e01091a901d9012e0258578852302842b7427b85ca1704299423f8b42149a106c4310d7e08320d5c53b035508ee434801483571d1c1b08399035618dc1528829023908de3a38060843b0ca401b421583c203d432e84a9027e01fc015408981ea04f2011c7071dba162c0448182802b008c00a8579067907ae121803683ab15b407e844b09dd06963a383ab21f9065e123861e82030d8432e8100828701841728203183a08ec06a412190fe00da08cc839006d045e32380cb111d041e1b383b082031d0426240bf8e060694121887f230102c621580fc815f11242d340ad846e0072017c04d049d001609b80050cf636a2002cc55198a00bc0008005015a099c10f85ed1b0902b60028c55023204dc0568d850162095c6ba860f058a050c0f382b11b5636846a283e1039d02b610f859c800b001409b80ad040a1672002c64b000a01841be8c55032e08ca056c0050c9601841be8dad0232000405681570c8604dc3a480610c960df4319833d0b3e09d459340ad8afa170c10a40058002046420882351b5a1a9c35482670afa081c1028334800302bc08c8001017e04840568101000a041c6d38d850cf21fa4354857b1b49041e33c811719a2330422a86a9047d02be002821d023100160568101024202fc0008119015e1fa408382570162045c6618cc1000a17643a4879b0e46191c410865b03c9041e05787e900c202b408080bf0002046409b826306fa07ac1038cc51b4e181c3a48107232a177c148410786e60d246d040af800201840568101024202fc0578257050e02c2057c0bf040a081c3f4806103aa02b40808121000204642128137067a098c1be81eb015e2e7c6c28cc5180a041c02d85d90c0e00c46d083c90b5e18ac18f8832820f15345c7810d232a17842ef83bb0ece041a0f5c1170cfe33420eac11903d602b40ea827b04c6130c09b87e90e920a461378b2684f702fc0ea8205040e02b408081210002046433c87e90d5213cc2768363152615f408b8cc1047f15ec66741d58232075410ec6a70fd1075608c81d503d7158c3f441d58232000405f8121015a04040ea86470845075603082ad03d6065e12b80b19b2236143d98cc4815b02fc08c8137067a104c10e869b0406081412b87e904f6182c14880b1015a13bc32381e4815b09ec34d8611082602b42d2823f1f8619dc2f383b081630f8401840ad83aa00dc05682eb173902b620982bd015a00840cb40ad913a1a6c20982a300561b1405680b107b2149c29d81e4857b006c14e4291826e1a6c2098647021108fe397873307461854181421d8cf604da090c13704f21fa409b80bf043e000408c8101057a09ac2e286a700c2080c10281eb1b2204dc035833d04ea0864305812105e108562be81f787c20cd20f5c1170d06333a08ec4fb0d56018205fc13704ba09ac09b825d04e6040405f8d851aea099c00087e90c1e050c38a8daa817f04dc12e82730202099c0008117197e33043f480050f2e1e2c0a1871519a90006000811d04b900061018205000202fc0f58c5104360a4205fc229052100066338c6104c6315408c8137000209cc35481010cfe0182000cc6104c631546158205040e046462f868900c21a84201810118a207dc248807d101e) (ReplayFast.packedGroup 6 0x47412082b904b2042a088cd9f18b2044468e40e7823a00b41b9836f006206fc0e181cd03ca153c339916704be09740e785c3009a12248cb80e6839f097c16b825c839b1a6c12f41c3806206fc08e802d06e60c041b7825f04ba170c02681c30f8e08e42bc80211df207943539007030e0504064827b053d070e01881c281cf168407341c38fa209720dfc3e107c606fa08ec1c3005a0d541b9836f052e00c48b38233039a171c0e781f71eba128c0fe825f04da0474387846320f6137a0fec1cd0b8e00b41aa803106de070c1b9823303ee3d748b381fd0c2217a40d841fd805a070c1b981cd046a1c547b0806083ef01340f441cd805a0dcc13d802d06de00c41b982390466070c11a80610602005c0f4866103ee073412f41f7802e35dc16b804d210e403c408923701462b3a0f4c40304b9070e018813304ce00b411a81c30b860974319833d06e60dbc3a4859f046609b41348418838700c4016836f06e604cc0968267067a0974119826d0902090c13481fc805b00c40f4821b049604cc09a812d1036097419e82670b8607dc1ae8051048600b40e186a7046609a430e81fd857207f2016c13304ce07dc02880130b860d7419e812d005a14fc1308acf0fe606242908f8b053d098638a84ac849700c440d824b03d2108c1ae86390481092e0f48031049601341ac88430845086e018881b055a0af4018821b009a011c15d421b857a098410d803103ee09041af84891dfa07dc0f98267026208cc27687ab20ea2f9c1e9802a855b0af40f4803100c217d415681f70586108c77e8267026208cc1348da50662371a161c2ad03d207dc02a8122857b00c415e804d04b90af60fb825e8577070c22b42ad808e01340f48031103604dc21180f900590a7e00b882f07d5043e3a48055021d098600882608437086c028826183ee00c412580c104cd092e0fb8240843701440fb821b00621e8a10dc05103ee086c120c031103607b210dc05103ee1464018821b07c61f6c098835f066a197411c858905763f140b18d77002d086e02881f7041700c413341f78b8607da0fece0d1a0e34e474a8c9d013605fa0f4c03103fa018440d8097041607b4133825f018e0ed409981e8841700c440d85c3066a0d74009804d00a209743a58dc90a3a005c1058d6680ab171c02a83350dbe003a0fec03111220d841d581ed84ce097c02682fe83d308cc0e6c26d06f902b617a80ac828b05142b84179835a05e40a88edd064e421204ac0f9012903a62a985150282032c1fa40318406003c01840898a2200da041c08901ea0304254813f010600aa00cc01901d10716398832e83771c347d6419f8c820e34245407d80fa13820cac07d0ae9026603e809882ff01f418640bd80fa02f20b3c07d05ed057603e815c82c301f451f414780fa291a08fc07d1495046e03e8a4e822f0e4404a40df838a20b417582e91c4d002e0058086807b13bc2748362806b061c8fa400f806a00f400786470bf6198c0ac403d806a224400785410c8e009c01e84dd09ea2d547b68147079e0a54230835b0b9616f406282b70e0a05648e580d381a603460578053828203f201ec00f0c8e009c068803d11a60e741df81b100aa014c133403d806a003c32380df02b2197c323800f01be03340658541006a224401381b1002e00f4359870f02b2009c1218839114a0c1417e88cd028223643c68277010a07a483d40df819a034401a800f0c8e009c2dd85a111421a7406f86f90362046c1b183ff02c1037e32382471fc502be21980ae81a300d42138035001e191c01381590cbe06c4323800f02b20344382826d0b8208ca068c0d1019a032c01a8647001e1acc38788910a82009c1d085c109e61034320801d07be133412085270fc623640d681410331034601a800f0c8e099c38485c1012900d601a8647013a005c030800f0a82037c1f883bd077e047c0b3811701a1059e2dd85dd1f8615fc19f803c823f018408185c10c81040e1438d5281bf191c20780df0c8e003c0ac80610b8e10d404e80170a82009c1438309006e1c0c4458243111e028c1ef8527028a040c6a9834f1d46229419f85870ced037e323840f002e037c08bc22900da1c1206fc5c7086a027400b8061001e191c01380d105c21774450919508f6028c195830b0b0e1b8c2bf86bb09b206ec1438ac081a33a04068902d1c71027600b81170079003e007801700db0c240f5406b8ad2000202fd07b033205cc04e405783fa1362007c00f006b0b8c08d400f8e0a172400781ed0c8e009c2c38ea30b42228401a8891097611442b48061232a276a01ac2ad002e1c142e4800f1d461b8c35d8435006a092c36481ed084a0f6c02f845309ce015a02fc705040a009c2a085a1081a228412581ed01be191c03080a30e9246541bf83e709b20f9402f83790e7e1f7c46687e3043606b40e640358c8e150438281ed001e00d42e486c9004e3a8c2d0800f03da12fc25e80df0c8e098c1f3801711b201ac03085f504c206546a482ab1b6501ae323826307b622842b1842508a6136c25e824b00af00f45b6817f0b4e13f43bf403d861200da01ac5c91d46098c8ca86a921c1003e2768647001e0a7c44b400f8a8212240f68705004e172436a82ad018a0f8c2558167010a05dc007803d006a1aa48ca80a321d900f6013821702cd00d601a84890e0a)) (q (ReplayFast.packedGroup 6 0x2c634b8060815f199c03040a78cbe0182052c66300c1028e2fd8060813b17fc03040798d4a0182034c6a300c1019e33c874880af015c02683e90cba003c101804500ca178c0674065801e01341f4870d0245015e2ff85fb0d520e9c007404d8c8e22ec0074047988634c41c58d34807b027432380cb117500be0f48232804713cc0498376803f082c1fc401b86f203cc20e4001805a039c018804500462434393802d01ce008c486801f110e00f4018827f050a011c000801b005e004c02880cf002e0a746a8402f9eba0d8c17a84f6803700c4022801b005e3d741b1853905ea0554128800e805f00b4018804d04ce191c1ae832b0e2a15aa00dc0310036013402882670c8e0d7417a84270afe1d246b3870d002d006e7ae836305ea109c23c87490d7a2282000c031008a00b40738023121a00f400d80010026015c19a802e80af01541a7402f85ea06c2000c03d003e00c4022802d01ce008c13f890d050a221c023801b093e0914000854d109a00bc015804d0a390006142890d04fe015c3e682650992000407880d1069d015e2538209002e3cf415c87a48037007c018802d004609fc4868285110e00f4023822f048a006c256805104ca132407881870f2a00041a780af01f900063e6826501e205042bc8000803700c401680e7003e008c13f890d110e00f4122801300363ce419a832b0215006e00d8163029a005c15c876c808f011c150822d0ef2015441e866f002d00f600f8031046601e404b402f891201a43b390ed0b3e2c82011c0230aa6007c01680e70062011402b823300ca013401781f50cda0fbc06283ed07be09bc38382d900ce00f42fd88d7001e20a426e403d80c2039c8ca90ed106200f408740678e0e154c19580ad0616060c0d6858c805f015c032804d006208cc01680e7066a109c017828101ea02942bc402f80c20cb4122802f0af220c410a874880af028c04b8489008e154c01680e7006201140fa866d0a8a09143838079045a015c876806708f20eec35d86c3067101e601680788147011c01680e7234e3d7403cc64702b1008e00f802d01ce008c051804700f1028e01881cf0486028c1174065805a00c4133802f04b9008e00f8031004608bc03280a703e901960188023045e00b403280a78486028e01b82e50ca5019611980e704ba0a0402680a5066a15e4213812501f201843ca80b0805f0964137800a8047025c01880230c8e099a011c02d01ce00c4022802303ea0fbc1ef824304de056420f822d005e015e24f84a105a900be1a7866d09120cbc2a8859f00ca1f8c0b990ed00ad008e023802d01ce0cd48b7809305fe0a0200fc02d00620434017826903ea025c018802d021a00bc0118275005a00c40868269008a086410b802d01ce00c40fa8335080a073c244825d03e2007c05380c10156028c2a68537109a199433581c481470504089401f81ce07c423c81f5066a10140e7825d04be00ac00f849309aa028c08e829b0289047608e8513036212ba08ec03708f2054414c8652814705340a584a70ae23d3c197401f83e211e40e781f5066a088c213811d159e06c4051801f05aa06cc85e410d809a011c074c25d04d6002a017c023005e07c401680e70062011410c821708f21234086816b02f2064c12282590056056411181570292052c0ad834b07da12fc2a684cf099a03a45d4415b805605347ae815b02c6005a0c9c1cf03ea0a0c052859b0af204945f34179805a08940ac83ef04b245bc141416b806201140f8821908f2123410b802d04ce0974122824304d6002c1108157217a07fc0bc800302d60e120bcc0170c8e056a0abc2d50afe1e9416640fb8126021a011c02f005a039c0188219042e008c13a8269039e09740fa804d066a101407d81af0156055c13481cf0aa62afa0abc1f10432168207dc04d006201140f88479091a154c01583c5035a03ec0ab84a5047d055e19a824d0217465c79840fb894e1b640bc4023805a039c018804503e2086423c80fb02ae1afc011804d008e042a011c21703e200c401581bf10161464011415781f6086401680e7006201140f88479021a229c0ab8193008e08840ff82d4832700c401680e7008a07c410c8479021a055c07d82170326008c0df804d02170974135810b010d06fe0f881d7039206fa07dc0fb048a0a0a0dfc1f1071e03d4135857904b9008e0f8803103ea0d4c122826b0045064e453802d01ce00c40c9822305aa01440ff8335048a07d20c9c8a7005a039c018804503e2086423c848d0aa605640c9829d002606b41ee8334832700c4172823882af085c2a981f101ce1db436380170986135c26982d3059e088c028822102b21ea400e8307066904360f8802d01ce1682017c1f1005a039c0188045062200bc10c810d0572164c453402f84320c440f8802d01ce00c40228479021a085c607824305fa164c14d802f04b904362cf857281cf170c2de8158813f029c2bc401f8912007a016c0e7005a055c0c9810d0a9a0dcc1b780310eea01141198239002a090413d85c3002e11e429d85a1091a06fc12e81e9048609a404f856903be061c607889b0f4906fe0268579014e199208ec4a3094a0b52073c02d06e60dbc01880e722d200c40738247023a00b41b9836f046606fc04f85c30481027e0f9809e837f039c016836f06e600c411982690486) (ReplayFast.packedGroup 6 0x15e06380808053013401e852f003603ac078802b0006013401e88e5001e024c279817317ce18a42318147002e054c874401b809a003c00d81a50235006e026800f03fa14bc030836d000607f400781511fd221b4014846b10e21fd4472852f0036169c835864b0df604dc063800101820fcc28981a30a8e0c240a38315002d00a6001800f0a5e006c4728029072a03f2014c00f027e04f402080828037003c1498029027a01040bd805703a6148c00d4061809a07f43bf81fd001e01842d3829300c90186031836909ce06e2026c003009a276403788e300ea01842038063085e0682030c00300ea013403788e313b2003c031842f2346204c5ae806080eb03d4001804d033501be07c8293001e0196048813e80af05ec109404d801e01341498057027e03f421d809280af03e4026c057009a14b43bd875500ca036c5fe881322f10196031843b0341015e026852d001e03d40a880570eaa243c0314057801e03d42548293005211a409e80410f8e2dba026c4290a5a003c02b80db009a11ac04980810172157402684290a5a204c40a87ef0fd647ac77d83670682008a02bc429077214b4007806309c62d441b48813102a205c3f787eb100e100402b806f1df60f4419b83430c4201940988075011238547c98f6c80eb003c031805708522d4440988150fd614b40378efb07720f44032813106d21fbc2008607068e0d1402680e5001e189441b87590ec21eb403a828918a90226310865d001e078c34a8be709da031c060802b02ee06640b480170de61b34377406f801e02e4032c091026d015e271813d0172015a031c00f08d6113a030cfe902a1015e5a888170fca20543f588130fde10ec29683b9009a41ac1e880db0c96188409f839302b101362e98dbc8087000c306403d801e0692014c00f0526067200fc53f03e9003e007801f039e048200fc01f012200f40148233008603a406380c1009a073c108404d846603a40079167015e1dbc065826d04ee037c14c81bf005601bc15f4043807a04cc0f4403d8406003a014c091001e00a48b3803d035e08fc1079134807b00a400781cf02b204cc45d4029801e00a4092833d01460362014c0290cba02c43e34029801e080c051809d008a11e200fc1cf003e1974007815f048222ca00fc65d003e0304063802b042e0244067800e803f003c0e788ba801f005c184803d01420774048800f002e009c0f5801f03ae073c0d9813300620ebc0cf817d049a192c05384e7066200a4294853f01120a2c0218bc9023e1ce434a404390aa217c5ae8ec50e52156c08d402980060cc42738027003e06cc01881cf03ea1b240d886ef051221543d38b5d1e821ca440e89d9023600a408f403d802e0c240e7800f004e07ac0eb81b3024a087c2df8281014e034438c890b0469007e05782190dca05e2007c653014a075c0e7813301460562005c25904e6002a001c6470a82003c001801f0086056402682030ede08c41198123007a064409d403d803e00f400180430205013602686470006010c0ac801f0a8221a4007803d0d1e1c342f3805707e218bc033810309de0e5a02bc6470086003c462805504f50136323800f04061bb2021c869001e010c2ee804d01761c32026c6470a8221a4001871f08ba13da021c003001e21a4323801f0a8200041f883bf16aa1c34101803d05ea112c14380030c8e262c00782a7078e018c72c8e5b1bea181c40c81e6803f110c11e80030c8e007c062800f118a21a401e804302b2091c05380a50e1a01842d082f3052a08fc06982b68087003c10186470dda028c3238869001e000c030845d0b41000e02180650005010e021800f0406013443483e90dda015a032c869001e00f414381aa80c7393c6f98e51051e16c439e405780c60332021c04d07d2003c10186ed10d2019402180568007003c00180cd85ca01341f4800f04061bb4434802d03f21c342e687b480af01341f4800f04061bb4434806505ca07e2001c04d07d2003c10186ed10d2000c031806500870bd402683e907b600f402b804303120982031c0a3021e090a001c00f009a0fa409082030dda1efc0018869019a0314212845103561cb41258063045a010c112828509e20824042802b091e20f4876870c80c70c4c0318269019d019633c8064824719e4091406183760182080c10100c106ae0d5806084c319e41bf41098cf204220d2c1a500c1079633c81e484a30b9c51e4037854600da05fc0bf006d093e33c9194849b11b4030424b8cf23f0a123d1cb00c1090e1db8060848320a4030407b8cf201ea11fc7fd00c108d643580368443125c01b4219806e0b7c03040c9806e032403042158dee00da105c39900c1082617388ce840319e41e541ff95c601820fec32300c1036606c806083ef233401b41f5806e22e403041f3867e00da0f8c8a7006d07a6421806083af00dc45b8060839f0d8403041cd806e24f403041c98bae018206ac0d500c10716100806081db03b401b41c39eea00da0dfc2e7057106ce01b889900c106be1528060835b19e4498419393ae00da0c1c6791e8905e6783803682d72d1401b4163849e00da0adc2e70539055e916803682ab19e41ea4151975e00da0a4cb6b006d05163fc8036823b1c0c01b41138e820182087c6a900c10436350806082171a7c03040d18d3a0182065c69900c1))) (q (q (ReplayFast.packedGroup 6 0x1094009812f006e00a408680670f2a032201bc013012500d61b580ec8043004c1c384250be20d04070400f80ba0dc2002c2cb0131000e001801700a614ec0078005061205aa002c003002e0014184811c800b0014001801700a6003c024853b00de1c7c0108309006d008601a801709e21534087802104ce081c79284350dc61aec0208ac10452089c1d7856900bd01060b681730296136429380a5082a105c2058116800b000c029800f006a009c024853b013e01342a6806f09122d842bb870f0102098c059800517fe030a01ac031021100160c3818b001e000c00b804900de0c2401b810f0009003e001801700a614ec04f804d00de188402087150e220114027806b001e2d843a5802d006901ae36890e9056237e2007c00f0006005c029806f023e0c2418d80b102c2040460581f10d29013e03780530006005c04f804d00821c5402280310452089c12d806b075d011621b81c11c8200c415a8b61009e356a020c4f10ad600b47c08c091f6e061c15a82ab0aee01b47358f251c69003e001802700a614ec04f804d00de1cb43a1858503021884188864b00823044053400380a614ec27882e5040608ec001902f0e5a1d0c43781810dae1b7431985a30112003c2e040038476080c1728053009214ec278854d008a0b1c11c822f0bc64294015824504be097432184b9000602ac2d08f76808b08ec1018f7f013e01bc2e0803d09ce011404286c90e1a023408f80b90dd6058442a839b16ba3fa41104085810a08ec029820305ca012429d84f10a9a01bc459883d030a00ac7c0824504be09743888b9f1d850126102808f008a012400b82e5086208340444049840a01bc024830903d6097c036c06d05620acc6af87151ab901b66fd871516850126102804900da0972040cec3021d014e029806f010204643bf8171063247847d1811b0346033610e8144810301bc0098313019a1ebc3e4811b1e5a3c8c3bf80dd065a044472240538226014c3ea80ea80a7155404f801301d60c44189815701021b240298145032604447b684b90dca070a04fc09f0226005418c80ea8227046418980ea813f032404f811314da0052089c09f00de006c00a87af0231027e037809f23c2006a04fc17100de1cb43a18643180e0852001c003013d042600181ec801f003c00181088223003c00181e4821f000c2bc410d800604e2085c00306b9040e127800e816f000c05b40978006025a080c165001d01ee001807b001d03b60078003085503ae461800e81d3195c00740e7801e000c46040df96f6003a06cc717001d035600188dc81a7080400740d1834e003a066c16f001d032e3f6800e8193000c47240c5800642d205fc0030d7102ee1c0800e81730b4400740b592ba003a058c975001d02be0d6800e8153060c00740a784a6003a052c0030169028e2f9800e813b456c007408d9f3e003a044c155001d020e3b9800e81032d3c007407d8ca2003a03cc64d001d01d6341800e80df0a1c0074069800621da033c43d001d0196346800e80c71a1c00740618d02003a02bc441001d0136222800e8097000c47140418d22003a01ec5f5001d00a6223800e803f019c007401b8006276200ac003080d004e0078003088a113447282870026077c203801523c2276200ac00f0006112c14383a9084a19d43dc84048027003c0018445084a1134472853b03a9003e00781d703d20c243e9400f8006007c08080130236003c00a8203040a005c2bc830901da046414587390efd00560018015001e03540d98245061215e44328016802b000c00f801311ca040408d800f0282046418486fb062e186400b886d1efe1f043f58f0100fa051c29882030286006c0f4850505820d0c43140138006003c00a81cd039208dc01480d503d209140098579009206ac00b82511acd00a600181c90dfe082c11b81cf001e00542e483fd014607fa010c00304be012c131401f8006003c2aa8101003e215442f8b5d1d8a3f4c4ec88051fd2073c18880be803f13948a4802112da007c0f786c90406081c00b86d1061203240fa853f21ba1a5200fc6c90202080c00b86d10612007c08f402192da1b240d98003001e155408081bf039e3db40f480d5015215e4020823304d209ac08881db0281004e0018021002615e200dc3c304f5003e00d8113001e370c014801b044e07a4098822d038900a601483c3003600a423581c48053006c391803d009a015c01880290465015e00d803d001e044c6ea404d801e013462d8da11baa36e403480d1044637446e980571b110136001821b0b7a020406383348053003c10d802904f204fa01ec341001e00f407e804d00c2018c085810f1bd9018e3ee810d1bc501861a085f107161f740868c62809b003c1a0801b009a17c4031404d801e00f407e834100361c8c026806100c7044c3ee4061801e01e40878deb1b5a370c1118d8f00af016c1ab404d98ce043c62f403d801e006c2128113022900a600180e704a9006e001806300ae00a4026803d023614bc472801b01b6003c07c80eb01e2169c1ca802b077236f45f387f10fea051c3f588710a620d0c1e680b900c1018e001801b025600a4026803d11ca003c07e80f90729015e04580030052013401e811b11ca006c06d80570526049c2d38dbd0fea21c4030cfe903ad015e00780568053003c2358029011a) (ReplayFast.packedGroup 6 0x7cc017814f001203c41028162801300c410e81eb001209f4325821f020e009a003c0110aba204c5ae80d08003000c006801503ba004c00085a70046116c08d400180060774009852f000e05d407b8e15095207642918001005a14bc0018091026e031c0158379003201c405485e90fba16e40814015801a1dfc009c01301450036001800b01da194c006877f00221f142f8827a801b000c27981dd02ea005423182c908b6117a005c3510001001600281a90016046c00f802523c1002e005831902e203340f981a31d11002e0018091063205c47918ed30f02005c3dd9127019d00260f5821d05050016278800d001200d4001853b0a9600141d682910836139c005875503960c740b886f3001e3fb442a8857023a07ac28384f909fe140c79687b70ffe1fac01781c705ba0d9c10280db05161f5c0fb400b816a00a403e8079036e07441b484e70012152c18c8171211e002c06c8485090e03940718021003a1d5a014c4e7212e00a2002c00300090036001853b001900d6001853b0e860a42005c7f7001500ce074800a805f22340054029a0d6002a013d0530015008e041800a80430d1c005401d868a002a00dc3b900150046296800a8013019c00540018006002c008800103c2002403380f9007a006c00f8eab0b72007200dc0dd000300440048001001602843bf8b510027027440b40118016004c004c0f906d6143c004800d81420412004c0f9084203bc07d8675003e0032000c00b0012019c0008003014203f2004c001000613bc002c0a1232500060008003000a03bc004800d8126031c2798023001a004405685bd1efe009c406400981de00440018093018e007c37e80ef0a9e0abc17a800901fa13cc011800d024a465c2448f7f0842009c399862309b100260058003018e1bf407781bd0a9e015c03d852f024a008c0068421232e12243118733015d001600580030002031c03381bd00120b9400b86e101fa034c00281870a7e015459140098016019c07e800b00060004060806701aa049400d8021040e00c4004801d0491008611c822f004216ec00e402196aa1dbc20f401b81aa096c321801d04710016005818705ca12b406986e1002d00060018001003603ea000c0050006006c005806704ce190c12e8001010e025c00e8eab1c26343469e8715073e00a200ec6b70205006e00180f8800b00c40028003012a002c01e80670456089c73f4005800613cc002401981e63a9200ac09320a9004e03380fc802313cc2e0801d005a0ec2005c09f0015003627980b68017002c07a800b02ea077400680c9017e3854291801300d2004440b880700320ccc0458014803301fc00acbc901be005c27990948027002c0ba81dd0a860522008c0c900d2031485b8dc1084a00d2006c09f0019003e37d80ba8017002c00180c9001b14ec05091f5020a0d941d6801b016a012a005c1a90029001e00881750031001604981b4800307ac00380210b5a0004002802900ea096400987151a22344c0168d0b04da00fc0078ce8800f002c01082b3000d002e01085ad000a00a412c8007054e0ac41548cbb19f605340ad400784b2001400080210b5a004c0ca81fb0f123d648df8007066209c41368ce6800f16b40fd87910ec6065403a8d0f005a342401f8007026a0e0c61c400780ea334a002c02f007a096400080750042002c016800d006e16b413680051852310401c8099000e0dc2002c5ad051a00cc3c88763000a01dc02d8cae806f17c46248d3b1a7e32dc400817e801b096412b85f10089002e00080210b5a01d4009802f006e3a7401c87910ec60034002800b194900360008075002600340058840801b00040108075006e3a743c787770b5a026400680390026170c021810b00a212440058d6f0562057201bc2590026002c687402f807a024a010c021012e000403a825904ae004c0178e1719be383c1368def006e00ec69540378026095c017802102520eca017c021000201d412b81351afe008409a809704ae35ec1368021026a000412c8257005e35cc01d8cbe805f095c010813502563452010c00100ea095c010802f005a00dc3e5402f800201d412b8013005d0086000807504ae004c010802f8016385a010c00100ea096412b85f1005a0084017826d008230fc6368c2d18d200ee01d888102cd01062f88073008232b46928aed1a51010643c875d0ebe3d643a9816710b100be03a8e1118e234b4671803b10f247340b3402184ae04b411982791afd000612c8257002617c40008df500420104096802e808300b46f98c6b0716336c69380bd0ed21d8477240218002095c0098df5026a35d2000c2590002004c6798021185e04d46624021800209640098cf3005a33c41c5865900b232c40968cc4800317c40108041075e002c0004041808200b404d80471a6204b46d040478136001c2f88021005a01241c58047025a3152024c25904ae19646218045825a115a010c03900260104003809b06e201140958020808b34cc1358e1e808316b404c402981360262010c1351a2d004e03280210052095c12c8041012e39546788df3002616b402281951a6204a46d0404585661c5472940418052096412b806500c21094009800b19ea37dc642817f000e14d2014c06500c600a40108e4f0062109406580378be244d2014c0650042018c727803104ce)) (q (ReplayFast.packedGroup 2 0x192c06b80f521260db407f8e15095204dc0c681990a3e148c29280c702a600ac019818f023e2d840d88715032d001e0018001014214ec8fa83ad020a1e7c05a877a8003000408c877f0026000408c877f01ce000c27980930006002c3bd80110aba204c40a87ef0fd6001c3cf801b002204740f580cd043a) (ReplayFast.packedGroup 1 0xa000c000853b014200d408291f5075a001c004875502320c5c007400982ea000c050853b23ea00b41488105083613c42a68029016a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28315 : (runProg 6 (evenMask 217) (s28315,get4 s28315 0) p28315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h32 h60 h64 h76 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u32 (R u27 Z1420 27) 32) 60)
  have u94 := (R u30 Z1519 30)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z908 u22 22),(R (R Z5095 u22 22) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2017,(R Z6548 u28 28),Z2017,Z2017⟩,⟨(R u84 Z2670 84),Z7442,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 Z173 84),Z3984,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5267,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2101,(R Z6823 u88 88),Z2101,Z2101⟩,⟨Z2846,(R Z7755 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z343 87),Z4252,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1515 u94 94),Z5633,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2308 45),(R Z6995 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u76 Z594 76),(R Z4755 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1840,Z6148,Z1840,Z1840⟩,⟨(R u49 Z2500 49),(R Z7305 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1023 84),(R Z5142 u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2047,Z6690,Z2047,Z2047⟩,⟨Z2734,(R (R Z7511 u64 64) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z211 1),(R Z4122 u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1304 u91 91),Z5309,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2196,Z6869,Z2196,Z2196⟩,⟨Z2874,(R Z7826 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z377 u16 16),Z4428,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1585 27),Z5733,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2325 109),(R Z7066 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u76 Z617 76),Z4779,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1876,(R (R Z6248 u16 16) u88 88),Z1876,Z1876⟩,⟨(R u113 Z2520 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5173 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2063,Z6734,Z2063,Z2063⟩,⟨(R u126 Z2777 126),(R (R Z7650 u28 28) u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z276,(R Z4166 u78 78),Z276,Z276⟩,⟨Z1342,(R Z5473 u22 22),Z1342,Z1342⟩,⟨(R u107 Z2228 107),(R Z6918 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z405 u88 88),Z4534,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1731,Z5831,Z1731,Z1731⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7166 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z747 u16 16),Z4832,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1925 109),Z6352,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2553 113),(R (R Z7359 u16 16) u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R Z5218 u22 22),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2085,(R Z6775 u16 16),Z2085,Z2085⟩,⟨Z2818,(R Z7679 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z309,Z4202,Z309,Z309⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),(R Z5502 u22 22),(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6941,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z2992⟩,⟨⟨(R u76 Z489 76),Z4632,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1780,Z6012,Z1780,Z1780⟩,⟨Z2475,(R Z7238 u28 28),Z2475,Z2475⟩,Z3353⟩,⟨⟨Z812,Z4893,Z812,Z812⟩,⟨Z1981,(R Z6452 u88 88),Z1981,Z1981⟩,⟨(R u113 Z2604 113),(R Z7388 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z923 84),(R (R Z5101 u22 22) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z2022,Z6608,Z2022,Z2022⟩,⟨(R u49 Z2688 49),(R (R Z7452 u28 28) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4005,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),Z5281,(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6833,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,(R Z7763 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z353,(R Z4328 u22 22),Z353,Z353⟩,⟨(R u32 (R u30 Z1520 30) 32),Z5643,(R u32 (R u30 Z1520 30) 32),(R u32 (R u30 Z1520 30) 32)⟩,⟨(R u45 Z2312 45),Z7019,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u76 Z604 76),(R Z4761 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1850,(R Z6168 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2508 113),(R Z7313 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1030 84),(R Z5157 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2051,Z6713,Z2051,Z2051⟩,⟨(R (R Z2758 u22 22) u62 62),(R Z7611 u64 64),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4138 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1312 30),(R Z5436 u22 22),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2202,(R Z6873 u64 64),Z2202,Z2202⟩,⟨Z2883,Z7835,Z2883,Z2883⟩⟩,⟨⟨Z384,Z4453,Z384,Z384⟩,⟨(R u87 Z1613 87),Z5742,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2329,Z7075,Z2329,Z2329⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u45 Z631 45),(R Z4802 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1882,(R Z6262 u16 16),Z1882,Z1882⟩,⟨(R u49 Z2524 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5179 u78 78),Z1076,Z1076⟩,⟨Z2067,Z6745,Z2067,Z2067⟩,⟨Z2783,(R (R Z7666 u64 64) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z286,(R Z4171 u78 78),Z286,Z286⟩,⟨Z1349,(R Z5480 u22 22),Z1349,Z1349⟩,⟨(R u107 Z2233 107),(R Z6924 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z4540,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1754,Z5856,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨Z751,Z4850,Z751,Z751⟩,⟨Z1962,Z6384,Z1962,Z1962⟩,⟨(R u113 Z2557 113),(R Z7374 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1185 87),Z5239,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2089,Z6779,Z2089,Z2089⟩,⟨(R u87 Z2823 87),(R (R Z7686 u64 64) u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z328,Z4212,Z328,Z328⟩,⟨(R u30 Z1467 30),Z5601,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2269 107),(R Z6958 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u76 Z501 76),Z4656,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u43 Z1789 43),(R Z6028 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2481,(R Z7252 u28 28),Z2481,Z2481⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5062 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1985,(R Z6468 u88 88),Z1985,Z1985⟩,⟨(R u113 Z2614 113),(R Z7392 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R Z5120 u78 78),Z934,Z934⟩,⟨Z2029,Z6640,Z2029,Z2029⟩,⟨(R u113 Z2708 113),Z7471,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4016,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u27 Z1267 27),Z5288,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2155,(R (R Z6847 u28 28) u64 64),Z2155,Z2155⟩,⟨(R Z2864 u64 64),(R Z7802 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z359,(R Z4352 u22 22),Z359,Z359⟩,⟨Z1572,Z5719,Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z7026 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u76 Z608 76),(R Z4767 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1859,Z6208,Z1859,Z1859⟩,⟨(R u113 Z2512 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5161 u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2055,(R Z6721 u28 28),Z2055,Z2055⟩,⟨(R u126 Z2768 126),(R (R Z7633 u28 28) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4147 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1324 30),(R Z5442 u22 22),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2212 43),(R Z6889 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2891 u88 88),(R Z7841 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z392,Z4520,Z392,Z392⟩,⟨(R u32 (R u30 Z1627 30) 32),Z5790,(R u32 (R u30 Z1627 30) 32),(R u32 (R u30 Z1627 30) 32)⟩,⟨(R u45 Z2334 45),(R Z7111 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3241⟩,⟨⟨(R u109 Z660 109),(R Z4807 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1887,(R Z6280 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2529 49),(R Z7347 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1083 87),(R Z5189 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2077,(R Z6765 u16 16),Z2077,Z2077⟩,⟨Z2793,(R Z7670 u88 88),Z2793,Z2793⟩⟩,⟨⟨(R Z295 u78 78),(R Z4185 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1356 u94 94),(R Z5487 u22 22),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2237 107),(R Z6928 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u60 Z2962 60)⟩,⟨⟨Z455,Z4596,Z455,Z455⟩,⟨Z1769,Z5976,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7191,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3321⟩,⟨⟨Z764,Z4854,Z764,Z764⟩,⟨Z1967,(R Z6412 u28 28),Z1967,Z1967⟩,⟨(R u49 Z2576 49),(R Z7379 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3618⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u87 Z1189 87),Z5243,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2093,Z6790,Z2093,Z2093⟩,⟨(R u87 Z2831 87),(R (R Z7696 u28 28) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z332 87),Z4224,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1474 30),Z5607,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6975 u88 88),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4678,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u107 Z1815 107),Z6084,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2485,(R Z7292 u64 64),Z2485,Z2485⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1990,(R Z6480 u88 88),Z1990,Z1990⟩,⟨Z2628,(R (R Z7424 u28 28) u88 88),Z2628,Z2628⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z5126 u78 78),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z2038,Z6676,Z2038,Z2038⟩,⟨(R u113 Z2719 113),(R Z7487 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,Z4032,Z194,Z194⟩,⟨Z1290,Z5298,Z1290,Z1290⟩,⟨Z2176,Z6859,Z2176,Z2176⟩,⟨Z2868,Z7818,Z2868,Z2868⟩⟩,⟨⟨Z366,(R Z4368 u22 22),Z366,Z366⟩,⟨(R u32 (R u27 Z1578 27) 32),Z5727,(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,⟨(R u109 Z2321 109),(R Z7057 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨(R u76 Z613 76),Z4775,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1866,(R Z6232 u64 64),Z1866,Z1866⟩,⟨(R u113 Z2516 113),(R Z7327 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5167 u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2059,Z6728,Z2059,Z2059⟩,⟨Z2773,(R (R Z7646 u28 28) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z247,(R Z4158 u78 78),Z247,Z247⟩,⟨Z1335,(R Z5458 u22 22),Z1335,Z1335⟩,⟨(R u43 Z2223 43),(R Z6900 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2911 49),(R Z7848 u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z401,Z4528,Z401,Z401⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5818,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2357 109),(R Z7151 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3260⟩,⟨⟨(R u30 Z688 30),Z4827,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u45 Z1892 45),Z6320,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2549 113),(R (R Z7355 u16 16) u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,(R Z5214 u22 22),Z1131,Z1131⟩,⟨Z2081,(R Z6771 u16 16),Z2081,Z2081⟩,⟨(R Z2811 u23 23),(R Z7674 u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4193 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u27 Z1374 27),(R Z5494 u22 22),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u107 Z2241 107),Z6932,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2982⟩,⟨⟨Z478,Z4620,Z478,Z478⟩,⟨Z1775,Z6005,Z1775,Z1775⟩,⟨(R Z2457 u16 16),(R Z7201 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3328⟩,⟨⟨Z775,Z4882,Z775,Z775⟩,⟨Z1972,Z6432,Z1972,Z1972⟩,⟨(R u49 Z2588 49),(R Z7384 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3946,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u87 Z1193 87),Z5261,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2097,Z6813,Z2097,Z2097⟩,⟨Z2840,(R Z7746 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z336 87),Z4234,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1509,Z5621,Z1509,Z1509⟩,⟨(R u45 Z2300 45),Z6986,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z551 107),Z4708,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1828 107),(R Z6108 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2492 49),(R Z7299 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3451⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R Z5089 u22 22) u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1995,(R (R Z6492 u64 64) u88 88),Z1995,Z1995⟩,⟨Z2660,(R Z7432 u88 88),Z2660,Z2660⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z920 84),(R (R Z5096 u22 22) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z2018,(R Z6560 u28 28),Z2018,Z2018⟩,⟨(R u84 Z2673 84),(R Z7443 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z174,(R Z3991 u22 22),Z174,Z174⟩,⟨(R (R u87 Z1198 87) u88 88),Z5277,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6824 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R Z7756 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z345 87),(R Z4325 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1516 u94 94),Z5634,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6999 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u76 Z597 76),(R Z4757 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1843,Z6152,Z1843,Z1843⟩,⟨(R u49 Z2505 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),(R Z5143 u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2048,Z6696,Z2048,Z2048⟩,⟨Z2746,(R Z7545 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u1 Z213 1),(R Z4124 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1305,(R Z5432 u22 22),Z1305,Z1305⟩,⟨Z2198,Z6870,Z2198,Z2198⟩,⟨Z2877,(R Z7831 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z380,Z4444,Z380,Z380⟩,⟨Z1588,Z5737,Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩,⟨⟨Z618,Z4780,Z618,Z618⟩,⟨Z1877,(R (R Z6253 u16 16) u28 28),Z1877,Z1877⟩,⟨(R u113 Z2521 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1070 87),(R Z5174 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2064,(R Z6736 u88 88),Z2064,Z2064⟩,⟨(R u126 Z2778 126),(R (R (R Z7651 u28 28) u64 64) u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z277,(R Z4168 u78 78),Z277,Z277⟩,⟨Z1343,(R Z5474 u22 22),Z1343,Z1343⟩,⟨(R u107 Z2229 107),(R Z6919 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2934 113)⟩,⟨⟨Z406,Z4535,Z406,Z406⟩,⟨Z1742,Z5834,Z1742,Z1742⟩,⟨Z2382,(R Z7173 u16 16),Z2382,Z2382⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z748 u16 16),Z4833,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1931 109),(R Z6356 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2554 113),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5221 u22 22),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2086,(R Z6776 u16 16),Z2086,Z2086⟩,⟨(R u87 Z2820 87),(R (R Z7681 u64 64) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z315,Z4203,Z315,Z315⟩,⟨(R (R u27 Z1386 27) u59 59),(R Z5505 u22 22),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u43 Z2247 43),Z6943,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z2996 u124 124)⟩,⟨⟨Z495,Z4636,Z495,Z495⟩,⟨Z1781,Z6016,Z1781,Z1781⟩,⟨Z2478,Z7240,Z2478,Z2478⟩,Z3357⟩,⟨⟨(R u76 Z821 76),Z4897,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1982,(R (R Z6456 u28 28) u88 88),Z1982,Z1982⟩,⟨(R u113 Z2605 113),(R Z7389 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z924 84),(R Z5116 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2023,Z6612,Z2023,Z2023⟩,⟨(R u49 Z2692 49),Z7466,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u76 Z178 76),Z4006,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1254,Z5284,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6838 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2856,(R (R Z7767 u28 28) u64 64),Z2856,Z2856⟩⟩,⟨⟨Z354,(R Z4338 u22 22),Z354,Z354⟩,⟨(R u32 (R u30 Z1522 30) 32),Z5646,(R u32 (R u30 Z1522 30) 32),(R u32 (R u30 Z1522 30) 32)⟩,⟨(R u109 Z2313 109),(R Z7021 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u76 Z605 76),(R Z4762 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1853,(R Z6172 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2509 113),(R Z7314 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1031 84),(R Z5158 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2052,(R Z6715 u16 16),Z2052,Z2052⟩,⟨(R (R Z2759 u22 22) u62 62),Z7612,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4140 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1313 30),(R Z5437 u22 22),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2203,(R Z6885 u16 16),Z2203,Z2203⟩,⟨(R Z2888 u88 88),(R Z7836 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z386,Z4454,Z386,Z386⟩,⟨Z1614,Z5743,Z1614,Z1614⟩,⟨(R u45 Z2330 45),Z7076,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u45 Z634 45),(R Z4804 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1884,(R Z6264 u16 16),Z1884,Z1884⟩,⟨(R u49 Z2525 49),(R (R Z7341 u16 16) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5182 u78 78),Z1077,Z1077⟩,⟨Z2068,(R Z6747 u64 64),Z2068,Z2068⟩,⟨Z2787,(R Z7667 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z289,(R Z4172 u78 78),Z289,Z289⟩,⟨Z1353,(R Z5481 u22 22),Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R Z6925 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u65 Z437 65),Z4550,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1755,Z5859,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7185 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3318⟩,⟨⟨Z752,Z4851,Z752,Z752⟩,⟨Z1964,Z6388,Z1964,Z1964⟩,⟨(R u113 Z2558 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1186 87),Z5240,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2090,(R Z6781 u88 88),Z2090,Z2090⟩,⟨Z2827,(R (R Z7687 u64 64) u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z329 87),Z4217,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u30 Z1468 30),Z5602,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2270 107),Z6965,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z505,Z4660,Z505,Z505⟩,⟨(R u43 Z1792 43),Z6032,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2482,(R Z7255 u28 28),Z2482,Z2482⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1986,(R Z6472 u88 88),Z1986,Z1986⟩,⟨(R u113 Z2616 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5121 u78 78),Z936,Z936⟩,⟨Z2032,Z6648,Z2032,Z2032⟩,⟨(R u113 Z2713 113),Z7474,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z185 76),Z4024,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1279,Z5291,Z1279,Z1279⟩,⟨Z2170,Z6856,Z2170,Z2170⟩,⟨(R Z2865 u64 64),Z7803,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z360,(R Z4353 u22 22),Z360,Z360⟩,⟨(R u32 (R u27 Z1573 27) 32),Z5720,(R u32 (R u27 Z1573 27) 32),(R u32 (R u27 Z1573 27) 32)⟩,⟨(R u109 Z2317 109),(R Z7035 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u76 Z609 76),(R Z4769 u22 22),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1862,Z6214,Z1862,Z1862⟩,⟨(R u113 Z2513 113),(R Z7321 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5164 u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2056,Z6723,Z2056,Z2056⟩,⟨(R u126 Z2769 126),(R Z7635 u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4148 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1325 30),(R Z5455 u22 22),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2214 43),Z6893,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2892 u88 88),Z7843,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z394,Z4522,Z394,Z394⟩,⟨(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),Z5797,(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64)⟩,⟨(R u45 Z2336 45),(R Z7112 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3242⟩,⟨⟨(R u109 Z663 109),(R Z4808 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1888,(R (R Z6289 u16 16) u64 64),Z1888,Z1888⟩,⟨(R u49 Z2530 49),(R Z7348 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1093,(R Z5209 u22 22),Z1093,Z1093⟩,⟨Z2078,(R Z6766 u16 16),Z2078,Z2078⟩,⟨Z2795,(R Z7671 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z296,(R Z4186 u78 78),Z296,Z296⟩,⟨(R Z1358 u94 94),(R Z5489 u22 22),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2238 107),(R Z6929 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2971 u62 62)⟩,⟨⟨Z459,Z4604,Z459,Z459⟩,⟨Z1770,Z5980,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7192 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3322⟩,⟨⟨Z772,Z4855,Z772,Z772⟩,⟨Z1968,Z6420,Z1968,Z1968⟩,⟨(R u49 Z2578 49),(R Z7380 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u87 Z1190 87),Z5246,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2094,Z6800,Z2094,Z2094⟩,⟨(R u87 Z2832 87),Z7710,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z333,Z4228,Z333,Z333⟩,⟨(R u30 Z1475 30),Z5617,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6976 u88 88),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4680,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u107 Z1818 107),Z6092,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2486,(R Z7293 u16 16),Z2486,Z2486⟩,Z3399⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1991,(R Z6482 u88 88),Z1991,Z1991⟩,⟨(R u60 Z2633 60),(R Z7427 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R Z5139 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2043,Z6678,Z2043,Z2043⟩,⟨(R u113 Z2720 113),(R Z7488 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4036,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1299,Z5299,Z1299,Z1299⟩,⟨Z2177,Z6860,Z2177,Z2177⟩,⟨Z2869,Z7819,Z2869,Z2869⟩⟩,⟨⟨Z369,Z4425,Z369,Z369⟩,⟨(R u32 (R u27 Z1579 27) 32),Z5728,(R u32 (R u27 Z1579 27) 32),(R u32 (R u27 Z1579 27) 32)⟩,⟨(R u109 Z2322 109),(R (R Z7058 u16 16) u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨(R u76 Z614 76),Z4776,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1867,(R Z6236 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2517 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R Z5168 u78 78),Z1042,Z1042⟩,⟨Z2060,(R Z6730 u64 64),Z2060,Z2060⟩,⟨(R u126 Z2774 126),(R (R Z7647 u28 28) u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z262,(R Z4160 u78 78),Z262,Z262⟩,⟨Z1336,(R Z5459 u22 22),Z1336,Z1336⟩,⟨(R (R u43 Z2225 43) u59 59),Z6915,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u113 Z2921 113),(R Z7850 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4530,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5823,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7155,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3261⟩,⟨⟨(R Z693 u16 16),Z4829,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u45 Z1898 45),Z6330,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2550 113),(R (R Z7356 u16 16) u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R Z5215 u22 22),Z1140,Z1140⟩,⟨Z2082,(R Z6772 u16 16),Z2082,Z2082⟩,⟨(R Z2813 u23 23),(R Z7675 u88 88),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z300,(R Z4195 u22 22),Z300,Z300⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),(R Z5495 u22 22),(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨Z2242,(R Z6934 u88 88),Z2242,Z2242⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z480 u12 12),Z4624,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1776,Z6006,Z1776,Z1776⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7228 u28 28) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3333⟩,⟨⟨Z776,Z4883,Z776,Z776⟩,⟨Z1973,Z6440,Z1973,Z1973⟩,⟨(R u49 Z2591 49),(R Z7385 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3970,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u87 Z1194 87),Z5262,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2098,(R (R Z6819 u28 28) u88 88),Z2098,Z2098⟩,⟨Z2841,(R (R Z7747 u28 28) u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z340 87),Z4236,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1510,Z5624,Z1510,Z1510⟩,⟨(R u45 Z2301 45),Z6990,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z556 107),Z4720,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1830 107),(R Z6124 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2495 49),(R Z7300 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3452⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z5091 u22 22) u78 78),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1996,Z6508,Z1996,Z1996⟩,⟨(R u84 Z2661 84),(R (R Z7433 u64 64) u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z921 84),(R (R Z5097 u22 22) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2020,(R (R Z6568 u28 28) u64 64),Z2020,Z2020⟩,⟨(R Z2675 u124 124),(R Z7445 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3998,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5278,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6826 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2850,(R Z7759 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u87 Z346 87),(R Z4326 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1517 u94 94),Z5638,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z7000 u28 28) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u76 Z602 76),(R Z4759 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1847,Z6156,Z1847,Z1847⟩,⟨(R u113 Z2506 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1025 84),(R Z5144 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2049,(R Z6700 u64 64),Z2049,Z2049⟩,⟨(R (R Z2756 u22 22) u62 62),(R (R Z7577 u64 64) u88 88),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4130 u22 22) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1306 u91 91),(R Z5434 u22 22),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2199,Z6871,Z2199,Z2199⟩,⟨Z2878,Z7833,Z2878,Z2878⟩⟩,⟨⟨Z381,Z4450,Z381,Z381⟩,⟨(R u27 Z1591 27),Z5738,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2327 109),Z7068,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u45 Z622 45),Z4783,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1879,(R (R Z6256 u16 16) u28 28),Z1879,Z1879⟩,⟨Z2522,(R (R Z7338 u16 16) u88 88),Z2522,Z2522⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1071 87),(R Z5177 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2065,Z6740,Z2065,Z2065⟩,⟨Z2779,(R Z7661 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z283,(R Z4169 u78 78),Z283,Z283⟩,⟨Z1347,(R Z5476 u22 22),Z1347,Z1347⟩,⟨(R u107 Z2230 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z414 1),Z4536,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1743,Z5843,Z1743,Z1743⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7176 u16 16) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3298⟩,⟨⟨(R Z749 u16 16),Z4834,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1939,Z6376,Z1939,Z1939⟩,⟨(R u113 Z2555 113),(R Z7371 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1146 u94 94),Z5236,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2087,(R Z6777 u16 16),Z2087,Z2087⟩,⟨Z2821,(R Z7682 u88 88),Z2821,Z2821⟩⟩,⟨⟨Z318,Z4204,Z318,Z318⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5599,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6945 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u76 Z499 76),Z4648,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1782,Z6020,Z1782,Z1782⟩,⟨Z2479,Z7246,Z2479,Z2479⟩,Z3359⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z5058 u22 22) u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1983,(R Z6464 u88 88),Z1983,Z1983⟩,⟨(R u113 Z2612 113),(R Z7390 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5118 u78 78),Z926,Z926⟩,⟨Z2026,Z6620,Z2026,Z2026⟩,⟨(R u49 Z2694 49),(R Z7467 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z180,Z4007,Z180,Z180⟩,⟨(R u27 Z1255 27),Z5285,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6842 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,Z7797,Z2859,Z2859⟩⟩,⟨⟨Z356,(R Z4340 u22 22),Z356,Z356⟩,⟨(R u32 (R u30 Z1531 30) 32),Z5649,(R u32 (R u30 Z1531 30) 32),(R u32 (R u30 Z1531 30) 32)⟩,⟨(R u109 Z2314 109),Z7022,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u76 Z606 76),(R Z4763 u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1856,Z6184,Z1856,Z1856⟩,⟨(R u113 Z2510 113),(R Z7315 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨(R u84 Z1035 84),(R Z5159 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2053,Z6716,Z2053,Z2053⟩,⟨(R (R Z2760 u22 22) u62 62),Z7613,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4145 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1314 30),(R Z5438 u22 22),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2204,Z6886,Z2204,Z2204⟩,⟨(R Z2889 u88 88),Z7837,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z388,Z4455,Z388,Z388⟩,⟨(R u87 Z1618 87),Z5746,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2331 45),Z7079,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3238⟩,⟨⟨(R u109 Z657 109),(R Z4805 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1885,(R Z6268 u16 16),Z1885,Z1885⟩,⟨(R u49 Z2526 49),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,(R Z5183 u78 78),Z1078,Z1078⟩,⟨Z2069,Z6758,Z2069,Z2069⟩,⟨Z2790,(R Z7668 u88 88),Z2790,Z2790⟩⟩,⟨⟨Z292,(R Z4174 u78 78),Z292,Z292⟩,⟨(R Z1354 u94 94),(R Z5482 u22 22),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2235 107),(R Z6926 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u65 Z440 65),Z4552,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7186 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3319⟩,⟨⟨Z753,Z4852,Z753,Z753⟩,⟨Z1965,Z6392,Z1965,Z1965⟩,⟨Z2574,(R Z7377 u16 16),Z2574,Z2574⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1187 87),Z5241,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2091,Z6786,Z2091,Z2091⟩,⟨(R u87 Z2828 87),(R Z7692 u28 28),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z330,Z4219,Z330,Z330⟩,⟨(R u30 Z1471 30),Z5603,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6970 u64 64),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R Z510 u78 78),Z4672,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u43 Z1793 43),Z6048,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2483,(R (R Z7256 u28 28) u64 64),Z2483,Z2483⟩,Z3388⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1987,(R Z6474 u88 88),Z1987,Z1987⟩,⟨(R u113 Z2617 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5122 u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2034,Z6660,Z2034,Z2034⟩,⟨(R u113 Z2714 113),Z7475,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4026,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1286,Z5292,Z1286,Z1286⟩,⟨Z2174,Z6857,Z2174,Z2174⟩,⟨(R Z2866 u64 64),(R Z7811 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z363,(R Z4355 u22 22),Z363,Z363⟩,⟨(R u32 Z1575 32),Z5724,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2319 109),(R Z7053 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z610 76),Z4771,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1863,Z6216,Z1863,Z1863⟩,⟨(R u113 Z2514 113),(R Z7324 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1039 84),(R Z5165 u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2057,Z6724,Z2057,Z2057⟩,⟨Z2770,(R (R Z7642 u64 64) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),(R Z4154 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1326 30),(R Z5456 u22 22),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2216 43),Z6895,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2893,(R Z7845 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z397,Z4524,Z397,Z397⟩,⟨Z1678,Z5802,Z1678,Z1678⟩,⟨(R u45 Z2338 45),(R Z7113 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3246⟩,⟨⟨(R u109 Z664 109),(R Z4809 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1889,(R (R Z6292 u16 16) u64 64),Z1889,Z1889⟩,⟨(R u49 Z2531 49),(R Z7351 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3561⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨Z1127,(R Z5211 u22 22),Z1127,Z1127⟩,⟨Z2079,(R (R Z6767 u16 16) u88 88),Z2079,Z2079⟩,⟨(R Z2809 u23 23),(R (R Z7672 u64 64) u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4187 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1359 u94 94),(R Z5490 u22 22),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2239 107),(R Z6930 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z2978 126)⟩,⟨⟨Z466,Z4608,Z466,Z466⟩,⟨Z1771,(R Z5984 u88 88),Z1771,Z1771⟩,⟨Z2435,Z7194,Z2435,Z2435⟩,Z3324⟩,⟨⟨Z773,Z4858,Z773,Z773⟩,⟨Z1969,Z6424,Z1969,Z1969⟩,⟨(R u49 Z2579 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3886,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u87 Z1191 87),Z5259,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2095,Z6811,Z2095,Z2095⟩,⟨(R u87 Z2833 87),(R Z7711 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z334 87),Z4230,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1492,Z5618,Z1492,Z1492⟩,⟨(R u45 Z2298 45),(R Z6979 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3105⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4692,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u107 Z1819 107),(R Z6097 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2490 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3412⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5069 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1993,(R Z6484 u88 88),Z1993,Z1993⟩,⟨(R u60 Z2645 60),(R Z7428 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1018 84),(R Z5140 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2044,Z6680,Z2044,Z2044⟩,⟨(R u113 Z2726 113),(R Z7491 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4048,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1301 u91 91),Z5302,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2178,(R Z6862 u64 64),Z2178,Z2178⟩,⟨Z2871,Z7820,Z2871,Z2871⟩⟩,⟨⟨Z372,Z4426,Z372,Z372⟩,⟨(R u32 Z1582 32),Z5731,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2323 109),(R Z7060 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨(R u76 Z615 76),Z4777,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1874,(R Z6244 u16 16),Z1874,Z1874⟩,⟨(R u113 Z2518 113),(R (R (R Z7333 u16 16) u28 28) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5171 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2061,(R Z6732 u16 16),Z2061,Z2061⟩,⟨(R u126 Z2775 126),(R (R Z7648 u28 28) u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4162 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1337,(R Z5460 u22 22),Z1337,Z1337⟩,⟨(R u107 Z2226 107),(R Z6916 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z403 u88 88),Z4532,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5824,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2360 109),Z7158,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3262⟩,⟨⟨Z724,Z4830,Z724,Z724⟩,⟨(R u109 Z1918 109),Z6336,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2551 113),(R (R Z7357 u16 16) u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5216 u22 22),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2083,(R Z6773 u16 16),Z2083,Z2083⟩,⟨Z2815,(R (R Z7677 u64 64) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z302,(R Z4196 u22 22),Z302,Z302⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R Z5498 u22 22),(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u43 Z2243 43),Z6939,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 Z2990 126)⟩,⟨⟨Z484,Z4626,Z484,Z484⟩,⟨Z1778,Z6007,Z1778,Z1778⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7236 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3351⟩,⟨⟨(R u76 Z808 76),Z4889,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1975,Z6444,Z1975,Z1975⟩,⟨(R u113 Z2602 113),(R Z7386 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z3978 u78 78),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5263,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2099,(R Z6821 u88 88),Z2099,Z2099⟩,⟨Z2843,(R Z7748 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z341,Z4238,Z341,Z341⟩,⟨(R Z1513 u94 94),Z5627,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2306 45),(R Z6991 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u76 Z592 76),(R Z4751 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1833,(R Z6132 u28 28),Z1833,Z1833⟩,⟨(R u49 Z2496 49),(R Z7301 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3460⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5093 u22 22) u78 78),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z2006,Z6524,Z2006,Z2006⟩,⟨(R u84 Z2664 84),(R Z7434 u28 28),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z922 84),(R (R Z5098 u22 22) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2021,Z6604,Z2021,Z2021⟩,⟨(R u49 Z2682 49),(R Z7451 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z176 76),Z4000,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u32 Z1221 32),Z5279,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6828 u64 64) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2852,(R Z7760 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z348,(R Z4327 u22 22),Z348,Z348⟩,⟨Z1518,Z5639,Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R Z7015 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 Z603 76),(R Z4760 u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1849,Z6160,Z1849,Z1849⟩,⟨(R u113 Z2507 113),(R Z7312 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1029 84),(R Z5147 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2050,(R Z6708 u64 64),Z2050,Z2050⟩,⟨(R Z2757 u22 22),(R Z7587 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4132 u22 22) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,(R Z5435 u22 22),Z1307,Z1307⟩,⟨Z2201,Z6872,Z2201,Z2201⟩,⟨Z2880,Z7834,Z2880,Z2880⟩⟩,⟨⟨Z383,Z4452,Z383,Z383⟩,⟨(R u87 Z1612 87),Z5739,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),(R Z7070 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u45 Z628 45),(R Z4800 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1880,(R Z6261 u16 16),Z1880,Z1880⟩,⟨(R u49 Z2523 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1072 87),(R Z5178 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2066,Z6742,Z2066,Z2066⟩,⟨(R u126 Z2780 126),(R Z7665 u88 88),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z285,(R Z4170 u78 78),Z285,Z285⟩,⟨Z1348,(R Z5477 u22 22),Z1348,Z1348⟩,⟨(R u107 Z2232 107),(R (R Z6922 u16 16) u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2942⟩,⟨⟨(R u1 Z420 1),Z4538,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1744,Z5853,Z1744,Z1744⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7182 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 Z3304 126)⟩,⟨⟨Z750,Z4837,Z750,Z750⟩,⟨Z1943,Z6380,Z1943,Z1943⟩,⟨(R u113 Z2556 113),(R Z7372 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5238,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2088,(R (R Z6778 u16 16) u64 64),Z2088,Z2088⟩,⟨(R u87 Z2822 87),(R (R Z7684 u64 64) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z326 u23 23),Z4210,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1466,Z5600,Z1466,Z1466⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6951,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u76 Z500 76),Z4652,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1784,Z6024,Z1784,Z1784⟩,⟨Z2480,(R Z7247 u64 64),Z2480,Z2480⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5060 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1984,(R Z6466 u88 88),Z1984,Z1984⟩,⟨(R u113 Z2613 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,(R Z5119 u78 78),Z927,Z927⟩,⟨Z2028,(R Z6628 u64 64),Z2028,Z2028⟩,⟨(R u49 Z2700 49),Z7468,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4008,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u27 Z1258 27),Z5286,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6846 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),Z7798,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z357,(R Z4344 u22 22),Z357,Z357⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),Z5717,(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,⟨(R u109 Z2315 109),Z7024,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u126 Z3185 126)⟩,⟨⟨(R u76 Z607 76),(R Z4764 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1858,(R Z6188 u88 88),Z1858,Z1858⟩,⟨(R u113 Z2511 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5160 u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2054,(R Z6719 u88 88),Z2054,Z2054⟩,⟨(R u126 Z2762 126),Z7618,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4146 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,(R Z5439 u22 22),Z1315,Z1315⟩,⟨Z2206,Z6887,Z2206,Z2206⟩,⟨(R Z2890 u88 88),(R Z7839 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z390,Z4456,Z390,Z390⟩,⟨(R (R Z1621 u91 91) u96 96),Z5749,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u45 Z2333 45),(R Z7110 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3239⟩,⟨⟨(R u109 Z659 109),(R Z4806 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1886,(R Z6272 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2528 49),(R Z7345 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1082 87),(R Z5186 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2076,(R Z6763 u64 64),Z2076,Z2076⟩,⟨Z2792,(R Z7669 u88 88),Z2792,Z2792⟩⟩,⟨⟨(R Z294 u78 78),(R Z4176 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1355 u94 94),(R Z5484 u22 22),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2236 107),(R Z6927 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u60 Z2960 60)⟩,⟨⟨(R u65 Z449 65),Z4592,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1768,Z5964,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7190 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3320⟩,⟨⟨Z758,Z4853,Z758,Z758⟩,⟨Z1966,(R Z6404 u88 88),Z1966,Z1966⟩,⟨Z2575,(R Z7378 u16 16),Z2575,Z2575⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1188 87),Z5242,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2092,Z6787,Z2092,Z2092⟩,⟨Z2830,(R Z7695 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z331,Z4220,Z331,Z331⟩,⟨(R u30 Z1473 30),Z5604,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2273 107),(R Z6974 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1807,(R Z6056 u88 88),Z1807,Z1807⟩,⟨Z2484,Z7280,Z2484,Z2484⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1988,(R Z6478 u88 88),Z1988,Z1988⟩,⟨Z2626,Z7405,Z2626,Z2626⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z5123 u78 78),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z2035,Z6674,Z2035,Z2035⟩,⟨(R u113 Z2718 113),Z7476,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4028,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1287,Z5297,Z1287,Z1287⟩,⟨Z2175,Z6858,Z2175,Z2175⟩,⟨Z2867,(R Z7816 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z365,(R Z4366 u22 22),Z365,Z365⟩,⟨(R u32 Z1576 32),Z5726,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2320 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z612 76),Z4773,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1864,Z6220,Z1864,Z1864⟩,⟨(R u113 Z2515 113),(R Z7326 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z5166 u78 78),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2058,Z6725,Z2058,Z2058⟩,⟨(R u126 Z2771 126),(R (R Z7644 u28 28) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z244,(R Z4156 u78 78),Z244,Z244⟩,⟨Z1327,(R Z5457 u22 22),Z1327,Z1327⟩,⟨(R u43 Z2221 43),Z6898,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R Z7847 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4526,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5817,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3258⟩,⟨⟨(R Z665 u78 78),(R Z4812 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1890,(R Z6304 u88 88),Z1890,Z1890⟩,⟨(R u49 Z2532 49),(R (R Z7354 u16 16) u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z1128,(R Z5213 u22 22),Z1128,Z1128⟩,⟨Z2080,(R (R Z6769 u16 16) u28 28),Z2080,Z2080⟩,⟨(R Z2810 u23 23),(R Z7673 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4188 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1371 27),(R Z5493 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2240 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 Z2979 126)⟩,⟨⟨Z477,Z4618,Z477,Z477⟩,⟨Z1772,Z6000,Z1772,Z1772⟩,⟨(R Z2456 u64 64),Z7200,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3325⟩,⟨⟨Z774,Z4870,Z774,Z774⟩,⟨Z1970,Z6428,Z1970,Z1970⟩,⟨(R u49 Z2587 49),(R Z7383 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3906,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1192 87),Z5260,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2096,Z6812,Z2096,Z2096⟩,⟨Z2834,(R Z7742 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z335,Z4232,Z335,Z335⟩,⟨Z1503,Z5620,Z1503,Z1503⟩,⟨(R u45 Z2299 45),(R (R Z6981 u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4696,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u107 Z1827 107),(R Z6100 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2491 49),(R Z7296 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3417⟩,⟨⟨Z883,(R Z5072 u78 78),Z883,Z883⟩,⟨Z1994,(R Z6488 u88 88),Z1994,Z1994⟩,⟨(R Z2651 u20 20),(R Z7431 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),(R Z5141 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2046,Z6684,Z2046,Z2046⟩,⟨Z2731,(R Z7506 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),(R Z4121 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1302 u91 91),Z5306,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2195,Z6863,Z2195,Z2195⟩,⟨Z2872,Z7825,Z2872,Z2872⟩⟩,⟨⟨(R Z375 u16 16),Z4427,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1584 27),Z5732,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2324 109),(R Z7062 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨(R u76 Z616 76),Z4778,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1875,(R (R Z6246 u16 16) u88 88),Z1875,Z1875⟩,⟨(R u113 Z2519 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z5172 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2062,Z6733,Z2062,Z2062⟩,⟨Z2776,(R (R Z7649 u28 28) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z272 u22 22),(R Z4164 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1341,(R Z5463 u22 22),Z1341,Z1341⟩,⟨(R u107 Z2227 107),(R Z6917 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z404 u88 88),Z4533,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5827,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7164,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3263⟩,⟨⟨(R Z746 u16 16),Z4831,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 Z1924 109),(R Z6348 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2552 113),(R (R Z7358 u16 16) u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3863,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5217 u22 22),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2084,(R Z6774 u16 16),Z2084,Z2084⟩,⟨(R u87 Z2817 87),(R Z7678 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z305,Z4201,Z305,Z305⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),(R Z5499 u22 22),(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u43 Z2244 43),Z6940,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z2991 126)⟩,⟨⟨(R u76 Z488 76),Z4628,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1779,Z6008,Z1779,Z1779⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7237 u64 64) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R u76 Z810 76),Z4890,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1976,(R Z6448 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2603 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3980 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5264,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2100,(R Z6822 u88 88),Z2100,Z2100⟩,⟨Z2844,(R Z7754 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z342 87),Z4240,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1514 u94 94),Z5628,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2307 45),(R Z6994 u28 28),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u76 Z593 76),(R (R Z4753 u22 22) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1837,Z6144,Z1837,Z1837⟩,⟨(R u49 Z2499 49),(R Z7304 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3462⟩,⟨⟨(R Z907 u20 20),(R (R Z5094 u22 22) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2015,(R Z6540 u28 28),Z2015,Z2015⟩,⟨(R u84 Z2667 84),Z7436,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28315 ok28315)
