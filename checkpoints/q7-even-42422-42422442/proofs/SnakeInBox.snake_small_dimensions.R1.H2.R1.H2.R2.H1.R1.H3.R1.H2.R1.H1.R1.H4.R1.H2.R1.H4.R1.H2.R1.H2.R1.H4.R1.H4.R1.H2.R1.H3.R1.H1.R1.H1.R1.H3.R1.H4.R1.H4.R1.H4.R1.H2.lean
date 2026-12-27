import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s26178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021517400522768) (lf 57349) (lf 57349)) (node (lf 352295) (lf 9150485886046581620800) (lf 352295) (lf 352295)) (node (lf 14027448521) (lf 93468420816916) (lf 14027448521) (lf 14027448521)) (lf 132507192074449)) (node (node (lf 1646729) (lf 1117005970372755534) (lf 1646729) (lf 1646729)) (node (lf 134702859460757) (lf 1062965519932293132) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711885001) (lf 97867541135396) (lf 16711885001) (lf 16711885001)) (lf 136905641238713)) (node (node (lf 12013707411) (lf 9298059812248247402512) (lf 12013707411) (lf 12013707411)) (node (lf 532543) (lf 12617146428) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 9002857885863061717048) (lf 1990851) (lf 1990851)) (lf 3244301)) (node (node (lf 11611185285) (lf 1080987063388209180) (lf 11611185285) (lf 11611185285)) (node (lf 8560262138234951729288) (lf 8560027917512914272268) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 138549404860444) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362444817) (lf 9298167925027583557696) (lf 4362444817) (lf 4362444817)) (node (lf 132506252353681) (lf 130851816718356) (lf 132506252353681) (lf 132506252353681)) (lf 68727597867093)) (node (node (lf 9887580933094851559428) (lf 1144046257687216240) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512784544167936022) (lf 950360686377500692) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 137453719142602) (lf 134151425392676) (lf 137453719142602) (lf 137453719142602)) (lf 2072827)) (node (node (lf 188435) (lf 9298239956233342550032) (lf 188435) (lf 188435)) (node (lf 869299194305118368) (lf 15839420524) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241445) (lf 129754989428796) (lf 15638241445) (lf 15638241445)) (lf 3162411)) (node (node (lf 12416491657) (lf 7600923344060025405484) (lf 12416491657) (lf 12416491657)) (node (lf 13624713357) (lf 8707691942095406694412) (lf 13624713357) (lf 13624713357)) (lf 16980484331) (lf 3482023))) (node (node (node (lf 10000375941) (lf 1144021519279570988) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864371) (lf 9298276019115222040654) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 1098971778305130538) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641205941)) (node (node (lf 113809185431691) (lf 1080943082922541072) (lf 113809185431691) (lf 113809185431691)) (node (lf 16845873331) (lf 1062965521542905892) (lf 16845873331) (lf 16845873331)) (node (lf 1040479) (lf 101166478721066) (lf 1040479) (lf 1040479)) (lf 139104664527037)) (node (node (lf 118759605141640) (lf 900818886352863260) (lf 118759605141640) (lf 118759605141640)) (node (lf 125908377215173) (lf 91268592222216) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 134154378182736) (lf 16040911015) (lf 16040911015)) (lf 3277117)) (node (node (lf 1417261) (lf 9371954890327439704108) (lf 1417261) (lf 1417261)) (node (lf 1062970471896088716) (lf 130851279847436) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 69826438324303) (lf 3441021))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 9372081028500401651824) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 13154648132) (lf 2023623) (lf 2023623)) (lf 1040503)) (node (node (lf 10035389073414974177288) (lf 8264952072126085890064) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 68723839311901) (lf 1062965522482430002) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 6936804531906789441586) (lf 942187) (lf 942187)) (lf 140204511772862)) (node (node (lf 15100813457) (lf 954873077803057180) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874309) (lf 134149546344456) (lf 57729796874309) (lf 57729796874309)) (lf 16712016103) (lf 3359055)) (node (node (lf 59926403915789) (lf 8855392017465150701620) (lf 59926403915789) (lf 59926403915789)) (node (lf 936862535504150670) (lf 765699907515662356) (lf 936862535504150670) (lf 936862535504150670)) (lf 1144046262788341966) (lf 864770297587589136)))) (node (node (node (node (lf 1106053) (lf 105564055535644) (lf 1106053) (lf 1106053)) (node (lf 516135) (lf 8265069192104676802624) (lf 516135) (lf 516135)) (node (lf 123709085573321) (lf 6936804515414115024916) (lf 123709085573321) (lf 123709085573321)) (lf 132507124957392)) (node (node (lf 9597722763) (lf 1117009266760155220) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 950349690858405902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1007709) (lf 101166076067876) (lf 1007709) (lf 1007709)) (lf 9187586568371679461560)) (node (node (lf 46731190509573) (lf 9298086833846011674640) (lf 46731190509573) (lf 46731190509573)) (node (lf 1581247) (lf 14161526846) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 8707800052675719594040) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 99517413499013) (lf 1117024657037197340) (lf 99517413499013) (lf 99517413499013)) (node (lf 7181295691) (lf 91268860657676) (lf 7181295691) (lf 7181295691)) (lf 16846282987) (lf 3178857))) (node (node (node (lf 2483101701) (lf 864785690750451747) (lf 2483101701) (lf 2483101701)) (node (lf 1369155863667114000) (lf 9372026958916594040896) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1745107) (lf 936838893184614436) (lf 1745107) (lf 1745107)) (lf 68727329169461)) (node (node (lf 9887652997286160605188) (lf 1135043453861691459) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8120705081) (lf 1071972719723921428) (lf 8120705081) (lf 8120705081)) (node (lf 6510321693) (lf 101166210285606) (lf 6510321693) (lf 6510321693)) (lf 2056435)) (node (node (lf 14563942549) (lf 9372080975723843518480) (lf 14563942549) (lf 14563942549)) (node (lf 1614019) (lf 5239505895649074839560) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 129755123646526) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 101166211170440) (lf 9150449846254446313516) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027366541) (lf 7674692288364302270476) (lf 14027366541) (lf 14027366541)) (lf 132507057823917) (lf 3342709))) (node (node (node (lf 13221666949) (lf 927840484519862324) (lf 13221666949) (lf 13221666949)) (node (lf 29140480991253) (lf 9371954912317672259668) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 11946688562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664330421)) (node (node (lf 13892706443) (lf 6641602564839673528336) (lf 13892706443) (lf 13892706443)) (node (lf 16845791403) (lf 950357389050527782) (lf 16845791403) (lf 16845791403)) (node (lf 1585320401457348696) (lf 7674728333653995716650) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054703804)) (node (node (lf 10478164998020038606868) (lf 1080962874132037660) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8412670170696942895236) (lf 8560054936911655288840) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 134155988795496) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 7315234859) (lf 9372080991117006307372) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644900102929465414) (lf 1098966279539032078) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735119) (lf 3408255))) (node (node (node (lf 1188989885118226438) (lf 1116998271643877440) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 134702859460787) (lf 950362884595482632) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973385289) (lf 15973220462) (lf 5973385289) (lf 5973385289)) (lf 17114783987)) (node (node (lf 88520417992841) (lf 9371756716550672252944) (lf 88520417992841) (lf 88520417992841)) (node (lf 68723570745373) (lf 950373882933149752) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 103366038880306) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 303139) (lf 1135017065582231580) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 7231790286609372577804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16712016101) (lf 3424597)) (node (node (lf 103915460059277) (lf 9298167918430513791028) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 10738630676) (lf 1712209) (lf 1712209)) (lf 62129856946257) (lf 954852740864573456)))) (node (node (node (node (lf 1597573) (lf 116559171977244) (lf 1597573) (lf 1597573)) (node (lf 909375) (lf 9371873836529263165504) (lf 909375) (lf 909375)) (node (lf 132505178595473) (lf 103364025614356) (lf 132505178595473) (lf 132505178595473)) (lf 16577896691)) (node (node (lf 13624270987) (lf 1117015863829921888) (lf 13624270987) (lf 13624270987)) (node (lf 3825623079) (lf 950362884998135822) (lf 3825623079) (lf 3825623079)) (node (lf 1007643) (lf 8707709969688055742500) (lf 1007643) (lf 1007643)) (lf 8523849851)) (node (node (lf 12147925139) (lf 9150539902853831098384) (lf 12147925139) (lf 12147925139)) (node (lf 4362592317) (lf 1098994321514725456) (lf 4362592317) (lf 4362592317)) (node (lf 7315693637) (lf 129754720993336) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 15503515783) (lf 1144050653250650140) (lf 15503515783) (lf 15503515783)) (node (lf 1663115) (lf 7010528436916257636364) (lf 1663115) (lf 1663115)) (lf 15772246187) (lf 3342697))) (node (node (node (lf 4630618117) (lf 1008900880973791267) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 9298239987019668127816) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 1062940782262845478) (lf 1744981) (lf 1744981)) (lf 136905641320661)) (node (node (lf 95117487743109) (lf 1144052856904466556) (lf 95117487743109) (lf 95117487743109)) (node (lf 16711622837) (lf 130856044986478) (lf 16711622837) (lf 16711622837)) (node (lf 15101305045) (lf 129753513033766) (lf 15101305045) (lf 15101305045)) (lf 14020088513050675347548)) (node (node (lf 12416458889) (lf 927836086473162780) (lf 12416458889) (lf 12416458889)) (node (lf 55531042054213) (lf 78074452492296) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449944167) (lf 134153572876356) (lf 7449944167) (lf 7449944167)) (lf 3162419)) (node (node (lf 127555698213000) (lf 9150512896649229615148) (lf 127555698213000) (lf 127555698213000)) (node (lf 15906611397) (lf 103363488743436) (lf 15906611397) (lf 15906611397)) (lf 16980484325) (lf 3424633))) (node (node (node (lf 1006706695) (lf 900825489529700416) (lf 1006706695) (lf 1006706695)) (node (lf 33538930286613) (lf 9298276022413756923988) (lf 33538930286613) (lf 33538930286613)) (node (lf 974919) (lf 12349341752) (lf 974919) (lf 974919)) (lf 9150688575524852891828)) (node (node (lf 9346855575561) (lf 8264916043329066860560) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451571396778) (lf 1044951123167608870) (lf 137451571396778) (lf 137451571396778)) (node (lf 1013430876934635680) (lf 8560226092389193351210) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 1139544861982818492)) (node (node (lf 1310862) (lf 900825483422728220) (lf 1310862) (lf 1310862)) (node (lf 13893181639) (lf 8560090965708674318344) (lf 13893181639) (lf 13893181639)) (lf 13282196226605860044900) (lf 3547567)) (node (node (lf 59926403964941) (lf 8265006135112823734324) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644899552838074382) (lf 93468018163726) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192058063) (lf 107215269134371))) (node (node (node (lf 13490004103) (lf 1144019866924613667) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447589) (lf 1071972718918615048) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120901705) (lf 6789167521225479897124) (lf 8120901705) (lf 8120901705)) (lf 66528306077753)) (node (node (lf 114908697043081) (lf 8265006115321614434320) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953559221) (lf 14161477688) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 8560226096787239862322) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 1368227) (lf 1080977167783411740) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 765699906978791436) (lf 128107132035271) (lf 128107132035271)) (lf 16175145161) (lf 3318163)) (node (node (lf 130304812884133) (lf 9372026952319524274228) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192783) (lf 6936714443421567451156) (lf 62128917192783) (lf 62128917192783)) (lf 7584211025) (lf 1008885487811190800)))) (node (node (node (node (lf 1204363) (lf 131952334995484) (lf 1204363) (lf 1204363)) (node (lf 925741) (lf 9298113881832055013440) (lf 925741) (lf 925741)) (node (lf 16175079633) (lf 114359142055956) (lf 16175079633) (lf 16175079633)) (lf 16846315699)) (node (node (lf 15944059559947) (lf 1144037463741677664) (lf 15944059559947) (lf 15944059559947)) (node (lf 11437260579666500304918) (lf 1098994317085540366) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 2056413) (lf 114360215797796) (lf 2056413) (lf 2056413)) (lf 8523833451)) (node (node (lf 14295408773) (lf 9150593946049359642640) (lf 14295408773) (lf 14295408773)) (node (lf 106115691421881) (lf 1099005866588143720) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778560549) (lf 107764756545596) (lf 6778560549) (lf 6778560549)) (lf 3227941)) (node (node (lf 15637733541) (lf 8264952087519248678956) (lf 15637733541) (lf 15637733541)) (node (lf 14027415749) (lf 7231925394598193938444) (lf 14027415749) (lf 14027415749)) (lf 13429734148749317144620) (lf 3309933))) (node (node (node (lf 9463472261) (lf 1080971124496269356) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 9298167932724164952142) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 846770199171924010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104933028069)) (node (node (lf 774698310208405636) (lf 900799095143366672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2039993) (lf 950362886474530852) (lf 2039993) (lf 2039993)) (node (lf 16980353237) (lf 8560090984400371990570) (lf 16980353237) (lf 16980353237)) (lf 14020088509751603462204)) (node (node (lf 101165808386184) (lf 1116987273641295900) (lf 101165808386184) (lf 101165808386184)) (node (lf 11953940565910645915652) (lf 765699906710355976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 127557308317776) (lf 15638257863) (lf 15638257863)) (lf 3326259)) (node (node (lf 11611234443) (lf 9150539918246993887276) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472298791108) (lf 114358605185036) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1957999) (lf 3219847))) (node (node (node (lf 13355786375) (lf 927847081589628992) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864341) (lf 9372063005305799114848) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777863) (lf 1062952876890751036) (lf 1777863) (lf 1777863)) (lf 8523817079)) (node (node (lf 1140957193) (lf 9371720687753653223440) (lf 1140957193) (lf 1140957193)) (node (lf 35738221977629) (lf 14161330214) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 9003074050948594499626) (lf 843877) (lf 843877)) (lf 14093884496544365527102)) (node (node (lf 1319057) (lf 1080969471201902620) (lf 1319057) (lf 1319057)) (node (lf 13893165191) (lf 103363220307976) (lf 13893165191) (lf 13893165191)) (lf 13282196226605860028488) (lf 3260741)) (node (node (lf 4094009357) (lf 9371810779537410097204) (lf 4094009357) (lf 4094009357)) (node (lf 113813078204559) (lf 101164599672846) (lf 113813078204559) (lf 113813078204559)) (lf 9372026984762366017742) (lf 774698305241579536))) (node (node (node (lf 13490004101) (lf 1117002671837872200) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 950349690724188172) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777877) (lf 6789203550022498926628) (lf 1777877) (lf 1777877)) (lf 13872496543862660726840)) (node (node (lf 936836693155217544) (lf 9371810759746200797200) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16980091053) (lf 1044951124644003900) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 129754318340146) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 10773132750418740527108) (lf 1080980466318344220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107668971721) (lf 6789140486433576091660) (lf 128107668971721) (lf 128107668971721)) (lf 7449976939) (lf 3473761)) (node (node (lf 1062944631225090188) (lf 7600959383852160712768) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 91269397528596) (lf 53331750363153) (lf 53331750363153)) (lf 7584161873) (lf 1116999919636250640))))) (node (node (node (node (node (lf 90117) (lf 94568939094044) (lf 90117) (lf 90117)) (node (lf 516139) (lf 9298059838636526469184) (lf 516139) (lf 516139)) (node (lf 15101206735) (lf 6789203541226405904404) (lf 15101206735) (lf 15101206735)) (lf 132507124990184)) (node (node (lf 1138699) (lf 1135020368882270286) (lf 1138699) (lf 1138699)) (node (lf 134702322458773) (lf 1098994316951322636) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777865) (lf 6936804524210208047140) (lf 1777865) (lf 1777865)) (lf 1121531563521933528)) (node (node (lf 115460667506835) (lf 9371846788543219826704) (lf 115460667506835) (lf 115460667506835)) (node (lf 8523358271) (lf 14161510460) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 103366441533496) (lf 1990819) (lf 1990819)) (lf 3260685)) (node (node (lf 15369347237) (lf 1117015860944044060) (lf 15369347237) (lf 15369347237)) (node (lf 8560262142083443769480) (lf 8707601870102859120652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846266603) (lf 3195235))) (node (node (node (lf 1089541) (lf 138551552344092) (lf 1089541) (lf 1089541)) (node (lf 7583834157) (lf 9371954901322555981888) (lf 7583834157) (lf 7583834157)) (node (lf 8855446076609906933904) (lf 134150351650836) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 68727597867061)) (node (node (lf 9887652990688889487364) (lf 1144046259834699888) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515577) (lf 950362885400789012) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 8707628905994274553894) (lf 1810525) (lf 1810525)) (lf 17114816755)) (node (node (lf 188423) (lf 9372026932528314974224) (lf 188423) (lf 188423)) (node (lf 106115624304824) (lf 1099009165123027054) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 130854501072956) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 15637880997) (lf 7822284272944942678060) (lf 15637880997) (lf 15637880997)) (node (lf 15906463885) (lf 101164465455116) (lf 15906463885) (lf 15906463885)) (lf 15906726061) (lf 3391859))) (node (node (node (lf 11074117765) (lf 864790095440904244) (lf 11074117765) (lf 11074117765)) (node (lf 33538661834789) (lf 9372062995410194464846) (lf 33538661834789) (lf 33538661834789)) (node (lf 8117540287063797563540) (lf 11409817642) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641074869)) (node (node (lf 9731956871) (lf 1116971880478375952) (lf 9731956871) (lf 9731956871)) (node (lf 16845873323) (lf 1071972720797663268) (lf 16845873323) (lf 16845873323)) (node (lf 1843297) (lf 8707709972986590625834) (lf 1843297) (lf 1843297)) (lf 139104664395965)) (node (node (lf 33537050976269) (lf 927840484519739420) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111478853765) (lf 6567806576947399835656) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 8781713156148537688168) (lf 16577781927) (lf 16577781927)) (lf 3309885)) (node (node (lf 3020251173) (lf 9150666019036560490540) (lf 3020251173) (lf 3020251173)) (node (lf 1062970472298741900) (lf 134149814779916) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 8523735147) (lf 3506557))) (node (node (node (lf 1188959098322862084) (lf 1008913531800387648) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103916265447603) (lf 9372081032898448162936) (lf 103916265447603) (lf 103916265447603)) (node (lf 135254427451590) (lf 13959954512) (lf 135254427451590) (lf 135254427451590)) (lf 16712130803)) (node (node (lf 79724190736521) (lf 8855247882485865283600) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661785629) (lf 14161428530) (lf 33538661785629) (lf 33538661785629)) (node (lf 876611) (lf 9002839868166017318962) (lf 876611) (lf 876611)) (lf 140204511707326)) (node (node (lf 12953329809) (lf 1008916274136809500) (lf 12953329809) (lf 12953329809)) (node (lf 44535120437257) (lf 7674485122781442850828) (lf 44535120437257) (lf 44535120437257)) (lf 15638257865) (lf 3457359)) (node (node (lf 103915460059301) (lf 9371900851529957670964) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416656526) (lf 828750302298963988) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1144045712696983758) (lf 864780748316999696)))) (node (node (node (node (lf 1138821) (lf 107215269134364) (lf 1138821) (lf 1138821)) (node (lf 319503) (lf 8855365002464456196160) (lf 319503) (lf 319503)) (node (lf 132505178595529) (lf 9002839851673342902292) (lf 132505178595529) (lf 132505178595529)) (lf 132506990739664)) (node (node (lf 11476770955) (lf 1144030866671910996) (lf 11476770955) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 950350790370050062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761883) (lf 7231970443788607258660) (lf 761883) (lf 761883)) (lf 1121531562716496056)) (node (node (lf 46732801187861) (lf 9371873810140984098832) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114341567) (lf 950373883738456132) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 8781587028970692018232) (lf 7047258181) (lf 7047258181)) (lf 3277077)) (node (node (lf 125906229502117) (lf 1135039055815114780) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214667) (lf 6567806579146423091212) (lf 5302214667) (lf 5302214667)) (lf 16040943819) (lf 3211625))) (node (node (node (lf 4630585349) (lf 864785697394393132) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 9298276011418640646208) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1062939682751217700) (lf 1728707) (lf 1728707)) (lf 112434676557187077582389300)) (node (node (lf 95117487743115) (lf 1135043458626453624) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524816023605) (lf 1098994317488193556) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369941) (lf 103365233573926) (lf 8389369941) (lf 8389369941)) (lf 2056427)) (node (node (lf 12416360585) (lf 810742494416699420) (lf 12416360585) (lf 12416360585)) (node (lf 1630403) (lf 5460866824533992112136) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 134153170223166) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 127555698213028) (lf 9298023798844391161900) (lf 127555698213028) (lf 127555698213028)) (node (lf 15906611409) (lf 8560136003903971360780) (lf 15906611409) (lf 15906611409)) (lf 16980517101) (lf 3252619))) (node (node (node (lf 13221798021) (lf 927848737702264884) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 9150666041026793046100) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 846777895753318456) (lf 729159) (lf 729159)) (lf 9298276040563618513108)) (node (node (lf 13892706439) (lf 7084324422609508073488) (lf 13892706439) (lf 13892706439)) (node (lf 104466222563498) (lf 950360687585460262) (lf 104466222563498) (lf 104466222563498)) (node (lf 1585320401457348688) (lf 8560172049193664806954) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1139548161054572732)) (node (node (lf 10478164998020038606860) (lf 1116991671687872540) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 8707628889501600137224) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 130857722298476) (lf 66527500755017) (lf 66527500755017)) (lf 3440961)) (node (node (lf 24741897609229) (lf 7379562419573154644020) (lf 24741897609229) (lf 24741897609229)) (node (lf 100948774286038799349235726) (lf 10738581518) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203907735787) (lf 3441023))) (node (node (node (lf 1188989885118226436) (lf 1116999922857476160) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 99517816152213) (lf 950373879711924232) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 16375873652) (lf 8120901717) (lf 8120901717)) (lf 17114783975)) (node (node (lf 114908697059465) (lf 7379562399781945344016) (lf 114908697059465) (lf 114908697059465)) (node (lf 11658630518499183001628) (lf 1062965522885083192) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1925349) (lf 7674728338052042227762) (lf 1925349) (lf 1925349)) (lf 3227907)) (node (node (lf 352291) (lf 1144024264971190300) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 8559955859918876213260) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638241481) (lf 3490133)) (node (node (lf 130304812884139) (lf 9371954894725486215220) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412361) (lf 6272631656766815633428) (lf 53331750412361) (lf 53331750412361)) (lf 7584211053) (lf 954870333050617872)))) (node (node (node (node (lf 1138823) (lf 116561319460892) (lf 1138823) (lf 1138823)) (node (lf 909327) (lf 8265096213702441074752) (lf 909327) (lf 909327)) (node (lf 15101206729) (lf 104463537258516) (lf 15101206729) (lf 15101206729)) (lf 16846332147)) (node (node (lf 13624500363) (lf 1117015865977405536) (lf 13624500363) (lf 13624500363)) (node (lf 3825623063) (lf 950363984509779982) (lf 3825623063) (lf 3825623063)) (node (lf 104576584825608356753915930) (lf 9002857874867945439268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615731)) (node (node (lf 14295408787) (lf 9298113855443775946768) (lf 14295408787) (lf 14295408787)) (node (lf 4362592313) (lf 14161674320) (lf 4362592313) (lf 4362592313)) (node (lf 7315693605) (lf 130854232637496) (lf 7315693605) (lf 7315693605)) (lf 3440925)) (node (node (lf 126455045701766) (lf 1144052852273938460) (lf 126455045701766) (lf 126455045701766)) (node (lf 15772278987) (lf 8707628891700623392780) (lf 15772278987) (lf 15772278987)) (lf 1941613) (lf 3178861))) (node (node (node (lf 2483200005) (lf 1008900885470511148) (lf 2483200005) (lf 2483200005)) (node (lf 133602810945683) (lf 9372062992111659581512) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327135043605) (lf 11141382182) (lf 64327135043605) (lf 64327135043605)) (lf 136905641320629)) (node (node (lf 9731940485) (lf 774698303697944592) (lf 9731940485) (lf 9731940485)) (node (lf 16711622837) (lf 1728672) (lf 16711622837) (lf 16711622837)) (node (lf 1843421) (lf 130853024677926) (lf 1843421) (lf 1843421)) (lf 14020088513050675347516)) (node (node (lf 14563942537) (lf 954857684640038940) (lf 14563942537) (lf 14563942537)) (node (lf 46734143692805) (lf 6272559592575707807752) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 8707908152260916215888) (lf 7047274535) (lf 7047274535)) (lf 3227955)) (node (node (lf 127555698196616) (lf 9298086849239174463532) (lf 127555698196616) (lf 127555698196616)) (node (lf 14832672909) (lf 8707718963693170966540) (lf 14832672909) (lf 14832672909)) (lf 15906676909) (lf 3449251))) (node (node (node (lf 2617319431) (lf 900827140743299136) (lf 2617319431) (lf 2617319431)) (node (lf 64325524332597) (lf 9372062998708729348180) (lf 64325524332597) (lf 64325524332597)) (node (lf 974871) (lf 882808891795603516) (lf 974871) (lf 974871)) (lf 9298262528114529304756)) (node (node (lf 1140973581) (lf 8855211853688846254096) (lf 1140973581) (lf 1140973581)) (node (lf 137451705614506) (lf 1062965521677123622) (lf 137451705614506) (lf 137451705614506)) (node (lf 123709823844512) (lf 114360618450986) (lf 123709823844512) (lf 123709823844512)) (lf 2089087)) (node (node (lf 1556640) (lf 927847081589604380) (lf 1556640) (lf 1556640)) (node (lf 15503794375) (lf 8707664918298619166728) (lf 15503794375) (lf 15503794375)) (lf 13282160193960349040712) (lf 3178821)) (node (node (lf 4094009381) (lf 8855301945472603127860) (lf 4094009381) (lf 4094009381)) (node (lf 131405666967755) (lf 8560090969007209201678) (lf 131405666967755) (lf 131405666967755)) (lf 140203907735759) (lf 139651063988259))) (node (node (node (lf 13490004103) (lf 1144019869408149568) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 1098994316682887176) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272277) (lf 6936741473815424745508) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466164312)) (node (node (lf 114909770817677) (lf 8855301925681393827856) (lf 114909770817677) (lf 114909770817677)) (node (lf 16980123837) (lf 950363987596787772) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 8707908135768241799218) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 1400995) (lf 1117005965339246620) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 1062937482385784844) (lf 128107132035269) (lf 128107132035269)) (lf 16712016073) (lf 3375457)) (node (node (lf 130303739076749) (lf 9298276004821570879540) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 8707601874500905631764) (lf 53331750412305) (lf 53331750412305)) (lf 62129722695761) (lf 1008913528579162128)))) (node (node (node (node (lf 1597579) (lf 131954482479132) (lf 1597579) (lf 1597579)) (node (lf 532497) (lf 9371900858127027437632) (lf 532497) (lf 532497)) (node (lf 15101206673) (lf 8707908119275567382548) (lf 15101206673) (lf 15101206673)) (lf 9224480056519836713138)) (node (node (lf 15944059559941) (lf 1117024662070427760) (lf 15944059559941) (lf 15944059559941)) (node (lf 11437512784544570687526) (lf 14161133582) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1728715) (lf 127554355527716) (lf 1728715) (lf 1728715)) (lf 17114833147)) (node (node (lf 14295670933) (lf 9298167898639304491024) (lf 14295670933) (lf 14295670933)) (node (lf 106115691421857) (lf 15570985064) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906709733) (lf 8560226102284798001212) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 12416508041) (lf 9297969755648862617644) (lf 12416508041) (lf 12416508041)) (node (lf 15906513099) (lf 8560090967907697573900) (lf 15906513099) (lf 15906513099)) (lf 13429788193594314358828) (lf 3342701))) (node (node (node (lf 10000343173) (lf 1116999921515298860) (lf 10000343173) (lf 10000343173)) (node (lf 33538930286643) (lf 9371954909019137376334) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704738771141) (lf 882798996190953514) (lf 134704738771141) (lf 134704738771141)) (lf 139104933028053)) (node (node (lf 1171471) (lf 927820693310242832) (lf 1171471) (lf 1171471)) (node (lf 12819341491) (lf 950363985986175012) (lf 12819341491) (lf 12819341491)) (node (lf 2072797) (lf 8707664936990316838954) (lf 2072797) (lf 2072797)) (lf 139105067245805)) (node (node (lf 118757994430600) (lf 1135001672419213340) (lf 118757994430600) (lf 118757994430600)) (node (lf 14295834821) (lf 1098966279136378888) (lf 14295834821) (lf 14295834821)) (node (lf 15638257831) (lf 8781713142954398154832) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 15772000427) (lf 8855446056262632734764) (lf 15772000427) (lf 15772000427)) (node (lf 990906280788394124) (lf 127552744914956) (lf 990906280788394124) (lf 990906280788394124)) (lf 69826572574799) (lf 3375485))) (node (node (node (lf 11208351879) (lf 927848738507571264) (lf 11208351879) (lf 11208351879)) (node (lf 33538661720085) (lf 9372081019704308629600) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023641) (lf 1098981673909780540) (lf 2023641) (lf 2023641)) (lf 991351)) (node (node (lf 44531361882121) (lf 7084360451406527102992) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723839311925) (lf 14161362986) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 129753781469226) (lf 876645) (lf 876645)) (lf 14093884494345342271550)) (node (node (lf 1581217) (lf 1116998268757737500) (lf 1581217) (lf 1581217)) (node (lf 8486430125394151096454) (lf 107761266884616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905372803303) (lf 3293509)) (node (node (lf 7315365933) (lf 7822347327737772490804) (lf 7315365933) (lf 7315365933)) (node (lf 131405532717199) (lf 103363622961166) (lf 131405532717199) (lf 131405532717199)) (lf 1144046262788374758) (lf 810727101253836816))) (node (node (node (lf 1187977) (lf 1144024269602144328) (lf 1187977) (lf 1187977)) (node (lf 134702591025301) (lf 950350790235832332) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272265) (lf 6936777502612443775012) (lf 15101272265) (lf 15101272265)) (lf 13872496542763149099064)) (node (node (lf 1812111379) (lf 7822320286348798918672) (lf 1812111379) (lf 1812111379)) (node (lf 139100905971885) (lf 1062965523153518652) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990891) (lf 130853829984306) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 10773348923200854310916) (lf 1117009263874179100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262142083443769540) (lf 6936714439023520940044) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8255283307) (lf 3490145)) (node (node (lf 1062952877763674252) (lf 7822320312737077985344) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843385361) (lf 7231889370199221420052) (lf 62127843385361) (lf 62127843385361)) (lf 13577312605488510992464) (lf 1134996725959720976))))) (node (node (node (node (node (lf 90119) (lf 107213926793244) (lf 90119) (lf 90119)) (node (lf 352271) (lf 9371846814931498893376) (lf 352271) (lf 352271)) (node (lf 16174948559) (lf 6936777493816350752788) (lf 16174948559) (lf 16174948559)) (lf 1085498367919587536)) (node (node (lf 1006739467) (lf 1144027568137027662) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 14161117196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2040025) (lf 8707691955289546227748) (lf 2040025) (lf 2040025)) (lf 1121531563521933496)) (node (node (lf 1220629) (lf 7822347307946563190800) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 12617244732) (lf 8523358271) (lf 8523358271)) (node (lf 8929278100447367282850) (lf 104465953177656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293453)) (node (node (lf 12148056197) (lf 1135030259721961500) (lf 12148056197) (lf 12148056197)) (node (lf 8560262142083443753096) (lf 90169349013516) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091) (lf 3309923))) (node (node (node (lf 872488965) (lf 139648916504604) (lf 872488965) (lf 872488965)) (node (lf 7583670289) (lf 9150666030031676768320) (lf 7583670289) (lf 7583670289)) (node (lf 696403) (lf 765702107344224292) (lf 696403) (lf 696403)) (lf 66528305913909)) (node (node (lf 9887652997286160605194) (lf 1135043453861691427) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4362543157) (lf 950363984912433172) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 93469628776486) (lf 6510321749) (lf 6510321749)) (lf 17114816747)) (node (node (lf 10805747849) (lf 9298275985030361579536) (lf 10805747849) (lf 10805747849)) (node (lf 1597507) (lf 15973638254) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 134153036005436) (lf 15906676933) (lf 15906676933)) (lf 3260715)) (node (node (lf 15637717129) (lf 8265006130714777223212) (lf 15637717129) (lf 15637717129)) (node (lf 14832771269) (lf 7010609501709550452748) (lf 14832771269) (lf 14832771269)) (lf 139104396091621) (lf 3424627))) (node (node (node (lf 13221601413) (lf 878307492533633076) (lf 13221601413) (lf 13221601413)) (node (lf 33538661834773) (lf 8855446078252865290324) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406036) (lf 936846589766008882) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664461525)) (node (node (lf 113809185431687) (lf 1134986279256293392) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819259563) (lf 1098994318561935396) (lf 12819259563) (lf 12819259563)) (node (lf 12986944728738600517712) (lf 103365502009386) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104127525053)) (node (node (lf 10478020865789331144716) (lf 954862082686615580) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369674949) (lf 7231889363602151653384) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 129757942218856) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 4094009387) (lf 9298276000423524368428) (lf 4094009387) (lf 4094009387)) (node (lf 1695823) (lf 81373390077966) (lf 1695823) (lf 1695823)) (lf 69826438291535) (lf 3359103))) (node (node (node (lf 9740205138888510980100) (lf 1080969474624847936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716973740197) (lf 950350789967396872) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 15570567272) (lf 1777753) (lf 1777753)) (lf 17114800375)) (node (node (lf 88520417992845) (lf 9150395787665754980368) (lf 88520417992845) (lf 88520417992845)) (node (lf 68723570810925) (lf 950362887816708152) (lf 68723570810925) (lf 68723570810925)) (node (lf 942147) (lf 101167015591986) (lf 942147) (lf 942147)) (lf 140204243271870)) (node (node (lf 15100813457) (lf 1080973869248479260) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 78074720927756) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803301) (lf 3293521)) (node (node (lf 95119232770189) (lf 8855446060660679245876) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416623758) (lf 846764700808478740) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1974385) (lf 864770297789153296)))) (node (node (node (node (lf 1204357) (lf 109964249595932) (lf 1204357) (lf 1204357)) (node (lf 909351) (lf 9150512907644345892928) (lf 909351) (lf 909351)) (node (lf 114912858284177) (lf 101165002326036) (lf 114912858284177) (lf 114912858284177)) (lf 7852679219)) (node (node (lf 13624254603) (lf 1080987066810892384) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 950357387439915022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007691) (lf 7674692301558441803812) (lf 1007691) (lf 1007691)) (lf 1121530463204868280)) (node (node (lf 10182836931262867980292) (lf 8265096187314162008080) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2089151) (lf 14161576004) (lf 2089151) (lf 2089151)) (node (lf 7047258149) (lf 114361557975096) (lf 7047258149) (lf 7047258149)) (lf 3293461)) (node (node (lf 8412526040113556504708) (lf 1144046255204073500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695947) (lf 6789167508031340363788) (lf 1695947) (lf 1695947)) (lf 16040943787) (lf 3228009))) (node (node (node (lf 1409392645) (lf 864785690951942188) (lf 1409392645) (lf 1409392645)) (node (lf 11289920812058490978322) (lf 9372062987713613070400) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990867) (lf 11007164452) (lf 1990867) (lf 1990867)) (lf 112434528969722038816768052)) (node (node (lf 9731940491) (lf 1144050655733727352) (lf 9731940491) (lf 9731940491)) (node (lf 12953526453) (lf 14161182740) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 104464745218086) (lf 6241820701) (lf 6241820701)) (lf 2072701)) (node (node (lf 14563844233) (lf 864785690750451740) (lf 14563844233) (lf 14563844233)) (node (lf 1663171) (lf 6567671468958578475016) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 114362363281476) (lf 15369543845) (lf 15369543845)) (lf 3260721)) (node (node (lf 127554490237064) (lf 9371810775139363586092) (lf 127554490237064) (lf 127554490237064)) (node (lf 14832771213) (lf 8707709956493916209164) (lf 14832771213) (lf 14832771213)) (lf 139104396091565) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 1116991674574110772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412501) (lf 9298239993616737894484) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 936849888300892216) (lf 974937) (lf 974937)) (lf 9298276040563618513076)) (node (node (lf 927820697673220230) (lf 7600833256674315042832) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 137451705696434) (lf 950362886608748582) (lf 137451705696434) (lf 137451705696434)) (node (lf 1585320401457315920) (lf 8707746001783609655338) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548160517701820)) (node (node (lf 10478164998020038557708) (lf 1135006070465789980) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 5302198343) (lf 93467615510536) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 134156257230956) (lf 66528037642313) (lf 66528037642313)) (lf 3506497)) (node (node (lf 59926403964965) (lf 7600923348458071916596) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 90169483231246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192090831) (lf 3473791))) (node (node (node (lf 9731907719) (lf 1135012670153392192) (lf 9731907719) (lf 9731907719)) (node (lf 134702322573477) (lf 1044951121154342920) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 91270471270436) (lf 6510288969) (lf 6510288969)) (lf 1144050661371822310)) (node (node (lf 114909770817679) (lf 7600923328666862616592) (lf 114909770817679) (lf 114909770817679)) (node (lf 11658900736126696718380) (lf 1071972722139840568) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1990885) (lf 8560172053591711318066) (lf 1990885) (lf 1990885)) (lf 3285391)) (node (node (lf 417827) (lf 954876376337989660) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 8707529812508821061644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905372803273) (lf 3359063)) (node (node (lf 130303739125901) (lf 9150666023434607001652) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 6567779561946705330196) (lf 62127843434569) (lf 62127843434569)) (lf 62129856913489) (lf 1008885487810928656)))) (node (node (node (node (lf 1204359) (lf 123156241842204) (lf 1204359) (lf 1204359)) (node (lf 532525) (lf 8855392024062220468288) (lf 532525) (lf 532525)) (node (lf 16174948553) (lf 8707745989688981749780) (lf 16174948553) (lf 16174948553)) (lf 16443662515)) (node (node (lf 909820592747806859) (lf 1135030264486920288) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4228325415) (lf 1062965520066510862) (lf 4228325415) (lf 4228325415)) (node (lf 1810643) (lf 103365099356196) (lf 1810643) (lf 1810643)) (lf 8389615723)) (node (node (lf 117110136283283) (lf 9371900831738748370960) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575929) (lf 1062977069569114216) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 134152767569976) (lf 7852564549) (lf 7852564549)) (lf 3178789)) (node (node (lf 12416508069) (lf 7084360466799689891884) (lf 12416508069) (lf 12416508069)) (node (lf 13893197963) (lf 9002776796880513089548) (lf 13893197963) (lf 13893197963)) (lf 68727060930605) (lf 3195245))) (node (node (node (lf 4630683653) (lf 1008900880973979692) (lf 4630683653) (lf 4630683653)) (node (lf 16308920467) (lf 8855392031758801862734) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 801734202898137130) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576213)) (node (node (lf 11611021453) (lf 810727101253779472) (lf 11611021453) (lf 11611021453)) (node (lf 1581241) (lf 950350791846445092) (lf 1581241) (lf 1581241)) (node (lf 16980386013) (lf 134151559610406) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675216444)) (node (node (lf 14564139169) (lf 1008900880973791260) (lf 14564139169) (lf 14564139169)) (node (lf 11953940559313576148996) (lf 8707529810309797806088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 8781695128555888640080) (lf 16040927463) (lf 16040927463)) (lf 3277107)) (node (node (lf 1400875) (lf 8265096202707324796972) (lf 1400875) (lf 1400875)) (node (lf 15906414733) (lf 104463000387596) (lf 15906414733) (lf 15906414733)) (lf 16980484269) (lf 3506553))) (node (node (node (lf 9597689991) (lf 927847081589604387) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 9372026976508780085344) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038938879508502) (lf 936852087324147772) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9298276040562678857908)) (node (node (lf 1140973577) (lf 9150359758868735950864) (lf 1140973577) (lf 1140973577)) (node (lf 1548349) (lf 1071972720931880998) (lf 1548349) (lf 1548349)) (node (lf 123709823778976) (lf 8707908131370195288106) (lf 123709823778976) (lf 123709823778976)) (lf 14093884496544902529118)) (node (node (lf 12751995022) (lf 954868679756480540) (lf 12751995022) (lf 12751995022)) (node (lf 13490512007) (lf 8781451894593591590920) (lf 13490512007) (lf 13490512007)) (lf 13282196222757368004680) (lf 3195205)) (node (node (lf 3020201997) (lf 9150449850652492824628) (lf 3020201997) (lf 3020201997)) (node (lf 114912858267791) (lf 8707664921597154050062) (lf 114912858267791) (lf 114912858267791)) (lf 140203773485263) (lf 107212047613968))) (node (node (node (lf 9731907717) (lf 1144019866924638272) (lf 9731907717) (lf 9731907717)) (node (lf 134702859493557) (lf 14161084424) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564368585) (lf 8707628904894762926116) (lf 14564368585) (lf 14564368585)) (lf 13872496543863466164280)) (node (node (lf 936828446616682632) (lf 9150449830861283524624) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12685058221) (lf 950367286131720252) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 127555295051826) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 1466531) (lf 1135020364117164060) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 10738565132) (lf 114912455598217) (lf 114912455598217)) (lf 9150666052579048063176) (lf 3408225)) (node (node (lf 846771849111306380) (lf 9372062981116543303732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434513) (lf 9002749779680795328532) (lf 62127843434513) (lf 62127843434513)) (lf 7584194665) (lf 1080953530431176720)))) (node (node (node (node (lf 1335443) (lf 136350381572124) (lf 1335443) (lf 1335443)) (node (lf 925761) (lf 8855446067257749012544) (lf 925761) (lf 925761)) (node (lf 16174948497) (lf 127553281785876) (lf 16174948497) (lf 16174948497)) (lf 2007157)) (node (node (lf 24740957921293) (lf 1135039058432458864) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544570687510) (lf 950349691261059092) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 2056403) (lf 129753378816036) (lf 2056403) (lf 2056403)) (lf 16980599027)) (node (node (lf 117110136283269) (lf 9371954874934276915216) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691389089) (lf 1071986467847127148) (lf 106115691389089) (lf 106115691389089)) (node (lf 16443580645) (lf 114361826410556) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 15637880999) (lf 9371756731943835041836) (lf 15637880999) (lf 15637880999)) (node (lf 14027415693) (lf 8707664920497642422284) (lf 14027415693) (lf 14027415693)) (lf 139104396091627) (lf 3285391))) (node (node (node (lf 11074084997) (lf 1135001675037114412) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579237) (lf 9150666037728258162766) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 1044928582776586282) (lf 134705007206549) (lf 134705007206549)) (lf 139104933028021)) (node (node (lf 5301739535) (lf 954842291477118992) (lf 5301739535) (lf 5301739535)) (node (lf 12819341483) (lf 950373881590972452) (lf 12819341483) (lf 12819341483)) (node (lf 794719) (lf 97867943788586) (lf 794719) (lf 794719)) (lf 139105067245757)) (node (node (lf 118759605141652) (lf 1144008871808172060) (lf 118759605141652) (lf 118759605141652)) (node (lf 15369576645) (lf 10738532360) (lf 15369576645) (lf 15369576645)) (node (lf 16577847527) (lf 129756331606096) (lf 16577847527) (lf 16577847527)) (lf 3178813)) (node (node (lf 15771984011) (lf 9150593961442522431532) (lf 15771984011) (lf 15771984011)) (node (lf 1062963874826322060) (lf 9003074034455920082956) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 8523751535) (lf 3391869))) (node (node (node (lf 13355835527) (lf 954868685058244672) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299813) (lf 9298276037806919712880) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728711) (lf 12617777212) (lf 1728711) (lf 1728711)) (lf 8523800691)) (node (node (lf 5435957261) (lf 7379508356586416799760) (lf 5435957261) (lf 5435957261)) (node (lf 35738221912093) (lf 950362887414054962) (lf 35738221912093) (lf 35738221912093)) (node (lf 942181) (lf 130853293113386) (lf 942181) (lf 942181)) (lf 140204310388927)) (node (node (lf 1843361) (lf 1135012667535654940) (lf 1843361) (lf 1843361)) (node (lf 1646665) (lf 114358336749576) (lf 1646665) (lf 1646665)) (lf 132506789404873) (lf 3342661)) (node (node (lf 7315234829) (lf 9150512901047276126260) (lf 7315234829) (lf 7315234829)) (node (lf 131405532684431) (lf 114358739402766) (lf 131405532684431) (lf 131405532684431)) (lf 1080995317913796814) (lf 810727102260609040))) (node (node (node (lf 13490069641) (lf 954876383787122766) (lf 13490069641) (lf 13490069641)) (node (lf 103915996881045) (lf 950362884863918092) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950553) (lf 8707664933691781955620) (lf 16711950553) (lf 16711950553)) (lf 136905775554793)) (node (node (lf 3422724115) (lf 8855337954478412857360) (lf 3422724115) (lf 3422724115)) (node (lf 1135012671898681516) (lf 1071972722408276028) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925315) (lf 134152364916786) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 88255274414894044026257412) (lf 1135023662652096540) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7969930299079227113608) (lf 7231862344203410636812) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315742795) (lf 3514795)) (node (node (lf 8707709974640019669132) (lf 8265042170506912530496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 8560054943508725055508) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107241) (lf 1135014318145765392))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98966985670684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 909355) (lf 7822347334334842257472) (lf 909355) (lf 909355)) (node (lf 14027448465) (lf 97866467393556) (lf 14027448465) (lf 14027448465)) (lf 132507124990160)) (node (node (lf 2885787659) (lf 1008922877850550356) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424759972) (lf 950340894765252622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 9002839860469435924516) (lf 761931) (lf 761931)) (lf 1121531563521802424)) (node (node (lf 46731190509587) (lf 9150512881256066826256) (lf 46731190509587) (lf 46731190509587)) (node (lf 1040447) (lf 1071972722542493758) (lf 1040447) (lf 1040447)) (node (lf 7315726437) (lf 107764488110136) (lf 7315726437) (lf 7315726437)) (lf 3326221)) (node (node (lf 15369412773) (lf 1144037459110920220) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 6272640659568023879692) (lf 1663051) (lf 1663051)) (lf 15906726059) (lf 3342691))) (node (node (node (lf 1409359877) (lf 139651063988252) (lf 1409359877) (lf 1409359877)) (node (lf 7583834129) (lf 9298239982621621616704) (lf 7583834129) (lf 7583834129)) (node (lf 942163) (lf 846766900637040676) (lf 942163) (lf 942163)) (lf 68727329300565)) (node (node (lf 9887652997285959254020) (lf 1135043456478969976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8120639541) (lf 1062965520469164052) (lf 8120639541) (lf 8120639541)) (node (lf 8389402717) (lf 97867675353126) (lf 8389402717) (lf 8389402717)) (lf 2089211)) (node (node (lf 12416458901) (lf 9372062961325334003728) (lf 12416458901) (lf 12416458901)) (node (lf 565315) (lf 16376291444) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 114361960628286) (lf 15906676901) (lf 15906676901)) (lf 3309867)) (node (node (lf 15637880969) (lf 8855301941074556616748) (lf 15637880969) (lf 15637880969)) (node (lf 15906513093) (lf 7231970430594467725324) (lf 15906513093) (lf 15906513093)) (lf 16175177957) (lf 3178869))) (node (node (node (lf 11074183301) (lf 927840484519739427) (lf 11074183301) (lf 11074183301)) (node (lf 64325524299827) (lf 9150593983432754987092) (lf 64325524299827) (lf 64325524299827)) (node (lf 9002984002601856041108) (lf 1098976176351641650) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664461493)) (node (node (lf 13892722831) (lf 1143993478645252112) (lf 13892722831) (lf 13892722831)) (node (lf 16845889707) (lf 14161313828) (lf 16845889707) (lf 16845889707)) (node (lf 12986944728738600517712) (lf 104465013653546) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139548161054703836)) (node (node (lf 10478164980977407000588) (lf 1008905279020367900) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14295801989) (lf 7674611221371986198536) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 130857453863016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425)) (node (node (lf 3020251149) (lf 9372062976718496792620) (lf 3020251149) (lf 3020251149)) (node (lf 61028331806735) (lf 765699907113009166) (lf 61028331806735) (lf 61028331806735)) (lf 8523735143) (lf 3383707))) (node (node (node (lf 1188989884648439812) (lf 1080971125838446656) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103915996995749) (lf 950360685572194312) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288981) (lf 15839002732) (lf 6510288981) (lf 6510288981)) (lf 16712130791)) (node (node (lf 114908697059469) (lf 9297969740255699828752) (lf 114908697059469) (lf 114908697059469)) (node (lf 68723570810909) (lf 950363987328352312) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 9002857882564526833714) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1148555360443678910)) (node (node (lf 15101075617) (lf 1117002666804314140) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874249) (lf 6272559594774731063308) (lf 57729796874249) (lf 57729796874249)) (lf 16175145189) (lf 3391829)) (node (node (lf 130303739125925) (lf 9150593965840568942644) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071970524325265550) (lf 1098966279941685268) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 62129856946281) (lf 878307490117713936)))) (node (node (node (node (lf 1335429) (lf 113262784528412) (lf 1335429) (lf 1335429)) (node (lf 516111) (lf 9298086860234290741312) (lf 516111) (lf 516111)) (node (lf 132506252353743) (lf 9002857866071852417044) (lf 132506252353743) (lf 132506252353743)) (lf 111830139851395719213236274)) (node (node (lf 11476787339) (lf 1080987068958376032) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 950360685974847502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 614427) (lf 8560136017098110894116) (lf 614427) (lf 614427)) (lf 2056315)) (node (node (lf 10182981059645083369476) (lf 8855391997673941401616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581121) (lf 1044951125986181200) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 8781713129760258621496) (lf 7852630117) (lf 7852630117)) (lf 3326229)) (node (node (lf 1368103) (lf 1135043453861691420) (lf 1368103) (lf 1368103)) (node (lf 1925323) (lf 6936741460621285212172) (lf 1925323) (lf 1925323)) (lf 16846250155) (lf 3309929))) (node (node (node (lf 2483134469) (lf 878307491996762156) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 9372081002112122585152) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 765703206855852070) (lf 1728659) (lf 1728659)) (lf 139104933028083)) (node (node (lf 11610988683) (lf 1144050657881211000) (lf 11610988683) (lf 11610988683)) (node (lf 1515701) (lf 116011094507580) (lf 1515701) (lf 1515701)) (node (lf 8389369885) (lf 114360350015526) (lf 8389369885) (lf 8389369885)) (lf 68727329366077)) (node (node (lf 14564139157) (lf 900814488306286620) (lf 14564139157) (lf 14564139157)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 129755526299716) (lf 1892455) (lf 1892455)) (lf 3309873)) (node (node (lf 1044936279761125512) (lf 9150485875051465343020) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15906513037) (lf 8781496932788888633356) (lf 15906513037) (lf 15906513037)) (lf 16175177901) (lf 3408249))) (node (node (node (lf 1105927) (lf 1144021519816441908) (lf 1105927) (lf 1105927)) (node (lf 33538930286629) (lf 9372026969911710318676) (lf 33538930286629) (lf 33538930286629)) (node (lf 729111) (lf 1098979474886524984) (lf 729111) (lf 729111)) (lf 9298276040563618382004)) (node (node (lf 1187857) (lf 7822194185559232315408) (lf 1187857) (lf 1187857)) (node (lf 137451705696426) (lf 950363986120392742) (lf 137451705696426) (lf 137451705696426)) (node (lf 123709823844560) (lf 107763548586026) (lf 123709823844560) (lf 123709823844560)) (lf 9335178535360133824700)) (node (node (lf 12819112079) (lf 1144013269854748700) (lf 12819112079) (lf 12819112079)) (node (lf 6912860231) (lf 7231925392399170682888) (lf 6912860231) (lf 6912860231)) (node (lf 108807751488355205487820872) (lf 134156391448686) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522881)) (node (node (lf 59927477723179) (lf 7822284277342989189172) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929432590) (lf 91268994875406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 1122439) (lf 1135014321366990912) (lf 1122439) (lf 1122439)) (node (lf 134702322573461) (lf 1062965519663857672) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967257) (lf 6567806592340562624548) (lf 8120967257) (lf 8120967257)) (lf 2039929)) (node (node (lf 88520417976457) (lf 7822284257551779889168) (lf 88520417976457) (lf 88520417976457)) (node (lf 11658900734476825231388) (lf 1098994319904112696) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1876163) (lf 8707746006181656166450) (lf 1876163) (lf 1876163)) (lf 3293443)) (node (node (lf 1351843) (lf 1008919572671741980) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 81373255860236) (lf 110514274869385) (lf 110514274869385)) (lf 16712081641) (lf 3359067)) (node (node (lf 103915460010125) (lf 9298239976024551850036) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523123217) (lf 6789140490831622602772) (lf 44535523123217) (lf 44535523123217)) (lf 7584211049) (lf 1008895936393117712)))) (node (node (node (node (lf 1597575) (lf 123158389325852) (lf 1597575) (lf 1597575)) (node (lf 368657) (lf 9150539929242110165056) (lf 368657) (lf 368657)) (node (lf 14027399313) (lf 8560226080294565445652) (lf 14027399313) (lf 14027399313)) (lf 16577880243)) (node (node (lf 1155085) (lf 1144037461594194016) (lf 1155085) (lf 1155085)) (node (lf 4228276247) (lf 1071972719321268238) (lf 4228276247) (lf 4228276247)) (node (lf 1810635) (lf 104464611000356) (lf 1810635) (lf 1810635)) (lf 8523833459)) (node (node (lf 12147925125) (lf 8855446040869469945872) (lf 12147925125) (lf 12147925125)) (node (lf 1441187619047702584) (lf 1071984268823871592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 104466221613116) (lf 7852564517) (lf 7852564517)) (lf 3195173)) (node (node (lf 11208532105) (lf 7822230229749414133804) (lf 11208532105) (lf 11208532105)) (node (lf 15772246155) (lf 93467883945996) (lf 15772246155) (lf 15772246155)) (lf 110016824881924623630630956) (lf 3244397))) (node (node (node (lf 4630814725) (lf 1008913530458210348) (lf 4630814725) (lf 4630814725)) (node (lf 1089970077883973778) (lf 9371900865823608832078) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762089264516544363790356) (lf 828755800662409258) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576181)) (node (node (lf 11610988677) (lf 864770297587531792) (lf 11610988677) (lf 11610988677)) (node (lf 16711688377) (lf 950360687451242532) (lf 16711688377) (lf 16711688377)) (node (lf 1810645) (lf 7231925411090868355114) (lf 1810645) (lf 1810645)) (lf 14020088513050138345532)) (node (node (lf 14564139145) (lf 1080958476085461020) (lf 14564139145) (lf 14564139145)) (node (lf 97926681115941660810297348) (lf 81372987424776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 9003056057440805912656) (lf 16577798375) (lf 16577798375)) (lf 3309875)) (node (node (lf 10994736873683535806474) (lf 8855392013067104190508) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906611341) (lf 107761535320076) (lf 15906611341) (lf 15906611341)) (lf 9298240007368016167084) (lf 3187075))) (node (node (node (lf 11208302727) (lf 927847087293972544) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 9298276029010826690656) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 1044938478381236284) (lf 1777875) (lf 1777875)) (lf 2023543)) (node (node (lf 5435957263) (lf 9297933711458680799248) (lf 5435957263) (lf 5435957263)) (node (lf 35738221977645) (lf 1098994318696153126) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709555343520) (lf 127554758180906) (lf 123709555343520) (lf 123709555343520)) (lf 14093884496544902398014)) (node (node (lf 1556622) (lf 1008911876090232860) (lf 1556622) (lf 1556622)) (node (lf 15503843527) (lf 101164197019656) (lf 15503843527) (lf 15503843527)) (lf 13282196226605860044872) (lf 3227973)) (node (node (lf 7315234853) (lf 9298023803242437673012) (lf 7315234853) (lf 7315234853)) (node (lf 131405666967695) (lf 97866064740366) (lf 131405666967695) (lf 131405666967695)) (lf 140203773452495) (lf 774698303698001936))) (node (node (node (lf 1122437) (lf 1144021520621748288) (lf 1122437) (lf 1122437)) (node (lf 101716973625493) (lf 116009215295500) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885013) (lf 93469494558756) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466033208)) (node (node (lf 936836693155233928) (lf 9298023783451228373008) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980091061) (lf 950373883201585212) (lf 16980091061) (lf 16980091061)) (node (lf 1892547) (lf 8781713126461723738162) (lf 1892547) (lf 1892547)) (lf 3227913)) (node (node (lf 1351717) (lf 1144027563506122780) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 6272631652368769122316) (lf 128106595131529) (lf 128106595131529)) (lf 1925227) (lf 3440993)) (node (node (lf 1062952877763674276) (lf 9372080995515052818484) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192777) (lf 90169885884436) (lf 62128917192777) (lf 62128917192777)) (lf 7584194641) (lf 1080971122617221136)))) (node (node (node (node (lf 1597587) (lf 136352529055772) (lf 1597587) (lf 1597587)) (node (lf 925713) (lf 9150593972437638709312) (lf 925713) (lf 925713)) (node (lf 132505178546321) (lf 129752305074196) (lf 132505178546321) (lf 132505178546321)) (lf 68727329415253)) (node (node (lf 80999653353768227677749252) (lf 1135039060579942512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437512784544570589206) (lf 950350790772703252) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2056395) (lf 130852890460196) (lf 2056395) (lf 2056395)) (lf 16980599019)) (node (node (lf 954862087049461892) (lf 9150666003643397701648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115557171361) (lf 1099008065611399276) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638241477) (lf 127555966140476) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 15637733513) (lf 7379562415175108132908) (lf 15637733513) (lf 15637733513)) (node (lf 15906463941) (lf 97865930522636) (lf 15906463941) (lf 15906463941)) (lf 16175177963) (lf 3457393))) (node (node (node (lf 13221568645) (lf 1135014320024813612) (lf 13221568645) (lf 13221568645)) (node (lf 31339638579221) (lf 9298239990318203011150) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 1062942981286101034) (lf 134704470204565) (lf 134704470204565)) (lf 136905641205973)) (node (node (lf 9731956875) (lf 1008885487810871312) (lf 9731956875) (lf 9731956875)) (node (lf 12685041835) (lf 1044951123033391140) (lf 12685041835) (lf 12685041835)) (node (lf 778319) (lf 8707691958588081111082) (lf 778319) (lf 778319)) (lf 139105067180221)) (node (node (lf 118759605043336) (lf 864790088797028380) (lf 118759605043336) (lf 118759605043336)) (node (lf 13490495621) (lf 90169080578056) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 130855843250256) (lf 16040911047) (lf 16040911047)) (lf 3244349)) (node (node (lf 1053936882281627786) (lf 9298167914032467279916) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062970472298791052) (lf 129751768203276) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 7584211023) (lf 3416479))) (node (node (node (lf 13356032135) (lf 954870336271843392) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299797) (lf 9372063014101892137072) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 12751994942) (lf 2023635) (lf 2023635)) (lf 8523800679)) (node (node (lf 5435957257) (lf 7822230214356251344912) (lf 5435957257) (lf 5435957257)) (node (lf 68723839311917) (lf 950363986925699122) (lf 68723839311917) (lf 68723839311917)) (node (lf 876647) (lf 134151828045866) (lf 876647) (lf 876647)) (lf 140204511772910)) (node (node (lf 12953329809) (lf 1144019866924613660) (lf 12953329809) (lf 12953329809)) (node (lf 57729259987013) (lf 129751499767816) (lf 57729259987013) (lf 57729259987013)) (lf 16175145191) (lf 3424585)) (node (node (lf 33538124849165) (lf 8265096207105371308084) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071971074416656582) (lf 134149948997646) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1144046262788374734) (lf 878300893047848976))) (node (node (node (lf 13490069641) (lf 1008919579315667022) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460773) (lf 950363984375562252) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843417) (lf 9002812838871671652388) (lf 1843417) (lf 1843417)) (lf 136905641238745)) (node (node (lf 3422740499) (lf 9150485859658302554128) (lf 3422740499) (lf 3422740499)) (node (lf 1564735) (lf 1098994320172548156) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 7010609525898806263864) (lf 1925283) (lf 1925283)) (lf 3195149)) (node (node (lf 12148121765) (lf 1144030862041055260) (lf 12148121765) (lf 12148121765)) (node (lf 8560226109437932765320) (lf 7674584201973245181964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315742763) (lf 3539297)) (node (node (lf 1062952877763625100) (lf 8855337980866691924032) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396716465226540187664) (lf 8707628896098669903892) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 132507192107217) (lf 1144003925214478352))))))
set_option maxRecDepth 524288 in
private def p26178 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39444d14eab8c7a0acc3424e4186a21034720444588f21112754c0b3004110de21284369d4f19644d64d6b88fe35aa389c4771ca11bbe08587128c93001c3b886ee888b19242224d9582e636523bec51b0a091dae212810508711d463be876a8e131d4438447618f8e1d8239ac1730e693a9625a8ea382ba134a750c49109120522728c4291ca13a16227844d053d38ee212846b0216189425684389c3b10a471d4dd78852375a3d0c4bd1cce3874742479f8f421e7a74fc4bb1d3b16ac3634e9b8cce156c3414441895212f431d89a3084a119c2208d77098d39fe25d86c68883187431d8e7f13450d061a084409d3312ec2504e97856618f43648e970d0d394631d8e50888b10a425c84448f0f05640a88141027a02fc3c34e978b4a16747254e9589761b323c3c11100d903fe27380ff0f0e1d1439c4e9388521112748c6590d220c147044e779cee19da704c4c11c1104763488e8e822b047408a80209d1f0b9c3118dee9d1b0e342504e8b82260082744c6350a09378e2378d550c4a378a743c3051cc93a161558e8385b20c5a732c4bd094e1a447324e8188f204f273fc10b087139f621286210871134e23f84d29cf711e471f4e7980fa35e273bc5590f5d01b603a806d004139d632c8df89bdf12f423784a71bdd1cee3e3873a9ce738543d6476d869a11563e3876d08a939c6334866b0a090bbe39e82ee8e9f1d443a74e6f8f9a1d8e3d087629cdb0c0418b4e6b8c4619da734c38d07bd399e23784a90991399636b8e170991398e27387870e8a1ce410680ff85360a7c07f822c888b046c2224e6188e2397e2a68678898b11b41fb84c49cbb031c6b74e5b885a128272cc5651cae1412726c4c10cc2393272bc59d0d3e1b1a72ac46d07f2131a729c30902a5394625c84449c9f12cc20d84d09c9b0c1c36b4e4b8cce198c2824e498d220b84703c3031c0e382a6efcddf0f89391e2e983de8d4b0f5c2ee46a38d4a1a8c2824e45885a1a8c30d4e438d4e0c343734e41818e0f8271fc429096e111271ec429088938ee19d84409c73101c1c683ba9c6f129c25e87730f76132c2fb86b69c6b146c2db4e33885211023bdc77d0ef538c61c384b7094138be0ac8e009c5b0d542314ded8aca37b220cc419099d38ae31986410a09389e332862f0c721a6c7134713884a1c4a714c2e118b9389e36f8e258b96173c2824e23890a04f2710c0bf02a1387e6aa83171c3b1dec3be874c9c3712042b6868a9bef37dc3b34e1988fa37fa70bc7731c2b1f1c3e24e138d42384625d85ab0d99383e1708dda9c1b1a44705c4c10cc20c0c36b4dfd821637f2258c4b109a5382636b8e078f8a1f1c3a383169c0b16f436c4e038cc20c0c6fc4e01861a054a6b9c35107051f066b986b48f7b1efc3de47698f821da421c4dff8966134a3b4c7b30ed137f62568dfb884a119c21c8d771aa937e626086911bb61b5c3de8df78f7e1f226fac6a70cca0c2c3704df388fa3792389c4390ed21ecc38981489be314d436f4def8d6a13246b9cd730f7937b6332855b0a0a1a942e586de9bd710a431f8d7d0a0937a630e86b49bcf18bc31c85048e231efc3884de5896a134a6f1c6771bc31dec3be87b49bbf1f1c3a34ddd8cca1b826edc6910d690e5e1cb84a09bb311dc343417b806e05ea6ebc4b70676110a2a2c08b1b29150e2a2854308c537562c685da9ba714a421f86549b5336a438b4db98a7636e239fc5410bb51c66175873f0e31004e2a0858d0026064a6e8c5290c991d063ce87409b9f14d42ed4dcd890215cc3444dcb811e06fa19cc32706711d6e3b8875a9b930e8c1db84a09b8f1b0417e4dc5876612822cbc5e70b2d1b462f386d09b870d540104dc1864e10cc19b4dbf828636f22cbc5790b2d36f604280d3013d1ea623a84628de71bcc3d446858d0a116c346478d8f561e326ddc5810b6d36e602d81928dff1ee437f4db789f6176a374c6e9000d36d602d81bf09e6064a6d9c5270b6d1cfe3d5873e9b6317bc2a84daf8f561e5a6d6c3270a2a10cc19c4dab82de011c13e818c8f270ec41cf84a08e631edc39846d18af214c42cb84e70f261edc3c046c98d921264368475980be118a376c0fd0eb21bb4385810e9b531ee4394479b8de61e6a6d3c7930b311616195805d07ba14fc1ad45838b0616142504da58b02176a6d1c16f0a5618540c6800d046d368630a864c8e6b161c0df47218dda1cd237ec3c30df91c36194804b0a5a0d22378c6f10e190f0e3db87208027004c0df43bd8786125c1de4d9f89060e0a382c7710e0936763808d9b8f561d5a6ccc7971b2f1eac38c4d958b1a06fa6c9c4b108e613426c8c51f0ae9363e29286c69b1b185413686509b17239448886291249362630a851d0c95361e23e84d29b0b0e341f04d838b1a17722c7c58f037d36061688d7f8d561aa4282438586a60d540c9437f870a11641bf4d7d8b1616242504d7b890604fa6bcc483028135de3ba85598f7e1d9a2abc55909b2155a6bac7111ae71efc3ba4d71855e046c09f4d6f86a20e3420083e09adb1a9c3714d6b882635a625984ce9acf1a8436745e1871a0ee22efc5e109e6177a6b2c4850281358e2ea80cc9ac314742ba4d5f8b4216c42824d5d88c2116c6adc0810701356603d813a9aaf0abc09f4d55897a119c25284c8811b02342504d53820208da6a8c16902f5) (q (ReplayFast.packedGroup 6 0x3c1e10f88ca9d8b055c17f830d135a3a9e3308efa9cbf15a4282476b8546196c72f4655890a0ae409f44c9869a1952220c76b134a268c22081050ae202042528467082a0dfc1978f06888302044968d7b099226ac22089a905460abc4ca865b1bc511062b8808109060ae475586851c362654230844107d20e0a264c081094a119c26489a90c4235543ba8559087238ec0828995055e35ea264c08105723b142644e67850a36241474e558ec61de23b5c483134a268c2528467125a020472a89a91d821dd42ac8e3b132a0abc0a089a508ce269c2528e5513523b043ba8559010238ec4ca82af0ed63d746bd8105086e0cbc21c861d07fa1c443b98e150ec2120c415882f09763d7c20089a11d4e399c1c085631e6612ec1cd86c69e6712ec250842d1abe0f0479986ce9d4f1a6c7538f3e9ebf0204241882b105e0df41bf83530ad61a7c7334f5d82b2232a7adc1850041395604084a508ce0ae476087750ab235ec0828439086e18741978e548ed702044d284a508ce26ac76087750ab21dac4d48e3b0c42265421c82af1d8b04146bd476b810226942528467057215cc762876b1af53cf62a486729d8b26ac30e86291d8a1a12258ce150ec21a442dd86d508a20f3a239c4730961375e23a84b90b5610546eb833b1e793d662b786849eaf14d42ee4e779cee10e2792cf250f9935c620a8d709eab3d3c4d04f538ebe0daa7a8c49f07813d3e05e80e09e9b1a843634f4b8d4e1b827a4c69f09413cfe347869b1e7e26b27a3c61d0ed53d1634886d49e87114c33b4f419bd60e0279fc5bb0da93b1e34d8ec69e7b0ee41de83911e77010405c4f39871e1412798c7611c2a3cc279bce3b0c4a39da79acd5f071e0ee2799c2d5012e0532798c3c91e5f123436a4f2d8c3a38f2795c3930b9a0f7a794c5790a0e154c2cc8f278f061e2a792c76307993c8e3488f218cb21b5278fc2c909413c760478d949e3719642604f198b921b6a75ac61d1d69399e1a5845d06a212844d083871ccd3c5e1c883ba9e2b1964732465f869a0f2a32ec691105a20a417f8e650db2197c32e85c31e271544375c6eb0f153c4629185b69e1f0e3c2504f0d894a18846aa8d7708693c2e35f84a09e1301fc24085731da93c1e21b8f058ab21dd47604f03894a18947774f01879e39bc36c4eff886e15643ba84c69def3bdc3734efd8cb23bee34884c09df33a8435a4ef78b720f3a72ac4810ae639541c04ef5869a0f3a32ac5bf079d193e32a84ed0c9d3bce23e84d69b5335446d482289de312943108eef898e35dc21c4eed8a82064a6becd7d0bb93bae17f81569dd31a6c3714ee78c921dba772c5bd0db511ee23d84ce86d30da43394ee388ea375a770c04b0a5a06321b4c45106d13b7e2a6867a9dbb1ddc2664ecb8ebe1e042a6836908a219e2733c5bf0791395623086889c1f26b417f8e649bf715cc3424deb88c21a2a6dac5bd0da936be2de83070db535c619d857306fd1f1e38e870501511efe1a8837a8f7300ec01f84428f6f0d1471947b38c3a164c35847b18c6237aa3d5c4791b5d18ce24286328ddb090437647a5894a37ea3d1c25f1d951e7625e8e5482f714640bd4795895e383a3c8c4bd1ccd1e160b98db48b2f141c2cb401382e6004a36bc4791ae1133625e84cc845b05b411641b782d606da19ac32706690cde193833682fb05a40be43cb897e0f2a21cc425087110d62128434899712f426544c189821b5a36cc4c10db11b5626086d487a312fc1e843cf897e0f3a1e4c4bf07910f3625f83cc82f305a40bc40078f56001a37bc7ab0ded1bae3dc86ea8eab1ee43aa47178f721c5a3c1c7b90f29183e3d9860e8f031ecc3d847718f7e1e02249c7c709251d163a287908ebb1d143ae47658ee21d9237cc7710df11c2e3ce870a89cf1edc27346e98f6e1ba2307c7a50c1d1e063d1860e89cf1e04273476f8f0a139a375c78309cd124e3b78492800f1bac00344c5897a1312263c4bd098d387623a84b71c391b6e26086da868312e41a04ead89063ab26d6c0351b5936e60b88db89b9705cc6e5454582e615126c6c52b1b19368e1368da2870b05c41c24edb8a82360a2c7c1730b1d06360b7818c86930ca41a4461b885a186a081c42f0205064e0b88192889310a422444438852110a223c429088d0d6e195835a837f05cc0df423782ea08da6a9c1751aa51d9e23d87669db31a6c6ee4e458cd2391272cc6870d0a3a6c3318e589daf0d4c2314ed586a210341c14ed3871a0efa768c56d0d053b3e7398676868310a432283409be319ac6f8459d8b3a39c2766c35108c53b2e12c8261190536be09e8141022601b23b4c6290ed11d9e259841309a11d5e2cc868d9b5e1d5a264c56d08ce12bc25e848109921dd43df8767084a10e430e8629132a0acc34646ef8c521bba3b4c425095e0b9c3b44ded88d20db41a58451069a1b544d085b9080a39a23b4c6b502161da2319c66505661a1c34586331bd93b263538ec7861a1b82762c2b313293b0e05f80c30041106625984188ddf12bc17386ee9d8312f42644ebf823638fa75ec65b0ced3aee1c684b308060ee275cc15d02a53ade1838e649d6b041471e4eb3820a04f234fc69f0d3a1412758c40707711d7e3d9875e9d5f0b543654ead82b201f409d47c58f8e13043e286d68e671eac3994e0589823812728c1050216) (ReplayFast.packedGroup 6 0x150c7824639897218ec31c4edd9d1e049c092809902320dac22289a708f20d042b8818d03653a3e4d2892d09520dac04c8445132a12e423c87131c7a26a430e846f1df23b024d5c08901710dae04c89a51356129c76e899f08da3b043ba87111dbe26a4496836b020a046c4ca82e71d423a3a1b5c9ab1dba267c4d2846d094e3b043bb87811dbe26a479e875f013211e409f806100f6232c1fc84b706d60d14221436b934a11b44d3809908f210a4415882f096e110c197836b06960d3423189a1080a0e341ef84a10a7a35fa79ec2af0dd2188c4ca4edf934a129c76e899f08da3b043ba87bd134e026423c82b90ade19744d68691125a1a1430e86430d6a0b9c4ca4edd934a129c04c847901023b744d4846f1d821dd43bb87110f0224b436b899505ce188c74786e91d42041409f4edd8102269c6b880989d970fa46aec4610705269e4d28099125a12a46ae8445132a269c7a789a908de3b043bb87811d96187476e8f3d133e0a9c76f4f3d8dd235e60408d789dbb3b740938125013204646ae84451d9619140c6861d125a26942548f4f135211bc76087770f0206cc32d8f3c9eab0d441ef4ecb813211e46ae84b91c660cbc49689a5134e12a47a789a908de3b043bb8445132a38744cf83f7054e3b2a7a7c09908f2357425c863b1c660ae4415882f068a1a1c33186671e9b357c782c69f0d8d3b7604c8d5d0972269c23c89a50e26110c71e89a9065e18742378f05133e0fdc2a68f071db93cfe037813a9df31ddc3c08ebd854e3af26aec9a7013226944d584a71e7e041408d8119125a265417e82e71e9a26a415c8d5d133e13143ba87110f7a3d3c30e8ef89e9f340c3428d250ad2095c0c68c949e9b0b9c253846f0c463b043ba8f458e221ef477c4d5d88f20ae42b98dfb0d1610fc6ae4f3f934a269c4d584a7013211e479f89a908de3b043bb87810ebe3c144cf83f70a9a0da625b8e3f0886187419783689e7f026415c892d135611e425b8e3f088618fc3218347132a0bf40c682e71822340c12a8c949e0f1e043af83689e0b3b8c04c4ded8ef6132a4d1c06f0ca916762d2859c8f13198c30d476b8ade3aaa31cc48505723962220c4850ade0ae434540998ed611044cf89a5134612942338099020a1e244d58639135216ac25d8ded087215643d787750dd2131c1fc83eb119626842f080490692147c296807b036537b66f689a29d8f03140104639820a267c4d184a508ce3b1c30e8639087215643ba84c707d626842d584bb0bc201241a44ec78ade0ae43424789820a268c25284670f1226a43108ec48f1304144d184a508ce1e24762cf050871383e1a48525077d1e264d18629132a0acc6aa87750ab2268c252810508ce10e430e86211eb226a204cce0f01321dac220899f134a16ac25d878907d20fe41f588cb13420e342f083bf008a0d24274851f0a5a01ec0d680f71ca3016c0c947899c1e12ec3b585ab013211044cf89a51346129423384c70ee61dd43bb877f0ec215643c087091d8a10d421c832f0bc226841a6878913521ba409c806100f6232c7a780971de20f023c4c4851ca218f43c489949d8b383c3b5861d1ca312ec2d58f4c9c1f26ac04c89a51346119c7b189a902a6380432d8e0e86db1214159813c81331dac220899f134a268c25284671aaa1dcc3ba87770efe1d842ac875f0e12056446583f901320db44d48e51097616ac76287810dd20cbc25d85ab0bc226841a68ef10782025c7a7806106ca04fc339845b0cb23b1c4d64ef1870e02f41e54ec58c3a189441489949ca3268c4d28467094a11044cf876b1aaa1dd42ac87770ebe056446583f901320db44d484351bdb18944ca8da78c3a20b62d584bb10531a8417b86ce86db20b4414832f097616ac2f089a1069a0db403086548bc310142f048298ade20a2416c4850a923aac4ca882906ca20b43c48438905b1874219868502622cda414ceab132a121421b87899ca224b204cc9a50882267c3b5815911960fe44d18d550efe1c243bb87810eea1ef43b98e150bca1294233882d105226ac04c89a90c423c3477883310f120184496865b0ce6152c6d3814301c202ec7624da79bde1ae4349869509ce369a3c4c9a51346119c220899f1aaa1ddc3c0876b02b2232c1fc89ab013226a431086e91e1a1dfc3848775094a04fc496845b0cb619cc1b28ec9135a1a445ae8f3f080a3d52374c2a31d7902664d28441133e1dac0ac88cb07f2268c6aa87770ebe1dd42ac87731c2a12942338485057215bc496865500c219744d680991e0d1976332868a81330fe46aa87770ebe1dcc70a85e5097a1a446f6869106620ccc242866f07f235543bf87090ee638543ba84a508ce109425e882d10520d7c32e81570176038404c8f3f0c3a1a2432b84550daa048c09085310dd21e242a84f3f8f7a156421c81430d693c1e242843506d618741a58451069a1a244d08665080a0e341ef89ad0b723d123b5c9a71e0e26944d18441133e269c7b389a91e7e0fdc233882b105e1dac0828f03132a3dc608881171edf38840108f6d818605423b5c9a5134611044cf89a71ece26a43b58f3f1ed11dae25284c50eee1e04233876a9ed70ae47b4c07b02713d9e79f89a71ec23c1a7b2c6650dbd3d8e24282b902793d8624282b91ebf01ec0a04f5d88ba128279fc9a702b23c1a799c459027d))) (q (q (ReplayFast.packedGroup 6 0x1ac269ac691094e11bc32c87c49a6734cc2f58d3487cf176c1f3504f883e413a82ac3290656120c1c050538ade06c2828c1c303ae32fa7bfc40506520cb47bf504f86520cac03e848306f941365d081c917193dee194832b1ef535d62528d751dbd412e23b8442a0930bd43dfc17f050d102e20587bea08f10fc1a44e5f8ac2397a35cc5350b121412359c6b309121ae2822c7731c2a1b624d8c9b10b92271a821c26b0599410651685c9141926ce4e485c9136540fe0ba817305a107b604581ec9bbf377c36d503d9c561a2281dc60d045940de81b817ca073145c0be80fd0c1a40de38a8731045936fe0168dbea06b09ac16850338462186a818c5790b3140be38e86f900c540b6068902b80a2018a814cd972031409e76d81aca04b11b44fd502386ce154a810c5ef203f14c42a9501d8b46141276fc4671dbd406e33084671cc94066017817888a71214345429b84a2095464942998536114c14c50178052354202fc05f00b60f8280ac513202636666cc85988d4b16042a085ff0d49404e0178d508127150419481731b2a1a7c0498e9889b3136426f8598a0231d7437d4c03a022300c12d8c78a02309141218bee9c9f11fc0b28e4e8db3172436c500f869a0fac1e5500d8b7e0fc41e6500b8c2a08da804cbe9185a095462850079832326412a8d0ca00b11dc25c863b1c6517462e8835707bd400e25b838d080a169c1a283b8a003032404a4f4989763d221bbc3770a3e00fc1a44fff88da0fac2634ffd88da3f5a7fdc46d09991b4628386d09e6311b41a683eb0b92133479887729fb7016c7ed4f0788e215347834e559caa0f227fcc7cd0f9e1d8c3bd83c90896131a03ac47900ea046409d4ff788da0fdc3e24e738cb239ca7fac35d0ae9323e29285290d912eae5d58c9503aa2ec25d5c1d303b22e125c0cb81191e07545d54b8183b2074c5c04eef88ce3bba646c403099d2ea664681d5175139462c085271ca206326c7c4b90c8a363c7194d759aea052a7f9c24b18453fc65c281dd19393fbe11e8c2c9f233e4433c4c7d80de0082637cc6f0392070c63e4fed8032047a637ccbb03ae31ba7f5c08d008a02e27d5c041023d394600780111ce1122e2a08e50829b3eac6a84145828a122c0a64fe988de3b022d2c4b90b4a19143634f898ae23e227f3c0cb019200827f2c61d1c391bae37585529fc705c40b781ac9fc3011c02584429fbf13dc27e85dc9fbb13ac2ee4fdb832619ac2a086e69fb30cec7d44fd7894e131a7eac17502e60b2a7e9c6151fa3148c3264e738cee39cc36a4fcf8a86064a7e6c35907c13f2e1ca8020808b010402284429f93146c0d64f9780863e5a7e3c08901993f1677081ac9f87127c1dc4fc186b203141f04fbf89f619427d4c07f1f513ef63308e649f7718a43d24ec5894a3b127dcc5d706693ece25d8fb29f6f154c0328fb58df21e3a79bc46b1e6d3ece2da86cc9f5b12cc7d64a378b7e28da3b6c4bf0ed93ec62a68c649f5f16b43644fad883613525e4c0d517913eae6cb87009f5315c420f837e9f4b16b40ff4c7398e6070c0ea81d3171d31ce7d28b7703b231ca7d3c1c303ae074c6614fa5838e07145bd4fa3808e3e86295818c9f3f16b40fb4f9d8db639cc33c4e1789123b021bcc6db1c2e131a1b8c37906e2118a29bc5390a6e118a7cdc4a508713e6633087c58f8a131a7cbc52703e6063273bc4a51ced3e5631288e69d9f1a4476784c09f2719dc7c8cde1098d3e3e30b8d529f1b0b342c782ca83db07b439a4f8b837614127c4c35108160e0a7c3c3fd09953e1637086e30cd2167471286470d913e0e2d585e08f8b1f143b94f818d3638426bbcd771c753dfe25d85ab07713df631086769ef712042b6837a9ef314ec0c94f77883a03d27bac04301713dce04780208f0b023c3c24f678d221da26d9c5871b653d3e23e84189e7b022c0df4f39880a0f8a782c32d09410ab615681b09df31dec6aa4ef1817a0f3a76fc4a5098d3ade3308eb69c9b1a447264edd8a6a147428245918b22024c0df4e8f808606326ffc6590ced15ae2b1856b0a0936d629189ad8b0214124d4c76f0eb60cd24d3c6a7059926962b9868a93431a446da45d78eba1c7a2eac5d70baa1412258c0c902a105562dd86911c2a12c436c80bb05fe0552374c35b08c502663748099133f11fc6ff4995855e0502496c62902160b9c607482f8a3a3584415c4f50c991ba60ae809886d711fc20c41af87220f0204cc6e9105e20ac04c89a706d618e44d48445132a06bc1538c508dd3269449684a9105e20ac04c89a706d618e44d4846f133e1874374499f905e20ac04c89a706d618e44d4865b1d1e04144d2846f097206bc2d5892d09523b043b987751c2a1c4470089ad0d421b3c16a8ea109820bfc0a946e98dd21ed43bd8ec09197184c32641af934e02644d2882b105e0dac22284b91d1e046409281271dba267c0d786350c8a10fc0c689a107f2232c2d58ede934302641b584451d1e04640d78645031a10fc31a89a5125a12a476e899f08da3b043b98761024e049425c89a7085220ac41785ab0bc226841a68edf11963bc41e080b90d42023276fc41d03660ee42af8f38835f269c1b5809908f212e471985ab105e20ac1a281af0abe3c120d7c09906d61114747811908f212e47198345031a269c2d58127024a10a4415882f035e) (ReplayFast.packedGroup 6 0x1ba62a186e8a29f12e434d86c6a29b308c68a8255194145262149148a2973b341e49149885a194a772c3051dc9451e0ae8150a28b0f3c1e684511e5d4496063912487a31b6c73783d0a2870d9419a4ef383ce41ca605c05d025e118a3b7c76f1b5d3026067911113fa0fec50e4bef9812302c12e8bee88431084779514185661e1a89fc6650881435e2c38dca9c4f389c86b513d894e132a3dbc63f08ee1eda892c16102a1440e233910286d311c41b44feb88523faa73bc46b1ced1ec63d88e1c8f3b129c3ce50f384da37ae30a86528bc311646f54529871a1a8481f85ab080a44942f086cf0a5243ca89dc5d31eb93fee1fc8ffaa27316bc20a83bea26f0d4c1bd4e379c2a38da89ac52b0ca544ce34882db054a381a5bdc1dd16f544c6333868a809b18a4026512f8ee6132a896c047031944ae2918652868b3e841a2818ca2531aa43558e5f1afe199c34451278d221ada5b1c0d916c51e9e217842d046d18ae3d3862aa1e30d5c1f050d9a1e243644ff50f187ee43c27cdc5950d6d37b623b8e3e8edf37b43e7462788ce3e6a30fc61f0c4e1dba892c6ab0b9a3d72891c5650d093d761c684051eba39a23d6c46f0f59448615790fea23f399c0d949db93b60fc44f0511d87220252782c42b1e09446e2e98f38a1fb43f43e75119824a06c27cdc61d1f35445e47583f313f1444688888eb07fa27fa88ac3c1077a0e34211511387f20fac476511187f20fdc479510f894e376a886c5ab082a0ee23b8c7711dcd419e0ba9066a21723dc22288eea213101c883c38d07c544162da86cea207129421a51018b2a3482735c2ab1cd543fe0408d7a80c3018409f50fd8ef6133279cc38d1e71400e214838d080a400a1a3c347088517861c684050ba217842d3859f1cb543ee68e86af1a7943e63aa878aa1ef188433950f5871a10047aa50f38ba2396a795c405071a17441a88f2b1cb6169c19e85e09cb714146bf8e5a9c8f0e342028e469ea70fac7a98ffea1b30fdc86c50f187e227e285cc2af217143be1ab84629aef35dc6aa50ed8c3a3af2875c45b028143a62dd8952a1cf0bec84050e58d3616943d450af80fe42ba79ac4bb082e01fc70e833b0c6a0dfc2b18f350ad51ea63d486e0a1b30fac5054f3f88f23cfc22183470041382670490d9062d438e0808e17808e047a646c04919191eb63d68e170f694386296834885df1cc4177406b822201aa86fc2af1ebd437615487b8a1b711bc86d40458906046402250db8e8e1d3470bce150ef6385a86cc7490e223a82857c417215d435e34d8e9ea1ab16ec869c5df18d141ae1c69003a006174483550d1845e0082867c6231d7936162038d84a19343243da50cd8f961e0433950cb80f603e26fbcefd1bee343a864c77b2161431e2c981dd20990136172804ca18b017423150c380aa00827bec46b1ef9430620e80f8a17f35544be4e179c2e3c6a707ce0f077542f610d90bb843a248285cc077022e04e23d3c4e70f4d42de20e83bc868b0d1422450b5870e0dba859c50d02f91ee61578c5089bb08b426e817c8687188484b404d8b2a1aca022c3430f7201147f0804ca16311bc8534d0f8956343a857c0b501f140062598403200239a2856c21d0436238a855c40309a13d4e7a98776a153193c24f849911960d1429183b8a14f129c76050a5891a39561a683eb1ca9428e2538f9388de3e4a7a1c44f1e8537462218dd11c79428620f860aa13f0a9c46d4f8981023e22323c6470c6e141284ec3931ce141ae6bf84a0949b293483589ee9b870cac6e150658dfe1bd23d7d0650f5d426e2b88604a133070c64a50978cb60aa433b45758a3615d284ac28f0a464172849c6210d6919163228e3c8a0701fc1c144f189e2140c326482b89d220aa848cd0104b6321a601cc03190633841248c08949b41ac3128a4ca11f15040d8508d89ee1404336867aa11714dc2ba5089835236e40d943e789ee0cac27e832d07cd421e04081b0a10b011c8395083820a42060bf828ea0ff38546d74d0b8bd6342a83ec1d3193941ee0b7817303e939f62a68d389a1f11ac73e4d099a1e17c4684507989d613ec32650578d22415a834c1ab20d206ca82bd0571df941de30a906c86ab0d541c150758c3a3bba839c52703193b1e0608ec6a0e333140e98c76863b0c7462e43c986a20f220e7cd1d19a6073c69e4ff98b923fe2837c6910f8941b6295864ca0d7188431189e0a0d3015c0c94fbf89d63efa833c16f050941963de906385b6188c35a5061a0c2188c31089cea0c3275c3128a18a0bf2c542f78b1c8cf70cac2158462816302ac0588020845f11e4089813a80d708bc08140699022204c010400180d2000403546758cea113433d5053855e3da2823c2af027140563348236a00311642684f0d83c24052781c46f1e050ade15b90529b5f19846d74eef894a3bba14dc2590535183e2338f0c884f109c3074771884e1dc2646c529208d0e562598c8c82f70e54800416982d205ea373c61709f613d42ee86190dcd3bfe23384a51dfd3e8e1418fa2868311d41a04fcb88d61bba1f2c3e507c60d647e5415b82b6394a3d4c66b0cd21a8c71286e2879310a43d4436f87d60d341e4405980b20dbc1ad505d851e0a1430a864a8ddf1bbc24887689d331a8474c505b82b20504710806ca0b310ac19584850cca118a82bc7c90f7a)) (q (ReplayFast.packedGroup 6 0xa4461a82670de7076c61c46ed8f161d541a2462d84fa09fc5f08c411b8209fc620843304ce09c461a86ed186d043e0e091d7184a164c5b98b710086076c61c91c91882143c5e38b39021e36ac290852d187a30ec1b285f5068a1d6c3c791db23a2155a1a2c02b2285043e0e091d7184a164c5b98b710086076c61c91c91882143c5e38b3917c2009c8ec8c3b21c20ecc21883450472099c1388c35186e03f4306810f0e1e0a443798c2f0c5a06648e751d9804e07048eb8c250b262dcc5b8804303b630e48e48c410a1e10cc8ec875b0eba1e3c37d91db186e1bb40338c3506ca099c61e85211d1d476e0ca81a3185e30f429983650bea154a8ecc1c123ae30942c98b7316e2010c0ed8c39239236b46204bc7a3ae30942c981c1007a2dcc5b88197185e082c5e380e3135540ee07e903a80cf019c0008051019e26ac5e351d7839a310a8eac75d0df6019a8e9c4fb0ca547463388c36a39f19c461e51cd96ea071c62151cba1f2155a21dcdab04fe4724329915508763f828e4c27f1f412dce0ee81c7187d2dc65b981c916e1471e2ef91c58b7e31a28e1c2f91a2d47060ac8e21237f3db48ded0b9004137a63478de8a37705742394f4189023d028dcc519066e175e2eb8168a36f016c06651b3890a46ca8dac34d07de0f3a780c5c91e0145f68be8edea3670ae40a051b1870e403a8d7c6611e5d46b623783eb235a403c3b087630ee61f3426384891e3546b62378659091a121c3e24ecf8cb23cba235c46b0c421964767505fa0be46ae2f585f5162d3cbe7ff85c90ee61d8470a8f2f06dd46a625c84290c7640143c986c69d8b188476251a78922052a8d2c6431bd9463e2b9918e8cbf0fbc32f51a3897212828d0c5c918d1467e0ac8152a33b1214159813ea33705640a85199897616d48ba5197817a45128a0c4852281465603b813ea32701ec09f5191871a35bc1a883bb01c60df28c7c481070546361eb85dea287142c8a1518b8d4e0c341674cc98cb21b6a5a3ccc906ca2d1a7cec3050b9219647ce5189896e0cec1dc51878956188473a4d79855e35e288fcc7303ea0262855d05910ed4246173910e9c0f0aa4703506182ea05cc169491f8436247a7cac091019936766ce80a69b17362c7ca859c9f3741845158a170c522752526ca4d14ba27b43148a4a9f2b18847ca4f25897602325f7cd250ce2347a3d1cbef0f46424263cc25d18f133861238c7e9907320c120825718f5320e641824b19c13aae2e68f549d2f12ec2da88289d07057426b49a5890a0ae44d24e05826a118a48ac5c9017a3c9436a49138cb2410a487c077022e061488f4905896642aa477c4af05d23e6a2cec59d02b623ba47dc6530d11237e3318d52919f047c09f48bd8d2238122cec8cf0b3a245418188bd120a243c47d87730efe38543a78e0b0d1e243446f82f71c2124462428e96921b0a9474148fb920a243c46791870b3a245418188bd0cc2244c4868ec10f2211b448888fb0ada3aac46f82a505b238240828ee581021952482d1870b3a245445e866112262434772876f0f9e0fa41fb83f10ef623ec482879109060d4448885731db302041c147eba0fe1dca3f4c30d1db116762ce821d121d16764678913230e24343f587e91d9219942ce891108de3b043bb877f0f021d3c84b861d0d92460e16a8e6ca2f719647724913a30e243425488bc919f244c4674f1588de3c52489d17b1225233e4899183122a1a448c3890d0cc244cc70382a90606399446f82a3122211b446788faa30745fc4889187121a22f43c8877f0e9e460c4895187843a0dac487518582ba38028c1c91105c239b61548e6ca3033c3c2824ecb8cc20c0c7044dcd8cca390a467c485094e1fac3f48573010206cc0bf88cf0446243c31989151d4e380c3e7861d0ef6373476584caa2ff1994764517da28a1dca8bdc2e1117945e66908c95039a331225ac4b522ef16b48bac6a105f21b32393c6490e4d355e22b8d56a06f169c2824f5388da0d347a94be78a361a125f2c0af016e00824d4c32713512f8e26d84e1206d1cce3998be518b6096462547338e662f8c1298be68e67094412f8c4e8bd30d8c19a44d788fe135a1ffc5e9078e0ffa26ec7231b2e1ccc26e5173810e45c62bf81b6a2df16bc1de516d8bd640c28b5c5e92061370e2418dc3004201c41be516980aa3f1a0b3c16709a53db60ac8f6c9e2f01f424184b706763b8c20b804506fa044c6e180ad1e2d459e8b38255049233928b3cc0d047a301a8b2c0fd0219458e5f482491891090e8b1824317ee0914640424384b6090c6035163992a30441248ce8a2c32d641b28d1884df09bc6a9464d8a3a19f4326515f802a00640664f918cb611bc7c8515d8c46428a8a8c30d1ada3c740ab50118a160d9400090110669410e237854d098a37843394f0b885e10a408f46c58d8a3c2a744c5f10bde34e22d2c4b90b4a3a243634fdb80a2009406880649d270fcc89e4d01801603325bdd15116f5339e3538e431e3a0b3a671c27d2085324e7ed8156990f11e474941bd837a141263fcc8718fe339c1278ce2990f321c649823d1a01321e11d8243190d456e3d38ae2a28b1d8470a9144a2b311e425b8dd0a247199c33185051bce448a8abc4850d0d4556329904b0c99454e04280a2a2a3075c0e981d517592dee8a881db16f545465c181d91921) (ReplayFast.packedGroup 6 0x21f4411884500d121f632c887b8f221dcc70a8296909f111c030884109463bec19285010cde13bc32584fd09ee217c43788458c421f4e2f185c91a9d0c96280866f09de192c43b87d3111622c47f0882718d60c940ac880090830c3400d80171c5e221a3fcc2e11bdd1f7e2e48f228fa30c148c346ef85c2380a33dc5dd1c850cce25582db11050186030867b06661bbc10d87f28e133a6444a46ef82ba38643fc43338cf61bbc0ae83328ddf01840ad88628cf722043fc461f896605846c345c5a28a44ba2e0c0bb233512fe05d9144884f1f3c3bd8e9281c31dfc38480e08667006c00b833280c31fe40308881065a10ac74c87fd065241640ad88010fce198418191331cca1f7c2338f790b39018603087f8869f132c8cb877280c301842234333819a0542030c4850cf6195c82c832d08563a640ad83f30986216c26587731c2a0184458886f052f0c0c78c4061a0b2056c1f984c310b6132c3ba87bd090a01843e9882721560b8414b888b08ce1bbc42783250c3a02f4159815b215641641f984cb0eea1c443b987610442210417a887d10f6403c247908302910c9623382e107e6132c3ba87bd0ab21dcc3b084351dde1ad435980350922123434a86930a2235d4069900f07960d3c4d44297865212dc7198de91e09018682c815b07e6130c42d84cb0eea1ef43b98e15090a19ec32b83290d22130436a82ff0b76055c45580bb11360184705880b10be12dc719887902361874848884480c30fcc23384250d22130c42d84cb0ee6385436a85c50b8213043b08777090a12fc1928e0b10161f4442986ef069a403c422845507160acc14b812102460ccc77f8f53020a0182199c33106661924773861f084d22ae4518e0b10cd226e20a8f7a90f312dc825483b85c2449a3fcc87902b221e422383290ff231e444d8fdf23891fe643c84470ff23eb444947f9803613f40df883b002e13dc0c9832d08563a64277802711561fe42db48ab987e080461847f9883a1fe463148798036005c43c8893019a451a43cc01b002e21e4457830d110d21e60ad886b065a10ac369908d060611947de8e9911551fe61f983eb0ff2413c43c4fe1911618844584f838c42353a7b0c1591cf137e666281c91a4131e620e80b522dd2e3620a85af2311221e0668156910b31fc4428c791905221663f8253190521f6040857320a9216e42d8817095e12b443e485b894e216a441c6291c0522060ac8f6090ff12cc1e0485b8952129442d487d86522254802888690b70ca4008801f0036005c03490051045212e3508f04888f111c43f815d08fe212c846801b002e05447b080cc9097111c8c2887e901f0c0c7de4447971a2204242815b10b6203c254832d0856416433d88850cae0c0c223887d08ce3ef474c8882888f056c42d83030652401444182e11bf244cc30e844710953de63218446971b056c42d880f0f221ddc3c0846f06523bec44190cf1096196c15490971efa2e3277dc6a109763c12762c47908852e862378ec4971b21f430e844788f2111a5bccb79171a07345d04ef98b7e2842778c4b91c6509f6284836504f93a0629590f29cef17dc06e82289bbf034c5ed4dc188d2153487b4d01823e002468046e782363a02226d0a7089a3bea328c6e7046d112e0d48f7903650f3e25d8e8c879b24f41e68e5301310f361828651139224d46d785bd0f9a1d8c8cd80bb018e24c41f883cf079a112c24684871f3131061f885bb22f9194641e89371006201432889330d7301d434ec4791c4235647b68e8a8ca3200c402841d0d7231042d5843102a2182c34e8e9f0c0e031c28e85350ca213ec2f146b98b56200c40284bb0d3a0bdc366469d883a16ac25d849f0d3a0ee430586070a3e1ae2620c41d0b5630f62b7860a98773be43e749c99d4a20f24e3c6610cb6271a4e2c6a1235118ae28a862a91af0d2c778483d933620f410d88d6937f046c77149b386022432223c11b088d267e312865b054e39da41ec83d1337056c04c493b82ba267a41ec93b107a271472789be907f046c8d2483d907e20f40ac91411c5e466c0a9899b1392031c17f89b3121a19846ef49c5938a05643c887731c2a38bc0a9815113920bfc06389b3199130e6259840309a930de33086da8843058421041678966059a61acfe11f4130be0b8816f03551ba63ac86e8984b10bc2504be188be3c3a5e3c4bb1f052dce20283bc887312ac21c426f8c2a09ba2adc6670ab61a2a5b8c3f920e92ce625c84770c7639620b1c16311651b8e34d9151061a38bc0ab918b0dc60b4c17b85d322be4052387c4770d1510e623484388de7105c1df462d896e400a2a7c51b0bfa16da087c50b06c217b419a90f90a9d009e0e4802680cf11e4719402780ce30dc0138c3b0a22475c61281a103462ce461e86ed23b5019e37991d7184a009c61d8511021e0d74033859303822dcc5b88043239231047478521187a17d433885570f161d541a28081167109f601a8dc080cf18b413e803517c1009e8eb8c25038214b4025818d00ce30dc0138b39032e1c3c617402780ce30dc8eb8c25009607040138c4123921bca033d1d7184a012c0e0852d031a09c43794027a3ae309402581c10a5a043c1ae8593178e30bc0cc8b73187a2dc40ed85f50ce230e42ab8dab0f1e2f8437c802700cd2f1e8eb8c2500960704296818d0e1f)))) (q (q (ReplayFast.packedGroup 6 0x2a1a18dc29104162a3214ac20904162a4a134caf3154a36fc54942678546001c56d8173012e099c0e08269051e07fc07e854105460a140038adb04720b1418d9019156a0a5455d431b8e361d0415a820915e60a2c55242b5959a2a7c145c31502860baa134c2f504cf0a8c0038adb0b1a05cc13482bf0516004c13382a3035509a60038adb0b1a05cc14780130356099e216842b1db9001e22b84dd000e0a8c26f84e3027d06d617a8098800f001c0da8af104ca2b1a0dac26704d22bc40bb81b5012e0ad410e911e82fb42cc0be8517163109a6003826315e1099e0038267040609a2133c4e102ee099c26e81b5012e07d42aa81c7126e137410082050786050c18d45558bfe2c82270c02f038e021c11c851302fa3d4c38a43c3959a122c548426984c61c92133c007047213841338269158e071c80c871507862c840e391728a5f00bc0168a9c84d3001c270826304d2099c0ba84dd038e021c04b8239093610b42158429092a16044d68aad005a1c845878abd15d22c4432490b30ce21c7438f87050eb61d1439180d914d636b45858525007e1414707852f06ba1552391c02d01451c860ba89ad038e021c06e8723157e1c8480c472585762b9a391c64904061c8c4d482bb15751c8e06e81c7010e1c8638e8705014519262868509158913862708aac8aef141c2cc44e1892a025c24d84e1077d13960d581b309c7015c77644e19626001c26e84e102862c0a270c087005a03740e3809f0e02365c0ba89ad012e08e422f845709c2138c8598ac704ca09b4578868b1e0a2c9a271c175135a2c6a270c1750b0206d4216842b03ea062c282854109bf080456c4007800e2b8a26ec2071649136e29886711b61001e0da849d0456001c16a82d086372a7c10382051552122c54340fd885a10ac6da40958b2616043984007800e025407e831b1ef609c41008acc8637080455a40fd800e071c043823902ee00bc26d80fd06362a8204ac007038e021c11c809509ba2a8455b802d01fa136a26ec095038e021c11c831b005a03f426d82051512122c1038ac289b72f8c26e81b68637071c043823915462a7413a802f1556145c0be871509b63de204ac007012a2a841388aa2812b001c0e38087036a05ac04b802d01fa0c6c39b87210e4a081c0db84e30c92013c04a819515d90c6e458819502fe061457291c915dd08b6533827114d102560b8849b085610bc24580951eb5001e11581c7010e05ac11c82a30636136c38a901909be00b407e8577116208b427284e1052206dc3918007009e3bb47d645778e421c948b881b70aee080456c8731885a10ac0b885410a0a061c14585231581137e26f831a8a77150428244df85222a7c2458205150d136e1e18731036e08142708201045a03f4543848b153d0c6e10381c7010e08e45548afd01fa0c6c56190190e2a0f0c39881b709c208b218dc1c7010e10b4215816f04fe2c8c45887390e421d143929171036e2ac458e857709b6137c10082030a4e07c42828ad5160e14ec18d8b17013219c410e85509f5b2b3456b827f15693dfe22b813e9ef708045654f79840e2aa27a9c3c322e13cfe1488ad29e4f1d6c3cc878f09b2154a78cd0f90aa53c163388938919f10a42178457119d3bfe22e845707020ea41c14e17885210bc70b4ee786ba1c324d6c535085a10ac28d89ac9d5716042ee405180a203540324dab89b21542020c0411e152fd63608bf49ae700e4215842f0112430a670c45709412eb60e28bac990707040ed81c9171e36ac5b34c7fa18e41340e38cbe97072e0c0ea81dd038e31d25c1cb771706070c5c94b778392075c5bb4c0f83aa07745604bf58a4645223d1c483010235ca36ec4610dba0f7a1ecc45d07b2128214dc7a317ea0a6c5f88257181d22164428c8318fd2216670888497eb1e8c14d824f04a62fd21cac47f07293a4e16384a09cdf009406d80649c4f086c10e89169c330d8443d433786ca0cda6f4c415082e234a6d9c08901ce0f5c8db45978a0e14c42cb8f270aa5339e1868ce69b0f00ac8084529897614a243dc03710f535d6012902c907712bc41d4d51806e46e2618c8ab1c4d17a628885e89353075480943398a320ce245ec1e71b6522c6126903a8a9f16042a7439387263aaa326c6110c990f9e1f380108f6f12dc3db48ab9efe004244ac21b042e0262445c4b71e7d14a67bf8528910f12ec8864339806e0ce236ac6d51cde46d2441c1ab026206b2387c4e909ea199c2b0870f0ca521f601c89aa81e300e404580f1017121ee28c8fb902d1213e2898d50909709241268ca0868f12dc1a3484589d6474a420cff317ed1fe628990168fa70d741ad47ab860a22f2384c4670ed114063d5811e813712b404d8109028d13be0bf82af0351111e1579192864b05fc7334061a3320262008c0610cde2104008847f21190046008832d08561c24008881702b6218c030884111321a441708e068023056c008406985463aca00dc5c922890046420801100c219bc23c908c802f12e4425401180c2006c00885010cde13bc425864b108201a442f886f0c42005a034c0610cb2111c034887b104501a6030801f860a3c5200dc0111e0a1a3c030884b108221dc4588fe10ff2209a00bc44709fa13dc3e9401189462104030866f088e004427e8501003e006c27b84ef002e3bec3258325109e) (q (ReplayFast.packedGroup 6 0x71c6448d111f2e2e8a4ddcbff03ae2faa4dbc0df01aa2d8a4d5cff103ae07545df49a78cb6410a458c4f51b6d1ea63508799897644123becc29189a08f46224743896e11dc7194741817a3c0239cc3071e2906be25b81ae8e6f1a9c3d4473189063b52396d15f1a011c961c68eb08e4719642378f93091239ca390c7770f021dd42ac846d22060d94339471986063e62070c0e11dbd1c0e35382d2889b38543bd844c8de308f41208ca083c3164425041d196f207440f08c708c8b12e43224671855e4652324c65708a23bda317c4810cca3b422d3c4af1e890db60ae836c8b2f0c344d3455580aa0f5c07584e28a77179c818452f8bce3ca2271c08f0199138637b8e6e89bf18bc30d44dd896e3a3226dc47708c50f0e240837c86e70d946a84321935600247e3431197b60bbe1058caa85d716bc05a83be856b322411f8c80852b02f4807428d88de188c8648ebc851708fc608428980da04ea13ec4791ba109c61ae8d5084cf016c7e7422d891632aa0bec4af0d1e126438887bd02923ad435a40958a4e3f22016c2db1255001e06c80a8800b001c11c80050a5e05f411681790e3a1c1438d874116062ab40a18dbd15360bac1888ab3029e2c22003c0050a5e05f4116802d000e2b6c1338aad012a07ac2c3823902f21c743ad8269164e0bdc2db85251b5a2c32134c6c11e2102565928aad047205e438f87450e3a1d6c04a8b1b0c1214c42868db10cde10b421485a7074e16ac3258b0d1b5a2c9a04ac55f0129099e0168239000a14bc0be822d02f21c7c3cd8b251642144c8b6422d800a2b1a0bec1d5000a001c56d8c0f038200b456190d702f906f62528f92800b09a4138827f02fe061424a822d005a001c56d817304721274215842f037a023c3c2802100aa06c413282790d9e20f482f827d000a0a245538ae104ce2c7a002c27f012e126c2148495000a29a438680d91bd20efa144c6af041a2b5a13ecafd163a1abc59141bd805a06f413e819505122b541058a96851308341098a8a837b06140c3822d005a001c56d8173085a10ac217845d08be115c151813f00de065c0108547037909fe0ec81dd15f509f65768213151d09c6116802d000e2b6c22e845f08ae03f42a38197032a04fa134c26904e209fc0038adb057e078c116802d04fa2c5458e8ae1163e2bac28484db0f1e1be41488ad30f0a065c54a8d7514dd09f622b822d08be09c40038adb005a117407e8547032e04fa134c457045a09fc22f82710d12001c56d81e3005a025c24d8429092a164c0ee8269065e1c341df835d082a104c1ba91ab1bd226dc4e189bb01b229c4536860f0b2d09a62c98097093612541e040a383323cfa002cafb14d22bf457a81dd01b20094288916d0f2e1e6437b870501460014031422d834a355a0bec213151102560b9842d085602520bbc6af1631058e24d8429092a1c341b983be81fb05cc216842b0b0e149c28240958b0e1df2016caad000e2b6c04a802d1e3a0bd4581402d812a050c016852f000e2b6c78e81c104722b1c0bc871902f21c74382821b0151025604a81430512076416a802d0a5e001c56d858d02e6025c11c842d085603f46de87010e06365c3a09019156a1504009850503fe148c175828d06220b1455d40fd85aa16340b98239085a10ac5448a8b02f21504009871b0a0a07fc3a0852305d60a3418882c5152502561448163005a14bc04a800715b6025c17a81c10b1a05cc11c842d08562b9455c8acd03fe15044d6850501fa2be40be852515fe1c7457a875b04fa066c5344163805a14bc04a800715b605dc15a8239045a098c13a801315ae2b240b18ab4845b004c5654177805a14bc04a8af104721374131827504162a245468a9902c7075481c402d812a001c56d816304ca09e4138819502ee2b7457f8aa3159a137401681730b1a0f0c57c842b085210bc0478f1d03120084458804f00aa1cdc116875b0df2036413e80651dce2bd20bbc00715b605dc134828984162a6a134c17f1e39099e0a1802d11621cdc378916482ef07640b18195000e2b6c13c826504722b5c54f8ac9028605dc78e81e715a622c435782ee82ef050c0ec802d15ae2b2454588b11b7a1c1439b4163800e2b6c04a816315ca078c78e8013151e082c5654163812a05dc5738aa1000e2b6c16a81d902860c441338f1d01322a3c19080d302c5099e0b9858d085a10ac0c585050a8208245654177800e2b6c04a817f057a16340b9842d08563c7454782c504160a24565852b0a7502560038adb0546099c0bb8269038207640ee8f1d05160af41628afb152202541058acc8517001c56d826903823c7414a828a878710b421585350a42141215ac01315990a2e0098ad884d3099c0038adb04d2078c15f8013000e2b6c15e82f101320c4c567829115bd09a6133800715b616340b9842d085609a42a0828a84d3099c0038adb0b1a05cc216842b04d20a2e0c3850484d3099c0038adb02e608e4215842f0a6a09a45668a9f15a20ad418a8143005a1d0c3a087050e5a36f4545808f1e3a079c0c48ad3004217d402a822901b22992134c267000e2b6c1348f1d0412082c1488a93058a2a32134c00715b605cc11c842b085e06240dc802104d20154145431b8dee018a145c457054604fa134c3c309ba0a2c3a18705041209a4162831a89bb082c54843c38416) (ReplayFast.packedGroup 6 0x26ce6aa877f0e9e26ca614c5712141217e8bf885f1c5e303e10d88e497e718a42d34beb85f63eca5f1c47f02ca437a5e5c5b32039272616e82e113912e565c7905c962707fc7d2909490bf2e5442f82fb22fe38bc1868fd5123e28d651a8b131dd1217e42f917f1c5e2ef610d8924975b19c40104b95a2fe38bc46a4b8f89d2159c8344b7982b23da2189cd170626340a42fd17f1c5e10c43568e01061a1a9c649885f11ab086c10a88d48ce3045c338491f843a247a51ac6a714692db617c859096c70c346b64b23861a0b4a58ec39d075a128258bc13118b9043e298810e9627174c00847c18f82429a374c3710dd12a7e27a8a9e96230b6417088e6961f0c0470f4b0782163eea54fc4fb0bb9293e06391089497031c6c249e985b20b844f444b18962032c0104a3585ee3e124f0ca35160e292c0ad8a15148a2a7c52783050f42278415782a9043631440ac859c946b11fc0ae918514692c3605e91b4946b24140ae8a34960f08745838e4f16192c2e1868156961324ec583c15b15ad2bf619e8a4695af0cf45094aab9c2a1eaa529c56f02fe41a251bc081089528d62ef8c69146e17242de8a34946f28dc5274a519c2a39324fdcf1504223c8a4f1c6850cc6194a4cbc405178e323c555497f8f7623ba4bec0c7002122260ac8c5c90270fcc265481183123e923d1c4a91f0d0f4624c849f07750cf619e815b12aa0f4410e897887a3056c4aa821b02b625541e8888912fd0f4610d866106022044409859d083a22044bd846f05520564710919b1eda02ec063896d052e17248d68f9d0f9625842a48781090601f41bf8383067e0d2c22e802107a201ac1c389451d32433c4be476f824a0a3a19ec15b067918ce2cf903688cb18743d4433d867a1dbc31987a3153e11948cc84bb0d420bdc365861d132e11bc3c889b99bc2425a4cbca4b044626e23d1c4a9142a285c4cb865b08de0c1c2de87a306f20a8c1fe83f70b3a3d844fd476f867a18cc3b789e30c661dbc54f8464911338bc2ce446595fe01ac0ac8f6d1c42466c063801121ba22245298a51004201b475b811708ca04ea4f1caff0d420bdc81f88ab00d610740ac8f6d1c42008403680b301f11dbe31984a9142e11bc3b78a191d6e286c3538e011c5e0c342ce8c93112a217e15782f502fe13bc441812506491dbe32d846f10be217425d82f70b563e0429488291436281c30e83070b923cbc36d837913f61f2c1f984830f0216746ff82a30f0d18ce31984a913c62a7c57f84a902b2467c8cd82ff018e177c3b78c690f42294c2de8a4a93c7273c50a8a17054e1e8c4cbcb0f14351ea617c87a88f47196c23783071b5e16f43e583790f020fa41fb83f10cf227ec50385490f4518ce319899715f918ce319899795fe0c0420e8159219602d410a89b90f42265a319c63314364664371c6e31d9118ce50b865b08de1a8425d84a9060e3b043b98e150db616e42e48f5d140d0cf64f1833d161218ca54fce2f15fd18ce42e885f142a4504586426fa33a09bc344433d96120cf21c9c4150102463a19ec2b3090a12a442e885f0c66450450d859d060e198454f8a191d4e39943e7846d0ef627ec26584150ada0fcc5038f2b0726102c19e8ad6953f12ec31e8e5893c72a7c5838b090952273c50a89e316162c3e7178b0d843e1672585ca151432286c18386611d4e1a443e48ff70f7a27ec6ed861d057237ea583ca9f160e2c264408afe960f28648bf8a1b060e3a9c3e7877b110216747fd913d13f60fa41f9856d0f46281a54fc881153e2bfe10d859c953f1a8425d84a910ba217c3f488810b3a276c15c844117c22a7a57ec9cf14320a3450b49e385b20b9c50c49db942a2b6450d476f93c627844ed876e95eb2eac0f68abc95df105484d4aed883a30f2574c0ad1d512b8e1d481fe95bf41fc3dd4ad987fa1dba56bce4b092e12642e88e2b2066141256ac09d02892b4e1f98ff88e6315b403e873092230bdc4884ad188fe057409d4acf89663a321ecc05d08ba12841ec8f948baf12cc8008f9509410ce62eb8338846f08dc3d3861909410746063919a8397074465f8b7903963212336c6110cd91bc63788ce51902095c67e49bb937631ba145cacf04760a2a567cce904a2301a538cc6b04c22fa2378c6f11912092c68a49bb94e208fc4dd4acb977a09345ce46c9a0e63e843644ac980a614cc7db4ac59dda1822561c6a105a11046196841095672acc66281d9172d2afe55f8cad0406329255fc2010412331a55ed071038a42621efc32b065a0f7c0084abba2f23e9c0e281db18e92ade2c685e2956b181c29a860a88230cac20880109567071c0e28bb09557127c2e8869e95532aa455581c717592aae5548cc303b22e4a554c1db03ba07245c74a6f988608145e549bb9376070c5374aa58852468a551c1d719b52a865468c76882310441f04a9f890a156c6f3912322ad2a7600a8009023d2a6e23c8a929533009c61f4a97871a174254ac03d034a3e843424a9389723b8461a8ef0889312e42244a91972a077466c4a8f838e07245b64a8d8386072464e4a8b838607545cb4a898b0217f46e74a71a0a229c2543c203192d29c663881c9190929be4dd81c917e50ad68b382b517ed29b60058fec94d72e140e38c7694d34534534825704b22fda534cc0d04c23222533c52b1d1d299666081c30392))) (q (q (ReplayFast.packedGroup 6 0x12d4485846311d20d2c152862b01760f2c1f483eb12063874771833b008a0d4c31881131b8635fc319808d035d0f2e25484cb0ee60f2c3ba462ba2fe20043ff862d1216055c0a882ff062e1d343bd84cb1ffe0fa43158902896b199c7258d7f1e1d0f2e3b084b5079518ae2b68ee3067604941bf4627a2fe0482210c0911102026c1b6821b084112d6214848f070e05f60be84a0884311dc21487ff10021edc25b8421095b3a343558d7f1c9643ba210c83f11d20a94491891d12160fc415c8d0d08460cec04085731e810db623b84290cca2c2c18686a71c86418482c84630a7e161416ec4b70f61026e8bf809a831f0bdc32184290d4212e480287931acd05260898102828b0b6417089f681370cf452440918436026c048814502923134472414585ba02440a282e1031e3a94492418f97c60b720a2c2dd012205240ae847f013612b40a98de5124a392470688d505461f2475981448293393c16e409b85ba024442f814905c2272453184b501350526048885f06da249c16e815d08fe063c08584ad1d72451c17f80bb121a1d1c3a487610e2205221b6c09110be0b740ae847f031e467c17f890d0e922fcc6f28a62831f024442f818f13e905260a4848f120a1d9c521865f14650b761b682dd084235543b98e150122217c16c89f505c227cc16a85d71b5e14a44f6442186da0b7421083051c3e35543b9821b1c2a024431381d1054a2392313c091189a175e3ca89dc8843217c048836d05ba27d41528b0e880715643138e9e86db024416e89e710be313452c40b18d4240fc0e8801101610b761b6840308420b742eb86a117d50b7618285d71aaa1dcc70a82dd05aa024442f89c71b5e1b6c4e185291361175e6aa87731c2a0b8416a8239012212b421884df114a22a433083031c161b6c34c86971b5e171c52e862b055e05fc0828b948b4f05fc2d382850c8e045c2af802100de06ca2e8c1330a851086048840305c2295c35082dd17d626f2201c42108060db46aa87750e221dcc70a8091095a10c41818e0b1c3e124475082a30296041404b891f11aa0bd40bf8b128843100c1b68d550eea1c443b98e150606382c70f8ea1054604145bc44038122100c207c21b1231100e048840314ae0bdc444440381220db444888931c920a8c0ac8f711ed10e4e2418f8886db024442f818f831e0a8610d8926816301ac0ac8e211eda02c44088020831f01ac048885f115a22bc8e0409b843a297a048c091031e026a0e5c461072506de220845f0d423a9425d88ab0b563a645f081e10722448c007816f106602e40e5418f84361dac44082b91d4a1a848cc8f590c3a063c3d2810b042a23220c7c4410fe61fbc89184bb17c1026e04884310136063c0c8c15d02a23a0c20784210e5a3d8a0c7c15d090a0acc1b6855b1eb20a0462e8a531391026e440885f0136063c0c8821b189a239a0c8c21b18e9063e090821b12522c1c47441218436247204dc8810122217c2eb8121013618f20b5c0970b5e2dca04dc09108ce35543b98e150eea38342ac87110e7601ac15984850ce205ac110809b107a13dc529416b8ff61ff42e841218c7a35543ba85590e221dcc70a873b08ce004403582b3090a15bc33886ef0fea026e2b784ad0cc20c0c705822109221a3c34c883d01360bd40bf8403207e06ac529822b031e064433385430542008434481210246020c0dc861d15b610d40b581b7064e1c9a3fac9090f2b198414b46ef9aaa1dd43de84670f2a187434486571d0d18f6256863d0436246a31ec56f05661214377861d0d12199c529821b042a23422e8c2b3090a15bc3388fe7071a10142e88f3907c21734230903c8baf175c3fb82e1056612143fa83010ade18f417a817f14a62bcc2a181aa8fef086c49447f588ce12b485387750ab218f42d782f502fe07dc16284028c7b086c10a88d88baf01ac15984850436175a2abc5571f6a0002205c56d0815137e16e82e1107902460488ea510be024410e87f5189a137c44090ac89bf0acc048863d10be08743fa87f71aaa1dcc70a8e0b0d1e1dd438882f7207e1efc41d82dd1d2e0acc242883909bd20ee10d8ea1042a041487388d28fef217c048821d0fee279462687f48fef0acc242888d111e137a3fac7f513e226cc52a47f5890a0acc45088a309bd1efe8cd897d2281137e26f863d097620a42d88d5f0b42392c2b086888dab12ec7a645d7923a225c44c905a89bf1a84331823109bd169e17d87be896312ec71c409198e2220442f8091043a29842588c4d13dd12c603582b31242227444f8a6108fa451c0ae836d0176050408b866100aa12c451f85df0b922ac43b385d714621a3c36a440382fe41247a382848667100c73441fd87d23bd2048c21d10be2204638821b1246024419988e2812301ac15987f70fea248c23e84ad228e05741b68141020a045c706805500421f2404480910ab21ef441d859303fa020447e41fd88d210dc197887e828b05fc17a87bd0e22169c75081450c3a1adc04b90490b260b140fe4bf382162fca638c85f110231c485e462b9aaa1dd42ac84670f4a18ac21b4c858fd63552638cc711c1a1f3c3bd8d551c4d31d661f833311c131c610e821b124531be0b8816f035131360858c4585b20a947654c3f8606406a61ec2f51079217e8c2885e986b0be47d7485f843638bc42f917f1232) (ReplayFast.packedGroup 6 0xa7c41988371332234479b81591c4201ec7b6807513690a7e10d82fb12760c1417c821d07b20b6414f43d991c227940ac807b0ff90a7e048893b0552196470483170e8e1d2c39d8e150f023324106888911c20a6414f824d1e850bee49d89e901220aa41828659062e3a443a3891b1c2a074414b8a3885c30bec350903f00d605fc1578b8f1f3e06e40dd85a704620b14282815302ae2b9c2af90890ba2150a03ac07521a1098e25b8fea808b0854022412184c6040a058c4b713c1011605881211c5e380418686a719261194022821b05c2087446942e1812217143bb87810cb611bc15486790a92150a022c2e1061e38bc58585c50eee1e043ba8559012211bc022821b07ca0f644f08e3b21590f663538e2f085211e425c83d90942118c31d86570cd219dc6a98f2c85c338bc2e2877f0e9e024410d8e6d05c242ea232c6a7061a418471784650dc63ba451a82f90ba63b242cb818f20291196353830d192638042e287770f020244237846510020b5426f9097055e13bc0bf861d0edd150e0bf888288cb38bc2e2877f0e9e024410d8b111cd905160939118824302c4090846500d6051435082f7207e086c2a1821d12450516090880105c21fd2090c1450d42119403582f7207e04842a1c15903a23db471080112379048610d8465028a17143bb8781012211bc46c865b0b5a0aa484b86790c3a15244148121055e05fc0d5906903661254096854288cb05142e287770f020244237880105b211944ce41458122051440082e10552086c49481590f7105162e2877f0e9e02440a28e6c82430abc87340b1927604840ac81d11c5e28ec4e080b1238e2952058c1d100223db4717815912761a4c17a80b11c52296a349c09112760aa444b865b02b238844f58f37149211e403a8e8b0c7d0c062e9818f2015048649d8e271276048417082d9043624743f788e10fee246a090c7ff01220aa409085e51276024434a89c1106220d43718301107a12bc3498999055e341234ac30123860c0434a80910bca24ec10d891b0fda1fc447084af0d251a5617a82af19fd1a4e3a587810e921ef43a3873b0c46418c86786b30cea1a5434984711d0a141c29986ea824324ec18681209023083434b80fe900317143bf874f0fff39b4048446588ca425a3fec0b521811fee0828ad08fef0c3451a46338c660ee23fac21d14c11e8605d9146859f3e2c167474d83ba39da1f2c2a9213d0f7e1ef83e48a77141c29d46ef83ba2dda19bc50b066d1aae3538b228cf7038c43e464784da41da2f4c02b0bd1191628689a88c571e8404845d782b625520dbc479036d17163c88090808b19bc022452f855e243a21dc52b087510362069190889f14c42974275990e09d437342819dc60a0470e444781a62cc220cc20b17b509f6334867a8123111c048804504fa11fc20c89e0888f46ec13e44278b922c32207c5ab054310543d89188853b0fcc2e485c484fb09f4369864708f2011484682a10852111c31586610606103c254842709721a842eb82a5188a243408287470e9a191471e873b1c2a1dec31a86db09963b042dc83e9089e11b414e822b0dde088435585ad05f240fc16881bb0a0a14dc30246ef8cc223fc14b8f89120d175e21486d3008a423421386a1097212841c384a911ca3a342eb8ad313b9109e02284270dde44cc453862c8ddf0114607442789520c0c0228427121a44cc3a6892514821dec409442793e623944ee84271c19103e1508045081d0a8613e86d30c8e11e4223804502b2388431f908d1eda01d4082811300423114426427d8dde011413e82a08f630e44771833b082a044c6e1427d8c8e18ac13e80178d4e0c34830801721c909f60228b0b0c8e111c315830d0d4e380423c8429061e12dc89d83d90942063c2318391202a19a40668597164609f402a82fd03c6049c84446ef8c8e011423c81591c5e388431f908d1eda01d44568e8a8c8f01140488afc888f191c02284450dde111c08d87b105c22ef23d8c2f518ba0bd4157817f06260a140a782c517b61c9e1028cc48ddf011446a8447823611e422346478c8e01ac0228091148e224c44884790236103c144c1591c420a22355cee3135d191e048833c8c5718ac10e8045123e297c0ac81d10bbe468451e46439c6e383231fc1591ab118ee3538b2316da165a315c0450122278435384291d922d8c33584b71d1a35f2313c63b1d390d1e33283470c6238946e64565a00a18ec19484771d3612e472b85ab0d4216921a3c4770c7e159434142eb883a0baa0dbc119068d01160488881008a46ec57f418fa2be055a022c0451102024431386a1036e005c25c863b031e3abc3898105188a0c0c3308e09054642b459c856f185d06de19e821d148a1dac4ef82a523320ae40db4627808a22040488aff0c4e086c315463d810235c2315c62b060612a441f88e7188a2434082874d0ef63b042368ee5120118ae18186610952383472491331cca1f3c151846d0ef6132c1f4821b08ee20fc85688dd0ade02046ae8e1a8c4f2bfc41f821b123644cc47044218c3a38fa04dc5d31ec90116048809b138a024404d804505aa0b6417084df22fe27dc321811b056642021e5c05d07ba138a1a9c543069710a43db84b7035f35fc8c0404581222204210809b0c4e086c254917f08ee10a449487ff10021edc25b862d107e)) (q (ReplayFast.packedGroup 6 0x347406f81e721ae2f6c07a9107078e2332049cb5900c634741da81f31a320d8c049837f125d024e0cc8cab041a145c6914063874e0ebc68c8bb10056036405487011b360d1468f81991956083469185190d3901460038b591a42024c5d8802503ba036405487010e0e1e346cd86f70f3615dc66280511a3a17dc26c80631a3e141c81140639762077401280d901521c0437b81991956014c031457783ba15fc34a8d1f0bea15da028c1dd00a2348c58185191a3e0d1468c8399074a179c655831384120c4a2f3c48b1aea2f6a28cc6010a6a16b41ffcbdb045b06641774051841a14ec02840939a42001c04981c11bf215145ac822d1a3a037c691814d1a3e141c1b385e70f1e1d9410683ff19561e145ed422d87521bf468c851116b2053468f9161068a43e42f3414d8332160a049cd21012634742fb814d126e181c3058519000d05365ac80931a3a037c69085f7000e02d40f288c1198a053430540939a42001c5ac83a91a32144411680931a3e17d48b08f270689024e69080931a4614660cc8cab0a2f15141d9c201198908b61d48d190a22001c5ac81e5198a15fc1168d1f0bea1d5c1a2422d800e0794662814d8d2a001a049c3a91a3214448b687971b3608341a280519956066468f400796b23254014800700a22ec45d5814d01b2346405483b1073e14943808d970c8a405c80c8d1f0a2e349428c83b31a46153c1168b031e3a024c18843b3840e0ecc662451984720e7c1d8832900a2325483d81f50b6a0ecc6918535179618546748243047a374c3408d0287672c0c10883139d26345a028cc9500520ebc1da8d1d1a3214641b1887b066a070455e875d0df60144375400796b232540148d2103ae213c38e87050626001c5d843139a42325428981d716b200a4427871f0f3645b4691871d0eb62c0c39d8d1d0bee037c2f485991b5234642bf83b3074233142a28e93016a345c18988c104121d24305473b9a42325428981d716b200a4427871f0f3645b4691878b0e762f6c102854519891cee78e8db30e7633123c5cd21192a144c0eb8029109e1c7c3cd916d1a461c743ad83a91a320d1468f85350f161be40fb85ad17b60354815478b8bca18042cc85791a451dbe0cb85828e971c046cb86928ba3174462e4749833a32aa3a3c05b09c51cee1008caa8e2f00ac28580511f6a408237ec5451a451bae86b8bda8bcf179c80f46b38402065c655469d8d2a331234cc0311b3a0cd234ac201033232aa349c169192905365d8802501b232545d58519029a02a233cc207198a161c1b2850b20421e2c3c787170df219147ed8c9517b6079c6e5463b81ca3172315c2131a4517460a782111a2d08b61168cc4813f1bf404f45c79a4615545ed45c580fe3ea42b88fc48b5b0f5c6c145a7829e31722c1c20d1955150e874895e8a73087c10e88b689a316f42684509840e3312268c98d0b7e25da116c201040a081c116447d8b7a231a21cc4ed09f616da190c02718b10bee3488adf11dd073621e858280c3165434886b714a21eea026c15b064201144e8804d00c20734509843905f6220450f4439808a0f9e10b88f0839b0c840db8439039a011443188610d39073603081c10642011423c83e71526073410c8a1c88730184190804502b223c40e0847907ce2a4c0e68225143907362d5804511e2027421481c10d423a641318391071e2e145df81cd037e2e5a190c15b06410f660808faa8643013403083d90872393c7a7815d08fa12cc48284d107d20c8221cc15d1be50c860ae81c105fa142404e8045228e0c8421c4509808a23dc47688f30d2205544bf43d987b2018221cc41108710f6675283d88873177c5d743d9a376070402282fd1f36193c0ae8c5a854306dc150404d808a01340ad89d8809b0184022804d0323056c511404d82ce057402283d9032237cc5148a2f08e6286c026862902161f0c3a884390ece28121ecc15d008a28b423983d889bf340c18ec31d1a2d0bee32c82fa88cb196c17d44118b7a172450542cf9afe0b3a1a9c42906a501860ad8411008a0182208c15b07cf24ec0228a2113a221844318a23095e0c1c75387c90f7a376c30e86230c52287c509848508520f9c0a884b71c3a37b43db84ad096a118c3438c0b0d0614e41ad43e7808a28843148a130852188c50f84850c3a218c43084b71bda1edc09384b50d0d0f962578e7487b3011432d89d914360bee1538f3683230574239819085531524301429f82fe06b214cc183171d08b6691822d17b503fe30e8621190e2782048cfd305690116022829f01220aa404885c50eee1e042378dff0c3a196433c850905f61dfc3a787731c2a1cec3698305042a086c18b8cc91e360b542e185c7041a1a3c34b903f00d608e414c80ff02b2388416c91be81ff1f643eb80fe85330abc824822b05310bee04882a905f602442e287770f0211bc6ff86590cf214243b98e150e7607448cf82ff0c56332478d85310d321a5c2e488471092398a17dc0910b8a1ddc3c0846f1bfe196433c85090ee6385439d821b060a18ac6648f1b0fb61f74298869910210a7e10a829e85c318b42ce429f853e011216cc011018e10441f3429f853e01ac16c81591c4207447b68011055e01ec85c8c6f00410b66048821b12760aa43f988d1060a0a7c724821d12360b8448b429f812224ec154821b0cb2) (ReplayFast.packedGroup 6 0x834691806509be347c0d685f906ce018c1148bb109c21caa26fc02f151208241ebc30b1a2d019601781c11e3a2af40328ab2812b00bc04a83111956166c7f181b10546136c017858107ae00448c68e710d4e1b8417f84de8b3700bc2ccc4db0b020f5c7ab458383ce435a2bec5810e7d0cde01583368a27144c40a4555944a01144c440e381c645a229cc9e112f1143650f8045130500a628680291b51146623b86310d05144e02288608a13161c0b98e711c850ab655c81d514f9084635081e080c70ab47cb40578a462f9a017c063000e3484022850900ae06640cb8d1f16b217d401780fb1762077406c82290e521bfc2458bdb004a036469081dd22a5015e64a8d2103ae018c0178eed0916013c02b8bdb16b2035428c402f9a460844109802e8a13331403182071a461c9c2458bda86371844836431381e60542184ca9d1345018e0318309195508b60e081be80c7001c0228cab1a42018c68f85070bea08b45d881dd041602645ed81ff03f60c4c18d850900f6145a284c0dd1a3a155426d431396062d6406c802515920d748b083670e1a347425b8399062508b6655822d0a120ecc0f2867b083114261168063162e06aa18dc60b0aaa180a116c063195606b41d981e50459018e0038045195634840318bb103ba02640ff81fb034a2d6406c820d1a4614d418d872b0e9a08a468e85e50a110c6e0038045195634840318bb103ba02640ff81a516b2009406c80530635018e6558d2100c617942f585f71a46347429a820b17b616b41d940639956082c5ed8063076618ec2bb40639a4232ac1058bdb000e011464a81d7013207dc289806316b1144e28981d7000e0114014820d1b52348c06f8d1d0c0214e22bdc33b1b2115de04581e51ee915461b291cb068914e629a85ac8a3300a481787f88a2f230402288f2861308241848d168a1316b420c44db841a348a05cc1c10171136623b84810e19124e24c8f5087ff28740228980878f0e846e2405f871a017a19ac5e1231d0c761778c7b047e2fc2177c23d04aa30120cfc42909b505a62c68f56829b04cc231410d8cfe118a01bc539006d02a63188dd8814f06a43ac844a814b1c3c3424003814a000c05440a1800a29f2049c5131b321fe2041c3650e2d01460b98d7e806f230410d8958806714c45ac83af076a347468c91610bda142c78c834480631a3419a402f97b6169c68b4007805e00dc01980070062079c78e808280631acc662402f80662bd464a802f1a3e00c468e8093006500be64a8033006e160401885350bfa00bc0e08bab157a153c78e83a3076e05cc35085dd0d9635bc1f08d610656379a017c007033e32ac1d980370062347401981ed176200bc06e80a90e02365c5818a890d4e05a43c98d18806f00cc0038d23006e1dbc57a40379a4614240188d2300a200dc30480331a3a17c40f3893680a300c468e8033192a014468f809381422ec41da8e191a31014669180930b0500c60198007075e00c405381c11566065c65580510299029e0198031000e0ebc5d883a71a320eac0288d230bfe069468f850b014e3314043869906ba065c655820b17b603ac1eb8ea30845029e003803100a2348c2aa808397b6065c177405180621dbc003403180660ebc1d38d1917561d2c0288d2300660ebc5d58bb1074e346401880071b7a029c5ed80870aaa3312028c033075e2eac5d883a71a3200c4349871d0e0a36f42e88bda8067001c69080330106347c2fa80511a3a182c0868bb101ba065c655820b17b623040748c5c821b00cc003810d063a348a028c033000e0c74691819700a232aa18ec0070ede00ca086c1971956080466280fb83ca1512041c033006f069400340339a4232540eb80371a3a020c68f80331762028606e802f0f8e1912019c083006e182c6908d1d0bee001c0198cab04162f6c07188c1043608240d5831d12b100ce64a8083006e348400380571dda001c68f8d1d0bee075c2898d2322d6113c298879706ba0d846cb878d1a32066c42785511a0600cc5f78c8d1821020e0498cab0766001c031c063034e340a031c2091a2e0b141488ce8806f348464a81d7006e2ec40ff802f00c632ac0498d1f0bea1914786871d0af215fc3828d23198a029c0418d9480c700bc0eb8513000e213c38e871f0e0a1e6c10080628127067c00340639b7a45b42e38cc4806f348464a81d70a26001c5808b050752346401b80631a3e17d442783390e361c7c218870b0f361d1426c859b0b32154435684ab0af615f43378621212634943dd87c30c9e124c3a882391a1e03ec0864063992a00dc69081d70a26067c655884f0e3e1e6c8b68d2300a30ecc2aa8418800f2d64003805100c607040498d1d01be01945d88ab30b0e0f1c68f8367010a372c5ed4085804a02147ed906501410f1e5ac800700a2018c0e080931a3a01945598199195608b6106814d9a463c7420c406581be0ed468c836300ca361c68f40658056068c0cc8d031956014c03286f50eaa0cd428a8d250522368c674409383820e9c1d78d1917622acc01580d90126348c78e8bdb010a02843808d9b068a08b468f4093875e2ec41d38d190cf2053468f406380a2001c5ac80631a3a037c0498bb1004a02a438086f7078e347c1b38000878f001c34e8051000e2d640318093078e079c78e83fe878f348c2848d2316b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2962b080a485eb0cb417a42f191560bc213ac2751c2109ce0ee827285df01846e3424f849e0bba210c06100990bee0ae82fa881f198c28c43e7888a2a6a054c66301510a3e030828e850f0184143428580c20a1217ec06105f90f960308bf48083018402043db80c2419a192c45f09690bde030832485eb06dc3d842f1836e103a140c2b114a509d6455899684e7320c3774013802614ba111c0131ccd06d625c862682431c3c415406185ee004e49d801300c21502009c01300c206d417880fe8027018417a883d0242011411181b502420c3c140806107660b541398275233607448cf801301760cd417f91ac8503018417a883d0242011441188212282088e11088c48243018416a812105ea0bc441e895d076612a432c83070502088c47b42818242018417883b30cb22574254827303a2280c7978334844702741118fe88243018416a82f505e220f4437886d12ba4504330830711ee027425482231aaa0482111c7730eea385438891a70981048641f8a1880c3048449d81b500c20f6c0908061036a24ec1788a2282430484348806112760b5417882231306381c4ab422385e2018449d8121008a287c1118a13023611e449d8045143e0b54183842107c9088e16a8621060e0f92090c2f100c2088c15984851276144c05887870242011411088be824324ec15984850a2602c43c383e68163205c022886280c306d403080b1008a0bd410a893c81630bc417a8061036a02c444a88f881630bc443b887300d63db40ac827303a245040908e21016228145088a2d143600841f5865b0c42045c26f406180c20bd41408045042a0d3e10d88b2850301840da82d504e6467c0e882ff110209d40228691094e004c236871907d625cc8c3896c80c3160c08d84790d220b5403084211bdd01862c182f1036a166c13a84a700c221ac43488f5050218b45008a0d20820fe41a7427582b212dc13a459b907e160e144833c889b2a2c53540d78f7611343e140619276018406b854185e2150206bc061036a24ec06b82f114460f6e022898684470f6c2c140d785e2018406b893b12ae08741ff40d79276018417880d707fd03fe51780451325018617880610646018417a8219107902c671082d900d9018603080b101fe011417a8215126d03fe34882d50c8502c60308045036a26340308045036a0bd4111893c80c30bc405881b501fe018441f82891429018625382d500c10a262338eb681ff0a2451440b185e206d414482d50aaa28a44ac846f0d22166c31080b101fd018617a806101310a2617a8219013106d68bf81b5008a136c14482f51271171e23390248b5b05d40b986aa8b4f05cc7b981568b37129c3e045839276160a2ccc21b117d0a260da893b0512011426d858385ea24d2139cead04e63d82144c4db051230f22a1d0b10efe1d3c8c14289a1621dfc3a79183036b0bc426d81b48243056423c811b0dce04841444541944201144c244db8d4e0c3426d44e18436230a26fc1390546428a1a1d0b10eee1e04237834289b7324c18681c122a22afa013c02718cd12ae0e38cda888f2e8c0ee8d108833273405e88da87b701140da43d798860f4e1008c328787111c59743b3931e0114515433592ea01145074323944e01144c540d381a62f7a06bc04501ad05362a1895880b301640a6431191d6011445c430b95d20ef207fc66f01fd0bee23f81408427104477c420d91ea167431288da81af0bd417d8098812b0cfc1e14065846a0b4a031c6910cb21ebc735405f81ae037459440338fbe23b2017c4ab212500a64c885c912e5004e022896b12ce25a43e88960800f2d64017803300be2d640038045005e018c68e80951a3e17e4185806500c6347404a8d1f0bf22d6400380450026065464a8abd0051004e04a80631a3a347c2fc8013000e01145ac836713fe0dfc1978a1d005e0cd42aa83b506762acc4f080990c1e16d45134065805e02540318d1d0026001c0228b5900be32ac0d6820d1a46019404c820103ce331204ac05f1b7200bc0318d1d00be004c5ac8007008a2c0c655820d1a4614d40328099040233140f38d8303520f741ed8a890412345c36e8e0518b9018e02f802f00c61a942e88d2280c7017c0178cab00c606b42c183b280c732ac017859900bf2f6c3158b5917b603540098007008a00bc20c8cab00be34743938edb03da03d44788d6f2221017e0178b030e4e3b6c1e9820f1a2e0eac749405380be064a009cb59005e004c019c0d901be2ec41d78d1c8027014c6918013006617945ac8007008a00bc10983111a3d014e009848b00a5004e019805316b22f6c3158bdb01aa018c68f85e5000e011401785ff1a3a0d9c04a8cc503da2ec47ed86f90e5e08a40e08012812b08145ed4063805e17f43154033805e014c04a848b1a462d640318d1f064603640198bb0864700bc2458d230bde001c0228311840e3314185d0d70b0607040148c94812b2f6c3158bdb00a600bc2c08541041e0f5c2ed406380a6018c04a821380a606640ce9088812b348c1098bda80c700bc0ce832306162a22029ccab09b632ac5ac809509be347c2f28053000e011401785ff1a3a037c1b3820b17b6018c11482010e56331437b81ed0621137e01785fd09b5018e0e08f1d157a018c55943119cde2ec204ac31116b232ac0298007008a00bc04a8d1d01be) (q (ReplayFast.packedGroup 6 0x167446d821306a212ec2008d6f1d1a032c064842f004201e404a421382160744350815b008a0c4425d8e8d006223cc5e38e9f191a2ab206bc01301c22204022815b11da17242ce88db02161a842548661060e035c36d88f308061f22070c01302b60114030806b01c2074428c821311d6448408b8fe71add084e0e8815b008a00c429488f281c3004c070815b008a084c31588f511da1964356910b060e172461d86da84270044035815b095201140e582130cb2045c14088ed1e5e0c42140c1591edd084e02284a902b6072c32c82811e5e084c476428191d6084e0ac9052839728348d78a0081c3004c356815b008a0b643f3910b1222321447940d788ce31042dd83f101763bac1bc403189521fac262401382b6011406b8031145e28b4009828d13b1004e009811b1dc601140ad80d7006228b40708033002628bc05e8a11023611e485887770ebe1e041098a0481c3056c01880450026046c0e580450062056c06b8033145e28b485887730ec21ddc3c0875f00260384508811b08f2084e1fc887706d218b42a68a2881c3046c23c815b008a0fcc10b809901c2072e7718a0481c328b410f91b5145216e41b485af0551004e0ad8045006228bc06b8a2d14363f2c5d089d9020a4484502815b0062011406b8a2d145e00cc50d8fcb13b2188485887770f0211bc1fc82af01c2284400980bb0cb619cc6e08549042e28a404c8f3902fe1392009c06b143628b4517887700263f9c5ee865b080a370451440e1808a28bc5168a1b21622e840828fcb13b21dcc3b0821f017a085c8da8a29013216e42d782f70c0500c6018803301c2056c02284a9053a283c437821f0c5a289a070c0310066035c39c815b0952011414e8a0d01c228044df8e1d080242a426e40e182b611b426f402f89523b043bb87810eea1ef45d08621005e050c358867305d20384390844e8063035c019815b095201140e58031076619643c8829d0ee6283c70a83070db616e487a403186ba12a434882810cb242c43b987751c2a1ef4791833d0c1e2e84310802f02121ac4109851100610a060ad80450512285a0e5c0d70066056c25480450b8e3b043b987750ec238542ac81cb076628643228a030cb238ec1fc89d7060e087c36d8a270b723ce4035804510de032c06480210502053c85c4281880a349a0e5c4a902b601142e38ec10ee638544fd815b008a171c26f403382b6011401981cb10ee098e03688f8839700cc0ad80d7008a146403681ca833f26fc131406d82b21ae2019c15b01ae011428c8033145a23e450d81591c423db423289d900d601b40108117208d00ce0ad8045033e00cc0e881cb91ea1ce447b403382b6011419e8033076623dc315846513ad00ce0ad8045187600ca0cfc15b008a171c0cf81d11d6e23da0cfc15b095201140cf83b314063b3c507419f808a056c0198c3b067900ce0cf803311e9067e8cf817d85fe3a9a0b5c1d111f1051e0e589a481af0a040cf815b008a0b8406b8877145e27641738b07143618b45088429008a056c43b8485028e1504502414789520fcc26587730ec21dd405e8429201e123c1c384b702f9035e1708281033e056c02280d7028e0cf40b5886f0c5905ae022815b090a05ac316432988da3ada0b5c3291d6e11b42058852828f056c254804508ce35543b987751c2a1c442ac828913ae042c2cd843701320cbc1838661098212440b5814681af0b84140819f02b612a4022865101ae0a7450740d7808a12a40ad8681053a1a44008815b095201144e682e7060e3adc06b846d0d6e27e42c982a08d030a7450346518952011414e8633939a2c1c50742e182b6011417082f5910223e2170c04502b61464140819f05ea18cc0e882e08c67056c022846703a2236c7b388f685eb01140ad85190502067c17a848502b612a4022833d0852220447686611e5e23ac2a0c5dd0c650bd60ad804505ea220447b42f588ce056c0228f671102236a140c2f5033e150415984850ab60a022a0c15b11290c9606580c917590a7605e829c833f1214328868102b601142a08a2910ee28bc4ec87a307fa2c1c3b98a1b0ec210a425b87b7064a12b40cf80d111ae28422a0c6810ca2056c02286930a82274c51382e7060e3adc06b910f08da187470e89fe8a83150434046938952011456c868d942a274c5838a268d03056c02286510952220447b88f911b623cc34882e70e1216741838ea70cc21f247fb87bd11d63f9435a465185ea056c41f84a9008a194423389da8ca30bd4022815b09523b043b98e150ca219e610f8a288ca33adc6d7832285eb01140ad82d9107e167447b828911f10b66159848505b21e1a131c48305e2105425b833b1c3a0bd41dd90a9171a098a319c415096e0cec70e82f50c6218ca322ca2f1406109c5074643a226445a31dc8f5140228b4506904107f202f48be462b82b235e2313c3f110ae3c5a300c04508ca27322f6c4a9134e0c422f4c17502de0a1a0cec19d070a3f3c1c080491e15179e0858f028bc33fbc62445dd8cce3b5a2e8cb3d01b22dd22cdc2e315a9137621484dc8b07063c328454189522b6229dc4bb1496117474644b98c3a12e4757452f9d6e21b228cc2d90fcd137e75b83b2896b2fbc681432d830a0a3a109c2e921621ddc3c087750f7a11bc25486210d6214ec33940d18bca084a042c0d10109) (ReplayFast.packedGroup 6 0xbc2228013161601848c5808f00d616b400884790dae19c463e402f806600bc01a80790d361b8c1868e2f16c630d417c8301059901e601a801b001e056c0228a2d143635dc4ec4035805e00cc065804502b6003c019802f00f2018450d80350a52284201ac0bd008a056c007801b006600d432d8da7084a01140ad800f10ea21c43c887770f021dd42ac87730ec211bc3d286770ce6440c0828109020e142c8908a050eda152c0918293012901e6022815b001e00cc0178079019716b43fb407990ee21cc47c806b238100d651688690fed00be019801301ae004c070815b008a006c0658f9b006a2c2c05d86a7061a00bc4e7828d143100be3c887770f021dd42ac87730ec211bc009815b008a1e9471d8079020a275c1f986491efa0a8c87f802f13950386065801b02b6011450b8a2b160e2752065c0130066035c0098061231600d47178b0b02b61d1c271805509de225201ac15b002638bc58580bb0066006c25e804511ea1f843f2859d019623dc2378791084a0184310860f17421dcc3ba87770b2e00d408281070ec21e04115865b0ce6142c89088eb06be152c22a8123012a23b406bc5d31c8e11847214095a01e12341c4838b0ee1004e007815b008a21cc009402f8cbe46d4246802e806700cc00e86a709ba0074764866b16c60254717830d1b06160c38140338036056c02289e10066289404a8d7713a5025600e804502b616b4585803300c2462c03588671d922d8c22d866b064a360a019c21f003a1a9c0ad8e2f161601142d6801b11ea145c3f387910ee61d84019842908f202544df88db01ae0d0455280e111da427476640e18d4e2a941c380bb2019035e47a828d11ed0256019801d003638bc0ad804511ea1e443b98761161602ec35388eb012a13744764095885238c48074033803a006c71786a716160c3406582af006644840408ce3211100ce00e8e2f0036056c06580450a2e23d43c882af00d61dcc3b087e7161602ec2d688eb222217b430e84c911da3f9c018c117065900760ad800f008a28a410f815b001e011451488f902d605642ef80d118d1006e007815b008a006c00e917f10ee21cc00986a10ed618e44ec8a1b0216051c74f8b7114090076018836d003900c600d80cf02b6011400e87e9161616b401880330d1901e602286328067087c00d40318cca390c82c806100d60acc2cb918b19ce08c40188fe70baa045c0c48641051d00c615984851b06138c29a805504dd0076007815b008a19e400dc00f02b6011400d87e905e9006e8bf800f02b601144398032801f006c007801d0062033c03c86a105e2375c17c903e80f30074007801b0da6004c7718e1d023618f42784031803a003c00d815b008a00c41788fd90fc500c600e800f00361b4c0ad8045006621b43f1807d1d5a046c421811d1ae221a200ec00f0036056c03c801d001e006c369815b008a004c43688650f4600c43b983c91c2a195c4d0401d801e006c0ad801d00f31a8455286d3008a3b8c70e84dd071e0e448cc8fa30bbe104404c81bf193e070c66e401d801e006c369815b008a00cc27c84ff0fc621942ed81d10c4e034420b8d3e801f003c0ad833d1aaa1dcc70a80e108ce1b4c0ad8045002621b43488769108601840be8fd4801f006c369815b008a01e40ba84f9001e00740b984ff0fc621740ac81d11d5a39e442b85e3023e09ec2e4806105662b0c4348f8310d9006e04a801b08521b4c0ad8045071a3a640098851065221b200dc01b01ae056c070d1991129035e0ad80450b8e1b4c2978012812b006c254829d0036056c06780450c8600c404a80d70d4206d44fc8a0d08da056c2228045139a12a426587770f02225487687a881af056c02285c70952006c340801b09520a74254801b02b6033c022864309961dd42ac86d30ee61d843888031012a035c31d8e3b0cb216ac35687770f02216442a89f9139a0184416861d060e3bbc21a867306f21f140848331042e152c2e1869709ce026436887150e7a05fc0bc82ed1921035e2d584bb0d42056c06780450c8612a4708876b22ee0b5473f80990c3a0274777814b0216123c20c89cb201e273204ac4c30036033c211815b008a190c36985df082234fa018c4a90da6056c0228013053a215a00dc6d302b60114018801b03a214643f1862d00f1006e0ad84a9008a025442b88510fc60fac7ff919b0ee602ec00d4095812a004401886d302b612a402280790c7201b447a88eb1d9e23b204ac6d302b60114019885710a21f8c43683eb069a467c8cd869105fe02ec780403182b6011404a81d100610256369815b0952011486c809510ae21443f188651ffe466c06884bf0ee5025604a80d702b6011486c84c301c21a8423c8429002201b46c788eb11e6108c47a908b1cf9038604a81b701ae00440ad80450e26044c140803191d600c447940d782b6011486c86d3095200cc42b88510fc621944368fff02b205543b940958da6056c022807910ae21743f188650b82310203cc01301c201e406581d10129032e0ad80450b3a236c1068dfc812b02547b0807d1eda3ab4241815b033a056402290af0b8a10442ef8cb3164a3a642c8820119b902560ad8045012a23d42ce88db0c86179a04ac15b095201148cd919f01760bfc19e81cb0c0246b423289ca80f30384009815b008a1a8406b81d10a32))) (q (q (ReplayFast.packedGroup 6 0x18401d823d00ae062211ec0610c9e3e3c378403b82b60bf40f881cd00c2029c345864f0de2040408f803b03650736008823d08ee029c03082f10d0a103c02b868b039a392a11ec15b05fa07c4030823d1fa2354c378423d82b60bf42d184f50d52137413e815b05fa07c449d85a30d52137427a84b7014e07ac2c985d9079a093c30e861505a60bfc1e483f51d120e2411e8cfa87eb0ffc1918555094e0aac82b8a28849f056c17e85a30b6612dc03082f107ea0e7c12743f5802213d472d43cd896e0e6c35484290941029e00883cd0a6a1604053806105e2146c4588504814f00441e6853500c20bc428d85810a0a35fc33480a70dc22a7c15d84dd0c9e3912053c011079a14d403082f10a361604282866922ae00441e6853500c20bc428d85810a0a19a40ad8d7f135a0bf40f8893b0c2a19fc54f8e8d0756029c03d812522961df401b804507c7444460488f0879b01841f1864d1c860f341f1815b05fa07c403082d5055200dc1fa867f02b23d7a1fac64d085a13d46b0864f00fe11d4716844a87c70f3427a815b05fa07c403086f10c2e455c2ba8e1d153a28da1e6c15b05fa07c40308d530de200440ad82fd00c20bc40908bca839b01841f281cd22550f2666082071a25095e628825718590f0e2428688871701046e44389958e326c25085f9073632621c3cadb038e2a121bcc1530576040a139c1c906f208fc139437983ba2e2a1b4cc7f06da08fc1b4436d973a071c65d4369951e2ffa1a6c1dd170d0bde0ad82f685e3056c17882f785ee0d32178c17502e61aac1b482f1008a44cc4124063894e11bc031436986d205cc0ba8ac3042b0be410a802c86d30114410435f985a31241258c6a86ab011440e4353a33200b218ec84b1081084e109831c869b056c1a6434f82e605bc83d8c73005907de0fb8abb00590bc60ad82f0869b24ec289432d865a0cc40b389e4868f00442c0853d0d3e141430886ca866713a47ee4331801e2522196c9d3008a2522195c4991f850ca600881731ee50c8666081c91a2102c64a38045009b056c4e8401f85c60132008c93b02b60cb400883290656391c058815b1df60c840228823003e209a194c0b102b60c840ad8011065601145258328865b0cb440f804510d502c60ad80b081a7034c5e1432d865a00441958a4a8643003c4054295852a0c820fdcaa903f600b2123c3311896091c62743318476090462d432da0b2004427e832b09ee056c19685db066602c40078330865b0cac242842b08c6195c0ad8f4f0162003c196433190b6209c3ea8ad910350cb6455889b104e1f544068823060e0fe4236834e8653202c3ea82271035026e23789b9216102668b18c2c805b00b4022899a805b00b417f919f069900b60ad833106be24e41aa8353107a00b449e80991262026c233832d0651026e3489045214d0266016893d06aa0d7c49c8353107a02647de834d08da1cc44974099868e0d32016c09906aa0d7c49c834d0d4e00b4498809b068f24dc1fb8f09125d00b63538353107a201440183eb07e224bc49b84810ada3d94317865d0b9e172c1a382a31c560ca40168e1e86a7200c1b6893718621ab41a9435f86d20d7c1a9c35306990da678a836886db0d341f883f712623974497435586aa0da649e835f9c5e0d321aac34d100a200c369835506a6450469a893886ab026449586d3069a1984152835322ba220449c435382b20f321a7c4a720dd0d361a7899a867b0fcc182829d0912121c3a0845112290cc649d8934865b24c440183f307d622cc78b892e8653056c04c804512650b3616682ce864b37e40e281db19b50c0643082f7801e202217ac865008a2062178c843008a201a176c3f507de27fa170c1731f150b667448d470bf234fa0f4c1e91e790b3e69985f10bee350a166c5ef0bf234ea154c00f00990a560e28a988527074c0ed8c2a84af095c63542898c4218a44a54281811e16442c784a084f73b8420e90b70c16159c747402f84da00ba137c20319bd098e23b835284a30804654424f896e019a109cc03049e094411d8bec841b253c00789ea8397230c0078918837f0f0c06a80d916c906d627a85610cce23ea0cec561226106264f1868a82fb0944611417980e60d520b5cd7f00420b3411a82ce82ab01bc0a0414b851e0404143414789021772091c2d50841047622c8140822f196431090cd1df9042624e869f020f14fc23140e1894e3e42065c3e107c60d5c6ea40bd96c22d6c2198b36812b0e9c57140799ce23d2a01acbbf0d5e2f0a019c2e7009900be1358e3e80370ee40f683ba802f11d419d840c8027018414787b303ed003e0178013001e1a9c26e400f808a056c0078033005e004c43b88730c59004e01a802f0066006c0ad84a9008a01e406780130b5a005c58580bb012a0fcc26587730ec202f4070819f0195038601780130d4e10a471840cba01e272c1468a02817b12a403c809507e6132c3b9876102b6033c0098b0b017600bc01986a7008a16b4214801b096e067c25091b1140102560ad8013005e00cc00b8045006a006c50689cd051a283a009c079019e00bc019801b001e056c0228873145a004c50887910d422a943b983870ec20a540cf8a0480f3004401a802f0066006c007815b008a01e400b8e2f11ee23d414688da80f321cc1314035805e00cc222801301ae) (ReplayFast.packedGroup 6 0x99448989c512b505362d18f971cfd039e01784bb02b601940b783530ad605342a58f9709d213ac29087250bb2039a0a6c00f09620534440895a805f006c25d802f00c21a3c084c6cb04da2b0a017c15b001e09ec4ad801b097601940b78187029a101c0639107071a292c7e0845908c200bc0bd8108805f292c22c838d1c82101c7e0806102de02b41408451005e1c320a6c46f12be018c0a689531e420fc43e687cf0ec61dec76f84c70bae121c207836f12a10a0625d816f080e031c883838d14963f04392834708b20426084811484f705bc3df40ed83b22a1200dc353097601942a086a11d3214ec2ef801b0d961b34581850103da018c5928aad150a050c268401b8a82018415e856b02ae054c076801a84cb08cc4ab895312a2053472a8ede81cf018c0e680e7062508ce2eb801d1425073616685f5059d057e279838f081502fe056911c80cb466c05f826500c902462a3824e80cb019425b80910976057c0e680e5216e07ec386850915dd073620e8065097602440af86070a120a520c2c045001e28820afc2fd02be394a048c065096e15d4614870c80cb02fc061841d02de0bd4032802100960242032c16f05ea10740e686050abe14840c282eb071e093c24f81a5017e030c006818d0b5a053c0324185818602fc17a817f030a05bc010842f050205fc03081fb01ca0a520e6c4b905ea031c05f80c3083a05bc198827b00c205fc0c381850a1200840fd81cd0b3611142f1824f07920e247c0823305ae186a222c55f211d09ee20e82f5156a0bd420e833104f6060c063816f0bc6182c22281a5029e16b2032c16b03c6019225cc2f515d90bae20e82eb0ad60ee2198c0bf0186162c2c4811485eb02fc132c4f10b5216ac20e82f51f2e146401e826485eb02fc061816f030a008417a80e5062f044482942f5817e018427885a915650b5e14186470205099607c815f05fa2aca08acc2502de0084228804b077500be0b78115005e040a0e6c27704ca040a0e0c50b06ca2b220b2cb9f16de09345e1406382b6018c4ac801d0981018e0e08517008a0bd4031806d12f1018e02281c101d60b5c0b28517060a018c26181d10c56073216bc1650382145c182806305ea1efa031c1c101d60cc4022816505ae2624022806313160aac23786590f5a436c6f18677062e25e435084b885af07040758331008a059416b913313150b5e0e080eb0b6a011416b8e1f12f21c4c80280490382145c17a811302b216de008815085af0704075833105ae0d4a2dac2a5066107060678045006d02360e0808c85c307046dd428183820a02016c2e1005909ee0e0827a8b6744e4016416b82d600b214cc29900591296252802c85d70bac0164095812a00b2009c013005908460e082108873070421c45af838244b21f3c1c107cd0a7e14f802c8b5b1ff40164481890200b22d4c1c10e69169e7d9802c8b4b070436445a38382299a0f0c1c103c1166e0e0867a8b23070454a458f838238d2134c1c104d103c60e080f089df13bc01645838382435a2bacc79005915b60e091c88877070421d454f8382153a177c1c105dd15ae0e08ee08a9707047474545a2ea00b22a0c1c10b2114fe0e08fa08a7307047c6452fa15e00b228cc1c120e5144e0e090848a230704728450983823c72282c1c11b2914060e08fa289ff07046e544fd8382151227cc1c11b4513de2d1802c83e307c401641f383e600b20c0c181005906360e0818c83df07bc01642f985f200b20f2c1e5005902de05b802c83d707ac01641e783ce00b20f1c1e3005906ee0dd802c815f02bc016417f82fe00b2278c5af005907fe0ff802c83f307e401644e38b6600b20c1c1830059137e2d4802c8317062c01641f583ea00b2265c1c10b6d0bf60e082fc815702ac01641b9837200b2260c93b07fd12fe3cc802c88e716d4016401f803e0d4a0b3c979008a2852075c0eb02ce145c30f83fe81d711cc07540b5816a00b2239cea507fd03ae0b383ff0646145c2aa80eb02cb28a4022898c81d7059423984d71d72451c17f80eb0ff637da239c4730a71059e0b383fe811b3cec0208a6d096e023225ec00f07ff056c1ff44ad95b607140e18ab885270a4c62c81d7184d12a62c6824e8023004476142638022098a170c01105c105ae008816a8213004408444a580222f9224cc0111fcd01e6008807885bb004416e406d802201b2248c0110b4d123e008850880a300440284075802201d2150c011054106be00881ae890300445e5434b80220d2a22ac011095911460088ae8889f0044725444580221cda21bc0110a0110d600886d488670044763442b80221692212c011225110860088e5a883300444454411802218b2207c0111e6910360088e5e881700447a44403802215aa1fac0110d3d0f360088de6822b004408a43c9802239c21c4c0110d450c2e0088d7e85cb00446c0427d8022357a127c0110a0900860088020847b004420e84b7085241aa0e6c965130226244c68971094a3b3a096c2bd057626ea053c1ed16910246008830a803f08e400f405785ca0b5c4ae403b80ae029c01d815b05fa07c4030809080af015c214803b02b60bf40f882b505821e4c43c40a78076056c17e81f114d1015e01d815b05fa07c40308a69056a148c6f5403b82b60bf40f880a7007604b40d9403b839a029c0ad82fd03e2)) (q (ReplayFast.packedGroup 6 0x2d645b086af16bd01a623580691bed020e04785388047022402d80208013140429580610ada00f413982b72292008c08791350c26002404180851669020e280806104e60adc0878e81226a13ec10482a30ada002c2d1801b010609a41794083836e15bc2f280090cde09cc030856b0a02020c60a85511835020e15b8061021e44d430980230a5645240424009856e0184087913509f63a0413982090ada002c2d1801b047e0024134822d06d900262b6803d04120a8c0db856f0bca01842b58273056e043c7409135003608fc085861309f6008c337800b0b4614ac18f81c7063a141427f8083001233840c4410b8216043e0db80610ad6140443c410b8046018429582b7229209cc2b6803d1d0244d45a98613010b00242504023856e06dc33782090ada00f4011800b00c215ac2d1801b0a0214ac24b828120960c24173856f07360c4c11f808516ba2d445a78b2d021e071c5aa85051685021611f85e5063e071c06c831d0b063ddc2ce810b066233b46788bd306c60212198c5510aae0d9c675431f973615445cc431d9972154465b43138ada00f40db850100c215ac18482e70ade0e6c2f2866f0016168c304850506260c742a88bfb038e2da218ecb33038e2caa189cbfd038e2daa02fc05f136e2d72184c2b7092e14ac28080610ad60a0413982090546168c184801a810733cc5a98cef19ee020c5ea42b784e6082415180610b46006c28086c1056e13e4184c54106d10ade36186bd0d8209cc104850109f2006c2508ae1047e2a9a0dbc0610ada0adc0db864e85e708b41b442b78412006c49d830905e60a941694273856e09ca184c209054e006a139c20900c2168c00d852b09f209ca169c95b001e287a15bc2bf041201842d18501003607745cf823f16dd082618482fd05a601842d182b7032a1af43618313057a0c74694820919610c760f081dd14f6082453f4319962a1282189c30f03ba12aa187cb9703922efa184c2b7063e01842d182d316ea077463342b780c2168c169844680131404030856b05ce15b401e8009056d017e4db805e85a71404030856b05ce15b401e8009056e0b4a173c6c100c20b9c21c887922550ade3608061096e0eac32782fd0ade2b1415b42d380c21b0428082fd0ada10ec309852b0ad60a0400585a905a60c6453242f583920d341048b9085d714d425442e780c21b0483c826885c323c400788b6845303741708229008a000c38087070f1a1e6c6d542e18e561ca43c687831b550b76185802d05a50b362f08c5085430a842f885f71a950a8669e85eb1a7d06d624282b9061206d2084c4850572018417885650ab604220dac1b503250a5615c83c284df006c49d89852266261a132c3c91c85092609581ac84671bc400d4207856a006a0f5c4f103d507c663b8c0104c2337a0f5c2cd03d608cc0f882491802081c100820518422fe42458bc483e307c40f58c77040e08041028c9f18da122c5e64249803607ac1248cbd040e08041028cfb194e122c5eb42338542018411986c10a460ae46d0423385420ae400d81f1059a056c11982a1026a07ac17c82bb04ca09bc71f829484670b340f8823285af080c62142cd854204bc09381eb059a0f945378c4304ce0f4a166c2a1024e0b34167c2bb02a50b360f8826c8497006c030915b158e092c59342a180360be401d429580c2293410e8f9a850318548aa427b824e0d7a136c35f0035053618e8c81029a33f2132cd2b192e09846094233803608365388c2c82f732646a08261183105361308c06828f026400d4115997a092c66f41098612064a073c1130041032e65a8c6d0496329a058c04512cd006e030893b003602c205fc4e90369006e0ad801b00c202f6007893e803702fc02280611276252c065894d094e02f400d894101ce083416a8e1d0c3a380a073c04500c2006c4a080bf129602f421482f1061a1994372814705b9006e03080e7065a02fc022894b0196253405e84a7098a1dcc3b0801b129e1a9c18686650dca16e421484b709ba128485a894280370184073832d008a032c4a684a700361312073c04500c2032c49d80bf12960c3c8bf820d017a0bf417884f108220a8403080451286032c4a68691094e250423683eb0e31032e05f8061008a252c4e280bc817f085403080450a86253205ec00f00c224ec05f8467017a056c17c893f129a45fc407820c817b003c05f80cb017a119c030893b127e25346fa8eb70419032e00780610442220445a40bf801e01844a240bd80c20bcc49f401f82b2050200ec953043a25c2006c065003e0074091800d017a101c063838d14963f0472083570196176c05f85810b12045425b870d077a0c9405a40bd801a01942ef400d82b6393c0328063003e011400e8a23017a048c0068d2305ce0ba40bf89d0817b16e42dd8a4f1411007e0328063003e16e452784d0805f149c170401f80ca05640a880c721a5006e5558772801b393c006806502b6061400d895c801b393c006806500370874031400d82b600344ab801b003e274200dc00d02b6255c091801b09761a84084400d80ca018c00d815b001e257c01780e70912123434783530a7615ac4a983f1029a05ec2898519001a00f413684490466099462080bd06ba105c0428bb884db1b048058ac282f7018c007853b12a60fc44af84bb077a1b1c20b861d12a2) (ReplayFast.packedGroup 6 0x285a0bbc0bd065905b64d58177061e2efc0b681db17822ec428482bd16ca083c5da417783ba07640e38d2119b6006c0048d4d02ee011c15f817882ef07740ec8d2100c215ac69780091a9a006c0e38cdb031a148415f8d4519f2090468881a1032a2d7c0e08cb082db26ac1878bbf0bd615e40ed8bb100c2006c004856b17862edc287832702ee063429082bf17762e7c298816d048218345d18f1309ce06843128753066e2cba0bbc01b008e0afc0b2405782ee015c19842398012006c11c824d151e072456582bb04062eca126c0090472006c5c98a9116ce093412c8b8b18fe0aec0ca82f48473006c0e381dd04710a1e0ad82fc850b12841b68261155908e611c8cd9050e2ffc2d784ed0ad6333428a828518fe09046a98cba850b15ac1428ccc850f08e42b58ccd0a2a096465f828583422d2c0d1819519aa328c1b285330dda08642a9428385fa1a8473f427f803624ec1698957133e175a050c0a1118d09c6327843118c209fc6168271105d09fe6168c61167a0dcc632427994d2006a0cec4850572067213bc5a708e6124a134c16f02e607da113c2ed14160fec4fc42159ada1b842c083c8842724ec170414382860a1405e402b96c234c40158d4883bf0f2436f40a3918a028c46341bd83be2a120dbc2870179066632c81bc82f333e41268c1e82cf32f4600824d19bd058e05088f88287084c6014071834a01c2091c36903b20ab2085c821008a21b207ec0550041028e022830322663ef478a80bb08ce230c41f859c8143028400780a302b622da051c0450036085413440a192761b4c09188be80e701bc010400580e6058c0028061014606840d18eff01fa0282051c17f000b058c002852d00e6056c05186ad0852126c216845d092a115c2b58653034606840bc8eff070616cc1d3841302ce042c3148b1f150629cc58c80d90bea145a085c49500360cb4198810b0bea050a0b3c59d02ce089c56b4163800a012c0398429085e09dc08f4073833200140b781b700c215ac0f781eb00e6058c0d841b784f206dc1c44279836e0014025816f02fe233c039c49b085e12541ba8073094a0efa0dbc19902de10b407e84f70806421a0ccc00508ba115c0cc819707060e9c0258f7f1e1601841c4817e8147001405180610ad60be400280a300c215ac0f7849b092a07ac1df837502c61bcc2d981b6814710a4002852d085a028c13f837704f20a44329864b0506467213cc00508520ddc13c85011efd0a4624e85a684ff09fc22e84571db109fe051827908520014296842d08be115c13f868b0c9509fe00283a7093a3a5213cc0050a5a127422e8457034209e40d1838322920e9c74a40a38146068c00280a304fe0abc2b5427f8146127425f81a10936125477f85b3000a117422b8383082e0e9c77f81b796362c8453a8a850bea036449040a184fe0e0405040a381461e9c135912082f3117422b84170a05028e24e80a306f62bc4002849d014612fc0ad849b092a05e437983bf0b660dd4209800714ea2a1418a80d911ed05e624e839701470014025816f085e115c07e81b704fe028c0ed8ae515ba29f41d4808b004205e40cc8291159903f6002845d08ae0ed41d3838715b603f42b18ed881470014025816f085e115c5758ae1036e09fc54083a9011600840518178872f0794168438183b62a021bdc1e705a1028603080a082872a0457d8143154d01c60d0868a800b117422b8005072e01c42a585211ab501c61cb800506f610540b7849b085a117424a84570782146401e8381080616840384397800a126c22e849508ae0e5c1e08d5b00c20e1c56d856301f90e5e030800506f6105c1d78577036d0e2659081db16050e1e0e381c514f901c645e8386800b126c24a80710782079c0f5849d000a011c81a8f0a800b0dec20b815b0826126c24a8071078210b40f58473082a10a4002912b006e01140078a2113a224b45094005800a2a12038c16f085e117422b84a500e20e041c481a31af50e260f281ef093a10a421790351f550dee22e845706fa06941bd41c181b208640e0436986d20ab21b7c991001e29621b6cac709410da60e98a78869b0a3c0a58101110a02f21a2c1d316f9046e08d8ec48537148c4658dc8851f0a3c14d80bc80570d941a2802b23a90d1e2a08e928683002c1164331817624fa18cc0cf01710a262d4800b1de502f605d815b017a0dac4e840bd8176056c05e40bb81760cb4144801b1c250a2618c8881008a252c4a68331128e0d044a2828901350d0618c82f100d90cc605d836b06590c66022821b116902ee0228227116a02ec72789468177011411388b5017638bc4a740bb808a089c45a815905e236bc3e687cf0ec61dec0e8894307e2054476f80bb128a0c6478b8940863f0cec70e8887068218d41c7824e863b0fac87e86d885c70bcc212415f89d6057a0e0c02b038100ee01d801a80af0b8c02b431987da1322189c1a10b210c2617781ea804705c401142eb82e60baa018c2af00610bfe5c181f885e717a417842e787b60bc20bac1750c2a093a140c2f1086d09ce268806283eb2acc0fa4269a26623120ffcb7b03fd08261858397049d01a675c82ff00d106de56d81c503922bea0bbc04505d20b8c4eb40b181622802019c2390065043e0878ac103b62ae2087c1d303ae2bea085c49d09360c640bb8af8810b)))) (q (q (ReplayFast.packedGroup 6 0x282020c08d02b60174020801f0036024c1678098812730b401e8b3d0012310c03080ab03d60be46338dd30afe024c2f28270815700240b38026811b056c02e80410012023415d82d718bd02360ad805d008209b202ec06103de168c7cb82828083010400f803d00ba049c046405d8082017400f8061015610a425b8ec507520e8417c90a9094102ae03082f90c9d017602081eb003e002400d806100ba02ac0938135029a07c471f82c104962c740bd80dd01be362c6508d4d0afe17dc04940dd807a006c59f8b3704c22d82055c03d011b08cc0d9405d85f201060ad801b00c20bf435084bb011a01040a686c704560e8c8ad86c48083007c02e8146807b058c092816501ba006c12b803d02c60494176803d02c6049403082f1003e02ac020815100aa039c32786bd041d02ae01e8163024a03f40b2803901ba006c03080ab0502064e08082cc82c7006c0b280dd056a064c06e800919820aec0b141938036059406e82b50012064c63b82bb150d064e00d8255001230040b280dd056a0aec1018c1281fb05940a38165007a064c07780fc832700f40ad816702ca056c06e801b061229a20b3c06105fa1afc0464165807a0374004806103de3e5c190803d03de0694004816502ce072466b4165803600f40f780611f2e168c0b2824102b633e417e82c11cfd059e00d803d03de01847cb85a302ca0964120854b09d613a40ad800905e207242fa8c01197a0bf4160826b229e10ac031403d807a00245cb81670402065c5c44167807a03745d1801b170a09545b7812516e905960048cdf039235320a3c00915422a3455140fd801203a662181c31859022601c808901f90376098800903360f5a04bc009089a037201ec009012e03a40f5803d03f103a601e8009012e113206ec1eb03f100f604b803d02ce07ac0ad81a50012006c0d08197028e059466b8cdb15b632942fa850704162f4462180e9024a300412c823f19be32f430a81c70326334c30580dd04520aac47941c7824a007c0998d8d096e110a0c9c06106ea0e941cc870d0942007c35e915882cf018428c816c82cb08040cb8009040a2afc5e7814f1865051e0048cc1038e07ac0fc819704a104660b381c702c9017603086c107ca0a6a02dc3ff001e2562004c00905f2016c15e8119024e054a02dc061057a00240ad801f04f2193c23c882b03d219b402d8147085207ac16a846302ae0aa431f83cb00ba181c01b405b80c20af40ad801f04f220ac0c9805b02ad051e004811903c60924441814682330184004815b04f2007c41581e3023241a20f4c0610012056c13c82bd03c63d2c6b6864d03d213920a3c009057e078c0a341e980c2056c13c82bd003e193c7a5866904124562004c27b02b60bbc13d80091356056c13c828700c2007c7df81e8850f0a1c21486c3042109ee0ad827984f2078c17e806104f2078c16182891cfd09e615f801b00e301c40a6426f8b1a01e2104c1271c01081e109804508f906d62c384ca82bf07645dd413f83b22eda096cd1504be3032084c279051d01c613d86f080770804658401f890a006c15c801f00761a1409f81a514d100ee00f819d0572121403082f1003624ec16a803b02b6042403d8081025a07ac0af917f0552018c0508071040e0b0415f82bb02ae0bfc6b98b1d200e0f8c1fe826e80e3018417881a500e214ac331834b0311057e15c801f0076056c084807b05f204b600d806105fa0c4c36086bd025a377403182250141042600f86548077056c2208663033a0ae403082f100760be40848299089d042603082f10696211201dc56f05720bf415b81090355007e00f803b0cc601840ce82b905e2057c34285690869057e22f806105e2057c1e6401f8076198c0308d5308be067415c82f1003e04940da867d20d244d4295843d041205520dac2b900361a140d286f0803f00ec33180611aa619940ce82b9090a006c87581b50d0a0a1c2b486f103de056c03082f1003e0b74050814f037d06d615c803b21d6198c03082f10cfa05140d98263226900ee0ce82b9090a018422089a50d0e114c646856905c2452401d81b505ea056c764801f08c602840df805d07790bd60da82b908820b8401d8485024a01c417f82bd02a50bb60448150836b06d40928061090a0ae434382e108a60bc42b4819d0616110401d9149134a3b240a88463163a018c2c282a0836b0ae4229856900c20bc40ce82e1090a1a1c176824f0c620a1c0f781b503510bb615c806105e20b84242868709f6211414381ef04c606a2170c48505721a1c0ce806105e20f34170804102bd0b8624282b90d0e1b0436189a5191a110449d82e100f64452170c061134a121415c8687191a401454e82f9056e112a156ca7703b22aba135c26b21c50556073847902a9011e02382fe812311742168090854b1d1c0d642918bbe34fa126c475063e0cec2ae913684670be408c420f879e1cb208cc15b041e006c08c86f105760afc03082d50552070466081638406341208cc20f02c601846e982330c9d039e08c80e68467006c218815b00c20b541198c890672341a119c2a90381083e030820f0c9a3b22107c1630d4e08cc0eec06102020aec80a86e082c7006c534851d03d601841038da10d86151202ec05d06e20f541ad40a1814201140b141c1854a0a9c4ad418d8ae61c320bcc97b008a) (q (ReplayFast.packedGroup 6 0x3ac11e40178396011400b83c5005216e45b1401782b6093400b819f016215520cfc21d039502c620a8260802f056c12680bb078a03ac00b855507e20a4469f833304b1005e00b80b10395005e0e5824d04c20dbc3ca87cf0ef638540e580bb008a099c1f988c302b602ec0e580eb033e05e4233801684cf056c0758edf02f2067e78b819e84c302ec0e58069006e0fac236836f060a0c7485284cc84bf104c034424d86d6056c0e5822b843a15520e5c15b12760b4a0c7c40118c5062e6b58068828f056c4b98045141902ee0ad850c80f30e347aa8068806f38bc01b9185061a01e47648d6d061a117c585845b04ce136c08a808f045602ec066818f00aa13bc80a40bb82b6084c2e9821f07fd01e60228598806f01e401b830d040a35b45858259018e0cca01bc15b00f2003c01b40799c5e2c2c1868205045604545b185d30a12063c7648259202a137c0c5807881634614717809f8436072a034c069013e01140584069813e0dac03440b1843a259204fc93b028d026e2b782b102fe06ca034c15b008a082c4b480690162026c198913f226625aa04dc15b00d202c489f815b008a01a4058809b107e258204dc09b041601144b48c3f12d501a60228069041625a204dc15b013e27f2034c069008a258c126896108f2026c146861d1d7e02ea126c0450686258a034c045237625848c2815d08fe0114034896a802f056c3b980170aaa107c022898301d6429c6aa83b3049a05e200bc0451306056c2668d551d820fc40bc84a3002e25ca12ec04509c1051e0ad814680b7056c02d417582ea006a0e9c25d03a5096e12d80aa84bb09840c2425399ea091460e41f181b206da0bec1f101960d8c0cd412d825a094c0be425b84ba096c61140ab994202ac12f8bf680af056c02b4269826a369488341e1811a14ac11c816d036a12ec35d81e101db03b40e4425996c60c3413781148497038c0bd41db8d42092a0bdc1db02f602aa0edc1db20f908563538214801300241564257801209a212ac0090699050e004814282470024091410f8012043a128c00904ed0216004808481070024041424b80123a52123c0090b49090e0048246848300241a7416b801205aa04ac009012908fe00484b484730024559423380120a2a0fdc00903f508ae004859684530024399420f8012090a105c0091c2508260048528840f002487d420580123f52101c009207d073e00481ce83ff00245c041f5801207d20fec0090d9507e60048ba483ef00245d341f1801234620f7c00918a507ae00486ce83d3002469141e38012322a0eec00903ed075e0048af683a7002460841c980122c0a0e3c0091a35070e00482d0836f00245d8419b801234720cac0091a3d06160048d2482f7075c04b4167801231720b2c0091bbe2ec20b1c00909760fd40b186370d95058e00483f504fa3a5208cc00906a631cc00481190d420d4c2568dc882a70b4c2a6814793fa003c4a8413b808a003c5044135871a43c2097c00918a9047e00481f5075e07da08cc00915760d4a003c009000d0456004918a820b0cc405d800f13a103f6004827481d70d5443440e380122bd206ec00915ea13c206bc0d701ba0d8c0e28b4c81bf035c06e8361038a335a06ec1c5199d035e0e28cd2819700245ac40ab8012325203cc0090146035c13481f701562c2c2e580cb061a159c03c40ab8012028c0fb80d701562c2c065c0e3054902ae00481f7014602ac134856703760992039c06b00e502ae00481f709fa2d8a051c00903fd028605188be813f01144b1409986ba323204bc0091a41024e02288c706d6130c075815d040e025c3e687630f42024a04bc0450f5645ec4628df31185024e23f84b3120a1d9c26a88bb03fa0c42043c009010e2ea2048c0090596160c0ab408d80122eaa043c1d303b22dfa036c19708be0242032c009157613f45bd40618012440202ec00918ad011e174818480830024192403d801222140db403b89fa1812012c8df0785007e004829280370b94004c01f00820024082803d02b204ec0a984790141002600f809700ba056c00d81c1013207ac0208009008e00945908d11025e466c133803a808f056c00d81c1008200f453a8b57025e466c13382011681002604b805d02b6006c04982f90082002403082f100da467c13f864f0576087408a806300ca31da012c05d00360be40f58041019e01841788025010e04bc036919f2336011c32782bb085e099c1008b8903de032a043c15b003607040468ba2804b021c012809f22e5026604c8040814301040ac805d00c20bc400d82f923360de415d864f002206040a6409982b22fa2023c00900c23eac023811e812f018416a82a9012738bc020408d80ba02d4020405d82b60bf4350801b00c212ec02e808d1f2e0e8c36080931b920a14593409380ba02340ad82fd0d420e2a046c05d02b60bf435080611cfe168c0a3405d812e01040ad82fd00c20bc40b682b70b621684289805d057601e4006405d8012046400d404182b602340508041007a06fc02e814f00c20b5404682a90142007c020801b0382025c01e80090126065455f4093974603645ab408d8082002403082f1011a024c58586ab1d922d8c80a80150032358c0c183c88127018435380090d563b245b181dd0a2208e2046c041012d01760208b75007a2cf40ad80d91c02) (ReplayFast.packedGroup 6 0x5c4131404585be056a01bc00d028500ce1418b5c802700141a940118bbe07a2007c57300d10036006836b001e011411e800d002602440ac888100f605447108017018601d40e58465017a0c5c85c80108027004c022803703220c1c01987cd0ec600342138069082a02042b8837f1b3e00ec19d838503960a7c0d881050572119400b40338b9230da006c00d008a016c006918500c5004e0068045002601a4019822b009a1024741404d801a12f4019c01300d20dac1c9813a8027004c006804506d60e541154013802600ca023c07b012100ce02280370175004e00680450da6018c026813b001e004c2388469002e072c105883f01fe00cc0824013801a1b4c03182090da6011c0068063008a03ac0e88277060e003c07f86911d4e00cc3e480bd0f7a01ac009805f00fe005c03b814f080a0e347e684a480ff0114183800f055e05fc36b81b30396152408b405f801a018c00780ff006602f40e88091055e05fc84481be802712bc02280eb002605fc03981b903e9004e035808902a204c4092817f00e6022c0094047801a1b4c03181d101220c1c007807f01fe00cc05e80b9008e027402f81f90b36055a05cc04501d60abc0bf8157019201cc844407f801a1b4c031804501d603f2026c00d0da6063a006c93b006e0032018c5e5000d003601885e50102001c03f800d02b20344023852e8063011405d8daf0f961e0405c80170cb6003c075806902a611c4730821f0ce60a8c15380910c3a013413081590062052c2db40d1800a11cc05a80a28173220403fc21f0121017e174815a8073017c013c0f5012100260688062800b076c07681ed004e00e40048091039216ac08c83af0746001405c8f250d360894031400588ba001456d8d7307c208840e2822703ad009e03f802704f2009c0ee810f04b901fe013807e81e7126c0bc83b8804f0024013857701d9009e11c8043048e05bc0c38041075e0ed42d08163014e13d4034840306fd00260ed85ab001212ec0f086a103f900260ed8027076a01a400480ef01e6035e0f680a781ae056a013c0270ac6076c013851b0392029c0b18f96814f09e40ed402783b6009c1da80a6827f2d1c1b083671689048e6688ccb06c62d22053c009004e03bc0ad80f3038a0dfc03481db0246029c09f836303da334209fc1ed1995029e077815b038a029a091c0ef02b60714079837f00d2048c1b0836703da2d12091c0ef01e607b45a340e981d207641a240e983ee07540f14027804e01fe25d8122804f009c03f8027082e09f40ed402780d20f9c03d870d02b603a409f8365004d03a60af8194804f07645974009804e00240f5817a804f009c004c07b00120a1400480e9076a01a40ad83af01ad03a600483b500120a14108851b001203a40b78f970ac6058a108c009075e0dfa0f5c3e709761a840f5850120a63dac29f8fbf0681002625d91cd00120842076c4bb01da084411c4285811616a2141cd3906ca34b2130c037001909762a08e98839305bc0b98118833f08b41f881bc831f0dac03140ff81fe01140c7893b0391063e00780fe8217393c04840ff8506042c70080fe8217063c130828504ba19840cf810b067a0a5c79880910f9e01a43bd8f17217d0a160cf81d1050909861b58984831f0a0c130818f04ba00dc86a80fe831f063c048826105060a1c4c28407071a318c1fb8e4100d10a1e0c791250121063e0c78985050630e20c7c03704c2063c0348ffb0ee638546d780fe831f09841fe8283031d0a1610d80908507067c10d828182b2024212dc05702b5074e5e48b3a815702ac12d81d284ff120c034416b840a05aa03bc2b31ac901ce03b807284fb03d42c1823884e7105c03440d184e60114068427b840e01144b7427983da04620adc15b04ef085c048415b84ee08640ad427784ee00ec0be8fa900d109de20e841b000d07be20a8068825f10cc048405d825e07bc1b0805c84eb107c0344271845a0fb41f880690ece06f2091c1f502460842109c35100d1024e01d84f08123084c1388093012109c68c28091806e0244138820b049909c610e821284df11ec034424d82b60932136c055007e05aa0adce2f00c5011e0ad80468277056c09d409382b6024a0a9c15b02a504160ad81048383056c0e0422782b6089a109c15b0425042e0ad810a84cf056c19840ff82b603fa00ec15b003909860ad832284bb056c19a40d182b60342126c15b0a2d08f60ad8860845b056c4a9422b82b6282a103c15b1411072e0ad8a128393056c51041bd82b6255a0cfc15b12b9051e0ad895e8287056c4ac4109834a069c084856f034e06946c481428033122c0d6400b8b0e08b42c1800b00320f7a050c2071a8102460ad8213008a028201dc19f012200ec0bc87928077067c048803b028d02460cf83b1073e00ec24e823905923a4c048419f807605b20a3c39f13560ec43c9836d037a0722028c43f0ca500ee1da83a900a214b428f803b03b901461da81470752182c2af80510081051e1e3814702f310a4002870c828f0ed408740eb82b60c0205dc15b12be003c511407d80fa01a2058c37f00d1027e11c816d117a0232014c08100d1005e126815b039608ac0e58017028e00a4063809e8053056c05d802902f2072c0228017028e446c1b78d550ee638547068209131d00a6014825d039500a60ad8017028e))) (q (q (ReplayFast.packedGroup 6 0x165402e80f7001a0b7c04b8089076e441c26a827a801b00dc1fb800d02c2364c1bb400d806e0fdc0068161220e022475d405d816a042c05a803b015a044c08e80ed020a037c02e411d82b60714091411383da14143024105816a043401d807d0209043605a810b843200da074c1950bf2066a02ec05d00f901de13f807d00ed025604a83bc81a7000417f40c987da0fdc10e8206805f05b4017808c817313c4303400f889e1584206800f0f121f4c0864087810e03a41b081fe8153032411c40a586b203141f040958002028a001c00320521c02047c609028d01ee03e802680eb149428f813a80c30b140ee405b9d26055a02ccfb1002d01562de80b880a3023c02a80cc8097000404a402582c20fac06c400182fe0294000802500a20164025810f008e026432a404b85720e94296804b036a004c0bc805b013210fc007818880b705bc32a802908aa01fa02cc051004a00041cc83a507520e9c296804b02f207bc0fd807b0132268c25082c9058e05242484051804a0ae400083a9074e14b43428561031a07ec01ac0a90059009600083e9014a05fc00980ff02860cbc00b8623004a00dc01a818505b605842378fd70eea1ddc2ac8f07220601d45844035804a05fc00980590c9d00960bf801300020e641d283a9074e14b4025817901fa07bc03d81fb01fe050c00b8623004a01bc25088cb0069009625082c91196052419480d2800302940bf80130286042c000802500a20184305817f0216004c01281a301fe050c00b8623027901460bf801301fe050c01280170c460004085805100be00dc6a085f71a9901460bf80290002042c0a1852d009606d4009806908c2182c07f81c9006d0096085852d009606d40128029001e063c2308068804b05fc15c800100a2042c296804b002605bc03d84b71cf6016c27d81bd03ca02d4089856f004a006a089c0ff006e0fec050405b82fe14b4054805a8003042c052817f028614b4025801302de07cc27884f7000201ec03082b9089e3762030c03701fe005c31181851a820b6c1fb8160800303fc0148113002e188c0308b611786000483280028227113c0c7410b82fe004c0bc810b022644d430987928227042c27b84f10a5a05fc02c8631033a016a02cc43f00ea00dc052817f0286004c296801711960c6c323882b0af6153402c8253000d042e0bf852d0026042c6e9864f11960c6c323817f00a20164296804b036a05e408990c5078e00e2089c16f0226040c252411382de067c0dc4059814a05e408984dd00b1042e0bf8051009614b40b7810b00f618c41a5410b82fe0ae4296804b036a004c0bc80750052003c89a80690c26047479983c7028a04ec2458038814b042c15c80a500520bea052c4b30a5a012c0da80a5099d06f602881bd077d0296296804b00f605fc009810b074e0ea415c80a9014a00b40fd410b86d600dc259817f002603fc0a1852d009606d40bc80170c46062c2a6810b0732071c0e08d48838f14b4009817911961282085c36b006e042c1fd852d009606d400981790396374c323882b1fea305c0e3824519e1072e1b5803702160fec69b81c18a6e3fd20dec38f00b504f606d8d14822714b4025802900f612dc03781a1008e06d40bc816f02a204f40898155094a0ca424c839103f605cc25084f1074e1a9c004829083730524010419f83f6023c01c413f81160c62091c123016103565ec80d516ad048e09f8122828f0b6401b400d801a09c2083c00d033d036e00681c0803b003400e4003801a000a06cc00d045902e60068146810b149405c406197862d8406d8d4080af060c0514035806a03640424051802613d427480510ca620ac23b86670ac24524083813a80a32ad401b801300a20ef402b806080a32ad401b8013037a014429a84f505e213cc2068ab5006e068c0dc800d0382099a028c13b001a2ad401b8267002603fc02881cb0a7a072634181c8839703fc01b84d90393005c31180a11a9217cc6a64051801a004c13384f50156354c02841bd80ae028c030c21f0169015e07f805700c101c607f81730141014627a84e9041e0144038417387de05ca0dccd090bee342a0dbc22f083106d613f847900f5066600681bd0bae06640a3403f871a3b4c27183bb007e01ea0c8c499019d063e0078294830f087c01b417387f209ea0b8c5270192079a0b1c20d02020d7a0b0c00d0379057e006821d0379056617482df0379054e01b84f10c15052e0ee83b503e9050e006826681c7017c01b401f81c6007a035c06b004104ee0e68605006d04be12f826e819f0e34067411986d600da04dc09b006d045e079812f004d041608280b081f313c401bc03704360932067c21307c101fe067807e819b033c066409181f2024207bc0f70121043e1398090820b09d4048407d80fa024205ac0b5012102ce059809081fb107404840f588360242079c40701210396072809081df058404840c5818a0242063c0c7012102b6056809081db03bc04840c181820242005c1730015027e002809e806b00d40db40eb840a0852068c49501e5032600281b481870014128402f800a00ba05ec0050b1d02e600284ca813b001412d4057800a015a044c0050a9d0206002847280ff0d74211407b86ba0d22034c38300d101de1be806880eb0cec0344063867e01a202fc57100d1016e178824e809b) (ReplayFast.packedGroup 6 0x302c326831b049100f60008007000602bc0098027075e095c0168021000a011c0a180ff0572005c3118a9d0c9e00f2023c14301fe04e40aa8a9d2366005c3278623007b03340e94005804200b40038003004e004c1d680b7006e011c02481b30352233c00c8005025200f4374864d00cd01260a182b9024e3b1432780aa808f001c001802d0286004c07f83ad006e0fa40f2804705460ae409380171d8a188c327818505b604540cc40478006001c0c180b7075e095c0578001004200b400983ad006e011c00c8485031206c401b87430c620132023c8cf02860014094803d00ce039c18d90c501b6035201ec14301fe005c31183d90c9e33f40c2823b1a2900160a180ff002e188c762864f000900860038003005a050c1d7825700260e741d680b7015e00dc0378021085e011c0988125026612847628103007a0b2430c81dd226a060c1718017025a08fa023c007000602bc1d780b7005a004c1d6803704ae01bc010814301fe011c0d0818303ca012400b862300963b14327822880970554080864f0486311a024c257004212147118155020202fc00d404782c6011c0c99008808f0ae40958ec50c9d00b60018007075e095c0578073000e000c05b82af075a00dc08d817f023e004c1ce81b309de026c004800f04460444011802d085a016a01bc003009500460088036808b02e401b4041952e00da01fc093006d00ee01d8036807b042401b403581ba00da019c03d006d00be12a80368053104401b4027880a00da012c59f006d007e2fe8036803b173401b40198ade00da007c55f006d003630380368013159c01b40078006001c2718056800f00040038405030d001e00c800f0012001c49d800d000100660038003000213c40fd85d100a20542007c00702cd003607f83e9006e01fc13f8029132a05048d981430546005c16d8e010c46058402a872301750026001804b0185001e00381870001001e003893b0002000c025840509e2030c07f800903f6028c0bf814305b605940f88051019500260b080d90176129c14e40079616053c1028258800b04b40c24003800a001c0218239000e010c001816c800f05ec1d7808c800b00140018001027e05b2001c00300020ebc2c181be8007092c0b78003000b08e41d780408007092c0d280f1013e00141d585870a4e17fc0368002800b03c40b640038a820d1c78f808300b500061408003000203f401b810f00b20a0402391b28007000407980fd0006164c01b854901ea0fa4087808101fe057c7fe87790f3e17ec2df801c8007000c05a80a302fe000407e80f3000602d40fd816901460014025849301ea043c009800d10f2028c0d2814303f605a40d18f65000e04b40048e810466344a006c0ff0286148400b8ff50c4637c40d18018800b0004001804b016a124c07980fd021e004c07f80050a42068c0fd8169001a050c00780171fea188c6f88019824200246a7400f8002000c07985611c2e068c290816f006a09ac54e81bb001d0036001817f000b000c05a80a28007000407e810a8003009400f8005001a006401b8241000600bc1508075004e023c1d8839f0152441c0528e690182000422e835703ea3a4c1368ff502d6012432a402f8032001400f800d0482000c01785df11620254000826907ba12041d8857d151206ac0d6853d007e04dc2148462803f00140068019077a007c27b80330bbe01142ed4033804a00ca022c0c7026900ce00c80050006009c0639106804f00dc00480c91a7d007e00683bd0032007c001402581de135a002c019001a009404a84e3000a03aa012c019001a027a00fc2390b0e05c405e8085010d00660068011047205b40238583004d00462788094800b003404f8095003e00140b88011011e011c00c80268023003404a800502e2090427184f70792011c2478025135a009c04883dd091638140d44005801a025427184f7000a03fc120800303ea00041e881df006614d401281a50302120400881168067000401b80e902fe050c16d816107ee334c0198201032e32ba00fc00d013e025427184f7006e09040018d6922fe115c00b854d003e07d400083d1159e01140ef401f800600dc8bf80170a9a35a422b800d0966027c00f8e93071a01160128d3907da007200fc00d0482025427184f704c9004611a81c2800b001404080948007003400f809500ba0ec409780030d4e000c006801f012a011427184f70482077a001c01f00ba00040228079001a02542788037010203fc0048011178234fc64f810705b6000a02ec04500f2007c006809509e200dc27184f704820f440c581df00120a4410e8106808b007c006809509e2138c1208045019e0e3410980c5018209fc03e807700d200040a58063076214d44d68e9302d5011600f800d004a01f40588001204e052a012c333153e14d41758eab01a60ef200fc10b001a00ec1de82390b0601ea006c05d001a017c086400d801a318c00680b5015a03b410c80370076035c3038505039d003602e80b5000a03fc056800d01da0394022801f006e0fb406c91070a0a0224020401f800a03fc022836b0076009479c8505014d003602e80b5001a01ac07b81a5003d01ae1b580b5000a03fc05680b30b36027402282f7004a0314035400d816a001407f803707ee00342cd815b09ae0562006c03707da0fdc05a800501fe)) (q (ReplayFast.packedGroup 4 0x5c31186750f6a1dec00480e30f3a086c0b04009802e004c07f80070546152401882db02c2038400083fd07f6062c0b04007800a001c0018009001a007c01f80f900f2002c0d280a6801b0014001800d000e00240b7800500060104290830b01a200a400e824f001e010c1e380fb038605d41358231046a05dc0d28191025a05f2007c00302da0042004c0050006001c0208013006a095c0ee80a30052022c0048065016e003c0298019035201cc327400f84ae00cc01780610932055a004c005006a0052003c0050006001c004816f05ce0bcc1018099006a0caa004c01b0012001c00280030042008c006824b004a06940538027076e0e8c0078420804f000c2c1803880470014004800300890086001803b0089006e00380050232004c00180010a3a146c038401580060032004c005000e002400f85350232095c12c80130006000455b85e30036077427d80d1035e03fc0b984b71d020282003c00501c5000e001815d000e0eb426980038006001610f80008007001c0018013075e0e741d680af006e00040138257005a008400280470572054401181b70c9e03340a180ff0572005c3118015009e08dc0a681a30055008e0038003016e0ebc12b80af0002004c0168005004e008402382b9075a00dc01e822f00ce039c78581510046) (ReplayFast.packedGroup 1 0x6001c000800502a5000610b8000800f000c7418007034e004c07f82a30a92000415782b90286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26178 : (runProg 6 (evenMask 217) (s26178,get4 s26178 0) p26178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z5758,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u102 Z2076 102),(R (R Z7226 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2872⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4664,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1352,Z6086,Z1352,Z1352⟩,⟨(R u107 Z2276 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3093⟩,⟨⟨(R u65 Z440 65),Z4874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z6597 u64 64) u128 128),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2518 113),Z7739,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3375⟩,⟨⟨(R u84 Z921 84),(R Z5183 u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1887,Z6941,Z1887,Z1887⟩,(R u113 Z2708 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1215 24),Z5781,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2095,(R (R Z7291 u64 64) u128 128),Z2095,Z2095⟩,Z2958⟩,⟨⟨(R Z269 u38 38),Z4718,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u27 Z1386 27),Z6194,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z7488 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4899,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1672 u88 88),(R (R Z6698 u64 64) u128 128),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3517⟩,⟨⟨(R u84 Z1029 84),Z5466,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u102 Z1976 102),Z6997,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u102 Z2768 102),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4368,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1311,Z5850,Z1311,Z1311⟩,⟨Z2202,(R Z7330 u16 16),Z2202,Z2202⟩,Z2987⟩,⟨⟨Z330,(R Z4764 u78 78),Z330,Z330⟩,⟨(R u93 Z1499 93),Z6334,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7596 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3202⟩,⟨⟨(R u76 (R Z616 u75 75) 76),(R Z5118 u78 78),(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨Z1771,(R (R Z6805 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3602⟩,⟨⟨Z1095,Z5502,Z1095,Z1095⟩,⟨(R u102 Z1994 102),(R (R Z7035 u64 64) u128 128),(R u102 Z1994 102),(R u102 Z1994 102)⟩,Z2801,Z3876⟩⟩,⟨⟨⟨Z141,Z4570,Z141,Z141⟩,⟨Z1327,Z5871,Z1327,Z1327⟩,⟨(R u107 Z2238 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z375 u16 16),Z4833,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1535,Z6518,Z1535,Z1535⟩,⟨(R u49 Z2499 49),Z7688,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u79 Z812 79),(R Z5159 u78 78),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1849,(R (R Z6883 u64 64) u128 128),Z1849,Z1849⟩,(R u84 Z2663 84),Z3680⟩,⟨⟨Z1114,Z5639,Z1114,Z1114⟩,⟨(R Z2044 u111 111),(R Z7175 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2838 u87 87),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4150 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u23 Z1153 23) 24),Z5769,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2080,Z7248,Z2080,Z2080⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u65 Z221 65),Z4682,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,Z6110,Z1356,Z1356⟩,⟨(R u45 Z2300 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3102⟩,⟨⟨Z477,Z4887,Z477,Z477⟩,⟨(R u93 (R u79 Z1601 79) 93),(R (R Z6626 u64 64) u128 128),(R u93 (R u79 Z1601 79) 93),(R u93 (R u79 Z1601 79) 93)⟩,⟨(R u49 Z2524 49),Z7755,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨Z926,(R Z5187 u78 78),Z926,Z926⟩,⟨(R u45 Z1904 45),(R (R Z6958 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2718 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4329,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R Z1227 u20 20) 24),Z5785,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2965⟩,⟨⟨(R Z273 u38 38),Z4723,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u27 Z1420 27),Z6222,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2333 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z604 76),Z4903,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6713,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z5470,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u102 Z1982 102),Z7003,(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2773,Z3849⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4443,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1315,Z5856,Z1315,Z1315⟩,⟨Z2206,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2206,Z2206⟩,Z2991⟩,⟨⟨(R u79 Z341 79),Z4800,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u93 Z1510 93),Z6358,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7612,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z694 u16 16),(R Z5123 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1781,Z6813,Z1781,Z1781⟩,⟨Z2628,(R (R Z7848 u64 64) u128 128),Z2628,Z2628⟩,Z3615⟩,⟨⟨(R u24 Z1099 24),Z5508,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2017,(R Z7066 u16 16),Z2017,Z2017⟩,(R u23 Z2807 23),Z3882⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4578,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1340,Z5994,Z1340,Z1340⟩,⟨(R u43 Z2244 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z384,Z4837,Z384,Z384⟩,⟨Z1539,Z6546,Z1539,Z1539⟩,⟨(R u113 Z2506 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5163 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,Z6910,Z1858,Z1858⟩,(R u84 Z2669 84),Z3710⟩,⟨⟨Z1129,Z5645,Z1129,Z1129⟩,⟨Z2049,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2049,Z2049⟩,Z2843,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4166 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),Z5773,(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2085,(R (R Z7264 u64 64) u128 128),Z2085,Z2085⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z233 65),Z4698,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u27 Z1362 27),Z6134,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2311 45),Z7457,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u76 Z488 76),Z4891,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u24 Z1627 24),Z6666,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2528 49),(R (R Z7765 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3452⟩,⟨⟨(R u84 Z972 84),(R Z5191 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6963,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u113 Z2726 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4349,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z5812,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2155,(R Z7316 u16 16),Z2155,Z2155⟩,Z2975⟩,⟨⟨Z285,Z4732,Z285,Z285⟩,⟨(R u84 Z1454 84),(R Z6282 u16 16),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2356 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u76 Z608 76),(R Z5095 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1745,(R (R Z6747 u64 64) u128 128),Z1745,Z1745⟩,⟨(R u49 Z2576 49),(R (R Z7832 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3553⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5491,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u102 Z1986 102),(R (R Z7008 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R u102 Z2777 102),Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4554,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1319,Z5860,Z1319,Z1319⟩,⟨(R u43 Z2222 43),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2996⟩,⟨⟨Z354,Z4808,Z354,Z354⟩,⟨(R u93 (R Z1517 u77 77) 93),Z6382,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R Z2483 u111 111),Z7618,(R Z2483 u111 111),(R Z2483 u111 111)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),(R Z5148 u78 78),(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111)⟩,⟨(R u107 Z1815 107),Z6834,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2650 u20 20),Z3620⟩,⟨⟨Z1105,Z5612,Z1105,Z1105⟩,⟨Z2022,(R (R Z7106 u64 64) u128 128),Z2022,Z2022⟩,Z2819,Z3934⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4585,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1344,Z6018,Z1344,Z1344⟩,⟨(R u43 Z2250 43),Z7413,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3067⟩,⟨⟨Z392,Z4863,Z392,Z392⟩,⟨(R u93 Z1546 93),(R (R Z6566 u64 64) u128 128),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2510 113),Z7718,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5174 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,(R Z6919 u16 16),Z1869,Z1869⟩,(R u84 Z2673 84),Z3756⟩,⟨⟨Z1139,Z5649,Z1139,Z1139⟩,⟨Z2057,Z7193,Z2057,Z2057⟩,(R u24 Z2850 24),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4174 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),Z5777,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u102 Z2089 102),(R (R Z7282 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R u113 Z2937 113)⟩,⟨⟨Z249,Z4708,Z249,Z249⟩,⟨(R u27 Z1381 27),Z6162,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2316 109),(R (R Z7478 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u76 Z500 76),Z4895,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1652,Z6682,Z1652,Z1652⟩,⟨(R u49 Z2532 49),(R (R Z7781 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3491⟩,⟨⟨(R u84 Z1019 84),Z5438,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1970 102),Z6985,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R Z2757 u38 38),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4356,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,Z5845,Z1307,Z1307⟩,⟨Z2178,(R Z7323 u16 16),Z2178,Z2178⟩,Z2983⟩,⟨⟨(R Z294 u78 78),(R Z4759 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z6314,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2361 109),Z7583,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u76 (R Z612 u75 75) 76),(R Z5099 u78 78),(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R Z1756 u38 38),(R Z6766 u16 16),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2604 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3561⟩,⟨⟨(R u93 Z1076 93),Z5496,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1990 102),(R (R Z7026 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2787,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4563,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1323,Z5867,Z1323,Z1323⟩,⟨(R u107 Z2228 107),(R Z7366 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u24 Z365 24),Z4812,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1531,(R (R Z6398 u64 64) u128 128),Z1531,Z1531⟩,⟨(R u49 Z2490 49),Z7628,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 (R u76 Z808 76) 79),(R Z5153 u78 78),(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u107 Z1828 107),(R (R Z6855 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2654 u20 20),Z3637⟩,⟨⟨(R u24 Z1109 24),Z5616,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2035,(R (R Z7136 u64 64) u128 128),Z2035,Z2035⟩,Z2834,Z3991⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4612,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1348,Z6042,Z1348,Z1348⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7434,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z405 u88 88),Z4867,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1554 93),Z6582,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2514 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3357⟩,⟨⟨(R Z904 u20 20),(R Z5179 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1880,Z6936,Z1880,Z1880⟩,(R u49 Z2682 49),Z3761⟩,⟨⟨(R Z1144 u88 88),Z5754,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2067,(R (R Z7214 u64 64) u128 128),Z2067,Z2067⟩,(R u24 Z2859 24),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4130 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z5759,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u102 Z2077 102),Z7238,(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z194,Z4668,Z194,Z194⟩,⟨Z1353,Z6094,Z1353,Z1353⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7444,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z4875,(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨(R u27 Z1579 27),(R (R Z6598 u64 64) u128 128),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2519 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3376⟩,⟨⟨(R u84 Z922 84),(R Z5184 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1888,Z6942,Z1888,Z1888⟩,(R u113 Z2712 113),Z3767⟩⟩,⟨⟨⟨Z35,(R Z4184 u78 78),Z35,Z35⟩,⟨(R u24 Z1216 24),Z5782,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2100,(R (R Z7292 u64 64) u128 128),Z2100,Z2100⟩,Z2959⟩,⟨⟨(R Z270 u38 38),Z4720,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1413,Z6198,Z1413,Z1413⟩,⟨Z2329,Z7497,Z2329,Z2329⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4900,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R Z1673 u88 88) u128 128),Z6702,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3521⟩,⟨⟨(R u84 Z1030 84),Z5467,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u102 Z1979 102),(R (R Z7000 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R u102 Z2770 102),Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4430,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1312,Z5851,Z1312,Z1312⟩,⟨Z2203,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2203,Z2203⟩,Z2988⟩,⟨⟨(R u79 Z331 79),(R Z4765 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u93 Z1501 93),Z6338,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2435,Z7601,Z2435,Z2435⟩,Z3203⟩,⟨⟨Z688,(R Z5120 u78 78),Z688,Z688⟩,⟨Z1772,Z6807,Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z7843,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3603⟩,⟨⟨(R u24 Z1096 24),Z5503,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u102 Z1995 102),(R (R Z7036 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u23 Z2802 23),Z3878⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4572,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1334,Z5872,Z1334,Z1334⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,(R u107 Z3028 107)⟩,⟨⟨Z380,Z4834,Z380,Z380⟩,⟨Z1536,(R (R Z6530 u64 64) u128 128),Z1536,Z1536⟩,⟨(R u49 Z2500 49),Z7695,(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u76 Z820 76),(R Z5160 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1850,Z6895,Z1850,Z1850⟩,(R u84 Z2664 84),Z3684⟩,⟨⟨Z1126,Z5642,Z1126,Z1126⟩,⟨(R Z2046 u111 111),(R Z7178 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2839 u87 87),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4152 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),Z5770,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z2081,Z7255,Z2081,Z2081⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u65 Z226 65),Z4692,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1357,Z6114,Z1357,Z1357⟩,⟨(R u45 Z2301 45),Z7454,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z478,Z4888,Z478,Z478⟩,⟨(R u93 Z1602 93),Z6630,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2525 49),Z7756,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3417⟩,⟨⟨Z927,(R Z5188 u78 78),Z927,Z927⟩,⟨(R u45 Z1905 45),Z6960,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2719 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4330,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z5786,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2968⟩,⟨⟨Z276,Z4724,Z276,Z276⟩,⟨Z1426,Z6226,Z1426,Z1426⟩,⟨(R u45 Z2335 45),(R (R Z7538 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z605 76),(R Z5089 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6714,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5471,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u102 Z1983 102),Z7004,(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R u102 Z2774 102),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4444,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,Z5857,Z1316,Z1316⟩,⟨(R u43 Z2212 43),(R Z7353 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2993⟩,⟨⟨(R u79 Z344 79),Z4803,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u93 (R Z1513 u77 77) 93),Z6362,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7613,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z695 u16 16),(R Z5124 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1784,Z6814,Z1784,Z1784⟩,⟨Z2636,(R (R Z7850 u64 64) u128 128),Z2636,Z2636⟩,Z3616⟩,⟨⟨Z1101,Z5608,Z1101,Z1101⟩,⟨Z2018,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2018,Z2018⟩,Z2815,Z3883⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4580,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1341,Z6006,Z1341,Z1341⟩,⟨(R u43 Z2245 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z386,Z4859,Z386,Z386⟩,⟨(R Z1540 u29 29),Z6554,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u113 Z2507 113),Z7712,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5164 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,Z6912,Z1859,Z1859⟩,(R u84 Z2670 84),Z3713⟩,⟨⟨Z1130,Z5646,Z1130,Z1130⟩,⟨Z2054,Z7189,Z2054,Z2054⟩,(R u24 Z2844 24),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4168 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),Z5774,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u102 Z2086 102),(R (R Z7271 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z239 65),Z4700,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1363 27),Z6138,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 Z2312 45),Z7459,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u76 Z489 76),Z4892,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u24 Z1630 24),(R (R Z6670 u64 64) u128 128),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2529 49),(R (R Z7767 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3454⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5192 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 Z1930 109),Z6967,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2734,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4350,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1290,Z5815,Z1290,Z1290⟩,⟨Z2175,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2175,Z2175⟩,Z2976⟩,⟨⟨(R u102 Z286 102),(R Z4753 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u76 Z1455 76),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7565 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u76 Z609 76),(R Z5096 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1746,Z6751,Z1746,Z1746⟩,⟨(R u49 Z2579 49),Z7833,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3557⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z5492,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u102 Z1987 102),Z7012,(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R u102 Z2779 102),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4556,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1320,Z5861,Z1320,Z1320⟩,⟨(R u43 Z2224 43),(R Z7363 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2997⟩,⟨⟨(R u24 Z356 24),Z4809,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z6386,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R Z7622 u64 64) u128 128),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,Z3211⟩,⟨⟨(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),(R Z5150 u78 78),(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111)⟩,⟨(R u107 Z1818 107),Z6835,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2651 u20 20),Z3632⟩,⟨⟨(R u24 Z1106 24),Z5613,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2025,Z7123,Z2025,Z2025⟩,Z2821,Z3970⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4586,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1345,Z6022,Z1345,Z1345⟩,⟨(R u107 Z2269 107),Z7414,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z394,Z4864,Z394,Z394⟩,⟨(R u93 Z1549 93),Z6570,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2511 113),Z7723,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R Z6928 u16 16),Z1875,Z1875⟩,(R u84 Z2674 84),Z3758⟩,⟨⟨Z1140,Z5650,Z1140,Z1140⟩,⟨Z2058,Z7198,Z2058,Z2058⟩,Z2852,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4176 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z5778,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u102 Z2090 102),Z7283,(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2942⟩,⟨⟨Z258,Z4712,Z258,Z258⟩,⟨(R u27 Z1382 27),(R (R Z6166 u64 64) u128 128),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2322 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u76 Z501 76),Z4896,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1654,(R (R Z6686 u64 64) u128 128),Z1654,Z1654⟩,⟨(R u113 Z2549 113),Z7782,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3493⟩,⟨⟨(R u84 Z1023 84),Z5441,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u102 Z1972 102),Z6987,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z2760 u38 38),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4360,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1308,Z5846,Z1308,Z1308⟩,⟨Z2195,(R Z7325 u16 16),Z2195,Z2195⟩,Z2984⟩,⟨⟨Z300,(R Z4761 u78 78),Z300,Z300⟩,⟨(R u93 Z1493 93),Z6318,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7584,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3189⟩,⟨⟨(R u76 (R Z613 u75 75) 76),(R Z5100 u78 78),(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u102 Z1768 102),(R Z6777 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2605 113),Z7837,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩,⟨⟨(R u93 Z1077 93),Z5499,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1991 102),(R (R Z7030 u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,Z2795,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1324,Z5868,Z1324,Z1324⟩,⟨(R u107 Z2229 107),(R Z7368 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z366,Z4828,Z366,Z366⟩,⟨Z1532,(R (R Z6446 u64 64) u128 128),Z1532,Z1532⟩,⟨(R u49 Z2491 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u79 (R u76 Z809 76) 79),(R Z5154 u78 78),(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨Z1833,(R (R Z6868 u64 64) u128 128),Z1833,Z1833⟩,Z2659,Z3639⟩,⟨⟨(R u24 Z1110 24),Z5632,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2038,(R (R Z7144 u64 64) u128 128),Z2038,Z2038⟩,(R Z2835 u87 87),Z3997⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4620,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1349,Z6046,Z1349,Z1349⟩,⟨(R u107 Z2273 107),Z7435,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u1 Z411 1),Z4870,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1563,Z6586,Z1563,Z1563⟩,⟨(R u113 Z2515 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩,⟨⟨(R Z906 u20 20),(R Z5180 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1884,Z6937,Z1884,Z1884⟩,(R u49 Z2686 49),Z3762⟩,⟨⟨(R Z1145 u88 88),Z5755,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2068,Z7220,Z2068,Z2068⟩,(R Z2861 u64 64),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4132 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z5760,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u102 Z2078 102),Z7239,(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u1 Z195 1),Z4672,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1354,(R (R Z6098 u64 64) u128 128),Z1354,Z1354⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7449,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R Z3100 u128 128)⟩,⟨⟨Z459,Z4883,Z459,Z459⟩,⟨(R u23 Z1581 23),(R (R Z6599 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2521 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3378⟩,⟨⟨(R u84 Z923 84),(R Z5185 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1889,(R (R Z6945 u64 64) u128 128),Z1889,Z1889⟩,(R u113 Z2713 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4186 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1217 24),Z5783,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2962⟩,⟨⟨(R Z271 u38 38),Z4721,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u27 Z1414 27),Z6202,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2330 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 Z602 76),Z4901,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1678,(R (R Z6706 u64 64) u128 128),Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R (R Z7796 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3522⟩,⟨⟨(R u84 Z1031 84),Z5468,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u102 Z1980 102),Z7001,(R u102 Z1980 102),(R u102 Z1980 102)⟩,Z2771,Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4432,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1313,Z5853,Z1313,Z1313⟩,⟨Z2204,(R Z7347 u16 16),Z2204,Z2204⟩,Z2989⟩,⟨⟨Z333,(R Z4766 u78 78),Z333,Z333⟩,⟨(R u93 Z1503 93),Z6342,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R Z2456 u64 64),(R (R Z7604 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3204⟩,⟨⟨(R Z692 u16 16),(R Z5121 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u102 Z1774 102),Z6811,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2617 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩,⟨⟨(R u24 Z1097 24),Z5506,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1996,(R (R Z7052 u64 64) u128 128),Z1996,Z1996⟩,Z2804,Z3880⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4574,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1335,Z5974,Z1335,Z1335⟩,⟨Z2242,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2242,Z2242⟩,(R u107 Z3031 107)⟩,⟨⟨Z381,Z4835,Z381,Z381⟩,⟨Z1537,Z6534,Z1537,Z1537⟩,⟨(R u49 Z2502 49),(R (R Z7696 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u76 Z821 76),(R Z5161 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1853,(R (R Z6900 u64 64) u128 128),Z1853,Z1853⟩,Z2665,Z3694⟩,⟨⟨Z1127,Z5643,Z1127,Z1127⟩,⟨(R Z2047 u111 111),(R Z7179 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2840,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4156 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z5771,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2082,(R (R Z7256 u64 64) u128 128),Z2082,Z2082⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z227 65),Z4694,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,Z6126,Z1358,Z1358⟩,⟨(R u45 Z2309 45),Z7455,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z480 u12 12),Z4889,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 (R u79 Z1614 79) 93),(R (R Z6650 u64 64) u128 128),(R u93 (R u79 Z1614 79) 93),(R u93 (R u79 Z1614 79) 93)⟩,⟨(R u49 Z2526 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3418⟩,⟨⟨Z934,(R Z5189 u78 78),Z934,Z934⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6961,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2720 113),Z3795⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4331,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1279 u29 29),Z5787,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2970⟩,⟨⟨(R u102 Z277 102),Z4726,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u84 Z1450 84),(R (R Z6230 u64 64) u128 128),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2336 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3158⟩,⟨⟨(R u76 Z606 76),(R Z5092 u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6720,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3548⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5472,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u102 Z1984 102),Z7005,(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2775,Z3858⟩⟩,⟨⟨⟨Z87,Z4458,Z87,Z87⟩,⟨Z1317,Z5858,Z1317,Z1317⟩,⟨(R u43 Z2213 43),(R Z7356 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2994⟩,⟨⟨(R Z349 u87 87),Z4806,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z6366,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7614,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z697 u16 16),(R Z5125 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z6817 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,(R (R Z7851 u64 64) u128 128),Z2645,Z2645⟩,Z3618⟩,⟨⟨Z1102,Z5610,Z1102,Z1102⟩,⟨Z2020,(R (R Z7081 u64 64) u128 128),Z2020,Z2020⟩,Z2816,Z3884⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4582,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1342,Z6010,Z1342,Z1342⟩,⟨(R u43 Z2247 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3047 u91 91)⟩,⟨⟨Z388,Z4861,Z388,Z388⟩,⟨(R Z1541 u29 29),Z6558,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u113 Z2508 113),Z7713,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5172 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,Z6913,Z1862,Z1862⟩,Z2671,Z3716⟩,⟨⟨Z1131,Z5647,Z1131,Z1131⟩,⟨Z2055,Z7191,Z2055,Z2055⟩,Z2846,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4170 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z5775,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u102 Z2087 102),Z7274,(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z244 u77 77),Z4704,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u27 Z1365 27),Z6154,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2314 109),(R (R Z7460 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z495,Z4893,Z495,Z495⟩,⟨(R u24 Z1636 24),Z6674,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2530 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩,⟨⟨(R u84 Z1017 84),Z5433,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 Z1931 109),Z6969,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2749,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4351,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1299 93),Z5839,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,(R Z7321 u16 16),Z2176,Z2176⟩,Z2978⟩,⟨⟨(R u102 Z289 102),(R Z4755 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6294,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2358 109),(R (R Z7566 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z610 76),(R Z5097 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1754 u38 38),Z6760,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2602 113),Z7834,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3559⟩,⟨⟨Z1042,Z5494,Z1042,Z1042⟩,⟨(R u102 Z1988 102),(R (R Z7015 u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u102 Z2780 102),Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4561,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,Z5865,Z1321,Z1321⟩,⟨(R u43 Z2225 43),(R Z7364 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2998⟩,⟨⟨(R u24 Z359 24),Z4810,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1519,Z6390,Z1519,Z1519⟩,⟨(R (R Z2485 u111 111) u128 128),Z7623,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),(R Z5151 u78 78),(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨(R u107 Z1819 107),Z6836,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2652 u20 20),Z3633⟩,⟨⟨(R u24 Z1107 24),Z5614,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2029,Z7124,Z2029,Z2029⟩,Z2827,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4587,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1346,(R (R Z6026 u64 64) u128 128),Z1346,Z1346⟩,⟨(R u107 Z2270 107),Z7419,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z402 u88 88),Z4865,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1550 93),Z6574,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2512 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5176 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1876,Z1876⟩,Z2675,Z3759⟩,⟨⟨(R Z1142 u88 88),Z5651,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2059,Z7200,Z2059,Z2059⟩,(R u24 Z2853 24),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4178 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z5779,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u102 Z2091 102),(R (R Z7286 u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,Z2946⟩,⟨⟨Z261,Z4714,Z261,Z261⟩,⟨(R u27 Z1383 27),Z6174,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2323 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z505,Z4897,Z505,Z505⟩,⟨Z1657,Z6690,Z1657,Z1657⟩,⟨(R u113 Z2550 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨(R u84 Z1024 84),Z5442,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u102 Z1973 102),Z6988,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2762,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4362,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1309,Z5847,Z1309,Z1309⟩,⟨Z2200,(R Z7327 u16 16),Z2200,Z2200⟩,Z2985⟩,⟨⟨(R u23 Z310 23),(R Z4762 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u93 Z1494 93),Z6326,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7587 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3191⟩,⟨⟨(R u76 (R Z614 u75 75) 76),(R Z5101 u78 78),(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R u102 Z1769 102),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2612 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3598⟩,⟨⟨(R u93 Z1088 93),Z5500,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1992 102),Z7032,(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R u23 Z2796 23),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1325,Z5869,Z1325,Z1325⟩,⟨(R u107 Z2232 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u24 Z369 24),Z4829,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1533,Z6498,Z1533,Z1533⟩,⟨(R u49 Z2492 49),(R (R Z7631 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3255⟩,⟨⟨(R u79 (R u76 Z810 76) 79),(R Z5155 u78 78),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨Z1837,(R (R Z6873 u64 64) u128 128),Z1837,Z1837⟩,Z2660,Z3641⟩,⟨⟨(R u24 Z1111 24),Z5635,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2041,(R (R Z7162 u64 64) u128 128),Z2041,Z2041⟩,(R Z2836 u87 87),Z3999⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4652,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1350,Z6066,Z1350,Z1350⟩,⟨(R u107 Z2274 107),Z7440,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3080⟩,⟨⟨(R u1 Z414 1),Z4872,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1571 u78 78),Z6590,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2516 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3372⟩,⟨⟨Z908,(R Z5181 u78 78),Z908,Z908⟩,⟨Z1885,Z6939,Z1885,Z1885⟩,(R u49 Z2687 49),Z3763⟩,⟨⟨Z1146,Z5756,Z1146,Z1146⟩,⟨Z2069,Z7222,Z2069,Z2069⟩,Z2867,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4138 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z5768,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u102 Z2079 102),(R (R Z7247 u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u1 Z200 1),Z4676,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,Z6102,Z1355,Z1355⟩,⟨(R u45 Z2299 45),Z7451,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z466,Z4886,Z466,Z466⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6618,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2523 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3380⟩,⟨⟨(R u84 Z924 84),(R Z5186 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1890,Z6946,Z1890,Z1890⟩,(R u113 Z2714 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4188 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1221 24),Z5784,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7298 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2963⟩,⟨⟨(R Z272 u38 38),Z4722,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1417 27),Z6218,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2332 45),(R (R Z7521 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z603 76),Z4902,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6710 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3524⟩,⟨⟨(R u84 Z1035 84),Z5469,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u102 Z1981 102),Z7002,(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u102 Z2772 102),Z3842⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4441,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1314,Z5854,Z1314,Z1314⟩,⟨Z2205,(R Z7351 u16 16),Z2205,Z2205⟩,Z2990⟩,⟨⟨(R u79 Z335 79),(R Z4767 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u93 Z1507 93),(R (R Z6346 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R Z2457 u16 16),(R (R Z7611 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z5122 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u102 Z1775 102),Z6812,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2626,(R (R Z7847 u64 64) u128 128),Z2626,Z2626⟩,Z3614⟩,⟨⟨(R u24 Z1098 24),Z5507,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2006,(R Z7055 u16 16),Z2006,Z2006⟩,(R u23 Z2805 23),Z3881⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4576,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1338,Z5990,Z1338,Z1338⟩,⟨(R u43 Z2243 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z383,Z4836,Z383,Z383⟩,⟨Z1538,Z6538,Z1538,Z1538⟩,⟨(R u49 Z2505 49),Z7703,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u76 Z822 76),(R Z5162 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1856,Z6904,Z1856,Z1856⟩,(R u84 Z2667 84),Z3708⟩,⟨⟨Z1128,Z5644,Z1128,Z1128⟩,⟨(R Z2048 u111 111),(R Z7186 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2841,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4164 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z5772,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2083,Z7263,Z2083,Z2083⟩,Z2916⟩,⟨⟨(R u65 Z232 65),Z4696,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,Z6130,Z1359,Z1359⟩,⟨(R u45 Z2310 45),Z7456,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3105⟩,⟨⟨(R Z483 u12 12),Z4890,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1625,Z6654,Z1625,Z1625⟩,⟨(R u49 Z2527 49),Z7763,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3420⟩,⟨⟨Z936,(R Z5190 u78 78),Z936,Z936⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6962,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u113 Z2725 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4332,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),Z5788,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7307 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2973⟩,⟨⟨(R u102 Z283 102),Z4728,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z6258 u16 16),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u45 Z2339 45),(R (R Z7556 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3176⟩,⟨⟨(R u76 Z607 76),(R Z5093 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1731,(R (R Z6730 u64 64) u128 128),Z1731,Z1731⟩,⟨Z2575,(R (R Z7829 u64 64) u128 128),Z2575,Z2575⟩,Z3550⟩,⟨⟨(R u84 Z1039 84),Z5478,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u102 Z1985 102),Z7006,(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u102 Z2776 102),Z3859⟩⟩,⟨⟨⟨Z88,Z4468,Z88,Z88⟩,⟨Z1318,Z5859,Z1318,Z1318⟩,⟨(R u43 Z2214 43),(R Z7360 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2995⟩,⟨⟨Z353,Z4807,Z353,Z353⟩,⟨(R u93 (R Z1516 u77 77) 93),Z6370,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7617 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3209⟩,⟨⟨(R u79 Z758 79),(R Z5126 u78 78),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u43 Z1801 43),Z6832,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2649,(R (R Z7852 u64 64) u128 128),Z2649,Z2649⟩,Z3619⟩,⟨⟨Z1104,Z5611,Z1104,Z1104⟩,⟨Z2021,(R (R Z7094 u64 64) u128 128),Z2021,Z2021⟩,Z2818,Z3885⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4584,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1343,Z6014,Z1343,Z1343⟩,⟨(R u43 Z2248 43),Z7412,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3052⟩,⟨⟨Z390,Z4862,Z390,Z390⟩,⟨(R Z1544 u29 29),Z6562,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u113 Z2509 113),Z7714,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,(R (R Z6916 u64 64) u128 128),Z1867,Z1867⟩,(R u84 Z2672 84),Z3733⟩,⟨⟨Z1138,Z5648,Z1138,Z1138⟩,⟨Z2056,Z7192,Z2056,Z2056⟩,(R u24 Z2847 24),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4172 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u23 Z1204 23) 24),Z5776,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u102 Z2088 102),Z7278,(R u102 Z2088 102),(R u102 Z2088 102)⟩,(R u113 Z2934 113)⟩,⟨⟨Z247,Z4706,Z247,Z247⟩,⟨(R u27 Z1372 27),Z6158,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u109 Z2315 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u76 Z499 76),Z4894,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6678,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z7775 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3489⟩,⟨⟨(R u84 Z1018 84),Z5437,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1936 109),(R (R Z6970 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2756,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1304 u91 91),Z5842,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2177,(R Z7322 u16 16),Z2177,Z2177⟩,Z2979⟩,⟨⟨(R u102 Z292 102),(R Z4758 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1457 84),Z6310,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7581,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z611 76),(R Z5098 u78 78),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1755,(R (R Z6763 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z7835,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3560⟩,⟨⟨(R Z1067 u29 29),Z5495,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z1989 102),(R (R Z7021 u64 64) u128 128),(R u102 Z1989 102),(R u102 Z1989 102)⟩,Z2782,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4562,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,Z5866,Z1322,Z1322⟩,⟨(R u107 Z2226 107),(R Z7365 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2999⟩,⟨⟨(R u24 Z363 24),Z4811,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1530,Z6394,Z1530,Z1530⟩,⟨(R (R Z2486 u111 111) u128 128),(R (R Z7626 u64 64) u128 128),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),(R Z5152 u78 78),(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111)⟩,⟨(R u107 Z1827 107),(R (R Z6847 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2653 u20 20),Z3635⟩,⟨⟨(R u24 Z1108 24),Z5615,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2032,(R (R Z7127 u64 64) u128 128),Z2032,Z2032⟩,Z2830,Z3989⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4588,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1347,(R Z6038 u16 16),Z1347,Z1347⟩,⟨(R u107 Z2271 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z404 u88 88),Z4866,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1552 93),Z6578,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2513 113),Z7727,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3353⟩,⟨⟨Z883,(R Z5177 u78 78),Z883,Z883⟩,⟨Z1879,Z6933,Z1879,Z1879⟩,Z2681,Z3760⟩,⟨⟨(R Z1143 u88 88),Z5652,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2066,(R (R Z7201 u64 64) u128 128),Z2066,Z2066⟩,(R u24 Z2856 24),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4180 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z5780,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨Z2094,(R (R Z7289 u64 64) u128 128),Z2094,Z2094⟩,Z2952⟩,⟨⟨Z268,Z4716,Z268,Z268⟩,⟨(R u27 Z1385 27),Z6178,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2325 109),(R (R Z7487 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z510 u78 78),Z4898,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1663,Z6694,Z1663,Z1663⟩,⟨(R u113 Z2551 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩,⟨⟨(R u84 Z1025 84),Z5464,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u102 Z1975 102),(R (R Z6991 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u102 Z2763 102),Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4364,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1310,Z5848,Z1310,Z1310⟩,⟨Z2201,(R Z7328 u16 16),Z2201,Z2201⟩,Z2986⟩,⟨⟨(R u79 Z328 79),(R Z4763 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u93 Z1497 93),Z6330,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7593,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3193⟩,⟨⟨(R u76 (R Z615 u75 75) 76),(R Z5117 u78 78),(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R u102 Z1770 102),(R (R Z6792 u64 64) u128 128),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2613 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3601⟩,⟨⟨(R Z1091 u87 87),Z5501,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1993 102),(R (R Z7033 u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R u23 Z2797 23),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4568,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1326,Z5870,Z1326,Z1326⟩,⟨(R u107 Z2233 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u24 Z372 24),Z4832,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1534,Z6502,Z1534,Z1534⟩,⟨(R u49 Z2495 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u79 Z811 79),(R Z5156 u78 78),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1840,(R (R Z6880 u64 64) u128 128),Z1840,Z1840⟩,(R u84 Z2661 84),Z3654⟩,⟨⟨Z1112,Z5638,Z1112,Z1112⟩,⟨(R Z2043 u111 111),(R (R Z7172 u64 64) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2837 u87 87),Z4000⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4656,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1351,Z6070,Z1351,Z1351⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7442,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3092⟩,⟨⟨(R u1 Z420 1),Z4873,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1572,Z6594,Z1572,Z1572⟩,⟨(R u113 Z2517 113),Z7733,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3373⟩,⟨⟨(R u84 Z920 84),(R Z5182 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1886,Z6940,Z1886,Z1886⟩,(R u49 Z2688 49),Z3764⟩,⟨⟨(R Z1147 u88 88),Z5757,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2072 u38 38),Z7223,(R Z2072 u38 38),(R Z2072 u38 38)⟩,Z2869,Z4046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26178 ok26178)
