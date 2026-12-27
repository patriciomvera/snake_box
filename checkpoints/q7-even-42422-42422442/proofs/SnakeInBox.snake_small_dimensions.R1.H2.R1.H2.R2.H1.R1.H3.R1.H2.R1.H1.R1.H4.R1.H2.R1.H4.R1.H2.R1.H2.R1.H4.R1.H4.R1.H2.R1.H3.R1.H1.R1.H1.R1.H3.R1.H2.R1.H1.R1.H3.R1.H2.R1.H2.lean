import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s27243 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 128654404575394) (lf 9150395803058917769260) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306960629901) (lf 855777391849898026) (lf 130306960629901) (lf 130306960629901)) (lf 15906726059)) (node (node (lf 900812294115631236) (lf 878301992559493136) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 35737416605737) (lf 882793497022201864) (lf 35737416605737) (lf 35737416605737)) (node (lf 8855446076609906966728) (lf 114361960628286) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856913489)) (node (node (lf 88520417992841) (lf 1135014321366990912) (lf 88520417992841) (lf 88520417992841)) (node (lf 450613) (lf 104463000387596) (lf 450613) (lf 450613)) (lf 104576584825608356753915930) (lf 16712130803)) (node (node (lf 1368227) (lf 116560312827956) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 11409817642) (lf 125908377215173) (lf 125908377215173)) (lf 7852564549) (lf 3178761))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 9371846814931498893376) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 129753781469226) (lf 131405532684431) (lf 131405532684431)) (lf 110016382146554406048989228)) (node (node (lf 9887652990688889487364) (lf 12886237248) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133602945163411) (lf 1044909887320358920) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002018649834406084) (lf 129757942218856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1085498367919587536)) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414197357364789290) (lf 114358739402766) (lf 1414197357364789290) (lf 1414197357364789290)) (lf 8389369941) (lf 136905708339416)) (node (node (lf 8412526040113757855906) (lf 109964048269376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893165191) (lf 15570567272) (lf 13893165191) (lf 13893165191)) (lf 6912794663) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 3288686631) (lf 14161117196) (lf 3288686631) (lf 3288686631)) (node (lf 62127843434513) (lf 1062957271447273520) (lf 62127843434513) (lf 62127843434513)) (lf 130307497500845)) (node (node (lf 918828891447050372) (lf 16107044899) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 738678309214519308) (lf 64324987297813) (lf 64324987297813)) (lf 1728711) (lf 66528305913909)) (node (node (lf 1237127) (lf 8855337954478412857360) (lf 1237127) (lf 1237127)) (node (lf 516151) (lf 93468420816916) (lf 516151) (lf 516151)) (lf 1585320401457315920) (lf 1711436586065756252)) (node (node (lf 2751782949) (lf 139651399532616) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035269) (lf 855774093315014692) (lf 128107132035269) (lf 128107132035269)) (lf 108807751488355205487820840) (lf 3424567))) (node (node (node (lf 4899020805) (lf 3441021) (lf 4899020805) (lf 4899020805)) (node (lf 7449403407) (lf 14161576004) (lf 7449403407) (lf 7449403407)) (node (lf 123709085573321) (lf 7231979458684443410482) (lf 123709085573321) (lf 123709085573321)) (lf 132507192090831)) (node (node (lf 9346855575561) (lf 918841537910636588) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 7010528436916257636364) (lf 1499191) (lf 1499191)) (lf 729161) (lf 139104664461525)) (node (node (lf 12819062927) (lf 100067101294636) (lf 12819062927) (lf 12819062927)) (node (lf 106115624304800) (lf 765702107344224292) (lf 106115624304800) (lf 106115624304800)) (lf 1990887) (lf 14093884496544902529118)) (node (node (lf 7046832169) (lf 136353669906516) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 9002866882067200196644) (lf 13758980235) (lf 13758980235)) (lf 136905372803241) (lf 3375433)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 9150666019036560490540) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 11408900138) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846250155)) (node (node (lf 1812062219) (lf 1008913528579162128) (lf 1812062219) (lf 1812062219)) (node (lf 62126769446957) (lf 8560027915313891016712) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609772716176) (lf 134153170223166) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129722695729)) (node (node (lf 114908697043081) (lf 1135019269370642508) (lf 114908697043081) (lf 114908697043081)) (node (lf 450601) (lf 129751768203276) (lf 450601) (lf 450601)) (lf 1810587) (lf 17114783987)) (node (node (lf 88253503491431971867082756) (lf 138550545711156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 1310768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443580645) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884139) (lf 9150666030031676768320) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071971074416623758) (lf 1098976173398310960) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507057873069)) (node (node (lf 9887797121270329483268) (lf 13423370312) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1089970077883973778) (lf 8707718961494147710984) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 9003002017000365523092) (lf 132507124957392)) (node (node (lf 5704687637) (lf 116557896908816) (lf 5704687637) (lf 5704687637)) (node (lf 139101174472885) (lf 1098966279941685268) (lf 139101174472885) (lf 139101174472885)) (lf 16980386013) (lf 1024123)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 747687701318516772) (lf 57729796874309) (lf 57729796874309)) (lf 15638257831) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 4228259879) (lf 950363985986175012) (lf 4228259879) (lf 4228259879)) (node (lf 62128917192781) (lf 1071971067906097200) (lf 62128917192781) (lf 62128917192781)) (lf 8855504637150434525356)) (node (node (lf 1140973575) (lf 16643981347) (lf 1140973575) (lf 1140973575)) (node (lf 99517816152213) (lf 10738565132) (lf 99517816152213) (lf 99517816152213)) (lf 1630359) (lf 139104933028083)) (node (node (lf 188425) (lf 100066832859176) (lf 188425) (lf 188425)) (node (lf 12953575607) (lf 846774596413046804) (lf 12953575607) (lf 12953575607)) (lf 123709823844512) (lf 139105067245757)) (node (node (lf 26940786663433) (lf 131955086458956) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 1062939679261065252) (lf 128107668971721) (lf 128107668971721)) (lf 136905372803303) (lf 3375425))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567661961230) (lf 6124958618387998687240) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 123709085573265) (lf 104465550524466) (lf 123709085573265) (lf 123709085573265)) (lf 140203773485263)) (node (node (lf 44533509398543) (lf 819754099167117364) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730988573316399126) (lf 801717702841729036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16711885013) (lf 9298276040563618513108)) (node (node (lf 104464343318670) (lf 113261241024556) (lf 104464343318670) (lf 104464343318670)) (node (lf 565315) (lf 765703206855852070) (lf 565315) (lf 565315)) (lf 1925315) (lf 115457101795695841518534718)) (node (node (lf 128104447402149) (lf 136354475212896) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 134151425392676) (lf 59928820162629) (lf 59928820162629)) (lf 9150666052579048063144) (lf 3490121)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 9150449850652492824628) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 855787294702420010) (lf 61028331806735) (lf 61028331806735)) (lf 68727060930667)) (node (node (lf 11476770955) (lf 13087604776) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 7010510420318724866056) (lf 62126769446929) (lf 62126769446929)) (node (lf 1990867) (lf 129755526299716) (lf 1990867) (lf 1990867)) (lf 111225344864161882050265136)) (node (node (lf 936828446616682632) (lf 1144030866671910996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8120705077) (lf 10738581518) (lf 8120705077) (lf 8120705077)) (lf 1663131) (lf 16577781943)) (node (node (lf 99517413531813) (lf 112162400469046) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 129754989854828) (lf 1630279) (lf 1630279)) (lf 15906676933) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 9372062987713613070400) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 1540144) (lf 53331750412365) (lf 53331750412365)) (lf 139104396091621)) (node (node (lf 95117487743109) (lf 14227767331) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187605) (lf 127552476479496) (lf 3557187605) (lf 3557187605)) (lf 974919) (lf 16443662515)) (node (node (lf 116558232961156) (lf 138548129792016) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550132) (lf 846766899831537684) (lf 138551351550132) (lf 138551351550132)) (lf 794719) (lf 16980599019)) (node (node (lf 127005875314855) (lf 139650862661696) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877828) (lf 6567806592340562624548) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577781927) (lf 3391789))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 7449600049) (lf 116011227922480) (lf 7449600049) (lf 7449600049)) (node (lf 53331750363153) (lf 15570108464) (lf 53331750363153) (lf 53331750363153)) (lf 1957999)) (node (node (lf 113809185431691) (lf 16912769148) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702859460773) (lf 846766899294666764) (lf 134702859460773) (lf 134702859460773)) (lf 6510288981) (lf 139104664576181)) (node (node (lf 221203) (lf 113260972589096) (lf 221203) (lf 221203)) (node (lf 139650863194294) (lf 1098981673104474132) (lf 139650863194294) (lf 139650863194294)) (lf 876647) (lf 139104127525053)) (node (node (lf 57727112241161) (lf 116562057658446) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 7010564478907416199204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835915945) (lf 3522881))) (node (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 7010402333927667777544) (lf 3288702993) (lf 3288702993)) (node (lf 114912724066449) (lf 1062953978281427006) (lf 114912724066449) (lf 114912724066449)) (lf 1080995317913796814)) (node (node (lf 44533509398537) (lf 954870335466537012) (lf 44533509398537) (lf 44533509398537)) (node (lf 855784546461073558) (lf 1098955282677366796) (lf 855784546461073558) (lf 855784546461073558)) (lf 1117015867454554312) (lf 9298262528114529304756)) (node (node (lf 15100813457) (lf 136350985551916) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 801734202898137130) (lf 1613893) (lf 1613893)) (lf 1597603) (lf 140204243271870)) (node (node (lf 127554691580068) (lf 138554572243056) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947140) (lf 103365233475622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9150666052578913616040) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 9371900852629469298742) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 9002866885365735079978) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727060930605)) (node (node (lf 13624500363) (lf 13087703092) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 6567806576947399835656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 8781713142954398154832) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192107241)) (node (node (lf 3422724115) (lf 92368640737296) (lf 3422724115) (lf 3422724115)) (node (lf 991297) (lf 103363622862862) (lf 991297) (lf 991297)) (lf 6510321749) (lf 1121531563521933528)) (node (node (lf 125906229469349) (lf 131953610063926) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893181639) (lf 1062957274937262148) (lf 13893181639) (lf 13893181639)) (lf 15369543845) (lf 3440913))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 9150593983432754987092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434569) (lf 1062953972912341040) (lf 62127843434569) (lf 62127843434569)) (lf 139104396091565)) (node (node (lf 774698310208405636) (lf 15033172003) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412501) (lf 7010429357724455305228) (lf 64324987412501) (lf 64324987412501)) (lf 1777875) (lf 2007157)) (node (node (lf 1237015) (lf 9150359758868735950864) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 91269397528596) (lf 532543) (lf 532543)) (lf 12986944728738600517712) (lf 2072701)) (node (node (lf 8486322021408760414342) (lf 123158724870216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485861384) (lf 9002776810074652622884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528037642313) (lf 3244337))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 7449436199) (lf 1540179) (lf 7449436199) (lf 7449436199)) (node (lf 114912858317001) (lf 15972810800) (lf 114912858317001) (lf 114912858317001)) (lf 8523735147)) (node (node (lf 13892706443) (lf 878301994170105896) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319574692) (lf 90169349013516) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 6510288969) (lf 139104933028021)) (node (node (lf 10805797007) (lf 136350717116456) (lf 10805797007) (lf 10805797007)) (node (lf 106115691421857) (lf 104463537258516) (lf 106115691421857) (lf 106115691421857)) (lf 1990885) (lf 1139548160517701820)) (node (node (lf 2751766537) (lf 138552290541646) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 1062952877159186468) (lf 1663051) (lf 1663051)) (lf 136904835899593) (lf 3227973))) (node (node (node (lf 900799099506311300) (lf 10939924496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7583703081) (lf 81372987424776) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353737) (lf 15570796648) (lf 132506252353737) (lf 132506252353737)) (lf 1974385)) (node (node (lf 10035389090457605734408) (lf 954870335600754742) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1107989974220062870) (lf 1062952875548573708) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 680011) (lf 8121147447)) (node (node (lf 303139) (lf 105565196386356) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 936842191719497770) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047258149) (lf 3285391)) (node (node (lf 127554691563656) (lf 139654889193596) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306155323589) (lf 12617826342) (lf 130306155323589) (lf 130306155323589)) (lf 7315742763) (lf 3490127))))) (node (node (node (node (node (lf 90119) (lf 3473749) (lf 90119) (lf 90119)) (node (lf 1053936882281627786) (lf 9150485875051465343020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854109071898132676) (lf 1062942977795948586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846282987)) (node (node (lf 1138699) (lf 878307490117713936) (lf 1138699) (lf 1138699)) (node (lf 26941055115281) (lf 10738532360) (lf 26941055115281) (lf 26941055115281)) (node (lf 8265082710607389065360) (lf 9003074061943710777406) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129856913457)) (node (node (lf 114908697059465) (lf 918844288233209928) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120623157) (lf 107761535320076) (lf 8120623157) (lf 8120623157)) (lf 1810643) (lf 17114800375)) (node (node (lf 1400995) (lf 123157382692916) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 12617777200) (lf 125908377247941) (lf 125908377247941)) (lf 7852564517) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 9150512907644345892928) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656582) (lf 134151828045866) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 110016824868412175078228012)) (node (node (lf 9887797105876965343236) (lf 12885450816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 819754100241744018) (lf 1062924286098276360) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8117540287063797563540) (lf 130857722298476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507124990184)) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 1414197357364789274) (lf 765699907515662356) (lf 1414197357364789274) (lf 1414197357364789274)) (lf 8389369933) (lf 136905574121688)) (node (node (lf 8412490009117514285188) (lf 112163071557696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 15839002732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040927463) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 4228259883) (lf 14161182740) (lf 4228259883) (lf 4228259883)) (node (lf 53331750395977) (lf 13153894448) (lf 53331750395977) (lf 53331750395977)) (lf 139104127393965)) (node (node (lf 918828891648401540) (lf 16107462768) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996995749) (lf 765699906978791436) (lf 103915996995749) (lf 103915996995749)) (lf 2023635) (lf 68727329300565)) (node (node (lf 1499287) (lf 9371873810140984098832) (lf 1499287) (lf 1499287)) (node (lf 8523341879) (lf 855765297221992468) (lf 8523341879) (lf 8523341879)) (lf 123709622460577) (lf 1711436586065690716)) (node (node (lf 22542605918217) (lf 113263388508236) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 882795691481890852) (lf 114912455598217) (lf 114912455598217)) (lf 108807456308923179341512744) (lf 3359035))) (node (node (node (lf 2751602697) (lf 3473789) (lf 2751602697) (lf 2751602697)) (node (lf 7449600015) (lf 15839420524) (lf 7449600015) (lf 7449600015)) (node (lf 132505178595529) (lf 8560145031993947045938) (lf 132505178595529) (lf 132505178595529)) (lf 140203907735783)) (node (node (lf 26939175854093) (lf 1080958479508570156) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228309043) (lf 8707628891700623392780) (lf 4228309043) (lf 4228309043)) (lf 991321) (lf 139104664461493)) (node (node (lf 12819030159) (lf 105564659515436) (lf 12819030159) (lf 12819030159)) (node (lf 12953567392) (lf 90170691289124) (lf 12953567392) (lf 12953567392)) (lf 1892547) (lf 14093884496544902398014)) (node (node (lf 57727649128457) (lf 138552693194836) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 104464611000356) (lf 15772278987) (lf 15772278987)) (lf 132506789159081) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 7084369478396991160372) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 7010564482205951082538) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15772246187)) (node (node (lf 5033287691) (lf 1080971122617221136) (lf 5033287691) (lf 5033287691)) (node (lf 62125695672337) (lf 90169080578056) (lf 62125695672337) (lf 62125695672337)) (node (lf 696403) (lf 9002947964452679057476) (lf 696403) (lf 696403)) (lf 62129722499121)) (node (node (lf 114909770817677) (lf 1008922877850550356) (lf 114909770817677) (lf 114909770817677)) (node (lf 8120623145) (lf 134149814779916) (lf 8120623145) (lf 8120623145)) (lf 1728715) (lf 16577880247)) (node (node (lf 88255274414894044227608610) (lf 139650057355316) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412634141899923931268) (lf 1071954578587369522) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241477) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 9298239982621621616704) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071970524325265550) (lf 11945787440) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 139104127639757)) (node (node (lf 95117487743115) (lf 13691543628) (lf 95117487743115) (lf 95117487743115)) (node (lf 1089971177395601554) (lf 104462731952136) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 729159) (lf 132506990739664)) (node (node (lf 117110136283283) (lf 123154966773776) (lf 117110136283283) (lf 117110136283283)) (node (lf 139101174472877) (lf 10738630676) (lf 139101174472877) (lf 139101174472877)) (lf 14832804045) (lf 1040507)) (node (node (lf 3691323431) (lf 131954281152576) (lf 3691323431) (lf 3691323431)) (node (lf 44535120437257) (lf 8560036937906308562980) (lf 44535120437257) (lf 44535120437257)) (lf 16577847527) (lf 3326245))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 3288653839) (lf 1098994318561935396) (lf 3288653839) (lf 3288653839)) (node (lf 53331750395921) (lf 13959299120) (lf 53331750395921) (lf 53331750395921)) (lf 9298240007368015970476)) (node (node (lf 5301739535) (lf 16644333688) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573477) (lf 6272631652368769122316) (lf 134702322573477) (lf 134702322573477)) (lf 2023575) (lf 136905641320661)) (node (node (lf 172041) (lf 105564391079976) (lf 172041) (lf 172041)) (node (lf 140200686117047) (lf 7010564470111323176980) (lf 140200686117047) (lf 140200686117047)) (lf 123709823778976) (lf 139105067180221)) (node (node (lf 57727649128487) (lf 136353133035596) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 1098968476816900132) (lf 128107132035209) (lf 128107132035209)) (lf 132506789404873) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567661928462) (lf 6272532570977943535624) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 132505178595473) (lf 9003074055346641010738) (lf 132505178595473) (lf 132505178595473)) (lf 140203773452495)) (node (node (lf 26939175837705) (lf 878301994975412276) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642841255) (lf 103363488645132) (lf 105015642841255) (lf 105015642841255)) (lf 15101272265) (lf 9298276040563618513076)) (node (node (lf 104464343285902) (lf 116559775957036) (lf 104464343285902) (lf 104464343285902)) (node (lf 1614019) (lf 1071947981517602854) (lf 1614019) (lf 1614019)) (lf 1925283) (lf 140204511772910)) (node (node (lf 128104447402121) (lf 138553498501216) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 765703199339659302) (lf 44535388872717) (lf 44535388872717)) (lf 8855486620552901755048) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 9371900851529957670964) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 1062952877561839658) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68726792478797)) (node (node (lf 13624254603) (lf 11544059948) (lf 13624254603) (lf 13624254603)) (node (lf 91882494649641645356941328) (lf 7674593206973476683784) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728659) (lf 8707908152260916215888) (lf 1728659) (lf 1728659)) (lf 13577312605488510795824)) (node (node (lf 936836693155233932) (lf 1135039060579942512) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 434217) (lf 7231889366900686536718) (lf 434217) (lf 434217)) (lf 2056347) (lf 2039929)) (node (node (lf 95119098552453) (lf 113261912113206) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 1540256) (lf 5302198343) (lf 5302198343)) (lf 15906676901) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 7822347338732888768584) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 882809985133166640) (lf 62127843434573) (lf 62127843434573)) (lf 132507057823949)) (node (node (lf 112709673787525) (lf 14228414548) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852171315) (lf 134149546344456) (lf 7852171315) (lf 7852171315)) (lf 581655) (lf 16577880243)) (node (node (lf 116560313360530) (lf 139647641436176) (lf 116560313360530) (lf 116560313360530)) (node (lf 138551351550124) (lf 7010501419716539875348) (lf 138551351550124) (lf 138551351550124)) (lf 778319) (lf 17114816755)) (node (node (lf 819747502366670982) (lf 112163608428616) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135164195684672269221896) (lf 846770199440212004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15503777959) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 7449485327) (lf 134154579509296) (lf 7449485327) (lf 7449485327)) (node (lf 62127843385361) (lf 1071986461069115440) (lf 62127843385361) (lf 62127843385361)) (lf 69826572574799)) (node (node (lf 9731956871) (lf 16913031292) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460757) (lf 7010501415318493364236) (lf 134702859460757) (lf 134702859460757)) (lf 5973385289) (lf 134706483601589)) (node (node (lf 221195) (lf 116559507521576) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 12617678868) (lf 1581121) (lf 1581121)) (lf 106994141370981130044981282) (lf 1139548161054703836)) (node (node (lf 3288670245) (lf 123159127523406) (lf 3288670245) (lf 3288670245)) (node (lf 8560262138234951729288) (lf 8707664933691781955620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108608430249) (lf 3547567))) (node (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 7674485120582419595272) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353741) (lf 12752224318) (lf 132506252353741) (lf 132506252353741)) (lf 1144046262788374734)) (node (node (lf 10035389073414974177288) (lf 1116991674574110772) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1107989974220161190) (lf 9395634188) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 761931) (lf 9298276040562678857908)) (node (node (lf 15101075617) (lf 138550008840236) (lf 15101075617) (lf 15101075617)) (node (lf 46734412161093) (lf 103365502828586) (lf 46734412161093) (lf 46734412161093)) (lf 8929278100447367282850) (lf 1148555360443678910)) (node (node (lf 1044928033423917192) (lf 139654083887216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 855775192826642470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1925227) (lf 3408207)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 9298167919530025418806) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 104465013653546) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129722466349)) (node (node (lf 7453250302387237781643) (lf 12215148598) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 7010528434717234380808) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762089264516544363790356) (lf 130855843250256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192107217)) (node (node (lf 10403094675) (lf 94567664025616) (lf 10403094675) (lf 10403094675)) (node (lf 991273) (lf 9529851918) (lf 991273) (lf 991273)) (lf 6510321741) (lf 136905708437736)) (node (node (lf 99517413499013) (lf 136351656640566) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 1071964474192019524) (lf 15503794375) (lf 15503794375)) (lf 1892455) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 14161084424) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523123217) (lf 1071961172301299760) (lf 44535523123217) (lf 44535523123217)) (lf 132507057627309)) (node (node (lf 918813498284261508) (lf 15033720928) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557072917) (lf 7231790286609372577804) (lf 3557072917) (lf 3557072917)) (lf 1777863) (lf 68727329415253)) (node (node (lf 450583) (lf 9150449830861283524624) (lf 450583) (lf 450583)) (node (lf 8523358271) (lf 765693303735009300) (lf 8523358271) (lf 8523358271)) (lf 12986944728738600517712) (lf 68727732084845)) (node (node (lf 1035927981061849222) (lf 131954818023496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 93469494558756) (lf 128106595147973) (lf 128106595147973)) (lf 66528037642281) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 4228210703) (lf 1728700) (lf 4228210703) (lf 4228210703)) (node (lf 123709085573325) (lf 16375513136) (lf 123709085573325) (lf 123709085573325)) (lf 8523735143)) (node (node (lf 13892706439) (lf 878307491728326696) (lf 13892706439) (lf 13892706439)) (node (lf 1098981675319574676) (lf 765688905688498188) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 8120967257) (lf 136905641205973)) (node (node (lf 12819112091) (lf 138549740404776) (lf 12819112091) (lf 12819112091)) (node (lf 106115624304800) (lf 107762072190996) (lf 106115624304800) (lf 106115624304800)) (lf 1876163) (lf 9335178535360133824700)) (node (node (lf 7046766629) (lf 139651802185806) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1098981674178215972) (lf 5302231115) (lf 5302231115)) (lf 136904835899561) (lf 3260741))) (node (node (node (lf 7379454313395251101828) (lf 13087408144) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362477585) (lf 765699906710355976) (lf 4362477585) (lf 4362477585)) (node (lf 123709085524113) (lf 15839232108) (lf 123709085524113) (lf 123709085524113)) (lf 62129856946281)) (node (node (lf 79724190736521) (lf 900827140743299136) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 12617613324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1007691) (lf 8523800691)) (node (node (lf 319523) (lf 109963242962996) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1044928582776586282) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7852630117) (lf 3293443)) (node (node (lf 1400875) (lf 7084360464600666636328) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 104464745218086) (lf 114912724033677) (lf 114912724033677)) (lf 16040960235) (lf 3293521))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 9150512896649229615148) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8117504253868195217548) (lf 1071950177184907306) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040943819)) (node (node (lf 1006739467) (lf 900827137522073616) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672361) (lf 6125057697579801018376) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609906966672) (lf 129755123646526) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856716849)) (node (node (lf 114909770817679) (lf 954873085252239432) (lf 114909770817679) (lf 114909770817679)) (node (lf 532535) (lf 127552744914956) (lf 532535) (lf 532535)) (lf 1810635) (lf 16712130791)) (node (node (lf 1466531) (lf 131953475846196) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 127554087092272) (lf 117111747289221) (lf 117111747289221)) (lf 6778560549) (lf 3227913))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 9298086860234290741312) (lf 130303739125925) (lf 130303739125925)) (node (lf 936862535504150670) (lf 855781789896425520) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104396091627)) (node (node (lf 9887797121270329483274) (lf 13087801408) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1089971177462849698) (lf 9127198728) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 9003002018649834406036) (lf 134156257230956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1085498367919587536)) (node (node (lf 5704425491) (lf 112159850332176) (lf 5704425491) (lf 5704425491)) (node (lf 1414197357364723738) (lf 87970862727188) (lf 1414197357364723738) (lf 1414197357364723738)) (lf 15101305045) (lf 2056315)) (node (node (lf 8412526037914533249156) (lf 113262583201856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 15973220462) (lf 1646665) (lf 1646665)) (lf 16577798375) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 3288686607) (lf 1728672) (lf 3288686607) (lf 3288686607)) (node (lf 62127843418185) (lf 1044949469739221040) (lf 62127843418185) (lf 62127843418185)) (lf 9298240007368016167116)) (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (node (lf 103915996995733) (lf 87970325856268) (lf 103915996995733) (lf 103915996995733)) (lf 1728663) (lf 68727329169461)) (node (node (lf 12282159239) (lf 94569274638376) (lf 12282159239) (lf 12282159239)) (node (lf 1040447) (lf 1062930883168043028) (lf 1040447) (lf 1040447)) (lf 123709823844560) (lf 1711436585663037532)) (node (node (lf 57727112241189) (lf 116561923440716) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 936838887815643172) (lf 128107668906181) (lf 128107668906181)) (lf 108807751488355205487591464) (lf 3391803))) (node (node (node (lf 4899086345) (lf 3506557) (lf 4899086345) (lf 4899086345)) (node (lf 11142328850567661961254) (lf 5460866824533992112136) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912858284177) (lf 8707718984583891894322) (lf 114912858284177) (lf 114912858284177)) (lf 132507192058063)) (node (node (lf 44531361898509) (lf 1080971124496269356) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405351) (lf 9002776796880513089548) (lf 3691405351) (lf 3691405351)) (lf 15101272277) (lf 139104664330421)) (node (node (lf 87971266216078) (lf 109962706092076) (lf 87971266216078) (lf 87971266216078)) (node (lf 12953551008) (lf 1062939682751217700) (lf 12953551008) (lf 12953551008)) (lf 1892515) (lf 14093884496544365527102)) (node (node (lf 7046766601) (lf 139652204838996) (lf 7046766601) (lf 7046766601)) (node (lf 13893197963) (lf 9003074047650059616292) (lf 13893197963) (lf 13893197963)) (lf 136904835670185) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 7822239241346715402292) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 8707664936990316838954) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9224444023324234301610)) (node (node (lf 9597722763) (lf 1135014318145765392) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 6272640657369000624136) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745107) (lf 114362363281476) (lf 1745107) (lf 1745107)) (lf 62129454063665)) (node (node (lf 114909770817673) (lf 1117009268907638868) (lf 114909770817673) (lf 114909770817673)) (node (lf 991287) (lf 81373390077966) (lf 991287) (lf 991287)) (lf 2056403) (lf 17114783975)) (node (node (lf 88255274378863047984037892) (lf 105565330604086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 11946688562) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241445) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 9372026958916594040896) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 104466221613104) (lf 1712209) (lf 1712209)) (lf 139104127639725)) (node (node (lf 112709673787531) (lf 13691805772) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 107761266884616) (lf 1482805) (lf 1482805)) (lf 974937) (lf 7852679219)) (node (node (lf 117110136283269) (lf 131951059927056) (lf 117110136283269) (lf 117110136283269)) (node (lf 139100905971885) (lf 6272631656766815633428) (lf 139100905971885) (lf 139100905971885)) (lf 16980353237) (lf 17114833147)) (node (node (lf 88859811120682653817520134) (lf 136352327729216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 91270471270436) (lf 57729259970569) (lf 57729259970569)) (lf 16040911047) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 7449485351) (lf 14161313828) (lf 7449485351) (lf 7449485351)) (node (lf 62127843418129) (lf 1062977062656868400) (lf 62127843418129) (lf 62127843418129)) (lf 9298226494919463764140)) (node (node (lf 9961593089371192508422) (lf 16643981379) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702322573461) (lf 738667307924226060) (lf 134702322573461) (lf 134702322573461)) (lf 1108004269683425430) (lf 136905641320629)) (node (node (lf 1261056275651919880) (lf 109962437656616) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114341567) (lf 9002812830075578630164) (lf 17114341567) (lf 17114341567)) (lf 123709555343520) (lf 139104664527037)) (node (node (lf 2751782921) (lf 138552156323916) (lf 2751782921) (lf 2751782921)) (node (lf 8560262142083443769540) (lf 11006246948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789404841) (lf 3440961))) (node (node (node (lf 110510650499207) (lf 3408255) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288703017) (lf 639585917098639368) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556937) (lf 129754318340146) (lf 123709085556937) (lf 123709085556937)) (lf 9372026984762366017742)) (node (node (lf 44531361882121) (lf 878307492533633076) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642742935) (lf 855760899175481356) (lf 105015642742935) (lf 105015642742935)) (lf 16711950553) (lf 9298276040563618382004)) (node (node (lf 104463940632718) (lf 123156845821996) (lf 104463940632718) (lf 104463940632718)) (node (lf 1630403) (lf 11141382182) (lf 1630403) (lf 1630403)) (lf 1990851) (lf 140204511772862)) (node (node (lf 128104447385737) (lf 139653010145376) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 6567806593440074252326) (lf 59928820162573) (lf 59928820162573)) (lf 9150634525732254580904) (lf 3391821)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 9150449851752004452406) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 12617859114) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727060930661)) (node (node (lf 11476787339) (lf 13087637548) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 8560036922513145774088) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8781695128555888640080) (lf 1744981) (lf 1744981)) (lf 13577312605488242360368)) (node (node (lf 936836693155233928) (lf 1135043458626453624) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 991285) (lf 7674611224670521081870) (lf 991285) (lf 991285)) (lf 1126020867216195738) (lf 8121131113)) (node (node (lf 125905692598437) (lf 116560447045686) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912860231) (lf 1071961175657136190) (lf 6912860231) (lf 6912860231)) (lf 16443547845) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 8855392028460266979400) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523155985) (lf 936853181466918960) (lf 44535523155985) (lf 44535523155985)) (lf 132507057823917)) (node (node (lf 112711552868493) (lf 14227767363) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 6051198665889813790732) (lf 29140480991253) (lf 29140480991253)) (lf 974871) (lf 16846315699)) (node (node (lf 954862087049461892) (lf 7600833256674315042832) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138551150149804) (lf 9002749779680795328532) (lf 138551150149804) (lf 138551150149804)) (lf 1040479) (lf 17114816747)) (node (node (lf 1035927981128999074) (lf 113263120072776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754491495030974873608) (lf 7010528450110397169700) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1908841) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 4228210727) (lf 1728560) (lf 4228210727) (lf 4228210727)) (node (lf 62128917192721) (lf 1099008059235991600) (lf 62128917192721) (lf 62128917192721)) (lf 8523751535)) (node (node (lf 113809185431687) (lf 17046986878) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322458773) (lf 8707601870102859120652) (lf 134702322458773) (lf 134702322458773)) (lf 8120901717) (lf 139104933028069)) (node (node (lf 1269907) (lf 123156577386536) (lf 1269907) (lf 1269907)) (node (lf 4362592305) (lf 8707718968091217477652) (lf 4362592305) (lf 4362592305)) (lf 1892581) (lf 1139548161054703804)) (node (node (lf 26940786647049) (lf 131955220676686) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 9002812838871671652388) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905372803301) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362477609) (lf 720657313366704136) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556881) (lf 13154877508) (lf 123709085556881) (lf 123709085556881)) (lf 1144046262788341966)) (node (node (lf 10035389090457605750796) (lf 1116999922052169780) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1107989974220161174) (lf 7010564465713276665868) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1007709) (lf 2023543)) (node (node (lf 123708011454609) (lf 139649520484396) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412128261) (lf 855777398426681386) (lf 46734412128261) (lf 46734412128261)) (lf 7315726437) (lf 3187075)) (node (node (lf 1044928033423917192) (lf 138555109113976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 1044926379994775590) (lf 112713566560397) (lf 112713566560397)) (lf 7449976939) (lf 3440975)))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 9150485886046581620800) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 107763548586026) (lf 114912858267791) (lf 114912858267791)) (lf 68726792233005)) (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 7674611221371986198536) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632852) (lf 134154378182736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192074449)) (node (node (lf 12013707411) (lf 98965710602256) (lf 12013707411) (lf 12013707411)) (node (lf 4228276267) (lf 12617629710) (lf 4228276267) (lf 4228276267)) (lf 8389402717) (lf 136905708437720)) (node (node (lf 125906229502117) (lf 138550679928886) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 13154648132) (lf 13490512007) (lf 13490512007)) (lf 7449944167) (lf 3522833))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 950363984375562252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192783) (lf 1098982770468175920) (lf 62128917192783) (lf 62128917192783)) (lf 139104127590605)) (node (node (lf 7527046280383705464964) (lf 15033172035) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852171301) (lf 8707529812508821061644) (lf 7852171301) (lf 7852171301)) (lf 2023641) (lf 68727597867093)) (node (node (lf 1237139) (lf 9298023783451228373008) (lf 1237139) (lf 1237139)) (node (lf 69823350956087) (lf 7010528441314304147476) (lf 69823350956087) (lf 69823350956087)) (lf 1585320401457348696) (lf 14020088513050675347548)) (node (node (lf 1384489) (lf 136352864600136) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 801730896981262372) (lf 110514274869385) (lf 110514274869385)) (lf 62129453998121) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600043) (lf 1540191) (lf 7449600043) (lf 7449600043)) (node (lf 132505178595533) (lf 1098981675117740082) (lf 132505178595533) (lf 132505178595533)) (lf 8523735119)) (node (node (lf 927820697673220230) (lf 900827139132686376) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098977826827436180) (lf 6567806579146423091212) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 794713) (lf 136905641205941)) (node (node (lf 12819112087) (lf 139649252048936) (lf 12819112087) (lf 12819112087)) (node (lf 12953567420) (lf 114359142055956) (lf 12953567420) (lf 12953567420)) (lf 1876131) (lf 1139544861982818492)) (node (node (lf 57727112224777) (lf 123159530176596) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 12617809956) (lf 13893214411) (lf 13893214411)) (lf 128108474212521) (lf 3293509))) (node (node (node (lf 900812293645844612) (lf 878294295977984016) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583834161) (lf 87970057420808) (lf 7583834161) (lf 7583834161)) (node (lf 132505178546321) (lf 15973449838) (lf 132505178546321) (lf 132505178546321)) (lf 62129856946257)) (node (node (lf 88520417992845) (lf 954870336271843392) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362526773) (lf 8707718963693170966540) (lf 4362526773) (lf 4362526773)) (lf 614427) (lf 8523800679)) (node (node (lf 417827) (lf 112162266251316) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 1062942981286101034) (lf 117111747322053) (lf 117111747322053)) (lf 7315693637) (lf 3350935)) (node (node (lf 368683) (lf 9150395800859894513704) (lf 368683) (lf 368683)) (node (lf 130306155323533) (lf 801734195516145706) (lf 130306155323533) (lf 130306155323533)) (lf 16846266603) (lf 3375445))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 128654337392778) (lf 8265096202707324796972) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707800064226900869260) (lf 1098971775351783466) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040943787)) (node (node (lf 2885787659) (lf 918841536031588368) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605713) (lf 738665108900970504) (lf 35737416605713) (lf 35737416605713)) (node (lf 8855446076609906933904) (lf 130854635290686) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129722695761)) (node (node (lf 88520417976457) (lf 1080976073842098252) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705079) (lf 9003074034455920082956) (lf 8120705079) (lf 8120705079)) (lf 2056413) (lf 16712130743)) (node (node (lf 29140078370853) (lf 136351522422836) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 129753110380592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906709733) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 9371873836529263165504) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656526) (lf 1062947375842476080) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507057873101)) (node (node (lf 9887797121270128132100) (lf 13422362691) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8929043885775664726162) (lf 12617580552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9002984002601856041108) (lf 132507124990160)) (node (node (lf 5704425477) (lf 113259361976336) (lf 5704425477) (lf 5704425477)) (node (lf 106115557138605) (lf 882793497827508244) (lf 106115557138605) (lf 106115557138605)) (lf 15101305037) (lf 8523849851)) (node (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 16375873652) (lf 57729259987013) (lf 57729259987013)) (lf 15638257863) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 7449485355) (lf 950357388916310052) (lf 7449485355) (lf 7449485355)) (node (lf 44535388905489) (lf 1062963868517138480) (lf 44535388905489) (lf 44535388905489)) (lf 9298240007368016167084)) (node (node (lf 1140973579) (lf 16107724912) (lf 1140973579) (lf 1140973579)) (node (lf 134702859460787) (lf 1062937482385784844) (lf 134702859460787) (lf 134702859460787)) (lf 2023623) (lf 112434528969722038816768052)) (node (node (lf 188437) (lf 98967321215016) (lf 188437) (lf 188437)) (node (lf 8523341879) (lf 9932505108) (lf 8523341879) (lf 8523341879)) (lf 1013430876934635680) (lf 139105067245805)) (node (node (lf 3288670247) (lf 123158993305676) (lf 3288670247) (lf 3288670247)) (node (lf 128106595131529) (lf 1044925280483147812) (lf 128106595131529) (lf 128106595131529)) (lf 108807751488355205353373736) (lf 3350935))) (node (node (node (lf 4899282953) (lf 3539325) (lf 4899282953) (lf 4899282953)) (node (lf 11142328842870677880846) (lf 76974940848136) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 132506252353743) (lf 9002866889763781591090) (lf 132506252353743) (lf 132506252353743)) (lf 140203907735759)) (node (node (lf 26939175854089) (lf 1135014320024813612) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228309031) (lf 93467883945996) (lf 4228309031) (lf 4228309031)) (lf 14564368585) (lf 134705544077493)) (node (node (lf 104464343318678) (lf 112161729380396) (lf 104464343318678) (lf 104464343318678)) (node (lf 1597507) (lf 11007164452) (lf 1597507) (lf 1597507)) (lf 1990891) (lf 14093884494345342271550)) (node (node (lf 92919941079177) (lf 131956428636256) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 129753378816036) (lf 1679437) (lf 1679437)) (lf 9150666052579048063176) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 59926672416811) (lf 9150404814656219037748) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 97867943788586) (lf 1695823) (lf 1695823)) (lf 1941613)) (node (node (lf 10403029131) (lf 11275624488) (lf 10403029131) (lf 10403029131)) (node (lf 62125695639569) (lf 747672308155727880) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728707) (lf 127556503011396) (lf 1728707) (lf 1728707)) (lf 13577312605488510992464)) (node (node (lf 720655664502898824) (lf 1135023667417153620) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 532533) (lf 765699907113009166) (lf 532533) (lf 532533)) (lf 2056395) (lf 17114783927)) (node (node (lf 88255274414891845003001860) (lf 109963377180726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 104466222415934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443613413) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 9298276011418640646208) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 129754989428784) (lf 44535523156041) (lf 44535523156041)) (lf 130307900154029)) (node (node (lf 112711552835723) (lf 13826023502) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557187621) (lf 114358336749576) (lf 3557187621) (lf 3557187621)) (lf 974931) (lf 16577896691)) (node (node (lf 98966046916740) (lf 136349106503696) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565801316524) (lf 6567779561946705330196) (lf 105565801316524) (lf 105565801316524)) (lf 16980353229) (lf 16980599027)) (node (node (lf 100616656707719) (lf 138551351017536) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 765702099828031524) (lf 57729796874249) (lf 57729796874249)) (lf 16040911015) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 4228259855) (lf 14161362986) (lf 4228259855) (lf 4228259855)) (node (lf 62128917192777) (lf 1071984262045827120) (lf 62128917192777) (lf 62128917192777)) (lf 9298240007367613317292)) (node (node (lf 9731956875) (lf 16644595832) (lf 9731956875) (lf 9731956875)) (node (lf 103915996881045) (lf 6567779557548658819084) (lf 103915996881045) (lf 103915996881045)) (lf 1777753) (lf 139104664576213)) (node (node (lf 1269787) (lf 112161460944936) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 97866467393556) (lf 17114325175) (lf 17114325175)) (lf 843877) (lf 139104664395965)) (node (node (lf 7046766631) (lf 139651667968076) (lf 7046766631) (lf 7046766631)) (node (lf 7969930299079227113608) (lf 846774597486788644) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136904835915977) (lf 3506497))) (node (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477613) (lf 6567680476157833232392) (lf 4362477613) (lf 4362477613)) (node (lf 132505178579145) (lf 134152364916786) (lf 132505178579145) (lf 132505178579145)) (lf 1144046262788374758)) (node (node (lf 44533509398541) (lf 954862087988478004) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802505322663) (lf 1062926485121531916) (lf 135802505322663) (lf 135802505322663)) (lf 16711885001) (lf 9150688575524852891828)) (node (node (lf 12953329809) (lf 131952938975276) (lf 12953329809) (lf 12953329809)) (node (lf 1663171) (lf 93469226172458) (lf 1663171) (lf 1663171)) (lf 1990819) (lf 140204511707326)) (node (node (lf 92919873962120) (lf 136355548954736) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 93469628776486) (lf 59928551661581) (lf 59928551661581)) (lf 9150666052579047833768) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 9371810780636921724982) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 8707718980185845383210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727060930637)) (node (node (lf 11476885643) (lf 12080930868) (lf 11476885643) (lf 11476885643)) (node (lf 3691421747) (lf 765686706665242632) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 127557308317776) (lf 64327135043605) (lf 64327135043605)) (lf 13577312604388730732592)) (node (node (lf 936836693155217544) (lf 1144052856904466556) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 532521) (lf 93468018163726) (lf 532521) (lf 532521)) (lf 1810525) (lf 13872496543863466164312)) (node (node (lf 99517145063557) (lf 123157516910646) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302181895) (lf 12751994942) (lf 5302181895) (lf 5302181895)) (lf 16443547813) (lf 3375377))) (node (node (node (lf 10000343173) (lf 3195245) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 8855392031758801862734) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 1044939574134423600) (lf 53331750412361) (lf 53331750412361)) (lf 139104396091597)) (node (node (lf 112711552835717) (lf 14228676692) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 666609713886167052) (lf 64324987412517) (lf 64324987412517)) (lf 103367511432038938879508502) (lf 9224480056519836713138)) (node (node (lf 116560313360516) (lf 8855211853688846254096) (lf 116560313360516) (lf 116560313360516)) (node (lf 1564735) (lf 90169885884436) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 1144052860663513322)) (node (node (lf 1035920284480454790) (lf 116561655005256) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877768) (lf 8707628904894762926116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129454243913) (lf 3211569))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 2886000655) (lf 14161428530) (lf 2886000655) (lf 2886000655)) (node (lf 101553901283135817486237712) (lf 15838576688) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7584211023)) (node (node (lf 13892722831) (lf 17047249022) (lf 13892722831) (lf 13892722831)) (node (lf 846776247694688404) (lf 9002749775282748817420) (lf 846776247694688404) (lf 846776247694688404)) (lf 729173) (lf 139104933028053)) (node (node (lf 1269899) (lf 131952670539816) (lf 1269899) (lf 1269899)) (node (lf 175926223028272) (lf 9002866873271107174420) (lf 175926223028272) (lf 175926223028272)) (lf 1925349) (lf 1139548161054572732)) (node (node (lf 57727649128485) (lf 136353267253326) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 97867541135396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789388457) (lf 3195205))) (node (node (node (lf 756683911430455428) (lf 116561319460899) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670225) (lf 8559955857719852957704) (lf 3288670225) (lf 3288670225)) (node (lf 132505178579089) (lf 13960183888) (lf 132505178579089) (lf 132505178579089)) (lf 1144045712696983758)) (node (node (lf 10035389090457605750792) (lf 1135014320561684532) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1107986125593821334) (lf 8707664920497642422284) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761883) (lf 8523817079)) (node (node (lf 123158188531856) (lf 100067638165556) (lf 123158188531856) (lf 123158188531856)) (node (lf 97926681079912863791333380) (lf 882798996190953514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258181) (lf 3252619)) (node (node (lf 127554691580040) (lf 139654620758136) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886871693) (lf 11140464678) (lf 130305886871693) (lf 130305886871693)) (lf 8255283307) (lf 3457359)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786292748) (lf 9298059838636526469184) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405666967695) (lf 9003074050948594499626) (lf 131405666967695) (lf 131405666967695)) (lf 110016824881924623630630956)) (node (node (lf 42334217707533) (lf 12885426211) (lf 42334217707533) (lf 42334217707533)) (node (lf 133602810945683) (lf 855758700152225800) (lf 133602810945683) (lf 133602810945683)) (node (lf 134704470204565) (lf 8781713156148537688168) (lf 134704470204565) (lf 134704470204565)) (lf 132507057856721)) (node (node (lf 12013756563) (lf 100065222246416) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371210584090) (lf 104463134605326) (lf 1414164371210584090) (lf 1414164371210584090)) (lf 6241820749) (lf 1121531563521933528)) (node (node (lf 6641602578041397330052) (lf 139650191573046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503843527) (lf 13959954512) (lf 15503843527) (lf 15503843527)) (lf 7047274535) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 1098994316951322636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412305) (lf 12751192112) (lf 53331750412305) (lf 53331750412305)) (lf 139104127590573)) (node (node (lf 918828891648401546) (lf 15033983072) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852171285) (lf 81373255860236) (lf 7852171285) (lf 7852171285)) (lf 1777815) (lf 68727597867061)) (node (node (lf 12282159251) (lf 9371810759746200797200) (lf 12282159251) (lf 12282159251)) (node (lf 8523358271) (lf 8707628896098669903892) (lf 8523358271) (lf 8523358271)) (lf 1585320401457348688) (lf 1711436586065756268)) (node (node (lf 26940786663461) (lf 138551887888456) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 103365099257892) (lf 128107132035271) (lf 128107132035271)) (lf 66527500509225) (lf 3326259))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 7449436175) (lf 14161526846) (lf 7449436175) (lf 7449436175)) (node (lf 114912858316945) (lf 12617924658) (lf 114912858316945) (lf 114912858316945)) (lf 140203907735787)) (node (node (lf 1187857) (lf 810742501865848876) (lf 1187857) (lf 1187857)) (node (lf 1098981675319459988) (lf 846770197829599244) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 8120901705) (lf 136905641074869)) (node (node (lf 12819112079) (lf 98967589650476) (lf 12819112079) (lf 12819112079)) (node (lf 106115624304800) (lf 134150351650836) (lf 106115624304800) (lf 106115624304800)) (lf 1925351) (lf 2089087)) (node (node (lf 3288670217) (lf 131955623329876) (lf 3288670217) (lf 3288670217)) (node (lf 15772262603) (lf 8707718976887310499876) (lf 15772262603) (lf 15772262603)) (lf 136905372803273) (lf 3342661))) (node (node (node (lf 900812294115631238) (lf 878300893047848976) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583703057) (lf 103364831543304) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353681) (lf 16376103028) (lf 132506252353681) (lf 132506252353681)) (lf 62129856946225)) (node (node (lf 114908697059469) (lf 1080971125838446656) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691421737) (lf 9002866868873060663308) (lf 3691421737) (lf 3691421737)) (lf 1007643) (lf 8523800631)) (node (node (lf 1351843) (lf 113261777895476) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1098971778305130538) (lf 112713432342661) (lf 112713432342661)) (lf 7315693605) (lf 3514795)) (node (node (lf 94569476931722) (lf 7084369471799921393704) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886822541) (lf 103365501911082) (lf 130305886822541) (lf 130305886822541)) (lf 15906726091) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p27243 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7428a481f8672207c41087cf1ab90bce298851d0e4e3752178c2f109960bca6f4c7290d7e1d026e3cdc70e2d379e3878dd89a6b34d41ab4d778a1235da6f2c6bd1af9353637b8d4c9a8714c426d851d1a85378e42f87c49bc3122c1b98498900f21ac40384b69bbf1c2438685729bbb11e427585448fa31f4c3e84ddb90e21fde42387f69bb31cb43b64dd78dca14b43ab4dd58ec635bc29e4dd388fe152a6e8c341172d373e15f814c8a73136422785389b9b035c6604dcb8b5217aa6e4c46b0851371e25883b69b8b149c23985449b7f17546df85729b8712cc0a64dc180ca05326d9c5350dfe36ca6dfc6250e621d4a6dec58d034136ee26c84510a75129629684a49b731cac6da4db78caa1a52689c48d1a2536d619d8535102e207c43588210f8621a43e783250eca091c1ab4db3868e1d8a6d8c5130ead1f0642a87c08f3f21543cf4daf8c2e32926d6c7050e0215ca69acd3510d136ae33384229b530d340b385130ed9369e20f86709b4b1cd439985729b4700f40978da1803203026cfc4910e661ada206c48d0819367606b84249b37123429584a49b3312342524d9786fa12826cac45f07ba101229fc51d0a621f2440b885b06ae14fc34587429b270f642054d91891a12826c7c821103d36361978c30844f17ec34c82269b1704741514081954a01fe03f80070101362629487569b0f09ec1ab4d418baa3502666c5a30b0e33326c2c27d1861360e36686dd0ae5360639085890de135fe40c885f10ba35f639487409af7197c33185729af30d246bbc14302cd359629a8d649aeb055c06781649ae7207c41087ce9a9f14646a74d7189de177c3904d6f902e35b643588689ad714bc31b87589ad314d437f833d0ec5353e0948d4e9acf19543b24d658a3a34c46a6885d095a217c40c853c9ac70d046344d618dfe0cf46a64d5f8dfe35326aec27d06ad356e1cc83d49ab333143a04d5790be21726aac805104221943a047ff87721ffc3f1c85f0fc5354e3a08d51998a2852400c8551001353e24584d1093a332450a4d4d8a6a1c9c69887631a9721746a4c85f10d9351e2768d3a9a8b168c3b54d438e8214f4662ccc510b9350638185c90ae61cd432f876a9a7f123436d8ccb0ae51b5636486d50ae534f6383871c9a7714a42a44d3989961c7269bc05f01ed34d643587c89a671c0c3b64d318e4e1d02697c7031a5b1b7c695c4e90e3934a60ab8166831b00cc0c64d278a560df425145b381222a322d8c5b30b621332692c6070cdd348e387876c9a4300f406047a190421e8268fc5870bd1089e2c38648840b060c04882270409347630080910456081267fc5a919fd346e3a6858f0c99030e04b8514817f02fc00480c29a33180410042cd830a0b3268bc5950dd5336625d84bd19b134562d1866e859b04741668a9a9a2714942524d118e0e343e27785e50e3d343604a82028fbb20543ee4d0b8b4a15ca684c39d0045341e1b4849706f1341604280e30141340e27384cc999b1a642f5461f8bf215fc30f4723808a333238dc71b097a1c8a417c84f105d34062fd864699ff01540dd478d90b21e3267ec52f0ead33ee2b3866e99f3182428a4cf7909e20e267ac7510e96023a1c7c36b07fe0e3a679c3690b02125c1bd484d82fe010c16781a6907f1634355475d8a1e10223aac7550a0e1d723edc36b071d1f5602d84cc8f7b168c2f547798b4617a23bac7db107e213208cc1190d5a05f43ea87db0eea1de43de884d05320c343634a9182fe00fc116819e94e301540db483d82fe2a4241ac17f14e11df63be883c8f5b215c3d6482b82fe011c2cc81a48f5f20d431047778eee1eba210c5530efa20aa02bc36d00ae10842d683a28bff17f42ff851499e3051417c42a782fe165c35881a700160a9a677c601040533b61b580470b320e2a675c36b008e16641c6440d89d2129a203c40d0a0a101a674c83b0f2320543c84ce78f1e339642787d899c705fc02385990345338641c87a7909e1e9a66fc60b0132081254dc6b105512a462cb86b10552002c0d34a7384ae29ca546c607040529c615182a5001615640d3464f8a4a13942a3464b8c96155c3274a6d8b16179a12ac255151a2a5c1248a9a84ab09545488243151d095612a8241153d096e12d8a6d153609145384a6d849e090c535425b953e29b412d8a9699bb0254300820699b716bc2fd867699b3150c3b5850f08451f9e42387e68be313ac23d85468bdf17c42aa85ee99af123427284cc9513072c0df8a8899ab13b42a44bc988b62f161ee8424878b2f241f48bc487770f141dd84cc99a7181c3384cd18c12080a667ccb102da0f5e0ab802287a30f5c25d83d0999b0dac24f8595071d332e30286030a29332640c85c790be1ffa2e2c5c70a9e1712663c1570135331642f88188ff30f94215477f8efe1fe265ec4eb08c232f4661c5050a8933061cc83dd08b2109265fc399085132f61cc8461084932ee23685270a8932e61ee8402996f1ad41544cb5951e073c55046758c0e081a339c6750abe19ca659c097040932c609e815502d932be2c485e6995b18ac31ec63d0ae518fe316863f0ae5285629884d10a3214f2507ca0f142a0c045084a0f861e0c145074cab8a62115426e85408127146c298844b09ba14e2047c08f012614522b5c56b0aae010c0d34ca982f20632653c03d0175) (q (ReplayFast.packedGroup 6 0x176c1c54ec9809e01e2763c7271d871bdc7614ec590de04ec4054d3f893a053435c84b31a7d36fe6df83d29d87194c3b04ec1880601041c64ebf8806101c1f08ebd807a02e275dccad07be100a75cc70b053a1ada75bc4fb0ec13ad62fa85750b86188440a882c9d671fdc20b4eb18e4e3abe37b87609d5b00dc03c4eab803204ba754c035080932be2c48caf0ac21ba2753c09515193a9639587638dee1d8a751c65d0ecd37d66fa8e1f0ead3a8637b82f29d3f0e4c20a480f8b82203c4164e9d80760e2274dc6bd1b8f16e46e34e9984fe03da74bc58f0c8d3a5603a85e3022e04541e88041011a0302429c14510a53a4e27685449d231c9c39e4e8f8a321af450a8cc999921262746c74b0a293a2e6b7853c9d13171c40c853c9d0f376c2094e858832376c3b24e838936171c40c853a8eff1dfc42447e387621f8c1f84deb872637aa740c13d004539fe37b8e7d8e4e1d8a73dc6170d252c9e1b98b269cb713bc2f28e5b07a52e661b98b989cf30f742114e7787261062379c5290a951bb637985590dd939d6276854c9ce7146435e8e718a76332424e4121827a0482737c8070ff920462d781ba800b00144084e6d8b160e2a735c10100e2333a678c1af19e1399673287169cd3149427285448d1f185c3474e67808e16640d34e6589620ec2731c8170a81398627185409cbf1cb43b54e5d87b6104a72dc4c70e3d39666c88d99025a0e2a72bc3f109f61d0a6dfc4c70e4136ee022838a9aa719541a387669a7f392c1db4d198ca6104a544c58b070d21ae3d487910151217e1cc83cc90b314942a448578706364242ac6b90c1e1cf2429c13f0045213e2198617108f0fc420987f10fd520de2e48dbe90671b2c69f4381891a0e02414c51d1aa504661598118900b118c40248278a6236ea0c6c585031920960c18d189043072454445418a62150214cc17d05310dde1b4837686f30da41bc437b86d20dea0c5c179031510562998414893b122c24e4499891612623b1c5350ec51d9629a87648ec314d43b047698a6a1da220dc533083510662998418882714cc20944178a66105a0c7c179031d06260bc81889013208440447e990421fa23c2c84f0f09203e42c880e8faf21643eb47a590b21e9240ac859106d1e6e423879a90172154405481390aa214a406c85f10191fb642f87ec8f63217c3d8450190d614023e1c86b0f851ece43587b28f8f1f1c41947df8f8e1f7a3fdc8150ff51e1e40a87868aa7215c2a9479590ae1e522a9c8250aa520464148552901f209c2a9450190221402406c8130a0112de40684b69017202c25b4809901e12da0d6c809096d05ee0bd81ac8a7314c429c4e5589ba14ee298853a9ca708042b381ff00320aa26cbc4e70a56365a3b3c5350ecd32d62968cb49ca305d46e94d8b830a362a679c03119e533fe0c08cfe9a1b060c6864a71830229c22d9c1830b6533760c18cdc9537061454d483d859620f2153c2cb054d393e2d78cd299a3060c6684cb7830a32da33ac1830ce9069e0bf81a6834b05fc0d2438786d60e1a1c6c36b07191ade24886b69967060c6594121892604820d0c17f0341068e0bf81a2833f05fc0cf41b9830206e20ddc181037507fe0c181fe836f06040db41b5830206d20d9c181036512a624684a88947123425144a7891a129a1c4c36b07110e2e1b5838a87470db41d142078306081a100c1830401080e0c182028553061415442ab830a0aaa151c18505450a960c282a499ef13ac67b4e4d8e5a34ca6f3c34b1bcd34760c18d1c99bf060c66f4cbb89d632ea725c5b50e35392638e871b1bea1c046df4e478e6a1ccc3318d411b061c6a722c39b0999390e30b8ba29c830f742044e3f89de38f62ef8718996b12343708cb49a8b1c346a24e3b8e5a382a71cc399099938de1a382f29c6b0f6404e840899ef149c23685468fb3188467b87d88fdf20843f74e338fa621923f1c7e30fd938c62c685ea9c5f1c7439086cd1a8138b606780d3004538ae30b8b868a7b14c429e4e298d7a389e3948d429c4b0d14179485d90be21743a04e2390a21c5a6dec17f1b79388619c83569c3f1cc439785728fcb117c201463190aa1f92312c6310c4938362948e0c8c4b18942b94e1d8a52377270dc6d10dc635ea434c86b0a6a21a43b14db58a621cac6da853c9c3321ac4348d489c2f205c70ac86b10d2384e3958e0e9c231c1c36c871c9c1f0d146b3c5351acd35263958db28f8b37b46a487c49c1b05c46e94d9d873211946ce4e0b869e348a704c66701ae1dac2638dc88fc31fc43f04ded8e5614d46f644a18166008a24dc48b09350e062508d9707021922647c373191d381e1c983b69c0b1fc43cb44a589d21292701c17f05b1380639085a7099937fe381871c8ef70b646ff82da800b001440a877a951b060c5464dff8086068a402c3991b551f4e41088048f3b1f4c3ce47f190d61fc26fec08f1bf700d405c4df98a6a1bdc6fc4cef830633ba6fcc6550d2a1d9c6b688409b3f1c646cf8d40894b12342524d97891a365a693c48d1a4d211642388449a7312fc69c4df78a5e18dc3a94df58e0a172438c4df38a5e1d4a65ac3810941129636b84a483cb2fd40f28cb4997f118c65f47b5908e1ed26f8cd570f951b4e6f782db0da61b9c2b94def825a04ac0114ded868a1d8a6f5c5b9076d3756296875a9abb) (ReplayFast.packedGroup 6 0xf2627a853c877f0f241df84cc8b4f169c2d284cc9ecf146424e47ff888a1ffa51cc4d709c6137451c486990d214ea7b2c5930462069a7b1c37309353d867198d3094331bdc37c8a189ebf363c29d4f5d8012080a7adc4670a953d66239854a9eaf13ac2a44f5588aa39527a9c63719713d463838d7090d321a440b41378a5e18dc2014133826e002c0994f4f9df610627a5c8171ada37b279fc4ef0bbe0f32723c7030eda391c3b84f3b8b5206ea79cc00900f12c1638a8b049e6313b469e4e8f9c2e28526dbc06301ed34fe13f8db6940f025401148e38db21c6a278c34d1c9903ce4b1817309e2258c079896f12d625b44718de712ea281c4b886f7142a205c6b68de71bda25d2503c8e312da25ac28c8a070e0e35c44b28f3108a2019441383491032206c2e386310f3e3a3c4af81291a7d3a3e194835c91c725847a0896111c639de180895e91c71b6438d85e11e722512298c45d084d0e9e01d87da81e7281c278896312de25ac4b68973091614642988e7711c625d43938a15102e206440d88231ada171c6ab88130f3a3cec4b886bd1d1e1bdc24e873d0e2e1d840a3860f029616d43288807074e2594352842d08c611bc23e896912ce246c1f780f29e7725b450a88190b8e3b5c4af881b0f3e18c46ab85190e0e35c44b28f3108a201941a4814305ea0d741638f3f1a61238e4b9896b06961c3c3b6872511c625c4797c6bd1a85238e4b7834b0e1e1dc43338969112a224c3b687331af625cc4b588e31a82259438d84370dba3cbc7144e7792e625b44b58a0712c20c344b88f510e063cc41a687710ca2199c4b4843f019638a46b8881712ca1fc473b4e73868a2aaa6c0c8230f3a03da471c70306961db439984ef1ae2238c4728d809c53146429d44f192c605cc4b6896309e238a47398a0712d6259428c844f0a76205c6b68de71c2625d2739ca071e7625ac4b28961142a113c09d881b1e6218c43cf80651e72053418089450246257c19486d90e360b7c2da81ed1b862aca707c5db0e3513c6278896c9b031c3c7a58d811bfd13c67148e7309e212fc25e8a0712c6224c4b5897312ca225428c8a15089e205c40c881b1ada171c6ab86310f3e3b5c4af8f4f0e523d4c70789749ea70d2c3b6877105f21cd42d78f351b061c6c2da85db128a019c6e187409e9f2854411879d10361e7c31888191aae113c28c89611e623d3c7a8c9751c6f1bfc71b4f4f80ca0d343b687250a2605b406280f70e821d0c3448dc29e9b1b146be4f3f9c96370a739ce29140e25ac4b98965142a113c40d8f3f1ce6052c74d4f3f92e625ac5038a151032171c76b895f102e35b444a889312c625c479f8f4b12ea1c9c7074f4b8e0e37fc1a587210eda1dc436e8f498b46369279fca151032171c76b895f102e35b444a889312c6258479c89451e7e25d46d9c7271b653cfe3818dff069a1c843b686dd0ba2369271cc76d0ee237fc39087350e66168c2c485729c53281c4b18e3909de38a44b5896d12e2146429e88171ada3cfc7a289749e7f379c79b4e2992da38e4277896b12e638a44b84e3992da258c71c8f3f140e25ac4ba8519142a205c40c8d6d0b8e3d247a5849d0252257c6f686f71c2225c27a5c6b91bda1bd437b871d12e13d2650a88171ada25d46a489609e8f00fc0d34f458dee37b22eec5d30bba15ca7a0c30d12e13cfe503896d1bce3cfc4b589610a32285440c85c7093a0c34094897112be1b646ff4f3f9bce1ae46ff8f3b92e23cde18689609deb163c2fd85729c7325ac4b9896d1e763cdc2908963140e19e450a8455102e206440d8823103a35b42e38d5710261e744228f41093212740188ef512e23cfc4ba834b0e1e1dc43b6850d0e6a050c17c8e390b6219c279fc7270dee1cf438b867b0ec13bd61d287070e42179477a89450c2e185479f8f4399ce0dda7a0c6b90d7a34f44b84f3f851e018c07b80f9010a029a79dcf3b12d93cf62f287209e77285440b8d6d12c20c344b88d4912ea1c0c18487210bca251279cc30912c13cde79889629e6b0d2c6d2876c9e67185c4b34f3182de246a503c4d709ba281a797c81912be171c76b4f2d8fbe1eaa795cc43092e2d1a334c66b0cd215ca794c59107153c9e1d184cc9e4b0dcc6484f238fde21ca0d6cd5703593c8637f8f1f901621ba78ec595070d3c6e6c7853c9e33023405c4f178732108a78acd8f1ca93c4e31b84770d553c4628884089e1f16541c64f0d87263972741c51909a2110c1b98e829d133a2424e4f0b871a16442044f0980aa06ea65cc45d19711ebe2a987ae9e0f1c0c3904e2f8e0638ba782c72d1e071c0c3b544c1898e13043b9815b0a293c0637f8e7c9dff176c2b94e9b8c62204c74d4efd8b321f6a77dc7f710393be638082a49def0e642424ef58b6a179434b828f12893bce2fd864890b3139442c4ef180a607c2777c4eb08f21532776c3710d723642775c52719a93afe273852d0c6e11bc693837d1d7d3ba61a781669dcf1fdc43887668fff0dcc28f87ff09353b96020838a9dc714d409d86ff101221cc3b04ee19d6621c276fc4131bb61d8276ec81b0c620ee276dc4cb02cd3b662f0871a9b870ee41db84971b853b5e29081290d8a127276ac1430e1e0d3c17a4ed389c21ae425483710e2a0ee2768c50f08153b3e01d80789d9b1c3c1a7877281e7032c0794ecb8bca))) (q (q (ReplayFast.packedGroup 6 0x80c2b48022981b00fc60650778aae068a83ac09103fd41ce2c6803f034541c62d481b4a0df16340f6906d8072068a0dcc1eb037141ae3c387a8a0d326541a189e4a0cf0f2c03d506585d60b720dcc5a900a606e250bc341068a0ce450b50638b5e06d2830c0550365417e2fa8620a0bb014c0db505b80a641662d481b6a0af3b9c3b25055836e005c2b950538f220282828c6770d45413e04e904d83f608e2825c0530b5e06da0bdc04b02f541261d785c2a08f1a0c822c59d0b8518be3178572a0871c8438e85c91b0538a62688e28a0831bfc26882f2a07f16bc538503d8056062281dc2bb17b540e6016837719ce028a81bc027195140d602d8055084933862bf903319c218827d6c59d0af23eb48194da78bf616bc34d8da6a06700ac6545031878633b27ffc5af06d6060c5468e1f0012025c04c8fff0a2915462a785510c4140be32e8764a05b195c21e8416a057132c3b5876d0b5e0bb40dd4fd3806a03ec7e950298bf61912813c10309113fee0288ffaa04b13a429686d71b21408e332839f0845036606c8cc6a0430f1c2c5803b0719407e2c3858f0e313f1626c8fc4a03b13642a0501b88d61a9280cc143069205bc0b55017887a194c7738761095a12c429d8efb08253b9e43888730fee363c20984ab895614ea68cc6531a321bfc773501589b2113c434501395d62efc10e8c2e9f1b3e3410050118bb61c7a807c03b0b160f1c1c5500d8c02164c1128648a017088c01f80c0a013231c2dc88a8a00f08947f35005840e08d2801c45b0ce13f2e26d8fcb0a814006422881c9f973f2c40e4fff8a5a14bc3ed4ffd801a006c05c4a8f8b2216543aa4a85937616ec4a641d192ae16e44a641cb83a2075c0e581e3150907460e881dd038a2a3a543cffd186107460e88a869ffb2f7410b8afa9ff700dc03e4fe585be04741554add9fca2b7456f821315a12b7610a8adc9fcb2be45ec8211182539c60038013026130ae00e800f018130362c981a297db13447384be5863a30525d8c79d1045023e047835c95ef116c2a24ae98b2e068256ec21d176518f601f819e811f39346f383291ff62ff47fd8be506560ca4726808f06022802047cc2b17ca0d8c6f383290d660cac6ec870d0e12130c396876f15ee0b9c0b78c2715ba2ba405f852f011e18f400680b895bb1c3438484cb17da0604784816d02ae18f456e821704362ec47f28c0c8c7b02fc05c800f007e18f45a64af789861cb47fe8af70b66302a7fec20b041e2f447f28c6495ef2bd4605821b1fd61d446324ae9841e08345748fe515ed3fee1868be49fcb17ec2c98fe5034d30ae6f3832917ca1acc61f82e318553af60478ebc9ff330ac15982b1055e316c5a38f6b17992f967fc831517c93fe67268de713352f966f3832912ed2ee65dc8be5041e2f2a56bcad717ca086c5e54ff7979a2b6410d8be69feb2f341218bba9fe70c745c04ff183fa2e027f7c2af16cd3fb61578bba9fd7337c3038fe999661452636cc1b187e082c107820d17c632147b28b00984f181c10041d183a22ea25fec99b052e261a5eacc2b17ae08646364b4d969a2f54613820b17a52f56107821317792d366068bfd04322ec2597cb4d17aa0afc5974b4d857a0aec5a64ae99fd22b3c1058ae89fd308441068bbc9fcf164c0d04fe5801a003c6ef4f098b5e3c227bdcf7b19513f8e26d853c9fc33f3429e4fdf83fa30527eec41709e614ea7edc51b0a753f661a68e2c9faf146c224853a9fab036c06c80229fa7023405d4fd18d56107c35141f3830205fc0f94fcf8ac615a43384fcd9c32205a7e5c8450d253f2627c84129f8b147429d464f8a46193a776c4fb0825193e393861709ca1494327842d07b63b1c43687ed1aae0fc4776873c9e470f6c32983f31e461d8235acd911f8a3662359c2a50d6a1acc3b64fc79b32364408e8fc5808a04ba7e1ccb11f8205b46678511074210927e0c4c9028210947dfc3e500453ef62148427099214440b64d2789ce349a7ddc4e707a93ee61a38e878cba0e4c1ed8e870ed138b67cf8e2c99f3080c66f8cf89c5b38b41ebcf9f02d605a40a083d69f6f377c3b84fb580e201ac0114f65807e3d927d9c08d01b93ec628e8faf89ba14f27d6c5c30f8e1eaa7d5c72b10d13ea628784029f4f025433a4fa5874203542124fa384322ed2377c5670ddd3dd603a8f749f431bfc1794f9f82aa04f40b34e898a323a22796cf2d06ed04860aa81209f3b0064101463d8bf618f27cdc52f0c861d627ccc217043a2d127cbc5c300d21e1c4184e9588fa3a527cac1550a293e4e20f84849f2310c41ed84169f1f08dc7c6c23f0122081a740c1411d01346622283db072634627c2c5271f093b6e76d85491f1712f425f8da89db71424283834d1db63e261a6876c928714d429989429eb3149c7ac4f8789d611ec2a644b78fce12da7c2c4750a953e0e30b87290e853e062b386489c4f1afc7134f7f8dda2e9a6aacd5509392bc61a081fd18352b965728af10422301a7bec1ff1ed93dee3d3878e9003135c29086c51dae2004430c8611af93de630e87429eef08d466e823e9eeb178c23e83d09ee712fc2a44f6d9eda3dd47b98bfe9eeb082c10b8ade9ee708445754f6d977e3db45d94f71841608646094f6f842630ba7b6c20d15a12b96105821715c93dae0218f698b2e069a6fcc5b91bf1) (ReplayFast.packedGroup 6 0x45a62278540a2cf07dc0f785d7034d428e85188169e373c6c3e751658a5e02d43219144a2c73ae4656875a8793136c3e487cf1ada363c1e442fb830a060417d5161a0021a526e9c5291ba52e0e3728d1286ab0d545c1515f835e0e728aec98b0252279289ec471227937563728dd4a2b71cb46fb485d8e52148442e51598c7608fa8abc393085e0eca3f1c5b907b61f8a8aac319135d3fce18c89a8978b117c5e24a379fe62e3251ac55f0c8d28ce519844f086e28da519ca35087a28ca6aac5211aa944c635e9130a2a711dc08b515193c626fc1b989cc87930f243b14f0b9e1610128a7cb6d04962c428a6c5531095452e23b8406a29309ec07b51478ab6008a8a2c3dd08be102289ac29106ad37962908de4a23b195c89a43f187e2447439e514384ea255a66cccd90cce119c28285070846131c3b54f0d885e3c328a0c4db226d44fe2908d7ca27b02d408b513b8e52307c3a04d739ae644da89cc45b0a8d44de28e853ca26b1a543bf84189a2f128c68b8d989caf148c72b4863908a218a899c47d0d5544c62229130a25f0dcc89751318a3e0dcc2dc8850a25f135428f8498a25b1c44722485189be2142895c6990ea53de62918f78a2531b8c3688572a24f119c7344e6589d611842a248518932200c2e387e710a239923f1c3930fc544962aa86709a271394689512389623972890c4eb073211841e74d0986da3422505c315061a282a3c6c78d0f05447e2da81f487e7113404f861b07e5336633384671eb633642a2511d86e21ae464a511b8bc61a926aac1291aa944662c385e6a1cf064487350bb8a4642ea88bc6bd0e81035606a8022a22b1fc420d48538b72111434a40d590a606bc03580d50dd70e8402e455d8aba15bc37551138aae18d41038238a22318d42cb8238a21f156c2b686eaa21b06ec1cf85af0855442e2d781f6a213156c2b185e8a1bf155486f51078ab6158c2f3510583de33fc0fc41cb8ac60db42b4836f039515962ae85650bd1440e17c82f10e160aa253ec06314f93bf60238efca2030e241c38ced007643fe2c581f8a1fb019454150fb840e155c2af85e8a1f3010c0d250f78086433287ac19105bd3f967f282d8a1e7155c2ac8736a1e3047415450ef9de201bc0fc4aef8c360a2c04f8aeea1db214c26650eb9ada354a04cc099040d3e062ac8f80a1d3337c28a50e780d606bc0f750e582fe060c11a4e999d32218a871c191047d39b61e08e6ca1c3164c0d250df8abe191286ec4bd097e0bd286dc04f00ed348e1a58d22a1b3155c2b386e8a1af0bc417c813f055143560f890af03f1434e3878770a1671ac485950d18b1e164425450cf88623f6a866c593034d432e04880bca193165c0d250c788d6109a862c3a10855430e1cc8d02a18309b46044ef19de207e285fc34b06b942f61a28868a1771ca47bc50b9833608fa85bc6290ae53bc67788078a16b035c0b44ef787a63bdc1e84cc988860dcc664853aa167165c37550b1884e10ac1cc8488a15f014c0dd50ad88963f6a377c5570ddd37c60fe83248703139c1c04c558b2e1d6a60fcdf106ad1fbe3f78848980f0f6c1c990a0977317342eb8da4950b0db424784cc8b7f186c34941d1950a16fc0e840ab815602c40114abd97722af410c820b183d2af662a8213180d2ade7f381a10b2e1d4a55acabd156a086455b50ab830a060417b439d873a0172854c48b0a3e2032853c8b3116e008a852c89d1136008a851cd6d19ad0b5e16f82d70d620aaa7b9c16902d614247b950a18dee1cac3298edea13f11a42a384bb097e109484ec51102c93d8e28f8f62a0ab060482a4ce1843a33827c1c5231f051ffe26987fea0770c9c1ae4d538dfe354a5f6c51917d940ae15f903a9edf082c7b748e78652239a190c595064135a63938d6895ef149c57b43e580b240aa06cc3e501b1402e048900aa13702540ff4ee989da37fa76bc1431dd1063626b8ed682f305e40c6449f89ca127a76dc1731db53dae16a8f6aa02f14a47494cb589ce32d266bc72b06761d8a20eccd71cd2107402b85ad08f219c27dfc6531dda1d92214c429084e0e847df4e99908a1a5a384c70d0e1236946bd876e9a0712346814c93886e0e4c209484787b6211a427c3db0a46213a489c0651d312426395901691ef0dac1b685630ab6139c64948e78db21d52472c8e511ce242430d89128d7f1afc47886bd11ed1afe36086bf121d061e0c38ff6a13306dc17b509788ee10126aac6c51aa93d7e7af8864920f1bfc80a48e5920e185c30e88e4920f241c30c88e09e4710cc7914c9589ca14946c84c93879a0f3c03a85e8966b324c622867f1929208659782af1669072e337842a8387072c0e188211756075454a50958bc207da849c32b06c94246007801d0172030409bc477026d423e22e813786d60dbc09b508b88d6422a846c36b06de14bc31b840aa1170dbc1b68daa8387072c5508bc703862fd279fc36b06da3cfa844c4e90945421e09488b6a10b050c17c5083832207e2601c2731805034606883e5084917f681486450bfa1daa73dc44d1cf513fe231885e893f14942514321893e0e3218fc32109fe0c7a77fc5d11dfd42062d186030ae541fe27687031c711d16145907e8e7f1cfc27a8744a0ff1864349507d902e35b4817438f808216441c7507b80be03e283bc1ff0402002483b50798306)) (q (ReplayFast.packedGroup 6 0x2e1a93ccac5158e083c56152778672361a93acce3094d330e275846119863c5a6dfc4ef1b7d49ce27787071e7949c61c98e84a4df015406e526d8c1e4132935ce81099949a61c9843b08313a1632e8e84a4cf1974932c72b0ec9367e3818d9e9ae735cc1ab52638e5e3ae27a5cf4b1fc53a2635e8e88a4c305d442c525f82de0d6a8cec6df2339497601a807924b7004405d52598a4e116c202525789da05cc2a6525582e634ea769ced30246053438a81489b3337bc6cc52538c1e4682928c6510ec9493e3e88e20a49b13bc390524b8b161c6282bc51b0862415a924c09f158d0dfe288850908e20dfc05984049d470d14751524789de0f52922c41f0ce543e62cb90f8a48706140c082f0a38b15dc8e252418a560df42014d4d8a421af46a6523f8e4e34d43b1523d888638a28cac33923293fa666f86011fd148ee36c8ed8a4731c1c6954c6b855e31aa88ec015003603727b8c49105513dbe065911c91eb0a1c44546bf8d7e23d25eccce7014d245648a8b62975f08545d74a358aaa28d248acb6f04222b12486d0d91d2d23d648688f50d8a24525dfc5a50b4e0eec1c684e90bdd2ece5d98f711ede2ffa5d9cbbf17b2083c5d9523789d214b490c523581ae4062919c00b055548c663f871518f12f3e15982bd179d48be3308f16a45b15fc10e90329dc319740658ee10ec148ae32984410e4e39ec42092298fe235b472e84b10ec1489e38382f4a44b137417951398a4e44e2909ce131a97352c7c14fdb89da14a419488e70db2484c90c47c5868a1f149124cc5998a3f6a712c4db0dee3892912c7291be1359e3938d66a0af19741ed9056a1d743ac40b4ea189b63a8278dcf1b06ad488e19f914d8e4e147426e83190a7a0bcc40b88190dfa1bec6b68d570eca1d0c3a086590af60c3c8a686c6a443116c8c5521f9c2621d490ec7d11d15016e02d81b6a43735043998f029d1709f47104cd789b63a2c66b52198eae1c6c38e85a51c3d485e32e8edea42b18cc2b952138dba48462c3871a815f06743208239015e02dc011435586aa2e3a907c7030ee1483686884a91b320ffc2738ee4a41716a453852098b160e321f4c3e907560dda683c3c1070d1dd624b8d070eea1b1a22bc67d0822115a903c20903fd317631d840697b70f1c8fc4b49844a41ba15ccb4916622f6c15c8bce969331745a482b716a1317616082b518b948165c48b1101c62b22901c67f20bd480633e905e831f160c160802f031d41ae014906b00d147fe0a191c723fb144c0b651fb82e23e1a8fcc58b0bd9106e20d8ddb205d47de1a6808ea3eb05540b2509f88d2427a51bca37172d47ce15d82af169d47c65ee8b53056a317a8f7caa7075a31d28f6c013003203728f5cf090b5e3f3c33986711c16155c6d249418d1a0ebc4a051e987de338286fd0df1a3d479e28c851b138941ae8358178a3cb05c42f84bb1976203d28f1c8651b1e38a28a3c17f228e06928f0c03923bf16340d251dd85ca378c18f51db8926123409a4e8d8ea23a328ecc6b1054943e616a90f8a027012401280e100d12b4604a82068967013c03c800901b90ede8098ad0829313842598149076d428e8518e609d6f1fc46b68eb6a3af0d241af4e3986961c3c2748e38a24735b43f8865d22461d828eac011036d474e0eb9032a3a3014c0f3807ca0274744809821715f1474610e821915d52b465ec8ad120253c9e2d88f26a39f0d4c18c8a0e8c131824100485f88b2217a8e6cd3519ad472e296872d0ea547265af82bb17d1046e08d812e9227114c48951c78e1e1dca75bc419082e12c475b509f81ae427c0b885050a1210942648164a38b0eb41bb51c39e2a354a8e0c33d1a6a35a28dfc47f1ce946f63008d0c8b9f17642e78da4a377147472a51878a3a461242bc6db09d2215a84fc171213d3d9e2688f669ec713448c3460b89a63d8a04cc60b0131370e2708dc29d37134c74d4ff9855a3fe2743c42f1d0d3ee637f8fb89f8304f47e04f358e1e3cd28dcc5cf0e3118361ef860c9aff14746bf9136a36f1b5c6cb51b389d246ca1e9c5e507a546d616586b10de146ce36b8d3ca3630e4420d51af8baa1c7a80ec451203946b62e7839b079946ae0948beca35311440328aaea34f178439041f780f207da568c21b15a1469640b8e54a3470dbc1b5840aa3431c9c3a145b78b6e00127dfc76709623efa8cfcccb0cdd43161ee90c4a33b13a46cd4f159e2a21ca030c061024e0532891c4312245466e13b80f6a33314746f4409b87c2026a8cbc63b08120f7c04c823aa32b09bc1ab519388aa150283dc09d20f5464628e8d30a31f18dc2378402a31b117c8c5c3dd084d46266628742a30f146424c51858e5218643a1428d850e0a344a251838bc60f32298c3dd0a6146061fe83f7084545fe3eb882c8b7f0a2c2df4dc780ca371a34bc61905161a5a8bec3dd08b23c5a8bdc70f06961dc26d5c3dd08ba36aa8bcc5e319c545de2358daaa2eb0e7c6e44325864a21b28b9c653134945c63968d6a9c371cb48ad8e1b0ed544f632180b5065a438a603c00d003e04ba222c445180d43d619690f49d771cb470445dd80ea44f22e9c52f08e201d46cb837d0d9e0f442e98ebb0bb91c26384876c870b0e1425443259bc60c923edc5910fb527ee18a831b13f545be18d894a86430114190516d85120d5a8b5c21d170d) (ReplayFast.packedGroup 6 0x2a1638184e9150a0dac8128353001e0084697812f0662128c2838b9302ba1db2949c36b001e008424f8c9525231b7c097528f89ae3552945c67f23414a1e274870715093a2626d8e889e971bdc7a54821965e0ac4410527f869249f60a19226a3c307b48f0435f869a0d7a93dc0210ada0aac00783290db204c416d527982de498e1a48362a48b05bc89651e38e0e46d60a18a84a25714342665123816601cc08b4ae195c2085c1088c0095c32bb41058ae097632ec429d50b78c6a42da167c043059e067a82bc4ed0e31213e1c98373109d3f8e2cb91b49e9b1a2c07782928fc314748f18f4c882b0e4c1b983db22ae1f8420a44b7872612dc8ab4d6f8e561d8c6b78fe296c32d841b59024a05b0a5c5c64e7da26e12b473e4b6189d22d82701c4dd1f411dee701877a9e7718ec35344ab83a62fda20cc1ef1e7607e2185c97506161c544b9905712c625b432a8e1310e221cc3fb8d8f2246258480c9235018a25a421e902d083213cc2555123860244b44af505786161c544b9896d1c2621cc6c784dd1fae285418c916912ce25ac4b891b712c93a5613e8e4286170c2c4b9896f1d2a25c482b90cf862a257a82bce9512e218dc44988950a5e415c3ac8329233d415e23b86370a5e143c39784030d561a9c2c590809d2b11dc31b8893112a14bc74a86d91e8337dc39788371e253a566da89450626257a6dac5e10d550c2e38a8973061625b444a889312e225bc4ba89671b6a257c36c84dd1d2a25a406b846b1e82415c25f84c90996372421287190a0a143c895505782ca05ac28485130eae0ca41a84f418db2050c6c681650e36142441b4db592ea146c26e8e9512d236d418089609b6b035c26e8143246a05944b1814f1b693a5686788170e56448a185c715061625b44b0897512ce136c0a186f70a361cac1a2905710d225a422180d712ca05942888d9c86171c544b6896f12ea259c28d84db0df21cac1a188690886259474a830b12893c3643887f71e191c564b987151e82351c0b991a68e2b1c544b051a7860a258a896c32906c91c564b987152259467e18c8962a25b38ec4ba4f7389da3842776c3930872194c7768eae94030c3c18c8a009b1b1b449314c3b8caa281249cc67318b124de4b88c8712dd1c564b9893712c605cc1a4885912721c540998a03868a2d6249cc32923ad24de5018353127205c47b9893704f630ec2768e111b193dce49c817112360c643958e1d067e25944b89017085a119c4b480cb24e1321e2768c358e0e469a49cca03028630d467b83a51a8e14a461d8dd31eb612cc5418065063224e261ac16502ae07fc61a4c3b8632282261acb81162209145c44a03940630d490f8962986b05cc1a48f72940b0cfc3958e429407195433c81430ebe14a461a842d202e49e44b1833f04fa0c645028cf71406057c0ac84eb14a230ec896919e940b114c21c8939213e281261ac6550cf21d7c93c8963067e09f45c4815f190e491461a52798a5205cc2a592451749491e19c8c72a457144420151c58012069a8dfc34b0e1e173c3b64e5d82e62162429c8230fa249da3bfc393085e09f432b88530efe39727dfc4ed234d344e36f8d129e4735b43f8865308823efa67bccf712c9390e69a876499ef3d5c67b8f229b4300f46d0813099ef19e467b85290c9625cc72189669e473bbc4b74eb39d8e0f6c3298f23245621c40718eb2a24b119c2a650618ca6185c6514fdd82e246fa6eec6ff068e3a1a1d3c4ed1bba11e42ef8d710a4a1c6c26383a69b8313846e04f95869e434a403c8070ffa44ba7c0c5fb224a3bca2cac18102fe07c21d3c3cd248e16541d34f278faa3c9a7a9c4931f293d260f5905a9e2f14bc7a94ef58e0a17243904e4985a22ba2702c7050e0237d63558ef50d5117fe296848d204a1b5c252871b1a560dac2c58045180e1c14380811b0ae6387c2ff4cfd8e5e33f47c04cf38ac21c4415482f497e305bc1b14b7f8a5a13a436b8e4896f700a48e24b7986960be25bbc4e90e412dce0328393019610ec07b8e050831173e38184ef0b9e1c825b8c47108112da6381920f1e921db258ccbf11632095c5ff405780ae05b238ac71512bd2d8681286d70a5a2a3c6fa4b238c9a1a8a386c1b520c61c3472f43d782d605a426585131f1106ce0da90610366158c00383d6961f118c78b4a7b82de3b5a3bac4dd00c609dc21f80cb01ee1e5c3cd87f1103a3f7238ac12912d517fe2ff87528d5b161c34c864686f30fec73641198b163b92018c1fd006229ec9458b610c1e082493d9279007e2dcc08c819f059e4a1a08cc20925162d84307927b24f200fc5b78b7324fa2dfc2bd803114f606f408c884d059e16342cc8b7b16ee0eb434483790fba20c438a85c486f300a41d68379238a12541f381350032348208cc031250e29ea018d28b16c2183c104803920de2dec2ba927b16de49e45b9803103ce2da41258b0f01f63c62018c209007249f45bf927b24f241bc5bd8ce3033e2ddc15682c3059e2dc459186ad0062125c38a81190eea33cc1d483e716f2042493f528d802202e2945c21317014a2601d8f28a50f052c5915285925e027c4e55283974e1c545d04ac3a5062b0c1058ac0a507085c1068b60a5034a045648b89041a2e02940c209017d49fe104927b017e49e293ec2d11ed149ee93d821b042a2dba93dcb7d041a)))) (q (q (ReplayFast.packedGroup 6 0x4a44295908883ef0d1c701413783ee233c62e81f7115e04dc12d84db118e10f432788d30a3a14ec40b8d6d09d6235c38b870f11a6136c28e853b1032355c8cc8899118e461444a8327001e15b4010855b0ebe1ba409882df06360644448475f89b6231c469851d0a7620646ab9185112a466444c87170ebe0c9c0c8836502de003c1b681431a06441c7784717801e008400e80171a99193e21e864f102e3982327cd6d09d647dc46b44eb8e563b0a12dc8bf026e231c09b8c5d115e003c010801d002e096c27190a719923b6c469836b192a1ae429284e511ae1bdc763886f02e6204c2a3864f0e2e22b4236900884b712542b681f70ab613ac39c86e90d7a04dc45787390ad2156c12d88ad0c8a36ba275c13718ba07dc45788d304b622b448184eb24a9240e1b5910711524024647425b801e005c65d91071152402421c8c9708ea2ac443d413784b604dc45f454d86d60dbc2959096826f31741b5800f06de005c2a685170a36147409b88ad11a621ec846918f212222a403c832b172915364578c5d0a9a21ec21f8569003a005c065820701ba240c3b888d692070d3458b8b1f04862c6a2a6c36b0a9a22a47ba875f863622422a6c54d165e235a2a6c4370726153209bc51b0a3a22b409b88d28a9b1bdc395875f0cba13cc76f425b98ba07dc457856d0ab6096c0ba8f871f0a394423f8dd310b214242a686e9097e22b40ba8903120a243c76d8d7902ce1ca44888a19066e3a1a481c8a906d610bc1b98c8b0d7a234a12dc367001e005c03c825b18ba240c0b9800f002e01e41b58021003a216445490a710f60dcc0328a809207240c443817321f906ae0d5826d17d50c1e0078021003a005c18348fb8d7a0f4a1b3c36b001e0db400b84eb06ce11e447d4307860e429242ec85d1031353618690a499930dac0078021093e3254372812e956301e40328ab0991b2f9c58482111841317645281f715252e560328aa696d70dac7348c8d06e622da549c319119d29ce19d8d4c94df05c47c24a6b982a30c41078c7a94d31f0c48bc3391be1240623b80b518b923ee03b83ce91b7054c00247e1872610bc1ed92168ee31bdc3afc72b09b642f2278c6f71d0d10361a791fe87a71d046ab8e2286cf0dac1b684eb08f2460a12dc36b001e0dbc00e85271b8a32ec23984e51e16100c31d80b884b30d3c705814323f907de457800f0ad2007400b83670ebe037c206870309e21f8421f8259120214743b8820701ba032c1e981f724e60d3c03c825a83ef3954411879d07a603dc13f88ff0ac6005c0dd81f687a701941e984ef11f507de2f080df001e005c6b881f687a70dac1b6805f00ca0f4c47d4771915e10fc72a88230f3a236c03180cb2335096648b875f081a1f845b58a7304b21c0c06f800f002e01e4457843f0ad2158c53481bb212a121c338877118ee0d645cf4a698e0615b4010834b22f60bd47e782a906ba23661638ed884b31c0c06f800f002e01e4457801d11ba03742b18017036e15a400e82070ada00845bc82ab019629ac5348a6f05ca09643ba88d894e71d7c06f800f002e2dac03c840d115e1f8421f87030ad200742b1855b097e2e543908cc90bd61a7410380dd036e23745498a7315392376032806311b933262068703172a12fc39085690ac617843384b6b881a1c0c5b58b95869a1dc25b5c40d0e0635c47e748ed89de3cf2278c40d06ce13c4452440d91da10345b588d306d64094194927b17170d241ae48ed8fc21474457875f11ae10fc0078021003a005c78a90a50ebe235c5b580df001e005c8f1834909de01e445480651ce523ae26e8cc88fc3245c45f440d915e0d9c48b875f11ae2e540078021150a04bc45f843f004215b41548e551e2a20646ab840d11da49fc475440d86d61f846be840d17152e5648b88bf11ae234c457875f122e2a141b590251716226421f8e55102e35b484391ab172a12d47514b958d72395440d879f09ba0dac1898dc11b9e2244454805f1cb52e2e0078021003a005c853475f8ebe235c5b5887b165f0d345f8482190420acc5974b6b86ce22923afc367114a21ec3af85630ad219dc457865d068a05bc5b5834917292dae0b7865d0ada00842b18017055606ec7908b8b05ca2daa790c00f0042007400b90a495c32b845e08bb5041a2b4a78acf151a912a1645f851d1e41245e1b388a502e622bc1b388a51cea10b42768d3b24ce003c010801d002e3b6c8f18917214a235c8308a851f7222a2830c8d711a60f9c45785690ac6156c336864520c2231a933c367114a22b4293817319a9245e3958729122d21de19d88769e4314648da4a8588f23cfa1b3ca8506ce22ba485c4ed1b8923e609d8f211a9121de39586530ec90d9e0078021003a005c1b391b511ae0cec9338873252a4a6a1b3d29d06ce23e494c8143250e242c43b9223122123e6276929323c60c1447c529d801e008400e801711ae4a7494ac4ed23c64a5294ec33b0e524a6c439902ea36b0dac0078021003a005c853902511a5103635c840c950b0c14542800f0042007400b90a511a641561a78e4c950b0c148da8a852536219489f86b90f9e1c0c00785690ada008400e85630ab6005c8528143069e0be482a8e8b1db2231a94dcd8f142a22fa8dac70309da46d494cc00f0042007400b9294950b2a1445b5297903e44da94ac3052149) (q (ReplayFast.packedGroup 6 0x2f966398be518bd3cc639987351af63eda774cf19000e3eca755cb1d1c73092c5fc4d9f8c76355605a8408998b0ac45eb4cb7889233147c14bed9712091c5d24bcf83620be2419c0091d551b6e27485890db61c62413d1890a750d8681583611a2e20cc3968331104e2fb44d484dd114a228438187330e6a1c942838d7f1aaa1ae44d384e90e3e36447e38eff10562f3a5f6c8a511421c0c399873509da1c8477f86f18626252a1b0c6f110660d8476d879b8602265a378c34b1a2e1c0c921917b0e66435c2d783610de222fc6d28fd9244e32dc00580131066209c71c89dd031a200c3cd91bf1372144c53d9061199e24ac85789e68de30d2c92187330e5a3cc483f8ee925261bc21b0cd170e061ccc289850f1b3e0d841a5917b2486435c53d908b02863d9c8308cb702da107c81a88c7125a002c2e789bb00f246a21b0c8331b3e0c0468b834d241e1ccc1528833104e226c4cc889d205a0d8433386c50252247c4c9843f17d940b64ca8999113a13a484b4d63852e358a6cfc725104e20cc26e8d551a2e1ccc28991371afe207435c88451b3e0d349078651212224a453d816f054a40b44ca509188aa09fc72586949b3f1c0c69548339a2e40ac4bc88971132173c84889830e061ccc289834d241e194441989851af6199c1b090611fb225fc48e816d0eea3c242599095128d20ce44b8d17205625e43818899069a483c41981330b9e25ec41390911306147439987350e5a144c29c88230f3a367c53d8143123a05b4857c0c51225367e44c8897054a25dc1848341128e2d646348eff02960b9438d8aab17f62ddc85743618e664184152834d241e35ec39a872d0a2605bc71181691f160d845688d9f066a02c48885091a0563b6c4bc4d17a056345c84889791db6260a848cd1721223b6c85ec31513d14246815908d862a26b2797c129134d345e413902b1a2e26b471389789a2f4244413908d130e3cbc26e87330e5a144c392850714f624748a0881b0c621e7c84590f11a2e139c4bd806508a23b4c6a1508b86961c3c8455091a11a261c1868976a11b209c71388cb119e0c4c4ac830113361c3c1a5873321ae06c46d28f2f09ba209c28985071afe1ae453d814302da0bd465b90f11f8e002c25484e71d92166487f5061a2f6199c7b3c34b0e1e144c53d8143211605b48f68cb69e5f3d9c4c38981104e1c947974f6789ba209c3928e271aaa2782413c72d20c2209c79ac31513e9209e848870f211a1cb446888d3205626bc8308733241e38e48df907f21ae278c4df89eb0b5e3cd441386b90e36176c189895a904f1464094872d0a263d9c2e3881914f6209c4984fd9897e3f6469c50979af61b6c6cf50918e5a4184847c30113394236396902b069a26ba2c4c58b0b123642845c14305e920ce289850709d234ac39085a31065422615d8bd0a0c31cb44c44c1f983e1d0a815d02b20af0c3c1828976a0570ce4396835306620d3c6394ee98e0613b47748fd98b121c827e7cc0723e13eee7848bf89f7340fc8694f85846a3db44b94b318b26163c5984f718f861f22760c4931ee1390622d83dd1d82390274cc6171d323e0a58fc389163e0e1a79ec0eb0151341e2c58d069e5b0f0c74e467f8cfe17d41f786209e5708246134f218aea188278ac1e720b93c2e3ee883b106215442e147db80761f6a0e2c579038a167c2e14eed821208e2617c5870d3e17aa5ffc04901ce01a25dbc03d23b52bae25c851495c730bc575821517fd2b5656a8217043608345db4ad595962b541058ae29597083c10c8aca98d70af463549fd862e27f26f0c5550aae19ba5a8c4d31bc12cc68158b31057a2d42773c02501da01a2685c70b1a153b0e08e81309cbf0ea45cf4ac38a8214748c449159586245272dc3871e3a492a728c6bd225d217e09b836b09de179442f488b911623fc13f8882911709f413d888a9c93023407f841f24dd250607889409c4705bc7ec4e1b830247aa6f8cd031c352e7e0198b9e91bb06f446e4ddb88e2448a1ebc34d07ad0fa62be83e89ba7085c8e948eb8a3623aa1bdc58506f5371e38190568d5b17ec3564daf87c648ba6b3c03923a105162948f5a80df051403741cb839604da606c2311819215e29588569a9b422c09b4d03a11e04da664c27b04e2258a64bc52f22c5323e26f8dc69917001c877406189ae01822dfc44d0b7d317605a915897eb13648b449fb863227ea037c06f22bd0dee019837a8fab1d846ed926880b306ec02c87d496ef15542b087050ba22ddc3784beb9712077c5f581b915052fae5c481c716d92eae01a8f189753392493a4b9f8b0a3cb40bc4ac180820e3c1ff8fbb1e512a862bf8ca8823f0b1c08f8a9a952b0c044cc41e58432086c56041cf9e56316a0e6c1cd03ca07840ef8a94839b071c0e781cd1541076e0ed81c1038e073c5e341db973e074c0ed8bf4973f2ea40f08baa972b180468d4b1f8aae3d72558d09b15612c5e2bf9036956305a40ab81fe9503050c8814a19867e359a488c47f173d201e26a848b0a660e4c40345bb897a397a142c5bb050a1a523fac7f510de3bb2487c36b001e0084097910f094d24160b783649207197419f876691bb23740338884915f237443e475f82ea3e1a327c52702e23352275ceb7234912b628d83db1dce48a43b08817095a14ea12dc36b001e0084274852b1b22) (ReplayFast.packedGroup 6 0x4d42968132826b047408f81870652291c3a9872f0e6243c409a82b317a62d3410d8205159d04d655e820515ad047608f818706520af4572811d0432085c09a8a4b176e28fa09ac32b0a5e1d4455e8b070122348208ecae506560ca45de8a5321e204742b38a4b0ea214b455e8f5d0269292e525875295cb0ca43978ae921e208645de4a4b86561d2c7f48b0115c9291e1948b2d14963b041598a46965b1d2c0c3811f06563fa45808ad995b22f341068bba96031d2c1958be095d30ca4397874b21e231aa52fc7510e963fa241ac037025d0b9e1738c88830f0cac41a411f865620d408f86ef0e9a297c0c38f99166d2ad67608b3e830f1bbc08f8329030e0a9418a8bd1236604a44a94a5f956a0aec7fb41878e9a061a41ac3131289047e19586ef0e9e1d240b7811f128a45a40e981df149a37f4545411f82de0ca419586ef0e9a047c15782bb106a2cb404880b900162a6c5a7483583f6082c5a2411f86561bbc3a787490e9a29348b48b3717ce0ac41078bd51776047c87446efa3920bc615e82bf166d0b9e15e8be2854b0a5c0d0835906560ca46c5883505460a9400c800b05ce1294178897714062652178c35301e60d0c1788ae085cf0ca41738301098b0c344c342f182de02e2173c32918c225da14bc1a1068a305c3a687490e9e0bc41ac832b06520a5c52f8c3914a230943778977061a0b9c5fe8bf3098a2f04109821d18022bb4048816f17c202e45a1814b006a2a7a262cae91cce13140f38c33186e36fc54f83ad12f51bbe52886ef1ed62cca14bc96112be0a5c6344a5f982e1d343a4874f06b20cac1948a5f18da32145e5821b0432155c5808f4717c52f7e10b821b17bd305e194832b06b206841788c1718c60d0c633895f196a0c345fe816f123a0c2414589471db2261265ac3590342318c1a18c6898cf0d646334c6386520cac1ac81a105e2318c60b4c6799120acc6344c6392c225dc0b7891f05060a2c4a489991db2318618a899a982f3fe461f834312ed2cce5a182b118491bbe59986ef17822f7c10d8be115f91bbe1578c2504323192178c35905e21d243a781a106560ca43774be182de3af25e8c9870626256259dc143199d1bbe93e86ef068a2cec8674b5796ae2f7c5dac20b182d2d5e1078fa29697165c7a34b3b98da297c66f80c3818607fa599cb3321122d2a599c2af05622cca377c971130e07f41a286ef18160abc1588bb515333dac59e42f183420d141948359167637dc4c382f10ad730f41598c2485e30ca41ac8b3b1bee261c195897105e2319c15782b117c22d5c87b856b1906083c1008c1885e30ca41ac8b3b1bee261c195897105e20acc15e82bf16962f448c18e67109a43dc2b582cf13c231842c68cb518ca079c63189bd041e08041d68a989bef0d640d0832b06520c544af8345187e36f60b78271123913160f48dbc8343023c1ac8329131613140d086c1133e3e7459dcd39244d1b06180898a83430ca4047898b0342362c8c189e523663e720d0c6c10652394c262808f11ae262c195897511aa0d648cd89e5034227dc69c871b02523be425e84ed09de27b44e091a505f216a470f8e83139e37dc4f981fd04e62cea8d2d1a513153be669e8ef90e3906860478329131613140d0919b23511b06194808f1316156487886c113ca466e2528f9c8d830ca42ac8557098a023c46b898b11aa1b044fb90d323351b06194855921e20684262808f0d82262a8d4c9e50d831b048e441a1898a023c46b832913160cac46a81a10552002c0d3819f0aae434c7ce41a186560ca441a84c5011e262c1ac85590e1606848d591a905f146ae0f4871b1f3946a62628329011e46ac4c54e5386520cac72991a8a35734e47cec31513ed0a9615282a30ace3e728d4c4c50652023c19581ff001246a40d38557040146a64c5883310411bbe66f81ff0402025c377848d0a292d1615d8b3b04262d12262c329011e13144fb831513151316194808f131613148d2c301133d131604786d713ca1d343a4874f06520cac1ac91830989466e189895c967f047c28a44c58e0e1b5c4f2898b12ea07f4262814305ea20f40948b2d967e2cec10c8b2c898b337c0ff8019012e2a6c28a84c5244d463e0209208a3071254194813294071254194813306b204a45015169968e3fe415d82bf179a20f462d4afd95fa086456951639fee086410b8b088bd316342f44d818e0649322ddc5bb1a7533ee22a8d81195515862b08cfa99e711547af4a819f3e050c0b58a8119e629c2691c3611a45457e38183610ed9456629584e91b21448e2388643080d3a160658e848f5f15ec3d74d4b9a963522820c3432081444640f8a14a21f09f44cc510781ae044a3f2c3dd0fc91a3e224868ea20705c46a350ff89da2bda877c3570f921f3c761cd6d1b1e39f2659c27b067e48fa5f4c2af05662fa2614c1331d860b62047c359011d2f2e65990e8977b2ef461482af17952ef615e82b3177938f627787031c79435e2618ccb1b59434e77f871aa16b119c73a50af809e107c0818ca8a0bf19ec82f50978afa00b41bb4eb58cf63ad2173c2e705ca3092654c09501b907762bc81dd1951424636486b6a11714bc204506180622b1c5be821116c940d62978404a05b07a481f502b8b2608bc4264fed9fa62a9a7ecc34d02de42d27dbcb8906b230c27b3c31d1fd9))) (q (q (ReplayFast.packedGroup 6 0x159c288835102d127f606b816502d614441a8856713f7131c855401581ae2134235816f022a044c01a80150583035c0118fc1213a3e9200ad23502de11ac06b8113022a00d400a88970602429215ec17f23e2225a158c9fb13fa28420dccbe917ae0af4637419f83722512021c16f21260ac44828329011e010c51f819f16ce2e348ec8d8b174e0b04595419f811e3fba021c9050652010c0cf82cf00722af2021c905157200e40218abd811e2cac0a58a82957324141948e671eea2ae4158808f034e43342c686a30d562af46b38103011e453c0478b88957b043c78491669573241419482b1007e2a447a38f650b1a1a8c3558f1302120304008881122cd2ad68668f690ea92a6656083d09517001c00880c08b3f012c2cf8f96909b0dbc426456f986212ae2b78c14849309245fd824317dd092612082491835071e0e38c091636095c5fb41c7963a07061228c148373071c54c81b9038212aa0e3cbcd03be071c54581b917592aa654c8bcd03be2a2a54cc1d903a62a92211c36d06de108c09b4a5f93d2294e186899694a33a9c66f8424949f23bc2b94a3f8652085c4af4a3d8a3e2d42509c345141b0d044cf4759904a18243ac4a038d4e168c35548ef8a5a1cbc3678756909b0db42b38136907b06147e788de902b27a418a8982856305bc15847b9821a4784355474b82223e9c353456f841a2bea2b5c50f2046387a251cae3094615ac1068af88ad7304c251c21b041e2b7a158cde7225a0ac41b2832b09461d2c2b5856f00e241bc0d386ab0d4615542ab846b0ced15be2b58115021e11ac7a385550aae1634828456b9eca15ac86644a386ca0cac158836301be15bc2518b891622309c3dbc25317491d4600c800b0181187e54d82f685630ac42b7c21706c90ac6849856f21360d941948e6717022e245f68b9d04822db481f902d05623dd45d08a83075a25922b7c36301be424c84d84a386a619e439c856f16ce2e045c481bd05260d943dc87b70f4e20540bc824117da2e745b685af06d6060417782eb0946187c5d1456f928a2d9c0e98b88854315bc385802305421ada3a5ca91033e15ae01c810e89471d343a584a28acf11ac21244a38d6e189209acb5702690c960188b7c842f023c1958329064a20941c7907503cb128c0f28b65042e2b1a251cb6322d62b12192c1fd011e2e02105cab104150b9e06b90c6841707f4105421395aa084a15fc1ff2136025c0b242a58dee0a5e39581fd068a0c946f6420b868a2dd20d0c08f06c5047e01c906f1ed21c6a047c32b0652023c08f884d052d047e0d0832b0416047c194808f1cce0d6415282bf140625aa15fc52d057e128c41e90dc8417082c0d042bf8a5a12a2158c03903ce067a105c20b023d09761388c0884170d14047835906560ca41c782bf0ace082c12e82e711de0ac45a58af4857f0e3c1ac883d109a23bc15f856b0ea123be1c788ef057f306415f8b3c91df15ac173484d909a15648784751841a08545a1902b187115ae2b5820d057e30f22b5c2bf187a2bfc1078f651905159e60582b305622a6460c438f840207fc2ab91c484bb3dac815856b041e0972173cb431572083c7b28b5484bb31941598c828417083410a856b0e9a30e208fc32b0652257c194820b1b7a047a105c3450341047e1ac8c3e823b1c1c69c82f8811f0cac19482e712be0474047825d023e085c105425d86b20cac194907518d9082e047835906562b8451e8a5f147d023e08e832b04ba023c1059075184208645dd420b8416083c5f3408f84ba04741738243065620943a68751011e0ca45278c23160248345a0838f183a125c1a28a1284bb0474195916311de20940c3c20b042e2b9a08ec11d06520d642b38c6c823b047412e81f9030e159c52a832b141a084212ec1870ace023c5248c0904ba3162506ccf5141908461088bcc949317ec34c8d148acf061c3a5875106562aa20c3cc570ace061c5e64213991a084c10e8bae84272b341098ada8acf159c5e68c090426315a09ac1351781159e195907485cf29441958a4905ce316c166916885cf2944524856706b2294c15d82e704862d041668c2285cf2d6416682e694a7159c1ac8bbb04862f8a528c56706b21ae417382bd1fe929262b3835906563fe45248c690486303a524cf67055e2f8a2b3c32b065207fc10080190ace0aa44198a47a3e6331459b48f1868a09c461f48ef86562b648b18a4d14bd047608e81a08bdb169c2f6411f86b229241958ad315c2297c5ef411d86b204741a28be2823b0474195832912be0474194894703a6047c529811d038207643a5874d0ea20d64195832911e223bc5288a47153d28360838dfa91df0d0c47748f18ea20ca45db8b0091df48341c781cf17ee2a944788a0d11de014c083803517562cea529c11f0e961d441958a53156a074c108cc0904222bca55ac1d3155329547f44a53823a0ca44a34a4b98ae061e10e8af2823f061c1a2835906560ca408f8df3149628fc05f81071b46294c10c8aa902962d52529ca9f02962d0a525cbdf043a30e208fc35906561cc45258217023e2bf40488cd0949730e410e8213147e08146004187830e0a5414b4a47820e37f251fcafd15d9061e194832b0e921d3c1ac8bd5068a2ad466f811f026b30e41098c00823f08645da411d823e04741668296823b04745e6811f0652) (ReplayFast.packedGroup 6 0x2bc4ca8a11015e26540b388b113be099c4fe48b386fe3f62133d1f713c614741a688b3116e1c0c8af8f890b9e26dc2278fc51032355c8c2903b12d502be05789a71162277c0b388b5069e1374726929713c502be45889df02ce379c4f188b3116e02bc7118a7b203248d41bf80c513a228cc4db865707263d3c7e240af925222c44ef84550286059c6f389e30a3a0d2c38788b3116e32ac40b8819104620743d98d570f3a21148c2896b13f627848cc8981064e2de417a81a905360a7418d895319e2064413f826713a202bc4db8a8b1859099e13f84550cae032c7e580f504ce183c82740af998245f43348fa7015d2a2e13f85b91226098c34a49fb869618320b3c9e51162277c0b382ed1251059e4fd89e51162277c0b3921f134d059e0a189e50e5622c44ef88b3116e0d2480c923502de38b40b380c513a20dfc1a2843d24e226da4fdc4dd13ca1cac45889df132a41a437f8d49060a0c044368873134e26046ab8d8f195624a40b7924513c614748c2886912d610b421e80b5220e2742429c853226d22c64fd89a711622a2c45988b7069e0b0445a48b193f6269c45888b586322782458c8b1116a27ec4d389e52446278c54584c3061e2602545c99513f6284618289a693f727ec4f1851d116622dc26e8a110692050c55c89e50e1e3e547058a8b1b5219443338d1702de274481d853d1252032c5bc896b102e06a40fe82710f66099a55cc9fb13c62ae471289e0957327ec4f18a1106921ca47a88bf1136e24a480e8451102e35b41a2902f190211744e84a8b86960b02508c9fb13c626544fe8a01916622dc500834d058128064ca84dd13ca41a47d049fba3ee27944fd89ff86920d145cb808f06b927ee4ca89fb13fb0c344f049fb8c6e239c180898091e73dc419145318a623b5a474d24f10cd237e3538a0307be19da371c6ff052d1b4623b863b12024084355432583fa0c92306d03b22bd17b61a78f311c15130e383852f1a0638446c686d9097e42ac2f640c3a2e20cb48ad86d10dc61cb468186370a5e37c46bd84c31bbe0f7c061860c907b1b648ad483786c23c0a41ac62724291fae05b90b88f732a1c375cd1d1fbd1986215813688df11bc88d461f9c0a1c6a2f6c8370e3514c62898e0a894311dc6da4429815a12821f8d0eb23250ede22a91c285df0d348af42ed9c2e32aa160ce4722bd0af61a7907e85731ebc8d042b1864e3e3a0f9c2ed05de3c9a0b4ce1510b5057676f84f91dc5035632987270a46185c1ed92290fd6216c1f840c18a4e357200ac46b01ae213400a8169057a057415882c101aa03047da81f30d32035c4268fb503f107ce06b846b022206944268531084e10a4282850f07c602c459885730c9a1d5c35891f08183060c15c80c1020e3db411a883c8183003423581f302221a642f085310aba18e406040d588d6035c42682bd02ba0354160c17f1eca3ed408840d582ba0af406b884d0582050c06a81f103de1a647da89fb1b91035606b82c102ba0af40b4816f002a213423581811f6a035408881f9016234742f08fdf0f710b060ae80d7034a0af442682c103023ed40fc86991b920e840dd42c183e207bc2f08fb511d20c34479415d857a05a40b7815d05821a6483183b713fe251a160c16f08d6035c213850f1f7a38241a842b1825e20d401e811082bb0af406b81a502ba0ac434c8947076e06dc82e800721c22aa2158c14301ae06942358427197e3724354850b0976131c1d085870bda198438e41a58cca45d20aec01502d205bc15e815d01ae050c426846b034a37242b386990a2205b416083b70562223c6fa86af0c3d0ac638d82b0858306dc1758007025e43848f841a582d205741d08143098e12ec0b786610e3a0ac20aec169057a05bc06b846b0582258c31a81a51f7a109c65f8dc90d520574285850f0976131c1d0839f0bda382438e866101ae0d447de4661953642620d2c9630c6a199434c894b076e06dc82e8007034a2aa21dbc1db039a00e487042c1802a0af41048cef1fbd0af60b48015057a0b0423586a7076e035c235811111be19847c785b30dd5237e01f91de8dd71984332816f01ae11ac7c789fd128a28444b181b704ea2c621dbc16f020e47841db823f128a258c13a8c3085830af40b4816f002a035c42686eb020e47841db823f05820c3c4b146eb802a1bac0bf8183176608dc44946eb81ae11ac08882bd0bae213446f81e90dd63d1a46fc0d708d6044400a88df13fb08245d98cdf0b66109a46fc2bd0bc2035c426846b022205a40b780150f7208dc058867508511ee650089628583041c7da83b7047e237a15cc18502fe0ae215ec46b0d5505a606b846b151605a2158c30f056105a623580d7109a0b0400a812f030a0af200ac0d70f720054235884d13fa05a41608a8b822a00d40894a47909a3ed408a49ff861e0c044ff46eb81ae044405880ab1f821baa508cfa507ba2a2a3dcc01513fa05a406b884d08d60cbc19886390f723f0c7de80b10cea044401c82388f73005419783310c7227f40b480d708d605745088a47045a1ee40884a4786a219d419783310c72213411c8107016202ac09780d5074201741758a471552251a508c63908d61a9a4fecebb066105a600a816913fa060c0bf832f066218e411c49fd82fe060408381ef11420c5c4474169802a035c4fe84c90286)) (q (ReplayFast.packedGroup 6 0xdcc4e0484d84820914123884c97fb0d144d84bfb935a1af44d34bf3861a26625f6c64b17c631ea5f4c52323412f9e58e8fed15f52f8e5f1896f139218744f84be397c61c5430d89cc97c718647994205848e31f2020ccdf08061024020838d0aae081247dc6f70e4e23ea5f0c43324512e460188b90979b00d4778421d84122f34579821d04212ce61208b388ee31d0c3b8885a944f38cc72846b58c3a2c2209fcfc70d6a04fc9134a219442289a5efc27f18612f5e1228b1c97ab0f749204bd397f2092c120824d163a30547d38c7c8833001c0c9841882bb138437f815c97a30d1459f40d5886603520aec65307260572510ca3314412f3e1a38d5e8e231c445e7421d99de087462b4bbb83220cb45dd484d98fa3eec58e41cb826e035c42681ca9797366c6764bc588ee18dc3524bc1816a454a17dccf102860bec0fc8e6b1ae92efe096852b07092ef66f08acc977730a487a4bb789aa1af424e40f78cae03da519c44114652ed657b8136895b10c42564bb384363d325d7c6dd20212eb62ba905e975702d48914acb84362b2a5d4c0fd1e310b3e1678ba8947f0cac51f41dd804e07725cbc3ef212d2e5607d8baa971b08a45ca4b7d859642ca1d3c90b074d0fa601483e896f315e46e949a7815e269a1bcc04106f12dd62318dae96db198c32f8667026e15ca26fc4df1da52d9e2aa8bbe96cb1b5c91b4b5988a6323a0d9c18103652d5e67e875496ab167475a40dd82d634a406e4ae59a120f52481cd2705a6365a27dc0cb09f518d632e8f0d120513ee32e833f04f62b9c5728e430f9212c427d911489d710fc32e84ea833b18d40ce466186da0dbc33046dba04a0dac25286d70a5a13a43818f050e5a472c36d87190bf635146c59091180e15ca5a8c4771b3d06760ce8238968b360c76c4b4389d21b7c6cc4adf867e2b7a59dc8230fa22b9a2c4c43116763e421d1c6df1cb2162459e433d867a3462068ce01074500560688014967f1974786902e967b1c1c38f4b3b9df63952571c5e115c61c7a12bc25717f12cce212813696631c1c6964b2d88e246b22a3c9530a8d1056269842f08292c666ab9252960f1c9c9474b01a3ea005257fc5091b612bf631d847718ba240435285df19d52bd613a8f1a95db1c1438090b695d342dc11c4ae7867e361a572cd3512052b8e382816889ff177c27f4ae18bbe13bc27f4adf84f643ba56bc579101d1066038841895ab3c8c3e4410f821e331c0388fb51d0247d2569c52f1b292b3e52a805a959b149c72045b188b639e202dc4cd0b62016a3f9c7f310b52b1e2288dc28fff16d43ff449d9ec21272562cabd13312b0e32a89989583195419f87271d292af632a833f1d292ae613e8f1a9473178c8994a1186c2382a500cc270586084a317c6410c5d27fe13d8f1a93fb019421d8aae85f70bec17a8a1103f10e76387834f210905060a0839c93f7007c38d85c90baa35046d28eb8877f356489b401f830a003400f817f02620b72135c3bf1e4d06a602f841881ef032c220826b01ee1a540d4805f223d254e284816490c7218c34941ef9dda07ba132c26505ca0c7a433c6431be5203606b918c8fdf035c5e245bf84fa185c60f44178c6a175c35543f38b7e1fbc1f940f58cae11040658693082e03d43078e348fe735b450c44af88a61fd431884ae89e33e0c90e8866895f138c0328dea80af14c41a781430e1e11b42a18e0b1f2a144c02b912a84cf1c2c17a41698bc2064486a414582d21d0a057c26702e6254c77789b71db6279405789c50e560d1425789e31a8e051427844af815e2714133817312a6148c25789d11eb642d428489e11af227f2257c0af138a099c0b989531dde26dc76d89e50e560d144fd8929088e14d41ed80cb1bba3a1c74f8995095e1fcc6bc814f101927ee7ee909f09e3278427889d092a7099c76d89e502e602bc4e289df12a6278c2948d471eae27844db844513a2427c4fd892892a7099c76d89e513be02bc90989c491e71bdc22686170e4e148c75948b7800e496a434cd23064e42fa2fec703203e17f2242d0b109091dc66b68db284cf277426e80af138a146c13389e323ee27943958771132a41a447986ff130221a492289528ee347dc4ff89e484cf277426e8771015e271445b89951402277c7eb8267102e38644f248b793ba13743b880af138a0d2445b813313020bbc4f28a3917e23d4449489b7012601946bf881b0d720bc43cf871b23c2373c0a38a78916f277426e88b69473277405789c513be385c7eb4953889624a23b8c0af138a277428d89531472278c4f080431252112c8fb877113c928e64ee8953147202bc4e289e313be3f5c40b8d6d23ee2ac670989e494230a6c7da495393ba28e44f089531c4e26024a9c9fd116f1ca405789c506922fc481d892912d6112c30e8ac28ad7117478b8a8f0ad522d655880308e131aac201918f08110a967988708815f0f9c0578953116a0a9445b896b13c20c9c18a8980854b254c1f380af054a22d645a8eea854b254c1f380af13c222d45088edb1af227940a782a49517309c3048f02946716e41c9827f1edd27ee4f2827f13f528464f089fd861a26524fdc9e1136e114c1a28df892a70f9c05789dc91e70c044ca48b786ca0f9c05788b582e62772458ca9b18fd209e28e8729104d02be05789c482cf13dc27a88f2815f) (ReplayFast.packedGroup 6 0x86c0828367074a339c63a83c118f2078c076c0ed1a6a2c721b3c03d15f631ec3c58366820b2bec0128c7b1862086c5ee81d5245a03863d4879101c22c74076c1051725038e618803d15f631ec0718c7701d20fb449240e381da2a9c618803d15f631ec121853701c608fc8188c7511c2199424440e381da2a9c01e8afb18f630c410d82430a6e246c4b380e307de318458e8c750912120c8078fd081db00f457d8c7b1862086c01280eb01da249448d8c7707de319c11d8c75074a0f0463c86890aea078c2cf892d1a6a2fe42318b1d162f0154654403d807a320401e8fd3163a00d46318c30807b30c401e810ba01600fc60a8c89021504668168da28217367c05d403d954e30c463d8bdd004e075410c8b170f521f743c3803d021630c408c83a501232ffc642403d817e08dc04880bb007a2d4c0a58aa69b4709045fc4d9b986200d40848d9b219602f460a8d9f811a2f5a6cdc537021208ac60a824718fa1a6c7c98bd69b331a6c7794d9583aa41ac0248c849b1b2f742bc8aa7009230c40ea802718ea47bc5ff906b0f123f7c3e390471b0f16cc63e4c178b0e1a7c3248ef30c02305c63e4d8583aa1a642f18c7d128a35ee1158c1c9a4315e40ea80270f521eac3c387c717fe411c58e8d2118f920b65ee8579154e30c40ea802709121a6c63e8c8f18ea47bc823882d10621e943c3817917fe08247ef8d67a37a2c72635cbdd1862161c34f8d67041231aa6b3c37918ea161429b869f09120e940ea8027206e1ea43c38bff163a348463e82471a3a30524a0c0350212419a08ccc3118f631dc64683e917fe31d458e8119172631e435580fd1281357e33d90449abb091c63e8d59848a090458e8bf903ce40fa6a0c0a10896029a65fc0250f221e1c65f80a09a6b0094070878d17fd000e3c380a1000601a268ccc151a322c7408182059a42081268cc24b048e2fe46688c7c996b30c457d8c7701de3464104856f20de403463c86a9196a3a9c0428b1c9a3334642bb8c791a5b2d245cbcd17182923861d28c610afa2e5c10d8ce70fba34645ec80e3107631dc0438b1d11c23052693cb7903ae1ea43d587910f8e34148238b1d18fa040c690c69b1f25346601680ef07d63d0c0544bd9805a2f641bb48e1879642bc63c8bad18f91e160f1882f0f0a411c0348bff18fa012c58e8da717f1172e1d28aa701d6339c63d859302fe00b41b88c7707a20fac054878f19ca0ddc2c08c7f1a2e3054300900d044a19342e585e311c244a48034d1784822fe412285a903d234565388b1c99cf00b410d83ef172e339c0544d0995f630c4075802d17ba2a1c0ea817920d61ea4001905299eb040c03d4c69805a320c67a878f19ca31a463c857707520dda634c699169231a20e9cbdd03a605e267ec08701de32d463c8cc7040919fe57d802d1862090c29b8bdd150e19fc3d487911a0a2c7467a902718ed33d60778c83015119fe0bc8b79037a06fc63c8bf90b0e372a332cc7b0afa30c410d802d048614dc2418cf5163a34143c9877d0cfe31f43328f151c7133d601c804f1fa207b403d4ce9821a2e4a668c1e72095331e2d181ed1c61331657d8025186203ac5ee8a8703aa16147bd80a88f1731dc01280eb048614dc10d857d07de02a43c7878b0f2633943ca877d16f619fc63c8c7d0d3a1204207841f163a012404280cc997f000c773418f96a6063c5ee48b183c6091c60a8601075a15dc823882d10621e943c38b7920262f7458e82251a19063e81e818f055a22c48f84cb5875232d265ec0a919d2480265ac3eb0aee40e2647c5911dc932361d783ab18f2046463a4c89848a321658e80fd1725320e1f683eb18f64a2463a4c81820e2e4a637c41113a931b61f6868b139131ae32486011fbd042e0858b9298d3081460a425182be09446394c67813a31ec11f83ef06cd3196493865d126531861f683ef18ee0f0e1e18c7498472464032894c81db0fb40764bdf98fa42bc58e4567925a01944dd40e1810a038405040ed81da24921b3cced18e9095e12b8b1c849f107c669424397be093c6308c31172605cc1b3815f18e62ff461b8f951f4e090c60a436798622e4c0b98b1d06ce159c6118921048a094c1258c1518fa2fe433a85af002206ec6438c39863224ba611c0e701c6308a2b3c07f154e039c2b34367963a30c45c9817308f20d9c65e8c77187203a4129887918fa0914125827504de30545fc89191236181c33a85af082e19dc00885ed0375159e49180671231093e632824f172605bc0af92471351093e6328bdf172605bc4d48c31163a093c1228253049609d46398c1518fa2fe44aa80990c0e19d42d7801103760d3c33b83190ace27a425d8c3498cb24ac6188c651726057c639827b06820d144d48997217e27b2632cc3112562c7407380e3154e2bec01a8c63817602440e04c29849a2fe25efcbdf185231860b88b92987b45cc4d84c29972605cc614892d135609ec6184c29972605cc6144c399242032c4d24c3786720d044c64bfd86722ff2619d1ef18f130a66188c2584fe09f44904c23954e497457d4c218ce631f460fc65518152f7e4f38bdf172605bc6c289a897bf279c5ef892a983b091c60a4c1b83fa258a5f3c1df123103a607780e901e22f9a60ccc7d163a305e12f8c1498270c644f74c0f93de194c4eb4c0b93e6195c4ed4c07939e))))) (q (q (q (ReplayFast.packedGroup 6 0x292468586d507ca0eec88c408b94b63a9c7ff8eaa8093091c0248c1481130dac618803d17ba439411a804918fa168c31786b1055e317a024c25319ba2c7201ecc3117ba075401383e707fa0ffc63b8c750b0a0eac5cf837704123f7c3ef878917fe359a01dcaa718622f740ea802700060f9c63d821915421ea43c8803b1e7a2bea01dc00307ce30c463d8bdd0afe0864553802703aa2a843d5877d007631dc34586210be617e47c68c148077000c1f38c3118f62f742bf8219154e009c0ea8aa10f561df49018c7d007600f458e82450b66305201ecc311d4e39246d18c148077000c1f38c3118f62f742bf8219004e075455087ab0efa480c63e87a90fba0fec63a8b7b18f2168c01d8377074a0dec11b80b50306181c1278b1d01ce012401e9003125500f643d800307ce1eac3be920318fa168c01d8495085a296452e85370a3238a424388171032103c2e3803d0116022428087250bee3e6c311818d0e76247463f8d83195d00f63d18795019900ee33c869d0c4217d463e4003800600f41218c310076164c01c80a118f203fc63b80e90d1a038c08583a5196a31d41de8179034601d448d8925125a12ac21886a914a2249a0bcc03b000600f461882251aba3052085c0e315f603fc63b80a118f200ec0018ced190631d41d489b281ff000c01d8039007a164c618810b1b32068c07f8c7c8217000c01d803d1862090c29b82251a3104160d180ff83ce30a2050c03b1862000c01e8b4920de403c60a8209046231d457d80a118ee32d41d28c6919f9028607f803b9862000c01e824314b62f740508c7701c62bec543802b020a31d41b5900f0b221f6c944803b18f2139c1d283bd0af21a345bc81d71f5a1ea43d58c7d0f221f1c2fd8d051a8207142e18b1d01062fe42cd81811e1215cc38590ec820b2f7401580e907d602a4076c78f0f4e074a071cc3100063f4c58e803d1a3a0702050cbdd1862000c01e82430a6e366c57d8a87005602841d283cb18f215e469340a197ba090c001803d1b362bec0158a8718624a2463a81d30cfe1ea434d879118fa02466828b1d04a22e4a001caa7007a090c618800301222bec0508c7701da04141e8836b1dfa139c6ad83d50736042c07180e10c0212aa085c03d0b2605fc1128c15048e31f442685fb0ce217b433b4105954e000c0488afb014200f461881050222042c0bc91bd095505e60508c77186200f4085822718fa1a14553800301222bec07685cb12de45e463a410b954e000c0488afb014231dc0768c31007a164c0bf8209044a172c60a8c7506d63bf41238c7d0d32168c81488ef0c7d041663b80ed186203ac1218925089224b42f18be681db33b463a83eb075626ca050caa71862024457d8003007a02841d280ff18f2078c082847d201a15bc0764105954e30c4001809115f603ac05080ff18f2078c1d2803d020a246c41284aa820b00f412185370412089469a8c15040a2c7207fc03d18621a7c8068b9681432a9c618809115f603ac012803d0006164c6768c7501fe31e48f785770f0a1e3c0508d99116231f2050c209044a02840438c1481ff30c401e82430a6e1a7c8068481182a091c63e8ccd083e07a412b40e38b2605fc527864c81c3259c2188968812330c4085800398622a9c5ee81d501c6037c07083a5000631dc0488afb150e342465f8c750f5240cc082903c81232a9c07180e1186200f437583a517ba075401380ff18ea024481b8189020b160c63f872305762d4a048c7a90f0e024207fc0df1b29000e1d280df18622f740ea8027007a03fc57d8a871a1231d41e08c790af22de43c287a90f1e000a07fcc3117ba075401380ff163a2ffc3c187890f4a1f1c0828c790af2077482382091b0e3f7a082cc3117ba07541bc8c1718ea08240bc40e181c6037c5538c3117ba07540708c77020a2bec5438111031e31e41d78b79197e1ea20c7ca8715f6037c6188bdd03aa009c121818f1366253465f84490f521eec4dd81890526178418889bc831f090c221843701ae270a082c0e118ee2a9c6188bdd03aa32344a681f901c231dc5538c8d048626cc22489bb186200f434c8c7d0dd600f46bd896481c3038c5538c3117ba009c01e810515f62a1c0c78c7901c22de20c7c03d01c604145438afb154e30c45ee81d5004e161c070817918ea3ca46dd800b031d041606f8aa718622f740ea8c8f01fe31d458e8049020a31e48f78d8d041241aa082cc31182e08ac0e040e3954e30c45ee81d5007a090c29b80e315f62a1c075891b124a24641f483a51a1231d40828c77197e11243d4892d16f2178c63c4105874a0f0408243e98486249428d803d0c1e14dc491844309b231dc29d848910321a7c31c87ed1aae31e449883ad1cad038e5ee8c31154e00f412180bf0412038c1d283e918ee03a449284310892249c49683991b0a2a621f4cbdd186214dc635810598f234840ee40e398622a9c01e824301c631dc0748c8d1245038e553853718d620b463c403d807a2bec63d8c310436041463b83ed18da259c3538a03047608fc0718f151f4e3aaa1c5c24b1639038e01e8afb18f630c410d810518ee0fb44b3823f18da1aac2c686a701c6037c5538111004a40b40548bf90f1e0724672894f07d2064c2f1838b18e90416071810519d22a9a1b3c69d198d041621680e301be00f457d8c7b1862) (q (ReplayFast.packedGroup 6 0x412014c00100060ff41fc8c7518622a1c076802918fa000400183fd150e2bec1fc8c75005a009461883e71a0a029c58e8087215e3052014c00100060ff45438afb07f231d40168c3103a61ea43c88090804f07ac9054001804a30c400183e718f6009c0178c790d1200a463b86ab00662bec10d80ef000231f46688bf904962c744968101172500062ba8bad197a20ec0008791014900ce6188027004a020c63d8c7d005200bc3558c3118f21a240128027006603ec614803903ce436a014cc31004e00940248c7d19a200a45fc404998f6000c0128027005e012457d80891862086c63c83e7175a20ec3c88c290072000c1f3805303ce01a403d8b1d01be02140524089804a30c447083c280930124618808399a22fe41208c15044616ca024cc3118fa30a4084803900a6079c03b402f804e05fc01280030b1a41bc0f6802f047601242d1803d0c0e101c1b5902117b615cc36584e91b5a1c72024c02f004e00948f081ed0b1a00e40018a5b00921a9c2039021078e17ac2f78b671ff64672024cc31004a009c0f6858d0072000c1e5804917f20e2c034c04f19e901261e580530b5201ec23b85ea807b0f2c1b3402f9862009c012906f044630540f6905b1b45009e63d8c3100060f9c5ee8219004e31dc01d8c79005e2bec015c0ef005621ac5bc402f97ba30c401d80270d5631ec63b868b043200bc01e823712dd00f63038f8f0b6500be6188c7903ae31dc34582190afe000c1f38c7d24022d542ce8839074a0ea43d3882f18ea2a842e0802f24620c845a9403b986200d45e9403398fa31dc0018b1d231631ba013cc7b18622f7410c800307ce009c57d823f005600cc5fc803518f21a240eb8b7919c21ea42fa85f90f2231f460a80a701062a32019c02b186208642bf802500060f9c0df8aa10f521eac3c8877d048200ca01acf49004900ce682920317be3052013cc7b18622f7410c857f004a000c1f3803507f6042463a8033004e31e434481d715422e7c3d583a50efa2eb43108c7d0bf230548578b1d04962fe40298078804f2f740198c7b186208642bf802717f206fc55087ab0efa480c63e8029809242bc1c5402780a607ac4a040259862000c1f38aa7004e00ec01e8209011631dc078802915f612ac300806918f2078c1d780251a1a2c72012c025010a404c3c680a280d32a9c0018c31004e00ec01e8209011631dc01484ab01122fe4126804b98fa3a9c1c5402981e20f9c1ff8c0d18ea06f41d5802918f21a345bd87dd10621714918814b1ed62d4a014c029037a07a45fc804b00d21e043c187ad0fae0ddc2a7858102f631fc17082e5054e317a045c20900060f9c1fc83fd18ea2bec255802901d6022c63e8ea7163a0214051878f19ca2dec63c80a11c71022e00183fd15f60fe463a88b118f230a4044c5a903d24754677403d8076009c5538c3100060f9c01e8c7701e2022457d802501521e3c3c8882f0f76022c63c81e3075e1a342e283190525022e0138c3101162e5a050c6990b4617ec81681e9199a3304338408b8076000c0138c31154e00f404480a10d320894753808a814330c463e8c1d18fa30c45538c7701e208948de8b1d0222462c208893481132a9c01e8c7700060ffc1188c0d18ea0eac04483d112c902260f48bf9049a022463e403d80060f9c1fc83fd18ea2bec01480eb01521e3c6728b7b18f200f45fc824d18fa02845cb403d8d3e0fe463a817f07ce16a40f48c2f1a3e0e9422c8377026e160468b8c7f182a18046c190068077009c5538c3100060f9c63d803b15f6009410d80eb01521e3c3c98791105e1df43dd80cd182a00f463b868b0aa2038c0738c790aea078c82440e795f6086c012800307ce03ac05487930efa1e3c41787770f221eec0668c15007a31dc345855101ce2fe40e4817b060a2eca073c6070b4607a48ea820681c731dc63d8c3118fa48041268bad0af62fe463c8c7f03d243e40a58b52819b086c2fc8d1718f21a24790403d87ce086c01e8c7d01d6028463c86890aea078c2a8829306321702050c69d0b46093c045cb1d1c72168c2c68e4f03d233042f5403da40609345d6857d0af62fe463c8c7518fe16a40f48047078247e486486df1e1d00ee63d8027186200ec1048a6b0b662a9c0508c7701e2000c1f38c7d0116338c0de803d18f215d41d78d5f10621fec22b909b1639028600183fb1b0e022e63a857d154e000c1f3808b18f2078c8f78b7b22fe357a045d073007b07a4614403b98f630c401d8c770d1600f44b786a70d56009c0458c30807b30c4553803b18ee03c463d868b004e000c05a8223125a305435386ab17ae009c08c8c30807731ec0138aa71862000c1f383fb18ea15f401e803b18f21a240f191ef1e162dea01dcc3118f600ec63e808ba0e607a45fc80898b6601261208c14807b000c1fd8c750afa009c5538c3107ce088c60a85f9007a31e434487d916f500f60138223182a000c05a8c31154e00ec63e803d03be009c618891903d2368a01ecc31004e2a9c0738119163900ee1fd8c750afa0f9c901883919ca09345bd8bf918f216a40f49073044630541228d14804f2a9c618800307ce296c5ee802703aa00ec01e8afb150e33140758c7501520dac2c8878f0f4e2de481b903d18f2160c63f8089009231f42fd86ad0d32168c3a3808b182a09045fc884d0302) (ReplayFast.packedGroup 6 0x1060b98f588057149c65d804f0082036c015845b07ba2bdc2a58e69097212ec25e8bc902be05646ec8e8d1779036e020804f1976036c4d289a1124226b44d584af136238ec0c5c30d1319036e020804f0632036c4fb8e3b0641036e395818a8083013c2938cbb1b8a18dc23984e500820f743844041809e11cc6e284e50a4e32ec0de8637134224844d689a500ca10ec18a8979065a010460d80cb01b506f602784731b8a139431b87390a4e32ec18c89bd125e275c032843b061e261c19687150082032c0fe80db953a12cc58a404f8a4e32ec02780db037a336422d83dd1cd2269c199823306e226844d78921135a26ac5fd852105c906f60de80db1976268449089ad134a28cc4d541bd81b632ec23989a112422694032843b01962abc2598b2081b7013c2938cbb037a3364015845b07ba2bdc3358e6909762f2406d8333046633ac5368ecf03a226f44f7892f00ca114c55741d1800631440fc81d0837b013c0de831906423e5412c8e1b073906f665d84731b8a133c199863b063226f449789d700ca10ec06591490f2e1e643f8863124d2381c32885b50d4103062f68f9504b20e7420b903e809f149c027802b08b62bdc2a584b909762f240ac80c119960d9c2b08736809f013c65d8367037a28b449f8a21146106f61b3804f19760ea439483af127628a450e8a2308a606f21d7ccbb134224844d284af13550eae61e89aa875324f45178a2b144a12bc50f4367809e11cc4d78e6903930d9c4d6404f8a4e013c0e4802b08b62bdc2a584b909762f240ac85610182332c39b418b93de24bc607833b0315072665d804f06f607241d2c31913ed0726393831903910dee4f889f513f226fc49884af13b1013e65d84731eb2371473484b90976013c5e4815901820ccc879863b1599013e027847319760dec18c892f073713ec4eb437b938224cc4fe89da809f371425d84731cd2149c65d837b07ba2f240278ec91d9e3aa21bdc37b06650e2e18c89f486f718ec46f87088217148408541ad8726051e0a381ac86f30f6c32983f286ef289c6f2418b8522390a08cc33b119a232410482ad13c2148418b8959032209ec57384fb1c8644ec3e589d70cb6196435d86c31aae119c210880f02321eac8d0818b0c1e0f145e3902117850d9e4d88727134e041442d8d6d17fa39fa191d09f13ae0e4c21c8679181e0cb44b8872b10ee21b44388de30fee104c27e891686430c144cd42e9860a267a121c64f048501364d8898d1a9221bc3e0879f10da355c6f186ff0276285c3938535113e228c245852109ae202c8d08d31029a0c2430a86110d721aec0918127024a252c0c882dd052a0ba419185a1009a236a172c5b908a62142119c403046610120a2c7270a4218640a242bb8a6a23e215ccb0701aa24a2128c25113e90abe2148406854f282c50742938b7223ea13acbfd1d09095e0a787c484a3261c58389f6849f2474180891e849b1cac5e8424b862a2622121c9a31362427c30b8be90e4e269461e8be110b509061868990846b0ce42df4231858a0bd2112c30f1309086e10d8225139e08ae84f89db0866185c6058f8304fa218a112cac1043727cc39389c906a6086c111c3051331086e84f89d507b605c44f984ed0e0e050c5fe865d205e2cfc43889bb0fee17c423d85030a8e133406291b084331fcc0ea420f92ea192c05f924883a70d4c50b81d3040b0c1448f41d3852244d48e087cb03a626420f1c29111d207520efc30f12f9077632b884e83af194c220874483ab185c5f441d38c2e355c5f441c9957a27ba0e2c77f13b107064f984fb13a906fe18a8978837b0e4c0c7c3451d0906260fe8a9682f70e4c0bcc5350dfe3b146b44119857234c2085c5231389042626a86bd0a421272082c521222d0406499893114e624a207fc9f70cba275a078c9c1137a26fc53989b681df1554077402d9ae200b2077c55f0c9903b609e91f481d70db41b78b3281d31b5438c40e780223ce2071c8ed00f103363648b568153163c90840a7800e4a32052c2090405025e28a80970ce9028e0328a7e81431424915409189d213bc675408b8a0e1d72044c5071da1021e2848f10810b16343de40838c121daa03dc6090edd01a64768463026e36b2025c065138101268a189aa80073094001403d807a09ec13a8918807b252c13b8920807716343bc403596ee1c6a019ce8102d900be0f885af21a900b65e681f8805716c425d8af68053083c638402791ea23fa012c2771259000e496827b135500066188003004e000401280290b2600e41128ea7005d00a66ac8c14800700043dc8bdd186200ec63c81d7005231dc000800307ce00aa013c001004a30c463e802704121ee401c85930209009e6188c7d183a00a463e8027005a1aa40008c7718621a14112896e805b00040128d2d1861009e0148c77000230c400183e717ba009c63c81d7005700ac57d83ff1cbe31d2013cc31004e2c7401a8e38804f30c463e8c29004e0092014c001004a30c400183fd005200e42c98033041212ac0d181e717f200b40254033800200a4012803900060ff457d83f918ea30c41f3802d18fa00f463c8577006630540438bd9074a33445fc824b163a040c7644033804a00a40168c7d0002164c01c8c31044a42bc017c1a3163a079c71c402d800200a42c98025007230c41238c15044a))) (q (q (ReplayFast.packedGroup 6 0x3764d189cf1582272206dc02b023203fc06d892f01ba14a48f2898702020c3c93089ac820326f44c389cb13c204cc094837316b63c7477e838707122d7c59b855900160adc1548b4e81bb272c4fa8523130e27dc06e875f24c226f44f0837309a61b147b0849881b7040406d811901fe04040b98859015e0524015909f0ebe05cc42c80af0496042c0d64149926624745838930820303fc18c81be81ff0464015810102920c9c0ae892f139625c43af92610a4618744de89e106e6427c4eb842f072603fc4234149820200ac4e589f7023224bc4d691fb02e2427c4de89d7085e052410c891113dd052649791fb137a26b44fa8e0d064627ba080c119020221640b881730381040601581bd021604041a98327134e05cc08c802b02921d7c84f81ad8d7a06b40e489c11afa38cc89741c98d7a1c9c698885b1ada1d8c19b8bf0835b1af426a848b139e26cc4e185350dee2edc0d68d308293135401589251266246c47d861d0b6a4a0c5d18b8d250104060de8739023200ac0a4810123f607240e889e506ee27020e8d09f23f61bdc53989b70c6a2742080c101124105260a489a2837b046401581bd065205cc4fc8931139a3e1c37b909f0e5626fc3f089d8837b04640bd81bd065a1c54294802b038247ec0b8909f1c1a138c2a5842d03a227944f989c113b6147c603861b0fc507468fd909f063226844d284451355070618c8920837b0e2c4d7417b80560c644d141458056273208cc1191cba06f439c8145023202bc0bd898702661bb4362812902e62ca20bdc119005605140de8739064e074406f8971250a02fc4e580af03823bbc0bd89bc83a305cc08c41bd8232051401589cb02ba037c4fa832b0a52023c3798a3f017e25c405781331eae4a1409489bd00ca0dcc5328f2d1575057619489f4828b04640a287390656085c38a4145823202bc0de815d028a1bb44fc86bd026645745af41458232037c015832713f202fc4ba86bd028906f608c80af02ba04640de824b0d7a05cc7bf41bd8a3e0d4c06f802b064e02fc0de87270d7a1d0443287d31ca205140798cf6828b00ac04f8144837b037c05f871502e6027c0de8eef0383192c5f18b08837b05ec4df415d8232036c01589cf0056271408c80df139a2c1c35e817312fa2e9c19390d905a2346c05f8967040241820a2c61d16162c2486c8d1a823304640a289ac82b3027c5644145828a04640ac832d037d056608c89b10056037c05f811912c60cbc0a28159013e05747348b830dca04b464a8b0b1cda2c120aec02b01be02fc4b1809f134e05744d0817b80ca0dcc5338e9d1605057628f89630a52387473289ab06f226920a2c11913621bdc0ac811902ba26bc39481c91cd214942168145134201944d5852309c616e47c183d310ca1e843f484de828b10b423389a1028a26920aec9af039239a423c8461135623cc4d24159823200ac4d1411982320c640158159065a0c3c4c3415981be02fc4b88287250a2bca08cc31913ee00ac4e58331066627d40f189ef13ee04647348467073504664fb872b06420cec4e589e1023205644de8065088e0dcc5418aab14762abc55683170a86119c77e8a8912b207cc0fa4159862e25640c885e303f105264e689cb139e29cc4e240dd930e0c3c4d6402b94de00aa020c70309da1c82015c527005613b42a481730081015e1808992808300ac020892109da2bdc4858cbb134226ac4d280030cae2dca020c527005613b42a2804100ae081401580410a4e13b42a2805715ee242c65d822301ba0c144c9865705222dca020c02b0082248465d89a109da2bdc4d285270a8a10b40a2c39313621cac13a4041805601042768af7028a051e187898a828b0134084c30f1239013627d830f12fd0106020802b1ee6149c2768545085a2bdc4858cbb142e0514084804d124624cc48f872b02b1042650b89b1187a26944d0898d0a6a0e4c270872b02761bfc3b4886f10e2202c3fb8fc8809b0ba4182913515aa264a020c02b1216149c2768cbb15ee01040268b31028a15142168108828b088c4d5404d8056242c2768af7008201344908933158224b2026c02b121613b457b8041009a277c4d38ac113c9013665d802b121613b457b852700821514216804d028e0524084c1450e4e04240ac8ac113190566182815d1349052627681430e421c7416382f704d6000c52a4147805613b457b890b038226aa026ccbb0056242c2768af700821c1c0278333009a051617489b0809b2b040848065009904264d080dd860a263a027c4d7091626ac4ea89bb13e605ec4cc4041935e24c44ec84fb13f100ae293802b0082116c0b9854a808300ac76d804f125e32ec4de8065005601040848329147e023c69d8859097a12fc057813302520514180899b069233c406e414593de26f403f85ef12b216f453b410982123974057410993ee27d44f78251064e05144b8404f8056013c06dc315147d013e0158edb0056013c06d84e30a4e32ec1bd8109125a249c4a189330b720e4c21c86f70ca61fd43938ec71dbe18c443984f902922022084c4e302e6152c42c842d015e148408489d50526276a084c6bd0a420194299839302123a6c43041098d7a148424584e313e61bdc08481471a61036e65d89bb137e248c4da80db1db6270206dcec710e2211418a81d712f60c9c4b2404f8056) (ReplayFast.packedGroup 6 0x26b44d789a7135644c44d04159a13e056418c89e1137a27bc0ee89d682b327d44f881c5137d05265ce83ef1745051e084804d1db614c47778cd910b2015c0a389ad135e26344d38bfb134a268409d86f9100d051e026853102330c64190410982e2013e026802b007a14a4396832d009e010478286d9044e1d4a027c03d0652013471d804f031626b2027c32d005602fc61c80570e720cb4084403d81b604640268d2f008213b402b802b1db626bc45288a1124238bc2fe89ab089a185c01e8003188d00f64d38d07007a26841b98003188100f649085e50796252c01e804e8233036c026804100ae04640a38149040a16d41828999089a26641488e988293051c02684ed19b204dc71783051135051e276804d23c60e740c082bc8233013446888d3057a0376182899c81b7036c08c804d1db60ccc4d6818b009a3b6c49080570e1e050c1ce8e0b069e3e5412c80dd0e6a0bd470d89ab083a0b1c20f844d17f6327208cc0db06a60ccc18c83210e52015c29180dd046a27ba06ec04d19b204dc1ce8e0b1f2a09640c085af00aa2c5c53887331f66064457440db93ea013476d915480af013476d804d005622ac45689a302f6272c18282bd1321013e0318aa2809b013c026817301b62164057805701ba04643af909f1fba27044ed89f31816213a08cc0db009a013c0b98cd50a1235e44cf86c101b60134027805701ba13b4499811913e6185c92a817300560c9c107411982e6216405791251dde276c4e0804b0196105206ec4ed24aa27e202bc04f0056273a027c0dd009e013402b80db09da49540b98cd50a12427c3af8d7910b202bc3958119137e26746ee89d881bb037402bc04f213e036c7ee804d02e6335428486730ebe35e442c80af0a2e13b492a802b064e06f402b864b17c62e644dd86551945015e39581471321013e06d804d02e62164027805702b233542848d79015e13b492a81c90e4e06fc6a5814883932674180898880af07240278535009a05cc06d8cd50a1235e442c80af091613b492a912500ae24744988927123e248c0c683930dfe04ec2698e6e80af013402780db02e6216427691250392056466a85091af202bc92a802b03a6135c0e8818d10061f9c0eb837300ca455c02b41d78602263a0e8c4d70a6a122c4bd897712fe0dcc0e841d38a6a122c8a889bf133a276426b81d18276019437f84b68233122c0a484d7160e25ec08c897e83930564027804d02e6036c276925524ae3bbc23081c9123a24c449382b912590726395804f009a036c0b988591dde02bc2769255171209fc0dfc9f1251e26120acc04f01bb01340b980db19aa14246bc851710b202bc2769255005627344c8897d0d8a2f3a027c04d01b605cc42c80af09da49540158327017e013c06e81bd02b2192c5f18f25137e248c080896482b300ac06d804d02e6216402780dd064e13b439580af224a0d8c19b8158837b3c74544871a82b302fc0de8373037e4a040ac8b1f184e31945cd41bf967e25a20dec92302b2259206ec04f01b613b402692550e560c9c0b98cd50a1235e428b802b1366264437f8147027603720a3c9cd17c61dc206ec17310b202bc2698535091644944e183931e3e3a8a027c02b01b6013419384ed24aa05cc77780d0809b036c02791030099013e026804f13f203744f9802b139e08ac4d840dd81b6013402788d511ae26c406e81ac809f013c06d804d135e3f7412189aa81ff0c244a540dd88fe178476c8e051f7d03463258be31745013e06d84ed009a427c8fd81711fba21642a485030a12037402787070286059426680d301a1013e84f804f13b226fc4f8833d1339013e84f8219009e277a06ec04d01b63f74015821b1399013602689b101b603fc17484ed1c22051a026c04d037a26ac49080db01fe037427681bf12f20c044c68707038207244d080650bfe1c843ff89a6839349cc37841c18246129479741bf81ba03fc02681bd124226ac39c802b065a02fc38a809f05162bca0dec04d037a487c49641bd809a06f4187921f130906f607f873901ba00ac19680bf02131c5404f828715e5013606d804d037a26c2026c0db01fe405c2338e1d01ba01344d0824d1349013606d80ff09da0134182891f1c220422026c0db01fe405c23380dd009a387439c802b065a48ec05f871500fe051404f8a66837b0ba464381ad862e2572080c09f0d6903fe19880ff136227e406e810109e227ca080c0ff1362036c1748f5102020cca07fc33101fe037406d89af035a26340de8d4b135506f60d6898d0a4635244368d571afa0c2435c8ed9129506b6393852309da1c1c0a18b31134e1c7435c82c71a620bd442d8865066e35b43e98765147a40bc32889a11986269207fc0ff066105264bb899d160e26520a2c063184504661c982ba81ff0ccc18280ff01b613b401581450e0e050c08c871d0e421b7416982c705ee16a400185eb168e07ac0a58aa4828b26740e98998823313b4383814324e61c7416382f700062b3a07fc30501b613b407f8101062e3bd40b48948820319e4276802b0e0e478c0a18b31190e396c03f871d0e423bd485586cd1b060b1c16890b70be60bdc82c805b116e29345318a4114c228ec0ec91e881ff0e9c06d40dd81ba036c01589a303be268c7b9830513210376015814501ba036c01589a3060a264418b8c87129d)) (q (ReplayFast.packedGroup 6 0x32476a82c7009235340f140498a3a0d4c055833909ba3c6c13e804881573b54161829b052a0d3c92187290a3a439c19c84dd226e3c6c40b881904fa1f0c6ab88c7063e1d0c055926c8193007c28e80c106a630dc0928d4d026a226c06484dd15ea252209ac305003d032676c8e2f0d720322092c51d09ba0c148878f1a8183007c0de819d13ea232c467897109ba44dc41183050fa2266c74580c113dd03262678d7e80af1ae46bf403d8306281c667401f824a015c01e801e810b0c244ce403d864e2a2c69787031f120d345978513241e199c09b8e4702fe44747fe83d702da03cc25f82130d323c1a00fc01f03c200f2030c309132d00f6030812500ae34bc3818327003e00ac7c4834d0e6a00f408480f303e6021416382d11d2e2d3409a82e3063a26640648a1a810b05bc1a6920f0e063e24289850f0a0e37fc38d8d3909de1ab43de808502da084c2c5841f03d5018600f81e1003e01840c4c99d0612256a030c125064e015c3818f890c121ccc289834d1a5e02bc00f81ef03e63f640fa81891b021764030418983ea01fc2b3818912ad07d66a8918683e70d3490783270e063e2430487350a2619c42d18a350e361c8416884bf1f1605b40b78ee9042507be0798f9f055628da0f5c403017d079628e83be83c72cc44fd4125824a007c0f0c1e10739016e24684e900b507867ca903f04b10626136818883bf1b7c274871883bb248421e8dcd1349076642586c6824b007c07f898c809f019c4d0401f803e049402b804f06961c3c38d8721058e4372027c01f0e1e04941a580570eda1cd439992431662483c19386ad1dfe003c193853104b22ea402780f283531b7c2748b3c824b007c09281a91daa0b1c38d41d3999e008c06781771a51073e3668eb88353007c387834f02863b54118871124860b1c14e8f951c16096439a81251db22cc477f867106d623f406b888b039d04960ce89ac8193186460140c78fde19c2030c8c711862da200fc01f00c2015c0158327069a1c0c7c48997035225b2030c02b1352007e0638057003e1ae469780af0e0601847c4834d0e4a0324092899d0353182457841258e4a20a2064c0af0a3213441df8972803f031c02b8d2f00c21c6c69c801f0ba2176c05787031f120d342898da502da0084007836b213633fc0988249039d031e1998061864e06744d789ad186e1c0c0e989a7131a04ec26e87290a3a228c44f9137102e206440d88230f86355c318879f0f3a35f43a186b90d861aec3078d0f1342018476c89ab196e113c30889a3035224846e080651226049424b83b9018e03242db41a9832202d411c81fb063e0a5416e81231ce206a40a641d389ba147436f84e91a1e2b8c38f89a1135616d429c8cb7089e206c4d1863122b20dc41dc83b100ca0e441c989210fde26920cec31903a503061ce80c11f2a09642f68e491f4e06720e9c71300ae074c01589a883af0ce493b827b0f9e3c6c6c785190a3640744f189cd120626fa0e9c31903a61c4c02b89ae83a70c64389805703a600ac0bb830d0a6226320e9c71300ae06f44b187291a862fec45288a1061a26341a781430e1e08c48b7870f069e064467882fb1daa0a6c14e80ab1f2a382c12c8fa72102141c868823883a311dc79d41c59e361f2427b84f514d1020e61382bf0996020a0dfc51d230e10f47af41bd8412015c199418197122fac0f08ba082b32dbc412907520ee079203dc539131d016628e8cf3230d015e193807b12e625c4193802b12da015c4b787290a3a350c35e80af064e2254449834d054a00ac4b6830d12c209648bd8059018a194433389670b1225a202bc02b064e25b428e84dd112a224c65b896700ae246c71181051afa21946c78539061a25944b0837f14f5041635c86bd177e02ba02bc327005625b426e8cb712ce1ca46558d4310361af405789030a56015c4b2407b80f62cbc0ac893080f701ec0828b2f125e09c40fe8327069a00f446788cb054a30041a0899b1daa0e7412c8f95058601543338fb304262b6c3199284820b01ec0c08b2f228220646ab83270e5242ec08280af02b221ec43c8925069a0a9401e8af100b2247a0acc327069a05620c0cb2f00560d34193892b02b300f40fe825c80f700ac03d88cb119e27bc4f4918709ba14744328cb71b1e272c655853b0a7224bc21e89bd1c4622cc4eb407b8e5201ec0ac4109869a0d8a03dc51d2282350c03d881b0d721af430e86190c621e7c05789c91186231c481852b02f60424711417b937624b42b3845109bd056601588bf11760c9c0ac892b02de388c00481ff1fe1056601589e70c320c9c1458c570c96056401589030a5626e42dc845300ae210c34b4159815e243435e8c5a828f0c344ce4109825a0e1206dc0d70fde13240b5407ba312450202cc52b07061b9c6c884a9058a437202bc45300ca204c318879f09be2d62027c32722f6280476a404d84120cca020c301133500ae0268edb009a00ac020804f060238ec82b8978809f38ec82b898c808300ac198403d984e01ea015c04d021200f4294854b009e11fc2348d3b09721cb419685bb1fd61ce438a802b1f020c9201ec10900ae00f473a84691f0e00ac276804d00821c0c66a85070ed61a742fe8d450a063b6c298833300b2334c33885570bd606440f740578212015c026814701b63e1c42c8edb02b2) (ReplayFast.packedGroup 6 0x7c26e88d711aa01243838e3f13820c5c4ae81910bc248e40f882fb13ca41940918e830936273c1b880b52295032600881050249004628e81450022058c19d8cd721de09ec4974011828a0044394851d009219e415681630676335c1908d6521de032446488cd05c20c5c8d084dd229a2564307857b226e0bcc35d8a39102e12c437e8d6d02b9058e0828145003e26b45fe8ea0828b0044394851d009219e4156871302c6041426e9137102e35b46a4898d0a3a04140a2804909ba44dc40c8d572342206c3cf8631102e35b46bf87130e52007c15687071ae224844d0845100ca227c451857b17fa37b43b284b509621bec37e85f51b820ecc2a9849703b1051638980110e5214740248679055a05140b1c33b1aca43bc06491a10af613741828317226e0bcc40b86f509621bec37e8d6d1ae205763b285f5103618c440b87c3067636e41238151063e05f414c87bf0efa1f1c21086210b820da445384430761051608284dd226e205c6b68d49131a147426e91371032355c8d088171ada050c38390ab0c1e01240828729003e072c5fe8765205e19444d2846b01ae0694213901b0a1e0f8c2ea81cf0ae50476199810580220c9c00f89751c4a0414024801106a60c9c0798971064e2cc408e410580220c9c00f89750092004408283271c4a25c2082d263064e0d8c19b8105015e047636f84e91db21c6c167819e820b0c9c2688fa112c1015e1048055104a458c5258ff680ab08440c38ad8806311dc35386a90b9220d2008c04d0022015c394851d003e137489b88191aae1d0c082803106b224cc1388a0d187d00c628e872909ba44dc40c8d570e86082402a8031023a058c83a920512650416104816f00aa00c408e8163184e3edc3db8b1081cb41c415f81aa8023013402b84dd0692490c0a182090e521474024801f226e079440c86b91aae42ec3a1805502de039449988d7139e27dc0fe8271020a302484d81ff0022333a02bc20900ae0cca08ec2091169032642d8ec310c9015e02480c909ba015c89b88171ada35240bd899a80af13743948057023a44dc0f288170d7235b438d8ed91a92177c4a4814500fe09b455240558412015208ec91f1a9221b46ab919106121ae476c891880af13740b78bf1066e015c0fe82091a721c6c76c811d057e17240da8d4917de4774436411d841234e476c82bf21822522064c049019205bc0a183590e52147426e913703ca206435c8d57234203940bd88f1125d039610492271db21c6c08e82c320b2004405381ff15960872064c3490412082a024c02b009227ac064802b003e01244f640c98192012401589a91582279a064c0490056279c1938049005625b4024802b01ca032449540e58c320c9c0b78ba3104a3fc2064c28b0c32384c32a81fd068a21b443887b10f6a211410f826901ca1d12024c01f009227e402489f1009203243958abd135d032602489f1003e032402489f9064e25cc0ae817b8dee0d1414b84f71add0326024801f13f201240bd8327019225ca0d8ca15102e35b46a4899c82f72cc40df40c99c2619540fe8273068a21b4438899d1bc61ed41324055857e00c2024c1b100aa032426e9137102e35b40248333041205ec7a289ee82f7147426e91371032355c8d0881b0c62205c6b6872703ca1ae43838b310e3a1c6c27785b51356230446289df13760cec35d82f30eca12c437e85f50f5e3a0c221837302960ed202ac049019206c4193805502f63894504417b80920d240a180c903620c9c02a87270a3a137489b81e51032206c6ab86310f3e468485d81bd02de27bc35e80af139214ac481817a837b05ac84d803080ab1c9c59880af09a2079435c8d3d0e3613bc2da80af142a206c3cf86310e4e13440f2834900aa05bc4dd8567158e24b202ac7070a3a050c6bb816b1a520be484d8055037a02bc50a88191aae4684018896e837f3a3c05741bd8e0e42ac9438b42836303240cec4dd1c2e44da064c01f13e6012400f80c9074a2cc488889e4824b007c4d840c9803e26c419384dd226e20646ab918712e9012602482230092007c174807b8e520cec28e84dd226e3c6c29f88191ada355c945876480b305dc5c440498092032402c81f713310166193851d03ee258426e9187196e06fc02c88651322264c48f8d8f01ae330403d40c9803e27cc193851d003e25d48c384dd10ca32dc02c81bf1b1e273c49989db0a720f746ce89c08093007c4d589b10e52147450b898d1e021bfc4368873202a355c6c789a11f06268c48189a71c5211540ee401f8092007c01589ea816f13dc27a8916803f007c0158049024a02dc064816d860a265a0b3c6dd1c1d02de0928049003e0d4c199802b13ce02dc09ac31712a902de01588bf11761ca4381835303220ce409a89dd0a420c144cb834f073a050c76a8cf11d1616fc0d8829505360a740e987c9138e02dc3e1862f209a0c7a09ac02b117e22ec381848d0dbe13a4687871f175e17446d28305132e0e740a18ecd039e19a479341258092067401589e881bb1ae471e40c99daa23640f040c1862e2512055c6b909ba35fa024c01f06a60ccc00f8049015624c426e81d6815700ac1a981770a620d4c61b851d09ba0c1478d827b123d0126060801f0092234446984dd067202ac1a782c11daa27c414a827d1d16059c78d40ab803e0374024c0c1003e)))) (q (q (ReplayFast.packedGroup 6 0x438a0b4c19102310496396812481c7064400889050bc205a48418c8b0abe1c14071802d0012081c7c241d7853a099a0e9c011120907161a6835c837f19743ba41bd869a0e747dc8258836b15cc0d8cda5238e181c2fd8236835b1ae40918118806b174401a40c3818635aa0d5c0111fc9067e00882d6831700ac63d418981d63f0a0c3c0110ef505f68e782a682f713bc596416d8022497a0b1c01106b50576008835c82b300ac1b2414580223752092c0111bad047600882da8233004416f410580220b6207fc011066903ee008832e81eb004419840ef80222a42072c27f01e9032600886d2818f004464b40c39a0615aa060c4e9074502de2b682a0814f00ac618408788aa09fc02440839c6e2662033c263153d015e0628d372209012634a86930b6a183c0fc907b047d00c60088b8a8033475c008c02b0032004419489a9009200440158019065a25b419489a904de00c402b802b0022006419489a9247604d2018c02b0022006419489a913da0cb44b6803113cd015e4f6833b239a27a2024ce3b02d900c61448c3a8033006402b8119002201240188019065a48ec41e8d2f23ce137429e88230fa2029a02bc0111c76012602483190031012602b804900320044196826f12e1015e024801900220cb404380830f921f0c033897109ba02dc78d404980220064060803124760cb4024805705020c144b04057860a2522024c73900921f2402b8d6d092a46d41748b7f1a92226a060c011006238442678b310986479c29e88230fa248ec00c832d014f4654060408786720062041c35706760e9202bc7c90f9e35b46c78a1513ca35244ca404986ae0cec0d6403180220ca400c8087186e0cb4024803106ae1f243e187cf1b1e029c697805709b63c6c28d808312060902053ca1512d602dc7d74087810e00c2041c4db009238843e487cf0f86363c29e80b712de2fd44b2405792e227bc26e8e8b06720712018c011065a0064024833906ae1f240188d6d00ce015c598833906ae1f246b682e90e563524562406786720d5c3e487c309b60f2478d80b712e9015e4f78e1313ed0126137827d12dd00c63e487cf1ada363c50a8ab113bd00660088329003200ac0bb80310092004419488a1065a258c061808325010126008832913620cb44b1805700620044194802b003205dc196923b1242258c4a5828318360562018c011065200c44d8832d003200ac0bb8c1b01062e02018c011065226ac00c82ed1241006600883290062006471d898d00920c344d6404980220ca491d80fe8033004419489b1065a258c02b803100220ca400c89a32476252c02483091319012600883292476252c36c84dd1ea22cc44d0871b134e110c03385b5247a0dcc76e403180220ca400c89a3135600c44d8851b09ba004419489ab089214ec40e8845065a258c30d8049135a062c043ce3b00210126008832913560cb44b186d91e0a19441398e4b0d2100c628d84dd0892385c29d401980220ca44508031018600441948031003226b40c580111c7600c200cc0110e5a0cb419486d91e0a382c6f98c27183600643158dff0e3612ec2e880c68063004419489b1009226ac45088a5065a258c02b86d90061015e0bd89ac809300441948e8f134e240c4d08e1717e900c62978f40803f0f7422f91451f4a10a200cc98d12c61c340d5894a8023004401589eb0032004400f89f8803300c400c831900ad00660188011060a267400c8b31009200444b984dd03ae24c4395833f13c6146450a8f1b062e205c4ad8d6d032217848178765048e07e44ec865104a601d480d846b01ae462c8a8910104522c4a018c011006226bc008832712e6021c0bd89f4810f012400881b1015e1b7c76c8188806300440188057135e0044193817b12e5015e00889f48063004400c8973064e00444d7401984121c1c024814306660d2491382f9058e0b0c5f88ed90e364164053805680230044015801f13da00ac008801913d200c47f940718c7602d423b8086806300c400c8011064e00ac4b6802b13d224ac015834504e20c344cb8349187d00c61938011005625b40b78019002200ac4f486f7052e053c6bc8a5280330064018872700221c4c0248679005626a445c88bd125605dc19f827b1c862b9c32d86590f9235b41998ded0df60c5c4aa85e103222e1456b8b62803300640188011005605b44d44019806200ac00888bf117626a439380490676006435c86df13ba44fc42d8d6d0eca40bc32889d305ce035c0d283e31b05006601580490e0e38fc4dc89a906760ccc0a188bf117603240c885e124720bec59e81f903e2277425d807120ca048c098801902aa03940b2810722260e3448089c7049a182c4e987fd1b9235b492840e59372035c07d89d322262cfc1c68901138d0326015813480630044024802b064e00c449580c9132e0394168802b12da09c44b681fd132e0c244aa85e121aa00bc35186a9104a03bc22e8c050cba274a072c02b1db20c244aa40c980563d440a18349244e0b1c1618ed912aa01fc55440318022012401588bf11760c9c0b79263132e032436686dd05a20c244aa85e121aa00bc2af8031164503264b681fd132e3b6438d8d3901ca2552008c01f00220414064893309ba214a082c011023a1ca428e801f0192137418291371afe267c40c86b90b8e355c3a1860f074a) (q (ReplayFast.packedGroup 6 0x169c70f400d84a20032016c45917a9006e51e81ad1d050036016802f006200344f58037126200bc00d903b069a27e40718080806f00bc018800d028e27d2017c02d001a27ac01b802f001a006c49889f9007a1c1c0a1834905ea0bb44f8805b0bc23b647a88048807b003479a8988806f348c017c1c9001b0034016c02b02e60d92012c36d06d60f32006c01b004a00bc01b8011032200f42f08ed902ce420c0f886df00a602bc00680311021003676c86b90bc2003435186a90c1e18ec314842d00d2012c45f8aed005a039c802404b8a4238a440c85c71aae3d8c7488c06807b00f40188036807b297c017803d03ee08aa01ec99f061a27da01bc025003600dc2f08ed9007a050c1a48f5100b6489c024ca9b1fc6002c778403d8492006c012803701563b6201bc815005e147401e8037030608cc89b88171ada1f0c39483491afe0d143b28c3f0566091c18f4037806e27da01ec02f008100de713898a805f00bc00881c4805f21a41a6860d044e00bc12184c4805f266c7138976804b00940178349006e00f44f389ed04fe08d201ec037004a00bc0a1851d00ae1c1c01e89f3068a3ec40fd92251036275425a879f009200c44c2404989ba20046bf80af1b9e430c2b3403d833a09fc22a814306921c1c00d8cf1244e1474388924311ae32ac3948819104620746ab879d108a018400881910536012402586b9059a360c39e820b0c0208640f9803c809709fc3838cf11a1e04640258ead00ce33ea030c4dd131620046bf8827015e1ae409e821880af147401882331f62389c40b89f71c2a27ba01bc02f12560184499402f804a006c01788bf006e348a017c01b004a0d2c306802f0a3a015c00881911f62208c40e879d108a00dc46784db00fe231a01bc34b0286075c0c880110e22490c3878cf1036206d415886410b1e161c08c81f9006e333c7e98f7680ff1154043827f0ca210340628f77013a2ec202bcd23004900be012834b0036050c3888ed50c1a490c3878cf110f624bc01780110322075c14d81b1036a3e3c2c78587023207e401b8023199e02347bb402f9256389c48e4025803600940848057132e279c4f6821d04fe354c43888451cf6271c03f8301130600440c8802f1a7e1a4c2da860f21aa157c7c7402f88a611044dc89d30bca00bc8be40578212009400d8057133e0bb44cc40578682015c70189f280af0d0409f8e030322004413f8455068232ac40b8823103a1ecc3ce884501ee012402b89db0ca2312c58d826104be2fdc6048099090a4314886413f8a3a0edc3604109804a24ac49981f7123d00961a6860d004a297a03fc30d13d100961a6860d004a2664019c30d13dd009628e802500360d34306845500fe226c44e899b04fe136c29d8819104620746ab879d108a37a44bb80110322021c02b86510cae32c44c9819f02463a24057812d006613241d08cce80671fe42158511006501fe012834d04fe08a2012c34d0c1a24bc186891e803700944ad801b02e60094084813f10d225744aa83491c4a25647a8807f184639ca09fc01b02e6009408481bd12ba25544ab82ed123104f6295813e821300944ad801b02e600944a489550a3a042411f895c821300944a48109061a2562084c891111e0d3469985cf00fe308c1a08aaa80c70dcc22383b8804b0094015801b06b20044084813d00c606840a19227037e2a6c009800b219201dc55441bf8e0e34f469584ef015e04cc03f8aa90122086a0d0d15f039206844c182ff132d068628e8313048104f648e893112562004127872909ba02bc383813d03c9042601280110211010628e82411c4e01020c0c03903b5021627781a081030bb44f84061833a24b2012cb8b004a05cc00d4025838a0184012800d0612267c44e891f046206fc0318993045608140404025810a14740128309133e247c4cc86550eea32ac0f081ef13262074062898f108a330473d89908037006c1a480191501042618d8313130d006e00d818112aa04240c0895b046e2522132c9490606251a131c50d1c3e16b4935425d8c5a18fc6d691b884b3233c181889c84a30cac000424d92920c044a3406180c22552125c30912ed09263cd898284870b841a686b31ac508de0fb895c8307137427189e8803700ac5c9400d803600340bf818321ca02ec31d8236848325dc4c5823f89ba3f8211ac345187d08ce4c38f4b131508c613b891e845726744cf8e25133508a61a08c3e844f265c4c1830313d1009613c8024843f1094213839f1a49087632a89e684372acc556849714f108664e789f30c2e27e2108c2c91796129a0d8c5570abe06c2107c4490d1e40048dd41d188ee004405a90e518ba18ec480854d03a206443558a0306fa47e209fc4e9027d07be14781ee840b118c102420b8022046442a8236840b35c42ef861e84030dd424d41fda0aa1b6a0fdc0cb09d507d61a782c083e700443f54185891a1b5c81283bb0e3d04160c2817f020907be29c844f0b7a45820f5c039228d078e33d8c4883431c14722411f83420d72003ced90bc243542cb81a7023e001c0dd909483c3018c1478cfa827b1ae4695405b82860d242748707186a016c17c401588d60784264813d0029078606b8d7516010776008863b016a240423b86ab140608ec0ec8bdb0e950746274848d00e2074442b852b21ae332c82141d98022) (ReplayFast.packedGroup 6 0x1f4036896f00ce01849308cf71a8e3bac73a896b0ebe259c3258be308d20dcc64889691e3a341c0388dc712e901a64b8806900cd01f6030816f00cd01b6033806102de0184033804301fe0d92033c06712da1c5439c802b00c201b423f847517d901c638a80d50ca601c2036c06712da01b40158c7680e3213c4b5406d80ce25b40308171213e33dc4b48439085e25bc7ac896680cf258c033919f12e203ec03f842d00c22254449807101ae25bc0d284dd00da25cc03e8b6112ea030c4b391e708863f844b2896109de177c5ba870701d101b626e851d0e5244dc40b88191ada355c3a1860f060a0c5c4b0894500da17844ba92510d4901fe4b480e109ba10dc21e896512de177c040807f1afe03744ba408180c23c4c4b9407f8e4e41f489b407d80c23aec8b880e080e3018421e8449089e25a44b38dcd12c9019e4b1807112c6019c4ba91a712c201b626e8895112641541a789730582147455c896e80cf258c0338061112a224c26e8541102e35b49328651060a258432e865512d225bc7528ded01ae37240d282e712e21bd425d850f07c6073c2b98d83235d019e4b1830f12bd018603089751236019c4b6808112ca114404a89610dfe13641a3807d012a25840308975068e1bfc48d806712da02044b2845109b23eac03f896f00ce25b40368971112a224c28e8b7f12e501fe04a896100c225d448d806712da02044b284d907e101f64b585191f55018604a896100da25c4030895f05fa0bbc4b1406180ce25b40408965123601844b78011010e019c4b1807f06bd018604a896100fa01b44b88061112a224c3338837243600440ef830501e6023204ac06d12e222544498095013a07d44ba409d8102259448d806712da01244b18b3b203902564b7808112ca246c033896d0092258c043c81f20390206036897109de019c040896300c20e6403e8177060a25840a18a4509990206036897100fa01244b0830911da251203ec06d12e21c0c4ba870712c2019c4b6891b00fa25947e6901c80fb01b44b8870312ea1c1c4b083470e0a1c0437a84bd00c22254449807d102e35b478087671aa625cc328896f0c4a177c23186a080fb01b44b8806712da018448d8093142a01f44b3896b08aa0df427f896e80db0204033806c810302044ba808712c2246c6e8834d19922e22043c049233d020637b806712da136c030891b112602044b0804912c603ec19d8cd721460bcc28d845512e6259c061896e8103019c4b684db123635244398d8f01020bb44b7408180ce25b448d90ad226e285480e896712e625ac75f896480cf020448d808712e2019c079802b011b0d944b140878102258c0b9806121fe13b438a8739224a0342040c91b04f6029a03ece2923764074730809312d625cc4b28971236e259a030c06112ea01f4040835302ee0c3c182895f12c200441a783548103258c0248961069a374403fc963069a03cc03689711a5e457a03ec06112ea25a448d80cb00563b6c4b1807d12c20d3c19c8073171d01f676d91a680e72c740af8c7280c325a448d80cb0cba01cc4b68061085a10d421d896719ee149c0b98e9312c601c618c897080c3032c32e807312da01c475b8797108201f43ea87611dc233dc4b2887107b605cc3fb896712c6149c236830500c2039418c893712c101f603884b1031d01ce21f84dd1d6e398a038c4f50e4e1c540fd896c80db05dc034c0491e6d019e0338edb233d019e4ba87151cba32cc4b14061928a0a346db404b8096014a02dc0ad07c2422a02bc057188a313433e8c4e80af015c343868118a5015e0f18c4680a72cd4342868b193d012e341868d193101260248349023d012600480ff171501061a4816d1a4500de04a8cf8806b399c23b914b0d56175c7a3401580220002006c2cb0421002600681d3008201244c1804b001a0024021816f165e005409b80530bc200d41b280370b2a015a029c041009242f2020c00d0012010c02980411311014e00680090086010402989f90e56016c0b780151af22764038865d095a273202dc00d0012010c02081c880a700340048043008221a48474041806e014c025800d001201042f08595008600d40b7801506ca04dc02bd0d5044208bc1168db50d4619dc302810f02063c2484a4041806e0104029cb2f0019012e0068bf106920934125800d17e20d24189824c8093003401ec17502b100261288008807744f48b289508013002401bd2790019002601d8001002207240008009001a05bc008851d006e262c4bb89850e4e0d0c6a4803d10da25ec6ab81d512fa17741848946806f14740048301133e266440084dd015e32dc4c88a13006e21b44398d571b1e35f429c86b91b2e263a01dc001002200ac124400980020044691800100220d8400487031f1100260008011001a00240b7834d1f3e1064097800d0076226444b8e2280770d34006816f1f3e0a8c12c8e2302fe15744104009801a05bc1a681b300a60d34006816f03660004008836100960124004803b039a015c01c807d002e38b202bcf9f00da01cc0f5801d1c5900ee01d85e90b4a1dca004c00d03b6442486f8e23001202c487d823880a70d34006816f01b604dc00080110092388c6ed85ef009606040e6404b84ca2562024c17f0aca076c447403d92ee241c4c240378e4e3c0456187648063119447b402f8a1a))) (q (q (ReplayFast.packedGroup 6 0xb42728af6805b001c01080790a5601b409b836b06de158c016805900ee101431d845f08b205dc88c807c80b300b403c88bf00da138c09b856906da156c8c08651114a234c89b88171ada3ac446b8dab0c8e231c05a827d00b100b603c80210a56001c036813706d6158c2ad8cb9005a1f942f3817700fb40245d0407980921c5c0364077804204dc1b5836f0ad2156c295808680db001c4674069804214b41b5800f06de123c008874d1d1a046c25440278042449c09b4021804201b4015856d000e156c013806880db01b4010c027000e003c010801d002e234c46786bd214d01b6003806d004e15b42ad86e901ea31fa036c8bf00120104036807700f218644634079801215a42ad802700ee191c2b680070ab6009c3748ca50d7e004463d407780da00242ad8027026e003c2b4802106da007400b802500ee36ac05e864d20f2025203bc049015e235c820889c80db009c46940698dd231fa033c20700d1009e013805f015e019446b81cb0012003c00e80b9117e012444e887b00ce3f34714406786d60dbc216844b206a22b2032c05f0012010409b800f0ad2008400e855b002e14a40b98f5b0a9641e422d86490649017e45280071525009e00391f7119e229471d8306800f017c004801d004e15a42ad80070c9230ac04e4007800e019409b405f800e04dc02f806586da1fba02fc027000e04dc1b5805f117e019439c88a5118e22b48da844904fa310c625837308ca22a2032c065004e22942ad85690c8a231c45688d304fa38aa032c55b004e15a4322805f117e001c09b836b06de0db46ce80d7085603ac45288c7115222b44698651021a09f430b820f15460eb4620405f804e001c09b85690ab600ac234901701d6108c3228e7501fa3e9c03f4027800e00966a681ca800f001c45f887b004a009c09b890b08ce22a4456844716d5001e0128027000e04dc29b84dd00be019439380671106221489b8817103235b42e38d571ad20cfc440876523c619442748423125211740c68317110e01b443f887d1ef223ac09180410d7205a2033c007114a019456f805e80cb235c0078017004a009c03c80070ada15c42ad8b6d0cc2483c0af807711060c147ca888080bf009409b836b00be3c5c469405f80be12548da405f8a6e003c00b8025004e01e41b5805f110a2234443892900da0dcc0948aad10fe237491d88ae80bf22b4007801700420074853800f002e0094013807906d6017c03283731559017e01288a9004f04dc1b58ae0804b001c007801710f6009427684ef02ee01f2012c00710f6009409188c700ce421c44c88a5004e017c18b81691121017e43d80250246231c0339087113215a42ad86d911a6017c5da88ad0c8a185c0c5405f90f60094463812300ce421c44c86d911a6008400b800f003a429c35c885d00bd01f603c8077a1fa22a2033c87b06d61254274929304b6129c8da805f115a1ae440c86171aae1cfa012c007004a229418b889080bf22fc5428f54804b04dc007848f06da005c033805f00f213bc2f28025085a118445f8a8509ba14ec40d879f029a04e409d84cd0e0e2272033c007114a019c0bb84ed23c64a62033c13706d6003c010801d002e019c94984ed2272448409890a7115a2c9c4544067800e2294463813706d60db445f8a851eaa206c3cf8305113a01dc45484ef00ce0f3a03bc00f004201946e08a7502724a1c0984027800e003c0108041004e023c098807d02ee01dc0408b24814701e405188a880ef21ec0208027001e005c03b8a7d112102060108017001e007404790a702522264008887b000e01f454288c7117e3d54411879d08aa05dc0208027029603e404f88ad10be01e453f406788b2019a03ec00f003a02e402085690ab601f43248080811f15a42ad836b204a191c0038041004e4a4c12d817711ca2e1a003c0070ad2002400e82030ab6023c32380aa811f029c2b48009003a080c0558001091e0dbc00488d70082003c010801d002e023c7469263029e1b8c85240ab8012003c00e80b90129020643d88c715de22b2003c56900120074101800f0172020404a85690012007410180a7001e158c2ad815d034e02ac2f0800724e63bc2055c137001e158c00b8077036e095405884630d3e02aa058c0170ac606dc007807708463cfc52480ab838622ba040c56900120074101800f017201042b1855b002e0d240dd8081015603ac79f815f00f242540d1891481571a6c04a40818012003c00e80b9008204dc1b7848f0ab6005c2118661161e11740b08079212a068c04080ab1d1a084a055c01d1ef902062b4855b01fe193404040a78ada15c42ad80a716da0d3490740a7a3ee007400481ff001e02e42b4855b0c8e025204ec203012b0024020800f0ab601fc1098011034d023600480fe810f468c202845d0c8d02062b4801d040601a203fc4a30476010203ec13706d60dbc92c4027804e0a2c144888280e30aac08e406d910e24a44448e83110901a611e8add0081019e2f28ef680c70ce41ab87cd0c622af4502865b0cb21ebc407806280c3050c1a4816a80830184020896280c301840b78067066e01244b081631ced010602089750676019a020c06700c20d0419c89610082258a033c06700d201f403680ff06bd01b603391f700d301f4030830b00ce01a44b6804912c2380c4ba406980d2) (ReplayFast.packedGroup 6 0x19dc35580a723c2057c08c403381ca002407a402d801a128200ec477025e03a4201401b819e034c3028603001d005616a8b7d0241003606780b501e6164c0698477001a003c1fb8015003300e406280110add005e16a8fe302410056069800d019e02d431380a508ee18dc00b800f07ee005200bc0cf016a189c05284770c6e100400ac11702de01342b7400f9ea6001e0bf80230156001a006c0b50b2611dc0068015018900362878507007e001e0238404800b05fc03c800d0241000e0018005130a012454a4005800a000c00c89f113e613740248082800b000c0248999003a00ca001c9ab13e6230c001892d000a0cfc11280110e56304c26e800f1fc214f44cc88171032208c6b685c70fa21d94003801713e22e4c6b9825300e5005e24a86d9062e255c68889bb0cba465408d80c70076006c4e4400789ba003c7f089990e0e050c46288c113be488c27489f1000e14b40c280c0801f146428e851b13be27c44e48223000f215c36f84e9091a050c0d480070b4e023a001c9f3067e304c4f9800324ee1f243e78d6d1b1e019473e89f080070c144cc89f313ce003c00b89f1067600b44f787270a4a139406f88c3061e0c5c4c289571a261b7c0d4812b025a000c6c88ecb09f6390c4ea865101724882016c9f313ce003c00b8cb313e1005e461802d13de0c144cc8311026e2612007c9e713e6003c02289f10272266417e8017130904e602289f1044a04de7b98c12805f082401741318412340201bc209006d01066aa8040807700ec0204035841200d2097cb51008104a60e8804080130024020412783b20102091c1dd0081033610480cc823f0824836411d8412306a08dcbbb008104665e08040815f02bc020410f95fa0102086c8670081042e7cd80408213082455a41058da20102081c2090eb104061048b4a81ff08241c740fb84122e5207cd165008103de5d5804081e7082467740eb92020102074c2091ccd039e1048f4681cb465c02040e384124332070c20910490376104906e81b7082475340d584123f9a068c20919c5032e1048cde8193064c02040c783360102062c209034d030e1108040817f064402040bd8412068a05ac63b008102760ca80408127082407f4063841203ea022c9f313be1c9c94789850a42037c18c8305062e27bc4cc895709da1c1c5d7800309f62b9c50289d50f9619448be8b19159900f63218040801f00644f3800f13e226ac4f98225002f304c2768016801f00644ef89e7000a27cc015810b012627240078209118a230439380df09ae32cc4f7833b060a0c5c4cc895700062b9c89d87cb0d721b0c35d8d571a222fa44dd856700c5003e39c80df001e0102016ce690a4a139401584a50dae4094477803d005a1d54022873107f23ca405e8380807b00ac54786e11929001601e89e7012627cc49680050c9e2722002c09d23ca0cec88189f10e4e231446084ed0a06142429289df02e2427c4ea83db000a26643838143099a05941c880c50cba106a002c3db09ae122c29187270a6a35a46b0817910da1b0c35d8395072e171c6ab90a917d205440a98613000a049c100409d9376440c4f8833b0e4e427c59f89d4812700644d54061816a010201ec01913de0c644d5401993ce00f44f9801902e6024c4f8892d00120184020409393de1bdc0b989f100120104186899904ae35e2030ceeb1392192c05f8100803300644c28301133200240158173069235e40308f9f21362bfc54d8be48033230c04e89ef02e600645f94065942a024c80e89df139246dc4dd402f99c63f9c31e8064800f001c01740bd800e097205dc00704c502e60038fd4803f001c00f40b1800e2d12057c0070c5d02ae00384288153001c6d640a7800e0a92051c0072251027e0038e80813b001c7ed4095800e388a047c007018d023600385d2810f001c5dc4081800e3bfa03ec0071c3d01e60038dee80ef001c0644071800e377a036c0071b4901a60038cac80cf001c2b94023800e008a032c089156d017e00382ae80b306e46c586ee80ab023407a40318012010410b80fe805b00ac6c440278c720102012c0070bf616ac70f85730d5e1d5a010c5071f51007600380110092002436c88e311ce0414066858716ca0074869862b0c0200943a88da100e100760d581872466068a00bc0071186004436c875501522d944ef84d7002e279c28c853d102e35b47088d491331005e0038755015214a42769218801f0f9c04f861d0c9602fc57c4007800e003c02f806523ee231c45f88d7009222740e5887b1a9221cc6c78caa801f0db409b836f0062001c68181370042449c1b5800f003a02ec00b8069004e00b40048058805b0044007855b0082069c02a4017802e009e2b4801d040d005e007801d000e340c05d80170c7201fa00bc00f003a001c68180bb002d009600480178ade0102003c8d3004a001c03c806d026e003c1b7801710f6009c45f851d01ea00b466b88d7100a05dc0514027804e001a012c025000d00c68bb81ca805b01e445240078ab6019c003802d0ad2191446388d3115a185c03b40078042001c018813680ef01b400385630ab6179c8048ca080cf156c01685690c8a0084003836b003a01dc01584e5093e32544878ca705aa019a03bc55b005a15a4322802d00f20dac007801d017601660bb88ad02922b22016c021026e)) (q (ReplayFast.packedGroup 6 0x13463b40178a3a1c9c21e80170a750056002800b000e005403d8002802b29bc00a830f1305004e537852b002627745378727251e260c00ac01114de000c4d48a1910ea1f4419f8c7d0ce61fbc1cf866f22da17ec00a8061024d004e393800300f6004c00bc8171ada2ff43b240138a2e141429c91bb134210f46ce89a4800b002c0018a6f000e00344f589f9135e001429589e30caa0cfc50a88171ada4992002c00d0016001c4fc800302fe19540098061015a013400b8c7d0ce6378422f83dd0fde3e946ce87e5003e039c25d8004802f164c0988c7c802700340058007000605fc00789f9135e195413e8c58801f19cc6f085610fde45141cf8131015d0036537800f01f20034005800304fa19cc60f8c58801f001c0318000801b001c4d4800713621cac00780190a5e001c005817f001a03a401780130166018c084401392f2000c56983ab134a009421e89ad204a07040998abf16ba2d0410a8471041a005c349400d801e001c4d8800b000614bc01e806101f2269421e800d105603dc20589a107b20e4c00990a1204a26b2006c00b000e0064007801b021a03e4030803d0a5e05fc0648025135a1b5c006801319d6364a00dc0f900c200f40bf872f0e6202242cc882b004a01fc4d68749010202440548718801f001c4d880110e56003c01e80610216006c3aa400f800e00744d680190a5e002c0bf8021032e0664012845f01ae462c1ee87ef1f4a12ec263802301b2003a011c7ef09760f746ce845f1f4a00440bf80ad004602ac002c00519d5009626d89b100060eac4d28eaf087a21c443987f71b1e38a429d89a709e6023464989a0804714bc0bf845f01ae462c1ee87ef1f4a1f9401284bb001f02ec00740218a5e03444a5802115a630343f240219362000c1d589a51d5e10f4438884505090076008852f000e002c0bf86d9019a1d5c3aa80690e62164c00e80d11296047c0bd804f154d0076040871a8037143c29787470dca102c5b88cea8033002c00c80f90186308400140198a5e040c00880fe800f002c003867302de000c60f8ba4800f05bc005845f01ae0f743f78fa5043e03b401980070992254a00bc017108235b400c89a913da21dc4e940199092363c42087f11c5227944e889b70ca614e42798c92802f005c4e984391371005e227843d1369005609a89a8801b11c4297800b02fe00f407b80f90082016c2cc80030a160f7c04f80a9010a0eec336800c8027000c4d389a91362269428c8908801b015c025868900a5002e23b800b001a02d4030811100260034075882b002a04a46754015801a0184075800b08ee04441be8104802707b4355400d801611dc0068637002604448a5808b01d203440a28016802700340bf84770c6e016c005801d013e0054083801900421664009801b00f9004e006802101d200448b884770c6e002c00e801907ea05fc02d809f002a041c2978043001e05143ad801319d6008c037814108de178c572860715d6056c50b8028804311dc00686370016007400c817f00b6027c00a81070a5e3c5c201802107be008c3ad915b002203142aa858d0cee2f12011c17f0202028c00dc5cd00762f1200cc52f01a202f4077802118a90036005847702fe00340b780ed02260454016801588ee002c00e817f002a0594068801b01410036005803500463cac019847702fe16bc026801d001a2ff478a811100520d4417580190c4e006c071869919b60fdc1ff81af186602c460a8d9d00ee03c408e401980463cac00c4029831230446168cdb005100d6005804d00463cac0e34033815a055c04d402d80a202aa00ac477022602b400a40238016008c0568093240e3062011c4770016044406e86a8803b00fc01c8110802b03b4523400d82fe002c00680ad0166025400a9207009a306200ac00d002a05fc0598095015a197c0528019809a29aa00ac0b3015a002c23b817f0b26100400d83f7002a198c5b680a700da124400785150026056c523401582fe006c04f8477002a006404386a88033002c23b817f001e004c035805d0982291a00ac47703d21aa2006c00b08ee0444006801501c2452c068801780ea33aa00ac0cb0a560384204400d88ee002c089816f009a044401c807f0036079c02681c68017033c00680b501e6002c297801502de0134200856e802b033c00680b501e6002c200859308ee006408b400d801614ac006852f0126005407e914b00fe034467580db08dd005623b800b0a5e003404986a701b62e42006c00b0a5603ac6758a39019e034c0bf80eb008e008c005852b19d61664030852f1056004400b807f024638fc08786070151002e00680150016006c00e812f01d601841ef882b00222b4403f401d801a0054005801b08ee20fc05e401b8b2602f405a401588ee00340bf80d30156033c011804701d6101c06a8011019e03cc2b7400d819e034c23b817f001a0054011804700bd00560bf800d08ee005435285cd0b1a006c00e83df00ce11bc01680cf01a6002c06280eb00c233ac01980090a1e1b3c05b817c8037034c067800d017e065c0bf802302aa124c01b80bf002201fc07e8b90802b00b400680d7019e034c23b817f003600d400880bf0332065c06d802300fe03ec01d867700ce01c40369171053e005435b403b8b9a442a01ac477001a280c0068477003600d404e80d702fe) (ReplayFast.packedGroup 4 0x400780070016002400280110006284402a90570381001e0058009000e004400780030e060d84508876b00aa00340998b41168e09145868f09002d003e0058014800f002c02a800900361cb40038f030025001e00580550022006c50880190186001433a8833000e003c410401b8016002400180128033002c061801123b200140088058800f001452b8a4d056a290a001c011000617fc02a4003800e00640088133000a269c378802b000a26a4180898d1a9e2cac0bb927305e226840018e831345006600280071e5d005e59c8b408027004c0024015800a0024009c30f2119003e3a787490132025a006c12503f9002e0188062800f0c3c002c0110056260c0028011006225e2002c35301ea0c6400889870bfe00444c084d10a3200c403180f512f2001482a898b0e560cec003891d142a205c18b8d6d128e1d943288e13205e26144bf80270bc2406a003c01113fe25e2002c01120ad000e0058003000a19444068c1e800b002c0018a6f000e00144f689b104fa003422f83dd1b3a27042278c4a801b000c13e8938800b0014005800314de001c006817f002600544d4800f0ce6269421e80171936136423889a0801f29bc4d4800308be035c8c583dd1b3a003c4d08061089e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27243 : (runProg 6 (evenMask 217) (s27243,get4 s27243 0) p27243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h28 h29 h30 h64 h76 h78 h79 h87 h88 h93 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27243 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5440,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1989,(R Z7570 u88 88),Z1989,Z1989⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z193 u76 76),Z4004,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1212,(R Z6772 u16 16),Z1212,Z1212⟩,⟨Z2096,(R (R Z7807 u64 64) u128 128),Z2096,Z2096⟩,Z2846⟩,⟨⟨Z384,Z4584,Z384,Z384⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z7015 u64 64) u128 128),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R u45 Z2312 45),(R u107 Z3028 107)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5121 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1771,Z1771⟩,(R u49 Z2530 49),Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,Z5760,Z1126,Z1126⟩,⟨Z2041,(R (R Z7629 u64 64) u128 128),Z2041,Z2041⟩,Z2757⟩,⟨⟨(R Z268 u14 14),(R (R Z4150 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1296,(R Z6824 u88 88),Z1296,Z1296⟩,⟨Z2202,(R (R Z7845 u64 64) u128 128),Z2202,Z2202⟩,(R Z2887 u128 128)⟩,⟨⟨Z455,(R (R Z4758 u14 14) u78 78),Z455,Z455⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z7162 u64 64) u128 128),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,(R u45 Z2335 45),(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z931,(R (R Z5148 u14 14) u78 78),Z931,Z931⟩,⟨(R u107 Z1828 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2591 49),Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1149 23),(R (R Z6098 u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2059,(R Z7669 u88 88),Z2059,Z2059⟩,Z2779⟩,⟨⟨(R Z298 u78 78),(R (R Z4173 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1327,(R Z6917 u16 16),Z1327,Z1327⟩,(R u107 Z2232 107),Z2962⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4872,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z7226 u64 64) u128 128),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,(R (R Z2460 u16 16) u64 64),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u28 Z991 28),(R (R Z5164 u14 14) u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1875,(R Z7426 u88 88),Z1875,Z1875⟩,Z2650,Z3575⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3876,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u23 Z1167 23),(R (R Z6650 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2080,Z7705,Z2080,Z2080⟩,Z2816⟩,⟨⟨Z354,Z4340,Z354,Z354⟩,⟨Z1360,Z6963,Z1360,Z1360⟩,(R u43 (R u12 Z2251 12) 43),Z2989⟩,⟨⟨(R u79 Z764 79),(R (R Z5090 u14 14) u78 78),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z7294 u16 16),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,(R u113 Z2512 113),(R Z3232 u64 64)⟩,⟨⟨(R u28 Z1007 28),(R (R Z5180 u14 14) u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u109 Z1925 109),Z7466,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2672,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z5503,Z1095,Z1095⟩,⟨Z1993,(R (R (R Z7577 u64 64) u88 88) u128 128),Z1993,Z1993⟩,(R u113 Z2725 113)⟩,⟨⟨(R u1 Z205 1),Z4032,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1216,Z6788,Z1216,Z1216⟩,⟨Z2101,(R (R Z7817 u64 64) u128 128),Z2101,Z2101⟩,Z2853⟩,⟨⟨Z392,Z4644,Z392,Z392⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z7033 u64 64) u128 128),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R u109 Z2317 109),(R u107 Z3037 107)⟩,⟨⟨Z904,(R (R Z5125 u14 14) u78 78),Z904,Z904⟩,⟨Z1779,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z1779,Z1779⟩,(R u113 Z2550 113),Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,Z5783,Z1130,Z1130⟩,⟨(R Z2047 u111 111),(R Z7641 u88 88),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2764⟩,⟨⟨(R Z273 u14 14),(R (R Z4156 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1305 u93 93),Z6859,(R Z1305 u93 93),(R Z1305 u93 93)⟩,Z2206,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u12 Z475 12),(R (R Z4762 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1558,(R Z7186 u16 16),Z1558,Z1558⟩,(R u109 Z2358 109),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z936,(R (R Z5152 u14 14) u78 78),Z936,Z936⟩,⟨Z1849,(R Z7399 u88 88),Z1849,Z1849⟩,(R u113 Z2605 113),Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1153 23),Z6318,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2063,(R Z7675 u88 88),Z2063,Z2063⟩,Z2783⟩,⟨⟨(R u23 Z306 23),(R (R Z4177 u14 14) u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1341,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1341,Z1341⟩,(R u107 Z2239 107),Z2973⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5076 u14 14) u78 78),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u79 Z1604 79),(R Z7239 u30 30),(R u79 Z1604 79),(R u79 Z1604 79)⟩,(R (R Z2484 u111 111) u128 128),Z3191⟩,⟨⟨Z995,(R (R Z5168 u14 14) u78 78),Z995,Z995⟩,⟨Z1880,(R Z7430 u88 88),Z1880,Z1880⟩,Z2659,Z3614⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨(R u23 Z1172 23),Z6734,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2084,(R (R Z7711 u64 64) u128 128),Z2084,Z2084⟩,Z2827⟩,⟨⟨Z363,Z4422,Z363,Z363⟩,⟨Z1386,(R Z6971 u88 88),Z1386,Z1386⟩,(R u107 Z2271 107),Z2993⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R (R Z5095 u14 14) u78 78),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7307 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2516 113),Z3237⟩,⟨⟨Z1019,(R (R Z5184 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1955,(R (R Z7488 u64 64) u128 128),Z1955,Z1955⟩,Z2676,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,Z5614,Z1101,Z1101⟩,⟨Z2006,(R Z7597 u30 30),Z2006,Z2006⟩,Z2736⟩,⟨⟨(R u65 Z226 65),(R (R Z4128 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1221,Z6798,Z1221,Z1221⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7829 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2863⟩,⟨⟨(R Z402 u88 88),Z4692,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u28 Z1426 28),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u28 Z1426 28),(R u28 Z1426 28)⟩,(R u109 Z2326 109),(R u107 Z3045 107)⟩,⟨⟨Z920,(R (R Z5130 u14 14) u78 78),Z920,Z920⟩,⟨Z1784,(R (R Z7366 u16 16) u30 30),Z1784,Z1784⟩,(R u113 Z2554 113),Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z5787,Z1140,Z1140⟩,⟨Z2051,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z2051,Z2051⟩,Z2771⟩,⟨⟨Z285,(R (R Z4165 u14 14) u78 78),Z285,Z285⟩,⟨(R u28 Z1310 28),(R (R Z6877 u64 64) u128 128),(R u28 Z1310 28),(R u28 Z1310 28)⟩,(R u43 Z2222 43),(R u113 Z2928 113)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4766 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z7193 u30 30),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R u45 (R u43 Z2383 43) 45),(R u109 Z3139 109)⟩,⟨⟨Z971,(R (R Z5156 u14 14) u78 78),Z971,Z971⟩,⟨Z1858,Z7412,Z1858,Z1858⟩,(R u113 Z2616 113),Z3528⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1157 23),(R Z6462 u88 88),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2067,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2067,Z2067⟩,Z2787⟩,⟨⟨Z330,(R (R Z4182 u14 14) u78 78),Z330,Z330⟩,⟨Z1351,(R Z6937 u30 30),Z1351,Z1351⟩,(R u43 Z2243 43),Z2979⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5081 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z7263 u30 30),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u49 Z2495 49),Z3204⟩,⟨⟨Z999,(R (R Z5172 u14 14) u78 78),Z999,Z999⟩,⟨Z1886,Z7436,Z1886,Z1886⟩,Z2663,Z3619⟩⟩,⟨⟨⟨Z179,Z3884,Z179,Z179⟩,⟨(R u23 Z1204 23),Z6740,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2088,(R Z7772 u30 30),Z2088,Z2088⟩,(R Z2836 u87 87)⟩,⟨⟨Z372,Z4448,Z372,Z372⟩,⟨(R Z1407 u92 92),(R Z6980 u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R Z2294 u76 76),Z2997⟩,⟨⟨(R u79 Z812 79),(R (R Z5099 u14 14) u78 78),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1731,(R Z7321 u16 16),Z1731,Z1731⟩,(R u113 Z2520 113),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5188 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1964,(R (R Z7503 u30 30) u88 88),Z1964,Z1964⟩,Z2680,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z5697,Z1108,Z1108⟩,⟨Z2021,Z7610,Z2021,Z2021⟩,Z2749⟩,⟨⟨(R u65 Z239 65),(R (R Z4140 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1278,Z6807,Z1278,Z1278⟩,⟨Z2176,Z7837,Z2176,Z2176⟩,Z2867⟩,⟨⟨(R u1 Z414 1),(R (R Z4752 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R (R Z7109 u30 30) u88 88),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,(R u45 Z2330 45),(R Z3099 u128 128)⟩,⟨⟨Z924,(R (R Z5134 u14 14) u78 78),Z924,Z924⟩,⟨(R u107 Z1815 107),(R Z7379 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2558 113),Z3394⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z5854,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2055,(R Z7663 u88 88),Z2055,Z2055⟩,Z2775⟩,⟨⟨(R Z294 u78 78),(R (R Z4169 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1317,Z6909,Z1317,Z1317⟩,(R u107 Z2226 107),Z2946⟩,⟨⟨Z512,Z4810,Z512,Z512⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R Z7214 u64 64) u128 128),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,(R Z2456 u64 64),Z3158⟩,⟨⟨Z986,(R (R Z5160 u14 14) u78 78),Z986,Z986⟩,⟨Z1863,Z7421,Z1863,Z1863⟩,Z2645,Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1161 23),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2076,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2076,Z2076⟩,(R u23 Z2802 23)⟩,⟨⟨(R u79 Z341 79),Z4268,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1355 u92 92),(R (R Z6945 u64 64) u128 128),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u43 Z2247 43),Z2985⟩,⟨⟨(R u79 Z752 79),(R (R Z5085 u14 14) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1654,(R (R Z7271 u64 64) u128 128),Z1654,Z1654⟩,(R u113 Z2508 113),(R Z3208 u128 128)⟩,⟨⟨(R u28 Z1003 28),(R (R Z5176 u14 14) u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1890,(R Z7457 u30 30),Z1890,Z1890⟩,Z2668,Z3635⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3978 u14 14) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1208 23),(R (R Z6763 u64 64) u128 128),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2092,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2092,Z2092⟩,Z2840⟩,⟨⟨(R Z379 u16 16),Z4492,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1411 u92 92),(R Z7005 u30 30),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2306 45),(R u43 Z3009 43)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5117 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R Z7326 u16 16),Z1755,Z1755⟩,(R u49 Z2526 49),Z3324⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5192 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1981,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1981,Z1981⟩,(R u49 Z2688 49),Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3712,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1091 u87 87),Z5478,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1990,(R Z7574 u88 88),Z1990,Z1990⟩,(R u113 Z2718 113)⟩,⟨⟨Z194,Z4012,Z194,Z194⟩,⟨Z1213,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1213,Z1213⟩,⟨Z2097,Z7813,Z2097,Z2097⟩,Z2847⟩,⟨⟨Z386,Z4592,Z386,Z386⟩,⟨(R u28 Z1417 28),(R (R Z7021 u64 64) u128 128),(R u28 Z1417 28),(R u28 Z1417 28)⟩,(R u109 Z2314 109),(R u107 Z3031 107)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5122 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1774,Z1774⟩,(R u49 Z2531 49),Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,Z5771,Z1127,Z1127⟩,⟨(R Z2043 u111 111),(R (R Z7632 u64 64) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2759⟩,⟨⟨(R Z269 u14 14),(R (R Z4151 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1301 u93 93),(R Z6825 u88 88),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2203,(R (R Z7850 u64 64) u128 128),Z2203,Z2203⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z459,(R (R Z4759 u14 14) u78 78),Z459,Z459⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z7175 u16 16),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,(R u45 Z2337 45),(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z932,(R (R Z5149 u14 14) u78 78),Z932,Z932⟩,⟨Z1833,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1833,Z1833⟩,(R u113 Z2602 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1150 23),(R (R Z6230 u64 64) u128 128),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2060,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2060,Z2060⟩,Z2780⟩,⟨⟨(R Z299 u78 78),(R (R Z4174 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1338,(R Z6919 u16 16),Z1338,Z1338⟩,(R u107 Z2233 107),Z2963⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4888,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u29 Z1585 29),(R Z7230 u88 88),(R u29 Z1585 29),(R u29 Z1585 29)⟩,Z2479,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z992,(R (R Z5165 u14 14) u78 78),Z992,Z992⟩,⟨Z1876,(R Z7427 u88 88),Z1876,Z1876⟩,Z2651,Z3589⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3877,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1168 23),(R (R Z6698 u64 64) u128 128),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2081,Z7707,Z2081,Z2081⟩,Z2818⟩,⟨⟨Z356,Z4354,Z356,Z356⟩,⟨(R u28 Z1361 28),Z6967,(R u28 Z1361 28),(R u28 Z1361 28)⟩,(R u43 (R u12 Z2252 12) 43),Z2990⟩,⟨⟨(R u79 Z767 79),(R (R Z5092 u14 14) u78 78),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z7295 u16 16) u88 88),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R u113 Z2513 113),(R Z3234 u64 64)⟩,⟨⟨Z1008,(R (R Z5181 u14 14) u78 78),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R (R Z7467 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2673,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,Z5588,Z1096,Z1096⟩,⟨Z1994,Z7580,Z1994,Z1994⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z207 1),Z4036,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1217,(R (R Z6792 u64 64) u128 128),Z1217,Z1217⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7821,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2856⟩,⟨⟨Z394,Z4676,Z394,Z394⟩,⟨(R u28 Z1422 28),(R (R Z7036 u64 64) u128 128),(R u28 Z1422 28),(R u28 Z1422 28)⟩,(R u109 Z2322 109),(R u107 Z3041 107)⟩,⟨⟨Z905,(R (R Z5126 u14 14) u78 78),Z905,Z905⟩,⟨Z1780,(R Z7350 u16 16),Z1780,Z1780⟩,(R u113 Z2551 113),Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,Z5784,Z1131,Z1131⟩,⟨(R Z2048 u111 111),(R (R (R Z7642 u64 64) u88 88) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2768⟩,⟨⟨Z276,(R (R Z4158 u14 14) u78 78),Z276,Z276⟩,⟨(R Z1306 u93 93),(R (R Z6862 u64 64) u128 128),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u43 Z2212 43),(R (R Z2892 u88 88) u128 128)⟩,⟨⟨Z495,(R (R Z4763 u14 14) u78 78),Z495,Z495⟩,⟨Z1560,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1560,Z1560⟩,(R u109 Z2360 109),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u23 Z941 23),(R (R Z5153 u14 14) u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1850,Z7406,Z1850,Z1850⟩,(R u113 Z2612 113),Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1154 23),Z6342,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2064,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2064,Z2064⟩,Z2784⟩,⟨⟨(R u23 Z310 23),(R (R Z4178 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1342,Z6933,Z1342,Z1342⟩,(R u107 Z2240 107),Z2975⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5078 u14 14) u78 78),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1605,Z7240,Z1605,Z1605⟩,(R (R Z2485 u111 111) u128 128),Z3193⟩,⟨⟨Z996,(R (R Z5169 u14 14) u78 78),Z996,Z996⟩,⟨Z1882,(R Z7432 u88 88),Z1882,Z1882⟩,Z2660,Z3615⟩⟩,⟨⟨⟨Z173,Z3881,Z173,Z173⟩,⟨(R u23 Z1173 23),Z6735,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2085,Z7728,Z2085,Z2085⟩,Z2830⟩,⟨⟨Z365,Z4424,Z365,Z365⟩,⟨Z1397,(R (R Z6973 u30 30) u88 88),Z1397,Z1397⟩,(R u107 Z2273 107),Z2994⟩,⟨⟨(R (R u79 Z775 79) u111 111),(R (R Z5096 u14 14) u78 78),(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7317 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2517 113),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z1025,(R (R Z5185 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1956,(R Z7489 u88 88),Z1956,Z1956⟩,Z2677,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,Z5642,Z1102,Z1102⟩,⟨Z2017,(R Z7601 u30 30),Z2017,Z2017⟩,Z2742⟩,⟨⟨(R u65 Z227 65),(R (R Z4130 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1227,Z6800,Z1227,Z1227⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7833,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z403 u88 88),Z4716,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z7100,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,(R u109 Z2327 109),Z3052⟩,⟨⟨Z921,(R (R Z5131 u14 14) u78 78),Z921,Z921⟩,⟨(R u43 Z1789 43),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2555 113),Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,Z5796,Z1141,Z1141⟩,⟨Z2052,(R Z7660 u88 88),Z2052,Z2052⟩,Z2772⟩,⟨⟨Z286,(R (R Z4166 u14 14) u78 78),Z286,Z286⟩,⟨(R u28 Z1311 28),(R (R Z6883 u64 64) u128 128),(R u28 Z1311 28),(R u28 Z1311 28)⟩,(R u43 Z2223 43),(R u113 Z2934 113)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4767 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1569 u78 78) u93 93),Z7194,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,(R u45 (R u43 Z2393 43) 45),(R u109 Z3143 109)⟩,⟨⟨(R Z983 u87 87),(R (R Z5157 u14 14) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1859,(R Z7414 u30 30),Z1859,Z1859⟩,(R u113 Z2617 113),Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1158 23),(R Z6486 u88 88),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2068,(R Z7682 u88 88),Z2068,Z2068⟩,Z2795⟩,⟨⟨(R u79 Z331 79),(R (R Z4184 u14 14) u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1352,Z6938,Z1352,Z1352⟩,(R u43 Z2244 43),Z2982⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5082 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1625,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1625,Z1625⟩,(R u49 Z2505 49),(R Z3205 u128 128)⟩,⟨⟨(R u28 Z1000 28),(R (R Z5173 u14 14) u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1887,Z7440,Z1887,Z1887⟩,Z2664,Z3620⟩⟩,⟨⟨⟨Z180,Z3885,Z180,Z180⟩,⟨(R u23 Z1205 23),Z6742,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2089,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2089,Z2089⟩,(R Z2837 u87 87)⟩,⟨⟨(R Z375 u16 16),Z4458,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1408 u92 92),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2299 45),Z2998⟩,⟨⟨(R u79 Z813 79),(R (R Z5100 u14 14) u78 78),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1742,(R (R Z7323 u16 16) u30 30),Z1742,Z1742⟩,(R u113 Z2521 113),(R Z3263 u111 111)⟩,⟨⟨(R Z1038 u88 88),(R (R Z5189 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,(R Z7504 u88 88),Z1967,Z1967⟩,Z2681,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,Z5700,Z1111,Z1111⟩,⟨Z2022,(R (R Z7611 u64 64) u128 128),Z2022,Z2022⟩,Z2750⟩,⟨⟨Z244,(R (R Z4142 u14 14) u78 78),Z244,Z244⟩,⟨Z1283,Z6810,Z1283,Z1283⟩,⟨Z2177,(R (R Z7841 u64 64) u128 128),Z2177,Z2177⟩,Z2869⟩,⟨⟨(R u65 Z437 65),(R (R Z4753 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,(R u45 Z2331 45),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z926,(R (R Z5135 u14 14) u78 78),Z926,Z926⟩,⟨(R u107 Z1818 107),(R Z7380 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2575,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),(R (R Z6026 u64 64) u128 128),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2056,(R Z7664 u88 88),Z2056,Z2056⟩,Z2776⟩,⟨⟨(R Z295 u78 78),(R (R Z4170 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u28 Z1321 28),Z6910,(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u107 Z2228 107),Z2952⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4865,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u29 Z1576 29),(R Z7215 u88 88),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R Z2457 u16 16),Z3163⟩,⟨⟨(R Z988 u87 87),(R (R Z5161 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1866,(R (R Z7422 u64 64) u128 128),Z1866,Z1866⟩,Z2646,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1162 23),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2077,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2077,Z2077⟩,(R u23 Z2805 23)⟩,⟨⟨(R u79 Z344 79),Z4276,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1356 u92 92),(R Z6959 u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u43 Z2248 43),Z2986⟩,⟨⟨(R u79 Z753 79),(R (R Z5086 u14 14) u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z7277 u64 64) u128 128),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R u113 Z2509 113),Z3209⟩,⟨⟨(R u28 Z1004 28),(R (R Z5177 u14 14) u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u45 Z1892 45),(R Z7459 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2669,Z3637⟩⟩,⟨⟨⟨Z190,(R (R Z3980 u14 14) u78 78),Z190,Z190⟩,⟨(R u23 Z1209 23),(R Z6766 u16 16),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2093,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2093,Z2093⟩,Z2841⟩,⟨⟨Z380,Z4556,Z380,Z380⟩,⟨Z1412,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1412,Z1412⟩,(R u45 Z2309 45),(R u43 Z3011 43)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5118 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z7327 u16 16),Z1756,Z1756⟩,(R u49 Z2527 49),Z3325⟩,⟨⟨Z1042,Z5342,Z1042,Z1042⟩,⟨Z1982,(R (R Z7545 u64 64) u128 128),Z1982,Z1982⟩,(R u113 Z2708 113),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1093 u93 93),Z5491,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1991,(R Z7575 u88 88),Z1991,Z1991⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z195 1),Z4016,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1214,Z6779,Z1214,Z1214⟩,⟨Z2099,(R (R Z7814 u64 64) u128 128),Z2099,Z2099⟩,Z2850⟩,⟨⟨Z388,Z4600,Z388,Z388⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z7030 u64 64) u128 128),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R u109 Z2315 109),(R u107 Z3033 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5123 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,(R (R Z7338 u16 16) u88 88),Z1775,Z1775⟩,(R u49 Z2532 49),Z3353⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,Z5772,Z1128,Z1128⟩,⟨(R Z2044 u111 111),(R Z7635 u88 88),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2762⟩,⟨⟨(R Z271 u14 14),(R (R Z4152 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1302 u93 93),(R (R (R Z6828 u64 64) u88 88) u128 128),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2204,(R (R Z7851 u64 64) u128 128),Z2204,Z2204⟩,(R Z2889 u88 88)⟩,⟨⟨(R u12 Z463 12),(R (R Z4760 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z7176 u16 16) u88 88),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,(R u109 Z2356 109),Z3105⟩,⟨⟨Z933,(R (R Z5150 u14 14) u78 78),Z933,Z933⟩,⟨Z1837,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1837,Z1837⟩,(R u113 Z2603 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1151 23),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2061,(R Z7673 u88 88),Z2061,Z2061⟩,Z2781⟩,⟨⟨Z300,(R (R Z4175 u14 14) u78 78),Z300,Z300⟩,⟨Z1339,(R (R Z6920 u16 16) u88 88),Z1339,Z1339⟩,(R u107 Z2234 107),Z2965⟩,⟨⟨(R u107 Z558 107),(R (R Z5073 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z7234 u88 88),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,(R (R Z2482 u111 111) u128 128),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z993,(R (R Z5166 u14 14) u78 78),Z993,Z993⟩,⟨Z1877,(R Z7428 u88 88),Z1877,Z1877⟩,Z2653,Z3591⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3878,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u23 Z1170 23),Z6714,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2082,Z7708,Z2082,Z2082⟩,Z2819⟩,⟨⟨Z357,Z4356,Z357,Z357⟩,⟨(R u28 Z1362 28),Z6969,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R u107 Z2269 107),Z2991⟩,⟨⟨(R (R u79 Z772 79) u111 111),(R (R Z5093 u14 14) u78 78),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z7303 u16 16),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,(R u113 Z2514 113),(R Z3235 u64 64)⟩,⟨⟨(R u28 Z1009 28),(R (R Z5182 u14 14) u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 Z1931 109),Z7484,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2674,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,Z5592,Z1098,Z1098⟩,⟨Z1995,Z7584,Z1995,Z1995⟩,Z2731⟩,⟨⟨(R u65 Z221 65),Z4044,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1218,Z6793,Z1218,Z1218⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7822 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2859⟩,⟨⟨Z397,Z4684,Z397,Z397⟩,⟨(R u28 (R u12 Z1423 12) 28),(R (R Z7052 u64 64) u128 128),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,(R u109 Z2323 109),(R u107 Z3042 107)⟩,⟨⟨Z906,(R (R Z5128 u14 14) u78 78),Z906,Z906⟩,⟨Z1781,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1781,Z1781⟩,(R u113 Z2552 113),Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,Z5785,Z1138,Z1138⟩,⟨Z2049,(R (R Z7652 u30 30) u88 88),Z2049,Z2049⟩,Z2769⟩,⟨⟨Z277,(R (R Z4160 u14 14) u78 78),Z277,Z277⟩,⟨Z1307,(R (R Z6868 u64 64) u128 128),Z1307,Z1307⟩,(R u43 Z2213 43),(R u49 Z2902 49)⟩,⟨⟨Z505,(R (R Z4764 u14 14) u78 78),Z505,Z505⟩,⟨Z1563,Z7189,Z1563,Z1563⟩,(R u109 Z2361 109),(R u109 Z3134 109)⟩,⟨⟨Z960,(R (R Z5154 u14 14) u78 78),Z960,Z960⟩,⟨Z1853,(R (R Z7410 u64 64) u128 128),Z1853,Z1853⟩,(R u113 Z2613 113),Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1155 23),(R (R Z6346 u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2065,(R Z7678 u88 88),Z2065,Z2065⟩,Z2785⟩,⟨⟨(R Z322 u15 15),(R (R Z4179 u14 14) u78 78),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1343,(R Z6934 u88 88),Z1343,Z1343⟩,(R (R u107 Z2241 107) u111 111),Z2976⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5079 u14 14) u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u79 Z1608 79),Z7246,(R u79 Z1608 79),(R u79 Z1608 79)⟩,(R (R Z2486 u111 111) u128 128),Z3202⟩,⟨⟨(R u28 Z997 28),(R (R Z5170 u14 14) u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1884,(R (R (R Z7433 u64 64) u88 88) u128 128),Z1884,Z1884⟩,Z2661,Z3616⟩⟩,⟨⟨⟨Z174,Z3882,Z174,Z174⟩,⟨(R u23 Z1202 23),(R Z6736 u88 88),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2086,(R (R Z7729 u64 64) u128 128),Z2086,Z2086⟩,Z2834⟩,⟨⟨Z366,Z4432,Z366,Z366⟩,⟨Z1403,(R Z6974 u88 88),Z1403,Z1403⟩,(R u107 Z2274 107),Z2995⟩,⟨⟨(R (R u79 Z776 79) u111 111),(R (R Z5097 u14 14) u78 78),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2518 113),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z1031,(R (R Z5186 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1959,Z7490,Z1959,Z1959⟩,Z2678,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z5669,Z1105,Z1105⟩,⟨Z2018,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2018,Z2018⟩,Z2745⟩,⟨⟨(R u65 Z232 65),(R (R Z4132 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z6801,Z1254,Z1254⟩,⟨Z2155,Z7834,Z2155,Z2155⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z404 u88 88),Z4724,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z7101,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,(R (R u109 Z2328 109) u111 111),(R u28 Z3067 28)⟩,⟨⟨Z922,(R (R Z5132 u14 14) u78 78),Z922,Z922⟩,⟨(R u43 Z1801 43),(R Z7374 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2556 113),Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z5803,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2053,(R Z7661 u88 88),Z2053,Z2053⟩,Z2773⟩,⟨⟨Z289,(R (R Z4167 u14 14) u78 78),Z289,Z289⟩,⟨Z1315,Z6902,Z1315,Z1315⟩,(R u43 Z2224 43),(R u113 Z2937 113)⟩,⟨⟨(R Z510 u78 78),Z4806,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1570 u78 78) u93 93),Z7200,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,(R u45 (R u43 Z2394 43) 45),(R u109 Z3145 109)⟩,⟨⟨(R Z984 u87 87),(R (R Z5158 u14 14) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1860,Z7415,Z1860,Z1860⟩,Z2628,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1159 23),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2069,(R Z7683 u88 88),Z2069,Z2069⟩,(R u23 Z2796 23)⟩,⟨⟨Z333,(R (R Z4186 u14 14) u78 78),Z333,Z333⟩,⟨Z1353,Z6942,Z1353,Z1353⟩,(R u43 Z2245 43),Z2983⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R Z5083 u14 14) u78 78),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u28 Z1630 28),Z7268,(R u28 Z1630 28),(R u28 Z1630 28)⟩,(R u113 Z2506 113),(R Z3206 u128 128)⟩,⟨⟨Z1001,(R (R Z5174 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1888,Z7442,Z1888,Z1888⟩,Z2665,Z3632⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,⟨(R u23 Z1206 23),(R Z6748 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2090,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2090,Z2090⟩,(R Z2838 u87 87)⟩,⟨⟨(R Z377 u16 16),Z4460,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1409 u92 92),Z6984,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2300 45),Z2999⟩,⟨⟨Z823,(R (R Z5101 u14 14) u78 78),Z823,Z823⟩,⟨Z1749,(R Z7324 u16 16),Z1749,Z1749⟩,(R u49 Z2523 49),Z3318⟩,⟨⟨(R Z1039 u92 92),(R (R Z5190 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1976,(R Z7507 u88 88),Z1976,Z1976⟩,(R u49 Z2682 49),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z5758,Z1114,Z1114⟩,⟨Z2029,(R (R Z7617 u64 64) u128 128),Z2029,Z2029⟩,Z2754⟩,⟨⟨Z247,(R (R Z4144 u14 14) u78 78),Z247,Z247⟩,⟨Z1284,Z6812,Z1284,Z1284⟩,⟨Z2178,(R (R Z7842 u64 64) u128 128),Z2178,Z2178⟩,Z2872⟩,⟨⟨(R u65 Z440 65),(R (R Z4755 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2332 45),(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z927,(R (R Z5136 u14 14) u78 78),Z927,Z927⟩,⟨(R u107 Z1819 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2576 49),Z3399⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,Z6070,Z1146,Z1146⟩,⟨Z2057,(R Z7665 u88 88),Z2057,Z2057⟩,Z2777⟩,⟨⟨Z296,(R (R Z4171 u14 14) u78 78),Z296,Z296⟩,⟨(R u28 Z1322 28),Z6913,(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u107 Z2229 107),Z2958⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4866,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1579,Z7219,Z1579,Z1579⟩,(R (R Z2458 u16 16) u64 64),(R Z3179 u64 64)⟩,⟨⟨Z989,(R (R Z5162 u14 14) u78 78),Z989,Z989⟩,⟨Z1867,(R Z7423 u88 88),Z1867,Z1867⟩,Z2647,Z3553⟩⟩,⟨⟨⟨Z139,Z3874,Z139,Z139⟩,⟨(R u23 Z1163 23),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2078,(R Z7703 u30 30),Z2078,Z2078⟩,(R u23 Z2807 23)⟩,⟨⟨(R Z349 u87 87),Z4280,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1357 u92 92),Z6960,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u43 (R u12 Z2249 12) 43),Z2987⟩,⟨⟨(R u79 Z756 79),(R (R Z5087 u14 14) u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z7282 u64 64) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(R u113 Z2510 113),(R Z3210 u128 128)⟩,⟨⟨Z1005,(R (R Z5178 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2670,Z3639⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3988,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1210 23),(R (R Z6767 u16 16) u88 88),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2094,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2094,Z2094⟩,Z2843⟩,⟨⟨Z381,Z4568,Z381,Z381⟩,⟨(R u28 Z1414 28),Z7012,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u45 Z2310 45),(R u43 Z3016 43)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5119 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,(R Z7328 u16 16),Z1768,Z1768⟩,(R u49 Z2528 49),Z3328⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5349,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1985,(R Z7567 u88 88),Z1985,Z1985⟩,(R u113 Z2712 113),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5494,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1992,(R Z7576 u88 88),Z1992,Z1992⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1215,(R Z6781 u88 88),Z1215,Z1215⟩,⟨Z2100,(R (R Z7816 u64 64) u128 128),Z2100,Z2100⟩,Z2852⟩,⟨⟨Z390,Z4636,Z390,Z390⟩,⟨(R u28 Z1420 28),Z7032,(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R u109 Z2316 109),(R u107 Z3035 107)⟩,⟨⟨Z894,(R (R Z5124 u14 14) u78 78),Z894,Z894⟩,⟨Z1778,(R (R Z7339 u16 16) u88 88),Z1778,Z1778⟩,(R u113 Z2549 113),Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z5773,Z1129,Z1129⟩,⟨(R Z2046 u111 111),(R Z7639 u88 88),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2763⟩,⟨⟨(R Z272 u14 14),(R (R Z4155 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1304,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1304,Z1304⟩,Z2205,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u12 Z474 12),(R (R Z4761 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1556,(R Z7181 u16 16),Z1556,Z1556⟩,(R u109 Z2357 109),(R u45 Z3108 45)⟩,⟨⟨Z934,(R (R Z5151 u14 14) u78 78),Z934,Z934⟩,⟨Z1840,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1840,Z1840⟩,(R u113 Z2604 113),Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1152 23),Z6306,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2062,(R Z7674 u88 88),Z2062,Z2062⟩,Z2782⟩,⟨⟨(R u23 Z303 23),(R (R Z4176 u14 14) u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1340,(R Z6928 u16 16),Z1340,Z1340⟩,(R u107 Z2238 107),Z2970⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5075 u14 14) u78 78),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u23 Z1590 23),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R Z2483 u111 111),Z3189⟩,⟨⟨(R u28 Z994 28),(R (R Z5167 u14 14) u78 78),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1879,(R Z7429 u88 88),Z1879,Z1879⟩,Z2654,Z3613⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3879,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1171 23),(R (R Z6730 u64 64) u128 128),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2083,Z7710,Z2083,Z2083⟩,Z2821⟩,⟨⟨Z359,Z4364,Z359,Z359⟩,⟨(R u28 Z1365 28),(R (R Z6970 u64 64) u128 128),(R u28 Z1365 28),(R u28 Z1365 28)⟩,(R u107 Z2270 107),Z2992⟩,⟨⟨(R (R u79 Z773 79) u111 111),(R (R Z5094 u14 14) u78 78),(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨Z1678,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1678,Z1678⟩,(R u113 Z2515 113),(R Z3236 u64 64)⟩,⟨⟨Z1018,(R (R Z5183 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1943,(R (R Z7485 u64 64) u128 128),Z1943,Z1943⟩,Z2675,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1099,Z5595,Z1099,Z1099⟩,⟨Z1996,(R (R Z7587 u64 64) u128 128),Z1996,Z1996⟩,Z2734⟩,⟨⟨(R u65 Z225 65),(R (R Z4126 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1220,(R Z6794 u88 88),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7826 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z400 u88 88),Z4688,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z7055 u16 16),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,(R u109 Z2325 109),(R u107 Z3044 107)⟩,⟨⟨Z907,(R (R Z5129 u14 14) u78 78),Z907,Z907⟩,⟨Z1782,(R (R Z7362 u16 16) u30 30),Z1782,Z1782⟩,(R u113 Z2553 113),Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,Z5786,Z1139,Z1139⟩,⟨Z2050,(R (R Z7656 u30 30) u88 88),Z2050,Z2050⟩,Z2770⟩,⟨⟨Z283,(R (R Z4164 u14 14) u78 78),Z283,Z283⟩,⟨(R u28 Z1309 28),(R (R Z6873 u64 64) u128 128),(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u43 Z2217 43),(R u113 Z2921 113)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4765 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1566 u78 78) u93 93),Z7191,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,(R u109 Z2363 109),(R u109 Z3137 109)⟩,⟨⟨Z970,(R (R Z5155 u14 14) u78 78),Z970,Z970⟩,⟨Z1856,(R Z7411 u88 88),Z1856,Z1856⟩,(R u113 Z2614 113),Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1156 23),(R (R Z6446 u64 64) u128 128),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2066,(R Z7679 u88 88),Z2066,Z2066⟩,Z2786⟩,⟨⟨(R u79 Z328 79),(R (R Z4180 u14 14) u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1350,Z6935,Z1350,Z1350⟩,Z2242,Z2978⟩,⟨⟨Z618,(R (R Z5080 u14 14) u78 78),Z618,Z618⟩,⟨(R u79 Z1617 79),(R (R Z7247 u64 64) u128 128),(R u79 Z1617 79),(R u79 Z1617 79)⟩,(R u49 Z2490 49),Z3203⟩,⟨⟨(R u28 Z998 28),(R (R Z5171 u14 14) u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1885,(R Z7435 u30 30),Z1885,Z1885⟩,Z2662,Z3618⟩⟩,⟨⟨⟨Z177,Z3883,Z177,Z177⟩,⟨(R u23 Z1203 23),Z6737,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2087,(R (R Z7732 u64 64) u128 128),Z2087,Z2087⟩,(R Z2835 u87 87)⟩,⟨⟨Z369,Z4446,Z369,Z369⟩,⟨Z1404,(R Z6978 u88 88),Z1404,Z1404⟩,(R u107 Z2276 107),Z2996⟩,⟨⟨(R u79 Z811 79),(R (R Z5098 u14 14) u78 78),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7320 u16 16) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2519 113),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5187 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1962,(R (R Z7500 u64 64) u128 128),Z1962,Z1962⟩,Z2679,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z5671,Z1107,Z1107⟩,⟨Z2020,Z7608,Z2020,Z2020⟩,Z2748⟩,⟨⟨(R u65 Z237 65),(R (R Z4138 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u29 Z1255 29),(R Z6806 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2175,(R (R Z7836 u64 64) u128 128),Z2175,Z2175⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z405 u88 88),Z4732,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z7106 u64 64) u128 128),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,Z2329,(R Z3073 u64 64)⟩,⟨⟨Z923,(R (R Z5133 u14 14) u78 78),Z923,Z923⟩,⟨(R u43 Z1802 43),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2557 113),Z3392⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),Z5839,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2054,(R Z7662 u88 88),Z2054,Z2054⟩,Z2774⟩,⟨⟨Z292,(R (R Z4168 u14 14) u78 78),Z292,Z292⟩,⟨Z1316,(R Z6905 u88 88),Z1316,Z1316⟩,(R u43 Z2225 43),Z2942⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4809,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1572,(R (R Z7201 u64 64) u128 128),Z1572,Z1572⟩,Z2435,(R Z3153 u93 93)⟩,⟨⟨(R Z985 u87 87),(R (R Z5159 u14 14) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1862,Z7419,Z1862,Z1862⟩,Z2634,Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1160 23),(R (R Z6530 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2072,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2072,Z2072⟩,(R u23 Z2797 23)⟩,⟨⟨(R u79 Z335 79),(R (R Z4188 u14 14) u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1354 u92 92),Z6944,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u43 (R u12 Z2246 12) 43),Z2984⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R Z5084 u14 14) u78 78),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7270,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2507 113),(R Z3207 u128 128)⟩,⟨⟨Z1002,(R (R Z5175 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1889,(R (R Z7443 u64 64) u128 128),Z1889,Z1889⟩,Z2667,Z3633⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3950,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1207 23),Z6759,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2091,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2091,Z2091⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z378 u16 16),Z4464,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1410 u92 92),Z6988,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2301 45),(R u43 Z3005 43)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5115 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1754,(R Z7325 u16 16),Z1754,Z1754⟩,(R u49 Z2525 49),Z3322⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5191 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1979,(R (R (R Z7511 u64 64) u88 88) u128 128),Z1979,Z1979⟩,(R u49 Z2686 49),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1119 u30 30),Z5759,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2032,Z7628,Z2032,Z2032⟩,Z2756⟩,⟨⟨Z263,(R (R Z4149 u14 14) u78 78),Z263,Z263⟩,⟨Z1290,(R Z6821 u88 88),Z1290,Z1290⟩,⟨Z2201,Z7843,Z2201,Z2201⟩,Z2878⟩,⟨⟨(R u65 Z449 65),(R (R Z4756 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u29 Z1487 29) u30 30),(R (R Z7151 u64 64) u128 128),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,(R u45 Z2334 45),(R Z3102 u92 92)⟩,⟨⟨Z930,(R (R Z5137 u14 14) u78 78),Z930,Z930⟩,⟨(R u107 Z1827 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2579 49),Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),Z6094,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2058,(R (R (R Z7666 u64 64) u88 88) u128 128),Z2058,Z2058⟩,Z2778⟩,⟨⟨(R Z297 u78 78),(R (R Z4172 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u28 Z1323 28),(R (R Z6916 u64 64) u128 128),(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u107 Z2230 107),Z2959⟩,⟨⟨(R u107 Z554 107),Z4867,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1581 23),Z7223,(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R (R Z2459 u16 16) u64 64),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z990,(R (R Z5163 u14 14) u78 78),Z990,Z990⟩,⟨Z1869,(R (R Z7425 u30 30) u88 88),Z1869,Z1869⟩,Z2648,Z3561⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u23 Z1164 23),(R (R Z6626 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2079,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2079,Z2079⟩,Z2815⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨(R Z1359 u92 92),(R Z6962 u30 30),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u43 Z2250 43),Z2988⟩,⟨⟨(R u79 Z758 79),(R (R Z5089 u14 14) u78 78),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z7292 u64 64) u128 128),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u113 Z2511 113),Z3211⟩,⟨⟨(R u28 Z1006 28),(R (R Z5179 u14 14) u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z1924 109),Z7464,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2671,Z3641⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4000,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1211 23),(R (R Z6770 u16 16) u30 30),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2095,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2095,Z2095⟩,Z2844⟩,⟨⟨Z383,Z4576,Z383,Z383⟩,⟨(R u28 Z1415 28),Z7014,(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u45 Z2311 45),(R u43 Z3018 43)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5120 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z7330 u16 16),Z1770,Z1770⟩,(R u49 Z2529 49),Z3337⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5353,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1988,(R (R Z7569 u30 30) u88 88),Z1988,Z1988⟩,(R u113 Z2713 113),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27243 ok27243)
