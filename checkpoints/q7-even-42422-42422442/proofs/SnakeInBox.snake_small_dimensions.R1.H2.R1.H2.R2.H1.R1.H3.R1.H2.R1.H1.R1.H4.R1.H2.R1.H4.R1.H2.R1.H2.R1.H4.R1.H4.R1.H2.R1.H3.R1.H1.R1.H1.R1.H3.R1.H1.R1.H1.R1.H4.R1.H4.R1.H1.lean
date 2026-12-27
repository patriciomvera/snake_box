import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s42522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 57349) (lf 57349)) (node (lf 10920940896786378440712) (lf 9371900836136794882072) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7969930299079227113608) (lf 9372062987713613070400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579047833768) (lf 129754184548460) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 756688309476966532) (lf 3506557) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449436199) (lf 1135017065582231580) (lf 7449436199) (lf 7449436199)) (node (lf 14027448521) (lf 116011093688376) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946257) (lf 114360215797796) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235091) (lf 1144021519816441908) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107986125593821334) (lf 113261241024556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 10738565132) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 13154779204) (lf 16577880247) (lf 16577880247))) (node (node (lf 12819112087) (lf 1116976278524887064) (lf 12819112087) (lf 12819112087)) (node (lf 175926223011896) (lf 9371900852629469298742) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 90169885884436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915941000) (lf 1116985074618007580) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13624713357) (lf 9372026969911710318676) (lf 13624713357) (lf 13624713357)) (node (lf 15772246187) (lf 1071961175657136190) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 10200834072) (lf 11476885643) (lf 11476885643)) (node (lf 131954281685164) (lf 1144046255204073500) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728659) (lf 666607515399782408) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 11140530214) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268893331) (lf 14228414548) (lf 10268893331) (lf 10268893331)) (node (lf 31339638497305) (lf 8264961099116549947444) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 846773496364630028) (lf 2056395) (lf 2056395)) (node (lf 8389615731) (lf 882808885621522488) (lf 8389615731) (lf 8389615731))) (node (node (lf 352291) (lf 8855211858086892765208) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 855765297222058004) (lf 15369543845) (lf 15369543845)) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 1116991671687872540) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472298741900) (lf 1062965520469164052) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726061) (lf 6567806592340562624548) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892706439) (lf 109962102112284) (lf 13892706439) (lf 13892706439)) (node (lf 33538661834789) (lf 109962437656616) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777863) (lf 93467615510536) (lf 1777863) (lf 1777863)) (node (lf 16980533461) (lf 855777391849963562) (lf 16980533461) (lf 16980533461))) (node (node (lf 10330573028832560988168) (lf 16913031292) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723839311901) (lf 8855337974269622157364) (lf 68723839311901) (lf 68723839311901)) (node (lf 2072797) (lf 104463000387596) (lf 2072797) (lf 2072797)) (node (lf 1711436585126035516) (lf 8781505966376422457404) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 99517145063557) (lf 9150404799263056248856) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912794631) (lf 139652204838996) (lf 6912794631) (lf 6912794631)) (node (lf 66528037642343) (lf 747687708834709540) (lf 66528037642343) (lf 66528037642343)) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3424627) (lf 11208417415) (lf 11208417415)) (node (lf 97318390243469) (lf 16107044892) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 116010289250342) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 8781451909986754379812) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 12013707411) (lf 12013707411)) (node (lf 12685058197) (lf 9150593959243499175976) (lf 12685058197) (lf 12685058197)) (node (lf 8120967257) (lf 104462731952136) (lf 8120967257) (lf 8120967257)) (node (lf 1117025763797401780) (lf 11946819634) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 1946378251) (lf 1080973874818842696) (lf 1946378251) (lf 1946378251)) (node (lf 4362592311) (lf 136351656640566) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 9529917454) (lf 942183) (lf 942183)) (node (lf 140204578824383) (lf 114361960628286) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 819747502366670982) (lf 9150449835259330035736) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135164195684672269221896) (lf 7822347334334842257472) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915945) (lf 1062940782262845478) (lf 136904835915945) (lf 136904835915945)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 9150666008041444212760) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443753096) (lf 9371900862525073948744) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742795) (lf 846774597218435122) (lf 7315742795) (lf 7315742795))) (node (node (lf 900812294652502150) (lf 3441023) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4228177935) (lf 1117005965339246620) (lf 4228177935) (lf 4228177935)) (node (lf 132505178595529) (lf 1044951124644003900) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792662171728) (lf 792727004045983782) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117110136316053) (lf 954870335600754742) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813353) (lf 136350985551916) (lf 31339772813353) (lf 31339772813353)) (node (lf 679963) (lf 6936714439023520940044) (lf 679963) (lf 679963)) (node (lf 9372063017957968363702) (lf 15839133804) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 87971266216078) (lf 92369177608216) (lf 87971266216078) (lf 87971266216078)) (node (lf 106115557105825) (lf 9298276005921082507318) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693637) (lf 6936741465019331723284) (lf 7315693637) (lf 7315693637)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 11543085084) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027366541) (lf 116009215262728) (lf 14027366541) (lf 14027366541)) (node (lf 68727060930661) (lf 13959954512) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1946263563) (lf 864780748853870616) (lf 1946263563) (lf 1946263563)) (node (lf 11289650596080848748562) (lf 94569274638376) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 12544200349672429731860) (lf 1062937482117349384) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1085498367650955440) (lf 127554489745446) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1237139) (lf 15033720928) (lf 1237139) (lf 1237139)) (node (lf 66524816023593) (lf 113261777895476) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 6936777489418304241676) (lf 1810525) (lf 1810525)) (node (lf 17114833147) (lf 12616958008) (lf 17114833147) (lf 17114833147))) (node (node (lf 1400995) (lf 98966247473176) (lf 1400995) (lf 1400995)) (node (lf 14295834821) (lf 138551887888456) (lf 14295834821) (lf 14295834821)) (node (lf 7047274535) (lf 7231970434992514236436) (lf 7047274535) (lf 7047274535)) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 864791188308672540) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100949364644900102929465414) (lf 14161412256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517101) (lf 801737501701455908) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435940873) (lf 123158389325852) (lf 5435940873) (lf 5435940873)) (node (lf 33538930286613) (lf 131952670539816) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023635) (lf 936845488643768328) (lf 2023635) (lf 2023635)) (node (lf 16980582613) (lf 8707709972986590625834) (lf 16980582613) (lf 16980582613))) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570745373) (lf 9298113875234985246772) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297)) (node (lf 16980484317) (lf 8707746011679214305340) (lf 16980484317) (lf 16980484317))) (node (node (lf 8412526040113757855906) (lf 109961363914776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512007) (lf 139653010145376) (lf 13490512007) (lf 13490512007)) (node (lf 62129454227529) (lf 90170691354660) (lf 62129454227529) (lf 62129454227529)) (lf 3162419))) (node (node (node (lf 4899020807) (lf 3424633) (lf 4899020807) (lf 4899020807)) (node (lf 130304007577741) (lf 900825483422728220) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071970524325265550) (lf 116010423550002) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192058063) (lf 1044925280483213348) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 34638441930803) (lf 9372080988917983051816) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901657) (lf 720657313635139596) (lf 8120901657) (lf 8120901657)) (node (lf 8121147507) (lf 129754184122424) (lf 8121147507) (lf 8121147507))) (node (node (lf 33537051025429) (lf 1135030262339436640) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953575607) (lf 7822284278442500816950) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 114358739402766) (lf 1990885) (lf 1990885)) (node (lf 140204243271870) (lf 129755526299716) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1035927981061849222) (lf 8265042148516679974936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 9298086860234290741312) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 93469226237994) (lf 132506789388457) (lf 132506789388457)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 9372080980121890029592) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925323) (lf 9372081006510169096264) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 104464342564920) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 107214463729699) (lf 2885787659) (lf 2885787659)) (node (lf 1360147564766511142) (lf 1080980466318344220) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 16175079633) (lf 14161526846) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 936845490657034278) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087250813074) (lf 12885426211) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953558553) (lf 8855337969871575646252) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 91268860657676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419988264353848) (lf 7010609522600271380530) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 104463940632718) (lf 9150341748868272947224) (lf 104463940632718) (lf 104463940632718)) (node (lf 106115624206496) (lf 113262583201856) (lf 106115624206496) (lf 106115624206496)) (node (lf 1908965) (lf 96766955814932) (lf 1908965) (lf 1908965)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 128654337392778) (lf 1144008871808172060) (lf 128654337392778) (lf 128654337392778)) (node (lf 14832672909) (lf 950349690724188172) (lf 14832672909) (lf 14832672909)) (node (lf 13429734148749317144620) (lf 15973220462) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11610988683) (lf 1135014318682636312) (lf 11610988683) (lf 11610988683)) (node (lf 819754100241744018) (lf 8855247895680004816936) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8117540287063797563540) (lf 6936714436824497684488) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 846773498377895978) (lf 2056435) (lf 2056435))) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 94300641436780481776877608) (lf 136351522422836) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 8389369941) (lf 9395699724) (lf 8389369941) (lf 8389369941)) (node (lf 17114816747) (lf 13153894456) (lf 17114816747) (lf 17114816747))) (node (node (lf 88253503491431971867082756) (lf 8855247886883911794712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 131955220676686) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 103364025614356) (lf 15638257831) (lf 15638257831)) (lf 3260709))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577771) (lf 1116992771199516700) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644899552838074382) (lf 116011631378500) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 936845490522816548) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080049508360) (lf 136352529055772) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 11363464596172608667668) (lf 7379562412976084877352) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 2023575) (lf 1044909887320424456) (lf 2023575) (lf 2023575)) (node (lf 16711852213) (lf 107763548586026) (lf 16711852213) (lf 16711852213))) (node (node (lf 119307817394313) (lf 1080969474624847936) (lf 119307817394313) (lf 119307817394313)) (node (lf 139101174472877) (lf 9298276004821570879540) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348688) (lf 87970460139534) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548160517701820) (lf 114361826410556) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 138555109113976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 1062939682751217700) (lf 66527500509225) (lf 66527500509225)) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 6936768500368374268044) (lf 1080969471201902620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465225) (lf 116011631509572) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017742) (lf 7231970443788607258660) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190542357) (lf 1116999921515298860) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170178103) (lf 8264952087519248678956) (lf 65425170178103) (lf 65425170178103)) (node (lf 14564368537) (lf 747685508469276684) (lf 14564368537) (lf 14564368537)) (node (lf 8523800691) (lf 936852088397889596) (lf 8523800691) (lf 8523800691))) (node (node (lf 10478164980977407000588) (lf 810731499300290584) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139650863194294) (lf 7822320307239519846454) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990887) (lf 765699907515662356) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 129757942218856) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241189) (lf 7822347312344609701912) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 9371900858127027437632) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 1044928582776586282) (lf 136905372803273) (lf 136905372803273)) (lf 3227973)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 1044931881915957412) (lf 900812289282998300) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15772246155) (lf 9298239990318203011150) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 1310776) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 774708756306296856) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607917) (lf 1135030259721961500) (lf 132504104607917) (lf 132504104607917)) (node (lf 942163) (lf 720652915320127496) (lf 942163) (lf 942163)) (node (lf 132507191877809) (lf 8560090982201348735014) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910035) (lf 13423108168) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136281) (lf 9150593961442522431532) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810587) (lf 8707628891700623392780) (lf 1810587) (lf 1810587)) (node (lf 16712016089) (lf 8560145031993947045938) (lf 16712016089) (lf 16712016089))) (node (node (lf 123708011454617) (lf 94568200896536) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 136352327729216) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1071953478270435348) (lf 15906676933) (lf 15906676933)) (lf 3408153))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 900818886352863260) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280788394124) (lf 950340894765252622) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175177963) (lf 6936723459416915230756) (lf 16175177963) (lf 16175177963))) (node (node (lf 122891) (lf 286748) (lf 122891) (lf 122891)) (node (lf 1482805) (lf 9150404808059149271080) (lf 1482805) (lf 1482805)) (node (lf 581655) (lf 747672308692598792) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 6936777505910978658346) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428896601853558792) (lf 16644595832) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738221977629) (lf 8265006135112823734324) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843421) (lf 8560136003903971360780) (lf 1843421) (lf 1843421)) (node (lf 1711436586065690684) (lf 15972810808) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88255274414894044026257412) (lf 7084369463003828371480) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 114359142055956) (lf 16577781927) (lf 16577781927)) (lf 3211559))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059277) (lf 13422362652) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 1728672) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 11812503588) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 810740302842593320) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 9371810772940340330536) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 8560136001704948105224) (lf 5973385289) (lf 5973385289)) (node (lf 15369674933) (lf 130853293113386) (lf 15369674933) (lf 15369674933))) (node (node (lf 972861642219094152) (lf 1144019869408149568) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138551351550124) (lf 113261912113206) (lf 138551351550124) (lf 138551351550124)) (node (lf 1013430876934635680) (lf 96766553161742) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 14093884496544365527102) (lf 7674728344649111994430) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100616656707719) (lf 7379562404179991855128) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 8855337980866691924032) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 91270202982438) (lf 136905372803303) (lf 136905372803303)) (lf 3277113))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709974640019669132) (lf 927851479636181020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 130856045117550) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788341966) (lf 8781496945983028166692) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 8264961094718503436332) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 846764700271607820) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 936853187909517374) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164998020038557708) (lf 900803493189877784) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1441187619047702584) (lf 9371846809433940754486) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1062937482922655764) (lf 1925315) (lf 1925315)) (lf 3514795)) (node (node (lf 31338833158153) (lf 8265096191712208519192) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668971721) (lf 9150666030031676768320) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063176) (lf 11812470840) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408201))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 8855446045267516456984) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 9372081002112122585152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052578913616040) (lf 130853696176238) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900803497552822404) (lf 3359103) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228210703) (lf 1144024264971190300) (lf 4228210703) (lf 4228210703)) (node (lf 15101206735) (lf 129756532932664) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913489) (lf 127554355527716) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283283) (lf 12215148598) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 116559775957036) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 6272631652368769122316) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 13960085584) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819112079) (lf 1134990677302804504) (lf 12819112079) (lf 12819112079)) (node (lf 106115691421873) (lf 9150593966940080570422) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315726437) (lf 91269397528596) (lf 7315726437) (lf 7315726437)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1134999473395925020) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 9372026976508780085344) (lf 15906463885) (lf 15906463885)) (node (lf 9224444023324234301610) (lf 12751994942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 10939990040) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685160) (lf 1135043453861691420) (lf 131954281685160) (lf 131954281685160)) (node (lf 1744981) (lf 81372987424776) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 8560136018197622521894) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253527) (lf 14227767363) (lf 1253527) (lf 1253527)) (node (lf 66524279119913) (lf 9150404814656219037748) (lf 66524279119913) (lf 66524279119913)) (node (lf 1663131) (lf 936845488912203788) (lf 1663131) (lf 1663131)) (node (lf 8389615723) (lf 1044938474622779448) (lf 8389615723) (lf 8389615723))) (node (node (lf 417827) (lf 9150359763266782461976) (lf 417827) (lf 417827)) (node (lf 55531042054213) (lf 123158724870216) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1062930883168108564) (lf 1892455) (lf 1892455)) (lf 3375389))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 1135006070465789980) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 14161182740) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 6936741473815424745508) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113259295359110) (lf 116559171977244) (lf 113259295359110) (lf 113259295359110)) (node (lf 33538661834773) (lf 113260972589096) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023641) (lf 96766150508552) (lf 2023641) (lf 2023641)) (node (lf 16980533429) (lf 11408965674) (lf 16980533429) (lf 16980533429))) (node (node (lf 10330573028832560971784) (lf 17046683683) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 33538661785629) (lf 8265069185507607035956) (lf 33538661785629) (lf 33538661785629)) (node (lf 794719) (lf 107761535320076) (lf 794719) (lf 794719)) (node (lf 16980599021) (lf 104466221613116) (lf 16980599021) (lf 16980599021))) (node (node (lf 125906229469349) (lf 9297978751853001097240) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 131956428636256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 765702107344224292) (lf 62129454243913) (lf 62129454243913)) (lf 3391789))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 16643981340) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656582) (lf 950357389050527782) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140203907735787) (lf 97867541135396) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 12148056213) (lf 9371954888128416448552) (lf 12148056213) (lf 12148056213)) (node (lf 6510288921) (lf 114358336749576) (lf 6510288921) (lf 6510288921)) (node (lf 1135040162306883764) (lf 103365904662584) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 1269907) (lf 1144024269602144328) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 138550679928886) (lf 69823350956087) (lf 69823350956087)) (node (lf 106994141370981130044981282) (lf 8781496933888400261134) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204511772910) (lf 127556100358206) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1035927981128999074) (lf 9298023787849274884120) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527523827993837576) (lf 8265069192104676802624) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108608430249) (lf 11141382182) (lf 128108608430249) (lf 128108608430249)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 9372026936926361485336) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663051) (lf 9150666034429723279432) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1062947379332612146) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812294652502148) (lf 3473791) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449600039) (lf 1135020364117164060) (lf 7449600039) (lf 7449600039)) (node (lf 132506252353743) (lf 1071972722408276028) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662138960) (lf 93469628776486) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 117110136283269) (lf 1080971125167358006) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 138550008840236) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007691) (lf 8707601870102859120652) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 15973351534) (lf 2039929) (lf 2039929))) (node (node (lf 104464343318678) (lf 7084306412609045069848) (lf 104464343318678) (lf 104464343318678)) (node (lf 869299194305052832) (lf 9372062982216054931510) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693605) (lf 8707628896098669903892) (lf 7315693605) (lf 7315693605)) (lf 3375377))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 128654404575394) (lf 927836086473162780) (lf 128654404575394) (lf 128654404575394)) (node (lf 14832771213) (lf 950362884595482632) (lf 14832771213) (lf 14832771213)) (node (lf 68727060930605) (lf 1062977066146562152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1946263557) (lf 900827138058944536) (lf 1946263557) (lf 1946263557)) (node (lf 92487031301390908245950482) (lf 98967321215016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564368581) (lf 10738532360) (lf 14564368581) (lf 14564368581)) (node (lf 1085497268139327664) (lf 129753513033766) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12282159251) (lf 15033172035) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 116560312827956) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321749) (lf 97865930522636) (lf 6510321749) (lf 6510321749)) (node (lf 16980599027) (lf 1044939574134423608) (lf 16980599027) (lf 16980599027))) (node (node (lf 1466531) (lf 7084360455804573614104) (lf 1466531) (lf 1466531)) (node (lf 15369576645) (lf 139651399532616) (lf 15369576645) (lf 15369576645)) (node (lf 16040927463) (lf 7674692292762348781588) (lf 16040927463) (lf 16040927463)) (lf 3522845))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 900819985864507420) (lf 97318390292645) (lf 97318390292645)) (node (lf 100948774286038799349235726) (lf 116010423418930) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 96768029556772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5435924489) (lf 131952334995484) (lf 5435924489) (lf 5435924489)) (node (lf 31339638464533) (lf 136350717116456) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 1044931879700856840) (lf 1728663) (lf 1728663)) (node (lf 16980582581) (lf 103365502009386) (lf 16980582581) (lf 16980582581))) (node (node (lf 88520954912905) (lf 900825489529700416) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658900736126696718380) (lf 9298167918430513791028) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 12986944728738600517712) (lf 666610813934665742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980484285) (lf 107764756545596) (lf 16980484285) (lf 16980484285))) (node (node (lf 8412490009117514285188) (lf 113259898847256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 136355548954736) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 846766900637040676) (lf 66528037642313) (lf 66528037642313)) (lf 3506485))) (node (node (node (lf 2751668233) (lf 3449251) (lf 2751668233) (lf 2751668233)) (node (lf 103915460010125) (lf 927847081589604380) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 14161412152) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 1071946878650089508) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46731190509587) (lf 1008913530458210348) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796967) (lf 6715425585324827770924) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272277) (lf 792714907673067532) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 130853695766584) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025421) (lf 1135030264486920288) (lf 33537051025421) (lf 33537051025421)) (node (lf 140200686117047) (lf 8265006136212335362102) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876163) (lf 129751902421006) (lf 1876163) (lf 1876163)) (node (lf 1148555360443678910) (lf 130855037943876) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1384489) (lf 8855337958876459368472) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 9371873836529263165504) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 846770199171924010) (lf 136904835899593) (lf 136904835899593)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 819747494782369820) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663115) (lf 8855392031758801862734) (lf 1663115) (lf 1663115)) (node (lf 16846266603) (lf 114359947362360) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 89620398440472) (lf 9597722763) (lf 9597722763)) (node (lf 1360147564766478350) (lf 1144030862041055260) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 132506252353737) (lf 1062965523690389572) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 1044931881714122790) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087049461892) (lf 12886237248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 9150485875051465343020) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 792727002301153292) (lf 1810643) (lf 1810643)) (node (lf 13872496543862660726840) (lf 8560136024794692288562) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12953329817) (lf 9297915701458217795608) (lf 12953329817) (lf 12953329817)) (node (lf 106115489988768) (lf 116561118134336) (lf 106115489988768) (lf 106115489988768)) (node (lf 15638241477) (lf 846773496901500948) (lf 15638241477) (lf 15638241477)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 819754091852234780) (lf 1417261) (lf 1417261)) (node (lf 15906414733) (lf 116010289037324) (lf 15906414733) (lf 15906414733)) (node (lf 13429788191944845590572) (lf 792724804888477732) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11610988677) (lf 1144021517937393688) (lf 11610988677) (lf 11610988677)) (node (lf 1089971177462849698) (lf 100066832859176) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 974937) (lf 8560027915313891016712) (lf 974937) (lf 974937)) (node (lf 1990835) (lf 855780697632653354) (lf 1990835) (lf 1990835))) (node (node (lf 1253401) (lf 16643981347) (lf 1253401) (lf 1253401)) (node (lf 94300641405253634983526424) (lf 138550545711156) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241820701) (lf 7010609501709550452748) (lf 6241820701) (lf 6241820701)) (node (lf 1144052860663513322) (lf 13959299128) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 88255274414894044227608610) (lf 9150395792063801491480) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369674949) (lf 136353267253326) (lf 15369674949) (lf 15369674949)) (node (lf 16577847527) (lf 104463537258516) (lf 16577847527) (lf 16577847527)) (lf 3309861))) (node (node (node (lf 79187223900077411688054791) (lf 3375473) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 103915460059301) (lf 1135007169977434140) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967755) (lf 116012436684880) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906676909) (lf 1044931881579905060) (lf 15906676909) (lf 15906676909))) (node (node (lf 149538950201356) (lf 138549404860444) (lf 149538950201356) (lf 149538950201356)) (node (lf 103915996995749) (lf 8265006128515753967656) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108004269683425430) (lf 9127264264) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16980418773) (lf 114360618450986) (lf 16980418773) (lf 16980418773))) (node (node (lf 720660063086346376) (lf 1116998271643877440) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139100905971885) (lf 9372062981116543303732) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315920) (lf 10738581518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 127555966140476) (lf 2089087) (lf 2089087))) (node (node (lf 3691323431) (lf 136349643374616) (lf 3691323431) (lf 3691323431)) (node (lf 1646665) (lf 139654620758136) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 11007164452) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488486564) (lf 1116998268757737500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 116012436815952) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 7674692301558441803812) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46730922074117) (lf 12080021539) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638307680295) (lf 9150395803058917769260) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272265) (lf 765699906978791436) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 1062952877964492860) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478164998020038606868) (lf 819738698689249304) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 801728704534691860) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 130857453863016) (lf 3293443) (lf 3293443))) (node (node (lf 31338833174537) (lf 8855364980474223640600) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 8855446067257749012544) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 1062942981286101034) (lf 136905372803241) (lf 136905372803241)) (lf 3293509)))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 8560081976655523119240) (lf 954855485616750620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027415749) (lf 9372062995410194464846) (lf 14027415749) (lf 14027415749)) (node (lf 16040943819) (lf 855787294031331388) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403045515) (lf 819738698689306648) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607913) (lf 1144037459110920220) (lf 132504104607913) (lf 132504104607913)) (node (lf 1745107) (lf 6936606350433440595976) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 846767993437749286) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910023) (lf 13423370312) (lf 1677910023) (lf 1677910023)) (node (lf 35737953542185) (lf 9371954890327439704108) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 93467883945996) (lf 1728715) (lf 1728715)) (node (lf 136905708339416) (lf 104465550524466) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 123158188531864) (lf 7600833261072361553944) (lf 123158188531864) (lf 123158188531864)) (node (lf 1614019) (lf 138551351017536) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 11812372500) (lf 15906676901) (lf 15906676901)) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 927840484519739420) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062963874826322060) (lf 116009215311886) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132507057873069) (lf 8560036937906308562980) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122887) (lf 1335324) (lf 122887) (lf 122887)) (node (lf 33538930286643) (lf 9297978760649094119464) (lf 33538930286643) (lf 33538930286643)) (node (lf 974871) (lf 8560036922513145774088) (lf 974871) (lf 974871)) (node (lf 16980582643) (lf 8560090984400371990570) (lf 16980582643) (lf 16980582643))) (node (node (lf 10330573011789929414664) (lf 16912449571) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311925) (lf 9150449850652492824628) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980386013) (lf 8707709956493916209164) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065559612) (lf 7674701321951836094524) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 99517413531813) (lf 7379517368183718068248) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 127553281785876) (lf 15503777959) (lf 15503777959)) (lf 3260711))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884139) (lf 13825064988) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717255) (lf 116010289233956) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574799) (lf 6936777502612443775012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422724115) (lf 11275624488) (lf 3422724115) (lf 3422724115)) (node (lf 12148170917) (lf 8265042157312772997160) (lf 12148170917) (lf 12148170917)) (node (lf 8120901717) (lf 103363220307976) (lf 8120901717) (lf 8120901717)) (node (lf 1135043461781422292) (lf 97868346490930) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 972865490711134344) (lf 954873083104755784) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138551150149804) (lf 116560447045686) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709823844512) (lf 846773496498847758) (lf 123709823844512) (lf 123709823844512)) (node (lf 14093884494345342271550) (lf 8560172060188781084734) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 127005875314855) (lf 7600923333064909127704) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 9150485886046581620800) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 855775199403425830) (lf 132506789404873) (lf 132506789404873)) (lf 3244349))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709976289488437388) (lf 954873077803057180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 1728688) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983758) (lf 103365099356196) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83417800140907063963435012) (lf 1008905283517022260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855784546461073558) (lf 9150404810258172526636) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564270233) (lf 882793497290637324) (lf 14564270233) (lf 14564270233)) (node (lf 16712130791) (lf 1062953977476120638) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805797007) (lf 927825091356753944) (lf 10805797007) (lf 10805797007)) (node (lf 1441187619047702584) (lf 7822347328837284118582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 10738630676) (lf 1925283) (lf 1925283)) (lf 3547567)) (node (node (lf 57728185999397) (lf 8855392002071987912728) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 9298239982621621616704) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063144) (lf 103365905481788) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424585))))) (node (node (node (node (node (lf 1106053) (lf 3408207) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 9150593950447406153752) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 9298086864632337252424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1441952) (lf 1925227) (lf 1925227))) (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449600043) (lf 1008919572671741980) (lf 7449600043) (lf 7449600043)) (node (lf 16174948559) (lf 1728568) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695761) (lf 129753378816036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190661) (lf 13087719478) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 123156845821996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 792723703766220812) (lf 778267) (lf 778267)) (node (lf 17114783927) (lf 15570698344) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819062927) (lf 1143997876691763224) (lf 12819062927) (lf 12819062927)) (node (lf 106115691421857) (lf 9298167919530025418806) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258181) (lf 792727002838024212) (lf 7047258181) (lf 7047258181)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 1144006672784883740) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14832771269) (lf 9298276029010826690656) (lf 14832771269) (lf 14832771269)) (node (lf 1941613) (lf 1062957274937262148) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 10201096216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080969475564863656) (lf 1144050653250650140) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12544200349672429731908) (lf 765699906710355976) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8892402629997261095088) (lf 103365233573926) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893319) (lf 14228676692) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119897) (lf 105565196386356) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056347) (lf 1062946278478807052) (lf 2056347) (lf 2056347)) (node (lf 8523833459) (lf 1062952873400696888) (lf 8523833459) (lf 8523833459))) (node (node (lf 1351843) (lf 9371720692151699734552) (lf 1351843) (lf 1351843)) (node (lf 11953940559313576148996) (lf 131954818023496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 9932570644) (lf 7449944167) (lf 7449944167)) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 1144013269854748700) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 116009483894820) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175177957) (lf 8707628904894762926116) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739465) (lf 116561319460892) (lf 1006739465) (lf 1006739465)) (node (lf 29140480991253) (lf 116559507521576) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 846773496096194568) (lf 1777815) (lf 1777815)) (node (lf 16309199029) (lf 7231970447087142141994) (lf 16309199029) (lf 16309199029))) (node (node (lf 88520954929301) (lf 17046986878) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723570810925) (lf 8855364995867386429492) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 114358605185036) (lf 778319) (lf 778319)) (node (lf 16980598973) (lf 7674728343549600366652) (lf 16980598973) (lf 16980598973))) (node (node (lf 125906229502117) (lf 9371765728147973521432) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 136354475212896) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755017) (lf 96768030408740) (lf 66527500755017) (lf 66527500755017)) (lf 3359023))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511117) (lf 16912449564) (lf 103915728511117) (lf 103915728511117)) (node (lf 936862535504150670) (lf 950362886608748582) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192090831) (lf 846766893926121508) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013756563) (lf 13087637548) (lf 12013756563) (lf 12013756563)) (node (lf 846776247694688404) (lf 9372026945722454507560) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120901705) (lf 127552476479496) (lf 8120901705) (lf 8120901705)) (node (lf 1135043460841767092) (lf 104465416306744) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 1269899) (lf 1135020366734786638) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 139650191573046) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 103363622961166) (lf 1892581) (lf 1892581)) (node (lf 140204511772862) (lf 129755123646526) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1035920284480454790) (lf 9371810764144247308312) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877768) (lf 8855365002464456196160) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803301) (lf 96768433061930) (lf 136905372803301) (lf 136905372803301)) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 9298275989428408090648) (lf 128104447402121) (lf 128104447402121)) (node (lf 7181295691) (lf 9298276015816687157320) (lf 7181295691) (lf 7181295691)) (node (lf 7449960523) (lf 11946688562) (lf 7449960523) (lf 7449960523))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 7449403407) (lf 1144027563506122780) (lf 7449403407) (lf 7449403407)) (node (lf 15101206729) (lf 14161510460) (lf 15101206729) (lf 15101206729)) (node (lf 1657386792527921232) (lf 96768163774502) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 810731505810817156) (lf 1116999922186387510) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 139649520484396) (lf 66524279136309) (lf 66524279136309)) (node (lf 614427) (lf 90169349013516) (lf 614427) (lf 614427)) (node (lf 1693419988264484952) (lf 1071954575231483954) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 104464343318670) (lf 7379454317788934766616) (lf 104464343318670) (lf 104464343318670)) (node (lf 106115624304816) (lf 9372080996614564446262) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778560549) (lf 93468420816916) (lf 6778560549) (lf 6778560549)) (lf 3408145))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 954857684640038940) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906513037) (lf 1062965519663857672) (lf 15906513037) (lf 15906513037)) (node (lf 68726792429613) (lf 15570567272) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3020136461) (lf 1116999920173121560) (lf 3020136461) (lf 3020136461)) (node (lf 100617462112403) (lf 7379508369780556333096) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832803989) (lf 6125057697579801018376) (lf 14832803989) (lf 14832803989)) (node (lf 13651140118578511626290) (lf 801737502104109098) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1237127) (lf 15033983072) (lf 1237127) (lf 1237127)) (node (lf 66524279021593) (lf 123157382692916) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389402717) (lf 846753699786588172) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 1062953972912341048) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351717) (lf 7379508360984463310872) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 116562057658446) (lf 13490495621) (lf 13490495621)) (node (lf 16577798375) (lf 8560136008302017871892) (lf 16577798375) (lf 16577798375)) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511147) (lf 927841584031383580) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465358) (lf 14161281080) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177901) (lf 846773497975242788) (lf 16175177901) (lf 16175177901))) (node (node (lf 149534520999944) (lf 131954482479132) (lf 149534520999944) (lf 149534520999944)) (node (lf 33538661720085) (lf 138549740404776) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023623) (lf 11812274184) (lf 2023623) (lf 2023623)) (node (lf 16711983317) (lf 8560145027595900534826) (lf 16711983317) (lf 16711983317))) (node (node (lf 119307817394325) (lf 927847087293972544) (lf 119307817394325) (lf 119307817394325)) (node (lf 106115557138605) (lf 9371954894725486215220) (lf 106115557138605) (lf 106115557138605)) (node (lf 12986944728738600517712) (lf 81373390077966) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980353213) (lf 8560226102284798001212) (lf 16980353213) (lf 16980353213))) (node (node (lf 8412526037914533249156) (lf 116558433779736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893165191) (lf 138554572243056) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 936838893184614436) (lf 66528037642281) (lf 66528037642281)) (lf 3522869))) (node (node (node (lf 4899151881) (lf 3473785) (lf 4899151881) (lf 4899151881)) (node (lf 130303739076749) (lf 954868679756480540) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 116011094638652) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 11006312484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944596496389) (lf 1080958479508570156) (lf 15944596496389) (lf 15944596496389)) (node (lf 34638441930791) (lf 98967589650476) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 81373255860236) (lf 14564368585) (lf 14564368585)) (node (lf 8121147495) (lf 1441848) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537050976269) (lf 756688302966538264) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 9150449851752004452406) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 130851414065166) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 127557308317776) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174565) (lf 9150485864056349065240) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 8265096213702441074752) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 855777398426681386) (lf 136904835899561) (lf 136904835899561)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 128104984289417) (lf 11274616860) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772278987) (lf 9298113889528636407886) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 127554087092280) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 107212584484888) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766697) (lf 1080987063388209180) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670280) (lf 1062977069569114216) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 11812519974) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087250813060) (lf 12885450816) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772715033) (lf 8265096202707324796972) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 6567806579146423091212) (lf 1810635) (lf 1810635)) (node (lf 1693419987324829752) (lf 8781496953679609561138) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 15100813465) (lf 6641602569237720039448) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 936845489449074708) (lf 15638241445) (lf 15638241445)) (lf 3178773))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 12080021532) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906611341) (lf 950362884863918092) (lf 15906611341) (lf 15906611341)) (node (lf 13429788193594314358828) (lf 6567788577942053109796) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 94567463469188) (lf 100066497314844) (lf 94567463469188) (lf 94567463469188)) (node (lf 1089970077883973778) (lf 7084369471799921393704) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729111) (lf 90169080578056) (lf 729111) (lf 729111)) (node (lf 16846348531) (lf 1062946280492073002) (lf 16846348531) (lf 16846348531))) (node (node (lf 31337759301653) (lf 16644333688) (lf 31337759301653) (lf 31337759301653)) (node (lf 94300641436780481776779288) (lf 139650057355316) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 8389369885) (lf 7231970430594467725324) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 15570108472) (lf 2072701) (lf 2072701))) (node (node (lf 88255274378863047984037892) (lf 9371756720948718764056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295801989) (lf 138552290541646) (lf 14295801989) (lf 14295801989)) (node (lf 16040911047) (lf 107762072190996) (lf 16040911047) (lf 16040911047)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 1144014369366392860) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 127557510103144) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484269) (lf 1062946280089419812) (lf 16980484269) (lf 16980484269))) (node (node (lf 149538950201352) (lf 139648916504604) (lf 149538950201352) (lf 149538950201352)) (node (lf 103915996995733) (lf 8855301938875533361192) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 7231970428395444469768) (lf 1777753) (lf 1777753)) (node (lf 16980418741) (lf 127554758180906) (lf 16980418741) (lf 16980418741))) (node (node (lf 7969714099905612644488) (lf 1135012670153392192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565801316524) (lf 105565330604086) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709622460577) (lf 90169483231246) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544902529118) (lf 129754989428796) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3691307015) (lf 138548666662936) (lf 3691307015) (lf 3691307015)) (node (lf 57729259987013) (lf 139654889193596) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 765703206855852070) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178809))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707655931444491223180) (lf 1135012667535654940) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223439) (lf 127557510234216) (lf 6510223439) (lf 6510223439)) (node (lf 1080995317913796814) (lf 8560136017098110894116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46732801155093) (lf 12080930868) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 9371756731943835041836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 96767761809420) (lf 16711950553) (lf 16711950553)) (node (lf 8523800631) (lf 1071960077219250236) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020038606860) (lf 10200776728) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356260921) (lf 9150485880549023481910) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892515) (lf 87970862792724) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 130857722298476) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999399) (lf 9150512885654113337368) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502109321) (lf 9150593972437638709312) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 11409817642) (lf 132506789159081) (lf 132506789159081)) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 1044928033423917192) (lf 1008898681950502940) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027415693) (lf 9150593983432754987092) (lf 14027415693) (lf 14027415693)) (node (lf 16040943787) (lf 1062952876890751036) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 819744752580083736) (lf 11476787339) (lf 11476787339)) (node (lf 105564995944616) (lf 1117024657037197340) (lf 105564995944616) (lf 105564995944616)) (node (lf 1728707) (lf 76974940848136) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 855775192826708006) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 100067638165556) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 801737500090843148) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 129754318340146) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 7822194189957278826520) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 139650862661696) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 97866467393556) (lf 1876165) (lf 1876165)) (lf 3473689))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723179) (lf 1008905279020367900) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472298791052) (lf 116009215361044) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980484331) (lf 91270471270436) (lf 16980484331) (lf 16980484331))) (node (node (lf 647183) (lf 548892) (lf 647183) (lf 647183)) (node (lf 31339638579237) (lf 9371765736944066543656) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038938879508502) (lf 91268592222216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712098005) (lf 97867943788586) (lf 16712098005) (lf 16712098005))) (node (node (lf 10330573028832560988180) (lf 16912769148) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738221912093) (lf 9371810779537410097204) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810645) (lf 8781496932788888633356) (lf 1810645) (lf 1810645)) (node (lf 14020088513050138345532) (lf 8560145037491505184828) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95119098552453) (lf 7822239225953552613400) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 136353669906516) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 129752305074196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424553))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125901) (lf 14227767324) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 950362886474530852) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523751535) (lf 7010564478907416199204) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (node (lf 12148170901) (lf 8855392010868080934952) (lf 12148170901) (lf 12148170901)) (node (lf 5973385241) (lf 7231979435594699227144) (lf 5973385241) (lf 5973385241)) (node (lf 1135043461781422260) (lf 846774598292176946) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 972865490711117960) (lf 1008916280780783688) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1135012671898681516) (lf 123157516910646) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 123709823778976) (lf 11812323342) (lf 123709823778976) (lf 123709823778976)) (node (lf 140204578889967) (lf 107764890763326) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 127004935774343) (lf 7822284261949826400280) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 9298059838636526469184) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 936839992696242214) (lf 132506789404841) (lf 132506789404841)) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228210727) (lf 1080973869248479260) (lf 4228210727) (lf 4228210727)) (node (lf 7583965257) (lf 950362887414054962) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 8560145024297365651492) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 1080971125033140276) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974220161190) (lf 105564659515436) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711884953) (lf 1044923083876270092) (lf 16711884953) (lf 16711884953)) (node (lf 16712130743) (lf 1071961176730878014) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819112091) (lf 1008889885857382424) (lf 12819112091) (lf 12819112091)) (node (lf 175926223028284) (lf 9150512902146787754038) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 792723704303091732) (lf 1990851) (lf 1990851)) (lf 3490055)) (node (node (lf 57727112224777) (lf 9150539907251877609496) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 9372026958916594040896) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855486620552901755048) (lf 104465417109566) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457353))))) (node (node (node (node (node (lf 1138821) (lf 3440975) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 9371954879332323426328) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 9298113886230101524552) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 97867272749106) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449436175) (lf 1080977167783411740) (lf 7449436175) (lf 7449436175)) (node (lf 123709085573321) (lf 950367286131720252) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792662171752) (lf 130852890460196) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117108257235077) (lf 900827140072210486) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 131952938975276) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 6567779557548658819084) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 1071986465498316908) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819030159) (lf 6715371531134182948888) (lf 12819030159) (lf 12819030159)) (node (lf 106115691323553) (lf 9371954895824997842998) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258149) (lf 765693304271880212) (lf 7047258149) (lf 7047258149)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498123) (lf 810742494416699420) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906513093) (lf 9372081032898448162936) (lf 15906513093) (lf 15906513093)) (node (lf 68727060930667) (lf 1044949473497514064) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1144052852273938460) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 87970057486344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919390896) (lf 104464745218086) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12282175639) (lf 15033172003) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 109963242962996) (lf 35737953443865) (lf 35737953443865)) (node (lf 1126020867216195738) (lf 11812306956) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 8523833451) (lf 1071960072789655608) (lf 8523833451) (lf 8523833451))) (node (node (lf 1368227) (lf 6715425574329711493144) (lf 1368227) (lf 1368227)) (node (lf 11953940565910645915652) (lf 136352864600136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 7010609506107596963860) (lf 7047274567) (lf 7047274567)) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 12214255644) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028197523471) (lf 116009618112550) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 93469494558756) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5435940877) (lf 123156241842204) (lf 5435940877) (lf 5435940877)) (node (lf 33538930286629) (lf 123156577386536) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728711) (lf 855780695350951944) (lf 1728711) (lf 1728711)) (node (lf 16980582629) (lf 7674692304856976687146) (lf 16980582629) (lf 16980582629))) (node (node (lf 84122774184073) (lf 17046683715) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570810909) (lf 9150512901047276126260) (lf 68723570810909) (lf 68723570810909)) (node (lf 1040479) (lf 127552744914956) (lf 1040479) (lf 1040479)) (node (lf 139105067180221) (lf 8560172059089269456956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6641602578041397330052) (lf 105563317338136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 138553498501216) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 801730904363253796) (lf 66528037642341) (lf 66528037642341)) (lf 3457327))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 17046683676) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074416656526) (lf 14161362986) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 140203907735783) (lf 855774093315080228) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 900814494413422636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9372062974519473537064) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 129751499767816) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 127555160834104) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 1117015863829921888) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341879) (lf 7600923349557583544374) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 8781587005880947834894) (lf 1925349) (lf 1925349)) (node (lf 140204511707326) (lf 130854635290686) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8486322021408760414342) (lf 7600959361861928157208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485861384) (lf 9150512907644345892928) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 801734202898137130) (lf 132506789388489) (lf 132506789388489)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 97318121808009) (lf 9372062965723380514840) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695947) (lf 9372062992111659581512) (lf 1695947) (lf 1695947)) (node (lf 7449960491) (lf 103364830920760) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 7449600015) (lf 1008922871206674460) (lf 7449600015) (lf 7449600015)) (node (lf 16174948553) (lf 950373883335802942) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 846773498109460518) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954846693886673028) (lf 1144014371850010678) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558569) (lf 8265042159511796252716) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007643) (lf 792724803277864972) (lf 1007643) (lf 1007643)) (node (lf 1693419988264484920) (lf 11945836594) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 104464343285902) (lf 8264898033328603856920) (lf 104464343285902) (lf 104464343285902)) (node (lf 106115624304800) (lf 109964048269376) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906709733) (lf 801737500627714068) (lf 15906709733) (lf 15906709733)) (lf 3440913))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 1053936882281627786) (lf 1080958476085461020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906611397) (lf 116009215295500) (lf 15906611397) (lf 15906611397)) (node (lf 110016824881924623630630956) (lf 15839002732) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652997285959254020) (lf 1134996726496591896) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133602945179827) (lf 8264952085320225423400) (lf 133602945179827) (lf 133602945179827)) (node (lf 14295802005) (lf 738665109437841416) (lf 14295802005) (lf 14295802005)) (node (lf 2023667) (lf 96768432209962) (lf 2023667) (lf 2023667))) (node (node (lf 1499287) (lf 16107462768) (lf 1499287) (lf 1499287)) (node (lf 94298575369917379513745432) (lf 131953475846196) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6510321693) (lf 855760899175546892) (lf 6510321693) (lf 6510321693)) (node (lf 17114816755) (lf 12751192120) (lf 17114816755) (lf 17114816755))) (node (node (lf 29140078370853) (lf 8264952076524132401176) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 123159127523406) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 8707709960891962720276) (lf 15638257863) (lf 15638257863)) (lf 3227941))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292621) (lf 1008906378532012060) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 116011094507580) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484325) (lf 855780697230000164) (lf 16980484325) (lf 16980484325))) (node (node (lf 1225023080049508360) (lf 136350381572124) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 11363464596172608782356) (lf 139649252048936) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1630359) (lf 855758700152291336) (lf 1630359) (lf 1630359)) (node (lf 16711983285) (lf 104465013653546) (lf 16711983285) (lf 16711983285))) (node (node (lf 119307280490633) (lf 1008911880586788928) (lf 119307280490633) (lf 119307280490633)) (node (lf 139101174472885) (lf 9150666023434607001652) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 96767761825806) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104127525053) (lf 8707800054874742849596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 139654083887216) (lf 15503777927) (lf 15503777927)) (node (lf 62129453998121) (lf 1044925284241702948) (lf 62129453998121) (lf 62129453998121)) (lf 3359031))) (node (node (node (lf 4899282953) (lf 3506553) (lf 4899282953) (lf 4899282953)) (node (lf 130304812884109) (lf 1008911876090232860) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 116011228856382) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 7010609514903689986084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004497941) (lf 1116987276527599660) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638441930775) (lf 7822230229749414133804) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885013) (lf 738678309214519308) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 855787295105073212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478020865789331144716) (lf 774702701744455704) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325175) (lf 9298023804341949300790) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 738678309751390228) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 129756331606096) (lf 3227907) (lf 3227907))) (node (node (lf 22542605918217) (lf 9371846792941266337816) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 9298113881832055013440) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 882798996190953514) (lf 128108474212521) (lf 128108474212521)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 792726454291169416) (lf 864783491727163420) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893197963) (lf 9371900865823608832078) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 129753110380600) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 756694357796782104) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833321) (lf 1117015860944044060) (lf 132503030833321) (lf 132503030833321)) (node (lf 696403) (lf 15839420524) (lf 696403) (lf 696403)) (node (lf 132507192074417) (lf 801731996895559718) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 8855446056262632734764) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 6936741460621285212172) (lf 2056413) (lf 2056413)) (node (lf 16712130793) (lf 103366038880306) (lf 16712130793) (lf 16712130793))) (node (node (lf 15101075617) (lf 6715389545532692463640) (lf 15101075617) (lf 15101075617)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 1941733) (lf 1062946279015677972) (lf 1941733) (lf 1941733)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 864790088797028380) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298791108) (lf 14161117196) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 139104396091627) (lf 747687701855387684) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 107214597963804) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 8264961092519480180776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974919) (lf 792724803009429512) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 11812552746) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 16643981379) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 7822284277342989189172) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 7674692288364302270476) (lf 15101305045) (lf 15101305045)) (node (lf 1711436586065690716) (lf 15838576696) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88255274414891845003001860) (lf 100065759117336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543813) (lf 139651802185806) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 8560226080294565445652) (lf 16040911015) (lf 16040911015)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 12885426204) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858267791) (lf 129756533358700) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368016167084) (lf 1071953479344177188) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 149538950184968) (lf 139651063988252) (lf 149538950184968) (lf 149538950184968)) (node (lf 12685058227) (lf 9150449844055423057960) (lf 12685058227) (lf 12685058227)) (node (lf 6510288981) (lf 7674692286165279014920) (lf 6510288981) (lf 6510288981)) (node (lf 16980287669) (lf 129753781469226) (lf 16980287669) (lf 16980287669))) (node (node (lf 972865490711134356) (lf 1135014321366990912) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138551351550132) (lf 109963377180726) (lf 138551351550132) (lf 138551351550132)) (node (lf 123709823844560) (lf 91268994875406) (lf 123709823844560) (lf 123709823844560)) (node (lf 14093884496544902398014) (lf 130854501072956) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120682653817520134) (lf 139648178307096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 8265042170506912530496) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 96768164626470) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211577))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488486540) (lf 1144019866924613660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7583965263) (lf 129756533489772) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374734) (lf 8707709969688055742500) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46731190509573) (lf 12080144436) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841255) (lf 100067101294636) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272217) (lf 87970325921804) (lf 15101272217) (lf 15101272217)) (node (lf 16712130803) (lf 12617908284) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663780156267462668) (lf 864774695634042904) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702584) (lf 9298059833138968330294) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 846764700808478740) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 57727112241161) (lf 9371873814539030609944) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9371954901322555981888) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 97868347342898) (lf 136904835670185) (lf 136904835670185)) (lf 3293511)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957384) (lf 1080956277062172700) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15906463941) (lf 9298239993616737894484) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 12617777212) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 878301993096364056) (lf 13624270987) (lf 13624270987)) (node (lf 131953275011240) (lf 1135039055815114780) (lf 131953275011240) (lf 131953275011240)) (node (lf 1990867) (lf 720657313366704136) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 1044926379994841126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691175943) (lf 14227767331) (lf 3691175943) (lf 3691175943)) (node (lf 66524816023605) (lf 7379517383576880857140) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728667) (lf 96766418944012) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 855787287454646328) (lf 8523849851) (lf 8523849851))) (node (node (lf 319523) (lf 8264916047727113371672) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 113263120072776) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 846758097833099284) (lf 1876133) (lf 1876133)) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 1080962874132037660) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970471896088716) (lf 950362885400789012) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104127639725) (lf 792727003911766052) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892706443) (lf 1597468) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 105564391079976) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777875) (lf 6936741458422261956616) (lf 1777875) (lf 1777875)) (node (lf 16712097973) (lf 846770192461004842) (lf 16712097973) (lf 16712097973))) (node (node (lf 84628054252196339615170568) (lf 16912449603) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311917) (lf 8265042163909842763828) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353237) (lf 103363488743436) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050138345532) (lf 8707718990081450033212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905692598437) (lf 8264961083723387158552) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528711) (lf 138552693194836) (lf 4899528711) (lf 4899528711)) (node (lf 1908841) (lf 130851816718356) (lf 1908841) (lf 1908841)) (lf 3457321))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511141) (lf 15033171996) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532717199) (lf 14161313828) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 8560090981101837107236) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 810742494416699427) (lf 10403094675) (lf 10403094675)) (node (lf 12685058213) (lf 8855446054063609479208) (lf 12685058213) (lf 12685058213)) (node (lf 6510288969) (lf 8560145008904202862600) (lf 6510288969) (lf 6510288969)) (node (lf 1135043461781291188) (lf 1062947380406353970) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 1269787) (lf 1080973872671359048) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 123709555343520) (lf 936826793187803150) (lf 123709555343520) (lf 123709555343520)) (node (lf 140204578889919) (lf 8560226103384309628990) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 127005875298439) (lf 8855301930079440338968) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 9371846814931498893376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 1044926383753330726) (lf 136904835915977) (lf 136904835915977)) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (node (lf 2886000655) (lf 1117002666804314140) (lf 2886000655) (lf 2886000655)) (node (lf 7584096337) (lf 14161428530) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 104464611000356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190675) (lf 1116999922052169780) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 109962706092076) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 1062937482385784844) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 12752126014) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805764239) (lf 1080947480969052184) (lf 10805764239) (lf 10805764239)) (node (lf 175926223028280) (lf 9298086854736732602422) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 6936714443421567451156) (lf 1990819) (lf 1990819)) (lf 3178761)) (node (node (lf 57728185999369) (lf 9298113859841822457880) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 9298276011418640646208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150634525732254580904) (lf 114361021759568) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p42522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c42fe5113896e0f92888c5390922155a887c0ef068e05ca41cc7d90ac6214441c510d80da04ea87fc5470dea43fa885c595039144261b4910900aa063a884c36921a241940b18020a20f137c23d854ca20b209444288830cba1d6a881c52f2169440632e868aa1ff0d9c3ab47d190d61f4287ec52f09c642d409e90fb905243e6435879aa1ef1bec37b8580a15b0d8c85690b8a0e341c444150f58cd6118a879c36d031614943b250f188b219d2877c7310e5e1602876c58f0cad43ae417882ca1d3038415850e782e6022e3d2879881130224002808aa1cb0c441bd50838bca420a810c5ab0b1e4082871c6590d15438678b8e7b057a3ca286fc6bf0d9e160286ec6f90d761b1c39490d6a1b703c4845c4972115436619d8e1ea1af1d8c86ac6630cce1602869c4fd02ad427619d909ca1a30da4867c12f0315433627e9080a153151c854509189ba125c84847d38fd61f4a865cb2321930dec863c82d105e1f9a85bc52b216d431627c85f10e35424e849880ea1872094860c8851105425e24b9096a17f17c435550bd8a8219243a850bb868241a285cc5470dea0d8c3ab50b781ea426285ac4e30a9d42ce27790b18a6e156a857c757215b220c44287df06f542ae32e8758a15314b4834909510f212cc43d88270a9d429e1e28406a14b3e8439d50a390f621e2850c87d102212a284fc815105e220439d47f9901e21ec3fc509d8e763e84591508989fa4222408c86b1021426e2999099892e135c84bc4a91f562c8a84ac5470e3e41a43ab8879212721ec4435091895204f4847c80f10f61e62846c4f520f1422e254881110d61e9c0b950898326048c0ab50878b561d8a842c73b0a9e3e867d08878a1071be42ec85810e62198c3b15081824e055a83fc49b0d9a3ec42c0507d8d761b1c2c0507b9f4605ca3d2c87b0f4941e629d855aa0ef019c06a50758e2241ce416882f10dd41c644287dea0df049c836c70505fd41ae37c8764a0d31c7c39d50678832149a832c165031506d601a81b4a0c714f41d484b0a0c30cac2748140a0bf025c7ee505d8b7616e4269505b8c3a19ca82cc7050ec9407e0d385bb203d15ee2bb857b01ca0ad282bc57b0ade01640f2505590de414e417879ea0a3025c05a504f8b1e17ea12ec5910bf508be30b809704ba08ba80dc5b1203541362db86728fb7028429347af8fb61eba825c4f909a511062db861d088207a2824c6170455411e2688158a08b1a6c2c785b1041617ea81ec1ab2079410e2ce86dca08316c410590008ef313042618778a07f16ac339503d81c20b747ef503b813a08b21d3c397074d1fce41187f2a0731edc3d65037878e101a81ac0e1206700fc08650318c1618ca817c5ad0b0140b6127822ea0570f240105029812202ba813c4ed09a540962c885fca047011c2578112a0431a3c2fe501f80c6079a420c863108140763088656a03701740f4501986d619ca80bc5770ce51db63b68002a02b166c32b47db90c61f6a809c61f0a4d4046431884aa01f1d3c3a38f78a01b10bc20f85268f9321cc3e447a182821dee3bd87a0a017148421e50098ac6211c4398832a00f018c26950058b5617f2801c1a5008209ac0e3500180ba07927ffc1e103c6003c2b78230909f00440894837834a20da3bac775109d1ede43987b69ffb069402485a103993fee42386308c2b0e7402f84610b6a0f42309c6130c2a149a0efc5810042077c2c080210e0e3fe609883029fb706947ed4ff78d661b727f8c203034a3fdc0e585650ace3fc27fbc005000e07942b7822c9feb185c11642a981b60aa27f9c39b009216841dc47c190e61f027f8c1e50883003c116443b8882145421d4fef8c6602bc426878990461e227f6c7871fd7218c3f84fe9834a01242d081ca9fcf212c7f2c8630f5d3f8e2c5803103713f8631080a3045d3f7e35982b4906f167c35982b50012073a3c2c7850fda02bc07c83a68ee31dc441b85629fbb18741164fdb85620acc0048569039d3f6629b84eb0ab13f5e2d585f89fab164c2fc4fd38d660b6c3704fd186520c4c195898693730c5c19689b89ec33ccc7a883751ec13f3e05185269f9b1acc2c886da9f97027430b82309f9316dc308867a9f8f1bac3898fc586fe3f0e434886b0fc51de62aa87630a42118a3bbc86d10de1ddc3bc87fd0f3e0f9425c813e8c0721643fe46018c0615943004fc1893613ac2694fbf89ea156a7dec483081e11927ddc097049e02d27dcc61d0ce93ede30f822c9f6b3ec43384fb39f0e0644204c1650041100e20484c108053ec630d86190a4d3ebe27d81589f5b13ec0ad4fab904e3ea643d880e9f4f204443587a69f4b14bc0b8854d1f471e947d0c87b104d3e7e20b84688ebf134c3af852690171de44054f9d89e6121c7cb85150aad3e6e08481589f330f14207848108c93e5e1e2848708c93e562468f938a72155a7c8c40f086d3e3e35c82b49f1b32dc66181f5199519e630e82308cef19e42b786769f1713f40ad415d8e0e16020a9c15d098a054a7c4c0a1045d3e1e094816303213e162c885f89f0718f47c0c64f0b01194631f86510b013dfe26684c300fe101259dc4e906321c42591c54309ae14ac2a749b393662c8c5b6830b167526ce4f089c1060e26ca591c31d06222c8a7bec54308fe138c2a94f7b89c6152a7bcc0950132149a7bbc19d0369) (q (ReplayFast.packedGroup 6 0x150c88143e380e213a419683e309761e7e0a091b70f3d0ebe1d78580a3bb13a429a9168a38b13a419680710ba24812845c535068e422a2a7c5430a9d46d618b86ef0e211ff6873813887c7126c274832d0ba246d438984b910da21bc42c882f0ffa1e7c1f18139074203a425851b589d20cb403885d102824154389518d832a055a8c1c40f0a72120c21b51358dd61c7c29a834710f21cea891c8670e193f0e084914a90af4634394885720d60d7c7e18afd155246d44cc920f24160ddc90187e290af460c7e1918d23de2bf455491dd0e522c245838999160a1734274853b226a1f8c42b886b08d621a43cd85570e2613ac25d9123160544d647288e30e520e041bf833706720d7c3a88aed0eca1d9c36186d50c2244d242bc7e30fca21ac42c886910ae1c4c34586e70cb21d8a8c1cfc3231a1ca48f78afd1552486c835835f13320c9c2a1918313313f0e8f78afd238a13f427b921d16090de67e18378a39f11e4345510b834a442a8e2d18d239e2bf455487290d9241ac1af8b0323e22c8c416882f0fce471490351cf95fa47bc90e8b09160a0a947ca91cea43b2aa490dd21b06522c2290dc54316122c1c270911f0b9a20b48dbc82f10de1c528c6cafd231a2aa48f791b6a43303a409c51b7a36e2664193920b07021f8c435879b241e47ea90bd07106fd46de8ee8b09160e2c344cc85cd236d46368f78afd231a2aa415286cb1dda0c6c576518da31a47bc57e8aa916122c1419482a5032a37e28c6cafd15524634194831b240e2c22906c72d0e5616028c6cafd23de2aa490b8b09161a4634576833907021f9c417882d164648328c6c6d71606463459152178a86138488f882d105e21bc5838b0d0b9a1bac38947fb90d61fea90ad0fb0271484e8cf8140a3fb190c8fe51efa3de2bf455486cb06aa482c576921186363ca28dac6cb2369483e078920d8d922c0a905c339240f1b2c57647ab8fd61eaa901c86b0f3647ee0358138a3df2bf455491ef240e47fc58291fb16121ca48f19202a3f747fc8fd8b04a41305b406651fb8a8647748fd8b08a40f2aa457e91ef23ba2aa44cc8aff00e2022414e8cc2a40b47540a051fd8c6e16028f7d1ad160a2bf48f791fd0e52478c5548b092407150c194911f105a20bc3f38af724030d841bf51fd955247f48ffc53b226147f65848b050652150c8fdd11f105a20bc3f3918b161947e61708156a3ef1b0c36a90d4a3df2aa457e91ef23e147d63898865110722142a388830ead47c68d68b04a3df47bc39491f115fd47ce1879124a3e3137c2a18b09223e1744416882f10de47a48f18af6a3df2bfc26f854316122c34194911f0ba21bac80fd0730e253a466398e91203e134a855c547215547b637e871aa3d7058c20451e9862e479e3778712a3cb074c6eb51e386de4162253c497094d478619c80ef23bf46841c051dd86520c9c4d151db8a6647660789090a3af01bc06b51d589761c4a8e9c7a50fc147463089136a39f2aa41948601239e2c442e88ee6a39f173478251cd877a0f928e5c8030f154726346886910d621528e3c71b0b5e134a845c0f921151dce00188230ee5471618d91589fbb06a47ee51c380d605028e0c0e902e546fe0ff8cb48953125c07484a8a37b0f1487a51bb8f4a1e328dcc6030f3946de27483651f8d205641788148f271fac3c951b5864e0c6c4ca51b3a1f21e3a8d8c05f0185200e4428802a35f00e404051a9806e02d28d3c5470dd646a27fad1a70d15050e0d48ff48273050c25a8138a2f70d9c8bd51ad8a7646ae0ca9142a3531974345875b234f430442951a58a1e14040b951a3891e10ea8d0c13d233f43e43f1519d896a12cc17a519b892e136c07c85330951418e24d9062a3331744272806f077a11c41f25197808602d28cac83123271fa41c0515b8a86447c863915aa323216442b518f8b9a1c4a8bcc54322f14636416882f0fce462e1b2837ea3131f7c1bf518789ba448a8c2c28d1ab9460e89991029f1b3a4c0ff8f8ca30315043a8517f86520dfa8bec067080d45ee0e982f4a2f344cc88f47c790b21f1a8bbc0f102e545d619b91738dd61c7c1b290ae90f31c4417ec2fd10f145c629a80ef221e022c09e515789d2455a8b7c4e90a6a125c07884a922db44fc38850af8a8e42ba8b5c71f22cd45a624b80f10951459e1a39084a2cb172c1f25163899e133417f5161881e149a8afc4e120ea2c8a8aec1050041456e18f915986720dea88ec5430a5a1c7c88e480f8a62203a8abc13d20aa1c428aac13701a9454e07c853321150bf643d886685f70bec26882fca2a31ea44178880901f1c7c375849709b6203a8a7d1130e1945363829128a297049c8a4c4f102ad451e24b84a8a20b13842a1852f220a153a8a2c53509d2436a8a1c4f70ab54506838837ca19f1464867480f8952203c40a887b105e219c44388810e1a1d5433f8736a27f3ea4433513d82b6055c01c9108a12b1bac84a50858a86138429690848f9f22143e7513b90ce1c4289cd0c110c920664428819097944de37f91358e061602899d0c706fd44c6249912f89e6155a896c2c11b911fa63f587e8a257222c404c859101144a63948764a24f01b40a0512586c20dea891c0f1027944861a78392a23f1384297854ea23b1d5c861854ea237139488cc5cb0e25445e05380d28a97137c23c854aa22b) (ReplayFast.packedGroup 6 0x2024415530b8246056a984c5bf0e194c1e86088030e3e196c3aa84b7089d4c161af86590ed542c627590b0a607016410c51f189e647c2980c5391f7d4bfe08e8319230d4bf61b7818aa5f70c9438852f98b5619d28b6d16d228d4bde036928aa5eb19643aa52f3a3de1cda3bec547023a1bd43be888d0ea94aae955888aa5e311248958754a5df13440c5524da49a451a976c7fb07c94bae3fd83e0a5d314c407a9146a5cf04bc382836f05fd4b9625c8140a5c7148421f52e1807a020a96fc0a7087d4b76382836f0ed54b6e05b8190a5b3203440b90c10f561d542878170a5af015404152d58e3e4b0e37592c2a5a7020c968c01102194b3e444811d09794b369068526a597138c07a9260a5931c7c3aa52c7864a04f4962c4bb0e214b0e32d8754a58300f401b843aa57f148421e92bd886e010c1dc5197886e024c8cb52bb807e02d295cd08f02714ade2088580a567200c86092b2a56b45b48cd52b388924ac62858754a55f160420a866508c544d62749134a55b14e48985135864a44d2955c80908994aa638f92a78dd61d5282ad29320aa479a952c03901054a8e00b810ca54300dc21c529f8b223e1494ec5710db5039e09580e69fbb02747ee529ba526415459d52998c4a1a2294bc6eb0ead4a561d0843aa3cf0c648f34d678cbe02f46b35293823a0c640a052918dd64472947c3bd08951fde2e987f7107d4a368248082a517172c8a752898b2e195a7f1c1311fc54a1e27a8556a50b1c7c39b52838a562c8c7d584a4a5031d1c293421b83a2086a93fc44f22561d62405c80b10b549f61de9164a4f704a40105279826e386293bc6eb24eb1c7c3ab5273868e49c68d2873aa4df138c2a9526d90fa1cea073c2ad01cd49ae32c9269881e118a933c3bd089d499629d855c8dcb197c22746df8dca15a436f513b89ba14c48a390911f5212ec89d526389ea157a930c52b24bf153492ecfab228d496e09480e6a4b31fe41f052578b6e07a292ac35f0321494e3948766a4a31dcc40d524f8cba1d6a926d08f02753fe60ec8ff8a45f48bc386524b8a6e13ac2ab5249903e4782923c76d0f2946f68de8140a48b01242d081cea37b43e48de5243a0e6154a917c4b707bd47862e58714a37b20a42a9517b904a154a88fc7290ec5443e9118762a2131e9443051078a5e490a87ec4cd0e35436e32e83670eb542ee3b687d4a13b0f141ff5099862a48ba83fc8292485412601c803d096140b60988fff80b6134a7f1c12b00413e9635e907e8f0b0e5c3c24f9b863a47824dcc4fd10592216097910890f714b484e48758a8643f2439c53321b51dde273877690d7150c7d248698dea45ea431c52b2131218629a910e90bf12248de48598a86441a0dac58d0369214629a90ba9093150c88f4845834e412241dc1a91ffd20d60d49048906706a4816444183521102417c32913710aa60d182a8904706747f147eb89e23e6a2a9c5430aa50aae0d182aa844b068411243a5872e0e920d9c19d036506e60ce81b88897151422544a5892e12922a8c5430aa11d5e2a387568eb3151c3ac47558a8e1d52228c54508a1113e2a2844e88931514224444d8a8a11320dbc19d036d06c60ce81b08f9b1fac3e6477d905e1df2029c82f00a51ea641787a88fff20bc3ff400390c6000a3fbc8750fed1fbe43a87ee904321d4424479190b21e423dfc8590f7d1ab643586ac897b21ac25e47bd90d61ef240fc86b10d1207643d881c8f8721ec3e14511910a14423e2c8850f891f763ee88448feb1f743fa43c390460f0a3ecc8510fb1158e43985628edb21cc3b646ad90c21ab240ec85f0d59158e4198562903720ec2b147f7906a158a288c8210a2112f640e84bc8efb207c25e476f903612f21e1c7f70785014e3be805280071dbc00141d78b52067e0cf81d68a97150c2a5524389c615362a1854ca48308ac2bb8229002e0ad291fc12303151d6e2a3875a96771bbc59d51ed89fa47b2874c1ab21d1406e0d3901aa07706a481d5001834e400282fc1a920bd3f2e0d48fca9fa7167c7e94fdf83563f7a41bc2db106d3f6e16d8fdaa47b16dc7dc4fb783523eda7c7c1ab1f1d19e60d48678839f06940e741cd834a07321dcc39b07713e260d48f8881cf128407341c9834a07220e5c1a50395071e0d281c683cf069c0f341e9834e07a2114c1a9045107960d381e483c7069c0f141e1834e0782258c49b09610f461ce83d0846306a4118422b835208aa116c1a904590ad60d582b4856f06ac15b42b183560ac2159c1ab056548ee0938f8aa40b13cc90252398e5241aa8a6c36b229908be0d4822ea083069c8204fe183523f827f8c24b1fe13e562798f94a46f0eb421c52358e62199c86f5233814e035a918c3c709a548be08e8f7b89c6150c0a090fb1ef51e8627187a1164548b6207843c8f431e84418522ba2721c42914c52d0f35489e1b790cea44b15c42fd42f5823a0bd2843c703210d488e36986c121a9488639491e287c717441f1521f8c6e44da90ec3c509a5486e1b3911ca41f0fbc269520b825e0bfa903c40b014e10f2902c539091a1562901c4f923e3124c2af50118c621fc680887f0a143125c29a8347214147be40a8880a38b16542fe51b7824e0562850c73b01f2428285ac1d31d4920b637c871b0d7e420a3cdc543216a20b4414882f10d621bc3cd91c4a207))) (q (ReplayFast.packedGroup 6 0x51b6104815a9b9b0d4491c8b09247244a426184d120f22f14531818f016e062c0af852f066e0e446e68bcb015a11fc0ba91bb01a551460e98dd89b9b48e449c89350e521d9c8a6912909a2063c281866b28a20a6c34b869917662b2c23a859f1b9951ae10781c6a8d33ab476f82391c91519e00b8112a8af130c992945f226e0054a2b54659ef2443c05a5463a8c60c9418c8b1ca8c726a418689b6a2a7136c8a95461a29a0d3c35b8e0ca8bf007400f9136a8bb166c0e4545b807e044a992c00b001a44da281c5b7264905e60568b0482df05bc2818178a8b316b43845457821a00841cd84b0a8ab13842a75453889a13fc2a65451a8a21d9c3b4870321dd51463318667226e43bca0445a7818202fc01043c389c611ec036855321f64a4a1ccc3990b4e0f0c42185d4a89f011402484b0a89b15cc2bc8674a89715b42bf86dca797159c33a53af83d21c0c2db876a8c87190c3a85243891e4eba88cc4e108f2490c88c506389da418c07493caa89346443445447869205d2a22c5070895510e274813ca6eb13a49ba54418a1611229e5c6ef27951ae632887508d6f0acc35c86b70ec950fe38891390ea950f69069344a87741740f454399f0e105c0c88fb30a460f342324417899e04b42328417004150de2769062a21f00fc02184b08c871ca4321910ea02708b47f09012881350940c7818d025a1022a1ad1370ed14f8602093e0a867024c06153ed88f64fb23eec7dd0f6950c62908436a85f027433c542d898a133c202542b967641cc881421b8b7e086aa14c5770dc1509e37a911ca84b058c094818aa12f14ac84b5423a6b20e9292dc16324b5508635982b2a83f41d42a74f818c223e02a0ec541283719543a8541982c6149aa0bc273282b09ec04b8230a56b136c95a54138c961d429b5d1290e521bfc9b58750a4f704b493d54118dde1bac52a540f8cbe305a977d2ef0ab6503626184c521e5502e7e58270a5df146428b836d25de50261b68764a79314e49e4540781e235ea8ecc533023a4762a02c4e900da4a4a9c9c0f52725500e298909fa13e451a3e5c7310ed50b3e8a387cb059d50067f28786a7ff09c47e5827aa7fb13142ad53fb8c9609ea9fcd3f927f63ac41208d12a7f708d411b8d20a7f33934682823b1c7d4fde11a82391de54fd602293f38b3e073a9f8c5cb234d0fe627083f8a7df192c13953ed80da3dea9f5d1390e254fa6280854ea7cf1bd4861c75b13f3430c2a643f989b613a44fc43eb87f20fac26953e58b5e16b42694c1d8a56451a4f4c4d709ba13644f449fd93fa138c60e53e3846a3ada441c8830a993f267e486a8a7c3166c13681cea7bf047409e53dda1f6153a8f7d1ef20d14f6e38f922b0ead4f6638893d7a0e615329eac6eb0dde2e1a9e9c4e9103e43e438984bb02794efe27493bea7a3001c11653938a624e4a9e7c48b0ab94f3614a827a8fa71f4c44753cb823a455a3e5c8150f954f26248855ca78f13cc2ad53c588fe15429e1c4e110d54f0603f81271f594efe29693650a9d45c61859170a72303bc9c852bfa3fe14ec2488649257e42f29dec6491f214eee87c9186a77313d488853b78dfa4312441c88310493eae7d5919aa76b0cb48fd53b38a82192421b411581e23692088c115001204429d8c0f110e94ebe32486aa9013202422753ad89f217c41ff5393823a4e4a91ac6f90eca48d43b453ab8756191421b53a9800e020a4cecafd032e26729d3d0a30e754e96077830b10e94e8e02080b4a74316fc880539f813a00829cec079004145a62999168a72f26647d49396a72b03c49ca499d960626744cc539b88b212529ccc71f214126764ce8a29160a497629980f124ba440a9cbd1dd1611405630b9014a72b0c6489d5393861642429c8c30b0279470e19691c2a71f207c59d538d812e08b29c5c7cf0f2d4e262428466a70f167c36d538585360e329c1cb3b20e62c8a9c0c06f01a94dfe418937d8f2603529bdc0bd089d4de6295854ca4371bd490d53778b5643ba87fc71f21fd4dd603685cb20a94dce3b287690e361cc439793718b5616442c0536f8082073a9b6c6eb0e2117be2f185ef0b014dae2cb86e0a6d3165c9b3c6110b014d968398b3aa6c7206c3f983a4a6c31c143378b14a6bf01ac9af832d10de414c0a0535f865a173438a535d8bee1c6a58ac36b21de1d924cfc1cb000a07924cec99f133a138c58a499f89ba135c4cf535b80d642629acc7f50f694d5e337866d0b014d560b280bf03114d4e1e884d2a6a303e46d8513fa27e1c323b7d0a30edd4d3e02a80c2a69b15c436e534b8e5213c491193330ec54d26209843ea68f43ac2a753458d621b729a1c09301694d061868710a67f049c0ad533d878a118a99dc82724e31e948519270a673207c3fd922ea66f43ac2a8521f80ea04948af46438c86487a99ac4fd26564cce2688156a663148c21e532f80864cb62ce83b8a65713f4994c5f30e354c9e1dc859908794c9602e81e8a64717448f45321817a112a7c8c4851f213fee2b18ffa8c131824288514f80de17448a7531f8df21c6a804d0090c654c76394931b8df21d8a98cc4c1099e056298bc6f524e94c562f68580a62702dc988d0e308d14a2e3fd881f25154c3e2078468a2bf13f40ac4e278dde457a6eec6590ed137367138ddd03e237327e6cfcd05c94c36268815a9013) (q (ReplayFast.packedGroup 6 0x23b647681ed03f232ea476ccd103de3a7a179c6550e521adc85e82f312160e7c89486250736003400d87670cb2130c91c8899016a10e42358939125a24c4470c4e111c2154a473d19110552386a24882a9133065c83c42f385e61adc39481ab034a06a444c88e111da1504219875091c32384894870324720a5414c825d1a2923860d486b7034a238244cc6b722521c0c394876724722264473825d0d2e0e32473c1a90d6e06ac0d282f311ce3464476cd0711c522660d486b7035606941798d1528fa239c44c8e5f1e263aec11a88e291cf06a40d286b7052a238632a8272913334540d481a503560bcc35b9129099a130c91c914d1a32341c47788e111da172c4738f95080a3dfc47480671132138494d4d198016006405a4d1585e606a40d581a5034e236c68a8e411cba09f471a4d159a2a069c0d581f11a3134560d481ab034e3452721ca7d0b9a2862558ca1f0b962862556cab10b962ab26accef71cb209046934d3b83a6344268cc1fb1d2d345675d8e9904fa3c62485c72922521c0c37f87671f02242a683cd071a323ae41208d149a3308d411b8d289a0f390472d823b1a0d345e68b8e471a3609047654d179a2e08ec11a8d0c9a2f524473d4d0b81c20ada486c90d1a16345c11c8d089a1708fc721490d9a7639dc11b8ec890d721ac11d82411c8921ae68c82351a150bce894914d1cfa3b3417987290ece523ca3f42f38d6e48e4394876722521c0c4858e7d121a523c30894971ab20bcc43588dd12723aa43498e891d1e08d47194ea99d5224c2435c6b724721ca43b391290e06242c73e890d0c220bcc43586d5226e236c49a90bd1d5224ba73ec7290ece242c30882f30d6e21ac36b82a722521c0c37f86e7098648e48a6947d0daa52642a093af0cea524c73e932526ae0694497892912420b94295847f01d2497a992c925127224c449684db08fe14ac9ec82e91d4d413e0028011021d35663948767291e242c6ac91289d5317347544ecd8e06078a179c7290d6e0bcc8c049079206241489b42f38e521d9c48382f322521c0c37f914d1cfb240c4828f80920f1adc483838c921b1a3c8274907920e242c73e87290ece1844a4786b722521c0c26492390d2651fc4868541071e19d420785271ec617e40bd8f98921b16442cd890c9cfb44a43948767291e356638186ff11c623947c0490d9d9a39f411a8f3c92171adc3949180920f1adc3949181120e1adca47886b06e60e3c36b81931339241e89487030e521d9c6ac86930c2219d4a4786b710d61b5420784c90a82149c992947f28be1bfc91c914d121a05949ab80b5120e5274175890a921b069473f490780360e7c006839b016a150421c8481293a0bac48685cb120d52767608f1f047634baa4dc14b010152660098015226d517e0d687290ece356434986110b7e0744a47886b054e1adc894829f05ca0e3c10e86d50dae052c01c945f021d525e2cd9325039552562cd81caa91f1adca45c7292839522614a838ca4bf135c92f486b8a8221aaa3ec6b72709515e3c98830a6d7064c0c551d1862e51ba6acc6b7071921ae35b91290e521d9c3a8861124724dac435945703260e3a435c6b70e521d44435865511c521ae11985410e521d9c89486b70ea252248a6948f291635640d3890310d60b04a3e486ba3a208cc2a0948f229a522c6ac8903061a1ca43b391290d6e1d44a44886b0352524473254938906155aa48cd3f046e3b2aa45c2330a821ca435b876722521d4491c8611217a522c43591d10e060e7c1cd8439292219d42408f851236172c7a954918a82523c1a188bea91f23d447c8d58a91b066483c548b925e24c46ac54878b3e0722a3dccf3046a33ba721c2451c85474691c8935127215046ac4dcd8082071a6acc6b722521ca43b3923926d61d4436991d090d71adc89484c909861ca491c854128ca4daa35bd4870d6d1f360568a628d6f51ec3e68dcd071245341a786b706a244a426887290ece48e45848edb1dca298c1798e8d0a060e246ac8337032e064c0c88bc502be14bc59889d309c603bc3fe80ad019221aaa3dcdcd032651eaa44c6110b364c940e754578a7e1b4ca2b547b8f9a37341c4914d069e0d44a3d5487a29a0d3c6e683890f9a1adc77f82e91dc151eea3d830d063226a2a3dc6b70e521d9c76d8ee505e63a342818d59050651fc75754739ef24aea3e6c34f06a2453435b8dcd07121f34a38cee11dda0afc15e8d9b27ea3962a31c7a502dd515ea39801b28ad51867d18174a0f741ec2a7500381e2366a3e6d14d069e2c72168d19b01f2205c3e682d09b9b5184a3194711b9a0d441a787290ece4534a3f8b1d28f6400ca2e94859a0238bc11f8df4a8f72acc0d783231cd95186a31834f229a2c74a3194612252130c83c8351069e13448a6946d07225214107815b28f62d7c5ae89b716b611fc96554859c32520e15e8dd29f133e24293547b8a7e130c0d2944f039e159c2b59472a8db0a6c1c854639b9a518489484c3069e13448a6947b0722520c79782eb28c651b4753548385d23862a3dd46122521c0c8a6947aa7af4f5c389547b83c6520475382eb28f5520617982e91d4151fe30e822aa8fb39fc1798e3ca8f73cbc1798ea0a8f3074c750547780f651d603a8020a8e71b4c89b54719b9a0d441a7914d15da2bdc1868e18a8df13842e6901f0a9d) (ReplayFast.packedGroup 6 0x55daad6c30305f61c0415a55ab852a0e4aad4c0891955569e8d980d4a81701140e653cd8376502c9e655a587f61802ad1c5670ad21ccaad0c0e10569567e9818079044156760f081e300c24172acdc8652b33430486d40a3814608c2ac6c2210bde5632acbd0c1252d56561618f0eab27105429355919dc60b0c76d558f89861314180558d8442085c2d88f84a0ab01ac2e69054a27344e488d5503aa0621fa9e6c1bb2799562e33e85cd1559562626d9146ab0f0a641c955858986131417f555b898a130c18095212ab5560e3588732ab030f2403c8404aaff159c2bb86dcaafb015404054ef8e3e53baabdc5cb139141661b59058aad355a470b55798ace15dc36d55778b3e0984a5c55699af204dc654498faad226bc191898e82570bec181812b056955d610c9543044155ce38f8bceaae31c143b454efa9de49daab7c3c9080d55b62cd81ceaad7167c0e653db8dd64f6aab4c325065a2abaab3d0f9238555961e68468aac71ca43a8556184e61cb4659555f8ba22b1aaaec3c5204d556e0ec8020aab30884981803727994c0e9818220aaaf01b45ab5555878e16f2aa9c299071955461b5838c8c7718ec2c05303a606020aaa7c4e10a9e20a440f90f9258d553638f8882a6831bbc9a0554b806e0e2c18195498412016404255478dd6507aaa2c59f0db9550e02c81e8a853159ca145541834a0b92a9fc4e902821c4c03385bf043d54f68248154aa771a2c8c887e4aa730c7c19589acaa6f428ca9ac33b0e7554ce1b2921724ed54c6375865d29830d94a60552f89e6121c85351c9a3921c4aa96c70707963f029cec5ef09e6121c1e283ff080e00f49ce552b89d20cac38942fd85fa1cdaa94c5dd0bd243baa93ce5527ee3ad2a92c1bb042d548e1168567039d390e1ce849d09a52ac672185d115614cce2619332aa4306ac0d38300aa3f132424f82b5060153ce09394f302b554761e48064aa37015401b8084aa3313ec0ab48c589b61c42461c8c3118a008245ac8b7116a0082387c70f09661c52a8bc2e52a2b1acc15b53fd831a063c28c93fcaa2713cc2438558a92f069ca4b4f7f848a3dfa483c705120d474637791d0a72304749c851c389d2470aa4dc4e9253541562749054a3c3137c8f054898072526a949c34d2911436e37a90daa4bf14ac92f49fd87f227f2941c4d72505479e27491e68d5b13a4949449989321ab240ec499103953362ce94ccaa231c7c85c54938a72524a9b5c12326d551ae01d946aa5fb027411452e9825e4bf20dac4dd25d106760ce81b4908b0944422550f84a220d2407c547101d533e27594cea91b13dca4652ef832e4bba9fac2e327e9543629d928689273f0492584570c2a16d42498674aa17049c75d550989b6422aa83c65b28821d62a82c54b08f220aca81d1910d1954060cc90b0a9ff1c0c37f90ef21aa1d9a813c49b204d53f623683bd0891116e7e085b508b619d2a7dc6eb10f241a2a7cc07f0fd50fa602d83e907a1428617286b30db5422e845850f214153de03680d4a9eb12741ce84fd0df2134aa79c4c3060153c626b9402a9df221c8518736a9db221c8519068a9d70d341c954e98a72156aa73c6f9259953961cd857d0ad613c425881090db9051e0a384d2a9c71c7c4a054e18ce611a2a6fc20f039522b62928750915722b42e588aaa9bb0a6c2f9821ea9b70a6c1c954d9835a2434121886aa9af08e477454d5893a0e74786c7051e194ece242839b073e4eca9d6c39b073a4eb2a30c52b28c24ce2a69c21129753c9e27784b09e2b13f424e839d0dfa3c3609384d29cf304bc1814e6b83760a541104e619cc239e473582c11e4d39e615e82bb1cf139867308f0d058e3c52a68c1cf052a0732419c0971065510e1959442a5e714c49799146a13b122484e54cf8a6e12c2a66c4af07714c562f0931490e7137443954cb8b5618642c0474189ea1be49b947398e7214043a054c98c561a22930c4e124c1531e03380d6933f16c41018595133d5316114822b000e52faa61c059010153061bf90710eb552560209494a97f159c0e554bd812e08a2a5dc595297301040e554b7a32a2c8aa5ac5b103c552ce2ca8213296300ec0e554af841a16c40f3c05903cd52b63da87750c5d52ae2db81e2a9531ed43ba8632a94f01740f054a58c0e18c2a51c0390109525e2d89496a94301640f2549f80b20782a4ec059293316c40f2549783ca00542c054918412523e02c947d8b6e0792a2fc04d033d51262d285d4a87f016401054158c8216029bcc71b0bb2437a99cc4d726f14c962db9000a59b13f438d52b380523dda878c06300ba11927c0c61704a240ea7bfc58b1e263c667f386308d2318442db869121e13c4e0168f769d9b1fd43c14ec98cbe11cc2264ebb89ee06640ab4eb989c2137c6054ea98d7a1602724c2cb057e392274fcd7b1ba60b2c70c4e999b723a041658f329d2f19a41e584629d1314f420784850c8a39f61d984369cef15049664e5f900221741f2868b1cbb0eec32c84689cb70fdc2c9803d0771391626f846d0a99026e06f809b0041390626f85529c77137c1de846d0cc2154c95988249c6b01749d74d1589ca172c99c4d0789be11e44414cbb9a4239341228ef2996750541154b838b9a172c56d490b86162e0a35bc6eb287d0bce39486b72302150417948ed91da39a471d81f31965)))) (q (q (ReplayFast.packedGroup 6 0x46549e2572782b60e2cb92c05904120792b91c193024e3eb403e8884ae43049c37e9520ae3f0c1c1bb45eb8be247b22efc5eb0bbe43bab8ecb9d0cb62e5ab54c52d0aa117b62f6871a983b135c60e462189ae5aa2051c62101454c4e0649312a8cb126ca32535f89d24d7a8a7c4e5229d4a2e26c928aa58f13a49634785805e1e12a38c2b928e1418e18c9062882f04a420b529b89b64a6a8b8c11d22e12c563828b14a49b1374926571b8a5a2162b8cc6a9084e1a8ab8bc4110c455c5616d97138d661b8a97ac3bb096e4bd423450fd898243f294cc0d3014e4a62b88c5b720b55c3e10582a2ae1b03a4431570b807a4cb2b84c47b1c815c1e1e383feae0b19143555703a74e1f82b80c71f06760c1c85656ff868a5b6ab7ec6fb0e355bee4128550adf30ee421d56f7801a1602b7ad31504415bce02281ceade3177c38d56ef873e0e6c21f56ed8e3e1cf2b75c5f304415ba6187837eaa0f1d6c25b9506adcf43acb0256e58e3e1d62b71c3cb08c95b867d88672adbf0c544345565881e5592b69c06b2da55b7623f935aadb718ac39e5337a66e2232b6bc4f92dad5b6632c9684a13301c484c56d7878a120420356d5877611a2b69c31502815b462ce8436ad9f138cb025609881e1214b049268ad9b01fca1650c7a18e154a9f4c4e127d15b2e18f832b13695b2679883db1e6950b627d942d02b15b1e11d8eb6ad8b19ac9c456c381d25b02b4dc47f2d3622329c3d38705c95b065d595e1159d5afe23f8552ad7b029ca634bd988f611fc5ec56bb8b6a19d2b5cc43f0876103c24a56b79c8e3a1411f8d0cad6b14b483451a38c92468ab59c649091e10dab58c49f0dc140b68168084aa8306acaa056af80ee3eba233c40f08cd5ab619589b6ad573e8439e56a98a561292b53c4a1093e0adab52c40f2c1211a2b51c31f0e215a86207848508795a7e19f8380ad3b019c0ac569ba1d6154a9c4c40f27110ed61da84b0ad333ca479b823d1d855a5e05b865907764c3a8dec47b00da46f2b4ad03d286d5a4ea1b80e922ad4926270964f249220a2b48c5d5074a5a3e3f7883ead1b1b9c3b2481b8e42206ab45c32d28dd4a6620784812d0a10f432c9298ad1318ac346568780de0f92b42c40f09024cf2b41c70506d61da287ac40f090a43d2b40c40f10bd59fe2429268a5d711b49758e44aa0b172ca82513fa27e451ab3ec3cb09a53eae7d58b22acf717441918712acf3011c2005677835e39b2986c4c3261947a62e691e8aceb1ca485e51f78e5247dc3b15673814e05bab38c0f1166d59be005801d021959b639486d329ff53fc3b2566b8a5603d4aa753058dce4c12b34c2391bd5599e8579665ac820deab31c31f165959862c581b2a95b52b40d9565fa10e3e12b2ec20b0605533602394ccacb759141bd5659a7a61f8ab2bc46b1fb159561228e00aca71f9c8758e40aca3197c345564f88f2154a9f4c86527d221ba8e7c5cb239d4d1e9a387e6a3eb1bac8fa564d86523862b25c27f1be959266558dd303de378ab22c4e12c89591e27d8107009559163ef87e727d3430487593e8ac8706ac0d38304ac831f843d291a4ac7f2c8c52e563d91ce1a2aa8ec1d92a3958ee05b8f98ac7317343455637948a03d454956359f322ca2b19c33d070158c60b68d00ac5f207c9a0413f827e46e48e6562d807e043ab15c3191c3158a62b78656973f2e7c23c846d17612e7e5cf84731749589eb13886ea12749dc8499588ac4f43acb0556259a3e08fc757509f8a62427a343d1910d0d588e02a8020aa07540c39c532389ca4c8ab10c5cb12f1587e1be91d302e94fa69f49296a64f4c9c21c561da072075ab0dc07b020a054aa5fc041012e0954a5f822cac335674b0bc1d31bc5585623d80d6ac2714e42488558ac23197c405560fa33e0e02824c0ad02e9012e1d89049221e513c02547798ef219ac24585150a2e118c2668762ac1b1f24154560b89c25812ac4c5312b111fe63fc83e4ac13131c293437986f21c3ab03c34114694d162418558a5d74bac41443b38dbe148428b93450766165c21b56058a5a153a9ecc4e127b1580e19c8a6490171a2c405844eac03464c43855ff81ea44eaafec7e9102d57ee23b847d13cd57e64f5847113e54b1625a92c4abef1c54ae855f586e657ce1ab8e1ea087410c25855f1a2a205d2af7d19110fd57b6abf86748e2b172c2728714934f0c4c18f832b134d57ae194946ea393172c37791c8abd3349c66680c51ab9579e3839230abcb0ca41898ab6abc741240ac522f89ca48baaf0c1272bbf01fc7d755dda0561012aedc6d50d861602aecc48b2495575e0538270abab13ccae9c4870aad48be25288131f52180c433922e9f8b3f1438855d18fc60e02ae7c4f3078a121c200502b873a40aa8bec3bb0b7e45f2ae0d20d2b811c5640f8714ab9b1f8c1bf55378b7e08729e7d53710cd1de6335848b279e1de42ab479f89d201b42e5879eab9717d4352509f81ea427aae4c71f1739571e37783130e2117e62c785f8ab8b165c850445190061142ae1c729282557063a886c10ca156fe020956aa69b15949a655bd8ad615f436e55bb83d20f2c2db8468ab7315cc2be87091c8556de2b585730bf1406e10b901b044153862b9839d0af20e7ca7055b5a942056aad9c56d0aea069c0d285f9043156c618b8b20a2db136c8b655af841e) (q (ReplayFast.packedGroup 6 0x61968d28756b0c74d94a2a52b19c8a1984412880321824ac4a7e58618a5e617e056983ab0bb0c4c1b09178b0b703c425358598a6a03bcaa7526d9022143c936585781de0c74c2b816f0f4a1f841c0585781960e04c2ad19f0271614e43887e9309d61462878174b09f0c741c0584d86820e02ae9c53709d6574ac25c0a90eda1fb41d358498a6603c40b858478bee60a2947c471251d611605e80d4b08714940c458418a7e149ac1fd5f120d160f603d8158a32b21241949194b07715842a858398a26134ac1bd69d01a960d61d08620a88f02b4a2353af83764ebac19c0ad01ad58560369614b06302dc066582f814e0332ae6d0f92b9960b627c871ab05713e490e582989f2101ac13c4590ced489e0919226a817167ca05582589a60fbc0ad58238356069c17d572d8b0a5cb2c10c6eb0eb5607e29e83a9086d60767ab8ecb30370a0475258198a624252b89d1ed0b225c4ac0bc07f1f59605609080ff21a5485690a854eb0270c948b64f899fc2185c7c450c9a192440a00cc0130032030ac08c49f0569603e10a8152b01b048c0c45611817a584204fc09f01853fb67f680aeb01704947ff5807b00e3712c04c23f1c7d58a62b29628b00f379411b8cf4b00b55e494456bb87da016c1e8520389a63ec4b5d502da476049c86980390dfa13dc7df932b2406144c8165803ac8a0df2c00d74728fe1d8a825c5fd0bf61bf482553f79c9a4fdc75857ff9e5239ec0f68ea4affb1a5cbe157fb8a823de2bfcc369056d5fde108910aa75f0a54735821900b24eba332c6652679450e27e86f9024606548a185130a2e1464269931b0c2a0622bd3c1952f4d5fd627e935ca07300a4a2f90391eed51ae12f946aafe7162c1228f12a557198405e92ab0ea95fc637e82fea23b138c88e57ef824e0bfabf6c3671e5d4d1629c9344adb714d41a496daafd7433491d803902255fa67978f43058e0b2473f940b1b655b9eb738880afcf082ca4c57e586be4a5abf1c36d0326048c9b5818f21e65f86261976aaedb5db40c757df82260562beec3512aa55f6e1b58f4299233244ace8ea6afb33cbc1c18eeca1571c7c8555159860e4562bebd1032fab566441257d38dd65cfa948c4e125215f469a3837caf9f1c7cbe6c52d09c65f2e852854ea24b0c4c89257c186264802913c19509ee5f04b9951b1832a13dc097870506de4ba4913973320ca147c2ac84d308ae46c2be4c32b2a615f1e37a83632ccd5f1603181e4af87420c397931aaf835dac0c557bf90621fa490057bdae6e2092bddc12500ee3eb2bdcc11d063204f2856c31121595ede375832b215d5b467aa8e7b04723b2a863c31d09c6431c1bd52bf8922192429d8751257e1484b6857b5899612fc0ac57b38c8a1602975c4df077a4baabd8c0b1016600829b1c39726c535467078df91aa2372412182350482385c6f4822f19ed35466a88cf70476091c6f488351c2d354602097b10396080c6ec93431f76354413f8de8af63159c2cd8e17047a091c6f4938d19ed5ebe37c8768af5b1064311852501495eae2c983b8af530f641d257a789ee157abd2c23304515e8e34f83eb0c015e861218822af3f049c27d95e6844b182c1124e039fce06e26a7ce031a9e0a346eb579d816a5e6e04a81889b6b003c00380849a07003c0038080921b0d04585486b921a21ac123823d1a0500c601880351b6903f606d80fc836f161c0db42ab85d60aaabccce1f1c460e0c7025797825e5ce4bcac52503214f7e18893dea24f139c893502b89f640ac0108077080156a603695a8af270db4179579180aa50cabc7c16303115e361b4812f26d6064c0b1976b2b5a130c80082ff2f1715c415a57898332450a95cc0f5257206d2bc3c23920613c3ebc382cb058a3c3abc3cda5057a3672bc2c0db01f55e0e1628e0c85835e0c1608d810586398a160c2cd05823672bc1ce7b1b620b1478b578199b60f6c7a5577f878e1012bbec011002e030abbdc5030b6e513433b867523c6159c8775779834a069c10b57778e5a08c29ebc4e127ad5dd6287873caee71e9441385508ac3515c06942ab8f6e1f24a2f856105555dc627085cb0a9641cc386576f8326048c37c90f2aedb13f4bb5c15b02ae015401c809aab1700ec0e6c59503994a06250849b02252d063a79280955b562c55685d116815da678286831e055d9e2be800d056a044c99982feaa7b13c4083953ca8170b8ca0557658b0616a41ee86850ba95d8e04e8230aec311d4b54575fa33603e440b87ab02dd5d3602a80831c6b001c0614cbb99765d3225ac4b509720f92096d3af1c6a04b40c8404b89da012abaec19913395bde0d296f729a15d6e23f925e8aa713842a9573790064304b9b575989d20cac388575786d20e3abaac4f10a7a410a9b9c36b0e0a13bc9b9575383a60a4aba8c6e31e4e1b72ba7c253045132eeba78d25048232eaba7c243048a3482ba6ce551a0a091c65d574ba0ba4d4aba4c373134e26caba3c61f04554a667cc80b725315d1606f810cae87443c059899cae83126c24f86e2ae7f0d94927573d86e25ccaa7bc47d29ed5cee23d94f6ae731c143b55737889e113425b92b0ae6b1c14118861f0ec5530633094c0ae67048c0ca818eae6300240038253045a15dc15a572f804a160cb96c3db07494cde99b90da97af2f645eb847d17e55cae37c932aae53) (ReplayFast.packedGroup 6 0x268e8ab98c913465234584962b1331268ec6489a2a3eb172c8fa49a395fa46b44d15157b192065c0ca8afd1347268c4cc8b09023a1bbc8ec8b030dae455c0778aecb19b1f8c90055cd823a57324d1c3110626268ac64d08d032a2664846819715fa0c44776908d032e13d4c64477f8efe2bdac64d1110541573603684e7062257340a0518986c6541c8c45887a1825cfa3bfcb0b0efe4884586565f8e52597ac2bc33930ad51061de846f0cb65104953486f80da172c23e911b10da21bc3019053310d4ca607785333025215e0f68ee68eff2c2c3bf885726526324c65c4f7222163263bf8998a6532664a468afd09ee14ec0ca98b30ab211acc658b0690af2c2c3bf885716123be60ca908c90af268c846885706e61b244ce4857934625bc57e88572652268432e8ef8adc311f4c6555d98cee3c2a3bfc77f16152c4e1968cd28eff2c4c57e8899032e42c427a93fd0efe28a45818b0915da14cc3759812a7fb0d3cbab4b1396262c1c1b98a2910ae4ff49948b08a7fb47fc57f806d06ca1bac19594c106fe2c043f195d921f22c0c0788138a65313d477ec6fd26512c4e58993fd1dfa2bf29fec19706d24ff277ec65d0cfa5f2477cc373025e1d4c1508b092a1a13d437e8f0b18f6134c637c4550ced2c4e32e867d025e1d4c29d8ef908d65434c648afd06ca5f2423e98b31626060c0bd84f3054231bc77e95e72dc1632e1b293f09df3197433e875331922bf41b298cb03060a847b398271df1632e1508e04b19314ec0cb855d318f609c71858c5800e073ac61c36b0e0a177c3b258c1832e42c296fc62525bd62fe1e28f0c9f473e8c0b758bd8d121c943939008aa0f4304401865b08ee541ac5dc07f1f1562e60918371031562de8a08758b16b0cacc4258b3a40a2bfac58c65d2551203e078880eb15f04446bd52598916157a577c53309ce4964c2d477f95de1dfa886c4e7221962b61b79570b15714e4bc458a9a89e4fca652c11d1949629e0d381a5043162962999176b147133437b92aeae97401cba558a183a60c3c746589f86224762c4ec6fd09a5626e180820d29394ef62a093bcb133121421d55a78a62569ac4ac127207a0c026efc6b31a1537066ef81fb1b8156d609395b4b1271bec2ec871ab1231bec37b86ab26d21aa2045c08b02755b7e08e96de994f329ca4f8dd8a25b381c8968e0eb11f15c438382b505fd4b4e01c92d2b11b0dacab8866716295c162f39704b1030dac18157c389de1c6ab96c06d077a02f423880d52396113ab69c11d0622620489345df8df213e42ef871aab4f13648a353778df25ebc9bb8764aaef1be4be192ccaad318540c8545fa956567428e931aa8a716d483e5219a1f24864a67477f8efe289a88ac4e327213f6e2718e25823a5b4a6f8c1e3295616e43b44def83c652ac381911e9bcf063c0c684d10a4a50226eac4892679370e2c886db0ae217fa577c0ef15dd35c6271806b08ea02f406a878b0f22200c415945299f712449254aef81e22bba679c06d2b4e449a321c53f0e52190a652c06d224e02f4ad3477f81ea03bc516476da1f64f7a0d0c6110d264a22039c233311d009e09b802700e5036e3b680db1ba503f699992cc81b718940d082df01b608f470f40db9bd21db46e1862501b608cc0d0859f05be072c0208cf281b7036c6f780fd07a61db46e18625046607ac6f2820f040632946ea802b009a517c0d042ab8b523f6a06dc76d1b8608cc2d080db194a537c6f240db9bd21db46e18049046616840e782b91fd207ac07e83d327ea0b6c6b88de7004e04dc06d8de504063754026877e81fb1db46e1823319f632946f28e2503d6080c6ea8de91be237bc2d08049039e0ae402485a10772128ca6682db1ae2379c013813701b603f415587949be337943b68dc31c4a08446f882031baa33ec652804d1bd207ac119802b07b64454a2fc2b927ea0b6c6b88de7026e036c3bfc07305561dfa88ac6250eda06846e14fdb8bae20fc715c7ef19f938963b68dc304663794312957719e6382e16f94869bc301342d481f7033d33f6015972c99f737943b68dc319ef08cc678c59f29bd32a60418c99801e02d23fac20b22291db611c8df4834308cca4393f50b3e4fcc9b781eb0046012401d8c99311a32a4bfb82030fea37cc6bc8e25312638acab48de1034202441cb85a9009a01cc3bf87b70eda517c06d82e71fb6382a3fac23f1ae237bc6f88de91baa0f6cb978137009a1e0e3fa878300e532660f5823319d233d467f8cfb19325fdc101858919fa33c467b83db009a04dc3c0c073312a1e02679d89119f233cc11e8cfeb12f370c6e8823d1b9559a6c4b82432cd1625e6f982351c3932a6654823f1949537e01d94de9bd7625c6e182411bd5625e11d82371b9562563f783a4b12738ac1ed8e24b12362446f9823b1c396246123823f1bd5623e16f93f2b11b380411f8de4b11701b4195847d0b960dfcc44c7e30ff643e4c43c4b5224d6216078913ab10706548585881a33e0ddac3fc4f90dfa4d729acd359033961f602e80c2b0f70d44a095879a5d2149496e5877a4f6134ac3ad02523d961ce37c8729263a1aec38d87510c224c52c38c3bd08e2113a93fc66124fd5ef6bde9338b0df515c9c0586d8dd64ac2c35c7d1233961a61899867ac8a0dfab29d65306fd4f6e26d93da98d331ac63482eb18c1))) (q (ReplayFast.packedGroup 6 0x45b243cc89f0e1615f42b589410db6227c8308907125a4ac44a488bf114e13a42758537116621e4c7e89169167241c4969061114e227c00d801506560c6448b8905032e22ca958c8bf114e1c2c1cd92ef122e0cac95889410682621449294cf324e56f2958c8bf114e4bbc48b832b32561ca48f1892523b22412830c907125a409e29c91aa9c87201c4449440920f227c385891d07360e7c2be857309c2409c483812303265134958891b09f6390cc92851902be22fc29795b712921c241b4818f02ae02dc074847527861534053882508725cdc2479060ab6f241c0c99930a89b064c091889f0dce1bac721940d12914ac648381930246247400d8015018622fc0c7852f06da4ac44a44907913e241c453891b289a0f0c482544d923a241c48d846d114e227c45f9107104a200cadb86eb289956de453891d120e246c23688bf220e2094401852f25625136adb8948a12f1bbc08e8818920f227c270891d114e513448390971249241e4a085790ad613b445f91032856209448290c131ee241cc0c8948a89b229ca269937124951362709097a89a425a830c65b1261409e44f891d122e65044539061113e138419596c90a9e20a440f839d2b8e5d6496289050dce04bc813892523b622fab64c52f117d418648d8917114e651c45390610b7e0cac1cd96c8b28f0cac2368e411052651640f870ea0c311b4720882921f2207c19592c520c156de48e801b002a030c05e95b72f2d650648e889f122e65044a488bf109220a440f84e10e1615f42b595c7120a647c91086dab28322fc3758849104a4304c84c66106ca1d6ac4bc3410e71606633092a89adb02f46b648798dd621e442848ab86ca6062338c6711155327eaf796ec913f327c44f892cad3b0d8c1a08909a282544244fc939321224e4ca08195321613d4c7c969d123a15e42b9867d312e19c44a4865b001a065400f810f08ee36fc484889f112a0d8ca8387df0f160df405e994382da034a484d7bd116e03c44845897b21613d4c7c86f9321e625c4a08905117e229c492811706224eecc265941a60224e2c84d3b912615ef61889188ad3b24e4b4e89172df7065c980569d993e24b29ddd3bb0fc5538eb9b96faa75b43acbb047f78b0a1fda96fc4f90809327e64f89389acf03a4b4e4c9f923a11d464f8d6712364b7c41490f9275a229c27184f907360e74c7c8905023a3f6c46e85f7080a019c09d80e9327a2494a26c0f1117d4eb648e8c9f1262359c48d847525be209427c93ad0d922494c8989490cb6541cbde835f016e048cc7c818f120a064c1b18916a75b11d496f882521824eb478a89053282196c37a8754a75b538cca052dfa672249436496a91281359e2a4891d08ea0f4c24a8931123a006c00a80c3289a359a939c0bd29ed327e48e92731236327c45f5273891e4eb264fc4750a92003400f801507a64b7c48b9273114e6424041819b00da043c49280f1193d49ce2978859104e428c3d2839b24e603a4c9e892501f223e4365894110a26506c898948a4e714bc92f89250d921b444a0927311f14b7e2978859104e428c3d2847507360e7cca088a7328603a492f89250d921b4429e894111f20d1c8d292df02dd650e297885910521fec26f8475328647342df92cd03264ccaca1c4fd00ce01bc0ac88dd09a24caaca0c47502666424492993f81e2497aa31c82701e2518ac84c39b001a007cc84993d8a7a3c9a9d8c311276164ee1a096ecacef0d9cb3b593986820c441b090c8ab6f1964c38517780d603527b9c8270f4a258e297917690eb0cb443a48b386d204bc061818e915756dc4b180f1116622ac7b949639b7636fc2e5865b12c54b7e96f873cb26f13b429f839b001a007cc9484b0b263006c00a9930b24b6494c9ac36d26d564ce32c9682b2630db40618de6b24b4344c92592f89f63c32c96c4b30ead3dce32d8f72b2570e6c006801f299e64a636b810cb24f0b847945925824656e2c91ce851a9208dc76b59218a7a5392c8fc49d073a13c4786591d891e1934c0f591ba7ea533abcbc36f2f2d448e39d90a322456466097819b031d645e1b79915a3c604bcbca589589f24d72a6cc00d003e642437c839b09de12c428b940890d7536443555b589fa1bf486695b53129644e09194f4b21f1be4c879896b2230dbc91c590fa4720604846590d864e0e02c85c39b001a007ca6799098da20432c83c6fd312d641627786fd1c85640e27080e9212d64062709096b1ff14dca7258fd832e156ac4bc4f51c85562e109958aacd359a4c4b58fb86da0e3a650c071194163e637e98f7825e390ac7ac51d09a518be303858b0c5e3f9c95958f38ac21532456c519115963c6a2b973ab1df197c5f558ed82ea033c96dc15f25b551be12f8e0a8c77191c31d48758a5e51bc25d8874b1d73cdc15d8f1ca6770d1c88180ef26755c562cf971482bb1acca108fdf0256007c0ae58e984a60b4ca9158e78496537ac72cee504fa3a32c71c109286d638626c85cb0e19637e0898e35800a38d2c6ec0551b6a030ac6dd0eb2d5145260849148b1b3581425992749a1f343c68f81ed1a09635e2f986a2b1ab0d7ca13567789c6509a184c3092ced634e78b82eb1e51566eacd91e8b1a315048b053a5823a4e92c67c77f1609632672283bd1011268e18892008eff1dfc58589a31451455e44490f92219) (q (ReplayFast.packedGroup 6 0x51637c833b0e5e147427e815d0ec257cc1598da7028a4b34a7a93e50b2243bc0d290e09b4f1cbc3b095f305661be439887290a2e4b342c8975107360b040d2998882bb3cf46d3872f0e62147427e8f1f05960afc7378f11034a167c159815d1e2a049c82e85809e7b13f437c872f0e621ca428e95a102960514cc78f111e3e53d4c7a8307057a39bc0d2940b27ea167c98a972b0dc6160479e8b5f330241747a0821f0cfe098c79f598b89461b7ac3ad34d06761ca41b983571e52662cc3a831d13a5662ec3a934d06761ca41b983571e520c1c39486df0e5e1ca428e851709e2662cad08b611e1a0dbc8b15875a69a0cec394837306ae0c7c79455f3ae423c54c3a50d9a69a1ca41b9835721b10f1ea9a888110fa414c40f92c682570dcc095934d06761ca4af9412b82560f1c382835f06e604bcb21998d05fe3e3c00f8741033566361af83c70e0a04bc397998d02560dcc39787290a2e665482184eb0335665639486deaae313ac8214493aae204bc29281910e0a1cc42498110b3270c746cf599186e6066a095c3c70e0a0d7c394872f0a2e663c095998b0dbd04ae397835f078e1c1409396430e521cc428e84fd1e2a04ac837905d0b021b34b89598f824e6636ad082feb31713c48215989a62a3ff2793c01f001a0e6c0868f26b2ff048c0ca818a878f0d841af872906e60d5c9a68a47078e26dc18e833b1e510f1e29a872f06761cc4292871d0246062c0ca8b5d10f6459c5ad8b6109e21be4c7a8903120a1b3439d858111020f1c875885916ad4e9e38e93a6b2db3ff42cf9750abeb01140e6534d86e657d4cbf8549269a066aabbd3252ae109c613893f916154d36398957706de149409781912ec61c14b2187292c060dcc1ab872f269a0c0c17f81db1f1e568400f85810b2e662c8af996d04126622cc5d7550dbd4d3638287290a3a0c0c02e81e520ba13f49a6598984e64fdc5855987837e194c139597faaee0dbc09787052bea65fc394960306e60d5c3978bc7032a275418e80ef05fe56846cf506d825e41b2cc1c729178d55deafa87292c06660c1af99872aee0c1c5e3819513aa0474b8f87e321f2449c7ca8ba8aaef65fc2a487292c0657d4cc1835f0ec2661c1b9819b22b614bc18387292e52250449e8bd12aee2f32cc3c72916c5661618e8f28b3071ca4b01837306ae2d8c1b08f42b303149428b85b51f4957d639496032be965fe3948a64b0eb1cbc398851d024e13f48f685df2aee4c549f29874b0231284c0852bd8906103c95e922ca6a304449a8597d8592218a701c58b1c0618c2411c58b1e32208acbdc74b251165e612d8834b2ef144c28e8750893b06a424f849d0c2e166c2c05975800e08c2cb9c23328fd1eee3ec87bab2e316dc0f2996f801e19e29b8c49f093a4dc29b4c49f093a4da2cb6c205294165aeb4785d4b2d303c44ea59678cfa0a8acb2c58703e216a42ea458f8b56163a9b3d1331645163e24f849d0b1e4d9acb1c69332c3184433a595f84125272caec03f250165563a59954ac4700dc24e84a10126588acadc49b094258b261fcc3f026e30aab12c4bf0a4d3bce77996251a2608f46905625848e08fc7584ef39a4a3ad411d8ef29dd35894774595982da451acabc33b215165562cb9740b2a715942b38672a14f13ec03f90a6b2a3172c23e8f6c88bb131c22e8526b29f0dfc8388758b29b363466081371d8540be380902e9dcf0f5c77349f98a5a13844fc92a8b29702dcb9d587d81261164c3e577b834e5dea8dec4e7237947de9d991f69dcf00d4773594989ae4972bdcc4e92f7164ee29a993a9bcf0db46f3585b89ba616ac00c705300163a69d990dcaf531624bd4490d867a2432bc3c58b2f0d547e250951e874f16341d3501584ae4052b7ad6f531d15e8626e9168ae630b34bd04665882a1992b7ac2d32e615476098951ca9c3538433854d384c2534aa4ac26d29294ece9d98670ab1b5bd4ac6567b89ca4bda0efd82303bd04fe273813ea27f136c89f559f800a567a9b0d3612d0557ee272967aa5f713a497d55f9abf657e2a8fc4cb2a3d651e26d9340ad671504b59564f89be593aa8ec0792a39504e29d9412874f00d41d3512b8eaa44acc38500783d2018480359418df616c496659318aca15c437d85e12f861b8a85fc48f217d61bec378858b2571f9cc93d0eb2789649619e9048a9d300dc9a149b5936a03c45224f8d848a08dc75a4ee78b1a508c0ce4e938b163dda072c2d701ca3f7a734c57b1f6138de73481f71c6d394e7188e2f0cfe38b21dac53d076938cea7484948d031a045af4ccb99963e347468ccb9996330c0fb8ee6999707d40f98cca90af38cc42b8e4b03ea394a719ce331d1a07ec749485783e2215ac7eccd303de39b2bacc54106b55b260e481c70ace4f420c6d2fd03194ace2c592b2831b0634adec1650451105e2d5861d03520db433c867b20b6001c00d8165017e1a5420b8188ab6f04bcad6544d8afa0ad29e1c3d307a148962b49224a1570d9485552b1867a0df2830c4cd30513f3627e81932615247629980ab01ee05c2483c52f2675227e0dd8fcc90f302b40694671913e1c2c48e800d0af2007c2b9890720c224b445f92b110f214ecc958925021e4f0c48b8197278e4f243388930a787227c8308907125a4ac44a486eb114e22fc43c992b124a03c429988b38656) (ReplayFast.packedGroup 6 0x1ff409c8b930a121e5cab8909716aa0dbc2494505825606d448b872f12261d7c5cb90830df204f44b28b25068e1ca41ab85df259a1c6c5c789c709de13d437180ef172604445ca859d1b5a36a41eb92ca836b1d7c4b2813d0a4a32840da8931125e4bbc5e1836d326a2744077985917961be4bd785df0eba2e945dd847b24bd06d628293b90a0a1be40da8ca1027a1cbc494892d21064b344e78c1916ba0db4bd790d527261b345dc4505836a04f44b28ca10bda4cec27492ef0a0a45c460c8b5c8a0b0db4282873f8cd61da426690f48a0b17b41a380ef26760c949778521175e14145d18c0516ba5ee49c9879917721e940b7991d02f1141628685090a0a13a40368471077a04e43cb8803212e1124c998b5c8bdb41b49a641b5827a259465081b50bda482c39f45ed994204f44b29859036a17b460c8b608bdb32849d28964836b06d44b28ca10e5e1be42778d63026603bca6c9053026613bcb37871b0016004c09985f30be2236c04385ed1231358e3668d62a0a7420c38d4d638e5e0db4bb788a72f5e228c86a473f8a4a64d44e941b59942259409e871d22ce358c39f81b517791cfe4b28ca1027a358c0da8ca1027a259429a836d18325ebc5ad866b222a2eb487c847520fd06d607783470a6a148438e8517036a1cfc9654d638e3a459c1a385350a42145c6b180f909ae451c92f873f902e204423587ab10fa05bc39f80a70c4a10f26b1c72f177a24944909099139932862928ca1326a26a2650cd630ebe2cbc4b2852520a62cac67d8b2d22062094414880306da328426184c509da1da40c88b270cb219ac05b98711651414e6b187293315358e9778b2d0ebe2cbc37c88f50e5e23e484192cd135225946b18b2b01e20db4bd7866b165211d492f4d638df223d439788f921065f0a3afc12b20a61be43af8b2511ea23e41b697af0eba1d7c0958b2525de2cb44b290532ede26a4ca48b2a8ebf4bdc3af909f1ac64bbc494509fa5de24b26b1c75f25ee358c829976f139e0db4bd7813d12ca0d1c37c871d0bbe1d745d18bb909ce427a6b1d2ef0ebf4bdc09e8965068e414c095872f0e621ca429285210a3a145c1ab8913122e2e547df84f52356271c9b9876106de06040c1875f16aa4e4c5c986cd0b020f2c5c8865f017a358a9b9c12b20a6245c4898740a5ef259409e871d068e48a629a873b324e2202829c13d12ca14d4095871d24522e6459283470e76220443e9053102a207c8cd8b9325ee459c5ca52f7964a2e6439787290a2e13acab880e925ee065496389c6a5ef145c2ad52298a4a64d49148b31027a4bbc59684e112ca26a4881882710523ea440f87fb23ba2cac65084ed164e11e497b4ca196621cbc394851720864e3cad08ca1163948a609e89650a4a64d491483470a6a1c7499d873b110221f4829881f269a03bc963534da5de273a99dd2ef178948a629a906d24164cec4e9520b8e3a459a7c7c71d0e7525964b28f8f20da25d286cc52d0dde0c3423f93d8a133420ca73506d8a4a64d2803c4e12c4e4d024b2cf8f200e04f42968965146a41b4523939314ba13bc45f88bb0df21cbc39885df0e36296498a9083142a298423c9098a0db22fc45d8965146a630c9b98a5914ba11ec965496592ca3e3c803d2ef14bd3e9626e909e9f1f04ac52b4f1181ea29b24b2c12b14ae259451a4ca186d641b24b2c13d14c60c944b2852d0e5e1ca438e85172c164214aa793bf10520cdc0748a47103e410c1b584ed14b248a48f08a15270a298260cd6830cd630161b587050a4a04bc90581912efa3e3a4b2ca3514c659ac52e45ed86423282267c4c51e2104f63948a650a4a04f4c9a84ce827b04ac3948b9b0bda4bbc09590d9027a660c3948b9b220620a487c91152d062d8a2f6c72913a904f6394813d0bda27523aec5250a2e13bc38d85ab1f4917b63b084cf0a4a4daa267c12b0e522e6a09ec729027a2f1c09592ef173504f609590d9180a04f43948bb5017a259209ec7610a4a04f408b8190827b1d743b0872f0e5214942908941127a4d5c0c884e301de1314267846508d6441c41490f9027a0c941908bd10bda2b32602c0b70e5e1ca428b89650cd6116460291071062250449e879326ae21e40698b0b014e401a602c47f1799259632c872f0e52148428b8671269a11ac23d847508fe30646028965275643529a6c67109c603bc3949107104a20a449e8b9b176a200c87c9871089e44545d484b916c6630c09e832517a143663948b32a00f194c9164f41b1e2115a79fc0090109115e297885882571ca4095845716653cf62978e6fb2560df222bc12b2c0e115c73785351e4e1c74b81837c9e4f0d8458e44579e4e115c0958b309e4f1494974812b2c0e1c747938195210a2cb2793c52525d20dcc0cd836f08ae1ca43978517092655c436f4e6f825628d222bcf2706be5ebc79e87050e62149428e851725d204bc0c8999109ea155c26984571cdd3cf6292851d09fa5c8478a81271e1a0644bd785df0c293c9e09596070e520dcc1ab836f1e8539be2da8615226219d20aec28d1d49051682e900682571ca41b98357269a04ac397814505660dbc19d8f42828b1ca41b98357269a04ac86c9875028a0cec0ae8e6e9e23164438d4e6f9e2e3ca46d3c2bf1b61057637c872f0e62147428b81112cde13bc79386cd0b021c6c9f2818126ed))))) (q (q (q (ReplayFast.packedGroup 6 0x273acd0c34f333e064c3648351066e6684cd2999105960afc6868e63333a3f7acd2c52f02de1e94413910328aa274acd0c0ad3341668e1929990b343667c1c48351032626643648b09064a3bb2ccfd99f334203e40c989ccb3430d3ccd081930221667e1c4834f026603bcccf59a18712366a801c389069e400c50a8aab032626240779991064a2b2c364999f8222366a801c1931bb20d3c4d48a35071266441968b310d9204448018b2a9bb30e241a88dd89db74f942ff4e49815a2aa26becd7d1c9236441628eda9c930b2c15e8d8e9afb392c7248d7cb33b005c00480b49bb351c4776903d1bb1666e75b82371a4d3e2663d8f88b3333c24ccbc2451a4d66560568d269d673bec11c8eb2a8cf001ca33599187123bb2c63c14b00720432729d8111ca517662ec907c835f06bc1908e6cb05b58741a79420aff30e2472c57ab8b3e4dbab0ec34f146a0e241a89470a217081c88554d78076071a94ed4d71d5d394e07285269c2b010cbd54dd99b3651c416588371cb1373e2b2929c9b8338bc653c3891e112b96377977095bf061c1c54adda32258e24c6d8df069a0e3a46dc6f93059105e20b8dc11bb1105e20b8e1503da373a20bc1f103ea37220d8c06b062a329a0c3c8db069a0e3c1b688db069a0e3c1b481b105320a5420b8ae5157a061c2fec5390ab9105e14c8295159238640d888db069a0e3c14c82950cba38c4ca99017082e42c42ae92630a761b6a20bc417156506c614c829503622b9455e8ae308fe38a40c3ce1911b60d341c78299052a105c71881871bc6529c41d8d53050e37d20c3ce3118b20a341408d531bea061c12897631ca6159c2b785fd0bf61c5c1f54417a02e52acc138de31aa60bac13f8e0d1bea5fe400b86788363236c1a6838f05720a6414a8233131a2d7cc63865d1aa638c405d94ab1bc609fc6fa824b049e105c6e98d011c5a00b4b0e81b0931b236c1a6838f05320a5456e8e191592197471890172956378c1758e0d2ff2342c00880090252058c6bd8085031232ac0a99827026e263423e8e2895bb0a5414c8add0cba2b2256ec8db069a0e3c14a82991c321bd41af8e310eb6405ca55888d1bc643ac1758e0d2ff2342c09481630312609c714999115be2c8ca1b8adcb3230a5423f8ac69ef711fc9bf8f7c907314b4964868909761bd437986f10c52189c7bd88390661158623f85611ef9663e16e9436b3071c14097830330f24c940c7468d88fe1a32896c055018605949b58d029c134174a504ddb8502376a703c47f11c135de1618d77331e00241584d779bbe0b0a46dc8db07060a5455588dd8586237481e998291bb2374161c2c31aee3824cc882c72816371a6bbc2bd05760afc6e5940b1aed0b0e7078e07225a0b0ca058d74b323381c70482c91ae5506e29285192835663eab59982b31b14f40b280b1082661d429386550c82560a7cfc0bf1f3d405e2b89016b3131c7c32e92a70a6a53b2cc1d9831c1e372c1658d76b307660c6e482cd1ae9660e16382c91add660644087a902dd58ae270934091bb3f7c004917091b70a541c7825f330265b45558ab3071e509415889dd324e2b2c46e88db2fc658ac4c45981852a388cc6f992732db5094097818f2b6e623c800592b82564162c63cb5f156e2af423f865d318e38a2c93cab306ce2b3ac78d36b0a3246aac6fc6f902561d92b57c1252d5d6366377952ab19b19542a096b8a4ff02f493f58c3909618c2bb6c19302465db491f589186ce4a42c3ac53d269157aebbe98dea0c343142f89060a3af02b48eb5305909220ac8c8852f065257acb1c930522f15f0e37584e127b21ade28086b6adff14b4b7f5477a8ee054a92ac52f324a4ac4c30815f24a9182639186090e795dcea1b80e924e1495605b9254ae0703541be80b706be3ecaaf9c12322bd510e0918158a51b13d4a4950e7a51a338a75ac53528860d048734d259caa3ad411b8d24aae30df43ef87e729eb430487598d8a9b30d948a09276a94b5d2c18054358b9611f434547f18b12427c3f88632a75734ac73182371d794e4e598833914c54dce5e28b2317794d3618996010e253e361c182f29ca30e141794d239a463e347284fd193223f44193830f13814cee18d8376a5ef13247d890f6a5cb0a6cc48871aa4e314d493852d18916498a965c1950246434a95cc31127be43e4c6652a389ce1fec87c92e507c1482e02a8459213145c616d956aa22b19fca52509f8b1200bc1d25099813a030a4c8d09913163f444c85099a1322ad418c8ad6a1330c447e88ab8a107166c13194df084e098c7f98fe90422101a83fc58703fa3dda836c97f0cbe25ea62ec23704763172829c541087939f67198425083658926f9c0db19fe37cc11b8dd09b5b14f48b04da98a76544a6b1c4ef09a5328629e922c940b165410885fc93fb14bcbb9816e87f327f41fc84d709ba281260cc5210a2e39f2602ce05070a3bda4eed7d91cfe0af478d496584fa3a92498c72f0e624354a1a47fda6860014a19475f800a4b422f6ce6d057e398a284d40b32d914160ed8302892703e407789dc836b001c951413dab420c02095c13d12ca04ac38e875f036a2e5c59285051732459c5ca98cb036a04ac3af8b970e3a25945928505173204f48b38b950ef22e442a2851722622e3c1de84e5068e14d43978729138e03bc192806d2572) (q (ReplayFast.packedGroup 6 0x249449086fd060620e45e097af2f861d9297ac73121bd475e23d91d69073138cb02882b232220c43c988250dfa0da40978839016e4bd45dd847f220253dc9838f7b0b7e2e845d680672dad4bd686299b317422c0c23d806d306520e62719605104e1e9441290c110061c2c15c83730a5e06440af8523288e2c0ccd98bbb0cba4b2441c847f096e4dec5d6483989c65814415919110521fec41290c10e3e248c48f8f9925ea2e8423d806d07ca173c41c59b3869a554acd6c66108e65cdac9cc633177e27344838b2aa3f70c848fd57c38e6216dc86f4633939a4e94c9c914d17820da43658bbd069e440c415919110621e4c41387a5104a4304491891f0e6a14bccd68bbb0cba4a9c28787270e4a11fc88086890b8e17043b8884b0c665f0c0569833026e05c2cd6c5410c925f749c28b032c3a2b141969698b27314bc0888b2b01de64e4aa78bbcb3370cdc124817302be4342c9cc0ef06d24e846d2824906420e346d88ac5052a0d0c58153a5b3364e944e699ad177e2d6c52e9939172566c637c876ab35b27345df8a5d16b6440c41490f9103e209c85187a50a5a138c90d8bc106da66b4cd88bbb33662ef48f386ad0b7e019c73599a7160566ce37c92930eca2c0c38e96dab3630db44928921053648d45de99af86323bb2cd6cb5b1fb62b12cd5cd3f3353340c8d4553f8dde0c64a9f59a7a88e668e28796daab33566443b4cb986c6138c1bd8cb92159666e9d28b5b14ba2734a15950ab32f5f54b5f588988fe4cda9d2cb5b14ba27349d28b2ab0972484c748bc0aa171b2c5de53a1825e0da4bf890d102c64ff47ef5347815a0d0c0ba52a3a7421c6a65cc501268d17260568d1e823744ccb5f4119a46a637a076c34107021f943c887e321f201b465c91270272035c95185c90232046c076984aa5cb17cc9725359815a34fa90bc19509ee4cfc44280392a1544ae330912aa17342e41889216911f4aa4195888f0fd26132830c48f20c132e6036988930991df60f88cb88a0f0d34a0b445da5e2141c3be415589ee06540918154813f14e48b0405f80be131c293845d013d0e9e9ac83a6b18b22ec49e83411225611ea678429249559c6b038b24839b01040e656038676580ab03d60716653c46b3889aa8927124c7888976b083336c73d81fd1ea560b669f8f55047e3b2ac04cec304fe3582bfcd3f710ad48562719214afcb0bdc2f64da7a7ee2aa26cecd9d0576369a6cecf1705923672bcec4c1098616f2b63cef72d8e349a9fbce5927ee52bc77681ed1d29549e72c93f7999a07e477653e39dee4f8c72c4e55873a0e7c23186709c7f4fdca938e55047a38faa93d3f70486549ab2ac097045e3edc3a853d1a7a2072a513c34f0e8e289ab0ec8352e8e1d42ac8c6a70b561aaa76ec00b003a043caa04d8f9dba363c6c84eddab22363e6c782c9057e3b726c7cd930576363aa0fc5211d2e4832a03c49b30814a76005801d0225476627e989320f9051e0a79281028d442e00880050225243ec11890e9c974a747254dd989e23762700c0db1c013716a5e8cf59b8a595467a503f806e53a4bce500f84524bf4602c0a103111e8e12483908e8f0d3c1248747165a5e4c59a88f911ea28d419b87a31352403c598976d07063012807c52f066e5154412882721821e948248e5182be143cbf2936a8f470d3c51a82490e8e2cb429783370f462cc4a2a882710521e94824815f21a21f0e9c78b1c8f470d3c0998249146a1b24595874f8222501a3a3ca35291a226427581111352501c595424983261d3c12482e7305a0d441a78373066e267472885470dea1d1c3e1811d1656125c07884dd032e2cb4056816f0f461e9c3d2881921f2209c1dd97b90276443471293391662019c5938aab08d6611a7c4c03b27e51f0e3a3834f13511d1e12482e7305a1d3c1a7835107121d1c1b9899d02223e244e680f9015a1f0a7c4c30b01de3692728c34f0e9e0924173982d1ca22cd44eb8bc1061647623a7c24905ce60b41a8834f0e8e4914728991b1bb213c4276874f166a275c5e48bab0616047429793ec8e9f0d3c1a887471bb213b427884d5248a646c364824905ce60b419b874f1f12273c07793910f321e940bc816e9f1314bc7c489d3174e0c2c801c11d27d93e2629786f5061a507a3a7cdd909da13c4922991b0d9226a45938b2d16620474297874f27d9376629f98a8849337641244d97832625d2675cceb047e365a787c22b0452159cc6247c3af5633aa124c351069e2bb458e8747035a0e241c28351069e0cdc6898b31146a09240cb8b2c849314bca2a882710621e943e18793032626a40568eff1dda05bc124813705060332689cd13221620dc17d4d138dfa1c6c41b84c52fe11d1e1a8834f2c3a1d1c576474f8632064c4d447478e8e0e141c48efe8e8f400c1c4874f04420e24689874718f60d447878d248e9f0e2468987471ca21d3c75b82851e153c3e80791a89a4b666c72c474f8c221a3c81f47479a261d1c3a7838906a23e22689c3891e120e2478799972ff134166928d05048a6022682cd050472344a787cf0f334566961b38b1cb3470e2472c8eb704723702759ceb31c9d3c3e1a894bc9b0303c44d445ed9e1e17b46c0599f8dfa0c0ab0ec389332258741658e58ac3b667cb0e8389207a366acd0c0ad02dd667eccf8193032e1b24cd08bc53346) (ReplayFast.packedGroup 6 0xe44278084aaa317cc0dd9574824b04940ad540f86a2561a9fec19306d24ff41c8829b32d9308678a976c98273084330865d18253086a078c20a7170a64c95834d2aa143fe86090fe9c4b38949c596deb3770a3c34452438bea0a6c92159b98dee1b8acdbd343264d56d624293bd0b3a507aac8c29b087666a420146a7ab221a9c70a840f2b692c0ecc985392f12664c58199b5832e4f22581c9cd33262eeccda9301240a2ef45d084e90b962c0c932846b090601b45d68e2d239a597c3fd8e4317812c0ecc98bbb336a4c044e68a5d336e2d6c58186deb36f48145d0930126ea2ef2581cbbf240a2e845dd9301177a172c27492ef06d22f0438f86eb0cba4aa444388892146207cb6d871316060cb41a68adeb36b065ccc9c2d9177164e681f80ad1a016456a5e8d3eb1770da41c554ff86d20e3270ac6ab086e385421e4931926253faaf7d6db2bde532290bc3693046485ac4dcef7070e3d0ac40d47f2e8e4c6a8a8c5352db64544a23587b8b9661e61de9610a7e311f49f8584b9e523f7c6ce57c3824e48ec37e90cd259a40f4c4d411b89c2046a839c12720e55c16b8292e8a0e71b2c9d9854109fa5c8437e91d931264cac3968411217a394c180907300220792711c3711c455c4e29793c4ad1702b4b0f54a5ae265292b29c3532ce956f635395912b6b104433d552981d251daa85d1ed0be613f4c4995b4a8331bacb455305865a3ca279ec36f1262478a603c29929d52d262a083510caa558a319d67506a61b0c36a8729276619242a091f721aa132489b84112e2e56f429342d985b2297220bc12b26350b66491891f0a5e18cc20b8b9316922eec23f8551104a209c418882b2182428c3f49191180e2d6c6ff8bc106de0b645de8f3d177e438e1a090099f1e478a79ec52f0aa220c43f490a7165641bc41591910e525ce49828659158a0b7434595e10b962e8216cc41717262d245dd847f180e2d6c1b7852f0aa220ac8c888310f26048c492892109fa41bc91c8bbf06823cf4b948e5105b2393405b903d306d39361b787051ff2048c0c88fb30a3e01ec08293191e190b665dd8123158a0a8c80480d5306e07e416a82d91c99402605b80bd051e06445d6868b0a324a642e78ba09ca30dbc83784fd02463f7c81e8f87016e60da6ffc3650cba493c85592b10eb21a2c34486f10de61c9c2c19008980f14bc2a888310fd20d848ac985d06fa2cac5de83410d962efa5a4c4171726048c492892116922ef4424882710621e943f4879330ba2d6c6038bc124420dbc5df8341232a429c5628b2b20de0abc6ff8e5124aa0354581806703760a5c11090b58bd254a486a97389ca311ec23a8ba12d022eb26ffc0b7017a5b145d64c07909220948608123124a24841b286eb24ee6424c109297177e2eb432c871d0a8212149c492692c1213040bd976a9693105c5c9892512422d2437e8c071782612c1b789b92e2641ba603c365180e62045df4c078d964314595932b17422b1423d831b2ca52d2627e8417172624944908b5b180e63a4b9589b9158a517c1ab8b492169301e5c98b5b06c214bc1b88c15158a17cc6ff8bbf0682301a6ffc6cb16560c1c7974417924a24842978193082e2eec6ff8bbd09c211fc2a68825105220ac860881f232239445ad97231742172c8248bc121c661e2824c5cb2201394627081930246249449090db23d22f04562836d326a605c0c7852517425dac2e584c321c61daa6ffc925124214bcbb6976f06d22f04c448b5a882f064c09189251242105c72883692e464344832818f17425dac261830300ba030c0c9812306d2063c868976b09860c0c29184851d2e400423d829b1bfd39465de892512422d6c72897e31781394627083671ca2486c5df4e518a5e1504a2a8825104e43043d28e51252e1c7485e987b066e412458144178326048c49289212eda4224bb78fcd06d22f045ad9419177e486c26f8ba10be262ec562949f2816105aa0cd0891f9a00e4385892512421504a8591d902264a04396841128315ece31c97b2842f01ec10b50a786720c7c1c0507389fa624c99597c2982f41ccae34c0984723c22603c36106fa1f7c3f390c121d65c242a8846b08ea301c98b8c08982b0d840e9830f322a5ba2604cc09214e305a603cc07214e3052c8ac7df0fce1f3c875919d0a9d62061a09570afbf0cf48ca57c383ca528400297de96930ce41a08b48ab9711fcb1c53cd88d219c29d2c48f2b9518ce3198a5ca2ab02246694633a74a27343198b9322aa2ef4195884910621fa49e6984d177d4f365de8b93065645e41b292211781455631989cd274a5f0c09784e317264f345df960510621e4c3f488270f4a0d0449289210a5e1524be78bc106de48d45dd984d033611fc974818f02be02dc8aa8172af8727343198b93279a2efc1a0811116560d5c0779992a79b4f343658b2aa79b2e4c18e833921920d7c91c883986ca2f02319c9cd274a18cc097993910722f0438293cd31015b5e8e184bb2d154f3688188310f26209440196d7177611fcbe180b71ef6158443c806b014e2c0c562834d052a4f32be1c36932295c1629291e2adaf1c141b4812f124a24843b48765311a19643358525175a064405e9871264a2e8414d9307891e5c1241ccbbf1072440c41290c1177a4aa494886590cc20a3c5d696851e822e8241cc369025e))) (q (ReplayFast.packedGroup 6 0x4c6a0eac1d525722cba0eac4d70a661b2ccef84fd0df2153c41887e906fa0d7c1b08b5f03aa0efa096c05309ae14cc2a7882b2322217427e812d08fe0f5498e86590d1616fc98f43d588fe135c299854f10621e4c7288f26825b2174c8980530a6613f437c83730d9611fc09683d5068263145b1836f077e393405b983b02da218a1eac85d00a6135c299854f104e428c096847f0d9620ac8c884fd0df20dccb948e6f06be0f5415187d7077f048c1df47d78df22d8c55988fb0cb252ac34585bf03ea215c16f8e8e87ab217402985331cde0d7cb94812d0d960ae4c89813303d6075419987d70fde11fc26b85330a9e209c85186f916c60f5447dcf8f0ed50f5648184d70a66153c4159191104e428c7d4882510061964344868b0c521b3c35f88630c421cec9ab80f7074a0f54285844916b104b623f812309ae14cc2a788310f2620a427e86f9092e04b4178c86305df03a40b694c722bd04b617385432e5239bc17482f105de0bb41af84bd077663d426984a1093e147c15b812d18c50efe1df830280a72f0c42e805302561be409188fb06de5ce4837830324722d2ca48903d2be52d2e1b9835716962cb407c8aafa07a364a47dcb5d0df2048c55799cd028a1be491c837306aa4c74c8984fd0e361aec3a688fb0546099410a97f52be65334c6648fb9c0a3bb463d817d060e19b47d888fb26292abe37c837316960d5c0a2c4fd191a0514752942131a527fe1758df68cdb0c3c1838aae80a7014c42e45159fce5e1a029c05302461b2c27e86f906de678c18181d5077f0efc96e97970a3a417480043bf86de048c2db932503ca0644031851f1e19075637c812306de0c0cb90991303b6075497a92dc83ab5c8427e991306de41bc15786f902460c0c36782d7207a4d5c8af95e12e960824636405396ba13f41b9805305462b1c4ff830f18d65672029c66d0d96678c09186f90a66128c4958927178e0d84ce387e10fce1fa485192710e721cec07480eb01ee189431486270a1e1c74390915f21a6577cb0f876b00ce5c2c0c18ba3014e02a421d96b909b211f402984950a2a49442e18e5e80a7047c0ea80bb00d20efc029553780ce457a336c6cb32262f1c1b9866d054652ac4ffd8a1158d19b632c86cb33c624a41b099c70fbe1f843f287c50f4a428c3c8919113fe2c140dd8293175e19b433790de852702f423b829301aa1a2c0e880672a6d678e1a08bc6b3c30ce459759df86822f32793c4d70a66153c41887e933b60df495c8f26b3bb0dcc1ab8e1f33b70dcc19c9670b3b3147c0c459d18a320622ce6c33906822cb43658bc6a57303e4431485db39a4ae442e89d0aca30ce44d4485da572217491c908d321e060c98e86bb0d8e1b2c2518111114626a49ab80f9139602f46a6485da57263e4ce2885d06be0df43f2919109ea67242df94931f2a272cafc965090bb13d437c87690eca196428b855708d667242df868b10ba1fa4ce859c989ea4c7aa9dc5bf2a754ae695c98f989ea1be4097836f31f2590c3a052b9a57248e41af99d906721b2cc4f8b1ca57303c426e99c906824ae45b159c9b3920d7ccecc37d33af1f84ceacfa92f41672607884dd339224144818740b39b67541b9819b2e0a67344e759d586e6066cb8280f1094635ec08899cb8d966754ca499ca9d9302f476459d586822f1c9d88b62b3a72e7c5e18b9f17462e7c2378baeb39f15dc33a59cd89ae14cc2a788310fd26734ce799d1b38e26dace7c33913aa1b2c4d459cd936e0d04ce359cb96ba03c426e99c9a7be43e43f199c786c20df2ce2c34113a9670e4c485cf13914ec608e93b096970ce41a08b4ab34746ac28c997eaf6f4d54956c0c1004145e632385e90d552eb695887df0fc243043d292970a1e14040ba4923977a273448f892322f22eb4956922116b650ac5dc52ad8656390c1c087e721d621245dc4bada2f21de4956922123fe2eb45ad97b717414ab68bc877906562efc5d6984d017a1f943c892ad174249ae036847101a945e64e6832b107249ac8bc8bb8a4d7668c8ff8ba110720cac24892bf22220cdc26083770fbe1f8c86090f9224e12ec5e094c1304249ac5d659a390722efc721832b06f61f7c860927717815ede05e94458a8a13a4a028471077a1e5c4019445212d4e761b195cc878f14d407783c6a533197c903c0bd30e1247e48f9027332546760ca9344a2fb074c8ce91e89c870d045df491f977627345de891f1246307e37784e906222b161b08fc4923f27345de8923123e2d6c91097c91781249633b8dbe923f2ef44e68bbf1246247c49249ff8a6a668cc92444d8cbe11dc05e8689089a034c3129206924b2d6c1a0832b07021f8c40f84e92b8d248e5818b92923f0b645de8b03123e2e4c49189ff2f92307a491cb03123e2e4c1a0871f124627ec1b297b692475f244e6492188fa390c3fd927c81db11f4076491f9606247c49189cd17262ef45dd8bbf17722f0419583410a721c141c087df0fc61f94401881f21f21e448c899c3158a04bcab4892101da2e842799299175a197c05e844f0d1645f406a4921924a248423e847717422eb427996851f32487433680bf0942127c9ce59c38b9a470c25d952aa4fb13a4036927cb383181c4115569ae0a0dbc0978705091a15548f198ad0a4a55a4c7a52ed896e4bb2cdfc70105fd66f62e691a6909f) (q (ReplayFast.packedGroup 6 0x1d6425d850f22d2204c40b91910fd21dec3d58dff0276032cc244d8181f236027c5d1791f1546eecec980a9f174dcc02983410a660dccb458123032a3e2cb908f15219a48ec91380e900ce0d7c1be87e10fca1e943c8817302be062429c80b70aba11ac06a4f8b832a048c1b8973d32fe02dc28c815f0aba11ac7c590d300ce03a406a91bb02e55a2e1a0887313ad594e86e92b7887610f41d592b6a57b14e495e5641982a5a2c3bf44a989520b92a16c48324d15056269905d2f8921ce2998872a7bf3054cd0877ea4db02b4cc096da90e721cc93697a0a6e7014c9b993df285a2f34a168bc71646209441590c123222f5423f9414a85b14cc1a0942d2ae61cec44090eb16462f0ca16c34109fa47b42df81270a6650b45918863106220ac0748793232211fc737868b051e60da9efd37300a659045e68053178e2f545b18b2310621e4c4138fa909ae14cc1b18e6f08fe218c07493deac8359045af8bc3164620948609511179d5906a168b23104a43048558b23294b20c43f48341338e2d92a16d17917915056b9f91010dce16fc96653df8a6657cc033995901ad4dce9b9805326a645e45e193b19646209c428d0a310a14d4e9a989d6936b03e44da5381861e27429b9c9d532922f1a9a9d94917914096812871aa5d30d94187964106f947be8f79146a47b076c10c50bb867242ea8bcc71f06820c3a85dc3072f8d0cce26b83329b2719741b2871f316d0cce1b297d0861f19741b298b680a7364c19991ad0946014c18786de86670ccc07c886322f13e3e1db8436923b0d84737433380a62cc4187cd93061e46c48bc8b231056464441887930fd2209c7d487a5104a200c26b8333061e1b0c2a08d93024e1c14a9091f700a614cc5e5847f24aa2c2432a83530daa497c25280e907422f2c49c81270e0a54846f4836f315a16dc17f865926ae0b6c3458bb3247a09cc2df844d2e4a50b424a433380a6364c187919f024e1c14a9082e7057214cc2518bc526e624e45e8882710621e9485187e90f263e3c1b78de920de0ab49a9891d02ea05cc05480e901d60ccc5d9840f21ea1214b6290f125d10cce1c08937126604cc23a80bd01aa60dc27d8ba7270201a485d8332a6a714cc97ac50f0e754ba605f8e970982008472f90009f1f0c3c251805326e6209c8518bd1178a467c3828533179639bc1af8f8f0ec94a76a3f82d31a09472e19b941d18290c3e1878d93235a472a8f9c3532839472e029919f1b260c3c029819523964f245e551cb80a6364c1878f61032a0df43ef880309ee1b9629c9205268a15645d38bb308d60ef405e86e4a33f0d045e850dd8ca6505260ac33d06821dfa187d179061e4374b2980531ec21ca426b85332fa22d845e58c1508fe2b2c0dd83530a66150443180e902da545cc1d84a102c602f48b08bb2a1bb43740298bd0a2f3014c5e2430f80a62f147b0830f09ae14ccbe845e98aca17a4aba50dd80a63d841a084a306fa1f9c87593729ec30d845b04e5f820a60f26c9c05313a6397c6c98e798256478a6c9ce5f1cf2364c3bc805306de04bc8f198ad0a2e149432c9131032202dc793cba7176661c48e5926a9d1f01b42388ce29cf3397c029922117a2397c6c9812f06de03c40298e7923c662b428b8525032237a4bbd95d508b22f2c5d3847d1b7139e672f8d93025e0dbc38284a3209e37a48f198ad0a2e149439885b7032219d4aea845905fe4a9415682d52c5a3d841a08d3f0196336a72fc05313a6014cc4f8b609ca3120c9164e17852e45e26c9c05313a6014c25183f906e614cc0788d9324422f142a788270f4a2f441a0817302be066c9744d9380a6364c5b04e0f83365c126fbc20b1bd31c141b78e789b274ec45e24c058ed21d9c268979486bb05bc07889d2861f0cf4584405380a60d74187485d8cf250bc60243d1817a5d4a0e6c273039a09da1aec85d02564c6c331866b0df2128c1ae90c5259a19c427e81272e4247649b894a486bb1be4862837302564c6c33386630cd65cac27e812306ba004c005929d010a05621aed2cd0d2e1a3c2f290c50ce213f48ec937106ba0d5c26988fb32de0f42090c01102424d4a47dc2732b7e09da1aec35d039223ec6d3905f197523ee1398e3f1b4d2276b908f151371217625184fd31261be4862972b322626e4009800b10ba0f443358769010a4c2c44bc1832711217609186f9218a4b3427e84d331ea144c28d931b0d1e1a5c34a8e14861f014c9dc8053061e0dcc0cd970506e6066c47d885c8fdf066c70c430f86e6066cb8299cb061e1b2cce2430f80a60dcc0cd9705339619f43658d93114e37a43f7889d061e225a6f4c2b906e6383c1ac82df05c208cc6e48d751bf209341338de91c2e182c4114d9380a60dcc0cd97050d9617cc70f8359052e55443338b4b8c9a1a8a47dc4a30e9d217642e812b263619ac33898df06be23ec45190dc91f70dcc1ab88fb1696318e95c89a8969726bc18389be91f7128c0888d9f01f2432c4d7485d82564c6c33586710672676c47a90dc82331be4097836f2c8662b408c866b0ce11fbe37c90c513d248d41af87ef219621744db832715652176188830f13111fbe5ae89cf01e22b1c9ef919f23e5014e42e812d00a51f5e1f5974a83ab15c4ce7412d89fa1be409191432f4e46ac28984d307d643f2029c85d00a604b40ea43d5a1de) (ReplayFast.packedGroup 6 0x2eea796c31121b641c49004f1bacca42bc1bd84bb09664682760c0ef2175388e5e7865f176d37fe19c8b2a926f1b3449b4d6784fe3b2a667c27f1d4924ee0298bb8926f04ac98d86bd12524352499cb1d03a62aaa3fbc66d24e22f52233c6130cad0ede32492bf222213047ca84910a72047e9de840f1f7a48b495e83b71c2a09949a1405388ce24cc8d6811f0fee0d9402993bb13a5014e08f8053166124ce029811f33150d766b380cc80a7014c233835d09ee065483c8ec080a70d743fb834106ca119c27b8053032a24cc84080e9127524ce0ca83731c45122e860927486bb047c4e9835d0e6a1fdc233811f01e20d942458353199e2b2c0dd893712662f2a49bc64b28260a5cab04933823e1fdc49989371bfd333e193806b30aa462a0b5c15f02d660c40c8448b8efe4f7c8e992b086bb047c4e9811f233e3b04667811f0fee0d9438f846706fa62dc3f0866106ba122c5d94ccf823e467c6674ec1823e2f42701c40f013e19542419053098e02cc05892ad08c90d7608f85330f4a3ea4851835d30b65bb405383a10c4a10ea667c11f179603c497487f6982b1954728440b881610da233cc150fee2c8c08f846727265e52233c7f7199e305408f919f067a2c241b28b2310621e4c701864b1d8219643308bb30a821214b428467245a2e9c05b80a708f6034a760c11f233e0d9459188271f52209486088030eb61d6425b850b1b422ecc708d8352779380e591882521822f2c32e87590e3a47ca6d0c475264134be24486651d2e576a667c7f72f8a3052645c4851de1305608f8bc48fef014c08f8bd28e4b60d421f466d86822f52199d0f726f1068e37d86f70c750556a0a8302823f0ccc08f8155094641cc0298333023e055464586cb09fa624c8d6867d06e60dc40d181e30cda2c8c41887e925723052336c37306ca32e43368f1f1dca384474e835504ca099c12f824d158e08cc6978f2d1cce3b0405581ef0c16333c701814b01f236820d1c0530666047c0aa837306e21b2ca108c8b0cfa07ac2f9932b0dce0d948e08b231e363d8c4128827034643047d487570eb6188439387250b4a0e5c3fb51c1a35a0d9465c91c106e62d741838f1f1dca0a5c1aa51c1a35a2cb2645c4a320e61b2c27e9893235a2f2464581e3166a52941b98371159e2d9418d94c6991713f4c49932b0d8e2cd407c925f08d611d44a4894531462eda60acc1515565ba458e4c1586c62c72336c66d156e0c6c59042f1848a33e20aac11f0666128c1788c15024606548d5851903125e9c24591f12bd6055499a98dc982b048c0ca91ab0a32062481691f109fa4b2cc49930b00aa528c1708e1f18de3052178c05305e2676c64591c125722cca8e0c4d72572581441887e92ea62cd2645d9db178e21445e442f1991647049d88333023e13f40918b2310621e4c3f488271f525d4c1788ba90be2218c31082ef074211d484e8bb485e32c8c418879308f60bc28e0cc8b23772f1ccf1885186ca0df442887e09e2b048c9aa97b723760082645c05326a62f5408f80530a660d045e484d72c0a209c41887a50fd21e4c37e812309fa0df41af82ff06063c54a0a851f03224004992856f2ec6319c16b828519153c5609186fd05fe3c54b9084fd03d6397c8e080b705ba60dc23d96c0a6a7014c9a9937317a9531e0e98e9ca6e7135c0299372a94b0d845b25373a94a58128e0c12303223ecc0af91c1243d4d4e0298bc8a28318ec13a509ba2826422637c2972aa1318e5c381d315c5047e19993b9023d12f626c9398823f014c08f84bd18de1b2c6314c6f939e12f6078909b097926d6193918a897b2f243658cb92f42205c3f48b2d06ca0c741bb43c181e236c208fc05326a6047c1e099c513aa2c8c41390a30a6641a21e0d949023f014c199935333c62f1c4e78365023e1f841be411f81e21e94b39871f0a663ea4851985b32760e84312843b090a2ebc33098b68007000c3b8811f078212f249dc53326e50cce4da893b0666014c8d68bcf06ca31bc4e88339063a5f1a637c9b52e162cba4dac93b06664234a8684f500a6128c1b991ad2e1604444da83650cba36046218db31b7e0dc40c08c6f313926d68d684f52d8a2cd45b289d7136a45a42518111063a531cbe3d9d706ed531e09786fd06e60d7c6c8871b2e1e0c0a199d4c700a624ec1998bcf16461b2ccf09794af8b2c8cbcac8310fd25d4e1b2837caccf074c635959d1d194eee18e833901e2599c1bd84bb2775531e5e18333ae160ccc27e80530a66048cba983652f2a135c59197d110621e4c43180e902da056423f94c6af2b32e497480f916595d4e5e492b916695ca60b680d6ae4b1bf4bf7525da82a0c02199d70b00a614ccb92925d2ca20ccc4e7525d80a65c2cb9284dd24ba03c465c92e8ae4b45a44eb8bc9164620c43f48381063a2cd2b85c6cb12755b16c4f89d6a6e70df43ef87e121821e947d491a5325a451a7c5c4771f1545e6a8387dea2d30ce459a4f8b90f2196cb9b878a99730ce4596493f862232e249dc93b179a24eccef937300a613d449f9573179e0d94c5b8661032a4d145d8493f90e6274249dd37300a63e2c49d8373127e13d40ca923b00ce2f541b28539268a15745da846b017a541c3c580d4927f24f44a08371244d24ee02989d517aa24ec49f8dff9bfe67544434dff81e219741b284dd2e7e)))) (q (q (ReplayFast.packedGroup 6 0x632c4914b47863a03bc1c087e321f204e40368f95181d27d607689f524422f4a4fac0ed13ea282636b939293eb0ec42758b710dae24de1b283b1222214ec39a80ed126e2d1cba9830f0fbe143c28095072c3e59044fa80a7182924de1b280ed25d2282449b8b4e968f28240778b4e93eb27d40778b4696e346b41d849f199f60ec607683b11789077e20881de9277198490343b181da014c5de852f127627c40768b7116c22efc36b9393166230e41d88bd306c645643f3943721d6390a1d8c6d70a7e508492d86d3166224e449a87292cda488c645911f0fce44dc87583b11c8721645d34c3981da24ec5df86d716624e4c5b889f11872322e5b08f612e3d30e60838939126a14bc3f390eb10b22eec5d34bbf81da467c5b8852f177e3d84be884df286e2e9a5dfc0ed17a2467c5b880e901da2d84ce392710fc10ec627884b10246126ca8c83b102fa149c20c96af00412dc60768bbf233e2f445b883e917a52dc6076893b06de24e449a812309e2126c73c8b7120de37a496e82af20ba1cc4609c6d90b012efe29780ed0dae48849c98bd3182650dc5df4c1381da27c49108bd3127224d449d86d7272614bc0838bbb177f2e9cbca88589777192424789bd303d2e86383967c970311d433094e293f7443ca278274937b104ca1b83a9091e0404815493b81da274c4fd80ed137a4e4c49d8bd306ca432418e8b30937b03b44de805316571b5c49149bd81da467c4fd893b220620c43f4975313792806382812f06de590c85a48618a1a21824f8c9f101da2f2a4f8c0ed13e224ec29789bd06ca5c4c737883127261fa4595439d873a0e7c9e649f181da2f2c0768053123e27c45008b7bb15a39e45b8c705024e0dbcb21849b09e23c34a6a810902b20efc03f86151c9928060768f6100a6247c5b886d7272628025b8c0ed1ec2467c500c37d0fce43acb89893a93e327ec49d8a01220620c43f489f11657014c076891f17a65d4c36b919e940303b44e949fb81da274c49d837301da066c88188310fd227ecb82895a93f70b9c1888f6106fd27c688188310fd203b49c9984f166126f60768bd292b703b45b0493b81da2f12499c6cd0da21af437c812b21ad24ae0bd809e826304c40ec8300923b17c41d4909c9073041c1da47f7868249c2096c27f1bc503b602980ed025a1b248d6891d24421b2c6ff8b2b178220e43fb89cc923b46b4846891d0df2643c91c931d06be06040be81830d96044459589cd1bfe14eca8684f501de0c741bb87e10fc61e9487c816f027203140368c39091a134c7d8895b28a524765e086cb16b627347608b2a88b70d8c85c412d81da014c22d8195216604b21f6c195024614dca9e8fd9123a126c27a86fd320e5c84866923b1f82040478a83ed2e965aecbc58300825b0dcc096892b177d04b60968195205a4b441b8973d0ce20064913492b9c862eec0968bc088b703b449589332772116c36899da88b7116c4ea8bcd25d203bc49d445b88b62f5249dc6d1166524ce076892b277224cc38f834127021c7c1a086d106ca0c3c3fb8b2e926f0c7478d493386e6116c1a089d70da20d5ccc28b3488b74ee429b849b0df23efc368812b31be1d8c0be81811f62116c293492b80a62efc07693b900a603b449598f91c862eec5e0492b80a603b472184f52926014c49587530e3e0d9460998b69257014c076892b140227ec4de89f13392671c23b865f2a7524ae02980ed09ea3e547c9892b08d62d7c5bd8b8116e267242df98789257014c188811d07021f8c87c91271741247608492ca828b5df47c340ed80a60514076805333262474297893333b624ac49b812312760d945b186fd2fa212cc26f909b175255745da493bb3b60fa249bd9db07d20d94ced89d51666615c86349338da2664a495d69d06c614bc59990bb22b203a43f3943721d621645d4491da37603b23fbc31d01de3c6a1f4c3652ae10506035832702810f4633083d081db014c07681458d92664a076c93b01da24740a2812312560dcc33686d106ae14bc5b28b351266484456781230a5e19b40f583e906be0df4be887e109be5b0c3fb43e983d613bc24d86fd09a60bfc181903d20ba57ccc9e96c107d2082423d8c8a92671bf45e791ed1e5239bc18d835f1dee5974567492b927603b41b986d106ae19b459a8361060e0b9c1b983711e3d05160a2893a923b24ec5e480ed81da051436899db0256247449581192e564c6cc6f866b06be2d8c58e8ab316b241cc99d492b828a1be409186d10256676c277849b09a60eecc89893306de41bc4959738926714bc37c8b5f16c6240c73793c506be2094413876b1006428c36686bd0e764d5c2858da116b1247637c814502461b4427782e7123a5caca2f82e733b60dcc1ab8ea5126e24ca734c6991ea124de1838f28923b1b44ced852f123a0d845978bcd22b25f443f384df21d62e94bb0955d176105161b9819b0da26772076c0ed126e0512495c4ef0936048c26985b52c861b4449549378df2048c368812b09de126c269991316ba24a41b7906f2e7216d4495c6cd0a7a39a4754414586e6383c5ae40ed828a03b2493c66b2635051649686d1126d03b607681230df21b441b9835705ce678c0a240ed978e2f0ccf180531256249c4e78311309a03b43f09773174524ee02982d9127541ce9d687e6a0e319349d24bbb9b26) (q (ReplayFast.packedGroup 6 0x207c88899df23d2446c4d849ad934e065409191b100a6136c4d68b630dde4d342e585cd13632ea4c0b8acc935b269c27b91111799269e2998053134e0a9cce249a7859e275248cc47730f50a9e078832b054d15563778313158914de16882250a6e15523e0c5cb08fa48bc1d084370c4a540a29bc3410a6d15563e095690aaa3884029805f01da27447ca89c90b9611f4429d29f1ed915561a080530a66136c3bc86710f8204bc38291e306de5c14c5685170a3a1c7429085250e5e590c33391310e76064430a888109a620542aa84a507421fdebd984368f830d04710805309b626dc377831306710b4633682d0854f0a9c84842d185a214de02f80ed09ee048c0ca8e1f23f21b7a19cd6010e210b46112968b14220b3e029832b01e214cc26d91df054f12ec8b6422581da017c5a741adb3a246aa0b0c053063e0ce402f80ed02c219f448f83812bfa466a0b0c5392356014c18f83390572017c07681111246136c29980f923360b448a9975f059e205c408850f02c202b415387ab10fa54d49ef85370caa06b46cf8da30b1618d442387c1044a361c1268d7c8a6f0ae436f43a78cb61a2c42988032182510202fd88300be1b5c1d343b180a60d949f889c8874f3e541d38cfb00be014c910853706561fdc5978b27076221bc37591688fef14dc3fb805309d20cac48c4537874e017c9108cfb00a614dc18f96cb2a725b844d8453799f659444e883b113910e9e02989a719f6017c27585370aae524c23589ad16f21ca48e580ed2cbe014c1b98f351d823ca4556835503d608cc79484a31dda0e0412f87e31cda4e3c1d38b5f1a2a2c7a760c05309d21fdc48c4b7980a63b048b48b792ba126b667d8053134e5944a1089ad06e63ca47fa8354935b33ec4d883b113593fd6251823306e63bb4151825f03d617b473683a7299a3cc25bcd38f328a2d7c2e58b789d833b045948b1d23122cba760c0530dd61fdc760952b16be172c5ab4fd980da01bc4c44fd188f661ba7cdc1ef20713d8623b96109e4f580cb034f218b06445278fc36f33053c6e1b98fd09e2b61740294eb5a32a014a754c1f72ec939361b5906e944f0d445134e43805241fa267c4d1099d3886c5a80529c3714ccc2d4dfd80565ea26f6d15b00a529b65818a6c907313c441c4665891219926edc84900a503b638580ec9aa3199c331866b0ce21602645c01f2ecd30e6bbc958c982b13ecc124bbf87a656a25a9c47d2cf52d1e1b29868941308cc6a849f589d2425a4d9c3651791256e07a981280bf017c8584937a40a4d14ba546e58e0e1b92495c81f26d9246e1709436911f1e94a2347f78672614a38ac36517a91b962668701255d0f1e1b294a480bf33ec0ca805e876357dc029405f876227441d899df00be2f34029832b22e62f3a1d8c05f07622754029924b08d613ac4eb8f952926272449b89ca8763017c1d880532f922f521d8c34100a60cac7ca8381111e1f8c38a8baa80bf0f1c4e883c7179a014c19583c70762017c5af938f0fc6613202fc4eb141e1b6429b849b0e0a0dbc09798f71f82590c02f43b187622cba1e3c3c713aa0f1cce287f700a6246c4db86ef06260e043f087e3103e446c37289c89237228c45384eb141e1b6429b849b0e0a0dbc4ad47f780a626a418f90a70fc21f8c3fb881f01d21c3ca1b957a878f0f1c029832b123624ac1bf835f13662d8c9ba9063175126ce2758a0f0db224f44a0853709361c144adc12f1f82017e02f94151bd1017e09787051bd23fe40ed8fb321de05ec02f492b8a6e13ac24d87df0fc61f94401938f328a1e448c88b630b961c140979569175248742268bb49237014c274832b33b62cccc298919a58a3e6a1e3c053065661343f199450b9613ac9c7834112b60ec424d870b13661b6450783c712322b045ab891b0e0a0dbc0978de91ff2076cba58fb321de24aa4d9c4eb093604ac58e8b2725ba1c1409795e7243a57b24adc32b0b9a6434ca287e2878f014c1958341094650dc1d480e905c60b841e387f71e4239943f09633074d223e02986eb068214d4195984d111e1f843f190a3103e5bb433f952a926f172c32d8ff525a9201619591728dcb50dc07487f6878f0cac2e6965932190ec6029832b078e03bc28787f71d6a219c96240538762014c0768bbc87631b941d884eb100a03b41b991111ec2256c1b889370dae4e4c0ca81232e7a3f649a28dfd1c36419406198270542093402e8e211bb637b249bc0ed0dca28244ad86e50dae24da4adc0ed07621b944028f610a6e014c1b986d7272646ac36b84eb20f21ca4888924b0a6e126c4d98f291dda3cbc1aa82a304be05f411981eb1cda149c1d3841b1e6124de1d886e509d624dc4fa46e581da467c1d884eb100a03b47b0895b032a584c1be87df10061b945e5495b81da256c5e880ed13a603b4188811d309a1f843f190f9224e5dcc5d34451817a11424adc80512b5283e08583b493eb0ec40768a0f168e2d4a4f8d10f308e6674086480581da20140298bbc900b27d40768bd1025e0ec45df87051f820eec8d89569068203b44f88bcb13a630545d980bd0cbe11dc2278f272ee6201260ac0ed13a60ec47e0853709d655741e68ba708fa01b487344518cc20d94ba9909b316e1f7c25b850b08a12efe0768bd310a30d044284b71814e5a824fac3b101da014c4fa8b4f923e) (ReplayFast.packedGroup 6 0x14bc0918b6306820df475a835f156606ec1da8b5b32021cec074871d2bbe2d5c1ef8b5f2d1a63821efc2970bd224c21dac903120a048c27881090fd6397caef806700ea2d5c23d9702852304ac8f18ddb10621fa40298f15214e2c72034c379059e1f04586829101da2dec03486d7123e014c29784e102462f3c23f83df076a02dcc79816d24bd0ed623f83531bb620ac8c8812308d20d7c1ba81911ac20ed4456446988fe376c415919110621e4c3f488250f8a014c8bf8acf03760a4c5db8945129247cc7cc840f0e5a2eacaed85cb07964c421efcbcf08fe0d4c029852f09c25f447a883df304e3d5c711828523e602fcbbb8eca87bf14bc02984e12fa211fc6ed882b23221c946b283b58c4a66ea034c52f00a6138433697d10e2a0d7c75a8b7b1bb620ac8c888310f2620a43fd881f104e428c3d281231286251c5e7847f076a02dcc7980d5015602a403387eb05b26404941873b312e03ac07485890e461c84b60806931c21bb492843b588fe14bc2708123032214640af852302ea05cc05380e92d8254142e589190c4a1a2c5db843f0cb20e8423483bb07bd0a463e08b7b076a192c36b8ddb10621fa4414881f104e3ea4029852f09c2048c14880b71782243c567832922fe3f441af8bab09f6123c663805d264a4004b42905d2866146c8294cc786061b9c388490f86a60a5c0dd93fb014e3844c1d8475176d0a463e08b7b076a192c36b8ddb10621fa4414881f104e3ea441287c500a614bc27081230e4a25244a2829106be0dd40c8851f0e221c3c37385bf06060bfc16d890f052e3fe4110807b1f65243e0918acf282a174427d8baa85231b5c5e0894512920d4c32587350cfa048c8bf8acf052e06eca0b93ef0952089c11182ad042e074417b81d905223bec7278fb30c5e01ec66342178376085ca9247259bb6209c7d487a500a614bc27097d106be064428c815f0a4605d416c80a70e490ed658687c116f60ed43368eb50cfa0ae456782970376193472c8f090b1606cc3da87750c62181430597631d6d0ed633682e71bb6209c3d280530a5e13840918eb52fa20d7c48781910a32057c291817502e6029c074864d087e5bbc1d0928305b213c41da91b71f6601d45674b7b9bb620c43f48053214e2cd23e0cf1516c915560dd821886f30de42aa9221134d15561678379024603b42aa89a706de37a46c38b7b315a478c48f85b70a2e147429085250e6219d40c8846108b264bc299805f33c6014c5e38ba30f822f0a6c3c2cf06de41bc15798231bd2048c6c398ad23c6199c3358d510a4a07140c8942f264a017414b8d9e9b4750bc6cf4c138e62647c6094d9f8ce250cc8a042d1800e0b42562c381155b0ca4563455586f239e44d34379934e017c5ae8aad06f22b1402980ed0dae247c26d85549b0f017c5824ac5859e017ccf1805306260e043f1881f0fbe1f3c0918ac496f30a845a7c3591ded2b161b0805306261bbc02f80ed178645f488d88c5158e2e8ca7c891e86f30b3c562805f160a017c65c8b2d06c2014c18983810fc6207c3f087a50fbe1f3c377805f01da651c48f84f10a7e2f0c494917d22362b1c5d1807f286e0ea4b23865501d204040b78379014e16fcc3a95dc958b014c18989b0955b014c562831315592b1602f8b5c955b017c5828aad158a1b5c02f805306c2214426d8bb8958b2ab456282cf00be678c02991250fc6207c3778ac7118a4c8c5dc98e317452ab602f8053163e2ab45824b1f863e0c4c5904aad80be2d744d8805f19723ca41b08aad158b0a5c7764aad9bde3cbc70c8eed1d42060c126980893630dcc1ab805f19723ca24d3c05f1791085e10b9474916757941c043b78e3e5b6a1d8c36525610b3e02982cf0dd60edc1d88ddb310e20921dbc3b113a2376c4138fa9104a430402982cf0dd603b41b292911bda64244ea89a913961b5c7088922859f0b3c1d883b72442275a1dbcddb1052207c02984e12b8e26da167c2cf13ae017c1b98e0e8763017c4e742cfb38a017c02989cf109220c43f49125136d0a9eca992bc844b164c95e405f934e08948d6805e82c32c9cc0b8aaa80bf014c15397c9054e0b3c02f80ed124614cc02984db0dd61d4c112853b02c20d941d884f3114e26a445189b12a625cfc1a98329155a221c4458989025e3ea43c887c7232206ec2548293055a272ca8983c5090e22cc701817b1f790a9e1db82a7059e017c0768923174a13cc029832b09b61bac1b294c11f8e0dfc5d885bf0fc20f1424383ff1f520e8470d446f88de0e9a1dbc2cf13a10a9e02f80ed12460a9c1db43a78b960e9a4d8c2250e6a1dfc02996412562143cacb87de876f0f4c16783b113a10b3e167822500be4afc1db833706a608948ff89b12ea50b3e112805f01da248c0b092bf066e0b3a4d3c225134e46b4112922100be03b4491805309b60a9c2aa89b6859f0b3c4d44aad86265ab24d8c2250e6a1dfc02f80ed124614cc3ef87e110061e949ef992501e214344e489cb135b02f494749a7844a46b402f80ed12460a9c4eb48b38a3a148439695e70ce64cf2153c533054e014a428c6ef06263f1229bc4db23dd08968138537044a017c07689230a66014c37589d501e222ca29bc85104490a4e32f829285a3104c9934225844a0b4429b805309b6269c27b91b1024606544d68b630dde0c4c1b0837f0fc6))) (q (ReplayFast.packedGroup 6 0x1f041c98295030e5674a0597fe910b0fb425e88b3121a048c0c98885160614cc487836927fa608c6459723126e2c6c5788b19162e2c3c3758896926f0da41a8838b052a65b2487c885178a4f545818b2d059e2d72442c193024613c429f953d121e0da499f942530462214c4795b711d60d44b93490f978a2c1459693d5121e2f2449b819302462d745e18ba306ce0c3486d8889103e1f448be9817158d24de5ae8bc3061a44e486d490f86a2064cac3490d87da12f428248b387da273c25ec7350efe46b425e489781f2172c89f486992322f7a25ec3b506a20a4a1f6c3ed160a0fb4585805315fa21a4c55805315fa26944ca8197216662cc25e8b0290d3266436f80532a022bf23f7c0a725291f160298b9a88c314d483443ed88c20fb44e7850503260da4cb6829507211f061b4982318411c9627894e52ed517a614a941487db0fb42f4466d80a62c921f6c3ed0332049c1b49217320e63fc64543ed80a62e6c1f686050cda1c521f6c195024e13dc37e83ed219a5fac25080e1126e0c0238ac053173119b60ca833d06be433c8d5460580a62e722f4c9a9076a065c868851913ae27540cb8fbf13a614d40cb9069110220548cd90b1160511862308b5d17922f1c29a83670e2914160298b9488c3118428285e90cda18143928b5f16c6066429a871f16c2422485980e931e22c0ca01835f096653b492747258c0a19b40cc83670e4a4c045e847258a6a1c56a7693168c0b19b42f4860516be66245b1471390ee4304c5846058c0a669419e8b328c0b1bac302466d96ca2cd4336819926022f4a336c6ef0c0b0b3ca808b028bd3048c27b81992f124964a808519031257ac75d450588c2275c28281972602274a282c9b713aa0d9c19e4461876a0dc4cd143bf80a62e5a1dac053138d0ec69a88b02867b14d484a42cf861a4ad2149c1971c3d0a463838504822b044408a4069978653dc5d1405f837e17a2029c05f06e601a4099805306561fba10bc6ef06261c4a034c2cf00d2085c1b280531bb6209486092970e3a608432c88310fd24ac4948829105261bacc84973f2ea60cdc19e86d7283a2c0458385410c924ef4b428379a65e5a8219ec65900a60ca45da99df159a2c2c14b8eff112e3812149cddb10621fa44138fa9104a430402986eb05260a4418f832915560d941d899092e7e4a44c10929715da2ca45978b330cb21c7432582972ea64e242a093a5277a3844b0494cd1bfe05ec8a5429380a60a4c5a38b1c85270d946f6429186ca44cc6ed421780d2085c19e823300a6017c1b281791759085e03482cf00be0ed414883bf06ca1b5c029837906520ae43758bb9160a2b1c26d853306a606ec10b82931786493c9f8888717463ea4af0903d09510a4e39a867d0c960a5c77d8e4f282e162c30294ac842f06ec494892d07be1bac10b8bc3249e4fc44458ba30f221f1c8c893c10526060c7cc8bae842f06ec1a9864b052e09ec9f78097042d0f7e07f82ad24b5085e0dd821705ee07648ae82e4877f014c02f8bc733c653621bcc3b500a61bac02f83790dae2ee41b284db1f890ed6029805f2cc6014c375805f13620d945828b2d197242bca609531256a143c2808baf17862ee4b0f864b0a7e2dc21bcc05f00a654cc5e3429180a6017c1da805f160a0a4402f83650ea6014c1b983712a623b9414b8bc286bb0dc4797429180be0d9402995e5158e2d741bf87e3103e1f7c3e792c510d103b6992807d1f6501a6167806901da0d746ed88310f261fa441390a30f4a014cbef852f067a048c0569255256264940b7847b06be057c28780e903225b0405b9221052213ec39d8ba886bb376c41887e9104e1e9402997df067a048c056925502de11ec1c080e906262accaef8b56852302b41ae816e81db269c034833d04660b3c14880ed06f20f7c91083be87bf08cc19e83bf0e52014c02f8233067a0efc1b982a1015a0ed423043bf86e62de21bcc23300be05e4119837306f248841ac833d0e0a0dbc11981230eca14940c88d3f0ffa4d0c87a84c11cbd0de61bc805f00a60ed61898b5c86f30de402f89290c650de619e823306e60d6479440ed80be0cf4167812300a603b41da836f0e0a37a41df84f106f262b448f93250a6606440af8ac50fc21e94c92437984660dcc14e805f00a62ab41bc43b580a603b41ef83b50dae247c26d805300be0cf445987e3103e2d745e191e9158d11861198ee318d6347ca5e97fb27461d2c72543df80be014caf2823306e60a741bc43b584660dcc14e833d169d0de619e823306e63b8c63583590e5202b468f94bd2ff619241bc4291934e0a440344379a746392a148c12b23c60a421a0c53d28c90a46029805f163e0dcc1198355067a3ca2034c37900d20b3c1da9221076a0dbc09187050606376c4159191104e428c029852f052262b432c85b723c6147438e85250e62064433a8461325e0f7c1a0873a87bf2f348e78ba885230a441da8ddb104e428c29783df0cda2c2c48690088cdb0dbc09187050606076c7fc906f055e590c0dd8297315a478c33585251b4606421efc36f02461c1418181d11bb6209c851852f077e13ec1ef90e3159911a638e91e287bf376c41487bd00a60ca475a8341175217440378200876b0a4478a8af7076a1ca48f943b59e2a240c48282911bb620c43c987e91052207c41390a300a6) (q (ReplayFast.packedGroup 6 0x2de60c18e1e96e3295c5338363148d0a9611982a496b73a945a7c28d1ead2c7e58f8a56968f295c5a2c36514cd2cfebc08f52963f0d845234b1b8a76558a578c65d136106b609181ac8c3f187cbb1498b93b201bc4c54adb9eae3594562c2871d952ade0368ada955f58844c04aad830635924f8c2871ac926c6550865f1519269ea488ea4934b082c75249959e5239ecbff81f92922336a4aac6eb0e3e448a25acb97171e01b423e85cb096905de2999589102e20443d5887d25ea05da4a4c0db1af12266cce962c89b31c7c26c8b09160e1bac4aa43c189ee0f023d4c535307d0f06091918c85e338741788dca833308cc1504069932a22640cc84bd078201a40998233129202b469f89a50f5250da4d2c133167e01b466d8957806e32a24a4c233129202b4c238d3e9133265425e819900d2014c59c81330466014c4ab80ad1b6234fc0788b370a7222624cac069033204cc25e80ef1b62255e1198949836a4aec9ac4937806e4c0a39ec71f126d12f603482330e7a12f43a38354926f5664b6d473d833204cc077873d097a0924c57873d097a092485886c9033224dc70c49478e3e3e9225ec4bd00d11ea60da92ba8e7b252403445e984661d1c1ad4559a9ae071c022815288c318ac38f85e90e790a4ec4d8e1e833326544ab81990f82255c0cc899500d21ea4119812303263f34a10903f1f1202b46958d31057a34320ccc957132a0664230829300d2049c119819306d24344a1295ad311e057c2ac8b03165a14cc05680f902ee1e9c408919b178915660c990d10a4a0da4c11812727fa15042788341128e15e4b77997b2e4d06661498b2d00d2255c4ca8193015a26544ab8293033201a45e286eb16ba048c11982cf061a2c0c27888390ab234c24b3c30d1e511ea61498b2c8bd343fc43b446185262f1c2f489a7132a255c149819900d21f0459680ad0a6a259c58180f908c24e6443b8881096643043d4927502ee0d7c0af936a92cf02b411988390a7a26941ad84fd024615648448d091a5a43a415e8d288bd30a4c5e3899505262cb429a8957052606642f48967160603e429b8bc492cf13c4c9089b112ce251a4d8c33d06be608c4a345e9852606645e285e90679269e4ca819312ad269627898a8932b0a4c4e74957852614122acc3412686610a149c0690526156244cc4eb13e10a4e4ab88990e8e0a4a44cc957291a14ec1198899160604441d880f9049241e493284c5015a33b46cd841d0706062c83285252746394c2f64957b1825bec36f49558b96448a3fcc197216515660348955076a3be49dc819509ea14e49a2855908d6014c3e295c9077e1fe4af74955876a46b4c4186de929308cc1aa419983322f2225ec23306b5066630289d703324c04a4684bc928f064c091913c92875dac0c74937864a2f12492d89b1bf5243e0298b909217014c434cf95171d12f6a8086de87db21a45f542678a72099c1328e5080d30fb403484bd121e2cb41f68069097a243c582813306a20ec448586c906d20d44794838d06420c9414a8ae092170d44099890b0d920ec2485c90b06a23ca2485c3251215243e39a877f06a222641e0c133078122662758898897b19b41f68069097a1412459c06d00d62b423cfc86f09761e7a44bc17b1f2d221632e866117c91fe6b8e8b90897b12f40778133110a225c08888b309ea1bf4a86871b025e13d462186fd09a60eec1f585bf08d6014c5c78b9309ce01b43fc97a091670c9438a4897910a0c9402986c9173122160778da502663e549698cd300a601b45c7474f8d06479a25ec60500a62d541b380ef00a62d5408e830b0dea12f487c97b9230e2e64224c6c9172501a61f684490e9e2cb41f684490e9e2f1c44283ed08921d3c03444b5896a4432034c069160917a61b38b5c80d32f2438f8fa51606225c1b480690dfa04bc181849b09de0bfc07785e9155d01a627786fd025e0da417f80ef207a03949388da503221e3419080b7158e3bf4c3f8068912f225c776830b16b9225e14a88b3112e0e2470c48b3852a3ca444bc32106162ada442c3ed08921d3c5e38bc9226a2f12430c88517890f06581811107811e6632e86611689045608a8b028e9f065c09998c10e9e2c0a35ec71f17a511261f688970a0a1124336445d89ce1bd422e444980a61124430860517de125c26e879916de1bf4097895512ae04cc08880ef09ea14e44598483081e4d1435e921d1f32128405f80c100425d0c91b46bd80a604cc35e48b3a772014c5fd8be90cb624923ccc54701de014c08e86f527221e5c3cc90c110321e941dd91a50eaa1964a1693b917d2196c5fd48618c0a1c7c7d286cd80a62e4a224c05308922e6a35ecbdd00da0d5c45944498c0a24dc0298afd277204bc099990b093613d436683bf0892579c24694370d7a59bc86e85810822607a224c053171e04bc37e8fc1077603bc099805300da11f41ab890f0892120c5c8444988fa03bc32d8943097644343cb879910061e94430844892871c7c97887550a1a4424443445d8cb60ef422e49379f2a014c5c784e701de014c938879927222d52487cdab25a6335a486c4dd2115225e1f6866d112e1c52459cdb125a6336a44bc897226a1f1244bc053167a300c600888581de49c44338799258d12f63d3888930c90fb61f684bd110a273c4868b0506a2323427e81932112) (ReplayFast.packedGroup 6 0x3592012c15d1dee023c7a9808d004a259a057cecb05063d0a046c08d1dee05747aa808f1ea600042c1802519b65244107803b1d4a16a40578f5108761a142d08fe931ce08cc765860b04fe18c46b2884b00aa210404283d30ba902bea488ea5041e1a640578d651ace092c14f40af8d321164c1382a306da44b2012cef702ba3d540478f53000234fc66380af1d4a3bdc0ae808d004a359413f8ecb049651fa012cef702ba1a647aa808f1ea6000469f8025011a3234c138dcb1d96380c3c38feb19fa09f47a58f43083610940c287610a4d02be77b815d1eaa023c7a980011a7e023410193251bdd02360478f5302ba3bdc73d808d308207c44d3408d9dee05747aa808f1ea6000469f802d048a5fcc3d987891f4a02bc765808d0cf1259e66d94911c4500060008e7b04c2210c765896719b65244752827f1d75259e0008e7b04c201040d98ea510863b2c13f93431ac906ce10193251aca0324734829e8003210c765860b04721a0c66d94911d4a07c4a488ea50b52210c76582390c16160c13f8d6500aa50cc22c8f510d0a18c4423884b0f6e3f944208e930366174c000896703ad1a0e2c18e430f661ed43f9877519fa18c47a5868508523d42047c15d1dee1a5c2d586831d4a2d6c0478ca1140a34247714ca1811e3bdc4ca815c811f3bdc0ae86831d4a2d6c69f85ab0d2e3d540478e7b0b2a08445028ec11d963284771ccdb1a5a0fdc21d4ca1804a32843c38e029d83092c30e93d09c07024411f80ae99430f4c7f5909f01963d2c1f88f50811f3bdc0ae86831d4a2d6c69f85ab0d2e3d54122802d2fe61ecc3c48fa5015e3b2c0478fb91aca11646508f510876032c72d8cda96b7210c7658bef10863b2c4d2ce1f0306213613e8f4290871874419468382ba16ac77b8697191a5244820820b19b652ac0f2806300c2412c2b3859532a619d4382840f21e23e64a0a97a309fa2654645415d9dee3d5c426815d1d4a0a346b28f8130390e962d28cdb085a10cc7a88f4b2f021a0c2c2996b19f9057677b884d02ba376c66d82630406525469f80cb1ea21a7414f415d909a3d5c77b8e7b02ba26947a983a51d4a2d6c6b28f811d9608dc69f842d086635e47a88f4b0fe61a0c1eb884332c92d6e1d28b5a9af3161c21684331ea23d2c01a8d78874b3d5c4d28f530b4a39ec2c3815d109a3bdc7018ecb046e34fc21684331ea23d2c341803507ae0e943f98843050e17546b28f973081380e42688451ded2b160628cda934b213477b89a5303a3bdc42689a51d4a3d5c7c08ec0934b3d5c8208d6504a32114562415d9cf621340ae8f530b0e269476582511d4a07c47018d3f1c9f3e94a008f129c0710b42198ee31ea109464268dfb19b6094477b82091c062aa26fdce430f661e243f98fa519fa37ea4d2ce7b02ba09444d2884c9bf73d2c6cfc4331a7d269673d8f530b0e08bc0a18d3f011a00b405787871fca380c7bb415d82ba3b2cc0e8ef71df63d5a0aecef7109a3d5c7c08d65134a657c0ae49a5909a39ec1288ef71f0235947ab8cdb134a07bc4228ea4934b2aa414689a484a321347ab8ef7046609a41288d3f1d963e943c38fe5050e60746b290411c9d21367ab8ef71eaa21346fd8d9f1d9608fc11c8d3f2b5e39ea6cfc2331b3e537c7f885671d4a40ec7604d9f9eaa39ec1228d9f1a7d37ee42682331eae3d5477b8cdb1bf63be4765823f1a7e534c7a985831e2a38746c34f159fd2080cc0d4ef99dee3fc477c4dfb9eaa213473d82391d96091411999149b0f336c6fd8f4a909b3d5c7aa8ef71b0e3d4c78a884d19b63f1c752981d1fbb083c1258e2115513f1e01d820f191a3fc402c8ecb050e3594800957d010a527c09384fb20b9213678a8f571e4221343c4884b1fd63bdc67e8f4b1f8e3a94146981d1aca092c97e4fc79dee080c7f88fe91d96098469f8091004a02ba78acf571e4221343c4884b1fca3bdc73d8e4319b63c5476582871aca3e9469f8f9730353e9601690289f2f082402a94332d0a546a78acf2110963f9473d8e4319b619fc3038ef71e2a3a940f897f3051a34fc6b2824f29d13c5673d8e4319b63bdc1049057106634fc7018f7e9b0f3d5c77b8d870b2a084478a8cdb31ce3b2ca4e981a9e2b3bdc7ab8f1504223fc41258ea51a122aa26c3cf571dee3c5477b8f571b0e336ccaf8ea51d82085402a90992d0a528c042808925821a7cad290890545367e01b8fba9b0f39ec7ab8d9f1a7e3e5c6c38ea49f2f0a341458d6516f32de47a14d879b0e3bda6cfcf571dee367c78acecb303a3bee82089f09b3f3bdc1278d9f1df33a94773c28d1ca1367e77b824f0416367c5544ee39dce3d2a760c28d1ac93aeea748d649d6b01540424d2d87f634b2728d2fd1ac937eebc08cfd2d1e37ea727cf530b0e380c7894e239d4a38860fa8f289c3b07fc7944d2d8d2a34b2701c1fb1e5137fe2b281e49bf719fca244d299a5218c26f7c0c51ac937b60f899650fba5fca6edc59b04c6537a6e5c24b1fb936ae0178fed0749368e7908f569b3f07e47944d87818a41046b24d7987ae0e92696c5ab04264712694c60b1d9534260f98f28998f032c7a84cb9850e3d5a654c2851d95322e4b6806d1431308615183872ffe061a5fdcf4b1bfa3d425f7c27f1ac92f7e1448d64975f0bb40eb4bad88b23ee25bdc97900de25b255bc06b156d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122601280531d963d5473d823915fa09cc13c858b0c16009c3188f571eaa08e44258fe5050e359482082a31ea61a842448e4319b51eb635795448eeb1f7466246358b6252640318e02836700ec02c81b32f3e02122d4c20329be1594a5045878b2a412a149c7192972003c6ff4289a3da65040f44015841641042d881a70d2e52aca4c80150512164458a4289b2a619dc7cc9004845b082ca4c81d7800a3262013c0271ded013e119822c804f009c7528f5503ae013c7a9808f1d96161c33f8f57285e359414482928b0f07ac14a819f1a7e0a6c2c38e7b0b52372c7ab828b052516a66b2828d28fe3d5a2c3c2452fe637b458b87b507a611ec3ba8f511c3e3c8424a989b1eae11645ef419f8b06417c7dd8f57008600dc6c3408f9d4a09f4149404f804e075c14a8ea5042a336c0478ecb009e34fc0628e50809f417c7738f56804f3bdc7aa80271ea63a942d4802500a6075c0f589371a7e26941078e7b1e520914bf98afd0f5a0a5c13c87b70b0e19fc3428f571ea2482c6b2804f033e0b9c1758f170cf2005ca8a4587afe61ed43ba82450b06161c31a8bf2934b24dc69f8ea519b626940128053011e3b2c12580ad15f9269649b8d3f004e3d4c01280531eaa075c0f58e7b048a5fcc57e87b504f21dd40628d65285e368a49bc0271ea63d540eb8937006e3eec000981c926f3a9410e826100824d0c49b4027804e3bda34ac19b1c3d17ee34a85fa804f3a9401280531eaa075c10882151cf6336c0138d3f048a2bf414b8279018a35940658f510bf63d5c1458b78804f009c33e89a51d96093c15049a59d4a269449bc9371ac9009e0538ea503ae085466d804d004a014c5028d65004e2fcc2978b5b30762f5c23a968517c9009e049821519b6084401280531eaa07ac14b869f15fa4d0c95d92fd0086009a502cea5126f2d6c5a74255812e09549d1483f8a4e028433c48218ec65c5c89b47dd926e3bc23eccf3b019634ca3d8d2b30fba3aa238cc261274517ee2d58bac804f36ac5028ac51afe0f646fe8ecd004d075e0eb8ef68ba73e8c881405780ae3ffa19ac03b2ad500b638b8719241e00b20f7c2330169075e2e98d0903de34fc75280250bf6174c0eb870b1a12009402981ef1a7e3a947aa8c8d1cf60914bf98aa90f6209e43ec82a31842061c7a18f2905160bb47ab833506620a2430e813305720b2c15e83b11aca637c6d88f1709de05fc33986771742377a2e9c67d03ae1c2c68481ef1a7e3a947aa8ab51cf6388474d8f530b52160c2e9883f1042160c01280ad1fba34a255ac67d0e16009402982450b0e2aa47a982990d3e17c45698f5108f62b420ebcd0903de2ad40eb8d3f1d4a00942fdce4904963b2c1518ea3030d075e7528d0903de34fc7aa8e7b048a2aa413c97f30f5a1edc3d987f3156a075c66d82a31842061c7a1828b1eae0a246b2920b02f64dac2d1d2c12af9075e5548e7b0b163a940268c211e863ca414582ed1eae3e6c0eb82890b463d4c6b285fb175a164c5fd4ab59eaa07bc69f8d0915ae39ec710803b004a014c7528f290b3e45c4a6f98e71e2e0a6476582eb04fe387c55a8d6503060bea710cd3f19b6009405680cb15523d44125869930392b5e33e802500a60914bf9858b15521ed414c877515a62b5c31acf7f0c6a1c8c8424d099d4a3884bff8d0919b633c41258ecb1c3e0a8c751c27d31353886bff8ea51a12336c74d8e211ea53a6e34b859531ce6072696c03b1a5a0fec24a80851d6a559273ac123201d39ce27784f91fe539c628b900a9cd3145c9714e65892626aa71cc51926612136091819083df07bc426824f053d287e56a8053143d2fce5f98053152921360f78ea51d960a7c1308c21109907be71c8ea510863d5c7aa8097049e4e8c05a8e7b008600dc2c58cdb03de361c7a9869f1ea203247284e39b03a1a5c7aa8e2380023d4a701c061209537eeab284949b5f1c6c27c80889b1316548024c3f987e32026bfcd891afe08e46d74dab9d7e3c9411c8e649ac7103c8784bef97de358c79181ed1ce9336602e9432958b2b147a44cd599b23d1c1ee8cd49af302446d54cd987ae0f6466c4d639ac62fba502ca051e9d358e0fa81f11cc9161e2d485870ba61f747894cc7ae8e1d9a650c49b1ac51226a8d84892f212fbe7518e3903f63a6a562ce7104723b12502cec7047239ca4d3c61d25f1259eabc87099b9e19ea35ac6b50e1124de0648d5a908b55accba88fa908326140368a82829305440a484d2810f003c00380868b6716ac2d9871a8f13071c36781ca8f0f08cc11546918b6619ea220d8010881175610c85b72ae9106e49b8220836700eca6141ad9fc60c020ced42d0982524a0c2c041009210fa0aec4c90a3a1d8a046c195035900b6042808909fa602a014c58b1e324aca012cef702ba009401482631bb6336c34981b31d4a543c765827d05260a82014c15d1dee265473d802502ba3bdc0148cdb011a3b2c0c28d3f005a08dc7d287871fca3ddc0ce85871e963d4c10a83f720410616a488ea517de09a4a74408d804a543c77b402980ce00a4752808d1d96023e13f89a51ac902360128ef71f0208bc04640299cf600a4033815d004a3bdc2db9963081e023c87881e504163d4c79488451d9637ec11b8d3f1af21fcc3d981b705960af46d8903d1e2d023e012815d085a1a44046cd3f158a) (q (ReplayFast.packedGroup 6 0x2a7c5518aa71502260c4908a8a8a073e5424893c92222492c25f84c10a063ef40bd809f06b2568c32692bc8a072b5c24880531f2a2d3c5ad844100a60cdc281845115112d6e54189851d1e2a325a7ca8113063a3c5454ad7a2221304248924b0a723e5456b840f1f7a015496b8b17a5c24a8256bc08915ae0d6256cc05314c92b5e32682972b7a385202dc05b1f791dbe09a876e95ab5484a1f81ac92b71d643ad871f0dea2d8a35bc4e90dd61adc4ad4ad194ee1c7c53681e910ee43045a39276958b5724385825103d2220440a91dd138d2ad60298b7114aa0df4188811d242511363c891910899022e26e80f1011605ba556c4dd01e204ea502c5cb08fa48ba137c43704de10e24f8c4e522c9269627b933e905f172c4d2457f826620bc18a8b6c8adb15b42bf86da92ab172c4aa49ed92322d9a442c88531dd26963158531193e5a224cfc77722351a1e2e5868685eb1bbc17a499580a6298a4a7c2d505fd24de0298a66918f0cdc6c948ab86264722402cba7286e2ef23f9c11d2c1e449a3f0c05316891f760298a348f6b0c3c31a47b380a62982376caa108a22a1a134c19504d1151e1de85470dea4b3ca8846e98e3e1bac9e796a28d0b2014220468380a6291a2c3c4db0a6247ba079c32b2d3e1f8c87c881f0fc2428c7d484e90a6244ec46281e9258a1ce425280f30dda1ba439191270c5a4d8a281c32b22e911060298974874b20bc4c8417781e205da134c4f7261509464918a6c83d314c439d41a180d601bc4f640c980a62a0c53f8a81115629ea057c53109b653ea012c4db12a900060478cdb004a014c00080af01923d445eb80cb1b3e100a064c0af1ea63bdc0008cdb011e0094029842d1a7e02b457e82631cf6390c3d987f319fa109c7a540af99b63bdc0578d65011e0094029800101923d445eb80cb1c3e34fc0cd817f04d2024c95d8fae8193336c0578d6520823a940008f811d960a047ab8459118d02be1288000811f336c000808f1dee02bc349869d05361a6c14c8f571ea23d4c0d08aa901923e043ee8ecb1cf608dc1d240c9819235920d0cef7000202bc34d8f531c3a336a057cef7011e00040d0950f1d9602bc99290410fba3d5cc208683053d02be0008ef72a1e3b2c6b28cb90342023c000861132e21a1405741a19dee023c00081e91f023b2c0d08f570b0e387a0d0c2950002140c3da914d0341094606480c51ea210b469f41e99aca023c77b800103d209447ab41e99aca3bdc047829519b6000430885b70f6a19d42208ecb126e358c14197db03d124de000842d133d0e961d28d3e8f771eec19748c78b56658a047c8c71dee00047c0808f1d95231e7528ef71aca0004a878d668fbb080c80085bb0ade166c13181cb000e4c9402e87dd0cae1a7493480c28fbb080c1318649053d16a666a85a88f6b18448264289a94216e402c9499051236ba3b0c59721ee431220dd32b218a106a342c5b7203252aa244c48919350a7614e88c68c6b2fe40298a9c8c631d8441f40e381c60ac22d4cf4d19ae0f6c7a24489997e08dc65840c7818e348214ec053129d04a6094978e818f356c0638ef08527003c9d4422da59a6254041419f8be617c4042406198ce317461a40299a323e0a013cdeb19f10006013800100523fc477b40299dee39ec03080010052210c69f80270412336ca178dee8053009c1058f531eaa3d5c33f860703d600a40004061804e0004cb880011cf63d547ab860700c212241168f530cfe00a6014824f033d08b601380011eaa3234820995f296a359466d822d0c6a159c419899e845b0a641168aa90367091469f40619eae009c0008e7b004a014c7aa848900c219fc32e8f5315b25264a5a800f2e6901867aa8f570c0e0094029801515fa093c014cf7f1a7d0056119829c80033bdc00080290cfa3b2c7aa8c8d004e080c00a81b31ead0056101867d191a19fc49b8f5280033bdc014867d1eaa009c00a820b04123d4c66d867f0d0a3d5c7a880011a7e03146b284592ef500567658f551cf608e4013829300c22aa40c38279313632a47ab80151c45122673d8489004d0a4ecb3802880c301844ca8f5680c33b2c7aa8029004e19fc77d8f528053009c0308631004e3d54765860b00c239ec11c8ef703d608240148cda80c33bdc3ee80611d963d546468027052616a40d9d491264a336c49b8d651ea61ed40d98261133f031469f41b383662aa23dac23f000234fa2d4c0271eaa3b2c03087dd05263d5c2d487b50367323479489371ea607fc66d949f0366528249bc5950c6a52d22d4cf571eaa3b2c119823f1a7e01049a189f08527182c14c8fe9133e16a41498f4b1ea6336c69f972f0b1208fc80847dd9dee3b2c73d80610fba3d5c4ca80611d963d5473d82390fba3d5c013949119b6182c01447dd9eaa08e401384890f6b2aa4341c1870b0f0a14c4d44899e5207e40fd848880c3009c03085870c63080c77b458780c23d54765860b004a014c0138e7b04722bf413c8273041608247a9868319b501860308ef689133d4ca4e8cda80c3122401386310b6e524499281e503c6359403180611e52336c0128053191a1f7456a85870f691f7666d869901923d42318c6311d951ed60ff8f528c633d5c70f8285050e2ab47a144899eaa3b2c305802500a6009c73d823915fa09cc244949119b600a4c208697172d) (ReplayFast.packedGroup 6 0x62e7ca809f277213d4a498539023e155c235833703160a4c15382d314ee2a0c3428a5485a70cdc38f826f05a6364c52442d3a15a117453542a789ea04bc38d82d706021f5cb878c7a8527027c27a949327720cdc3768a70831713747ca809f277213d4a49811f066e1bf40c5829314ee210455a42939b26295a137ca6914f25ef4525418b89ba125c5388a8714fa2a842a38b5e823f0cdc53a8a8b08a22a9a04fc11f013e14e409fc483032e157208fc13f13a6027cc60809f25de047c2a48337097a047c04f813f066e0d3c1a68b030a723e540cb93c90ab657e426289d504de062c4f389f7133620bc4f9426f86be0cf44eb418b832e062c0c7815f016e09bc14985cb253e38b2149ca0b134202b43d4426f93de27ac7c598b2841b02b43158d27085a370209fc09f25de047c04f8539027e1cd41a7835104921dfc2ae90b10e8e044407780ad19d210b4a5e8948827f027cc60811f013e04fc7ca8549066e66d425e8b0301e20cdc1a681971af6413c9528cab00da303460598b30d7a49b209fc11f013e152419b813f069e12f209fc11f027e027cc608b03066e2ed407885330a6e2eda09fc09f027e0834c608b02841b11c41de8337041a1e9c40398a50a1a4c8209fc13f1f2a152419b826f174a12f4925846b069a2ea45d5865b0e3e57bc57f426f827e3e545818bab1752203c5d2413f86e63e542a483372792444424884eb160603c409f84b5074208343d3816f014e02b421d864d1339083640897a0827f2c0c19b84bd01e20dcc19b834d133a02b40b787a7102247745d4411f92ea298c04f85391f2a047c106834f144e0924192855d216211ac581811101ea09bc14980f5064a04fc5438a8d00da172c375899e827f03d419284e900da29842e5813f0eee4752137ca27049242c458180f5064a29f453c826f15060a4e7c68d9084df0c9432d86b6841b027c977809f023e1fcc7ca8ad7066e13a40cb90b1160614c41068a8712aa2a32106c545077a08344908a66841b14c424b84e915421bac2c380af0ede41a208fc671013e14e47ca93c9222212441c48249070a130c26284eb14b2047c3b287690a421cbc3338e150ada5eca08fca5b00da0924238811f06321b7c1c2838906e666cc4ce8a4706060bfc1698ce301120a4c8d4820d04523f24691411f88e23cca04fc5391f2a027c08f826f033a120c20794930aba492c25f84c109863ef40c1817b22522d04153426f84de014c4e3826f0e2a09bc029811f074e0efc5c8847d24fa20043c99272874f242c137c11f013e3e541378a6b14d225dc5398a7108e249f40368921100229dc3bd92210d5a2922137c11f1f2a0e9c925846b0a060e9c08f809f066e298c7ca924b07da11ac195826f244257dc5438ca516bd09be7ca826f07d90e9e08f8f95074e11ac226850392fe25e44bd8aaf30f1113608f809f1f2a0cdc28187f2874f047c04f8f95089a26044bf897912f657e45578f6d074e597c4c2444d823e027c19b85391f2a1134281ca63065609bc9108b1f31160ddc5438a9116be1f7c2a283bd092e27d2137c7b304de11f449087b4889b29f453f8a7906560e043ef87e510061132137c32b150e2a34375886e823f027c29c8f952222192424884c109d6047c04f8491222213ac7ca833704de094452b89c70c9203c4bd088170f5605bc0538b8f172210ec1d084b5877a01b42388aee84df014c53180532792027c248911109863e5419b826f112625e44bd847108a22614910912923ee060cba4850284df0cac04f80532792444427584c31f2a09bc8948183096a296c24884710a0702f46af44b5918229e453d91f7017a044451c80f51a9509be19b8f9506560fb4029826f168a0dea137c32b0fc6207c87c8267a58a449a04fc5391f2a027c28188690ef2120c2079493249613041288fbd01820d64133826f07424b844d684b517f227845ed847d00da332225ac533096a277c50289d8896b03c470d8813102e180c3bd84b4935b29a453a8a7314e214c450248698a06271c2818b99013e140c4d6873310d22e5c9ba89ec935b140c7ca849124962e641288b9b158a0cdc4e391dd228a20342868b8f1722200c4d64ac594d225dc558ca6b00da11c405e8ce32e9a35a2544d1e316dd140e04f85391f2a014c2818779033a120c20794930cde492c2608fbd01820d64133826f1fe63f549708a8914fe18d44c0806d08fa338a544c0531e0a0884558450380a6298c28180531f2a0cdc544897f12f224644bd4a89865613a4544806d0f6611f41c0886f0b964bb43f14a8980a61fce7ca8a588e6762b4c8b977b1bd11a1618887f28a07014c04f8f950922444492584d506b219342818a7f13022a240368471017a03543c5878f10061fecc3891cd0cb216fc350450386b2014c4ba867100a6297402983ed00da4a6c45d8a471e7a62b4c8b8de91c2e4c921f6c05314b1027e29c83ed033a120ca49855d097e13047de817b013e3ec434290170e650fb62818f950d0a2b145fe83ed18012b16342850317323e5456289df13b211bc4ed4ac5972e2e3c4908b908d0b140c2488b9b17320cdc9258ac515a229ca281c5390a061a140ce84832926157425f84c11f7a05ec80b809f1f621cca3dac053150626145528a8d154249f4195919310011a167ca80530a062b5c19b805314ce1c7c34287b495af))) (q (ReplayFast.packedGroup 6 0x179c00189c7066e21cc5c99103105243e4bdc80e9280a50dc5c740038e16179c0018b550b8b0dbc16b906e8007048c38585e70c060cdc00140f782464522001c6ef2c1620a440f882721463ea43d28911122a14b427085430b8a2e4c84288630e7218848da870d092e143c390872301d203dc075858307422afc2df81752d9a02a45c7800331c2630a2e2c6ef2c1620a440f88272146244448a852d09c204243d38abf2bbe2e3c84287390e1a5dc439087230b0617147fd47a7ac1620a440f84e123691dae04f8e0e8ecf5a045c7460384660d642f3c34d041a179c5858a29069a180c47888ef2fc5180e342834d013e2c1429a834d066e180c424882711ca238c5838af70f4a0db4c9a819302464194a1291d102be2aa4a9481728c070d341b58e4d0e0a049cc11894f055a23943b345e78bce180c5324767824e0dac0c9906528ee1d9a301c20d0d0a180c2f3820d066e64d40c9812302be45245818bcd015a11fca30476783263c7a301c6030bcf179c106893512725f8a356c5350d59179e10685e70e651cfe18b8eec8bab17543544733917622fcbf1468781d20424a788b028bcf08342f3868586da64d40c98123031e43cc1c88525261a0a6c3b3866b2259179e1068685326a057c29a85e68d0b027c19b892d12522f0c1b699350326048c0c7862b0a4a5dac26184fb0e721dac5d1887f0cb21a1a2fcc3171e69179e424888f104d08361068a65041a25d41068a63041a179c1a683372c1620a4418879306da17e458185470d0a0e24b82938f148d1a1675b8eff0506246cb9d8a588bf3582c41390a30a5a4e0c39d8469148d179e04f820d14bd151648d8a588a1b0a6c702445f8c565aacb05445981b638ba106c34d08be26641a6845f1616083419b887316060db41a6873f0ce2238c22c445f88be08344e9834d0a1a02b4680836d1bce1cfc3fe450d8bf20e241c2873f0ce215144ea852f2c16209441388030f4a511c4e489cb0a1a4a3ca7e80b70d09174e322848f260e0eac2f3959088bf083422f87330f52174c3d347a9815a0cdc2e987a908f6115c03688310f26033c05b8de68f531bb45d445d3815a0cdc48d82d901e2174a399c33707120e1439f86710a8a1ccc3d3cba708f6115c03688310f2660ca399c52f015a1bb45d4847b08ae01b4413882910621e9487c879331da50140978b628a8b246c98385448ddb14bc376445f841a027c5e2845f013e2f1c056809f066e05dc581892d12521b64c46893116ba0e0c18c8df888bf027c5e2809f178e027c1c280ad066e05dc581892d1252116636c8930841b0d34106845916162c1c1a68999069a2c241a687331efa20a419b887308be2c0a3c7c76f15fd1cce1a6809f066e2c644398b0312362c3c2e5937515f20dac399476f903e1fec5a9473380da38b45df8cab042a0e4222cc4590ede2f3222cc20d08b2275429a85f90d5b5c4c41387a52146669a2fcc09f139d172609b91132ee11166056833708b214bc271847f0a9a20c43c989fd24f2035a22cc603015a18ac22c847f1c5e34042168e2888b318ac056809f178a0d3404f833710e638bc6808b032c5234642168e19123638a418c847d16e6257436c8b14841b0d341b98389041a2674583834d1332246c1a6809f08b258a42fc85c916322c3c2e58f0488b30d3422c85c996120d34881882908bf1fec40f891b16a62bfa22cc91b069a027c4748b1911d62c3c9ba8af92d061ccc8f1991726c2116460c420d870a08342e4845f13aa189405686030a5e138c23f98f317a202dc47086858cb23012301c09f178d17261068bcc88bf27541c480ad08be14bc271847f31e62f4405b9917335e2d8a22fc09f07120d34612896912d617247768319170a5a0c39991e31bd2645c9b0845f0a2e61f47c793428b93027c30185c906322e12106c685041a2f2c3128535066e1ab4b0588270f4a428cbba9446841b0e243c78389013e0834781847f139d1e3ecca842d0f1e1e9c23f8f028f4f027c5e2478f813e0cdc4398eed1e062c0c18c847d08fe246c5b9877785ae4b9a342c6850edf2f2c29a83370d5a1bb6b0588270f4a511c35bc50f21091ab604f8bc28d0b18ac6534603869a5a0c94e92e6859f1bbc167455d8cb25cb22a3d47f198d15162b689308a6f0e9c5bd450390e61f12226c44d12e20c1c4b9445d8d92124a228c6fd06e11136188831d14650e9e099806b19150dde38f8a6485a7128c02980f11cc9027e29c91ab013d0a9e2e5885285272a2c0298be8823f13d438d409f8a72027c27a855b032e047a0c5c6d11605047e04f811f138e13d4a498f95171e062c09c8b9083174ee45cb41398cbe5cb208fc05312ea027c08f853909ea155cab48f95066e0fb40298685148d047e04f811f066e271c27a949300a625ec2288984823f047c09c83370a9212f209cca57013e13d4a498f95066e0a9c09c8b71031504e619b809f023e0a4c27a94931f2a1bf409782d3151a29145418841063a04e43f1878f06ee49ac1af80b70322147cba580e5060904e687c86c92c6e04e2169c45114b50a9e9dc8a6085270d5c08fc11f0d96027a137c05316a9062e0c58a832da629520c5c26f273a0df48bc8a4c823f047c1da8974823f027c08f87c50316014c3688b9283170cdc439411f813e1b4404f93b909ea524c08f833703162a445368d931525) (q (ReplayFast.packedGroup 6 0x1d3e17081528e7b08cc69288350e77666472c4713824640fc95d81528ceb121474b90012c364f04cdb42d585f60c0c16a93328c6b19c4061805d0c6917562f982df0ba90ede43b94f51101091668d82451c8d0c3e119830e815f027c0578bc7015e000c04f8bc9013e02bc5e180af076e140e04f85050c050ede057834d0a060eda31ad8232fc20c0a1dbc09f14be2c145e28713076d140e281834d015e027c3e08a5f160a1cf45ae45038a0602bc31a809f14de231c5f94635813e02bc2828503815e027c5e1834d0e3e02bc04f8337139e297c582862b24da45446e080f102be2c0c29e849b0b2e119a22fcc0300a62a9a057c45f015e1f140578a6488bf02bc0018bd50a06117c0578bcd0246064c1a68b0b17a2403c32e847f01b62382281c45f015e122e7e6812303260d34585993914c9117e0578bcd0006117c0578bd517a2275453288491056464441387a5104a430419b865d254e473c2878ba912c6246c581445f815e000c5ea80af08be29945b197d713a9117e37e812f06d20b5c17f430fa01e036a057c30f08be02bc2818675091618d49488365172d19d6281830f08be1c7c05783370cea42145e5467586b21d3a1dfc3bf14c1140e187845f0e3e0cdcbe689d089170cdc16b90a906be5c92187c45f0e3e02bc19b8675061e0b5cb5a848b100d0d661c282d72e490c3e057867508be1c7c19b83590a060c3c52b45038cea02bc22f8359066e014c36889c70a062e4a1acc71f0a5a0cdc1b9834d0e761ecc4ba8a2909c60d623d9c71f21a2057c3688b0310262c8c7b9899889175c9443b84b306be122a3a7c2e121991cee1a683370da226744098b028ceb117c463845f0e3e0cdc33a834d210a298c343c6ad161119d65cc845f0e3e0cdc84244618cba4a9a22fc45f00062f3a22fc003126e000c39d8363869a2e72057c0af08be014c5238363066e242222fc003126e02be00180af0cea0d3422f846116be2c1c530967713a2048c0c999391f9911861a6852d066e1a1c523846114511a1e1a686870d5a2bda343c34d0d0e1b4458184d70e7a239447198d52ed91a1e39e9677133119d600180af173a2d543688b930bcf135c90d44d996462c0a22fca670cea2f3a057c003066e179c0578bcb2ae64212057c34d0a5a0cdc057873b0e3e1d3c22f871f0a5a266409181930d0e45240ab8b0309f6136457f474f94c62c2439e8b608e77299c33ac6ad161902be1a6852d066e19d438f873b015e117c57b40af8e3e138c1a6852d066e1bd418c80af16061ecc31596ed10ee220443e90c121d6207c3aa874f0a991ece88c891b15fd1cee5318b0922063e841db467596ca2f4c53386ef063245bc88c8b0312362eaa2f3c003173a171638f833707d742145cc43598c565b9cb76420d81ee2c0a100c32d231d00661b383192fb1000e00c80530006180a052c5cf00e20802001c003014a171400c8053041a299429686d100a60dcc19b8b1f2fa2135c7378a90814b0064029833714ca25d4296877709c6153c41887e900a60dcc58f90e5148d000e00c80530006298a00cc019014a5dbc2f340a5814a00643d9820d85c21be4862972b09fa048cc8981591372004c0058084814b1ddc04f8b9500321ecc05281230df21b4427e82a316aa2afc5cb8b9303a61cec26b8b2308fe16fca5a88291d2231843fd83eb09a62e3c1dd9686814b027c5ca80190f6613f40918e5f0d9e244c36899130cea0b8416b82df22be434caef921f24b6019c5ec802102ca1fcc0c183590162104c052824d041a56ec10c47f392263ecc05b8b9b26fe5aa233ac0190f661b3c48999130b7e17842fb90ef17b22e6c5cb96a91056464433a47ab8246457c869806703065b541f2473b85c20b7c8af949f10ad19d634586592635096e0d4939f1f65083604f825904b61254b7c40198f56083433a834d31021b4437c940906da1494bd7866b0ce248d40d280191a32379c0c88389133a1314682868f263d19d639d87f30ce9204e295862b2d562c8a33ac7ab041a1b4437c834d0e7650241b687312f5e204c2a38389133a19d433786cf05ae0b7c94494691d6634147258d1905d22414877481386da204614f83908ceb0db4bd7834d0df25024ba387310a4a19d42d596290e360b7c262940d03220e243fe8d04900f14b4be547f38fe637a2400c49b09de50523f9d8ad264a645a3ebd33911ce53223dfc31528f11ed616b958485b3652416c47b380062e623d4c3850706380239dc09f0f521eac1068bc70da22c0c29886f9312a027c4f4833728121c7439d8881102a451c52f80f1139d1eae04f8b950f531ea410686d116061be4a0487ab14ca65244ea47ab8e3a14ac26b83372f951ea61ac834d14ae000c1a68b99138e1b443d3d9491725180e04f8a5e8007180c04f800300a6297a3b5c31726461744037886d0f7e0802301c70b0bce000c04f8b948007180c0018ad88e730c4c86546038e16179c0018b9a88d31c1409184fb2bc25abca0a81e50a3a16dc96e4003866e582c41887e90006014c89286030246209c85188bf1176291c1b78de90e0a253c1c08329142a578422a8a5d08d207a222ac1db06de41bc15787050246126c2788c131e1a5d2c72f92dd0c2a1154a1c4603ac1620c43f48003066e014c4ba832b0701000e38585e714ae1c2c2f380030c061dac5aa46038e16) (ReplayFast.packedGroup 6 0x440c4188793105243e441290c1015e0da4583929317962b2494892a9065a4ed4035828f24123ca22e2d21b16bd140e1b185031616275488188290b8a1bb45c6938f0b0e309a2e2d1031056464441490f90a5e0da42e292930eee309cb6b8ae88eef2f44566847f0b9a4402376c47f220620ac8c888310f26209486080af0cba436c3768abb0eab0a540dd85d48ddb440c415919108fe440441290c121b619740358d710b9e3dec5bf963b16ed17162c389d48a070d8c2e29103104a20a441590c12322161c28186ed0e9f2d949c78bd28ddb138c38f865d24364aa43ac8afb06be11fc94991011572173c0358d7116ea3decb1d8b7c8a0702bc1b483630b8a161c881882b2322209486086ed0a064a4c58645038e9e000403380891ef602dc05e85028e9f11fc88188310f262f4c567887500d65ca2376c65d25522c24949847f1596440433ac06b1ae2173c7bd8bb32c762e9a2e2c5c513ae197423f89f913a517161b186751332275c29798890b8919d602980af06d25d5c36886fd160626745919293105646444eb898908fe44042df85cf0e3613e44e44603816e41dc80d45d58d161a242df862504425af413d45c58cba1c7c057847f2e262094413882b21823ea48c8875522021a2437886f30b7e189431486270b8a0f4c2e7898703760a54aac45c591361b44581862110c600cc9b14545b112265a281cf99176d111632e895a86c715141b1850309c61ab4881882b08fe122c8c88bd117aa440405b80bd0b962ed47cc8ba886c70d8c22245878da2111eca48b02888b11142a2852f0d5a111a1b1c363015e0da409786fd060653fc3688209160600041a480252eb62f322a2c9d1179a138c1a49573100d140e35689d4891714bc056847f31e50d8e1b18233053e14bc05784451dee0d245e68447b1122f52222cb5f0d5a2d8a1b1c23306a70a7c1a7c0af29fd0b56bab80af813e02bc16a8a5e85b3103c2408f99232e48b216ac09f015e000c1a78504815f02bc029800311760b6431982d485b3000c1a780af00a60b6458f833706fa1f9c875835314c2593c2a2435396460cf60298a5c85b31ddc16ac003015e014c19b8b4506fa0b5416c86c914c50b660298b4506fa591453342d58fce43acb1f40af80060d3c52b8003069e0d4c57e80ad067a2e5c16a86d7172614bc19b8b23104e1e940ba815f0a1e000c1a78913015e2e6416c80030c92150436b834f17262c8c41290c102460d4c37592970eaa0d7c32c8191016e0d8c5c88485277a103cb508dd5008666da1b1c0030dae0d3c5c984d708ea63ca1a6c30f1c5d0cf600182d50dae0d3c5c984d7024614bc1a98afd066e02b423f94610a9a63cc0af850f104a209c41880b721821e943c9819102de035c1af80e900ce15048af8b99252e2e7439480bd17225ed48b042d98c662e7216ac003069e271c88188270f4a0d4c57e8337015a05bc07886d7172502be36580028117103c6ea40198cc25cb2001c019013e2f1c045801900062f52045c2d9067a00640578b9b0116048c00c8337069a064c5859149160614ac5328b6317a21bd41b380ad06c65152057c0191736022c09180af069a064c1b490d11f860b548679065031e148c33a863486c7209441390c10f4a61443ab433d811600642458b9a8117022c16cc053003229920bcc6d105b1022e00c808b173600644ea817914ca0b865e8819fa8562d8a0bcc0af003227542718a6516c63894566829b0baa1b44235993f160503de18a8ea0811700645cd8019069a2c2c0458b0306d204bc19b891b14ca27545d4852f2206209c41887a50f2602b423d806d31d9022e19b8a6513aa009488188270f4a6682012d96914c9006600c808b0006027c5e4401985c2067c0458019032603dc58185310246064c04f8337125224b45e28a5f0b0e0094074833d02ae0d7c27d942520ca2e8ca3b955e80330d3404f8b05013e273c5e28337013e297c1a6817902ee2c0c496892906c600645ae4363869a0cdc0978369088a0e2469381d706c64d0c7d94445825e14d418790d12dda057caf843638f6a283a0cfc19f05c3022c28142df8246250c91f419f811602bc1b1809f14be0d340bc892d12520b7c0cf81931f9a048cbb682e1295e40fc1c185f31a1e2b1a1f4c447088a03521b1c3630116180a1b1c08b013e0cdc4e786d110e62ee21accab71945067e1ac950a8117067c0018937033e000c04589d7015e0cdc1b18b9d161a064c533874f07d1022e001819f126e02bc001833706c62e745868a6701160fa63768bd28117299c056852d07d22d9408e818b015a022c033806d20c22eaa1f4d3b70da22eac5e0946310b1067e0cf833707d1067e40985c5033e2054434c19301ed214e90d8b60905f274cc4889b6902b1c7c19b97cd10261c7c19b908513a5204e368819e8fe727243f9945710b1067e0cf871f066e204c1f547c58e3e201a0cfc0af105e067c38f8337102a2e4a0cfc123069a064c7e682df033e1f1481f818f07061cf2417c813138e2e4cca48a56902b135c40348139606135c38f8337100d1fce4c491d713911f16091834d0f820b840cf82df0be6063c1c18da68f673cbc64881ed1cfd078e0f197f88e9f08cc3a782e10be617c4a598db523521ecc34d82291be51ece1199807028633d20cfcfcd21120b8402a8105033d0b8696682e12665)))) (q (q (ReplayFast.packedGroup 6 0xc647ed8f29069223a22eacab312b62bda267cb611fb62b2a1b1c363069226621b1c08f1e863b2ca4f89648207040c1b184e3220620a440f90f9099e161c0ba8853324e1bac1968710899f2b3c7ed8b6482eb138c3a7929110a5040e09d83630a9205d48818829103e43e40818acf17a6122e19692c52385040e1b19103104a430438f810325524a5cc0c8659051e3d04be681df15865a1456041df90621e4c41490f900d648249da416b96025a1457f4103a20620c43c988251006209c09d854902ea0da40978939159601acbe7834902d62c2414c864d09160f4c24784cf160620141d4991d0206042c36c86c5118e077a267cfa90f4a61243f78e1a89172e9c044893b08f62ecc2428cc886c70d8c245882f13ad122e4eb89b72436135c36889cc86c7152409d817513a6582c41290c106c60a644eb92912552606432c828b139619349c484852d0a03043528089139252647ec8cb686c7582c41290c10a5e275c4cc92a930321fcc32c808b13950b663c792fd1d6105d61b480af00a666cc9db86d1071e02244ce8349011d04ee16c836d05e604ec5e6817505b20db494983630276440c41490f9099e2d7c7ed8ac882eb04ec4e89103104e1e942c38bcb160e02b41a4817486c704ec4e8419f853e0e3209dc2d906da0bcc09d867506c60a5434380af03765c4c4188793105646444ea847f0c0617540cf836305b25c4c41490f90916236a343c36d2e2620ac8c888310f2606ec14a80af0dda0db409782910e0a0bfc157982303760a5417980af116225ac39385670cb2141cbcb8fcb330d19d609d848b08fe0b641b682f30a5e133c33a9107105243e43aa8fdb159919d633a89c2899f1adc16c413b85b20db41b1848b099e1a1c14a847f2d52209c45381bb09c620ac8c888310f2620a487c8fa9015e180c2ea8f870cb2253c1ce80e911b64774a15891f1206042c32f8b5912ba04ec08b95651f652576b42955691b706ec1b68f87129e03a45b0811d0cbe44345d98f99174d229e0dd847f2d5220ac8c888310f2602bc376c47f0baa1964b9c97970e6202dcbb195d70ac11a1e267847f2d5220a487c848b05b214bc34386b786da37a4abb99168d0f1bb4565942b1565133e245836305b21a1c26741758a5e1adc0ba4687852a0db434381bb052a11fcb54882b232220c43c98829103e0db405785d50c0626dc4e986ef09c2197c4e5870d0b7e0864acf93af0a4256ea3c7ceef051e356a343c1bb015e1c14097982305fe0abc14888a712d6159c86e9416899f11fcb54882b2322122c16c852f12ba26244e999332c71122e23f82d90da22c0c99c882b23220db41b197af0cb24a4c2c3868b0b7e236cce1436385b2122c23f836d05e65c4c414883121f21e4c1b184cf0d0e2c2c05680d700da1e3c5b18ba925fe25ee831891e8f1f20c43c9836d05e62c2c43c80b7322d1a1eb898829105646444138fa90d5a477448f86870d5a2bdc9ba906315fd1a1e1b68705025e0bfc343865f160255743c74687a39e663c57f44cf85b2122c1b682f317a20b64245868686c70db4179836289170db417980af00a61be4368940931f6250c5818525133a135c356848b016e064426284cf12824ddc38d496b8b0225a687797390c3a18441394963823a54fa4aec9b713a647444c4495b86924c1216cc54905b1221633e888492ab0c94aff478980821e2244dc39f1135224e9d98892911f223c85e487f899221fa4a7c0af2a2d1136029844c85eb0c6417a457f864e15fa2f4c0af0bd112f605784bc929302bcc5d4943815e3b72490c09f2b0d246e36b8dd8921702bcbac4909813e4afa172c0af05c90d6e057835a86ab02bc1aa4357815e0d5a482c0af32a923c6057995c91df02bca3548eb815e5502474caa905362bf20d8c2e70361239e119947091cb5bbc95b48e38572612a46ec2b91aed231e24d998c913f02bc44f489b907226f2449c839177512a605784a8911f4eccada4121894204820a3c039028d0b5e16b8e5290ff12fc38d487d8df6471a001c003270d21d605795c490e7000c85043d186ce0f42436c47d30f1216615c88dc902b14d4a23475597125b5c55d46ed9fb65b5c5b04675941a47444c9436393aa1ab44cc42d986c6151416c45c5815e1954ab091f28a8b65243da450380d60cb466199a91a3d0b664e883630a06440c41490f905b219d42a28755220620a487c852f06d24a4cb6b8ace8a8b0b6433a910310621e4c2718b0d08fe122cc1980b7017a01b45db8f9917550b6616c86cb17a50b6636582d88a0720544eb870b0dd61714376850325260d7c88245038e16171429785030a89171632e870b06d21714424929310564644ae58988902b0d8c36589d28eab2d9497f87b48e4f11fc2ea4675a2062094860865d254e1c9c2879103105646444138fa90f4a1cd48e7847f11c21b5c5818e1b309202b43f842d9a2061974415919110621e4c057847f05b219d43aa8aca8ceb440c415919108fe440432e867485b31974881882b232211fc344862510621e4c2718b09091660cc05e806d0a822ecc16c8ba69027501c58147b58dae2c0a376c65d0a5e11fcb8993371056270456e89868b8b2664281c65d0a5e274c056847f2e2660ec41580b7017a46444e591cf1f3227221b1c50306c62f320c5c0f103150d8e281836313a22f3c27185870b8a) (q (ReplayFast.packedGroup 6 0x430459884cf25224aa45948659051e5cecb428b268457018c09d9103105243e4271802508c22cd49c8890d04562d92230c13b120e04ec8818825218200942238587334a4c5c58e422b8b0e2c0a031c13b00c608ac4838bcc845704ec031822b120e2f52115c47f00c604ec88188270f4a03bc2e2882b23222094860802504561184585865d0b062f443bb8325052a3bb22c1d103105243e4271939116c604bc41387a501de171458586fd2fe20c0cca48b0310020a547ef903d1b323654c138f8688c304ec483806284570d7c1b4844480c70094597813b004a018c59a8b3322062094860871f08c22cc2031c13b004a2cd41158369004a04ecca48b031666009409d822b025e1bf4181880103d613bc24d84d300c6608cc82870b08fe440c415919110621e4c41390a3104a430429786ad15da0a542e988f711e6197488092c90d121c9c2c186f10de6189c0de85631f6620f405b8f410bad174e19b90688b8b0d0ccd04499893636b2138c849105646444188793104a430423f88790ba907a64248829103e209c85184e10a5e4a0c0f488c50e1a1cdc0b582e90b4a1614303884b09321dc209dc02502760db4c6f979304e217144ea89d3200e26da2e2c13b004a64aa2c3c12f06d213bc37e8efd02f32004181413b93ae161c09d89b704e205e44e984e1109258bc41441798b8a27442c389d7027605e436489d482f3275c4db86f50ba62094860817924e9174e27796a908ae11d44e4891d139517162c389d7027626dc2979888827709c401283690b8a274c42488270f4a45ac4ea85d313a21914bee813a8c8b14fc097836904e21524322815f21a206441249385011e0224abe80390095191629793472fba26622e9c2710b8a274c8b58849105646444188793104e1e9441290c1025e0da445088a50a5e11fc2e985d5a20219742e385c1317a4a9a2e9d34725b621e22e2c12f06d209c427786c90dfa275418183470e3e48a44e88efd1001161e1388547a5722c0a287c0530d921e9a281c0250cd9133ec0c8b30883711e42e593d685c3440c41490f909c64e445b0985916c508ae8818825218208ac58e4271804a26a2115d0db166905e61b389d6827726641a189a88207014c55f4025804a014c09d8103138e2d54a158b98820700940818053138e014c36b87a68207040c0bc8025045505e609d802500a62e645cd9103104a43040bc80af0a922e7494892a90cba0a3c5cb819b1c3e38140ef8297157d08b6287881484571524707417982f204ec0819949165505e60578549004a014c57e81170d2904ee0bc8102822f014c1a48b9a82070ed4012c13b022e0a6c01281bb0b8a08ac012813b022e040c11682e10a8d08b60dd829b015e17cc6378e6b2b3e15bc37d822d0836001c1188270845704ec1b499b3004b02bc09d8117053600941a7822b0d96133ca158b090f9a168c9218ba6899f2bdc05685a324862d5a115c6d9133100962a381031616045c09d852f0456140c2f986d121fa2c0c5b18025023a02b492f924d0b4611ac0339829175108ae585829b015e0da4097982305220fe44a080ad02ea168c5da8ba90cca08ac2c081c30c8a38fa1fcc2af337d045e09d811705320fe42c397930c961b2c1a786d7160617544eb852f01e25e8426788170ef64bfc9da8abc8b0f0fe409d81170532040c29781c50ba666cc1af836906da2ba45c68587023a074c7ed93ed0f2e30443e7864d217e0bd46134647a1f23f6a2e9ca11115e22c41b68930838b02bc2b381c50a8b191ca0b43f98ba6151409d81170ba60a641a797dd06be1b5c365854907f2274c4c489b727d246d22e9c1030ba60da433a85468bab52aca5a86a28ba704eccd981168a8f040c4ea450385c2275208bc1030276151c37686a50baa02bc09d81030a06151c37686a50ba65e4c4a28acf015a168c1968bab14120e1c36b87111606045c8ed47118c9242f4447848f115a39c43fe81908ba71a945ea8941127a0db405685a31262174c5d446ed815e1bb42ea8545220620c43c9852f159a02b416c806b0f362ed4066963b17511bb64cc89d50db305d44e588a3111d1b161b6838c8d4b2754bc989d68a07151c05786a50a062aa41968eec8a0702bc08185470d4a151456680ad0a051a96a7f89890e7e26da2c3cb8d062a2ba22a3c5870a8e0db45e9810306da1b2c5ea4587820604ec2a3858717a20bcc5e945878d962f544a0893d2469151e08185470b0e138c33a86cb159638945b04687b356023a33ac4e316c6389456645878276040c2a385870bab151458545a388ae515cb0a4587815a440c41887932c2a161c2a28bd08b0f1b2c9db8ba88a8f040c4e986cb13a91366057838e82df02b41a4816e899f2b9c5c5831503a60474035935b27da32dc2358475181e193460d85a31f310b663308d7082eb02f423a986082d70d24b058829103e209c85184e10a5e1cdc790870c820704ec057810302d60db49c2416b89b2138c09d8103053602bc881882510524304267858702ea0a141af942b16ca4aa40b58659051e3d048388b56850b214c5e9416ba206209486092a930324a4432c828f050a3d0416c834902d5136626789d7136e1bd41b39275111a43ac41786d109b1133e09d810306c70a6c1a74103827602bc2a4805302060db41c699b30d6e151c1b19103105243e42c384cf0baa) (ReplayFast.packedGroup 6 0x2bc414881f050a143c5b286ef118a0c5ca6d8ace8a1f009401e81930246452458184d7025a02bc2978b23104e3ea426a82850a1e179c2a394db1599151e18b8e188a1f2c8c41390a316c64a4438f873706be0c3c1c5829915ed0a161428bd089ab02bc0c990891f9a561c1c986bf19e2342c25444ad966a2d948038bd488af2ccccd2929082e72d8c8b58b1c82b70a6c2f998a702b5057e8a48153099e00444a794b10ad20adc001415b8246064cc0b908929b664c42f9932b06b655d437b94cd0b3e068c13585810dc61a8c30d84ad087d051e5b08b6321262d92096c0250326057c091850f028e0a54807835f007a5e6470c8df5025a056c1078209207e374c1cb82c7046a43a40b9415b825a0094287819302be051c70c835f2f320a54091815b02a613c4a338b030e2665f468080ad15d904b6012850f028e064c0918295201e37d4c0b914916062c8c41887930c3e019c104812d09a905ce2928aea828f0094287845700f601d403381230326605c01e85512b6605cc0a385470d0e2cbc2c18b0309e256e40ab810100422f2c5e78ba526aa1bac71d8bb08b070b3c5e5414782e6009409181930aa2115c01e95430aca15c42dc85bb028e055c27886e08aa30094287845700f601d40338123032600f427e908902e643a4940943b0a8e2d7c292ce191c1a0bac6f14457804a064c091815b09e2187c5814173804a064c057839282bf0094091850f0326605c0c780b708ae0a540af806700f613543c8882b0a5e05cc2a797131d71135606680d5015a11fc23d8b1082e700940c9908901d214940b9415f804a064c9b5815f09aa149619b838e88af140c0124173804a064c9b5815f09aa019c091818f016e509429781730a4a1e94413855108ae2e7c4b0895f2f6d135601281230a5e056c0a984d501d241ea287c03d004a064c09185c50b060a7c0c38c590d2a3864287949f0ce9160e32285c5007a00940c981230b061752343c03d0a8e2d7a2eac15b02a63eb427890e90c02442c0f085d48c8b171401e80250326048c8a48b030c8a527c343829f030e1a5670c8de318b207d42878e2c8d0f00f401281930246452458186450b07527c03385828ceb32ac0ff8e2c8c8b064c30fd70d02a517566658ab31bf227fc6eb450f8a1e18022e2c0250246064c01e84fd07623f3403390890af6160e2a38b5f23ca2b222a3c0250326048cb89847f1062151c9be457b853e38646f1940b1ba607b40c34547816e375c6a7827f10ba3792292d71308fe4dfa287d22528b23052281c1930721133e0ab84fb010a002401d894e888f54f458143b1a94e6764ace4397ac6235ea1cacc9d1a6207fc6a341718df648c201ec025032643442929059004a00f415c854703260da4a1295b709e24cfccb68209072100f6012819306d200f4170996d03260da4a36409ba8ee5134ac2403d804a064c0918369031e02dc867942530461f0486880630e6a00f4adb805d02e2452ca9e809b072a23fc44888fd04e224020b8c52f004a00f41b48193284a56dc091988f0f82018c39a818f016e43440af8b0309ae2c8c41387a51f520ec4074999b02e2129c1c5839720020a5459780ad11be2bd41388af28763064c0918369031e5094832982302ae561415a857d28ee5e3201ec549004a048c0c9806306d2063c05786d712922c0cb86803c85c3064c16a41df8326048c1b4818f015e2524082803d82ae4ccc0a984fb0606552c02a8209010a0a7c01e98cc80c70da40c7942505aa0e441c7988f2b6e0d6c14a9000804b0094029806305c2077c077910310522e6440f90f9258d0b86012806300a6077c28789071735077e01283b4837b0ea420240638a060096012806306da637cbc9812b027606f482c82e0837b04ec0128063037a0db4c6f910303be03a41d841dfaf260db4c6f9949160604ac29e81df28110ec641490f916625ee458e41df89861bfc82141bd804a64ac031c1bd00c604ec27180252206209c41487a5103e43e40ef80ef2722171457b835107624b1c5b043b18d922c0c08883b132fa36920efc13b220620a40de8063004a133c0ef422b92c6074417a41df8f862cc20dec063037a077c09d80ef06d214bc88184cf104e20a43d290f933364e14aa791fb159506f609d81df01de018c88184cf1052207c87c81bd258e2f4a0dec3690276077c03184cf0a5e009407791031052209c3d2999b0baa608c2c18295025e0a44415919110621e4c87c881f088e4b1c5e589390cba1c9c0df81bd241a08ac3608581082a501cba2857b1b1d1756881882921f203bc8fd881f258e2b2a2c1d103104e1e9407785c5105243e440f92c71611077e03183690b06168c0ef45d3a7c659546ac45a3a70a0a6c3d141df804a04ec03184cf0b0604bc1b481df06a2192c14c88ad11f60644ca4861f0146204a0efcb352206174c5768549015a2cc455585a30d0e0b6459381df016e58d22e9c74715d9160e09d8063099e009459a91031056464441290c10e6a2cbc23f8583166223dc47985d48b0711fc88188310f2602b443c85a3016e02f4b1a8b26899f1b24223446180d63dea115c677028a04346cc406380c608ac012813b220620a487c881f166603bc23092c717a1118609d9103105243e4271939116c6161c223422b827600941158461166a61645e94461920e440c4188793104a))) (q (ReplayFast.packedGroup 6 0x129cb8988310f262094401847f1d92197c05e8175081a23843f880d282cf00f40298b9101522e645cb80f992322e3a075c03d00a602a45cc8b9701565c4c5c9882b232220c43c98829103e11fc27080250a92498407480ed171e03ac2e5928b081e019c98c82852626650a076cb971732245c489812301da577c5aa91e9157d03ae5cb8b99171e125415340ab82d21542054c169007a014c4898917173a02a45c986c9126600f40298b9702d22e7401280a917261b440958b2517360d1cb898825104e200cbb98913122e1be40918ca110720a3c24c83cd23d502a601e816900a62e7448980a90d962c94c7480f92eb62e5a054c03d02d2014c5ce89171226009405489b925722c92054c03d00a600940918b9708fe5c4c95c8831164a1e4c05480ab17220de47cc40ab88fe6114033970d1f5d02a6029803d172e5c4c412880317362e3c147840f00a600f495c8b252e26135c29788271f521ab457e82ef157e06ec25482dd00a6009401e847f25722c94b8988310f2605a45ce837909fa0bbc55f86cf0246397c41487fb104e428c7d4882509ae125c48b89151222244c297854322be487c03386bf1f66035c06a925f0c424d5c3d580ab015202ec075816d02ce0e8c2e18773100e182440d43799226048c05b854701aa03fca9b42efae2620c43c988290ff611fc26b852f00de173c0b980d52d2e0f92147cb8f172e4a645c842718ae615e43398e5483d314bc029985f15f905a601e802500a6244c0f4828f02d22e4c1d7827082d30a3c01e805303d22e642979455104e3ea4489875302d2245c8cd8b2505de2e44138840f1a5d09c601e805305de2e445cb828f007a014c0f48b9912261d4c0b48735122a24447cc80b704e10bbe297850e851f00f402981e9173214bca2a882b232220a440f86eb12261d4c0b48917004a2e3c14786d7164a57ec55f8379172e0bbc278853f0936048c41c840f1d1219242428e97087a507c73b83410162058c01085a700ea0f34878806486f32e3c23d9048851f00f40298b8f03d22e64297945510564644489875302d20a3c1778541277a19241bc42ef807a014c0f4852f05dd0a3e23d8b9920922e5a0f4c03d00a6244c3a98169089200f40298b23104e3ea40f48b2501f230720f4c03d00a6244c3a986cb02d105c632e90c282d700f40298b9d02d305a401e817100a62e6c5cc960b104a43049548025007a014c8b58b25021220c43c9929106be138448b84f10936048c297921b0a1e0a3c32e8b5517222e5c1fc91b717425ecc033853d090a60bc916416982e200f4297854300a624544888b9b17322e4cae4908510c61384375960b22d64a4424b928302d2209441388290a224304851881f25521cdc386816b0c1a16940f48589108e1f242b182a910390ebec7183b285df2e645c7986d172105c601e8053173a0bbc286802509fa00f4091852f00a6245c5cd8b250e3e4ae41a3850f17262e4424d858316aa486c26f8b8f0be2557484e866502e21bdc1d74583893600f40298b9b004a13f409186fd243a2e3c26f88068ad3137c44142ef8a1a0bbc2a8c03d0c090bbe368803d00a62e6c5c98b2310621e4c41390a31f52135c012803d024614bc029921b16aa1bf48628b8f08f641a417795a68a8f245c09180b7018202fc010810520ee457a287c0bd17011436286803d00a614bc5ce8b9b172e2c9438f9713068e4292286c053004a00f43688b9d17362e5c5c9971309ae20ac8c8847f243644045aa85bf23d912be369864b0d82354488f870324a614fcae1849b2766208405182591cee10fc0be84af26950ece27d8893091e14f41d4889b08720eccc8e834089b311a46f4445589e2126c0918705323e37a422a9414899f0dbc1fc80af03760a5c14881c512d512b6832934f031d115e2678152850b0d5c00040ed89f6048c1b78705315a0c0cb5781232bc203b40ac41738a9611e42e7963c82c31b24089412da8165fe201ec12d007a1a14012403d825a5e4c01e802502e605841428b0308ae24bc48190d91279115e0c98123326a1464bb7979306da1c940c7428581f20b3c930847f16bd0586012812d2ede5e4c0c9812302c223d48a4856c82c305cc0128193024604b41b6818f326a1464bb79793007a14bc1428b1d16662cbcb0586ef23a220a440f872502c263845814285804a064c096836d09b105ce0128193024604b41b6818f326a5dbcbc98bd117961ab4b89847f161220c43c98457127224d40c98123031e02dc057838b05be061c27d80d500de2e9a096c285025a00f4012819302e63864256850f061a0c8c2868ab28a1f2c7418b850d155512b60c9940f095a143c5b08b0906865e641b38bd28a1f064c70c8fcd28423e2426ad4831c1912b60c98123281e403c47c8b3111ea2bb48ec8fcd1f1217a431b966888af14640128193024624d42878b3082e70a1401e84d5095a2124414881f09c200f422b934102e51356012803d025a0a1426a852f16c22f4c5988bd106ce0d1c1db90688a1f4ae43928b0289ab064c27e8fcd2842624caa185251c0a0a6414d835b10b22c72142c12d007a00940c9812300a602bc14291211c32387c603829b201e37d426a8e310d261a5ca558e2f1c5a378c11e81f511d1135614082871bc6529c6a942858a5e009401e812d0326048c8a48b0309ae2c8c4138fa909aa) (q (ReplayFast.packedGroup 6 0x13d470c8c59195656740448de307f607d47164391862e074e0e990db06ce566cc358888856f4fac954420d84d2034c8588b03041a0adc078806b1af632ac82791ae856f26dc04f88591c320c5c4d489d309ea517c29282db0c190836523820d12e909a61348ac7004a0adc13480d312da288c509967714490ade134818706da0e42134c0d304d20adc5ae42698766034c13443b381a60ade012854684d3386418a89ce8363074c0d8420d862a38620a3c32d0b7504b687c96d681d70ecc54b40d381a6061c33a820d01a7034c98080ea81a703ac3e0812d028e009419b84bd028e02bc075898d29ce034c1c193f6828f051c5ae80eb025a051c134981509fa048c1d886bf056e1492134c49909fa517c22a80d32ffd051e012812d94ca051c075826909fa048c8448fcd07620f441c1812c87a300e40919425031e419425680c1116a502c28587b284d303ac0a384fd02460ec41c7835f14be03ac7e690890072561c296961714aa2d7c222847f0cba22340b990eb14964ce4bdd8b030752040446388b4828f5dbc075c0eb024e018a075c0eb013e19140a38b6101d6051c09184f725de56e4134835f17a22f4c37a927511161f1c1e893451765051e07584f712420f0409192ef01d256e4134835f07621a545af85cd16ca051c3434695862e5142134c3c104d200e4091997f244e5ccc83285190026030ca8980848d0f2c0cb2b91a681d703ac106c5d5142903ae075802516ba03ac0128bc5062e03ac343835f004a2f1c1b68bc909324f6c1064687804a24b449482df03a613ec3b58ba281d7291c531831703a61dac0758a588d0b144cb0c4675813e0e4a332c3370979191e19195b08c8b061c1c9461f9ac2355c0f68d548c1b378c6e981ed1c3118266f1964b1aa5181628e920d0b6a61da2a2c0f5242906fe2b381bf0a8911a60e984688b773df42dd88290976559a2fcca5f14c6291c8038a6487472f145e489cf07462d722f4c0250931179e0128bc6895f12bc50e458388aa160c5e345d5804a2b1a2e7c4e309d22a5a2e4ca5f14c225d452385c589c63f6c87d96be8b871bac2ddc4e10b9a407cb5f45b9834a06a432682728b07273c4308b2c851f298c4ba8a67051e28d22aac52d2c164744414864712fd15464c284e327ba3f6a2a3c97514ca291c2718fdb21f65812297ca6314ca291c8038a3488d311a474a451186ce2f22286ca470a170d9c53344cf939e2f0c5ae9055178912be54d8a99149e0ebc4be449988aa01a2234c83b2956529c75b8f0b050e357222acbc708930d1c59643b3954614b41d98980872f0e5c034440d930a2a344d88d7087d7197454a41a1834232aa1f2cf950922193429c86a6879b13748a343b394a25b7454e43afadbe0d9c3e9931687475b7c1b387d1111249da1bcca53154e38944c142ef868e01a2147c6eb051d0b3e570802514410a9e5278a9520aa25f2147d62725f505e637e8178850b10dc1178438845b159c2b7896883d340f47ef816902b107866e382bf1b9106f61b598de82eb11e42e5924909c217220b5c28902b105a60088f3e82cf11fc03785cf02e639741f240ed862e599a075d7bb03c23a82069d40b066a054a054c5cd0bf1009607680d3015205a401e852f00a62e645ce8b25025600945c8866b25ba2d540ba86ef061a4f62012c03d00a602a4489802501d6034c0b383af171d059e054803d00a62e6401280d301d605a45ce80ed025621244128803122e244c1de81671736190c257835482cf00f40298b2501522e648b3850b1b4103b6029803d01d6009436b80ed122613c424d80d30152048c5cc8b9b09c2582c4148831103e1e4c0b38b9102ea05ac5aa86ef236a2afc3f5806700ea60cca1d8afd052e4c242aa416b89e2126cc5f845482cf02a401e8053173203ac01286d7173614bc076960b1052207c270810909e2048c0b38b55236a2afc3f595df00ce2e3c97583a10a7a12c20b3c9130212136422a40eb815200f4075816702d648840298b9917262d541678b2482d7059c0548169007a014c6008bf11f562cf20b3c0d3015e03acb3a80aa81db05a401e805312b205aa075c0d3015205a401e802500a62e645ce8b9317361384b0592b93202209c4148b2501d21e9440f87fb01d605d40768afd022e08b41f540ed9732059c48b8913024637a4267846901d905d623d876681d700f40298b91007a014c23a80a917322e6cb0588290ff6207c5c9990101d24ae459284e102d22e740698025017a07a4075816796aa46d455f82970376071443940ed971e453c55f40eb922e244c0918de9099e11a455f9199171d034e05580a9007a00940298b99172e1384b898829103e034c24d84f101da059c5c783c501d63c34592934116a9059e01e805301562e5c0548b992e2620ac8c8852f239e1964c56816681db034c01e8053172e02a45cc8b9112322e3c01284f12e2620ac8c888310f262094401847f0cbe02f4c22844f0d16019c1dd85bf037903ae08480ec81a700f40298b9701522e6405597131052207c4138fa909c2245c48980251726466c59280d301d62e3c076810501fe169c7cc40eb807a014c0558b9701d61ca40548b992e2620ac8c8852f239e196496e816795ca2d52069c0eb0e6a00f402980a917322e5c0559713104e3ea45c98829103e1384012852f1722059c1e980ed01d2) (ReplayFast.packedGroup 6 0x2f1402f80af01020a541b6838b0326026c012812d16ba2f0c4e786ef26ea047418c8ba322de5a4c581405f813617a4c95809b00be17a2069c367262e222440f90f90fa208aa02fc081052a04ac069805f28121bfc36e40d3813600942c1808102b6034c1c282951c09034e04d8025025602040e987650dfe24b414a80d32afe1eb461c814b2ea9074e5968b5d052a2f141868df882b7026c012844901020a540ad835f1249056e040829503260e2a069cb03165a54245e2409b81020a54069809b0376056c2f98e6b043201640e9834f24ad074e14a85f31695056e0ad8081052a0d3c04d415b94be09a40e9815b148e25d437a850b223909a6040809b045b0a540c994ea82b7295455293bf1309026e0698081052a026c2f9815b025e0da49db87c10b0e5fc47ef971500124c0a0adca5f0a5a0204069809b0be6074c14a815b045a0d7c533871f076e1cdc5238625262e1aac446846b31b508b6aa9833714ce1c7c40384e312e9056e45f815a8137297c0e981ed0a5e0da409781d301020a54868818f20ca433ca12838b066e0a3cc1187251606299c38f809b01d253c204dd823013642020e9c081052a074c05786c483a7034c9c5808106da03dc2fc8a3481a7297c0698081052a074c1168a6108fe1f04385808105ce07ac119837314ce19740b38825105220c441590c10ff643e43c991912592440434488bd117225d425d84b3096e1bcc37886270c52158c3ea883d0bae53dc0369615237a443405c83e10f0a0cc2116c12f00c60d3c0f6c193051d074e069808103a62324116992a83a70204069836b01ee074c14a852d03da02bc0dd8167106220ac3c99191045a23442708269119908b61b5812f07f206ec057829130460a54116896b0ca6141a134c47f0e4e1964bcb80b727fe029cc7941edb256034a0e9c36b25ce0a540c9993501ca0e2a069ca5f01a602040e98a470a1607b455086f5262e4474446897f21d6042cb8d8a7c83db14b4c448a6683a7034c523850b03a62a849488a9c83a7020414a852d03a611fc77681ed266e2a920f6c31912e9074e23f852d052a064c09194eb0a16605c77681d3154a1af453f86f50ad1074e2969411061a291451c871f1a0d042e03f8fcc81a7297c5308a4701020db407b829503a6298c23f852d01020a5427086ef0a9a20a440f9341146a034c0dd80af08fe14b4270854d105646444188793105243e440f86ef0e4e180c32c8f87073a253c38680e9021616fcbdc98a72b3e55d4836802107963e7a0e9c36d0a0503de94998de81a72c0c29881bb052a2c0c6e795750b7e07b444f408181a6065c07b80810ba90716847910c81ef020450a40eb908a505a040c0d301d60cdc04f80af07120e14040802502f264acc6f80f6810303ac04f80d3038a04cc1c28389015e074c134812f2fe23f7c00880092ad60204a934269826609a20e9c0eb015e07140e9999101a509a62a38a5e838b034c0758385015e0cdc0e298df04d1071607580af066e034c0e2826982f2365a0e2c0d301d60e24057809f3256071401280f6838b365c0694179804a01a207bceed0c8e2f12075c0d3032e071407b8369025e1bf418197f101d6034c0bc8b0306f203c40358289207a328a07bc0eb01a609a401e8bc7007a064c1bc806b16ba0c54669949f075e03da134c0eb007a034c0c9836d1be22d743df89ce841b1bec27c96f081ef281c63180f7170d071607581c5007a2f120e2c0eb007a2f1c13480eb007a034c10682990b720adc1b4812f093207141fc812f06d200f40c9837900d60cb4c428cd31dca31ac581808909da24b470495e731ca3a342c08eaf0516187477542b784d203ac01e80d303260e8a106c26901d600f40698193056e0e1c106812f06f201ac1968cd317922f0c32e8f3929223cbc18187071d4209f482d8ec286f300f4190c193139d08369ea820d170e281c82a8c22841b0c841d7832d09d208345af432194060e444df42b7807a53fc2674269825a03ac01e80d303261adc26741ed81d244fa075c0d3032e03aa0b9c1ed1969059eb54960508fe138c4bf40eb81d609a415b83692aa6297c5328369025e059c0bc8b030a62143c530865d02e625d452d8a592c7611820b3c16713062a6454f8aa3065a170a0b3c16712fa2a541f58a970b9e0cb42e692a90dd64faa0b3c52d14c625d4a0c8a6081d70adc134836901d626145538a9b09c614b4b0288290ff643e4aa9898509c604bc550840d08c25b5c05b8aa503221bf428f85230606059ca0a84f915050ade15b819701a50ade52380eb04d212bc15b829908d10ade1bc852d056e29545af89730cba35c42308173149a02dc7cc8a4a856f0c8415b43799306138c1bc4321875e14b4c44897e856f2a9c296855081d71adc07542a79d063cd40fc8ce481d74bbc134836d025a03ac52989831532171454f412d85321b12075c0eb20d65ebcc6f86590da22c0c4a1853114be2c8c41490f9025a3f6c45b8b5f0bbe05cc525412d912a25fc2ef817312f103ae07582a72c1614b42aa882916be04b44b942698326034a106c5cd0cba0ada069c0d3025e018a0e9c32d06422902069c269013e191413480d303a6083403583b31c320cb45b0420d8362074e06989b7041a09a449080d307a2074c4e843d19f7e13d434241d383a60c5c4e941d393ae074c4e943b3a4c6))))) (q (q (q (ReplayFast.packedGroup 6 0x59a0d0c1072bc504ee4bf8a3f15420d14be7412d813e199452f40ef96be11e452540cf948e2b9452c40a98a7e570202fc36b00be03bc0548351019e1b2437e8b03025a0a6414a83870d9604ec088812f06060bfc1449811011e505426084f90d8e3f7c0088009028a3e1ca3e94d1265a02dc0d081df24d26334235911683bf1e343c88fa910562c8c4e797a1147906860d0886332fa0ada0d0c9cf01ea0d620b5c5910fe904ee36586fd09fa049cb9283030d7656840b5412d819e017c1a894fe824b14749f2920c819f017c07786cb0152033c1c3829505320cc402f80ef06a21954a0e872d0e561b243639421032604440968125041a120433996f70bda077ccd287991ecd0496a108089011e068409299a51e5e36cc6708137139e04ec4b841259b3a04920d0c20104d2077c11599272fd104b6a1086c70d9214842a08271086e10f47fe932f0bda13e410681df241a66943d988d8819f017c1a880ef01520cc40d085b903261b2c3648b030222508409681df06a2192c36386cb071a0d7c85e8541217e4ecc447871d0a421cb49068e150bb2505cc49846b0d4639cc32c85b71cd2029cadf94dd00ce1d64445888d0f2243ac0678b23017a2d0a0efc1df14890686054833100be03bc1a8838d030653840c9818106be150432a86cb283a1b24088851d0e3a1484396872b0d8e5084096941724b606942c0820d10fa3fcc26098cd086e029cadf97b108d607746fd80650cb2019c0d0875911161e4406b41a18342077e0128b4c8343261452a8a4506163bb2077c0a9032e03ba0a3c06b1625045667d890881df077c0a381a106d2017cbee8bc30342051c1b4982300be04bc8a680ef0d86045414883512fba0a540dd8bc903d60ae41b98735046624b432e865104e6416c77a8f071cae0d2c3d79660822b0c840d0814700be0da4bee812f0152064c08a832d158d04566428ac700d617346698f35011209741fe95e681df0c840d0814706d2608c02f97dd025e02a40c9914d022a0a541488a5f17920a3c0778325165903be52f8bc90dd621bc5e4853f09362cb44968ba30cba03bc2768eeb1b22405c82d86730ca227ecba28fb0851f1bac58193291659045619081a1028e0da4c11805f2fba04bc054819306a2263c1478a5f190a045429f86c1326e13b436995e7070b483435c4321828e0c840544147834200f402f83692fba04bc054819303620e74530805f06a23df441488311056207c3c99191028e1bac0c38a15052a06ec1c241479efa20ac8c888310f2611fc02f86c330465f748a6835111ae051c5128295052206ec328872704f626c405380d70ac258ec420439d807a0da4bee8a61007a0e4451a8f7d1052207c270832526d90e4601e914d14cd0e1632e8726834306841b5c197015106860d08b5d007a291a134cb87007a2952100ca07007a26120d0c0a9032e06840efc39d178906860d083310632077c10080a904d20c6477683872fd909a618c8c2320aa3bb414a8ae283bf068418c81df04030a6477641df834200f40ef820114c1077e01e81a10662077a100c4e9332d077e2748aa126ca5afa0d0c1a1139e06c601e89748343064c054c05f06a20e3c1b4805f06a202a41c9908d03be068414a86450402237459081b1135d0806365805e83bf02a40d0805f274200f4a0783510c8a42342e441a180be02a4be184fd06a20e4c14a940f024642241d8857a830f13a410040a981520e145e281870152017c1a881a0830f02a402f8385291a2f12054c05f06a25d5c0c380a900be0d441c2940f16be2f0c29d93c70c8a56ac0448269062e334c03789ea830f02a402f8385281e52345e140a980be0d44bab805f06a202a41b5805f06a20e141c880a983be017c1a89793070a503c0c3853b278e1914ad580890c0217340548ce500d627120c3ca07030e2e1a0efc05f06a20e14a07948d07460da4c11838b052a65b449681de8747017c1a88385291a0e8c1c8c64507222d721d1d48d2f262f220d0c53b278e1914ad5808903410e161c283a283bf04bc1b49065031e50940ef90d0874700f402f940f14c10e161c2839d807a298a1c2c39d00be0d441d1836907160a54cb687b500be0d441c243a3873a1bac270805f06a20e8c56f835f2d36493a1d1c4e1007a566c52341df8c6a077cbdb439d807a017cbc98a66870b197437584e108fe14ac99c817110560d7c8c8963915bd0dae1b5837986be0e3a1b5c35124ca11accde864486632d2402f42b7859a39b2147c70b0c02022455b898f17063342134c133045619120b8c47f02e108b67d483cc845707ac18a806b22a907e67508cbd03f238f20c3d0550632061c6fc4081afaa3df202fc08100bd074e0cb867480bf017c2f38a6483170094532405f80be020604f8081052a065c1c9415b8bc25bf2096cd9d1e520496aca8da481ef66e438d407980f255ba069c0750249026e51f8a4514824fc451c405f8136017c0698081052a03dc1a785e881a7020404d805f004a04b411680f70a6a2d740ad89cf0bee062c08e8e6b00ce034a0adc02516ba14445e489cf17464c5c0c5811d22ad03de1b680f6825b026c012844900be020409680f700d104b6012844906da01a2069c6d1249a2c0a02fc081052a017c05794ff013600945e2812d0136009402f8081052a2d745e4822d01a6273a096c09b004a) (q (ReplayFast.packedGroup 6 0x1d4c2808a590a1a47d2067c0cf160621a451a40cf803e298429580ce800b1524091801f05fe057ca08826915422a0c0028a45061a106c294852b088d001600281232c36041422b415f8e16048c00f805f2f260c84b0d810502bd0c8609199350a3254f4bc9870b0dbd0bfe17f8a670e165e4c1b686df09e20034a2582de85ff0034385812300be02bc4348b0305fe5e4c1b6856d20ca1024a12838b2f6e0a7c5cf947701d2498217fc869160614ac00f941115425dc4541413f803e291a05ac17114c1003645f80250019006e1a18068801b00341a2813f12590036196891700be003400d80b5064219c41cd839f0af215ac29e82fe865b014c45f432186420cb42be856b0db50c861908345027f19c429d813e868b22fc029891686730f5c66f433190620c7419d9192865b19c49468321917e0094496431b80be0d6a187c12b124d0bfeb778439090a195a170c4fd208e4b3213bcef304ee06f216ccef71d6e08f478442d5885a3e4a13cc27910d606f215bc4e1182e582a150c76d16450a662719709125620a2147c4d70a56153c41887e91cde65f41bf41bd94520a640de8a2900a62bf43fc8a2900a60a3c98081bd85aa06f415b82a10dbd0ade15b8b0485ab0adc39a98ce856f009451441bd945206f414cc025160906f65148b09053206f4514805331562bf20decaf7037a1dfc15b939710cd0ade59d8998853328a414c8053056e0b5457e42b7832e2bf2150c4a3037a2c2214cca2900a62bf400f8b04852b14b4aa6428faeba2bf2144c71f10f509c623a84e32e6e45ea115c47506ca143c28084ff24fe12dc95541bd837a620c13892ef04562bf2138c289318209c2144c2890efe630457e832b2a650a2614498c115f90a26029896e84e32bf40298a308457014c51441bd96062bf40298a2c83635b440d88e85047a391a0d8c23504863b5a081c103142906864ca8b988317254402988ca813725644a6865b12a102167f3973080c7126c27881272bce018c093849b09e21c1c26983cf013602140c586d70ae256840ac418b8e0e049c278849b20ba0c0204dc18b0e0e15c409386d703b60a44180809b070e56848a5409b83161b5c2b8812705221c1c0ed8301036206f410781a1052e0d7c278849b174237a4ad086c9013608a602980251729026e33b849501363a641148e871e720b2c6df422993622e7c1f541bd89e256848db41b1824e1c1c0ed83010ae21b5cad083c083431c1c09381db060213c424d8ba10ae21b5c1aa81a12efa0ad20d0c18b05421774383812703b60c0414886d7248207ac278849b1742068432482a10ae615d4321835f09e2126c26983bb0b6a14fc27884b10542246c3a886a10e3a11ac214886b11d2014c515927f146106860c582a103b6246c2ee821d0e0e049c18086d72482052c304413d8e0e15c409e419faed23c2a0c5c12709e2126c82e8707024e0c0c2b886d7060256848a584f10a7e12c424d8ba127ca134c2da9719223e060caec91851d29018e093853f00c5061e2708338828f05e450a413b86360c7c5104135826a090c1208cfe826b33bc1238dd080a3017c1c18dc50f5100f63a58458803f017c01e8a2900a204d41b485a3007a298401e813b028e064c0288135025e0da414885a30492007c531865d0a92061c0c880b712ea11fc7bd856111c2019c1238000830f22b43128e06803f0da4c11812f00be1b2c68997f10d76604415a8017003e058ccce907d045221ac3a48612828f04ec028813506d2168c097803d00be4e845308a63145219741878e0682770e44028413580a2453409a803d14cd04d609a8369007a014402f813b028e09240cf4147a742298a09dc135007a014453193a100a209241b49823025e1b2cbf88fdf111e051209ac03d00a2017c09a93fd145200f44ba8a1500be0cb40a38e191a0646a412482291a623ca411d8ec2826b00f45308135007a06c47be86eb1052207c0c38a14826b0da402f819310210146028818a819b091c784406389e20682028c02500be28a41b4873500be01441ad8063270a1ada031c05100c62c0c012822b06d204bc3829643037a1adc14886cf117e2c52028c735027619f4138806316060094144828f03d6298c5339901164620c43c98829103e209c85188252182135c24b852d0a861c7c4ba86eb25524db48428737026a1c3409b862d048e2064066961507d201441cc428f8512018c5818b23105243e440f873504e200944ba8a150916298a144c73500be0d6c09d827106d200949db93850112299c4ba8a59142a0e9c23d82d919c6121452d427186d2017c0c9835b071d08ae5318b231056464441390a31f5214b443186210066298445c862b0e6e1a34a8287210e4617042e3936283db1c7c979862b14c104ee0318b031646209c85180250a5a2984315928514cd018e0f6806306c607b4170803d0276298cb058829103e43e450a848b12e908061a28a34813b027480941679976414471f406383da0da4100812f007a04ec39a8063069e064c0b384ed2d2a0ea48b182fb04160824202416782ce20a4531897514c21dbc52c420180be0d4c0f6c13b32561cd4097803d03da018a0efd6d914b5009e6f5947b004d04ee2c3805f0da206f401e87c103be04ec51741df80be00f4514803d0da206f431581df0e3e299a0efc7c1007a14b439b888121d6) (ReplayFast.packedGroup 6 0x160e11994de8b0308cc922457d84665fda2bdc233290d15e611998048ae708cc9b7456b84665d1a2b4c23327e5158eae181bc8ab308ccab64555846620d22a8c2332a45151e11994b28a8708cca5d453d84665312292c23326850e4611992fc870b08cc9fa438384663fa21b5c2331fc10d6e119883686ab08cc7db432f8c8206f2178c63f037909b613681bc84c7098c0de41cf8466073a12fc25f037909ae13581bc84b309640de426184c206f2132c265037902ce05981bc84af095c0de425384a606f2125c24b0379093e12781bc849b09340de4227844e06f2058c0b1037906ee0dd81bc839308cc0e441cb8466072a14fc233053d0a5e14b81bc85d319340de427b84f606f213ac27503790ac61198656855308cc1ad423f84660d520f9c65503790786c1c8556825b04bcaf3410d870a06f200dca6100be06f45e1801b021a017c0de80ad165e2f34a4686cb0dae274449180f1032e340444c8d7a821b2f0c0cb805f037a0d241c8402386d6043402f859f0396008ca4382b9297252c436b86cb1fa64fd401f81bd031a04b404781e1047637d47618d8d329a3af41c3816d1d9e5e14174960d0f29078602f81bd06e6340468d8ced1a6234ac1c3823d026e35046a482e905521f243ea832f072a07cc8228d10825b017c0de803f0b3e52c4a5c836b031a04349fa948d025a34fc68d8ced1a6208f409b829f1a92262434d8394825b00fc02f93f50b3e521c36594b1297204341b5948d037a06340968ecb047e0a7c3248f54825b017c0de81e1048e08ec76b869b0259078611d8ec31b1a653476a81ff02da25b20c6ccdb198208ec64e410d807e017c2cf81cb000e52e40de810d02865b1a096cf950c01043601f805f0b3e52e4a628276807f0924086805f015e04b41c1803f1b9a06f40c68746825b0434057805f049204b40de8747333a017c6e682b1007e35f2096c01f0259063629281e0821b092402f810d070606343a5810d0492017c0de946f1be5043602f80af290e0924086805f037a65e467a410d84920bc201fd99d007e4aec9a1810d0a5f0254c064525a84a65b415841258c3a0912006c00d024902a600680a8870b00341c24511801a594a287c00d0c09141e00697b08a0700342d3425b801a096a16fc00d05bd133e0068ad48053003401444bd801a1d820d6c00d03590f5600683d48667003419944b1801a1b92257c00d140112b600687f68933003449941a3801a068a24bc00d25c9125600697b2891700348ec4485801a3cf223cc00d21ed11a600692f688c300343ae4457801a40ba22ac00d0c75114600691fc889300349bb4447801a190a222c00d30e5106e0069226881b0034aed4409801a49ea1fec00d2ff90fee006922287d70034aad43e9801a3f8a1f0c00d29950f460069314879f00343a043cd801a39da1e5c00d28790f0600685ee876f003491a43b3801a4d5a1d8c00d13710ebe006920c874f003441643a3801a437a1cfc00d20f90e760069136873700348774399801a3eca1c9c00d1f0509160068580804300340104239b2465adc11c824485fb1c7c37582fd31c10e4604f8e1e871714c4a77413586be04d21b5c05f29890a9e153836b03f607f4669436ba37e39b2178c05f05e10d8e02f81bd069205e2077d6c901dd08061a4820080370ae400d41e186c65e0c0f043639ae635d415e8d6e86b30c6c1ab41b79cb23bb415e8ee0806b163401a81fb07ae508c0db42f1b00e06f20fcc261040652e20b9c1f931fa07cc0b94027801a009c05780b50706017c0de82f106b2476431b8e751a090d6618d802685e3017c1ad80af00be1b24cce945b2111009e02f8027297a0d7c02f82f0804f009c1c942f1826a06f20d9c1b31cf634341238e8483670bc40d98f5485e3090c1784135af32374c11a8df4804f017c0de81352a1e009a09ac05f026a06f2178c2411a9104d609a82f086a7017c787435186a23ab415f8d8486a333ac11f82bf1a390d2e7748edf057e0d2a1a7c24906350d2e6758d8a868b017c0de874706b504b6bc9812c865b00e4b3c43218df21142182c64b03790bfe29684e10dd109ce02988ce84d31c140d381ab06de04bc18240b5816a07b602988ba838f506c0de40b5816a244a0afc2731c7e06f205ac0b502be017c0de8747035206940d581c7003e1d2c0f6838313ba09a47318ebd04723c72134c1a72902240a0f6c15f016a017c0de87470356239a0e3c0b5013e24a20afc31b016b23d40d481a50356057c05a82c70576398a0afc1a50356438209fc5652795042e28b943081df51740e3804104ed03b602f8834819f017ca5e40b580be06f47368f29046a3b0a002c01f148e064c00f80b50246017c5318005302e13ec14f80ed142902d6006805f037a4224bb780e9019e1b443658b0309ae14ac09f80ef2eda0d7c53386f5016903be46a81ed11a5033e077812300be3f34067903f021615640de829f0e7903bebb78a66819f007c53080cf01de1b24523805f06ee06f486d888721465bfc53240efa1123f3401c801f1606044c26b852b284a0d7c32e8a59148e11e49f340cf94c2001400f805f037a033c5288a3301de1b4432e86cb16061f5c52940cf801a001437a8a63146a296445d86d109be5db4581835f0a5602d2002ca61000a007c0678a470dd6138400f830d02be106c52c415f861a))) (q (ReplayFast.packedGroup 6 0x165c2198646819b3bdc0668d2687cb2cb40128a3484e3198413843cd946e59c403443cb85b24f84b6340ad8ade02b21d6c52d0622400a056c57701590eae182829731ad0e961d496b30da61b0420882448553069c154435b8e6219921a8c567079908de11b8e4e827b02bc09e41bf852e06fa168c47730890a4e659815e850b0c7c356427b8bc248f2128c1f5175d001601280048427177402f41a9816a0f2a092c1a90249078e4a180b483571e1c02f417f91d602d20bbc1ab0d6609120b7c6d7016a0fea08bc1eb0f6504560f581e28193084c69640c795e2006a056c45100bb0ebc3a84019997609ea005d3c9001602b47ca8115022e66d4813805d0526117c1ad8ad90032278a02ec05d018e1244925800b015a3e549dc8115022e66d4813809f050a03240b7833f15b505be128817f02de27844ed80bd02ed05fe5358977003229da064c0c904a227640b78a6881930cfc064405d818e1244925805d1f2a4ee408a82e9052e370c35040c78922492c00580ad2772045408b8966815b3ef4260911080bb017424899b5022a409c0058f95013e169405640bf874a3c6c05f8990815b031c30087748157319c636823d18ed013e3348f91243a45841d584b10d69002e005804f052e0176888811709d60f92027c4912772045408b800b05d205ec29c924b0aae3e5425f804f0d423ec438491612b464af2027d3b9022a3e54248924b1b85002e08a99b5204e14e4248809f19f60eb4292800b2afa01747ca804e813b06a42b785770c2e2392027c525264e0b44208809d0b4a013a04ec35100a614da027c04f091101761c1860d0875002e1d6852502fe05ec0c18cfb00160454cda90270a72124422585571f2a12fc26192d7264e0b4404e8521018601742d28303013e14e42488557097e07accda81170cfa02b413c84890d361a4c80680aa815b3e540f599b5022e124433e809f04223fcc21d869319b602ae04f87d916e202b469b8d3d1a7202ac69a444b875a060c08a8117336a027c2d285251dde2d1c0568d20875b05ec0058e34817f15fc4f0400b8922492c05f8491081e3a5c29c844b00160eb402184ad093e1ac48b043ad881e14e4248809f245a10e40a183ad1fe64fe4349819c8897103c29c84910a4a3e54993440b8c7e2f6a02dc40f0a72016a177c2b905dd0d6e540805317b905de4f289db13b21c7c375912a822f045c1b993b9034205dc08b805306e614e48988779022a0cac1ad8a81052611c405e972d19e6196408e98ad14a50d6e8888177022e014c1b984f7092214e48988779022a027c1ad840b067e63142ea8c1f090a291a205c0531ea229642388a5a82ef045c88884f70881045e88884f72772045c4e98117277205dc02f8a73022e4ee40bb805f0e2905de08b911109ee14e489887792772124408a809f25de2f6c5f38bff00da11c453980ad069234dc3008cd6822f4bbc2e8840b015a1a549dc911109ee12449258923022a045c0bb8b9a88171a549dc911109ee124492585d1124614e48988779022a017c174840b17ba2fa425a80bd074251140858a88881747745c88b8f101a02f423884b5077a200c1d0840b08951a5688884f725de271a2e8d11109ee25d4977911109ee124429c91310ef22ac4534406580ca00821adc0532772298c02989750a7244c40448053142a1244925853922624ee408a83ed00e217446e18ce485535df415443519166262a142c53909220dac1428351012e010c0f7435186d614e4248843d0286444427984eb05a10d2e0128a168553024c02e8020815700ac055407385520d440398007015e170c1a283850e960d6cba7834a86a31a9c3128695015e170c1a2838506b60d42356c053060e2942355ca73004a2fd2353c073000e5bd447383448d4b31d429346958d2a1d2c154469580e6001cbd280af0b863ba2092c5ab02491a3618f830d0d0f2dac0128a488d0b014c18f831d130119d604f865a8ce307ac151405b80b62c5c041405b80aa016a336d40b066a056226ac4d51c3119967d8931a857f313462582bf1879196e0a5819a8caf17b41a24655815e5082329c74b06ad19460f983588c9b391c743864b850238f2323c6b32ea1191623f847717c5190e13285a301b504ee029813a8c830404010463f80a629fa0b7c0f12f423e9c0b74345868a02bc31a444d889a432a31dc47f0fad18de27087c48c6b19b451a462d86c22e52314c0010b063bda2d2c1170b4914162828a5e837b166c0de46278b1240c21e6c56f08220f32306c59b03960ba2304c05f06ad169652b833f14c902ae2c283d70b4a5a4200dca61077e02ac00d423384664e32077c23301dd06f6119901c813b08cc04e40eb81d606f2054c0a90379144628881bc8c0b08ccc5441678466059a0dfc1bf0379141e28381bc87cb0f940de405f80be06f2301c2333101174e11985d28c0308cc4ab45f9846646a2014c233005117de11994b08bdf08cca5c45e9a91606f22efc2332de5177611987888bb308cc95d434184660d020d1c1a30379119e11984668baf08cc9e841cd839a06f22eace170379173ea0e81bc83af08cc0eb45c9846658722e3c23328e51716119991a8b8708ccbd545c184664e8a2ddc23329d116e6c6681bc8b6b08cccce45a7846643b22d1c2332979050e11981428b1b08cc485445588aa06f22c3c2331c15) (q (ReplayFast.packedGroup 6 0xc944bb4285850a29cc1868a48805f00bc2c48fee87a702bca3385d904c90f3e04f8337143a06048658a1a86b70f9459743558e9a1d14051883e86971304029864485570f6c155434783361162199c0a11f9d0bae36986c100c60912172cad300a628720adc4fd02b50afe2e781f31cd10a96029845d1e21043629d84f5013e056c35d810c85273e548c1848324964cba0acc4d1098617e42ec815884db18441ce42438dfa60ac28995d483531ac412181a884c70d543a8424380c61b8208fc6fd023d09060d98207846606c20ffc0410b821494bcd41f59eca08f476741d59d8608d473641cd9e6e091c69841bdaaaa0e8a0d5c4fd0665062e1208c3683030d2c569413f8a561512092c1f503fe32b206dce2b0f7102ae02f809f0361023606d80ab011a0f3c1c39300811b13d4a4980ab01b6002c27a809f0546023429d8444811b002c27a80db01560a8c09f906b0df206040c1808d0a7204920c0c4f50abe4d74719413f8df21cbc39883d10e35049627a80ab0316036c00586f9013e41ac98d818102fa04fc0ea920300ca21fcb539741024a163c172995b04f1062e37c8df70e3502ae29c80aa82bb285403589748263562c38d40ab837a027c05581ab037a027c055815f0032025c98d8731046102ae27a86f90e36167c0558fbf09ea155c0de80db0016027c22481310bc20f541cd815d04ee10740be852682bb269c2298630826304c42cf80db09ea155c0de81f900161be404f85090af607342b883d5204a269c2fd8f9c8263036c2cf86bf013e13d40de8fbf0156057412284490b5604c20aec44902fa0d6a055c1bd03f2036c005809f093e0574ce4859126e20494ba0818b015606ec0248d8883f3027c58d41bda51a06f427a85391f7e1be42cb80db0e360f3c0fc839b03024f920fcc4f50df21c6c005931b210e65820dec4f501b605742d9936883570a4c0c5c61d0c22057a098c18105264f942ca83d481b73e5427a92ef0016062c8a1949303da252c4548139129903261a38a56817f0ff498f40798c3a1a8a032c065120a01e2032c07904c6166c05f8041292a534c0fc842d00ca0a6c29284bf09921c6c2cd851b098e119406481bd2f2619da064c49f0936131c26485bd00521b6a032c0bf00ca01e42cd81f929a6098c0d280c9093e126c26384c90d2615dc2de84510db5032603c819904c502fe03c8263191a543c31f409d809a14da03cc07909420b6c7ef40798a36144c24d80491fe610fc03c88f1192e09840328c67047a323203cc06518ce534c24d80491fe656bcbda80791926320c6208c95185a0f6c09b89c880f3098404e823d00f101961308041034a3fc404b88330722159c2c18064813b027c47786432f6a0e240cd4079a9a6126c0248ff30992132c6408c8718fa32242cf95af03f25ed46158c3f060231941ed82eb1375012606480490936146c24f84a10996144c03c809f015e0d142c0805f04d6194421e83f3056a044c7d7819b057d01e624d80c90b42127c26584bf00f2396c1f880bf00be027437186db05c6457c7c980da817f03242c0838304da0b6c108813118ed027628e85ce80f3032402481a50a36128426384c9099612fc1e9840707fe027402f81f3054a414c28380b100f201dcadf91710d96133c05f8c6a813b131c25f84070192168428983830b0601fc1038255013a3e4c0d5824287ff12fc064849b0b42127c26483fe87a7126c06485a1093e132425f83d307ff1c6c36d43d38192109ccbb42438336090a152c49b0a36131c28984bf2106098421e426d898e126c25f80c921060e0c10385e30939081e63380ab08660ffa098c0c90706189402485a1034a127c25084c9097e02ac1368c330852025c6398021026201e42fa8207024a31a43408c7884db31b41238c7684af017c15140c984ae03242e180c904ae146c2638513097e10fc2ac803b080a15f463d40c984ae09b4246848f07a6146c2638513097e02bc2a1843f0b360a942028ddb0bee0ffc03f8c670c2e06ac06442a5815e175c10882a50962177431fcc67047630da2ebc59b07fe319c24e86170bc6175a2a1c0af04ae09b4216863f0a86084412a80aa8c7f09b42168041015e095c0d284a1098e12fc20295af0156025c0109581297d0ffe619823b18d9095e28d851304ae10fc1318c7a84af069425084cb0a0e095c03b8faf09361284171945a84af017c136848d01b7066c62c40c98336314424d84a1007603240878c55187a161406d825704c2312212bcc510a36144c21f8c2f0ca2095c6278c6702da35e206dc51b0a26036c21f8243015e1562136c51b098e144c25f8437087210041ff854704d912b63ee89aa848730bc62782470476315c6338c490b36639c7c08c29018a30ea06dc2430082095406d852518ce166c61d8c4903f209fc6234243847e090c31f84ad189d090e12180db84aa036c62b463f845e319a306c2351861177602f808f1bb6345a2eacaa314a60c644c145d198be149a2bfc007028515de25f84c9191a319c38d82350d3617cca4a8c5a8487315c6228243189d14de1ed8cfd00561e0a176c2ed0f760942260c47f08ee2a1225ac0df021d12c6011901480cb132c26384a100c912b611a8c44892306cc2d181b0891308f46a4448586d615ac3ed97a488bf1f7451b43e580160f92225c4fd31250f2e1e593e287f7) (ReplayFast.packedGroup 6 0x188c32b8469026103f627e80af05660ad416b86fd082a0482071c0472be501ce02380730712603c07e407380be011c27e8345015e01cc1ac824901c635f2023c35903f602bc364874d0e960f4c023852301be408c21f404783f61d34364874507a61d2c0ad80af016a0e7c208843f008e4a0429341fb82b602bc05a81fb09920d6410687170d920e7c1108045040108361ac81fb02b601ec26480af016a1b241cf82018402044a0fdc35902b602bc05a86c9073e07eca2d88f10403037c1a841fbafea53343a5874d2656027cb5c40f7899202bc05a80f708f20ebc83341e783ce338c7ac83db1ebd079e0f38cdd07ba3d6a0f3c3d90671077e36086d30489075602f8349004d07266ff85ee835f48147f941ab846219e43e5417d8b0a0aaa0a1c3c7138d049605e8270822f23b40fd812481f70cdc05780d982f2295a05dc053066e39bc1be85010fbe1f9c86090eb2d7e12cc3ab8a668173027c5368a6f1c4e2922044c9b31729021e92b836f025e0e62040c48f02f901be27e81230cd901460138a5714ce1bd41738b7100a2297426b80331646509c412882910622994860881f0fd21d5c3ad96e90e3a196450a95c703420eac11f90bc80a3009c52b8a6705ce2dc4028986914c501460138a570066299c3648a652e021b441f2403394c211fc0138a5706c200cc27184e109ae137c4ba81a114ba296409180510fce43acb5486c914c901460138a5706fe5ba41838a1529f2117a019c02714ae0d8423f82e7117222f4b5f882710623ea43f4879306fe5ba41be97c113460c1c50a81a112ea117c36586d10b4a29740dd88630c4203a401995f3129e019c06c80d501f602ec05c9246804f01440138733032501460138a6303264bbc52f801f148e25d41e1938314b2418c5814027804e2984040805114ca009c530811714be017c45d86f906da50243b484610cb218ec5814051804e045c52f80050d922c0c08b8a5f003e1b2c51a8a4712ea044407a830b1b49009e0138975022e297c00f8a4700be22ec02885f10bca17cc52c806f142a01c4057831519a617dc04480870bf1045e04681de80a3050c53281170536009c028838d06be25d452f801f09c6291ca13836d14cd050e45d802712ea1b2436598e9160628d40ef90b714bd014614d805f06b209243d180730e96014208bc117007f00fc1ac4117942a009c4ba8117054e017c45d80890c0228540138975022e0a9c45d8089006e017c9db820d148e04540f383151f7607545f7408980be06cc31c84bd0111045e50a90fd00be084c2c383830b3e072c2fb800725be0e5452c8071167e0634123814319cd01be50a8a35039206ba013c05f117613f4037802731d20e9ca7383fd0c060d641e5406f80be029c08b806f0536056639d8073019901be02f80a7022e002c52f801f148e2854037871702b202bc0d980cd19ee502c1704159942a28d42bd830880df045c0058a5f061a029c86292cd14b216fc26f847b00de153441487fb07ce47341d0989914b5045e0058a5f003e112c02f88bb0b2e125431c86f703564cac966857b142a1a6c9fb40278326112c02f88bb022e165c32484950c720d6453286f70356080499580271a7d045e0ef8a5f032613f4225801f00be22ec12080270be60a6c99584970d4613240ac842b1ef218641cf9582804f064c22584fd03be297c00f8a47142a084c08a850b022e0e1c0134241948e30dc693829b142a567469d4193832629840ef8a5f14c6138417e419383be297c531801f148e017c18b864904822c0c295986312ea064c091834c84830c5c3248541117608dc120431794ce298c00f8a4709c229942869426861b14b42958a650d922c0a040ca6703be297c33e801f148e0014040897485fb299c00f9997148d077eb7d800b14c629845338f9514b211bc52d84832496077ca4689750016298429d95d514b211f40368483052b016c67141df9606017c5338a630dd629941bb8531052a298431582fd0e6e296443b90c12586077c964429594c62c0c5328a670016297c00f8a47052a285418b850b27b50a5600f8a4714ca2c0c26d8a670dd6142c88e8295212625d423d80e90246577c52c42418dae017c30286d3061a02b4120430d80be1d1401f829b06820a66039873a84bb1384b84831f20e908de00584c309de13b42788a5912ea08dc0b7911e846f298c52f8a6707860a64523832b003e295a0bec4ed074a0ea42ed9706827b126cb58402f87de00bc1a2903d04ca06da048d45b01be6344af5402f87de0d1481e802f049a06da017c59107de19440578275005e16c4105825d0bfe5f9ca50869f064a00441e49023080100be04f834500be0d641f782290e6a194409e802f07fe04ec19186aa805f39b479b8ec31a62162c048860b005e3cc4a6683f702e608da09ec65104ea0a5c0f583ef06b21d3402f813d1cda3cdc7618d310b1608da09ec215207a164405780b5068a0a14186812f2a3e04f418082fb29e63e143578457030605f4a8e86e11f625eb408343ff868a027c09d8180820f041c32043ef80be0d14057809f0b220ffc32b80e50d666044a1086e107de066c74f43ff9fee17b21f7c0af016a055e1a882ea81c7055c09380e286673de419941499f5e055c1f7814886670ccc13a40d3816a037c0be974501a6141a192c4fb09da0442186c68514e6)))) (q (q (ReplayFast.packedGroup 6 0x14fc03183810fce43acb8486d3075e0bacb8b83510c3638e421f846b0752154c205403d86ae02bc19b8009013e00bc0bc819b005a01cc07d90cb067a02bc05a833706f602ec3f3801b21d60204531970930062a0a017c35701c6027c52f8009013e02bc73c819b005a0d14142812b066e00bc58f8a5707021f8c40f803d030e046cb1586e716be05bc3b1403d805a0682017c345050a027c01780b90d5500be19b94b7067900260078359001200f402f400986b2005c6808009195608fc01780c51aa500be39a802f04be3812017c6511c5e0024655800f1bea005c68080471ba600bc718978710963f94bf981eb264a5922017c2811bc6410471681fd0cfe18ba00bc087002e08fc1354017807e09940438017005a0024017952704420ffc776406f9fbe17b201fc087047d005e057803f00be16d4819806f015e00fc02f85b520660e2412485c3068a02bc00b85ed086a0fea037c05f001e0d14057845927c23a7a01fc00f015e027c0cd803f00de09ac9f0845880df3a7c1a2403f813e066c05781b50bb209947024009868a02bc01f800900de028433a8091206a1352048c03f0012028433a8091012614ba048c03f0012028433a80af016a053c16f809700de00b401788f104ca00dc1a2809f0122058c0698021045201dc02c805710ae1b9c16782e50302097450c4091807e00240508675015e02d401688f1301a015408386df0e8a0242050c0970012099477680a100de002404b82651cb102861a28009012e09941658d9a812f00fc11f40098012025c4778d26812f00246988345015e343416582bd19da34ac07098c71a0100fe004800f015e0d1402f80871a6200fc68682cb057a33b49d580e11fbd00fe043805f11de00ec01f408780be02bc2e18097001e017c00b838908b1005e00780171d6d011e0078d25010d0026050805f00de0d1400485ed0cea1352004c00f014e0284328806f04ea017c05780a31fbe00240b4804723460a8a023c0af0142028ca10804700be027c0cd81510d66048cc088fdf001205a4af3874d014e02d41f98510801302bc05080a31fbe0024a10981100be027c023819b01ca003c053865100de09d405a829700fe03dc0ab932c81ef027c2dc40a381421822023c06f008d0286037800f014e08e432980a700de003c11c80978e960c6a043c65104e901be057803b2ad623bc0078eb711de081474a827f1aba09f477f81831c0900fe05785590531005e6048e58801f01bc00b8087001e028c016803f04a609340178857291e0282037c017010e00fc129824d2a4d005e051802d007e094c0178017001e00fc1298259049a0284a1782190b6e550caf44017814600b4007803f0246094c3288259049a0d14057802f04320284110867910ba5c4400b98c72fca01ba043c00f015e0cdc0a3400f814600b401f8253049a027c07e800f0432215c167803f00be02bc73c8253001e093407e8219013e215c0c08053163e04542b280f7068a1a341e7400f812e50bc05780b50cf2003c0038086822b00fc1ac80970cf21ca4051802d04a6194412680af0e9a04f419940fd814600b401f8253005d03de04b861d06b202bc05a81de812f0d6439492dd007e1d8c38180a3005a094c328824d00be00bc08a86a3012e55d450f40a3807e0d641298651049a017c04f80a30e5203dc98d802f04521a8c04b8a6081ef00fc1ac80af014639e432a82530cf206d40ad8354814700fc02f80af013e0cdc0518179168e03dc2828975007e0d643288259068a0cdc863846b20a503de01f805f01f5028601f8651049a1a8c00d809783263c1201fc555012e0daccb98391047e1e1cbd285a30ad6028407b829b007d03de1c4858d269210f4b1296a51cfa15bc2b380af07520fc4a1480f70e35025e2aa8359015e150404b85a32f4a005c7ef8345015e03f46be409786d616040c2843f012e15420c9cf090cfe3c2a0adc34518fe317c1628c42829736f46df867f1b7503260648b9a82931f741e6410d823e1644086407980f209da01cc1ad00720872055c59702b501760cb930101560d6c0cb92ef029214ec93293c70906017451d8a41148a11bc51c405d832e052402e81b72162523408892ef0a920e5a0a4c19721622c0c05592ef013e052c0a48363166505261ad805f148629143158379071502ae02f80ab06864bbc0c940ab8292017c04f80ab0bbe073c00488e2815702ac02f809f00ba05962aa8d168157065c0a4805f0ae606dc0b280aa80bb065c8588149016a1b7c370857100b905960cb90b100be06dc04b81650dbd06de21685fc82cb027c29d826280bb027c29d805c82b7185c15841498b3e165c0a4414b96a20d8c52041498ace017c04f820700be027c0d94047868a40f474f402d815e011c016812309fa195437e91ed0d665684c08814903d101be13a86a30cf250bc0b2884c805b00b427e814b3126011c0578359007e1b24a21806f2216079407181731429052e0ad80470546011c27e802d2886502c0db8344805b011c1a280af066a07ec02f85ed024602bc02384fd016a052c01c928105be00b4190871a83f7011c1a2815b002a239a0adc047007d03f600b9467204661d2071c09f045101ce1148b70808f0d64023807301c608fc328807b00fe487c0ad84fd015e02d43a6839f0e8a1b1c35d80fd24b600840b28419044e) (q (ReplayFast.packedGroup 6 0x1932042c17f0e5608740a993190b220f840c1930e802f00240f9815f001a003c12b8013801205fc447400f801215040f987510e5a17a40068279016602c40af805f0e6a003c348867b0cee15942ba85ab0b6e1a64287810b09564cbc27d83f50336004cb248cab1bc6374c71787b11c59003e004805f0bd20dc40f98279002e10a400680b30e6a022c0428287050200240af8279012e003c32682a91aa9003e018800e812f3aac1548d6a801f002402f858b2f0e212c7f28e93037207ac16082a305ee1a7c007861e810b002421481f30e6a3dac7438f751eae36fc042862681173b640048ecb03e609e4214800d0e6a02067238d8d1da23b5cb9885890c0e52a200bc0090a8207cc3a8872b0e5a17a4006815f00be042c2ce80170696006c14b86a1292e1934c0e80811b1a3b6476b82cd338102060458f751b7e182c040408b8c1e0a046c18eab01030b3441140178e6a004e0048ed31ea23a047b78db900231454b98400d801207cc13c8011002600340598160801b002402f801303e609e40af80110116013c0598113206613c436980b1016a1024940800d2cea0a5c0408edb012e1aac0c08323002e06a485e401781b256741b88016812f0024b3a87e1052e017c027813b007206a41ae4039801242f2006c0090a82004c0f982790022022c0598113206613c436980b50a0e02c4204803900ea025c2f4800900a602d402f801b168e1d44054800d20465dfc08a40978012017c02784f10da602d40f985410d56025c0128a71014e2d1c53b875101524fc400690232efe29a2053c47f004a017c3559221050a1a1c36086ef2c5603049ec886514d613fc4018ec8812f017c2824039801200e2045c0b32066620c0894013801200440f98279002602cc8d6810e8027002416e86d703e609e4059801101161b2c0af82972cea03a405880a700be004c08b80c5004a025c004808b00be07cc13c80b1016603a400886d70026045c08781230daa15043a881c7018e062466c979102e5031e32d814d001a0a9a007ccd92f22003a062c2e5018a014c54d8a85151e2a5c375990909b60ca491540c58d562fdc5f68a6f17c61bac29984db0cc24b64254408b801200440f9815f04f217a404540c181820eccab2408b8dae03a405980b100be022c009c013053a009443188c2811700242a081f300be1d44396851d038e02cc087812305ba02c4283840d054601d40ee821d27ca05341f598b8807307cc02f82a302bd00760fb8536802300240f9827900720a4c00480c501be0074250803906a2017c0f981f901c2004413c80b10186022c00481f303f2017c005827902be02cc0588107081a13cc096408b80160efc33b808b00a6243c4428d6c818b017c01c81f303f20dc40a2408b801219dc0638e6108bd00e600485e90071013e22f87dd004a2ce201cc00901be038406e84a1003a00440f9815f04f202c402f854106a2046c01c8297009e022c061814502520dc40cd814d24ba03fc08082f90e021b842c8800f0205022e004854100be07cc13c80b101be046c0af801d09420d444478038809f037406f84a1003a004432d8169018a04a42479433009e022a01cc00901ba038400e801101d2029c15187510e3a148435881470252509405b943306be0dc407d80670412085401c84cd0dce1c1c33981df08c608a423580d10f1643043ab8a9b10c62a4a07dc2a300020f0407d40018012000400d821d01fa076c114845f0ce604f4c7541478012006c070865b0336000407f81010452117c37098eb0b22654c09ece610cfe3a0c1638f348237002406f801d094207cc1a880dd02be017c35d811b0cb6066c0a6848b05460f4410e905d073d046e00480e10d76037c00e84a106a200440f982790162057c02f8129284a50cc1908371022e0a8c1e8803903b60e7a08bc009111d043ec94810e822b298c53393f114b1041e36b8107024e078c1f441078d960a8c1df80fd06021c1c206810705f60d7c08a805312b24fc44a5411591aa4fc4460410784e6254a07ec1a703b6103207dcf852e1e16b418040db81b636341018d8304fe353413e8db3030635ea06dc0091b62210c1258ced048e543c6de409d80120592015c05f03d6084410180fb039a036c015824719ce3da47b8809d1d5500ae6a18d491a8e3274688858907b600ac026878081b7017c07e82471a86351c64e8d11009a036c6808251070e350207ecce7026e0e146de40fb80be1554004818d1da23b0c74580e519fa01340be87ed0a6e1edc18c8de081ef350c11d8ed081cb3b5411d8d4681c73c0c78083d91999036658f8053004a18b434340d38012336a064c0091ded03160a791ae8177148496e40b980123a92057c699304d028e2c8817681433e540ce928d32a63f5a04fc0091ea9025e4318a1a8127002462f8235191902460048e811ea208d4769408780124f8a039d6711e4e0322031c00905b1011e0048490807f00240d8403d801206ca017c02f1dae091c68d402f84761222016c39d223d003e08b800e802f399c74e81f11e55003e476800f0efa32ba007c1fd1c6d0026004834f047e02bc19b809f005e05e452f8009013e066c0168345001e005c18f81a0801f003c00bc0af066e00bc06c400f815e0cdc0178179001e52dc52e400f807a0d5c3288009013e066c0168017001e02bc05a83370936) (ReplayFast.packedGroup 6 0xcc4b6740f387da03ca014c4c70a36314c0148c8e81e700145c740ed86ca619a06fc0050331037694884e10a5a18dc1ba9546817f00140cd40ab876200ba051c0050205024e01b803b0031019619f80f2805f019405a802f0df20f9418784170cce198c862931f0be61a3c0518499012604442f680dd019d024e0518121012617b4a2d8018812757d40989442810f00140cd801680cb02d405f802f816a63a4043806500a6023454c808d00ca0f9419d808709fa00bc18e89ce810f02d4c74800500e613bc27e80650256478c835835f089a0cf2032c0b531d20f9427784fd000a044403984930125017e0d1807908f101763338663074501360028504805703042aa81588053060c23240238ad608bc0764005800a008c02f803f00be168c015800580be0174002800b005202ac0264029804600a202ec005004608bc000842d086a017c02e98ab250e492c43a85b52c590136011801100bd00ae02f803d004700140cb8065009a017c01583830046001402f94850b8a002c980857880cb017c015853c809b017c015859f0bdd00ae002802b00be01740e185c10132025429c800b009a0b5425f8084809b017c015804d04aa018a026c005009a0e1c015805f0a72156c26281fe8057001402680f7070e021c14d805f2162084410781af00ca14e4242805d0382007c0e1846731560d7cbcc84b50055021e02e81c3009a0e1c101829b0422037c0d2907924ca0074241808681ef074c00240e58aaa030206fd2ef00090216293874308cd01360028197010900ae10181eb00be00ac111823b01be03dc0728d111a6233b402681370a6d002600485a880f3002403c40ef80120afa056c009015903b6004918081d7002459f40e78012174a06fc0090319037600480ee81a300242b140cf801203aa066c00902cd031e00481be818b00242f440c180125b1a059c009058502c60048446815f0024c0e401980120062054c0092ce9029e0048750813f00247ab409b801209e204bc00918d9024e0048db081230024646408f8012335a045c0091d950216004838e806b002469f403180123d42017c0091e5100b60048d64804f00247a140178012387a009c0092d310016004801300be001416c85a3019900160098027000a00b401880270026017c002801f0082005c2b4402d8012017c00f80410a4a023c6b28ecb041e075c0e48cce803f0024017982c800b002401380cf06a6017ccb98065034a004c29e8787090a070c14d856f0a5218a40ea81cd0a82179c54f8a99003e294c00285d531120f5455340278012004c248805e8027017c2aa80090026009c646808f0572017c1e585dd0bf2376c21a800f012a3de4309812b2b05009e02f8343004d004e009802d01da00c401a40759da608ec6a240358012017c0478c8d0bba17e46ed8433085a10d404a8e7b1e9602443098f29006a3d4c34d85a6805b00240098027005a3bda018c027005b07542f340138012150402f80310ba6004c2b4857f0795004e004803100be193c31e86490aaa5b1c21684230012017cb6385410ba6069400e838d00463c0c03a8013033e00b400d40138046017c2db821f0b760db4009867680eb15c41e085af0b56118cce94031804e005c018402980be155400040178012017c2a085c9002d00763618009075e0e4c8c040178002008c14d820f0406084400b8387003a3b3c01181eb06e60ae47618ed51d1633040268028803b002402f8023038618a40e0823b047a007402f828304fa355c2928d10803b33847b18ea71eca3504026842d0866100c0f38f5d003a09fc5d18561174900a617682e33299005e004800100460a6c02f81c30c52080c0e08de31bea08ec13f8d010a4a354a000c0090002345c000800f00ea150401485b5129e1d0c00b85c68053000404280750c92003c361800906d253fc097802905220a7a043c6772f3902160048081000206649f140818012000432481b08027103cb71400f8012004c0078001036219240cc40618012319c030823b0c19003e0078a3500630174018400f804e0004007834302f101d600481b1000100c60128b2c802f024c633400f801e0bcc0098001070e04d2009c0870001003e000800f010d00460048d16801f0024b3a8199000100360198a46800300240f985e90002003413c805f0e6a003c14980130021003e00481f30bd20004006800f0e6a004402f80138a0a00945a3400f80121cd40f9800d000200442a087510a3a071c2f48279016602c40af805f0016611c7ca83bf265e042c00b8191015e003c00987e100be221200bc05f025e10245b8857500a63ed404d8013001d00460048db31cfe3b3c7a180111ec9000600481f30bd20004005827905263e540069847265e017c1df800902be19dc13c805f0e6a003c00980750062020400b809f2f0e212c7f286711d2502060a5816b0502360a03ace850cfe3a0c0b5864a802f00441438d6b19b20a04755401380123d5c7438f75002236fa007c0091d96020476c4001801200340f9805f0e6a00040cd8e1f1bea35ec6e980111c5d0006004805f0bd207cc0af801706e209e4006800f002615043a8872d0166578403a816b05ee552400040758012003402f85e903e6057c00b837102fe09e400780130036071c2a08751010a01d410a850723da039c02781a932a6052c004981d059a))) (q (q (ReplayFast.packedGroup 6 0x122c06780bf0041003e01180450d96093c130800e804719243658023003e15ac01c40238b86008c01f405d828246cc8bb402789f603ca00bc02f00ba0032004c0c9013e005c004802701bd005e06480150416005c06f409f8192000c06f406f80de014c542402d891e03ca013c48f01d603ca00bc0b90d2e027c146802d002e060c14580268013100c00480f282630f14079412d872206ac113976282535f24081412389e603ca090c1f90c4a3f141bf86e70fc61f9488f881f2322196438786890b9611ac89780f2823711cccd6882524dd042608491b680bb17c437c84f928be017436781bd0ade0f5206cc1f90b2e44a4136925280ef2a340298076800b001406c4115800a243a089c005029103be00282a481c300141df40db800a08a2069c0050c69033600285a48197001413740b3800a0ed2057c0050d9902760028b1e812300145a3408b800a6312039c00500e50226002973c802b001400a4087800a0a8a03cc00517c101de0028bea80df00145f1405f800a2fc2027c00513c9011e0028910808700145aa403d800a271a01ac005122500c60028b9c802300145cd400380060044021809503dd004600880030a3e146401a4011886618e432486930f0e00441c18203000a169405740118f0e0042001c031007a000c02f900c800700c401e8003009d00f60188003013a00c42cc8427008e000c01e8ff30bea01bc0d285f50406160c34980770d62125203bd79d206d00f60188599084e011c001800b075203cc07282110b0600141c284ab288600f2037c6a932e6030201ec19b1c5a32ac1ee8e28806300f40188003084a017c01ac485003d00c6001803d0b4205642c1806f006a034c065803080df00140018e710072169201ec0030079011e00280030706011c21380150031013e20f806e808f011c1c18003009e0dac037c03d085e40342e8818b0121013e0018010808f0e0c00180110006155473840038866002c02785a1000609540318583002700141c29443068d000e02782550866018c027838329a639cc2c08047086610a400583a1070a1ac416d84ab00064cbc05484fb0d420014101958f06e2004c04580b904fa009a009c00506e2004c06d81f50112050c1ba8b99250604dca4d8b68809f10cc02180cd0866010c7dd803e808f10cc027804700bf126c0248ff2809f10842188526808b001402286cb07ca013c005819b0226021a027c305052e006436580b50be61b1c02f86c9218a3fcc077404580ee1b2c02283e5066a01bc2f5804e80df1b2c19a806e80ef011427e86c90d96624c05194432816442c0f2817280df1b243658169109e1b2c03783e4809f01dc02794210bd9013e6ef94890165011636580b5060a17cc245829700f100860028e19002e00846e982c7009e35ec0228110809f001400b80211ba60b1c3ee845f05a62cdc022d0b1009d0086002801700420b2425681371956083c7024021800a005c05a8d7b02221d7c0da8045216200840708e0d0576013a089ce19058e0b246e9940b1af5043e20180f2820f00144878a5a82031c14097921c80ff01fc07940ff88da6322025c32d009503f67ca80f281f30034898851723c5023e0028a5680b7120c02d808e81630dbc0978297037608841fc84ae812f1b5c05a80b0801b001407c800d00a6025c0798a6501fe03f428240ff80a603fc52d8471244214ec52391ab062632944ba40ff800a139402980fd0a0a1de491081f914c2291c312847d115503f6029847b1c8220c43f497c12442291a07cc09701e600145cd8a57004a1414046853b244206845aa91ab138e002ca028b970ef6172c43891e6812f001407980970a0a02340d080fd01f2271c0058b9726ea2d541b787051bba031a07cc00b000a13dc0ca8b9701f24d145c840f9800a03e207ec005012e141407980fd000a014c04681a1236225d4036832b01fe298423e886f097612dc89391b913e103fe3bc8a5b0aba62b207ec005012e141404681a100a603cc5238b1f2b9a25d40ca84f701fa002c53040fd80a624649a28a5a818f11f42e5868b10b621543ff881f16a5025e00280f3004a137c296809714ae2984006854b0b9620a4415881f2322085c52398ad0cb2473a04bc0050a5a00940798a57001a025cb8480c7104e4e9c8f140c780a603f204bc0c701e6003404b80530a5a03fc15b8a47025e5e5c05b8fd10522028a07fc053001a0dbc07ec2b7148d031e002873501e6003404b98c5067e014c29682b7148e5e5c96e80b707363f4406380a2812f014c32c866b0a5a03cc52d846d1c8a209440180bd24cd00360028103001a0dbc04680ff0e6a014c07980971e4e141423d9709104e20c47d4879301fa1b44c8b8a5d016e307406a80e900ce57ca07ec0053232652c4ba4097811a021c1b78269025e13f46f48e79012e66c428e873120ba0e8a04bc6f909fa37a4c8b812f0da209a407e808d01e6185499284d30d9e397c04b83b92a924e6c6fb8008801b040c04680ff01e6003400280530a0a25d41d68a46801b001407f81030202014c04687350a0a0034c6280aa82030014081808d0a0a03ccb8488310fd200140298b1f06f903fe07f8101020700140d04101800a023428240ff800a068402980ff005e22ec3198a6481ff014c56c99110019001e12d8007035503f6017836f076d03ee002837081ef) (ReplayFast.packedGroup 6 0xbc01082890e3e034c1ef809100ae08ac3ac847b020e196401e85032711015e010805300ce024411580d50eb2041c05b86592711011e009806700a2152400780e108fe135c295854d008e20c43c986fd09fa035405b806300c2016402b86cb2a3d018e03d8087012501862a4800f01c2049c00e839906be0a3c02fc6cb01a501462a480510045016e0578a5c80a30014009404f8036023c01080912c8a45fa019c4f1021100ae27e91b68013012c00440138036023a002c04d00a20134027803100a6001452e84e30066025c008960510621fa44d14005809e00c408e8311009a00cc002804b05ce014c59187a10026019c0ae80f5052e034c0dd96eb02060274015404f809a00cc00e805300b602ac08184e1009e297460b8b22809f00cc00e80ab009d016e028804c8027135c1504005809a004c00e805b000a040c055805180a60142002c05b000a0b9c029804d0626017c0088097013a596c010405f856e013202dc0330099004e0188005009a004c49f801d0042005c027c09702060adc008400580a6007402680050066005c028400580a62974002804d0e72040a002c2e7000900ce029803280270c4400980112f7e5b3a009c0e11e5a004c010402b904a20a43e7881f05ea086cc6c40178232005a000c001005500be44e802e80970004066404980020342023c00103e5010e24080f280830ea4079403f8be203ca01ec07d01e500e627680f2806b13e40794031888200f2011c6830085008649b8030803f011c02988b8803b07b401a401b803e006c083400d8202003200dc01b0906036a00dc0db00160084046801b003a008c02080f308fa00e401f8053007a01b414a4041825e090a010c01d01b6008c01c803f0a72120c024870504d200341b7804109e63e64b428101025a0084337849f2c460184288404981b6040c005801b1f2a120c00580f301426542020c12f0e0a09a400684f3078a54bcae7810131ea164c24f83b325b900fe09784f7032a0f7c8408fc3031204142819721235a15b201cc0db007213dc8ce403981b600fc00680530016006c01c80f308fa00f4036805a807f148c28c88972a2500e606d851f004600740978053001a00e4066803d011600c402784f50d7e1b445d086cf048a0cbc95e403981b6008c00086d703e61b5495e402381b6007409780b5007200fc00580410036012429d805f0206018c24d952d0096533c36981df07420ebc20a852700d2008c079865d08fa345442a94348097007409780db007e018ca9684eb0936012429d8039016a01bc1e284872aba1b4c0258701048a0ebcba2959280df007409780db007e018ca968049000202d4a6681df05e2460a034c8971b51018e06d8039007e002c00e80410036012402f81030a76000449181111b023e54079847d0b96120c20781f3086e08946db405f80020074364802b01de04440438d9a8093007406d803f00e60122027c00b003619740088103018e203c07995d3124501060978040809300940978069008302343829221001a557436f403f803e045201cc01f022a036c0ca801d236202d401280530016006c0348073211a36a408180f308360d7c9f88030806f0034b82803f017d007e00f80da8057043436580b48047014c018401f8016007c00d801d1f2a03cc48c886d020616fc08f401f801603840468103123203f200ec01d0016036a00ec01d01c1005600a8010802f003400b86f93129007606580db003a004400f86c90046014c8d6803c8047040c9ba906301e5007e06d80cb003a00447ca805301e6003400f802306ce4fc4081908d032a00f2011c0f3001a007c02991ad009d007e23e8053023a4dd409c8103003e1e5c86090db00be14cc011401f8266443436580ee803b036c06580530a6a007c099811d005600dc00e80f300da11f409c802321b6222444590f90f22443455680d700f205b402d402380da014c02f807701e22ab4011879d074214e4241840f0f2248cc21c40378e6a036c2a4802b05de007c0658113006e03cc9ba86d1020500de39a854905de044c3689063020500ae00f80db019619f4006808d02064e544bd401f81b6409c059401d9f2a036a009c0010189000e24680f28003000c000854100de007a000c013045e007401b80030a821924000864f085a10cc211802b03de0254042402b8a8e0124079851f0a3a31c463983d70d49007600e80030a82039a00ec01d04aa007e001802a803b000c060801f292a01042b481a50006070c031842d086618f400e80e30ae203cc01c840280df029c396823300c500e62ca83c10395007e0018062802b003c081401381ca000e2a080df002a02040d28211041e080c00f82550e3219240058003013210dc34c80130072167cbce83ae803f0054040820f001201bc04f8075013e037c34e801e813f037c2a0856b013e1a74053409f86d6414c32480de8103037c2a080810ad61554053406f80de002c06f406f813e03cc238847d08f615045e1864900063e44037409f88d6037c00a8649000617d4b59843b0806104c2fc401194ca014c0084045808a0032041c48701e50156006836f2e4a40f426c40458cd602ec42f403f89f61c1409398ad322e478c0bd85170a3a0404901403b89ea11f4951402389ce0714253402180aa00ec7ca8082801f150400780230c921b2c05a86c7015a)) (q (ReplayFast.packedGroup 6 0x4c18e80ec801b0024009800b01a60004007804c8007002c000801f0005002e0068001002600140118009009a138c00e800b02061b2c2f980110da214b4b02805b104e3ea400b8297037609ec2548219055a0abc0ec84550a0e006200bc0090002004c0058103009a1b2c008852d00a6138c00e804b2fa2005c048400b8002004c0038009009a138c00580112c0a20a440f90f90656099a005c00900260cac000804d09c60074005854f1052207c319936d0041002e000804d0a56002a006c001009a028c006801b009e040a00dc0090002013400980a30036003401084e30d960044b0288310fd226d200dc0090026028c193800700e2000402680d3027e016c00d8103003e1b24008401f81a6004c000804d01ee002200dc001000e0024038804d00260c9c09f805b001a0084029879b05fe1bac29480112232007c1f1400d8012004c193800700e2014c000804d001a034c09f805b0036040c3cd85290a5a49241f18011003f08dc070401b8d92003e07b8010801b00240098327000e00040028023009a138c00e800d0a9e1e6c41481030f7a04bc1b78017333e03840e880a4801b0004026852d0a560044005c6d700b5001e00380e10002004c0028023009a0024099800b025e0034083847300361c1400f800f006a040c19580bf1c25007e00380e100020134006810708e6197c004926f104a200c1dd937a801f134c05f8c52801b004c029800d0122001c0008013000a00dc011400d8262002c00380e1002600040268009001e003401a80390206016c1959366801b00040098005004604bc00484d3001a1bf40948020801f11fc014400b88d6006c0008009002600140118133001602dc007401b80020134004926f10621fa441290c1000e0384009805300421f8432e875906ee5f241bf8103002b0c7402f400f825e0dbc05f818e8017002c0218106801700040098005004604bc026800908d649bc4128803000e038427181330886046c32f8021089e1c141b784b900ba02fc0519065031e3fe40614007805a00040268009000e041c00581250041002e007800b01520042007c035007e4c7a005c00900020134271960510621fa400980050046040c195969f05d2002c08591e28017000402683a100824a0c02d40078002004c0028023008a04c40098001009a002401087e12cfe1964003888d21d62c8cb67805b002201049de4007b0425b9400a4003801e0042000c00b0012004c01280070042014c001950d06ee116c01180010dfa0044855888b232200ea000c0032a1a004c0008009003e034c039801b063a0e0402d87e30082486200fc009000e000ca86802500260084029837700220004368805b21561374298888711163ea48518791094a1cdc16883a10c4a460c0834003804a002400184830272041a00dc00700420024069801100e6251a005c013000e008408180252f920022000c025000e008400480010206006cbe4808e8003002403580a30016016c01280070042006c32e808f01223cb4011800100220ddc29890ab329e221c09b822c8017002403680032495001e00d8009011a040c047832b09d2007400380110a760364024835f02420382003c08f00120234081832b000e016c24d84eb183e008c097870501f20dbc0068fc101c20c0c0aa8ff90522041c1dd93c308ee02f432f880b1dda16fc10480030082043a003c08f011a040c004832b003e0194003808f001213a4011809d10a1001e39a808d020600244aa80d3227603a4251801d025e1c141b7800b25ce06ec7fc82ad10ea001c283809a80170024046810301f203843cf81230e0a04bc051935f0b9a12e47b08107010604c40f04009801201340128009009a00ac0018483020e0024026800b0042023448c8102801700c4004804d2f4e00c4004804d004e008c3a980fb06ce002c070865d1ece609c04440278ea600c4004804d004e040c0098053005611ac0018483020e0ef40ca908d01220ddc93f402b80120134bd38030804f004c0188009009a0654013964d0145009e0188009009a06544d2807f2dc2009600580e0801300c40048021005e00742a48025011e00140118027012200ac08184e10dd603b4948831f0022034c019805b0a5605c408b80e0805700940048549011e0014011802f005603a4431805b00661b2401e8010804f00940478009004208ac08340098a92006c04780050046488400d808f0a920044028805b164620a43fd881f104a200c2968005004600bc004805509fa009c081847b229e028c0238107017a03fc94c865901c24b74058812a80ab0044028805b0a92006c0478005004600bc02a91b73206040a028c5490036023c0028023005e126c27880331e1a04ac1dd800d25ba041c32c84752ec202f4404402f80ce0144017810300ae016c24d84f100b248840068011020e582c23a88310f26611202cc02100ae016c012808f005e040c04880ed25220c7c00886d701a5015e012808f005e040c5918825104e43047d4805700420374008822b2fa6041c70880e080af2c8c418879300ce015c08384753089015e0288549008f011401b402f80a200bc02d86d10d92004402a803d804a023c06980210122655a017c051008e00bc02a80110026038426b9605104a43048558020805f014402380110026135cb0288310f2620948608053003a) (ReplayFast.packedGroup 3 0x900020134009800700060384b2788290ff6002c008852d000a040c19585cb02ea4f4a002c01300060384005801100020134003964f104a43048558021003e1b3c35f800d10621e4c0028023003a00247bd82d1016e041c1d99796801b001c03680088017003c009800b0206002400a800c801f002c0818001009a001c00180e12c9e20948608013000a008c02984bb322202449278020801b0004026800700060384b27882921f2449c004400b80020134003800301c2593c414881f0026002419591e08007000c0818001009a002c06980092cd6016c00680970042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42522 : (runProg 6 (evenMask 217) (s42522,get4 s42522 0) p42522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h29 h64 h72 h78 h79 h87 h92 h93 h102 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s42522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1014 u24 24),Z5046,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1885,Z5787,Z1885,Z1885⟩,⟨Z2679,(R (R Z7339 u16 16) u24 24),Z2679,Z2679⟩⟩,⟨⟨(R Z188 u72 72),Z3878,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u23 Z1161 23),(R Z5163 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u102 Z2076 102),(R Z6534 u92 92),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2843,(R (R Z7478 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z489,Z4468,Z489,Z489⟩,⟨(R Z1410 u92 92),(R (R Z5457 u29 29) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4918 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5697,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1041 u92 92),(R Z5085 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z1976 102),Z5859,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u113 Z2726 113),(R Z7374 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4077 u29 29) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5189 u78 78),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6754 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2887 u128 128),(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4530 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1427,Z5593,Z1427,Z1427⟩,⟨(R u109 Z2325 109),(R Z6973 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3111 45),(R Z7734 u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4962,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R (R Z5719 u29 29) u93 93),Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R Z7249 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R Z5124 u78 78),Z1112,Z1112⟩,⟨(R u102 Z1995 102),Z6218,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2770 102),Z7412,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4154 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1312,(R (R Z5364 u29 29) u93 93),Z1312,Z1312⟩,⟨(R u107 Z2228 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u122 Z2978 122),(R Z7589 u92 92),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4548 u29 29) u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1535,Z5621,Z1535,Z1535⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R (R Z3184 u58 58) u64 64),Z7773,(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨Z923,Z4999,Z923,Z923⟩,⟨(R u43 Z1804 43),(R (R Z5742 u29 29) u93 93),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2633,(R Z7293 u16 16),Z2633,Z2633⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3837,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1133,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1133,Z1133⟩,⟨Z2041,(R Z6354 u24 24),Z2041,Z2041⟩,⟨(R u23 Z2807 23),Z7441,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u122 Z1352 122),Z5409,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u43 Z2248 43),(R (R Z6862 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u122 Z2996 122),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨(R u45 Z627 45),Z4608,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u23 Z1577 23),(R (R Z5660 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2496 49),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3252,(R (R Z7807 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z983 u87 87),Z5018,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1859,Z5768,Z1859,Z1859⟩,⟨Z2663,(R Z7316 u16 16),Z2663,Z2663⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,Z5051,Z1021,Z1021⟩,⟨Z1889,Z5806,Z1889,Z1889⟩,⟨(R u49 Z2687 49),(R Z7344 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3883,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u23 Z1165 23),(R Z5175 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2081,Z6582,Z2081,Z2081⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7489 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z501,Z4492,Z501,Z501⟩,⟨Z1415,(R (R Z5461 u29 29) u93 93),Z1415,Z1415⟩,⟨(R u45 Z2308 45),Z6937,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3047,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R u79 Z772 79) u111 111),(R (R Z4941 u29 29) u93 93),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨Z1665,Z5705,Z1665,Z1665⟩,⟨(R u49 Z2528 49),Z7218,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (R Z5091 u29 29) u78 78) u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u102 Z1982 102),(R Z5966 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2745,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u8 Z249 8),Z4082,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1275 u29 29),(R (R Z5316 u29 29) u93 93),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R Z2178 u58 58),(R Z6775 u16 16),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R Z2891 u128 128),(R (R Z7560 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R Z4534 u29 29) u93 93),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1431,(R (R Z5601 u29 29) u93 93),Z1431,Z1431⟩,⟨Z2329,Z6983,Z2329,Z2329⟩,⟨(R u109 Z3134 109),(R (R (R Z7740 u64 64) u92 92) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4980 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1768 102),(R (R Z5723 u29 29) u93 93),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2579 49),Z7258,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),(R Z5128 u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2017,(R (R Z6246 u16 16) u24 24),Z2017,Z2017⟩,⟨(R u102 Z2774 102),(R Z7423 u24 24),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4172 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1319,(R (R Z5369 u29 29) u93 93),Z1319,Z1319⟩,⟨(R u107 Z2233 107),(R Z6823 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u122 Z2984 122),Z7601,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z596,(R (R Z4552 u29 29) u93 93),Z596,Z596⟩,⟨Z1539,Z5641,Z1539,Z1539⟩,⟨Z2435,(R (R Z7033 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u122 Z3201 122),Z7778,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z931,(R (R Z5003 u29 29) u93 93),Z931,Z931⟩,⟨(R u107 Z1819 107),(R (R Z5746 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2640,(R (R Z7297 u16 16) u92 92),Z2640,Z2640⟩,Z3553⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3860,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1137,(R Z5148 u78 78),Z1137,Z1137⟩,⟨(R Z2048 u111 111),(R Z6450 u24 24),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2819,(R Z7448 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨Z1361,Z5417,Z1361,Z1361⟩,⟨(R u43 Z2252 43),(R Z6901 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3002 43),(R (R Z7648 u24 24) u92 92),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z677,Z4702,Z677,Z677⟩,⟨(R u79 Z1604 79),Z5666,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u113 Z2508 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7829 u64 64) u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R Z988 u87 87),Z5024,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1867,Z5772,Z1867,Z1867⟩,⟨Z2667,(R (R Z7322 u16 16) u92 92),Z2667,Z2667⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,Z5056,Z1028,Z1028⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5816,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2708 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3922,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z5179 u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u102 Z2089 102),(R (R Z6626 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2869,(R Z7506 u24 24),Z2869,Z2869⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4513 u29 29) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1419,Z5477,Z1419,Z1419⟩,⟨(R u45 Z2312 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3075 u58 58) u64 64),Z7697,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R (R u79 Z776 79) u111 111),Z4949,(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5710 u29 29) u93 93),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R Z7228 u24 24) u92 92),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5101 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u102 Z1987 102),Z6042,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R Z2757 u38 38),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z4116,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1301 u93 93),Z5348,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2203,Z6784,Z2203,Z2203⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z7569 u24 24),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4540 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1435,(R (R Z5605 u29 29) u93 93),Z1435,Z1435⟩,⟨(R u45 Z2335 45),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z904,Z4987,Z904,Z904⟩,⟨Z1772,(R (R Z5734 u29 29) u93 93),Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1125,(R Z5135 u78 78),Z1125,Z1125⟩,⟨Z2022,(R Z6266 u16 16),Z2022,Z2022⟩,⟨Z2778,(R Z7428 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4180 u78 78),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨(R Z1333 u58 58),Z5373,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u107 Z2240 107),(R Z6843 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u122 Z2988 122),(R (R Z7617 u64 64) u128 128),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z609,Z4574,Z609,Z609⟩,⟨Z1560,Z5650,Z1560,Z1560⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7058 u16 16) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z7786 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z936,(R (R Z5008 u29 29) u93 93),Z936,Z936⟩,⟨Z1833,(R (R Z5750 u29 29) u93 93),Z1833,Z1833⟩,⟨Z2648,(R Z7303 u16 16),Z2648,Z2648⟩,Z3575⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨Z1142,(R Z5153 u78 78),Z1142,Z1142⟩,⟨(R u8 Z2056 8),(R Z6466 u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2834,Z7454,Z2834,Z2834⟩⟩,⟨⟨Z472,Z4360,Z472,Z472⟩,⟨Z1367,Z5438,Z1367,Z1367⟩,⟨(R u107 Z2272 107),(R Z6918 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3011 43),(R Z7654 u24 24),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4908 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5674,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2512 113),(R Z7175 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3322,(R (R Z7845 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z993,Z5036,Z993,Z993⟩,⟨Z1875,Z5778,Z1875,Z1875⟩,⟨Z2671,(R Z7327 u16 16),Z2671,Z2671⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1037 u92 92),(R Z5079 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1936 109),Z5848,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1242,(R Z5185 u78 78),Z1242,Z1242⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2876,Z7517,Z2876,Z2876⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4518 u29 29) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1423,Z5500,Z1423,Z1423⟩,⟨(R u109 Z2317 109),Z6967,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u122 Z3092 122),Z7707,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z822,(R (R Z4955 u29 29) u93 93),Z822,Z822⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5714 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7235 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R Z5118 u78 78),Z1102,Z1102⟩,⟨(R u102 Z1991 102),Z6102,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u102 Z2763 102),Z7402,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1307,Z5360,Z1307,Z1307⟩,⟨(R u43 Z2223 43),(R Z6796 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),Z7579,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4544 u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1531,Z5612,Z1531,Z1531⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7004,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R (R Z7767 u64 64) u92 92) u128 128),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z908,Z4992,Z908,Z908⟩,⟨Z1781,(R (R Z5738 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1129,Z1129⟩,⟨Z2032,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2032,Z2032⟩,⟨Z2787,(R (R (R Z7433 u24 24) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z406,Z4262,Z406,Z406⟩,⟨Z1341,Z5381,Z1341,Z1341⟩,⟨(R u43 Z2244 43),Z6851,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u122 Z2992 122),(R (R Z7631 u64 64) u128 128),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z615 u92 92),Z4586,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5656 u29 29) u93 93),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2483 u111 111),(R (R Z7108 u24 24) u92 92),(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨(R Z3235 u64 64),Z7797,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z970,Z5012,Z970,Z970⟩,⟨Z1850,Z5757,Z1850,Z1850⟩,⟨Z2659,(R (R Z7310 u16 16) u92 92),Z2659,Z2659⟩,Z3585⟩⟩,⟨⟨⟨Z177,Z3874,Z177,Z177⟩,⟨Z1146,(R Z5158 u78 78),Z1146,Z1146⟩,⟨Z2066,(R Z6482 u24 24),Z2066,Z2066⟩,⟨(R Z2838 u87 87),Z7458,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z478,(R (R Z4428 u29 29) u93 93),Z478,Z478⟩,⟨Z1404,Z5449,Z1404,Z1404⟩,⟨(R u107 Z2276 107),(R Z6923 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3031 107),(R Z7661 u24 24),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4912 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5679,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7184 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3337⟩,⟨⟨Z1003,Z5042,Z1003,Z1003⟩,⟨Z1880,Z5783,Z1880,Z1880⟩,⟨Z2675,(R (R (R Z7333 u16 16) u24 24) u92 92),Z2675,Z2675⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1016,Z5047,Z1016,Z1016⟩,⟨Z1886,Z5788,Z1886,Z1886⟩,⟨Z2680,(R (R Z7340 u16 16) u24 24),Z2680,Z2680⟩⟩,⟨⟨(R Z189 u72 72),Z3880,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u23 Z1162 23),(R Z5164 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u102 Z2077 102),(R Z6554 u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2846,(R (R Z7482 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z495,(R (R Z4470 u29 29) u93 93),Z495,Z495⟩,⟨(R Z1411 u92 92),(R (R Z5458 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),Z6933,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u79 Z758 79),(R Z4919 u78 78),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1653,Z5699,Z1653,Z1653⟩,⟨(R u49 Z2523 49),(R (R Z7214 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z1042,(R Z5086 u78 78),Z1042,Z1042⟩,⟨(R u102 Z1979 102),Z5865,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2731,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4078 u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5190 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2155,(R (R Z6763 u64 64) u128 128),Z2155,Z2155⟩,⟨(R Z2888 u128 128),Z7534,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R Z4531 u29 29) u93 93),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1428,Z5595,Z1428,Z1428⟩,⟨(R u109 Z2326 109),(R Z6976 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3113 45),(R Z7736 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4963,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1745,(R (R Z5720 u29 29) u93 93),Z1745,Z1745⟩,⟨Z2575,(R Z7253 u92 92),Z2575,Z2575⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R Z5125 u78 78),Z1113,Z1113⟩,⟨Z1996,(R (R Z6230 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2771,Z7414,Z2771,Z2771⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4166 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1313,(R (R Z5366 u29 29) u93 93),Z1313,Z1313⟩,⟨(R u107 Z2229 107),(R (R Z6819 u24 24) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u122 Z2979 122),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4549 u29 29) u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1536,Z5633,Z1536,Z1536⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u122 Z3189 122),(R (R Z7775 u64 64) u128 128),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z924,Z5000,Z924,Z924⟩,⟨Z1807,(R (R Z5743 u29 29) u93 93),Z1807,Z1807⟩,⟨Z2634,(R Z7294 u16 16),Z2634,Z2634⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1134,Z1134⟩,⟨(R Z2043 u111 111),Z6358,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2815,(R (R Z7443 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4326 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u122 Z1353 122),Z5411,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u43 Z2249 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u122 Z2997 122),(R (R Z7643 u24 24) u92 92),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),Z4620,(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨Z1579,(R (R Z5661 u29 29) u93 93),Z1579,Z1579⟩,⟨(R u49 Z2505 49),Z7142,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z984 u87 87),Z5019,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1861,Z5769,Z1861,Z1861⟩,⟨Z2664,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2664,Z2664⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,Z5053,Z1022,Z1022⟩,⟨Z1890,Z5811,Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R Z7349 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3884,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 Z1166 23),(R Z5176 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2083,Z6590,Z2083,Z2083⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7500 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z505,Z4500,Z505,Z505⟩,⟨Z1416,(R (R Z5462 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u45 Z2309 45),Z6942,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R u79 Z773 79) u111 111),Z4942,(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨(R Z1672 u92 92),Z5706,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2529 49),Z7223,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5095 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u102 Z1984 102),Z5994,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2749,(R Z7388 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z258 8),Z4088,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1278,(R (R Z5341 u29 29) u93 93),Z1278,Z1278⟩,⟨(R u122 Z2195 122),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u122 Z2195 122),(R u122 Z2195 122)⟩,⟨(R Z2892 u128 128),(R (R Z7563 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4535 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1432,(R (R Z5602 u29 29) u93 93),Z1432,Z1432⟩,⟨(R u45 Z2330 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3137 109),(R Z7743 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4981,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1769 102),(R (R Z5724 u29 29) u93 93),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2602 113),Z7259,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3458⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,⟨Z1122,(R Z5129 u78 78),Z1122,Z1122⟩,⟨Z2018,(R Z6250 u16 16),Z2018,Z2018⟩,⟨Z2775,(R (R Z7424 u24 24) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u8 Z366 8),(R Z4174 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1321,(R (R Z5370 u29 29) u93 93),Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R Z6824 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u122 Z2985 122),(R (R Z7604 u64 64) u128 128),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z602,Z4554,Z602,Z602⟩,⟨(R Z1541 u29 29),Z5645,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R Z2456 u64 64),(R Z7043 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u122 Z3202 122),(R (R Z7781 u64 64) u128 128),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z932,(R (R Z5005 u29 29) u93 93),Z932,Z932⟩,⟨(R u107 Z1827 107),(R (R Z5747 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R Z7298 u16 16),Z2645,Z2645⟩,Z3569⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3861,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1138,(R Z5150 u78 78),Z1138,Z1138⟩,⟨Z2049,(R (R Z6454 u24 24) u92 92),Z2049,Z2049⟩,⟨Z2821,(R Z7450 u92 92),Z2821,Z2821⟩⟩,⟨⟨Z466,Z4352,Z466,Z466⟩,⟨Z1362,Z5431,Z1362,Z1362⟩,⟨(R u107 Z2269 107),(R Z6905 u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3005 43),(R (R Z7649 u24 24) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z679,Z4704,Z679,Z679⟩,⟨Z1605,Z5667,Z1605,Z1605⟩,⟨(R u113 Z2509 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3263 u111 111),(R (R Z7831 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z989,Z5025,Z989,Z989⟩,⟨Z1869,Z5773,Z1869,Z1869⟩,⟨Z2668,(R Z7323 u16 16),Z2668,Z2668⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z5076 u78 78),Z1031,Z1031⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5839,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2712 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4050 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5182 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2092,Z6638,Z2092,Z2092⟩,⟨Z2870,(R Z7507 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4514 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1420,Z5478,Z1420,Z1420⟩,⟨(R u109 Z2314 109),(R Z6959 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3077 u64 64),Z7700,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z809 79),Z4950,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5711 u29 29) u93 93),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),(R Z7229 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z5115 u78 78),Z1095,Z1095⟩,⟨(R u102 Z1988 102),(R Z6054 u24 24),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R Z2759 u38 38),(R Z7399 u24 24),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z4120,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1302 u93 93),(R (R Z5352 u29 29) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2213 43),Z6788,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z7570 u24 24),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z565,(R (R Z4541 u29 29) u93 93),Z565,Z565⟩,⟨Z1437,(R (R Z5606 u29 29) u93 93),Z1437,Z1437⟩,⟨(R u45 Z2336 45),Z7001,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3153 u93 93),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z905,Z4988,Z905,Z905⟩,⟨(R u102 Z1774 102),(R (R Z5735 u29 29) u93 93),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2612 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩⟩,⟨⟨⟨Z113,Z3826,Z113,Z113⟩,⟨Z1126,(R Z5136 u78 78),Z1126,Z1126⟩,⟨Z2025,(R Z6270 u16 16),Z2025,Z2025⟩,⟨(R u102 Z2779 102),(R Z7429 u24 24),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4182 u78 78),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1338,Z5377,Z1338,Z1338⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u122 Z2989 122),(R (R Z7622 u64 64) u128 128),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R Z612 u92 92),Z4578,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1563,Z5651,Z1563,Z1563⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,(R (R Z7790 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u23 Z941 23),(R (R Z5009 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1837,(R (R Z5751 u29 29) u93 93),Z1837,Z1837⟩,⟨Z2650,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2650,Z2650⟩,Z3579⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z1143,(R Z5154 u78 78),Z1143,Z1143⟩,⟨Z2057,(R Z6470 u24 24),Z2057,Z2057⟩,⟨(R Z2835 u87 87),Z7455,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z474,(R (R Z4425 u29 29) u93 93),Z474,Z474⟩,⟨Z1371,Z5440,Z1371,Z1371⟩,⟨(R u107 Z2273 107),(R Z6919 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3016 43),(R Z7656 u24 24),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4909 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1625,Z5675,Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R Z7177 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R (R Z7847 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z997,Z5038,Z997,Z997⟩,⟨Z1876,Z5779,Z1876,Z1876⟩,⟨Z2672,(R Z7328 u16 16),Z2672,Z2672⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R Z5082 u78 78),Z1038,Z1038⟩,⟨(R u102 Z1970 102),Z5851,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2719 113),(R Z7362 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4073,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1245,(R Z5186 u78 78),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6722,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,(R Z7522 u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4520 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1424,Z5502,Z1424,Z1424⟩,⟨(R u109 Z2322 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7711 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4959,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5715 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z5120 u78 78),Z1103,Z1103⟩,⟨(R u102 Z1992 102),(R Z6106 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2764,Z7406,Z2764,Z2764⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨Z1308,Z5361,Z1308,Z1308⟩,⟨(R u43 Z2224 43),Z6801,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u122 Z2973 122),Z7583,(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4545 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1532,Z5614,Z1532,Z1532⟩,⟨(R u109 Z2358 109),Z7005,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3181 u58 58) u64 64),Z7770,(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨Z920,Z4993,Z920,Z920⟩,⟨Z1784,(R (R Z5739 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1130,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1130,Z1130⟩,⟨Z2034,(R Z6302 u24 24),Z2034,Z2034⟩,⟨Z2795,Z7435,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4270 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u122 Z1342 122),Z5385,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u43 Z2245 43),(R (R Z6855 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u122 Z2993 122),(R (R Z7633 u24 24) u92 92),(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨(R Z616 u92 92),Z4598,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5657 u29 29) u93 93),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7109 u24 24),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨(R Z3236 u64 64),Z7798,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z971,Z5014,Z971,Z971⟩,⟨Z1853,Z5758,Z1853,Z1853⟩,⟨Z2660,(R Z7312 u16 16),Z2660,Z2660⟩,Z3601⟩⟩,⟨⟨⟨Z181,Z3875,Z181,Z181⟩,⟨Z1147,(R Z5159 u78 78),Z1147,Z1147⟩,⟨(R u8 Z2067 8),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2839 u87 87),(R (R Z7460 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z480,Z4450,Z480,Z480⟩,⟨(R Z1407 u92 92),Z5451,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6925 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3033 107),(R Z7663 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4914 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5687,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3339⟩,⟨⟨Z1004,Z5043,Z1004,Z1004⟩,⟨Z1882,Z5784,Z1882,Z1882⟩,⟨Z2676,(R (R Z7334 u16 16) u24 24),Z2676,Z2676⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z5048,Z1018,Z1018⟩,⟨Z1887,Z5800,Z1887,Z1887⟩,⟨Z2681,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R Z190 u72 72),Z3881,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1163 23),(R Z5173 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u102 Z2078 102),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2852,(R (R Z7485 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z499,(R (R Z4472 u29 29) u93 93),Z499,Z499⟩,⟨Z1412,(R (R Z5459 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u45 Z2305 45),(R Z6934 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u107 Z3044 107),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u79 Z764 79),(R Z4920 u78 78),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1654,Z5700,Z1654,Z1654⟩,⟨(R u49 Z2525 49),(R Z7215 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1067 u29 29),(R Z5087 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u102 Z1980 102),Z5866,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2734,(R Z7379 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z244,(R (R Z4079 u29 29) u93 93),Z244,Z244⟩,⟨(R Z1253 u72 72),(R Z5191 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2176 u58 58),(R Z6766 u16 16),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z2889,(R (R Z7538 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4532 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1429,(R (R Z5598 u29 29) u93 93),Z1429,Z1429⟩,⟨(R u109 Z2327 109),(R Z6978 u24 24),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3117 45),(R Z7737 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4965,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1754 u38 38),(R (R Z5721 u29 29) u93 93),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2576 49),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5126 u78 78),Z1114,Z1114⟩,⟨Z2002,(R Z6234 u16 16),Z2002,Z2002⟩,⟨(R u102 Z2772 102),Z7419,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4168 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1315,(R (R Z5367 u29 29) u93 93),Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R Z6820 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u122 Z2982 122),Z7598,(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z592,(R (R Z4550 u29 29) u93 93),Z592,Z592⟩,⟨Z1537,Z5634,Z1537,Z1537⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u122 Z3191 122),Z7776,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z927,Z5001,Z927,Z927⟩,⟨(R u107 Z1815 107),(R (R Z5744 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2636,(R (R Z7295 u16 16) u24 24),Z2636,Z2636⟩,Z3536⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨Z1135,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1135,Z1135⟩,⟨(R Z2044 u111 111),Z6366,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2816,(R Z7444 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4328 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1354 u92 92),Z5414,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u122 Z2998 122),(R (R Z7644 u24 24) u92 92),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),Z4666,(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u23 Z1581 23),(R (R Z5662 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2506 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7814 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R Z985 u87 87),Z5020,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1862,Z5770,Z1862,Z1862⟩,⟨Z2665,(R (R Z7320 u16 16) u24 24),Z2665,Z2665⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z5054,Z1025,Z1025⟩,⟨(R u45 Z1904 45),Z5814,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2693 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R u23 Z1167 23),(R Z5177 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z2086 102),(R (R Z6598 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7502 u24 24) u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4504,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1417,(R (R Z5463 u29 29) u93 93),Z1417,Z1417⟩,⟨(R u45 Z2310 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7694 u92 92),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R (R u79 Z774 79) u111 111),Z4943,(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5707,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1091 u87 87),(R Z5096 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1985 102),Z6014,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2752,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨(R u8 Z261 8),Z4112,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1283,Z5343,Z1283,Z1283⟩,⟨(R u122 Z2200 122),Z6779,(R u122 Z2200 122),(R u122 Z2200 122)⟩,⟨(R Z2916 u58 58),(R Z7567 u24 24),(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z4536 u29 29) u93 93),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1433,(R (R Z5603 u29 29) u93 93),Z1433,Z1433⟩,⟨(R u45 Z2332 45),(R Z6992 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3139 109),(R Z7744 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z883,Z4982,Z883,Z883⟩,⟨(R u102 Z1770 102),(R (R Z5732 u29 29) u93 93),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2603 113),Z7260,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1123,(R Z5131 u78 78),Z1123,Z1123⟩,⟨Z2020,(R (R Z6254 u16 16) u92 92),Z2020,Z2020⟩,⟨(R u102 Z2776 102),(R Z7425 u24 24),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4176 u78 78),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1324,(R (R Z5371 u29 29) u93 93),Z1324,Z1324⟩,⟨(R u107 Z2238 107),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u122 Z2986 122),Z7607,(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨Z604,Z4562,Z604,Z604⟩,⟨Z1556,Z5646,Z1556,Z1556⟩,⟨(R Z2457 u16 16),(R (R Z7052 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u122 Z3203 122),Z7782,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z933,(R (R Z5006 u29 29) u93 93),Z933,Z933⟩,⟨(R u107 Z1828 107),(R (R Z5748 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,(R Z7301 u16 16),Z2646,Z2646⟩,Z3570⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3862,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1140,(R Z5151 u78 78),Z1140,Z1140⟩,⟨Z2054,(R Z6458 u24 24),Z2054,Z2054⟩,⟨Z2827,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z470,Z4354,Z470,Z470⟩,⟨Z1365,(R (R Z5432 u29 29) u93 93),Z1365,Z1365⟩,⟨(R u107 Z2270 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3007 43),(R (R (R (R Z7651 u24 24) u64 64) u92 92) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z688,(R Z4905 u78 78),Z688,Z688⟩,⟨(R u79 Z1608 79),Z5669,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u113 Z2510 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,(R (R Z7836 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z991,Z5026,Z991,Z991⟩,⟨Z1870,Z5774,Z1870,Z1870⟩,⟨Z2669,(R Z7324 u16 16),Z2669,Z2669⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1034,Z1034⟩,⟨(R u109 Z1930 109),Z5841,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4052 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1238,(R Z5183 u78 78),Z1238,Z1238⟩,⟨(R Z2100 u72 72),Z6674,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2872,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4515 u29 29) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1421,Z5494,Z1421,Z1421⟩,⟨(R u109 Z2315 109),Z6960,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3078 u58 58) u64 64),Z7702,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z810 79),Z4953,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1678,(R (R Z5712 u29 29) u93 93),Z1678,Z1678⟩,⟨(R u113 Z2552 113),(R Z7232 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1100,Z1100⟩,⟨(R u102 Z1989 102),Z6066,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R Z2760 u38 38),Z7400,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4142 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1305 u93 93),Z5353,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2214 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2930 113),(R Z7574 u24 24),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z568,(R (R Z4542 u29 29) u93 93),Z568,Z568⟩,⟨Z1438,(R (R Z5607 u29 29) u93 93),Z1438,Z1438⟩,⟨(R u45 Z2339 45),Z7002,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z906,Z4990,Z906,Z906⟩,⟨(R u102 Z1775 102),(R (R Z5736 u29 29) u93 93),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2613 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R Z5137 u78 78),Z1127,Z1127⟩,⟨Z2028,(R Z6274 u16 16),Z2028,Z2028⟩,⟨(R u102 Z2780 102),(R Z7430 u24 24),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4186 u78 78),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1339,Z5378,Z1339,Z1339⟩,⟨Z2242,Z6849,Z2242,Z2242⟩,⟨(R u122 Z2990 122),(R (R Z7626 u64 64) u128 128),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z613,Z4582,Z613,Z613⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5653 u29 29) u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2479,(R (R Z7081 u64 64) u128 128),Z2479,Z2479⟩,⟨(R Z3232 u64 64),(R (R Z7793 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u23 Z953 23),(R (R Z5010 u29 29) u93 93),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1840,(R (R Z5752 u29 29) u93 93),Z1840,Z1840⟩,⟨Z2651,(R Z7307 u16 16),Z2651,Z2651⟩,Z3581⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1144,(R Z5155 u78 78),Z1144,Z1144⟩,⟨(R u8 Z2058 8),(R Z6474 u24 24),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2836 u87 87),Z7456,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z475,(R (R Z4426 u29 29) u93 93),Z475,Z475⟩,⟨Z1385,Z5442,Z1385,Z1385⟩,⟨(R u107 Z2274 107),(R (R Z6920 u16 16) u24 24),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3018 43),(R Z7657 u24 24),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4910 u29 29) u78 78) u93 93),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1626,Z5677,Z1626,Z1626⟩,⟨(R u113 Z2514 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R (R Z7850 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z998,Z5039,Z998,Z998⟩,⟨Z1878,Z5780,Z1878,Z1878⟩,⟨Z2673,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2673,Z2673⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1039 u92 92),(R Z5083 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z1973 102),Z5854,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2720 113),(R Z7366 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4074,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5187 u78 78),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,(R Z7523 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4528 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1425,(R (R Z5587 u29 29) u93 93),Z1425,Z1425⟩,⟨(R u109 Z2323 109),(R Z6971 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R (R Z7729 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4960,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5716 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z7247 u64 64) u128 128),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,(R Z5122 u78 78),Z1104,Z1104⟩,⟨(R u102 Z1993 102),(R Z6170 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u102 Z2768 102),(R (R Z7410 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1309,Z5362,Z1309,Z1309⟩,⟨(R u43 Z2225 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u122 Z2975 122),(R (R Z7587 u64 64) u128 128),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4546 u29 29) u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1533,Z5616,Z1533,Z1533⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7006,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3182 u64 64),Z7771,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z921,Z4996,Z921,Z921⟩,⟨(R u43 Z1789 43),(R (R Z5740 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R (R Z7289 u64 64) u128 128),Z2626,Z2626⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1131,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1131,Z1131⟩,⟨Z2035,Z6314,Z2035,Z2035⟩,⟨(R u23 Z2796 23),Z7436,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4272 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u122 Z1343 122),Z5404,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u43 Z2246 43),Z6856,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u122 Z2994 122),(R Z7634 u24 24),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z617 u92 92),Z4604,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1571 u78 78),(R (R Z5658 u29 29) u93 93),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (R (R Z7117 u24 24) u64 64) u128 128),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨Z3248,(R (R Z7802 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z972,Z5015,Z972,Z972⟩,⟨Z1856,Z5759,Z1856,Z1856⟩,⟨Z2661,(R Z7314 u16 16),Z2661,Z2661⟩,Z3613⟩⟩,⟨⟨⟨Z182,Z3876,Z182,Z182⟩,⟨(R u23 Z1159 23),(R Z5161 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2068 8),Z6498,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2840,Z7463,Z2840,Z2840⟩⟩,⟨⟨Z483,Z4456,Z483,Z483⟩,⟨(R Z1408 u92 92),(R (R Z5454 u29 29) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2278 107),(R Z6927 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3035 107),(R Z7664 u24 24),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4916 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5690,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7190 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3347⟩,⟨⟨Z1005,Z5044,Z1005,Z1005⟩,⟨Z1883,Z5785,Z1883,Z1883⟩,⟨Z2677,(R (R Z7335 u16 16) u24 24),Z2677,Z2677⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,Z5050,Z1019,Z1019⟩,⟨Z1888,Z5805,Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z191,Z3882,Z191,Z191⟩,⟨(R u23 Z1164 23),(R Z5174 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2080,Z6574,Z2080,Z2080⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7487 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z500,Z4480,Z500,Z500⟩,⟨Z1414,(R (R Z5460 u29 29) u93 93),Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6935,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3045 107),(R Z7682 u24 24),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u79 Z767 79),Z4940,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1659,Z5701,Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R Z7217 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1078,(R Z5089 u78 78),Z1078,Z1078⟩,⟨(R u102 Z1981 102),Z5872,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2736,(R Z7383 u16 16),Z2736,Z2736⟩⟩,⟨⟨Z247,(R (R Z4080 u29 29) u93 93),Z247,Z247⟩,⟨Z1254,(R Z5192 u78 78),Z1254,Z1254⟩,⟨Z2177,(R (R Z6769 u16 16) u92 92),Z2177,Z2177⟩,⟨(R Z2890 u128 128),(R (R Z7545 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4533 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1430,(R (R Z5599 u29 29) u93 93),Z1430,Z1430⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R (R Z6981 u24 24) u64 64) u128 128),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u45 Z3119 45),(R Z7738 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4979,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1756 u38 38),(R (R Z5722 u29 29) u93 93),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2578 49),Z7257,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1115,Z1115⟩,⟨Z2015,(R Z6238 u16 16),Z2015,Z2015⟩,⟨Z2773,(R (R Z7422 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z357 8),(R Z4170 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1318,(R (R Z5368 u29 29) u93 93),Z1318,Z1318⟩,⟨(R u107 Z2232 107),(R Z6821 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u122 Z2983 122),Z7599,(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z593,(R (R Z4551 u29 29) u93 93),Z593,Z593⟩,⟨Z1538,Z5635,Z1538,Z1538⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7030 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3193,Z7777,Z3193,Z3193⟩⟩,⟨⟨Z930,(R (R Z5002 u29 29) u93 93),Z930,Z930⟩,⟨(R u107 Z1818 107),(R (R Z5745 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2639,(R Z7296 u16 16),Z2639,Z2639⟩,Z3540⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z1136,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1136,Z1136⟩,⟨(R Z2046 u111 111),(R (R Z6446 u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2818,(R Z7445 u92 92),Z2818,Z2818⟩⟩,⟨⟨Z455,Z4334,Z455,Z455⟩,⟨Z1360,Z5416,Z1360,Z1360⟩,⟨(R u43 Z2251 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,(R (R Z7647 u24 24) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z676,Z4698,Z676,Z676⟩,⟨(R u23 Z1590 23),Z5665,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2507 113),Z7160,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7816 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z986,Z5022,Z986,Z986⟩,⟨Z1863,Z5771,Z1863,Z1863⟩,⟨Z2666,(R Z7321 u16 16),Z2666,Z2666⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,Z5055,Z1027,Z1027⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5815,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u49 Z2694 49),(R (R Z7353 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1168 23),(R Z5178 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u102 Z2087 102),Z6606,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2867,(R Z7503 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R Z507 u78 78),Z4510,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1418,Z5476,Z1418,Z1418⟩,⟨(R u45 Z2311 45),(R Z6947 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R (R u79 Z775 79) u111 111),Z4947,(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5708 u29 29) u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),(R Z7227 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1093 u93 93),(R Z5098 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u102 Z1986 102),(R Z6038 u16 16),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2756,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R Z272 u38 38),Z4114,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1284,Z5347,Z1284,Z1284⟩,⟨(R u122 Z2201 122),(R Z6783 u92 92),(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R Z7568 u24 24) u92 92),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z4538 u29 29) u93 93),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1434,(R (R Z5604 u29 29) u93 93),Z1434,Z1434⟩,⟨(R u45 Z2333 45),(R Z6993 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3143 109),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z894,Z4986,Z894,Z894⟩,⟨Z1771,(R (R Z5733 u29 29) u93 93),Z1771,Z1771⟩,⟨(R u113 Z2604 113),Z7261,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1124,(R Z5133 u78 78),Z1124,Z1124⟩,⟨Z2021,(R Z6258 u16 16),Z2021,Z2021⟩,⟨(R u102 Z2777 102),(R Z7426 u24 24),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4178 u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1330 u58 58),(R (R Z5372 u29 29) u93 93),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u107 Z2239 107),(R Z6840 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u122 Z2987 122),(R (R Z7611 u64 64) u128 128),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z606,Z4570,Z606,Z606⟩,⟨Z1558,Z5647,Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7056 u16 16) u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3204,Z7783,Z3204,Z3204⟩⟩,⟨⟨Z934,(R (R Z5007 u29 29) u93 93),Z934,Z934⟩,⟨(R u107 Z1830 107),(R (R Z5749 u29 29) u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2647,(R Z7302 u16 16),Z2647,Z2647⟩,Z3572⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3863,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1141,(R Z5152 u78 78),Z1141,Z1141⟩,⟨Z2055,(R Z6462 u24 24),Z2055,Z2055⟩,⟨Z2830,Z7453,Z2830,Z2830⟩⟩,⟨⟨Z471,Z4358,Z471,Z471⟩,⟨Z1366,Z5437,Z1366,Z1366⟩,⟨(R u107 Z2271 107),(R Z6917 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),(R Z7652 u24 24),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4906 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u79 Z1617 79),Z5670,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2511 113),(R Z7173 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R (R Z7839 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z992,Z5028,Z992,Z992⟩,⟨Z1873,Z5777,Z1873,Z1873⟩,⟨Z2670,(R Z7325 u16 16),Z2670,Z2670⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1036 u92 92),(R Z5078 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1931 109),Z5842,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1240,(R Z5184 u78 78),Z1240,Z1240⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6698 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2873,(R Z7512 u92 92),Z2873,Z2873⟩⟩,⟨⟨Z512,(R (R Z4516 u29 29) u93 93),Z512,Z512⟩,⟨Z1422,Z5499,Z1422,Z1422⟩,⟨(R u109 Z2316 109),Z6962,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u122 Z3080 122),(R (R Z7704 u64 64) u128 128),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R u79 Z813 79),Z4954,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5713 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7234 u24 24),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,(R Z5117 u78 78),Z1101,Z1101⟩,⟨(R u102 Z1990 102),(R (R Z6098 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2762,(R Z7401 u92 92),Z2762,Z2762⟩⟩,⟨⟨Z300,(R Z4144 u78 78),Z300,Z300⟩,⟨(R Z1306 u93 93),Z5358,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2222 43),(R Z6794 u24 24),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,(R (R Z4543 u29 29) u93 93),Z579,Z579⟩,⟨Z1519,Z5611,Z1519,Z1519⟩,⟨(R u109 Z2356 109),Z7003,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3179 u58 58) u64 64),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z907,(R (R Z4991 u29 29) u93 93),Z907,Z907⟩,⟨(R u102 Z1776 102),(R (R Z5737 u29 29) u93 93),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2614 113),Z7278,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1128,Z1128⟩,⟨Z2029,(R Z6278 u16 16),Z2029,Z2029⟩,⟨Z2782,(R Z7431 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4188 u78 78),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u122 Z1340 122),Z5379,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u43 Z2243 43),Z6850,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u122 Z2991 122),(R (R Z7629 u64 64) u128 128),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z614 u92 92),Z4584,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5654 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7094 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨(R Z3234 u64 64),(R (R Z7795 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z960,(R (R Z5011 u29 29) u93 93),Z960,Z960⟩,⟨Z1849,Z5756,Z1849,Z1849⟩,⟨Z2652,(R (R Z7308 u16 16) u24 24),Z2652,Z2652⟩,Z3582⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,⟨Z1145,(R Z5156 u78 78),Z1145,Z1145⟩,⟨(R u8 Z2059 8),(R Z6478 u24 24),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2837 u87 87),Z7457,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z477,(R (R Z4427 u29 29) u93 93),Z477,Z477⟩,⟨Z1397,(R (R Z5443 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u107 Z2275 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3028 107),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z696,(R Z4911 u78 78),Z696,Z696⟩,⟨(R (R Z1646 u16 16) u24 24),Z5678,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),(R Z7179 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3335⟩,⟨⟨Z999,Z5041,Z999,Z999⟩,⟨Z1879,Z5782,Z1879,Z1879⟩,⟨Z2674,(R (R Z7332 u16 16) u24 24),Z2674,Z2674⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1040 u92 92),(R Z5084 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z1975 102),Z5858,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2725 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5188 u78 78),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6748 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,(R Z7526 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4529 u29 29) u93 93),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1426,Z5589,Z1426,Z1426⟩,⟨(R u109 Z2324 109),(R (R Z6972 u24 24) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),(R Z7733 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4961,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5718 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7248 u92 92),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5123 u78 78),Z1105,Z1105⟩,⟨(R u102 Z1994 102),Z6198,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2769,(R Z7411 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1310,(R (R Z5363 u29 29) u93 93),Z1310,Z1310⟩,⟨(R u107 Z2226 107),Z6809,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u122 Z2976 122),(R Z7588 u92 92),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨Z589,(R (R Z4547 u29 29) u93 93),Z589,Z589⟩,⟨Z1534,Z5620,Z1534,Z1534⟩,⟨(R u109 Z2361 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3183 u58 58),Z7772,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z922,Z4997,Z922,Z922⟩,⟨(R u43 Z1793 43),(R (R Z5741 u29 29) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2628,(R (R Z7291 u64 64) u128 128),Z2628,Z2628⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1132,Z1132⟩,⟨Z2038,(R (R Z6346 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u23 Z2797 23),Z7439,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z437 65),Z4317,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 Z1351 122),Z5408,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u43 Z2247 43),Z6858,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u122 Z2995 122),(R Z7639 u24 24),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z618,Z4606,Z618,Z618⟩,⟨Z1572,(R (R Z5659 u29 29) u93 93),Z1572,Z1572⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7131 u92 92),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨Z3250,Z7803,Z3250,Z3250⟩⟩,⟨⟨Z982,Z5017,Z982,Z982⟩,⟨Z1858,Z5760,Z1858,Z1858⟩,⟨Z2662,(R Z7315 u16 16),Z2662,Z2662⟩,Z3614⟩⟩,⟨⟨⟨Z187,Z3877,Z187,Z187⟩,⟨(R u23 Z1160 23),(R Z5162 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u8 Z2069 8),(R (R Z6530 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2841,(R (R Z7467 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z488,Z4460,Z488,Z488⟩,⟨(R Z1409 u92 92),(R (R Z5455 u29 29) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),(R Z6928 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4917 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5691,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z7193,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3351⟩,⟨⟨Z1009,Z5045,Z1009,Z1009⟩,⟨Z1884,Z5786,Z1884,Z1884⟩,⟨Z2678,(R (R Z7337 u16 16) u24 24),Z2678,Z2678⟩,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42522 ok42522)
