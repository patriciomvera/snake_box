import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s39229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157563659344281824) (lf 936826793187835918) (lf 57349)) (node (lf 1053944578930204834) (lf 954870336271843392) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119310502109321) (lf 927847081589604398) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1062965522482430002) (lf 15503777959) (lf 15503777959))) (node (node (lf 83572078723204) (lf 3162419) (lf 134151156957244) (lf 83572078723204)) (node (lf 8929061901273685835922) (lf 9297978751853001097240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434573) (lf 9150593976835685220424) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 140753462091886) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253525) (lf 3473761) (lf 8781695105466144456742) (lf 1253525)) (node (lf 12953526425) (lf 116560447045686) (lf 12953526425) (lf 12953526425)) (node (lf 2023641) (lf 122609505796108) (lf 2023641) (lf 2023641)) (node (lf 141303419314385) (lf 9002803816279254106120) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 123158188531864) (lf 10939990040) (lf 1062950674377441336) (lf 123158188531864)) (node (lf 141300197744801) (lf 131948911902760) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622460577) (lf 140751649669156) (lf 123709622460577) (lf 123709622460577)) (node (lf 13872496543863466164280) (lf 96761050169356) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1153055654555844622) (lf 1204363)) (node (lf 61026184060971) (lf 1117004870861127756) (lf 61026184060971) (lf 61026184060971)) (node (lf 15772278987) (lf 1117015860944044078) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487591464) (lf 140751649833016) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624500363) (lf 3375425) (lf 1062977066146562152) (lf 13624500363)) (node (lf 1499191) (lf 9298077831044803428376) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 1004392885984198664) (lf 7583965257) (lf 7583965257)) (node (lf 7584211047) (lf 6493893499862860808200) (lf 7584211047) (lf 7584211047))) (node (node (lf 12282159251) (lf 3178861) (lf 1153019372953288752) (lf 12282159251)) (node (lf 138001528610995) (lf 113262583201856) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385241) (lf 1004399483456716814) (lf 5973385241) (lf 5973385241)) (node (lf 16443662515) (lf 882780298319200264) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026915284114751620) (lf 548910) (lf 936856480001851452) (lf 1026915284114751620)) (node (lf 55531042054213) (lf 918839882200645672) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 1062972118746890278) (lf 1892581) (lf 1892581)) (node (lf 9187586568371679461560) (lf 140750239547404) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 792724804620124198) (lf 11074084997)) (node (lf 61027123585039) (lf 100065759117336) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827939109294114947084) (lf 8855337977568157040698) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1004410481794383934) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288457229) (lf 3424585) (lf 6789194542823244169252) (lf 3288457229)) (node (lf 105015642841255) (lf 15033172008) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080987069898653896) (lf 950373879711924232) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 131407344877774) (lf 1071944681372106760) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 101715631349911) (lf 3539313) (lf 8560145030894435418160) (lf 101715631349911)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 1004407180440879124) (lf 16711884953) (lf 16711884953)) (node (lf 139104933028083) (lf 1153035862943596552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 22542605918217) (lf 14228676692) (lf 7674728344649111994430) (lf 22542605918217)) (node (lf 5302198343) (lf 1135039055815114792) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 1044957720505810986) (lf 7852597349) (lf 7852597349)) (node (lf 2072701) (lf 6125057700878335901710) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 1071953479075741744) (lf 11208351879)) (node (lf 12886352044) (lf 1008889885857480728) (lf 12886352044) (lf 12886352044)) (node (lf 131405666967755) (lf 9150503900445091135552) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 1098994320709419076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422773267) (lf 3490133) (lf 1153014974235623462) (lf 3422773267)) (node (lf 66524816023607) (lf 12214255662) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098997070630109380) (lf 122606686879756) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192107241) (lf 747672308961034248) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1270046982567772170) (lf 3539321) (lf 1153051258790969392) (lf 1270046982567772170)) (node (lf 12819316918) (lf 138554572243056) (lf 12819316918) (lf 12819316918)) (node (lf 1126021966727823514) (lf 17181179987) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9298276040563618513108) (lf 10737909772) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 57727649128457) (lf 131954482479144) (lf 8781695128555888640080) (lf 57727649128457)) (node (lf 57729796874249) (lf 1080976072298594380) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 1004417077924724784) (lf 16443547845) (lf 16443547845)) (node (lf 140754468897004) (lf 6494019603950962294798) (lf 140754468897004) (lf 140754468897004))))) (node (node (node (node (lf 155659) (lf 1157561459784024256) (lf 7674701296663068655630) (lf 155659)) (node (lf 97318390292645) (lf 1135014321366990912) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 1116998268757737518) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 116010825252920) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 109961364447364) (lf 3359031) (lf 1044939577892864062) (lf 109961364447364)) (node (lf 12013838485) (lf 9150422813661565763608) (lf 12013838485) (lf 12013838485)) (node (lf 5436465225) (lf 8855446073854818779212) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091565) (lf 87970057125896) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295441557) (lf 3162467) (lf 1153018273038991402) (lf 14295441557)) (node (lf 1116998273120780440) (lf 138550679928886) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728663) (lf 129757338238988) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014928) (lf 7674647250169005228040) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 417827) (lf 837753097467224088) (lf 1153025970560024632) (lf 417827)) (node (lf 141300197630113) (lf 864791188308672552) (lf 141300197630113) (lf 141300197630113)) (node (lf 1013431976446263456) (lf 950356289538883622) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 141303956300021) (lf 1062946276330831884) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 1062930883168141332) (lf 7158066364012550996100)) (node (lf 34637904994319) (lf 1080980471888609364) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928551710789) (lf 7379535399074901999670) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 116011630624828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1207006482449645572) (lf 3506497) (lf 1099008062188847212) (lf 1207006482449645572)) (node (lf 31339772698647) (lf 8855392002071987912728) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595533) (lf 950356287525617672) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449960527) (lf 8559928836122088685576) (lf 7449960527) (lf 7449960527))) (node (node (lf 31337759301653) (lf 3309933) (lf 7674674293757002055728) (lf 31337759301653)) (node (lf 138001260109995) (lf 136352327729216) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 1004407180038225934) (lf 8120901705) (lf 8120901705)) (node (lf 2007157) (lf 140746615652360) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120685952419553314) (lf 12214362166) (lf 1044949469739221052) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 1135012667535654952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 140752454991910) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 140753058463756) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 140748629737510) (lf 13221798021)) (node (lf 35737416622121) (lf 112160387203096) (lf 35737416622121) (lf 35737416622121)) (node (lf 1062963875027697860) (lf 9150503897146556252218) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449960491) (lf 1044957721847988286) (lf 7449960491) (lf 7449960491))) (node (node (lf 5436219407) (lf 3391821) (lf 1153019372147982372) (lf 5436219407)) (node (lf 135801968418983) (lf 1409070) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745107) (lf 1062965519663857672) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 6493992579054663139336) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094446217) (lf 3178869) (lf 7674728336952530599984) (lf 101715094446217)) (node (lf 35738356211759) (lf 123159127523406) (lf 35738356211759) (lf 35738356211759)) (node (lf 680011) (lf 116009886548010) (lf 680011) (lf 680011)) (node (lf 16980549875) (lf 1153052355618258952) (lf 16980549875) (lf 16980549875))) (node (node (lf 57727649128487) (lf 16107724912) (lf 8707800055974254477374) (lf 57727649128487)) (node (lf 15503794375) (lf 837769597792239670) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1098994318964588586) (lf 7315693637) (lf 7315693637)) (node (lf 68727329235005) (lf 7674584203072756809742) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 855781796473192498) (lf 7305658333200028598407)) (node (lf 1466419) (lf 954857689203769368) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 9150512907644345892928) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 140752455336016) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 3473751) (lf 8560081975002093977638) (lf 1220629)) (node (lf 35737953443865) (lf 13690830894) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098995421161226388) (lf 122607358050316) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419363561) (lf 1153012773199069192) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550627475) (lf 3391869) (lf 1062947375842558002) (lf 12550627475)) (node (lf 35738356228145) (lf 112161729380392) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 950352990869733412) (lf 6241820749) (lf 6241820749)) (node (lf 974963) (lf 17181179916) (lf 974963) (lf 974963))) (node (node (lf 89464347826477860678565896) (lf 123156846370912) (lf 1153052360450097232) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 1135020367338766414) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 1062972119417978928) (lf 1892455) (lf 1892455)) (node (lf 210014640652350) (lf 7010555459613533536270) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8707800029585975410702) (lf 1138821)) (node (lf 96768634470564) (lf 954873077803057219) (lf 96768634470564) (lf 96768634470564)) (node (lf 8560262138234951729288) (lf 1117004865827602478) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 1004417078461595704) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885787659) (lf 3211577) (lf 140750240350270) (lf 2885787659)) (node (lf 16443187365) (lf 8855301930079440338968) (lf 16443187365) (lf 16443187365)) (node (lf 53331750395977) (lf 9298167932724164952142) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 74770817318920) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295408773) (lf 3309923) (lf 1062942977796046890) (lf 14295408773)) (node (lf 34638710399003) (lf 113262180548666) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023623) (lf 17181597708) (lf 2023623) (lf 2023623)) (node (lf 9445818464106941382832) (lf 7010591485112017682440) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1466531) (lf 1008913529116033048) (lf 1153035866164822072) (lf 1466531)) (node (lf 1153027620231053472) (lf 1135007169977434152) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 843877) (lf 1004403883113906214) (lf 843877) (lf 843877)) (node (lf 141303956283625) (lf 101159096745996) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4630585349) (lf 3260685) (lf 828752502127525924) (lf 4630585349)) (node (lf 25841409253391) (lf 1117015865977405536) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 9150449851752004452406) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 129756532932668) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593105863866925062) (lf 3195205) (lf 6494001601647080685604) (lf 9961593105863866925062)) (node (lf 93696104730989123407757334) (lf 376872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 828737103797354504) (lf 123709085556937) (lf 123709085556937)) (node (lf 110620845065368920025317422) (lf 738678308946083848) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10330573011789929414664) (lf 3285391) (lf 1153022671488221232) (lf 10330573011789929414664)) (node (lf 1126004372998013082) (lf 116561655005256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368585) (lf 1062965520066510862) (lf 14564368585) (lf 14564368585)) (node (lf 68727597867109) (lf 1153025967338799112) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 127005875298439) (lf 13087752250) (lf 1062977062656868412) (lf 127005875298439)) (node (lf 125908377215173) (lf 1135017065582231592) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 950360687853895722) (lf 1990891) (lf 1990891)) (node (lf 1007723) (lf 738678309348737038) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617319431) (lf 3277083) (lf 936842191719497770) (lf 2617319431)) (node (lf 62126769446959) (lf 131951596797976) (lf 62126769446959) (lf 62126769446959)) (node (lf 129756332400836) (lf 9298276008120105762874) (lf 129756332400836) (lf 129756332400836)) (node (lf 16846266603) (lf 1071979319612260414) (lf 16846266603) (lf 16846266603))) (node (node (lf 5436219401) (lf 3408207) (lf 1153022670682914852) (lf 5436219401)) (node (lf 9076653869361651925158) (lf 13423181896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 140746615840776) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 8560027915313891016712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119309428072601) (lf 3309941) (lf 8707800048277673082928) (lf 119309428072601)) (node (lf 4228341807) (lf 123159530176596) (lf 4228341807) (lf 4228341807)) (node (lf 2056415) (lf 122607895838776) (lf 2056415) (lf 2056415)) (node (lf 16980582645) (lf 828740400519954444) (lf 16980582645) (lf 16980582645))) (node (node (lf 31339370061861) (lf 16644595832) (lf 1153051259730493502) (lf 31339370061861)) (node (lf 8486430125394151096454) (lf 1116992774689718326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 1004400585250062384) (lf 6778560549) (lf 6778560549)) (node (lf 14020088513050138345532) (lf 1153011674090078222) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4899020805) (lf 3244331) (lf 1071957877122252856) (lf 4899020805)) (node (lf 11289920815357025861650) (lf 864774695634190360) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297862) (lf 9150593972437638709312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144652) (lf 1099005866588143720) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10182981044251920580612) (lf 3391835) (lf 7674674288259443916838) (lf 10182981044251920580612)) (node (lf 11511056563710617518104) (lf 16107044910) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 679959) (lf 122607894986764) (lf 679959) (lf 679959)) (node (lf 141303419363505) (lf 1153014972222357512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10738679956) (lf 3359103) (lf 1153025970157371442) (lf 10738679956)) (node (lf 1441187619047702576) (lf 138550008840232) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1827023) (lf 1004400584444756004) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 936838887815544844) (lf 16712130791) (lf 16712130791))) (node (node (lf 10994736874783047434250) (lf 107215269134382) (lf 9003083092232709718120) (lf 10994736874783047434250)) (node (lf 110514274869385) (lf 1080987067414872160) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 140752455073840) (lf 7449927719) (lf 7449927719)) (node (lf 141304224751809) (lf 8707655914397899292686) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 8781695092272004923406) (lf 1138823)) (node (lf 129754184655012) (lf 1117002671837872200) (lf 129754184655012) (lf 129754184655012)) (node (lf 5302231115) (lf 1135020364117164078) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820872) (lf 1062972119954849848) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5033517067) (lf 3244349) (lf 1062963872007028816) (lf 5033517067)) (node (lf 134152768077988) (lf 8265042148516679974936) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510223437) (lf 122604673400840) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368015970476) (lf 140746615259144) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3691192343) (lf 3228009) (lf 1153025969620500522) (lf 3691192343)) (node (lf 34638576115755) (lf 136351925076026) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 1004393985898496014) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 8707691939896383438856) (lf 7852679219) (lf 7852679219))) (node (node (lf 10773348921001831055364) (lf 1409187) (lf 1153052358839484472) (lf 10773348921001831055364)) (node (lf 1630403) (lf 1080966172666970152) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 950367284655325222) (lf 876647) (lf 876647)) (node (lf 136904835801273) (lf 114354578489356) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 1044925284241702948) (lf 2483200005)) (node (lf 61026049810447) (lf 1135043458626453624) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 9298276005921082507318) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129425608) (lf 134154579509308) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13825597578) (lf 3342661) (lf 8560036937906308562980) (lf 13825597578)) (node (lf 105015777091735) (lf 13422362664) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322191048) (lf 122604673794056) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 131957436268774) (lf 855771899257929736) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10330573028832560971784) (lf 3441009) (lf 1062946276330930224) (lf 10330573028832560971784)) (node (lf 1423205656265465914) (lf 138551887888456) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711950553) (lf 1004393986301149204) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250681444) (lf 8560226073697495678984) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1035927981061849222) (lf 13691543628) (lf 1099008059235991612) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 1080977167783411752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1004407181917274154) (lf 1990819) (lf 1990819)) (node (lf 16980598971) (lf 936836692953399310) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 855780696961564720) (lf 10134560903)) (node (lf 7583703081) (lf 819738698689347608) (lf 7583703081) (lf 7583703081)) (node (lf 12322920481182758551622) (lf 9298059838636526469184) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040943819) (lf 140752455188542) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3375445) (lf 1153025969217847332) (lf 1204243)) (node (lf 9076653868811560468630) (lf 15033794656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 122605478772748) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 1153011673687425032) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7969822186296669536392) (lf 3424633) (lf 8707908134668730171440) (lf 7969822186296669536392)) (node (lf 105565935583414) (lf 131956428636256) (lf 105565935583414) (lf 105565935583414)) (node (lf 1728667) (lf 116011228725310) (lf 1728667) (lf 1728667)) (node (lf 139104664461525) (lf 140747017928716) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 57728185999397) (lf 16913031292) (lf 1153049061109858372) (lf 57728185999397)) (node (lf 57729796874309) (lf 954873083708735560) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 122607358148656) (lf 15638241445) (lf 15638241445)) (node (lf 1153060609606975724) (lf 7674593210272011567118) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 40134926082057) (lf 3457327) (lf 114359947362364) (lf 40134926082057)) (node (lf 12550824083) (lf 6863008534118911098904) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092016033906830) (lf 9150512912042392404040) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 1071986468652433516) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268876947) (lf 3318163) (lf 140748628918310) (lf 10268876947)) (node (lf 16711622839) (lf 105565330604086) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419557378146326) (lf 122608297689100) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 132507057856689) (lf 7010555456314998652936) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12953329817) (lf 3473791) (lf 1153055656971763762) (lf 12953329817)) (node (lf 106115691389089) (lf 112155286683688) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556802136) (lf 1044951123033391140) (lf 193520556802136) (lf 193520556802136)) (node (lf 1117028513516142774) (lf 91263491948556) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 129205167038635) (lf 1135014320695902262) (lf 1153055660864077932) (lf 129205167038635)) (node (lf 119311039013061) (lf 1008906378532012078) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 1004407182454145074) (lf 15638257831) (lf 15638257831)) (node (lf 141303956250849) (lf 828740400788733966) (lf 141303956250849) (lf 141303956250849)))))) (node (node (node (node (node (lf 90117) (lf 1157563659344281792) (lf 1044913185855340558) (lf 90117)) (node (lf 1053936882281627786) (lf 1008913531800387648) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 954868679756480558) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1071979318806954034) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 3195187) (lf 17181179964) (lf 900803497552822404)) (node (lf 12416606373) (lf 7379535382582227583000) (lf 12416606373) (lf 12416606373)) (node (lf 5436465229) (lf 9298167929425630068808) (lf 5436465229) (lf 5436465229)) (node (lf 132507057823949) (lf 140753864646772) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295441557) (lf 3490145) (lf 1153049059096592422) (lf 14295441557)) (node (lf 16711688377) (lf 123157516910646) (lf 16711688377) (lf 16711688377)) (node (lf 1777815) (lf 127557509644300) (lf 1777815) (lf 1777815)) (node (lf 141303419314353) (lf 1153018270757289992) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 303139) (lf 10201096216) (lf 140749836877880) (lf 303139)) (node (lf 106115288670369) (lf 136347495284776) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345441441) (lf 140752454975524) (lf 141302345441441) (lf 141302345441441)) (node (lf 13872496543863466033208) (lf 855780690384781324) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335435) (lf 3482023) (lf 855771900063236116) (lf 1335435)) (node (lf 34637904994343) (lf 1135019269370642508) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 1135030259721961518) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205353373736) (lf 140752455139384) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 909820593553129611) (lf 3408193) (lf 1071984265401319528) (lf 909820593553129611)) (node (lf 34638441930803) (lf 9150512885654113337368) (lf 34638441930803) (lf 34638441930803)) (node (lf 7584096337) (lf 950350789967396872) (lf 7584096337) (lf 7584096337)) (node (lf 7584211023) (lf 6789041405042750504968) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159239) (lf 3195245) (lf 828759092486406192) (lf 12282159239)) (node (lf 105015911211163) (lf 116561118134336) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 950357387439915022) (lf 6510288969) (lf 6510288969)) (node (lf 16577880243) (lf 936823494652952584) (lf 16577880243) (lf 16577880243))) (node (node (lf 1368103) (lf 1597486) (lf 1044942872669356092) (lf 1368103)) (node (lf 55531042086981) (lf 954868679756480552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925349) (lf 1071979318001647654) (lf 1925349) (lf 1925349)) (node (lf 9445854497302006923448) (lf 140750642249740) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 828753601639153702) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 102264782405656) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 9150485882748046737466) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255283307) (lf 950373883335802942) (lf 8255283307) (lf 8255283307))) (node (node (lf 5435940877) (lf 3457353) (lf 7674638258362913259556) (lf 5435940877)) (node (lf 105015642841239) (lf 16107044904) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728595) (lf 1004417075240370184) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1098966279136378888) (lf 1974385) (lf 1974385))) (node (node (lf 88520954912905) (lf 3359091) (lf 8707718983484380266544) (lf 88520954912905)) (node (lf 35738356244535) (lf 136353133035596) (lf 35738356244535) (lf 35738356244535)) (node (lf 9150593986187708924056) (lf 140752454844436) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905641320661) (lf 8781695088973470040072) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 57727112241189) (lf 15033720928) (lf 8560172060188781084734) (lf 57727112241189)) (node (lf 6912811079) (lf 1135043453861691432) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 1062965521945559082) (lf 7047258181) (lf 7047258181)) (node (lf 68727732084797) (lf 6493992582353198022670) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 1098975076840013872) (lf 13355835527)) (node (lf 16107577516) (lf 1116976278524985368) (lf 16107577516) (lf 16107577516)) (node (lf 114912858300559) (lf 9298077853035035983936) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 1044957723055947856) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3539285) (lf 6789194543922755797030) (lf 12013707411)) (node (lf 31339772715033) (lf 12482723886) (lf 31339772715033) (lf 31339772715033)) (node (lf 972894631594852500) (lf 116009885581324) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363565) (lf 7674593206973476683784) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269907) (lf 3187075) (lf 1153052358302613552) (lf 1269907)) (node (lf 1581121) (lf 138555109113976) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 17181597856) (lf 6510321749) (lf 6510321749)) (node (lf 2023543) (lf 104464342564876) (lf 2023543) (lf 2023543))) (node (node (lf 57728185999369) (lf 136352529055784) (lf 1153049061915164752) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 1135019267827138636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 1044951123838697520) (lf 16443547813) (lf 16443547813)) (node (lf 210014909153390) (lf 7674611224670521081870) (lf 210014909153390) (lf 210014909153390))))) (node (node (node (node (lf 548875) (lf 9482761497348356702400) (lf 1153025967741452302) (lf 548875)) (node (lf 130304007577771) (lf 918844280247222307) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 1135012667535654958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227529) (lf 122607895019576) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3424567) (lf 1062953976402378814) (lf 1138699)) (node (lf 16443138213) (lf 9297996766251510611992) (lf 16443138213) (lf 16443138213)) (node (lf 62128917192783) (lf 9298239989218691383372) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 738665108095467528) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220741) (lf 3195235) (lf 8707664936990316838954) (lf 1220741)) (node (lf 1531963) (lf 105565599039546) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 130856849883148) (lf 1827015) (lf 1827015)) (node (lf 9445818464107210014896) (lf 8560090965708674318344) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1351843) (lf 837753098071392280) (lf 8560226100085774745656) (lf 1351843)) (node (lf 869299194036617376) (lf 900819985864507432) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1153045214564909216) (lf 1004399485067329574) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 136905775554793) (lf 1071953475719790604) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1089541) (lf 3293449) (lf 140747420958740) (lf 1089541)) (node (lf 61027123601455) (lf 1117009268907638868) (lf 61027123601455) (lf 61027123601455)) (node (lf 42336231399437) (lf 7527109351664846848054) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 116012436029500) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3522881) (lf 140753327358060) (lf 1171471)) (node (lf 65424767508519) (lf 9150539907251877609496) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085573321) (lf 1004399483054063624) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449960495) (lf 1152999579059339272) (lf 7449960495) (lf 7449960495))) (node (node (lf 31337759301641) (lf 3342701) (lf 8560118009296671146032) (lf 31337759301641)) (node (lf 855786745484361882) (lf 138551351017536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973286937) (lf 950373880114577422) (lf 5973286937) (lf 5973286937)) (node (lf 68727597867123) (lf 7231979435594699227144) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88859811084653856798556166) (lf 13087719478) (lf 1062963868517138492) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 927851479636181032) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 950356289807319082) (lf 1925351) (lf 1925351)) (node (lf 8389615731) (lf 140753326931980) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 882795696851320965) (lf 3424537) (lf 801734202898137130) (lf 882795696851320965)) (node (lf 3288719401) (lf 113259898847256) (lf 3288719401) (lf 3288719401)) (node (lf 114362968260804) (lf 9150539925943575281722) (lf 114362968260804) (lf 114362968260804)) (node (lf 8255266859) (lf 1062965523287736382) (lf 8255266859) (lf 8255266859))) (node (node (lf 3288440841) (lf 3457357) (lf 828752495416639524) (lf 3288440841)) (node (lf 105015642742935) (lf 12215222326) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728707) (lf 1062972116733624328) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 6789140484234552836104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280490633) (lf 3195253) (lf 8560172052492199690288) (lf 119307280490633)) (node (lf 4362592311) (lf 131955220676686) (lf 4362592311) (lf 4362592311)) (node (lf 1007691) (lf 122606956314666) (lf 1007691) (lf 1007691)) (node (lf 16443662549) (lf 1153055654153191432) (lf 16443662549) (lf 16443662549))) (node (node (lf 31338833174537) (lf 16643981347) (lf 8781587032269226901566) (lf 31338833174537)) (node (lf 13490512007) (lf 900819992575541302) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 140751649718314) (lf 7315693605) (lf 7315693605)) (node (lf 68726792364093) (lf 8560027918612425900046) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1122313) (lf 3424553) (lf 936846589766008882) (lf 1122313)) (node (lf 11289668611578869858322) (lf 1008900884732313624) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 113813078204559) (lf 9298086860234290741312) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792429645) (lf 1062977069569114216) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 46730922074131) (lf 3490135) (lf 1153018272770555942) (lf 46730922074131)) (node (lf 66524816023593) (lf 13825065006) (lf 66524816023593) (lf 66524816023593)) (node (lf 729159) (lf 116010422517772) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 6494019600652427411464) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12550627467) (lf 3416479) (lf 140749434224690) (lf 12550627467)) (node (lf 35738222010417) (lf 116559775957032) (lf 35738222010417) (lf 35738222010417)) (node (lf 8389369941) (lf 1004396186398179364) (lf 8389369941) (lf 8389369941)) (node (lf 974951) (lf 747687700647411724) (lf 974951) (lf 974951))) (node (node (lf 1400875) (lf 123158389948512) (lf 1153055658985029712) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 1008922876307046484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1071979318672736304) (lf 7449944167) (lf 7449944167)) (node (lf 1720442135784570942) (lf 7231916388498450808846) (lf 1720442135784570942) (lf 1720442135784570942))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 8781587005880947834894) (lf 1204357)) (node (lf 1062946280693907620) (lf 954873085252239432) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443769480) (lf 1135019264605519918) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 1044951124375568440) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033271307) (lf 3277113) (lf 936856485370658884) (lf 5033271307)) (node (lf 16443187349) (lf 9150449835259330035736) (lf 16443187349) (lf 16443187349)) (node (lf 62127843418185) (lf 9150593983432754987092) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 855758700151930888) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1237015) (lf 3342691) (lf 140748897353770) (lf 1237015)) (node (lf 33539064487979) (lf 116560715481146) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 17181696012) (lf 1630359) (lf 1630359)) (node (lf 9445818463007429755056) (lf 7231952413996934955016) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1351717) (lf 1135014318682636312) (lf 1153049060304551992) (lf 1351717)) (node (lf 1153027619828400288) (lf 864793387331960872) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 876645) (lf 116009617293350) (lf 876645) (lf 876645)) (node (lf 136905641238713) (lf 855785088431357964) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 90170691387428) (lf 1409392645)) (node (lf 61026049810471) (lf 1135030264486920288) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 9298023804341949300790) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 129757338239036) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597698182) (lf 3227973) (lf 6789149506826970382372) (lf 9597698182)) (node (lf 105015777091763) (lf 12214255656) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579145) (lf 950360685572194312) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090831) (lf 792721504474628104) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330573028832560988180) (lf 3342703) (lf 855780690384879664) (lf 10330573028832560988180)) (node (lf 1126002723126591642) (lf 123158724870216) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885013) (lf 1071979316391034894) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867093) (lf 7674728314962298044424) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100066766635142) (lf 12886237248) (lf 1071984262045827132) (lf 100066766635142)) (node (lf 117111478853765) (lf 1080976068271767592) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 1004403883382341674) (lf 1925315) (lf 1925315)) (node (lf 1007675) (lf 792721504877281294) (lf 1007675) (lf 1007675)))) (node (node (node (lf 2617368583) (lf 3293467) (lf 801737501433020464) (lf 2617368583)) (node (lf 7583703087) (lf 136349643374616) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1099000917376532542) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023082331226124) (lf 3440975) (lf 1062939679261163556) (lf 1225023082331226124)) (node (lf 9076653869361651925142) (lf 13691617356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045637) (lf 140751649439752) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129722695729) (lf 8707601867903835865096) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 8781587024572645507120) (lf 6789122479188201341064)) (node (lf 4228309039) (lf 131955623329876) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 14161281084) (lf 1826971) (lf 1826971)) (node (lf 136905641205973) (lf 855761998686830604) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 26940786647049) (lf 16912449571) (lf 1153052359242137662) (lf 26940786647049)) (node (lf 1646665) (lf 1135007173199233078) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 950360688256548912) (lf 15906709733) (lf 15906709733)) (node (lf 141304224768237) (lf 6494001589552452780046) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 2751668233) (lf 3260715) (lf 140749837697080) (lf 2751668233)) (node (lf 12550856883) (lf 900803493190025240) (lf 12550856883) (lf 12550856883)) (node (lf 8191291231262545068174) (lf 9150666030031676768320) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845590604) (lf 140753059340392) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1243039678052057092) (lf 3440987) (lf 8560118003799113007142) (lf 1243039678052057092)) (node (lf 11511308769138242404392) (lf 16643981358) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974919) (lf 14160461836) (lf 974919) (lf 974919)) (node (lf 132507191877809) (lf 6567833598545164107784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1310874) (lf 3383707) (lf 1153029268692303922) (lf 1310874)) (node (lf 1441187619047669808) (lf 102258474074152) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 1004403882979688484) (lf 1843297) (lf 1843297)) (node (lf 16712130743) (lf 140748494503948) (lf 16712130743) (lf 16712130743))) (node (node (lf 10994736881380117200906) (lf 123158389325870) (lf 1153052362060709992) (lf 10994736881380117200906)) (node (lf 128107132035271) (lf 1135030262943416416) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 950360688390766642) (lf 16040927463) (lf 16040927463)) (node (lf 141304224686305) (lf 8781442890692871716878) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1153049057485979662) (lf 1204359)) (node (lf 26941189349415) (lf 1135017070347386952) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893214411) (lf 1008922871206674478) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487820840) (lf 1071972722139840568) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476787339) (lf 3277117) (lf 1071971071261786192) (lf 11476787339)) (node (lf 134152768077972) (lf 8855337958876459368472) (lf 134152768077972) (lf 134152768077972)) (node (lf 7583965261) (lf 1004380791356112904) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 720654014831771656) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893331) (lf 3260777) (lf 1153029268155433002) (lf 10268893331)) (node (lf 34638576050203) (lf 138550948364346) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288981) (lf 950352989393338382) (lf 6510288981) (lf 6510288981)) (node (lf 8255332403) (lf 8781478916191355863048) (lf 8255332403) (lf 8255332403))) (node (node (lf 1315106069256880132) (lf 1409091) (lf 936853181466918972) (lf 1315106069256880132)) (node (lf 1663171) (lf 1116994970222805032) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 950373881725190182) (lf 942183) (lf 942183)) (node (lf 9445854497302812360920) (lf 129749620326412) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 1062939682751217700) (lf 4630683653)) (node (lf 34637770711055) (lf 10200875032) (lf 34637770711055) (lf 34637770711055)) (node (lf 59929625468941) (lf 7527136375461634375738) (lf 59929625468941) (lf 59929625468941)) (node (lf 1117024664621465800) (lf 17180549180) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13825597574) (lf 3211591) (lf 8781397866791225835556) (lf 13825597574)) (node (lf 135802505339063) (lf 13690830888) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080978823360118984) (lf 1004407179635572744) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1080995317913796814) (lf 882793497022201864) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520954929301) (lf 3457393) (lf 1071953475719888944) (lf 88520954929301)) (node (lf 1423205656265465914) (lf 113263388508236) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272217) (lf 950352989795991572) (lf 15101272217) (lf 15101272217)) (node (lf 13724918087124272316500) (lf 8707800026287440527368) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1035927981061849222) (lf 13691805772) (lf 140753326932028) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 1135020364117164072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 950367284923760682) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16846315707) (lf 1062937482520002574) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 936845490254381104) (lf 11208302727)) (node (lf 7583834161) (lf 837753097467265048) (lf 7583834161) (lf 7583834161)) (node (lf 12322785372643846045710) (lf 7600977398250670227520) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040943787) (lf 950373883738456132) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3391829) (lf 8560226089090658467876) (lf 3422724115)) (node (lf 1515577) (lf 16107536496) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 14966587404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 6272640657369000624136) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 8781695110963702595632) (lf 7969822190145161576584)) (node (lf 105565935583414) (lf 136354475212896) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056395) (lf 122608298491966) (lf 2056395) (lf 2056395)) (node (lf 16980549861) (lf 90170691190796) (lf 16980549861) (lf 16980549861))) (node (node (lf 57727112224777) (lf 109964249595944) (lf 1153051260133146692) (lf 57727112224777)) (node (lf 44535120437257) (lf 927853684967718988) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1004407182319927344) (lf 16443613413) (lf 16443613413)) (node (lf 140754468946164) (lf 8560036925811680657422) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 79791760605869319544422404) (lf 3178801) (lf 127554087092284) (lf 79791760605869319544422404)) (node (lf 16308986035) (lf 7084369463003828371480) (lf 16308986035) (lf 16308986035)) (node (lf 1712209) (lf 8265096218100487585864) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 1099008065611399276) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220755) (lf 3375457) (lf 7674701309857208188966) (lf 1220755)) (node (lf 106115288719513) (lf 109963377180726) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777875) (lf 116011630624780) (lf 1777875) (lf 1777875)) (node (lf 141303419347153) (lf 7231916385199915925512) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15100813465) (lf 3506559) (lf 855785088431390776) (lf 15100813465)) (node (lf 141300197744825) (lf 113254932529192) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556802128) (lf 1044957720103157796) (lf 193520556802128) (lf 193520556802128)) (node (lf 2039929) (lf 140748628738060) (lf 2039929) (lf 2039929))) (node (node (lf 129204227498123) (lf 1116999922454822970) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035269) (lf 1135007169977434158) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 950367285460631602) (lf 16577847527) (lf 16577847527)) (node (lf 141303956250817) (lf 7010591488410552565774) (lf 141303956250817) (lf 141303956250817)))))) (node (node (node (node (node (lf 90119) (lf 1157563659344150720) (lf 1062927584633257998) (lf 90119)) (node (lf 8633913990596238000266) (lf 1080971125838446656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 1008911876090232878) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 1098994319501459506) (lf 1908841) (lf 1908841))) (node (node (lf 109960357789828) (lf 3227955) (lf 882809991307231294) (lf 109960357789828)) (node (lf 12416606357) (lf 7527109335172172431384) (lf 12416606357) (lf 12416606357)) (node (lf 53331750412361) (lf 9150666034429723279432) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 140753864745076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268876933) (lf 3514795) (lf 1153052357631524902) (lf 10268876933)) (node (lf 16711622809) (lf 131953610063926) (lf 16711622809) (lf 16711622809)) (node (lf 1728711) (lf 127558314950668) (lf 1728711) (lf 1728711)) (node (lf 132506789224625) (lf 6789203534629336137736) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 319523) (lf 13087473688) (lf 7674701319752812838968) (lf 319523)) (node (lf 141300197695665) (lf 138546786975784) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 950352991003951142) (lf 141302345375905) (lf 141302345375905)) (node (lf 13872496543862660726840) (lf 936845484885409804) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597579) (lf 3514795) (lf 936836693356052500) (lf 1597579)) (node (lf 26941189316623) (lf 1117005968225271886) (lf 26941189316623) (lf 26941189316623)) (node (lf 8634004080183119200394) (lf 1135039055815114798) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 116011227922492) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5167489035) (lf 3440961) (lf 140753058922600) (lf 5167489035)) (node (lf 31339772796967) (lf 9298086838244058185752) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 950352988990685192) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584210991) (lf 7010402333927667777544) (lf 7584210991) (lf 7584210991))) (node (node (lf 819738705199775878) (lf 3244397) (lf 7010591507102250238000) (lf 819738705199775878)) (node (lf 138001528610987) (lf 123158187999296) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120967257) (lf 1004403881503293454) (lf 8120967257) (lf 8120967257)) (node (lf 16846315699) (lf 1044909887320457224) (lf 16846315699) (lf 16846315699))) (node (node (lf 30239724216359) (lf 12214255651) (lf 1062957271447273532) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 1080969471201902632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1098994318696153126) (lf 1990885) (lf 1990885)) (node (lf 9445854496202495295672) (lf 1071971067906097164) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 855775199403425830) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 105563317338136) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 9298059835337991585850) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 1004417078864248894) (lf 7315742763) (lf 7315742763))) (node (node (lf 3288457225) (lf 3490121) (lf 8560081973902582349860) (lf 3288457225)) (node (lf 135802505322675) (lf 16643981352) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 1044951121154342920) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 140748226887688) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715631349909) (lf 3391859) (lf 8781505959779352690736) (lf 101715631349909)) (node (lf 35738356244527) (lf 138552156323916) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 122606553661476) (lf 761931) (lf 761931)) (node (lf 16712114419) (lf 1153049057083326472) (lf 16712114419) (lf 16712114419))) (node (node (lf 31339370061863) (lf 15033983072) (lf 1153029269497610302) (lf 31339370061863)) (node (lf 98531217785703672605851654) (lf 100067101294638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 1071972721200316458) (lf 7047258149) (lf 7047258149)) (node (lf 68727732019261) (lf 6789140487533087719438) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 140749300826160) (lf 11208417415)) (node (lf 131954281685164) (lf 1134990677302902808) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912858267791) (lf 8265069192104676802624) (lf 114912858267791) (lf 114912858267791)) (node (lf 68726792478797) (lf 1062965524495695952) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013723795) (lf 3359063) (lf 792724797909237798) (lf 12013723795)) (node (lf 66524279136297) (lf 12885426222) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098997070630109332) (lf 122606955347980) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192107217) (lf 8560036922513145774088) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269899) (lf 3219847) (lf 1153055656837546032) (lf 1269899)) (node (lf 35738356260921) (lf 11543101480) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321741) (lf 17181696160) (lf 6510321741) (lf 6510321741)) (node (lf 991351) (lf 114359947362316) (lf 991351) (lf 991351))) (node (node (lf 89462576903014139050622984) (lf 109964250415176) (lf 8781713142954398154832) (lf 89462576903014139050622984)) (node (lf 99135164195684672269221896) (lf 1080977171810222158) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 1044957720908464176) (lf 15369543845) (lf 15369543845)) (node (lf 210014909153342) (lf 6567833601843698991118) (lf 210014909153342) (lf 210014909153342))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 8781532962685419290638) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 918844288233209928) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 1080973869248479278) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454227497) (lf 1004407182856798264) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1006739467) (lf 3506487) (lf 1071961175657136190) (lf 1006739467)) (node (lf 16443138197) (lf 7379562404179991855128) (lf 16443138197) (lf 16443138197)) (node (lf 6510223439) (lf 8265096221399022469198) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590573) (lf 792708304429219848) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408773) (lf 3228003) (lf 1153019372550635562) (lf 14295408773)) (node (lf 34638710399027) (lf 109963645616186) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023647) (lf 134154579509260) (lf 2023647) (lf 2023647)) (node (lf 8892402629997261095088) (lf 1153019370268934152) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1368227) (lf 878307490654584856) (lf 8707800052675719594040) (lf 1368227)) (node (lf 1153027620231119024) (lf 918834384642424872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564843680) (lf 950357389050527782) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141303956300009) (lf 140749299908620) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 872488965) (lf 3178765) (lf 747687708834709540) (lf 872488965)) (node (lf 61026184060943) (lf 1135023667417153620) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710733) (lf 9297996782744185028662) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789388489) (lf 127557509644348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301723143) (lf 3547567) (lf 1099009161700474990) (lf 5301723143)) (node (lf 34638307680295) (lf 9150593950447406153752) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595529) (lf 950357387037261832) (lf 132505178595529) (lf 132505178595529)) (node (lf 7449927759) (lf 6789068426640514777096) (lf 7449927759) (lf 7449927759))) (node (node (lf 31337759285257) (lf 3162479) (lf 8707691961886615994416) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 112163608428616) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120901657) (lf 1004417075643023374) (lf 8120901657) (lf 8120901657)) (node (lf 66528306159701) (lf 7674701293364533772296) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88859811120682653817520134) (lf 12482723875) (lf 1071971067906097212) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 1008916274136809512) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1004399485335765034) (lf 1990887) (lf 1990887)) (node (lf 8389615675) (lf 140753461166092) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1105927) (lf 3490073) (lf 93469226270762) (lf 1105927)) (node (lf 62125695688745) (lf 116558433779736) (lf 62125695688745) (lf 62125695688745)) (node (lf 129756332400842) (lf 9298113878533520130106) (lf 129756332400842) (lf 129756332400842)) (node (lf 7181262891) (lf 1062972120357503038) (lf 7181262891) (lf 7181262891))) (node (node (lf 5435924489) (lf 3490125) (lf 7674674287159932289060) (lf 5435924489)) (node (lf 135802505322663) (lf 12483657786) (lf 135802505322663) (lf 135802505322663)) (node (lf 1990867) (lf 1071979315988381704) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 738665109706276872) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715631349897) (lf 3228021) (lf 1153029268558086192) (lf 101715631349897)) (node (lf 4362592303) (lf 136353267253326) (lf 4362592303) (lf 4362592303)) (node (lf 12765696388744587329562) (lf 122607358967856) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 139104933028069) (lf 87970459795468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 57728185999399) (lf 16644333688) (lf 1153035866567475262) (lf 57728185999399)) (node (lf 15503843527) (lf 927841590339813430) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 140752455024682) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050675347548) (lf 8707601871202370748430) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2751537159) (lf 3162411) (lf 101165807665208) (lf 2751537159)) (node (lf 11289920815357227327522) (lf 1080958478770372632) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405532717199) (lf 9298113881832055013440) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630988) (lf 1062977070374420584) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46730922074117) (lf 3539287) (lf 1153019372282200102) (lf 46730922074117)) (node (lf 66524816023577) (lf 14227767342) (lf 66524816023577) (lf 66524816023577)) (node (lf 974937) (lf 122607492284428) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 6789167505832317108232) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805797013) (lf 3506557) (lf 7674701316454277955634) (lf 10805797013)) (node (lf 11806208975238779568176) (lf 131952938975272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389369933) (lf 950356289404665892) (lf 8389369933) (lf 8389369933)) (node (lf 974903) (lf 828752495148040204) (lf 974903) (lf 974903))) (node (node (lf 10994520702000933650442) (lf 136352529481848) (lf 8781713156148537688168) (lf 10994520702000933650442)) (node (lf 114912455614661) (lf 1117009267364134996) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 1098994319367241776) (lf 7047274535) (lf 7047274535)) (node (lf 141304224751857) (lf 7674638246268285353998) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1153035863346249742) (lf 1335429)) (node (lf 129754184655018) (lf 1008916280780783688) (lf 129754184655018) (lf 129754184655018)) (node (lf 8560262142083443753096) (lf 1008919572671741998) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 1044957721445335096) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1812062219) (lf 3178813) (lf 140750643003460) (lf 1812062219)) (node (lf 16443023509) (lf 9298023787849274884120) (lf 16443023509) (lf 16443023509)) (node (lf 5436448841) (lf 9298276022413756923988) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167084) (lf 936823494652559368) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677910035) (lf 3178857) (lf 7674701312056231444522) (lf 1677910035)) (node (lf 33539064422427) (lf 123157785346106) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023575) (lf 122606285078542) (lf 2023575) (lf 2023575)) (node (lf 1990771) (lf 7674674271766769500168) (lf 1990771) (lf 1990771))) (node (node (lf 1315073083908046852) (lf 1597480) (lf 8781713129760258621496) (lf 1315073083908046852)) (node (lf 565315) (lf 900822184887795752) (lf 565315) (lf 565315)) (node (lf 942181) (lf 122606687060006) (lf 942181) (lf 942181)) (node (lf 141303956185305) (lf 936849882931986444) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 855774099891798052) (lf 2483134469)) (node (lf 34637770743823) (lf 1117024662070427760) (lf 34637770743823) (lf 34637770743823)) (node (lf 59929625468997) (lf 8265060179407863906358) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117024664621465828) (lf 130856044576828) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 113259295359110) (lf 3260741) (lf 747687702123823140) (lf 113259295359110)) (node (lf 101717107957927) (lf 12482723880) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353741) (lf 1004403881100640264) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058063) (lf 828750301493657608) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84628054252196339615170568) (lf 3375473) (lf 936845484885508144) (lf 84628054252196339615170568)) (node (lf 68723839311931) (lf 131954818023496) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368537) (lf 140751649488910) (lf 14564368537) (lf 14564368537)) (node (lf 66528306045013) (lf 8560172030501967134728) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 126456052375714) (lf 13087801408) (lf 140753058463804) (lf 126456052375714)) (node (lf 8412670172896167502018) (lf 1117004865827602472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 116009885728810) (lf 1925283) (lf 1925283)) (node (lf 16980599027) (lf 855771899660582926) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4764852231) (lf 3326235) (lf 828759099197292592) (lf 4764852231)) (node (lf 4362477609) (lf 138548666662936) (lf 4362477609) (lf 4362477609)) (node (lf 61028331806735) (lf 8855337980866691924032) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726059) (lf 140750239719486) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331226120) (lf 3457359) (lf 140748494700580) (lf 1225023082331226120)) (node (lf 9076626847213796245654) (lf 13825835086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 140752454746120) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 8781388844198808289288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7969714099905612644488) (lf 3375481) (lf 9002947953457562779696) (lf 7969714099905612644488)) (node (lf 106115691405495) (lf 136353669906516) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 14966587452) (lf 1728715) (lf 1728715)) (node (lf 16712114405) (lf 936826793187459084) (lf 16712114405) (lf 16712114405))) (node (node (lf 57727649128485) (lf 16912769148) (lf 8781587035567761784900) (lf 57727649128485)) (node (lf 57729259987013) (lf 864793394579767354) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1004403883784994864) (lf 16443580645) (lf 16443580645)) (node (lf 139105067245805) (lf 6789149494732342476814) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4899151881) (lf 3309867) (lf 104464342564924) (lf 4899151881)) (node (lf 12282388627) (lf 1008889885857529880) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297806) (lf 8265060189303468556360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314358860) (lf 140753059438696) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1243039678253408260) (lf 3473755) (lf 1044926379994873894) (lf 1243039678253408260)) (node (lf 12953526455) (lf 16912449582) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 14965768204) (lf 581655) (lf 581655)) (node (lf 141303419347177) (lf 6789194527430081380360) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1261716) (lf 3408255) (lf 1153049059901898802) (lf 1261716)) (node (lf 1441187618913452080) (lf 105557411610664) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401323098192) (lf 122606552842276) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16577880247) (lf 792724797103849484) (lf 16577880247) (lf 16577880247))) (node (node (lf 90068884532267569981440010) (lf 131954482479150) (lf 1153055660595642472) (lf 90068884532267569981440010)) (node (lf 114912455614601) (lf 864791188308672558) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 1004403883919212594) (lf 16577798375) (lf 16577798375)) (node (lf 141304224686273) (lf 1153018271159943182) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1153051256509267982) (lf 1335431)) (node (lf 34637904994347) (lf 1008918479804039244) (lf 34637904994347) (lf 34637904994347)) (node (lf 15772262603) (lf 1117009263874179118) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 1071979319209607224) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3326269) (lf 1098992669026058320) (lf 13624270987)) (node (lf 134152365310100) (lf 9150485864056349065240) (lf 134152365310100) (lf 134152365310100)) (node (lf 62128917192777) (lf 122606285029384) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 6051171642093026263048) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3309929) (lf 1153049059365027882) (lf 10268893319)) (node (lf 67624193450027) (lf 109964048269376) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385289) (lf 1004396184921784334) (lf 5973385289) (lf 5973385289)) (node (lf 111830139851395719213236274) (lf 9002839845076273135624) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11611185285) (lf 1597612) (lf 1062953972912341052) (lf 11611185285)) (node (lf 1613893) (lf 1135009369000722472) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 1044957720237375526) (lf 942187) (lf 942187)) (node (lf 9445854497302812360888) (lf 17180360716) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 1071946882005975076) (lf 4630814725)) (node (lf 61027123585063) (lf 11543969816) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 9298023806540972556346) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621449416) (lf 17181597756) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 113259295359110) (lf 3375433) (lf 1153012775078117412) (lf 113259295359110)) (node (lf 101717107859607) (lf 13825065000) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898670284) (lf 950367282642059272) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131957436268750) (lf 936836692550746120) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 84122774184073) (lf 3482023) (lf 140749300006960) (lf 84122774184073)) (node (lf 173731159187514) (lf 116561923440716) (lf 173731159187514) (lf 173731159187514)) (node (lf 16711885001) (lf 950356288330924052) (lf 16711885001) (lf 16711885001)) (node (lf 13724936101522781798484) (lf 8781587002582412951560) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 26940786663461) (lf 13825761358) (lf 140753461166140) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 1080987063388209192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 950373881993625642) (lf 1876069) (lf 1876069)) (node (lf 16846250171) (lf 1071944681774759950) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 1044931881311469616) (lf 13355786375)) (node (lf 11216124835161333678120) (lf 864774695634141208) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12322920481182758551566) (lf 8265060184905422045248) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846250155) (lf 1044951125180874820) (lf 16846250155) (lf 16846250155))) (node (node (lf 1812127763) (lf 3424597) (lf 8781695104366632828964) (lf 1812127763)) (node (lf 35737953558569) (lf 16644407416) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771141) (lf 122606552645644) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488242360368) (lf 6494001586253917896712) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7969822190145161560200) (lf 3473785) (lf 1153049059767681072) (lf 7969822190145161560200)) (node (lf 12886466746) (lf 138553498501216) (lf 12886466746) (lf 12886466746)) (node (lf 1663131) (lf 127558315409512) (lf 1663131) (lf 1663131)) (node (lf 16980549845) (lf 96767761055756) (lf 16980549845) (lf 16980549845))) (node (node (lf 31339370061833) (lf 116553870016547) (lf 1153055658179723332) (lf 31339370061833)) (node (lf 57730333745221) (lf 954875282731991116) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 950367285326413872) (lf 15906676933) (lf 15906676933)) (node (lf 140754468946156) (lf 8707610878401625505806) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 110511187370119) (lf 3211569) (lf 129753110380604) (lf 110511187370119)) (node (lf 102816619585683) (lf 8264961083723387158552) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523156041) (lf 9298113886230101524552) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 140753327775852) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408787) (lf 3408225) (lf 1153025969352065062) (lf 14295408787)) (node (lf 136902151184567) (lf 112162400469046) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827033) (lf 122608700391436) (lf 1827033) (lf 1827033)) (node (lf 141303419347121) (lf 7674638242969750470664) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15101075617) (lf 3539327) (lf 936849882932019256) (lf 15101075617)) (node (lf 106115691323553) (lf 116553870065704) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556769360) (lf 1062972118612672548) (lf 193520556769360) (lf 193520556769360)) (node (lf 66528306077753) (lf 140748897206284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 129205167022219) (lf 900827140743299136) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912455598217) (lf 900822184887795758) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1044951123972915250) (lf 16040911015) (lf 16040911015)) (node (lf 141303956119745) (lf 7674674275065304383502) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 155655) (lf 1157563658807279808) (lf 140747018305550) (lf 155655)) (node (lf 1053944578863022218) (lf 1116999922857476160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311039013001) (lf 1080969471201902638) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642343) (lf 140752455090226) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 109961364447366) (lf 3277107) (lf 936853186835775550) (lf 109961364447366)) (node (lf 16443187379) (lf 7822257240352062128152) (lf 16443187379) (lf 16443187379)) (node (lf 62127843434569) (lf 9298276015816687157320) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 639585914816921608) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117108257235077) (lf 3539297) (lf 7674638261661448142890) (lf 117108257235077)) (node (lf 136902151184537) (lf 136351656640566) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023635) (lf 129756532932620) (lf 2023635) (lf 2023635)) (node (lf 141303419117745) (lf 7231925392399170682888) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 352291) (lf 107212584583192) (lf 8560145035292481929272) (lf 352291)) (node (lf 141300197695649) (lf 837769590141796392) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564909264) (lf 1004396186532397094) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 13872496542763149099064) (lf 1044931877552914444) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1153018271562596372) (lf 1597587)) (node (lf 61026184060967) (lf 1008922877850550356) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 7084387493895012302902) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 122608297689148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167489029) (lf 3473729) (lf 1071986464424575084) (lf 5167489029)) (node (lf 34638441930791) (lf 8265096191712208519192) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573325) (lf 1004396184519131144) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856700463) (lf 7674485120582419595272) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 3260781) (lf 7231952435987167510576) (lf 1253401)) (node (lf 102816351084699) (lf 131954281152576) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 116008006680590) (lf 6510288921) (lf 6510288921)) (node (lf 9224480056519836713138) (lf 1062924286098374664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88858040197222780681601030) (lf 12215148598) (lf 140750642249788) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 1116998268757737512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1099000915765919782) (lf 1876163) (lf 1876163)) (node (lf 2056315) (lf 140751447654412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 936839992696242214) (lf 13221666949)) (node (lf 1450033) (lf 109961363914776) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 8855355991966666555450) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255299691) (lf 1044951124778221630) (lf 8255299691) (lf 8255299691))) (node (node (lf 5435940873) (lf 3375437) (lf 1153018272636338212) (lf 5435940873)) (node (lf 100617327796375) (lf 16912449576) (lf 100617327796375) (lf 100617327796375)) (node (lf 942163) (lf 1044957718224109576) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 6125057697579801018376) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119307817394325) (lf 3506547) (lf 1153025970023153712) (lf 119307817394325)) (node (lf 4362592315) (lf 116562057658446) (lf 4362592315) (lf 4362592315)) (node (lf 1007709) (lf 122606687879206) (lf 1007709) (lf 1007709)) (node (lf 139104664576213) (lf 1153051256106614792) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26940786663433) (lf 16107462768) (lf 8560226103384309628990) (lf 26940786663433)) (node (lf 13893181639) (lf 112161729380398) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 1071979318270083114) (lf 7852630117) (lf 7852630117)) (node (lf 68727329366077) (lf 738668408241160206) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 97867272781874) (lf 13356032135)) (node (lf 16107700401) (lf 900814493675225112) (lf 16107700401) (lf 16107700401)) (node (lf 131405666967695) (lf 8855365002464456196160) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930661) (lf 140751650029648) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 7674638259462424887334) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 13422362670) (lf 66524279136281) (lf 66524279136281)) (node (lf 9002984002601856041108) (lf 116010288283660) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107185) (lf 8781397851398063046664) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1532059) (lf 3375485) (lf 7010591508201761865778) (lf 1532059)) (node (lf 35738356260913) (lf 105564659515432) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389402717) (lf 1004393987374891044) (lf 8389402717) (lf 8389402717)) (node (lf 8121147447) (lf 129753110380556) (lf 8121147447) (lf 8121147447))) (node (node (lf 89464347826477860678582280) (lf 112161730093132) (lf 1153051260938453072) (lf 89464347826477860678582280)) (node (lf 99135754491495030974873608) (lf 1117005968829251662) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9003074085041038983332) (lf 1062965522348212272) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 210014909087806) (lf 6789194530728616263694) (lf 210014909087806) (lf 210014909087806))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 8560226076996030562318) (lf 1106053)) (node (lf 130304007577765) (lf 954873077803057187) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 1117002666804314158) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500738633) (lf 950367285863284792) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812045835) (lf 3522871) (lf 1098982773421408318) (lf 1812045835)) (node (lf 12416491669) (lf 7600923333064909127704) (lf 12416491669) (lf 12416491669)) (node (lf 7583965263) (lf 9150593980134220103758) (lf 7583965263) (lf 7583965263)) (node (lf 130307497500845) (lf 828737101985054728) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1745045) (lf 3260771) (lf 7010591503803715354666) (lf 1745045)) (node (lf 34638710399019) (lf 112162668904506) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 134155384815628) (lf 1826967) (lf 1826967)) (node (lf 9445818464107209818288) (lf 828737102253850632) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1400995) (lf 900827138058944536) (lf 8781587028970692018232) (lf 1400995)) (node (lf 1153027620231119008) (lf 1116992771199516712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397715736690848) (lf 950360687585460262) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 141303956299961) (lf 140749434142732) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 792723705108496420) (lf 2483101701)) (node (lf 34637770743847) (lf 1080987068958376032) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928820162629) (lf 8265006136212335362102) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 127558314950716) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301985295) (lf 3178821) (lf 140753461575790) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 1409064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353743) (lf 1004400582565707784) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 7674512142180183867400) (lf 7449731119) (lf 7449731119))) (node (node (lf 10330428896601853558792) (lf 3211631) (lf 8781478938181588418608) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 113263120072776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272277) (lf 1044957718626762766) (lf 15101272277) (lf 15101272277)) (node (lf 68727329415253) (lf 8560145008904202862600) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88859811120685952352403462) (lf 12482797626) (lf 140751447654460) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 1117002666804314152) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 950357389318963242) (lf 1892547) (lf 1892547)) (node (lf 1007731) (lf 140753863868428) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 855777398426681386) (lf 1006706695)) (node (lf 4362477615) (lf 123155503644696) (lf 4362477615) (lf 4362477615)) (node (lf 129756131049668) (lf 9150593969139103825978) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040960235) (lf 1071972722542493758) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436219405) (lf 3359055) (lf 8560118002699601379364) (lf 5436219405)) (node (lf 7010591510958326464662) (lf 12886310976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 1098994316682887176) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 7674584199774221926408) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307817394313) (lf 3277173) (lf 8560226095687728234544) (lf 119307817394313)) (node (lf 4228341815) (lf 138552290541646) (lf 4228341815) (lf 4228341815)) (node (lf 1827019) (lf 116010826072120) (lf 1827019) (lf 1827019)) (node (lf 139104933028053) (lf 792711602964119564) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 57727112241161) (lf 16643981379) (lf 1153049060707205182) (lf 57727112241161)) (node (lf 13893165191) (lf 1008906383632629814) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 950357389721616432) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675216444) (lf 8781388847497343172622) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1677795333) (lf 3195179) (lf 855785095008075832) (lf 1677795333)) (node (lf 11289920813158002606098) (lf 1135001674298916888) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405532684431) (lf 8855446067257749012544) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408036) (lf 1071984269629177960) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1243006692703223812) (lf 3359067) (lf 828753594928267302) (lf 1243006692703223812)) (node (lf 66524279021593) (lf 15033172014) (lf 66524279021593) (lf 66524279021593)) (node (lf 729111) (lf 116010825220108) (lf 729111) (lf 729111)) (node (lf 141303419363537) (lf 7674611221371986198536) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10738679956) (lf 3539325) (lf 8707718984583891894322) (lf 10738679956)) (node (lf 1441187619047702584) (lf 136350985551912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 1004399484933111844) (lf 1843423) (lf 1843423)) (node (lf 16712130803) (lf 90163980304396) (lf 16712130803) (lf 16712130803))) (node (node (lf 10994736881380318601250) (lf 102259078152238) (lf 1153051262549065832) (lf 10994736881380318601250)) (node (lf 128106595147973) (lf 1135023665873649748) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 140751649767472) (lf 7449927751) (lf 7449927751)) (node (lf 141304224751841) (lf 8560081961807954444302) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1597573) (lf 3260675) (lf 8707908115977032499214) (lf 1597573)) (node (lf 129753983303844) (lf 1080973874818842696) (lf 129753983303844) (lf 129753983303844)) (node (lf 1663051) (lf 1117005965339246638) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 1062965522885083192) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2885804043) (lf 3195197) (lf 1044949473497514064) (lf 2885804043)) (node (lf 101167016476820) (lf 7822320290746845429784) (lf 101167016476820) (lf 101167016476820)) (node (lf 62128917192781) (lf 116007603634184) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 1044909887320064008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910023) (lf 3211625) (lf 8707718980185845383210) (lf 1677910023)) (node (lf 67624059232299) (lf 131953878499386) (lf 67624059232299) (lf 67624059232299)) (node (lf 9076798002143725928598) (lf 1004392886386851854) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8255348851) (lf 8560117987306438590472) (lf 8255348851) (lf 8255348851))) (node (node (lf 1315106069458231330) (lf 1409059) (lf 1153051259327840312) (lf 1315106069458231330)) (node (lf 1614019) (lf 954865381221548072) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 1004407181648838694) (lf 827427) (lf 827427)) (node (lf 141303956185273) (lf 1044936275599491084) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 936838893184614436) (lf 4630618117)) (node (lf 61027123585067) (lf 1135039060579942512) (lf 61027123585067) (lf 61027123585067)) (node (lf 51132458639373) (lf 9298077847537477845046) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110461640) (lf 130856849883196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113259295359110) (lf 3293509) (lf 7674593222366639472676) (lf 113259295359110)) (node (lf 105015777091751) (lf 12885426216) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353737) (lf 116007604027400) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 87970057519112) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573028832560988168) (lf 3408241) (lf 1044931877553012784) (lf 10330573028832560988168)) (node (lf 173727132655674) (lf 136352864600136) (lf 173727132655674) (lf 173727132655674)) (node (lf 15101272265) (lf 140752454795278) (lf 15101272265) (lf 15101272265)) (node (lf 68727329300565) (lf 1153029265873731592) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 126455045701766) (lf 13423370312) (lf 1071986461069115452) (lf 126455045701766)) (node (lf 7822338331541218279556) (lf 1135019264605519912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 950363986388828202) (lf 1990851) (lf 1990851)) (node (lf 16980599019) (lf 882793497424855054) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 96767761154096) (lf 9597689991)) (node (lf 62126769446953) (lf 83565971046424) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028197556239) (lf 9150485886046581620800) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846282987) (lf 140751649882174) (lf 16846282987) (lf 16846282987))) (node (node (lf 1225023082331209736) (lf 3490127) (lf 7674701308757696561188) (lf 1225023082331209736)) (node (lf 9076653869361651826838) (lf 14228488276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 122605076070412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 9002749773083725561864) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576596) (lf 3408249) (lf 1153035865627951152) (lf 7969822190145161576596)) (node (lf 105565935583414) (lf 138552693194836) (lf 105565935583414) (lf 105565935583414)) (node (lf 2056403) (lf 104464342736958) (lf 2056403) (lf 2056403)) (node (lf 16712114389) (lf 1071934784021839884) (lf 16712114389) (lf 16712114389))) (node (node (lf 31338833158153) (lf 16912449603) (lf 1153035866970128452) (lf 31338833158153)) (node (lf 57729259986953) (lf 918844286689706056) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 116010288382000) (lf 15638241477) (lf 15638241477)) (node (lf 141304224719085) (lf 747675607495917582) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4899282953) (lf 3326251) (lf 107762877497404) (lf 4899282953)) (node (lf 16308953267) (lf 1134990677302951960) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092566125265038) (lf 8855355999663247949896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 1071986467847127148) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268876947) (lf 3539291) (lf 1062940778772791334) (lf 10268876947)) (node (lf 12416639129) (lf 102266795671606) (lf 12416639129) (lf 12416639129)) (node (lf 974871) (lf 116011227922444) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 792708305234821128) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1310868) (lf 3441023) (lf 1153052358436831282) (lf 1310868)) (node (lf 106115691389105) (lf 109955994992680) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401323098192) (lf 1004407181514620964) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16577781943) (lf 828753594659684364) (lf 16577781943) (lf 16577781943))) (node (node (lf 102815948431499) (lf 136352529055790) (lf 1153052362329145452) (lf 102815948431499)) (node (lf 128106595147913) (lf 918834384642424878) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 950363986925699122) (lf 15638257863) (lf 15638257863)) (node (lf 141304224555201) (lf 1153019370671587342) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1153052356020912142) (lf 1597575)) (node (lf 26941189349391) (lf 1080976073842098252) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 1080987063388209198) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 1098994319904112696) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3350935) (lf 140751448309840) (lf 11476885643)) (node (lf 134152767963284) (lf 8855355973274968883224) (lf 134152767963284) (lf 134152767963284)) (node (lf 6510223433) (lf 950349690455752712) (lf 6510223433) (lf 6510223433)) (node (lf 7584211051) (lf 6124958618387998687240) (lf 7584211051) (lf 7584211051))) (node (node (lf 12282175639) (lf 3342697) (lf 7674647272159237783600) (lf 12282175639)) (node (lf 105015911276715) (lf 112163071557696) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 950356287928270862) (lf 8120901717) (lf 8120901717)) (node (lf 16577896691) (lf 1153022668803866632) (lf 16577896691) (lf 16577896691))) (node (node (lf 15369347237) (lf 376867) (lf 140750239547452) (lf 15369347237)) (node (lf 46734412161093) (lf 900825483422728232) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1062965521677123622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445854497302812229816) (lf 936853181466918924) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 140748495519780) (lf 10000343173)) (node (lf 61026049777679) (lf 10200924184) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 7822320309438543102010) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 17181696060) (lf 1925227) (lf 1925227))) (node (node (lf 1006739465) (lf 3408201) (lf 1153014974101405732) (lf 1006739465)) (node (lf 135802102669479) (lf 14227767336) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898670280) (lf 936823494854443016) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 131957436235982) (lf 1044923083607834632) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 88520954929289) (lf 3506545) (lf 7674701315354766327856) (lf 88520954929289)) (node (lf 173731159212093) (lf 123158993305676) (lf 173731159212093) (lf 173731159212093)) (node (lf 14564270233) (lf 1004399483859370004) (lf 14564270233) (lf 14564270233)) (node (lf 13724936103172250566740) (lf 9002947931467330224136) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31338833174565) (lf 13826023502) (lf 140753863868476) (lf 31338833174565)) (node (lf 1630279) (lf 1117015860944044072) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1044951123436044330) (lf 7315726437) (lf 7315726437)) (node (lf 1135045111048913082) (lf 140748226936846) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 1062946279820984368) (lf 10134610055)) (node (lf 132504104607917) (lf 918817891967893528) (lf 132504104607917) (lf 132504104607917)) (node (lf 12322920481182758518798) (lf 8855355995265201438784) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15772246187) (lf 1062965523690389572) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422740499) (lf 3473749) (lf 1153049058962374692) (lf 3422740499)) (node (lf 35737953558553) (lf 16912842876) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 116009617113100) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 6789149491433807593480) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1269787) (lf 3506553) (lf 8781713125362212110384) (lf 1269787)) (node (lf 12886466742) (lf 136355548954736) (lf 12886466742) (lf 12886466742)) (node (lf 2056347) (lf 130856850292846) (lf 2056347) (lf 2056347)) (node (lf 16443547861) (lf 101165807632396) (lf 16443547861) (lf 16443547861))) (node (node (lf 57728186064937) (lf 123158389325864) (lf 8707908152260916215888) (lf 57728186064937)) (node (lf 57729259970569) (lf 1008918478260535372) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 950373882396278832) (lf 15906676901) (lf 15906676901)) (node (lf 139105000128748) (lf 9002758783581515202574) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 110511187370117) (lf 3244337) (lf 130852622024764) (lf 110511187370117)) (node (lf 133603213631667) (lf 9150404799263056248856) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412365) (lf 8855446071655795523656) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 140753327874156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268876933) (lf 3440993) (lf 8560226090190170095654) (lf 10268876933)) (node (lf 136901614297241) (lf 113261912113206) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777863) (lf 116012436029452) (lf 1777863) (lf 1777863)) (node (lf 132507057660081) (lf 8560081958509419560968) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 123708011454617) (lf 10200834072) (lf 1044936275599523896) (lf 123708011454617)) (node (lf 141300197744817) (lf 123151745138728) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 1071979317867429924) (lf 141302345441489) (lf 141302345441489)) (node (lf 13872496543863466164312) (lf 828759092217905164) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 837764100167843978) (lf 918841539252813888) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906181) (lf 918839882200645678) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1044957721042681906) (lf 16577781927) (lf 16577781927)) (node (lf 141303419248833) (lf 8560117990604973473806) (lf 141303419248833) (lf 141303419248833)))))))
set_option maxRecDepth 524288 in
private def p39229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c407888104d520a61548f3f0bc64994410c18b034107f61548f3f0556178c77192650316068479d818b002201241018e951e66114432d843903fa3cf2155cf4124ca0aaa40dc28b1e110aa67718b691d5e49949398f150e52206c1538f2d05523ce49388f3309aa2f7437c926887bb4a2c41642a9a4ca49cc78a82a71e5a3c8c15487c71e763d04155c37f10890aa693292731e2a07342f6877d0b822da4757891b0c3e0f4c93e873f1292203c93292731e2a1df42e08b691d5e07342f6891b0c3e0f4c93e873f129e206445a861b05560aa41538729251a1c5c1ee8f328e2f0e5c02485e507710f765b48eaf07a649f493292731e2a1df42e08729197e33041ca839d00760f741ea83a909f223944738829104223ec4bb84e917da1c5c79d84350aea2fbc7a087ef17d51c5e48486c30bda17040c285df0d2e18fc2cf87170fc92fb69328beca51b2da47578427251a3ccc1ca803b07514a3693292731e2a0a9c7968b6919820e5c02485e507761394299852f0d863d041bf8808a4fb134426a8f3312970e5c02485e50775246e93292731e2a1df42e08b691d5e245c40888971246252c39f873909a213542ce8f33072e01242f283bd084e246c3398f3a97c70c7c35f491b9e460cfc1b18f41108b1bf4132481b90363b8a273c53309cd206e93292731e2a49c479985cd17c63ce43be8f15039a17b413186c30c36246c40c889305e60d8c130469b90362112193cb691d2a177c79985cd24ca062c3e08f410dfa0c9c34d8eef084e024493d4be396d23abc93292711e6613542e6927d1e121ca40c585d90342004474a8be317ba0c9c9468eef0f82024434d842724f52f7674a8f3319823cec228843909d22f72946d26524e23ccc5b48eaf09aa176493e8f090316068474a8be3002217340c283271dde024493d84270d2e16ac31f864f0c6a3cf43bd82330e7e07c44a4928b92c621b2193c655040a0c9c0ba4be39e463a5479987290df21c0c79d84510f8e10e43f08be2a4fb06145b48eaf24ca49cc78a80db0e320a941378881101e22bc4a492711e660e542e6803b09aa1cec1d3877b0efa0f4c79c8f410e0618ea5b4d265031601145b48f3b0bbe0682441c86512ca220a5b4ce9524fa3bbc022926524e2198c932818b1e66114421c81a124ca49cc78a818b0b42168c2ec8f3916d207347719289836e0064101527d812249f47915283a45205d2932d2651e6617941078f3b1e463a541048eef033a0244322927d1d5e49fc784828b1e7e171c79f87c71d5e00cc048864519824a0c943c673250b02a4494883391f220ca941c397084e0ee41de92818a62139293fc033072e02440c3831301b607cc436880f105a20fc05480f3084e13441de527d8c8a061c1478289052a3c547848f3f0626171c3e3871903e621b4438880f102a22544a4888506721ce4170826ca4cb3a541048eef0122083c79d8645030e3c8c2e48439006e49ec784831303e64994436527b806e0e54144828b1d5e3cfc26a80a9075249e6417927792a622ca932c80f24c949ce0c592711e6649cc008802b008a3abc14182911e123cfc791818901b61c6426a80f3107e203c440827106160c4c0ff8eeea4eb02440545273a4e23ccc0c581a1051e0a0c14885a30b7a177c7578f091e7e3c8c79d80db09aa062438c87c70e7a2524407888104e20c2c18982011ddd49c60c580490bca0682934c26513cf0df475e41fd978e279c119823f1dde3a9c0fe809b03fd07f632d8f3d0cbe330c0fe8bc724d202cc03186af08e22f6a937c92524db254c42d526b80c202ca934cf3d198611d43578bdaa4cf172c01c819aa4cb20b4054490d902a24342cf52638cb6080a930c67124bf21b44b18920a4bb14bc2c446998d32168c34d40bb830e014c11881aa817302e400c80baa4b70bac17082ed14b129ee17282ef14f5496602885ed0355495e0ce810b053d49560b2925381421582928c7210baa1d82927cf1f0efa3d2a926c09b0caa081a925c5fd0c9e1b02924c7650f0a230e1b9882592b2256c452463d8c7a2ae459b86131669208e4ae895f10462094461884d07d213d409a524792ba491649e88c2a4873b8c77e821b1ddd49065238a510c22294a31ec63d158a1844561463d8c2a185c5af463b8c7a168431d523f8e0e099a91ec56f099214bc28b523b839206f476852398ade14e43fc858aa46f15bc253841b08e548762b8921c87ff0ffc1f78516a46b196c35d4cf799ee33e428b5233863e0a042d88206a4631974101522f86be35da20ac7bd0f7616ea207c41509fe103a32cc39709be17841de46578cb2195c2b0522d8a7e0562915ca3f015e292a914c16302ca00a2913c53f02b5489647e862392d6236a310c6230b221882911c96b11f910fe20c843e91af209446b52218ae20f1c20d84a508e5487e2b784ab243b0f1c23b521b8ade12c42c352198f721f7a90bc41b0891485676e8ef5039a3bfa35fc65b040d1af635f85ab0d790cb617f854102b505760ff820302ce197432f856082a70574281815286570cb42af832aa427191433752118bd619243585125849e4492907c67d0d1a16ea906c52d05ce1e0a905c6cb0d8e46c2904c51b0ac615e2903c565093215ea902cf3d1e761b2477e52038946149c2be52018aca12648ffc5270ae947f60c38237061e07ba8fdc1830331) (ReplayFast.packedGroup 6 0xb0c162858325061f2603185168f873c8c4088f3f10621f243e18cbf0c9219342a688f1103e25d43f348318cea177c74a81fd1dfa3c8c1b588111e7e2db45b7881b041a0a24777892b1d5e061c0488033067e225444c889b101e205440c886d129a20c40f880a90b3a109c39e84d109aa3ccc5b8c39707792dbe33a81fd1dfa3c8c1b588111e7e00ac02480451e663abc1ca84d5067e226440a88b3129a0e9c39f83d30ef61df479c8f410dea18ea5b6c2db10223c245b6881b008a0a6a5b6c1890cea07f477e8f2306d60834777892b16d9210603385168ceb2dc4024839703fa3bf4791836b10223cfc79d87c716de067c2e38675084e0ef438b84d10a624a4c1448f090e32210439e52939982139233ac1fd1dfa3c8c1b588111e7e3cec3e38b6f033e171c19f88991136205440c894d124e19cc33a859d25254a8e493881911360cfa94cc8111e7e3c8c79d87c70b8e07f477e86730cea18fc36186d3240a3ce42f986b896e307f477e8f2306d6204479f8f3b0f8e2dbc0cf85c71d2a3ccc1ca803708722dc475782891e121c6494c83a507a64a8c40c89270cea1b0c36992051e7217cc31b52a39e660e5474a80371e7610e44088f3f0b8e07f477e8f2306d61f1c5b7819f16e23abc1448f090e324a641d283d308a2226c4a783390e720c343bd877d1e5a3af479c8f410c720e042fc8ba1038a3b8a94cc8111e7e3c8c79d87c70b8e07f477e88b3116a205440c8925129e19d4949c7390d861b4c902877b1e724a462f9863497bb24c44a74b71887200dc1ca87c70b8e135419f83a924ee22625b7c8111e7e49c440d8f33008a3abc26a8bdc96db0c4c19d82ab067121064a6881511320cfa40dc1fd1dfa3c8c1b588111e7e062c0d085d90bbe3ce479d86d303be1f1c5b68b6716e21fd438944e796d6139c5b740f181b61c640c488af116a203c40c88811086253c137873b05ce03c2408cf231036178c0fe9293041a4a6474a92a3252207f477e829505220a2c7578f151e1200cc1b5818901b60cdc44a88971132203c4088815110221f442082a904ba0b8c077529186164a8c0fe85e310364a4c10692991dfa062c956809b0d7e081c79e85ab255e3b8c0c285f105220a2c78a8f0906d607149539290a55f01840db52ad9d2a07f477e80c11d4d4aa64b2887ca547206c0fe8efd03164a8c18592ad1dc64aa40db801900c21afc753822d1e794ab60fe8efd0316089c11292ab9e7a3a9c04d86bea55307f477e818b0b5617f41038f3d013608b475352a785420a9477192a5836606d400c85ab040d4a8e40d92931d2a07f42f1820d25323bf40c5829505220a2c7578f151e1200cc1b5818901b60cdc44a88971132203c40888151102245c42082a904e203bc15082a50b2a166c17182e71dc6186c950c1b5253f17e479c52939036178c0fe8efd0316068414a8291051600447578f151e120dac0c4929d066e2254407929311023b8c15282a8a53b062c18581fe903724ac777818703fa3bf4791881b067621b4148880f1e2a22541b5833690373bbc189881a92573bbc0fe8efd2486087c49580611d4d24ae77781fd1dfa062c9218221036e17f479e481d903a24aa948d29104b94a6e4b18862a4c3024421c926103e54a6679d8efd0d861b4c9028f391e8217cc94bc7910c694a563718f40a52321fc0d48867902a219a489c59f103a244a947c64503dd49f636186b8a4e71a4c932c6510ca61582918c64f0d712da67778efd248608741608f2c901b16ec01481b10b7600a43bb812305ad0cee74a809103d90c9e432896510dd07f6932818b03fa4a2477783271e5a0cec0d0800f03660b04784880d06263c8a406d26503fa4a2477783271e5a062c19d81a1001e06dc2fe8f3d0c9206cc1608f091d2a0244150929516d23abc1548885102a21c40f9432783fa4a54918832686772da475785e31e7e49940fe92710bb2103c93e92731e2a3ce43be85bd0b424a2477792951e6600ec1ca818b036a06dc02680611d4e025c94792911e5a0b0478480db0e32003439d833b10194a3e1508b691d5e178c79f926503fa49c42ec840f24fa49cc78a8f390efa16f494a83271e5a0b04947528983164a4c0d085a10b464a2294ad2650316061c0c48eef1e124a4c0d085a10b4606d41398200a527003c00881b70b56080a918d26503160c2c9488eef040207fc2d19230a5230c3c7914327a4ca07f40c58327002200640d085a1036d4a3e784871905521cec440833b92c62522193cb691d5e49940fe92711e664a3c79f84d503160c9c1508bdd0bbe068400781b2864f2da4757926503fa49c4799928f1e7e13542e692731e2a4a44791836517ba177c193833b113220544a6873f0ef61df479c85f90df218d2948ceaf1e7e135401d8f0901b60aa4440880f107e03ca947cb691d5e49949398f1505163c2479180db061a0a8c1b2826b251b220493dc80f17db225419b48458caa080a0fec1fd1e450aa606d826a83fb49940fe88451dde0aa479f8bed24ca0aa479f85e3031648c600881a0910f20644434bed831607fc918828b1237059c1974845a4ca49cc78a81fd1e5a0d947718185045e0c3c74a882981220cdc0f682aba51622520fecee3030a2da4757926524e63c541558f3b1e4607f477788290056012474a8f330122172421c927b01523c2441680db054a)) (q (ReplayFast.packedGroup 6 0x3c476781830b9600d41598f150336216c4a9889906ca0cfa969c183037e08f40d452d181e23b3c2e58011008e3ccc21c86730c7e081a967c0f11d9e060c2e5803505663c540cd885b12a62264185831f1e5a0d9419b52cd8136080a95fc86310da4afa1d4c39508720ea2965d28b10ad4b2647c88b6a58f4a6c42b52c58306066a961c1c31dc54b060788ecf0306218c43681a9257e08f477786bf1e794afe117830f03de07b42cc8005035d4af60c880f11d9e060c103802101360a0475382a100a606b295dc37704cd4ace36292ba85670acc1428eaf1e460a1c79f80f11d9e060c2e780390336216c4a989251e824af436186f10dfa4aca95ec2b31e820e1413345978d8a165a95bc3cb00514ace79e8f3b0f8e4aea15ac39509aa0e9a159cefd01e23b3c15981bd1dc60ad40c881d52541196629f863885673bf415992bd056a06440d9830b01e23b3c0308ea71e46196442b885b12c6254c4368899256e3bbc10f809725654af615982b503224af42d681b4a57b064415a8281003606ca95cc1910b5616c40dd801b05014aa679e8f2d23fb19248fe4be390b24aa412e48818322006401081bb0b5a0a02159cefd03223b8c15982252486089c1118ea71e7a3cb404d8be285670acc4b188570cb303c47678659050e3cfa3e1c0f11d9e00d474a46598306173c0cb42b39dc63bf40c880f11d9e060c1598285050e3abc7918f3f0cb2220477792b9061e3cb43e18f40910303c476781831e4600e40ca885b12a624942e792bf0cb6195444092bca57f3bf474a80c11d4e026c10352bd9e763cf490292bb8c8219ba32cc0f11d9e060c77e8eaf0072065442d895311323b8c18592b9256e3bba159c86d10c603c476781830542196415981a70bd216442cc85f11e5a00040028f3d033207c442c8eef12ca196c43e8f2306ce49f412e52b990da218c0f781ed0b3200140d552b786160c7c7968367066d4ad642d895311320cda959c18303d9205636186928cb303c4767818305420ad477181bd0351165604880f11d9e00d40c188570b2a07c42c9819a8b2b215c0788ecf006a3cb40c18871102a221432c8ee3033606542ca85cf037e3cfc78a8f23061e0a1c78482ad04d94ac636186348f2714c428b465990ae03c476780351e5a4ac479c865903723c223c5c6e10c6d06e62fc818d01e23b3c0c18cc11986066c2de85cb0b9e174479d8f3f1e661c841cb85bb0cf618d431b878b07fe0b1c03281b88cb34ac479c85f9031a215c0788ecf006a060c18c819b0b2a16f42e585cf0ba209b41388f3b1e7e3ccc15082a301b606e478a8eaf001e1e4c32c868b0c694ac642b80f11d9e4ab601a92a7830617140cd529d80ce06e23d2c0470cb11e763ce85010f4924664a98918a53305ac0b48028a5273a9c2fe927b80c206ea5b7c5f30c9e1b8435c4b6b830e218c43681ab000a07c2407c86d101e225419f495190e2219c05d492ba4f621b2459c5b10d7122063e38f3a90f7030474a484f9e8217cc37486b89063254c44c48278bd61b3430d48118cba15820fec3950b9a13541d441a1888a1582078c8111e7e03c478a81fd0342011475788111e7e012479984d51e4600ac00880f11e2a06741418f090312036c079883f101e22041388313253a3bba40fc9631101206e09b8819904e213a0d0cf4110223cfc0788f15034207f638c81fc834303c478a81a103fb0a0c78441a19e4607f475780f11e2a062406d81a1101e2204138826f06160c341508f2d0f870dec1ac469b8ab6113219dc73d01e61a6c4a841a190223cfc79181a11e761f1c2e381fd1d5e24844a4873d09a2135479983970bca0ef42139298834307f475780f11e2a3c8c4088f3f0316177c0d0820d05063bbc4958f09030e0c4c38c80db04e20cec442895310e119d62138b6e8b2f19042f5866f09cf167c4908963121107f6078828f1e2903c679188111e7e07f477e818b1982330c16d836b1d2a19d42ef80f10b2616542cb85c10b9a3ce4799804924e20834777892b012207c44368871101e2054416883f112a22142738eaf05123c24189826d1e820a8415286f510623b8a273ce950122177c7918f3f03fa3bf4074803310520a6c19f80a906160c3c3e080c1084e3cb47a08ebd1d4e207c37a869281e319d44088f3f03fa3bf46608f410f8601240228f331d5e13542738f390dea33040fe8efd10223cfc3e180451d5e012479984d509ce3ce479183950056005c7a086750bbe0dac0c58cc31036071477188310bf218dc31a83d30ef60e9c45988b501e2205440c8f091132253c16083370e763cb438a830f0b761954777481b808a01240ce84e916d5139e022804903be1df40ce84e68f873c8c4088f3f1e8219d42ef81fd1dfa0dac0c58cc11986206c1068eef1256061c3e182891e121c64189833b10da21c4407881510f6221413682a105460a9475e8f2d1dc60e0494988311e72077c5ba48318bf206e431a806500ce1e543c685168f873a5433a881b041a3bbc04881871256177c79188111e7e20c47a087c103fa3bf41b582db1d5e0a6c019882906160c3c18a8f2d0f8607c4436880f105a20fc43d80a9084e030475e8ea7103e1a4c949c6c30dea09740ef8f38903f3a5475780330316330466185b3103e2dbe26884d516db0ef4799481f8b6616c41c080f301ea036409382810302) (q (ReplayFast.packedGroup 6 0xc79682c12572220404c82071d4e3bbc0cd8f3d0bfa06d204cc0610365000e791885b1dde000c15082c310ae258c43685948007216c77782c310ae258c43680031e7a47f4791400385663c540788ecf00263bf40e8885b1dde08741b482c310b2259443e825d0d862244179877b10be23e445b885712c621b40c88183198232fc661869d0bfa21ec79d85cb0da619149478f3903e20c6c18e80030016026404b8ea70b260b1c16487650d721f8c2d189750c6625ac1e983ff11e23ccc2a68435074921ee2fe80131dfa216c777821d05663c541b480f11d9e0744161885912ca21f412e86c32461216e1598f1500263bf41b4885b16ce21ec7534b67834e0acc78a80f11d9e004c77e81d10322026c92686bf240a2f8c161485b834e004c77e8191045608a495541a785663c540098efd0616069c79683691e464ad416147c3854e17c496945938bf249ea161c2b31e2a03c476780131dfa07443e141a786160acc78a80f11d9e004c77e81d103060c7c77787c310ae258c43681a71e7a088432481ee834f0acc78a80f11d9e3c8c0098efd1dde0dac0e887c310b6254c44c83390f8221644b2891710ae258c43682c30c8a3cec94a8211034d0b0e00980f11d9e3bbc0c8818303e607bc04b924316d24a4a0d3c2b31e2a03c476780131dfa074431f85930b32191479d86950b42176c2e98f3f1e721df493e861a802703c47678e95006a4a7c5b380130306069c185831f1dde0654048885712c621b40f986450c923cec9348f3c834f4a7c3e1885712c6218c0d38eef05863d020d3d29f16ce004c0c880f11d9e060c0ff82010042026c2d8865b05024b5c7538f3d05423b8c11f8053034d0b0e5b3837f253e1f0c42b896324661bc479e864905863b8c1608356a4672d9c1bf9232a54320bc05452698dce49a294fcb6705663c540788ecf037e07647718b6d1e7120c6418885aa52f14f428b4b6780262d9c55782b31e2a06440788ecf037e07649508ee296cf09cc5b35233802609925eac65504012d9e7968f2316ce3af41c48f4096cf0acc78a8365002606445ea830f1dde03c47678b67037e080477185ab246548f628a8158a46707fc00c81b69d5f0a841ac4b6d83220b042fc81b4929f193c10b4595832203c47678183129e06d400d80610b5a17f41408ea71e7a0c2c04b8649047207d20cdc6490472025c0f8401380263bbc0cd8ee30b2a01844a78f2296d70084059494f929e1f0c42b896310da06440db81b30bfa0b0495449e78bf24aba4a7c2b31e2a06440788ecf03b24a7c0db459583363b8c0098eef1d4e165411a823913ce3cb22cac0131dde025c0cd8ee301e23b3c0c18f23129e16543e1885712c621b40f8864913cf3cf42fe81b88f8703c476781830f8516560788ecf030616524a7c2b31e2a03c47678f2303363b8c0098eef0306076479c85f903721656796830f03da21b44b185951d29066e0098eef05663c540cd894e90df014c118818310de06ac2c88599032e4b2c162486f8306218c432896312ca215c43781970b260b124a7c0f11d9e06fc0c18f2d054e3c8c95f896310ae1f0e3e181948337253c0098eef03363cf40fd8f4083370acc78a80f11d9e06fc0c18649046617c416181a912c6219442b896510de07c4001819a929f279c44dc2a106bd1cfe04e846b0e7b02cc33ac05f0a2d0ef6498889a858b025c11881f0858708cc2f88b6a83f71bc41bf82668373064416081b483370acc78a80f11d9e060c0cd81950b8a06fc79c81b91dc5004e159819101e23b3c0c1820b1e463cec74a85cb006a066c42d885d12a624c44928843259e48cc75782c303f60a040108013004e036414f82070d7e03cc2d1863f1e7a134416286730ce21f0436287611e821e4479c42c5884e10e45b642c381e23b3c0c185cb006a066c42e8931129e216c4a9882f032216942d885b70e2a1c841038f3f0022022c3e3873d0cea02a20fdc2a11d2a03c4767818304163cec2e5803505663c540cd885b12a620bc42b896310c606446608cc3058a0044012808b03f602a414f842708723ccc2f083bd077216ec26e85e90eee0f2420985170bf217cc1618ee31e7a4b4c79642c585423a5479182b31e2a03c4767818304163cec2e580350336215c4b1886310b225944488191040e1afc2d185ab0b6618fc79e82c50f821f1c79f8f410e7e3cb41b292bd1dc60b1c164923d03b23ce43819296a47b0acc78a819105e61dec75e87610712201491e8067036d4af61598f15032203c476781bf0be24b0239fc2a101e23b3c1598f1503060b0477181bf0be206a40d6823f009a02cc75342c581e23b3c0c185cb006a0acc78a8f2303362174498894f10b6254c44c89251982330c19f86730cde4acc1b28f41084e10e43618f391e5a3ccc16182c507fe0ed431984d10ef61e4439f8f3ea4670acc78a80f11d9e060c1058f3b0b963a5401a8f230336215c4b18863259e216c4a989250322038c1468f3f0f8e4b4496a8f2d25ae3b8c0df9233054209dc95e82070d7e16cc79e80290be201340d652bd85663c540788ecf037e060c1058f3b0b963a5401a819b10b6254c492885712c6218c0c8802503f64af42f485990bda16ec3398f390872175c799523381c606446608cc3050248cc3929254813f027c2b052d783220b0414092330b5a00640dd52d58f8e) (ReplayFast.packedGroup 6 0x4405a53dd8a7a18c43d04ecf81e23b3a9edc5670af11f663a887d90f39139629984c9021e13929ecc3c90a2d4f5e1cf83e4a7ab125c33491e689cb1d5c27253d382324f46293813725f247fa9e7c527103648229e6c41b0899206e40d8906a7971fb43a893750fb61a049d653c9a65e1e0a9e3c5d50ec216b431a4903920624144af87650f094d3e264810f269d1a06340875b0fc14f162b883c70a2d4f0e1fb8516a78313546f653bf8ade12c42c453bd84b21b72466c905119922b6456896ca60b15bc98253bb8bb218da94ac11f02b106960d290f890974a5448188ff120a256c4af884b272714b417780790c2e4e4a9dcc2e50ece1e0a9dbc485271d4ed63a8879ea7674bdc09b53b190f60dca9d7c0e925dd4eb63db87b50b754eae2af87de9183256c46053a9a5f204ba33bc6810ced4e9e2958136a7274e4c09b46778cee16ea9a4c7b326914e962b787f30b154e8e3c2895512e325cc4b887e4910b254c44253a191021e12044c7730ea202229cfc7b3069e1db43f2539d8ee60bfc3d1539b8ea20c143ce539985ca4e5e3b38784a70f185c03b839f07d522f629a938689c3233c45e44d9898a13621d8c4e125da0ec434b539580ee3c0a9c9c4f70f094e461758372a71f0f041f4538d919e20e29c5c6df12b2256c49c536f8a664dba9c4c88b05614e1e3ae92e4a4c7063c931532b89924caa9c2c073026d4de60f18ed89dcf131407484da91c31e14351937912b922b648288e0907b22b441e4ed59e863b540e18ee6919f25cc46753838f721d443ed537f8be61ada533c07300ee299a422c76526fd04e60c78844825f04e4277812ea7031fcc994536786a64d9a9bfc6a50dba1fa49bed2b912694dee97b88a4a6df13249b752ed89924bb242dc4c910b54de636e893b927a24ea9bbc5030a2a1e7a9bac7710c4a1e6a9b9c6130f094dc6124834d06e54dbe3a784e4a6db22841b952e589924b9290ad0e903c648529b5c34d15914da64558372a6cf06941585365895a48724b4c97910f324f443c42d185a225a29b1d24311454d562969354a6c34cec3c140fd822203f29afc5130a220b4a9aec41b0ac14d6e3dc92d8a63b159c3d4931ca6b315c49abc0b91a41236e2b588daa6ab04cc18d878285a325ac4ab42cf859e145416848db8f521d94262851f0e66236a985d30b0efd4d4e081811f0a6a055a9a8c4c50e66136a9a7c75d09c94d3629d9308a69704dc068857ca613047c17b9308a6931d941a39292a68f119c05c534590f60dc29a1c7650f661f929a0c7650f054cfe13982f70535236e26d88db11c225ac482895712ea25b499ec77f0fc61b143e6533b8c46255a99cc7651ddd4cde2928cc18ace3302940c4c9250122264b98888a66b255c3c1533382024cc60b38170a65f4ae44aa48e592e6239427c532d8992040c995c53509c94ca62b784b70a6e161a455c8ad11554b06481833525814c9e1278372a64b25e446ac93d11a94c8e03a8136a6431d743ed531f8ece1ecc1a7931d8fca4c6e95e8578a6331fdc2c553178a5218443c2531586aa0e2a2bac523093a15d2989c4cd0ac14c462fc8636a61f1af46af47d98c4a1f64986c7b50fb54c2e27983e8a61304040ab53078ee61e7a982c4b50b0d1f6631587d90b754c0e27a8130a60301d409847d98cee1edc3ec52ff8a46127c2bb52fd8abe1f6a445c95b11154bee09992f991fe4bde4ad884aa5eb19a48fc52f38ee21dbc2dd40fd81fa00a2960d2c106dd4bc63dc87daa51f0d2c947929e90f721ec4b8494d92a62532977c4c909c94bb61d584e0a5d741bc1b59058a5d3132427052e7920a240a972c10309c9022617c879e810f021c0078088a5c70b7c1b9478b8be6174c3c552e18e8a1d542dd52df84a20dca96ec27306554b6e3d683350f9d4b66139832ea5af15040ab52d58d4a1f9a5f1c54117c54b4e0bd81709d2b14842628e94911f22b444752d1a4120dbc967c9032583241445452bf8a7a18c43d14eaf9d5e236a3fec56f0a721ff295ec8fb257325cc4b852ab8d0e1f72954c27305f20b4a94fc76d06961f9294ec10302e11ff60be87fca52b149c2bc52938fca4a3e4b8897311420dba93dc56710de3bbc4b484ed12d649a647e857881ef03fc07b802896cb15bc5b2525d878e104a921c96b12d11ff63fe858aa4670fac911c8db12d622fa46ec95b11b94816262851b09b63cfe91292089ddf1ea44378ee38fca25a4757c96b12e93a5626d81331093236c4b5884896cb14e45b24cc18f9e15e465fd22312d12f8e08f815696d309cc1694b678e821d342dd4b658fde162a45bc7831103240c482895e90f725cc450486f8f521f3a436c56f24b9066601e819890c714c4271485b8756138a427c2ed0a5a04da426c7a90fcd165630085ff0a2d164e32d86b8886b0634300929c863b16d42d5805b036d0c6e4af82c3920a2132159c81f10ad02662e986348027175431a400385663c540788ecf00263bf40e880030132490c1088b64834f0134059409981323a9c0018ee3034e0b0c42b896310c60acc78a80f11d9e004c77e81d10322060c42d809b1e5a1afc79e82270be22d9c0d483631d5d02660018ee30586215c4b1886305663c540788ecf00263bf40e88183044a21bc0298eef035617c42f68f3d1e72196c4274003834e0b0c42b896310da06440788ecf0306)))) (q (q (ReplayFast.packedGroup 6 0x2fcc08c8073279d52e60398972a96f4b14a5ac8b910c1409e8a684d5204d52ce2ee83b887a30f4428b48cd919a25ea99dd33b0efd52c602b80b6a95f243444c54ad8bc20ed2a55d2e70af152a608e8084a94f0f1c23854a5921623049b354a392da5286973857aa93f1064474549d8ede1c9aa4dc55d089952662f083baa92f0f0493354958ac6146c248839f280149a693484daa9270eec2ee844ca92301840dd548f8c2e4e62a46d22902e1522ea3187dea913185c55752178952485a985c0770c2e4c2a273c4e70ce5521e22f80c50db952163b693faa9071ca49784f018f223c02a40c5e516e1411e84b9047038640daa3fc8d5120151f623f9266a7c704749f1547b8cc651e630286df28ef09645575475873a1ca4974542780ea509aa39c55b0fbd48ce1cf856924661362a38d36109b551be34e87e2915b135c45687cc90a704643b6885312f61f8aa36d43912f151ae22c93250fc551a627b93d0a84312b4a105467896e14dc2c45387a70e136a981c3eb07d2135498154298a561ca4274839d07d650a41f254658ae60602a31c55b089d518625b8180a8ab059c3dc9454a8bf1d443ce545d80ae020aa26c7a90eca5132a2dc97702322152a2cc0af1fe9515e268839f281e476aa2ac7dd0fb615842ed86530d2d3b9e3948ee6a8a71ea43f154518a62043c42d544f89ee1e0aa26c6a30fc5512e0218450a5571a1c34d92aa909321240975447919e4ae4a2354498eea09dc393544788b251162a587e2a88714bc9a754418a5e161aa1fc5bb287b10843598470a87719042df861d0ce2243c48b543991aa1172a1bd40f23ad50d63d494338eca1f8aa18d41906364e5a9fac03f0105488e1f5922309ad048609093f4a85f026c931542da8320c6c906542b8cce1f32a14c4f50efa04daa13c5270c220fac1f484f509e604c426a877ea84b198c36d54238eca1f929d7c729275d11b632b846d08494e5e1739396a8430f1c239541f8a624d3a9bad375275a1f6aa0ec7a90f99506e20f844aa83304641738136a82f1d9498e54158782116aa09c61b282323bc48b540f80860edaa06c6112615502e20e856092b3048c4ac54098a721fe42c354078a721fbc2c354058ac61ccc9049225a44a135a934c62324d1500e22f93250fcd500626c862311fa15da46bc8d7127d4ffe0878760a7fb1d949fdc7a90fc94fe633486daa7ef18143d053f584ea039a9f9c5e107714cd620d84709d2b1484399856b09b63a5431184f726694fc629c8588a7df106422d53ed8b8a47ea9f5c5630e6615dc91284daa7d313a438b829ea7cf000c0788298a70f21240985367a70e1dfa22bc45711d14a9648592a526ce0e7439484e8a7a71ccc906531f826e4bdc98f538789e60f8a9b3c6110f0d4c7e47f857ca56723ec2be52a59182242c30883e309e61e12933c41908b1498613982cea4b3011c1dc523b8d4a0d4c3f452058bae0ed25eac7730f4129ee1e3840a92e70b8c9e9496b807e010c27149658246258e02e851692b7198c3e64959824200a24a9c43d08b2233c46343b189920ec24a3c5c924c11f663f687d8904714ac4114829830e20a20aec18f02b9251628e938692871db49b3493d8ac64812499c525263d06662e881989263063c952492d8b7e4aca491c18f17a90b160c282c4875317241d4491f85d629ea154c1c7247506260c482a89223073c92c49058306499a137c18904dd09b60c4826c84e30624138426b831209aa0d5c185035506be0c281ae835306140d441f1830e07c20f6c18703d907ce0c381f283df061c0f741f5830e07d21d2c39507490e9e1ca83a6832f060c0cb44db898a136a26bc4c509ad06560c1819490a7241442948c5920a2312409c953102523be4b288ee91632594458489792ca225a42cc96510b1243e4b28922919724f4465483b927a20ea42ac95b10a921ae4ad886a9217256c4ac48f592d623d2473c96b11cd23264b588c891ef25cc47b48e992e623a244fc89f126523e644f891e9173227c45c485191f22142415c8f91055205e4988816912724c444948439262210a479c96311e524264b1892c906f258c41b471d928e1c7247bc9430e3923d64a2871c8b3f243c2cf48f39212167a478c9110b3d23be485859e8a9b23dc2a648ed91ea1532475c8f30a9923a6477854c91cf23c42a644f991d213e245dc8ed09f1215647384f890a723ac27c43c591760f120b0c85502c121464298160902f21440b0400d902e0032409c81300194f962f681ad830a06b2976c53125d948363b3920ca73b15049ce534d82f64d325f1c2ff17c5218e2648862a63315bc98c41fd807607f20cdc18703354b360c792cca55f0634957524d831e493235fc18f0d7d0ed61cb83b487770e5c1dd4727899a1c9a073c4cf01cd06ee0c681ba83ff063c0ff458d8ade16322c5c56f0b1516262b785888b0f15bc2c341b7831a06da0dac18d036906ce0c681b289d3132427444e38992138a212c39b08490ede1cb83b687730e5c1dc44738ae211ca2c7c56f0b1d0f461cc83d0840f063c1034201831e0802102c18f0409080e0c7820288eb15c423a44718ae211c223bc57108ed11e62b884789e13000c784428183220a02196c11f06594efe29b93be93cf06344f3528984124a2290dc53724354f8e01480f7023605529c3c495270d4f86021844aa7bf) (q (ReplayFast.packedGroup 6 0xbf617e877317b153364b888faa9970bbc039812ea98f1a1c22454c58e661e0aa61c53d0c62102aa5ec011010551ee17e9306a84f1a943f4541184a61a9436e53e7813600a29e9c355071929ae2e987e093d723cc4574933861a0ce202acacf02fa015247ac6ff0b0d015602a8acf126623d24f4c7b306a21f924cdc7f50ea20e3453587e0926724cc4cd8ad915ae530456e8acd0eca1ecc90488fb2572530a4cdc99b13d124ce4998ad893d327a45f889eb06061f62499ca3d15ae158c4cd93d315ba2b2c4998acca70b0bbc9c253d395ba2b2c56d87f524124bc447f8729121648324cdc99b15b54bfe444884694d71be43ce499b8fe21d44181879d0fc218c437b8687155e021c53393e70932127c5eb499780862dc24b9c39b0ac123d6535805512e64bfc51e8ad915ae2b7c4cb899b15ba13142b18733280a1d943d49209266e4c7447d88fd11fe4ae4311924312161f8c26d87cd0f061dfc07485c90c820bbc09485eb27a6239456683d5061a187447a9410a7a72b3c0b3835505ea09cc197829b052e1eec9c3c5e30ec14bfe51e8ad912e629ac02a8ad715be2b745658563023224cc2b184c5241223ec47e88ff25722b74921890b0e6650143b287a90fc621bc47287830efe17bc19b82ef0b860f5430e891911312fce9e98881241125ce4b98a3c96d301dc06a4973959e29ac02a8b6912e62b6456b8adf15a22b6c2b187a9093e01d497f87fb11f623fc95c88c117e62b349c3834106fa4c743f38ac909e61a7435783e507d22b541cf860515a612a43885387810e2b241a88f3097e71dcc17e835504e62fcc08982d2a24f021c1258f0297e71dcc17e94c9078a03a43cf8729270d2fbe483883d01a925ce56c8ad715a2158c24f897296d32b3c02a8b6905fa1dcc56d8bd98ff64afa5b4ca6b15b22b7c565876d17e64c72537c5630aed0e8627f847080ab2b3c0be8ad9147a01545378ad70ac62b3c1d08a6b241223ec47e92b90c462da456687b328f52da63f892f11dce5322537cad7241223fc8938adc94d31fc49c143a195b20e8451e45438c0a1b721d0cacf00aa29a42a183a115ae0bf490488fb25722b7c3d483c529790e8656b805514d613142b1920911f623f447f92b92486230497b84a315a201d456f899713362b2c08c939f0f521db49e788e5263a1f8c1e182a30d3e0e843978737260623cc3628895066e1f42534ca6b16d22f645348a6f0ac6482439988fb11fa23fc95c924312164cf25ecc055284e2fbc5ec8567297f212c557542780aa482447f91279216230497b8ad10946509a5b4c05514d628f48938ad7159e158c90488fb11fa23fc95c862311824bdc2518adf15ba2b443d482fd0ee601d45b484db01d25324a5ecacd28f72b249fbc35125a9449e90188fb25722b7c56587a90eda1f945f9c35315910e8626292430c46135c3e788f5074252bc19b4b698e524fdc9814055959e01545358ad9147a2fcc29e8add15ae14f490488fb25722da41e28765159a1ecc8934bd385de184c12c807303cd2da65e992088ccf197c0508202878b140c280835516d1015656c8acf0cce52f45358a3d159e531c56b94bf00aa530490188fb25721d4456e8acd0eca531202ad203120224ec251947b15ba480c47f890b11fa188c2b184db01d2532426b8395098a241c41e88fb09460f4c14d82692572265c56687650f661dfc3c188f70fc61824303812d02521a7c35186cd01aa23944778055078953260b38174a98f2b3ca5f8acf09461ca49018901127651ec47d92b915ba1d94a6387db25e21e9ca618acca98f1d94567838126b62b34a62c7b329871f941a88ac8a6b7059c9ad54c182ce0d549ad54bfa40623fc48594bf29862b2c3a894c0a987480c480893b11fe242c251947b159653069068adca97f128c901890112761ca4a3d8bd395962f4c56e547b8fe21e74a3d87e0a97b2fcc56c54bb850e0cba5f9cad7147a0bd42b18bf2a8f3193c2dd4bf3894625ca333cad70cce2b7a5f5c2cf05324a241954bd391fe242c9cb8613155d199e3338a3c91e323c496483a48ccf199c56c4bcf80224a0a333cbd30ad62b3c5358bcf2412128c47d88fd11fe241c48092b90c46490c485883d12762fac5f984d709b600ec3338add267b1ea43b2933c8ccf0f4c3b987a30cce51e25f9ca6b179e1ca4399930715b92fae5e98acf14d62f3c3618801159e0e2490489011276241c41e88fd2486188c251856b07a62fac26b84db0f5200ec3e686678cd2199c1d288b9106a2abc12c807301aa035c04680a897d71dcc39487a1155e51e412c80730f8e3bdc204913497a72b645f58acf14d62f3c1e99209094623ec47e88ff12024ae4485893b15964f4c56e8bf317a525ce4b98aae97e71ca43ce9479155e1f1c03991af08123ca25f5cad914d62fac5f94bd38f524e7c5e9497380e625cc5654bf3a41223ec95c88fd07a61ea45e9939f15952fae5678a6b179e2fcc5f551278fc61a945644bf3955e0b8c5654beba41223fc97b84a307122abc12c807322523bd409783fd09aa449a5e9d2430c4615ac26b84db0f9e1f3401d83370cd2199c44c9277074929ae5358a690a4e2faa535c5210a3629aa5e7cad729760b6c17a8bd3155e257c5f992e70e6648245e78a6b00e650b25e9c2db05ea2abc309878727321ccc5e954bb86062b725f9cbd314de) (ReplayFast.packedGroup 6 0xdac4028cf119b60c140c0482799ea142c286856f0a1e13f46768197104e217c42c92c910fa344c499836306ce0dac4048cf719e20be418f835a926715c42b789330d9e340425f84bd088e0f4c2138cfd007a0e9267cc227045a3384add8cd699db15bc2e285cf1a0a343c68987910fae2002499c57112660972413c19710ba21841de8bdd11f2209c6894933845a575a413cced19ea15bc4138d0f05321c6468487c10e721dec404836306f624cc67c4d098ade20041818806904f15bc3eb88010ef61e444138d0491373374672850b0a1a15bc28784fd2c0a33a466c885710c24a6c40e8dcd0416342467b85cb11363384af28d0b0c82344c1bf835f05820adc14b82992c1e201c3a88808ac1f34242a786c30e0e19c4680844d085e1e9467e489b8ae2572466b80532c1a342caf186bd1a0a097c44d93e4ac1b014c11f95f49b9b33746748cd910ae4a2cb0285711b9a36e4b068e51033602e4694560d8ae2582e35e86f11cb1373666e8cd910ae4a2c2b895f104be0df41bf80b9261e37340cd8d36abe357c41af560980b600a2b03c3811a9958162a98551068257fc197960384e658065588353156557fe55a95fd86a22ac2afdc34f156557e612f880099b3060c0cc8195032e00bc01c85c50b9e341467e8c9919b2343c26f9590abef02e469b55f58be206aaaf9c5710dc21af2af8d5d106b957be0c08d44abdb0e246c155eb8d865662af4c67f0b75579e344880899bb339466e55e58ae2573632d95ccabc715c432d85f30d81578617a82d6abbf1bbc35e55dd81361afa672c56f1582339410685710a9e2af45588d130d5e342c35e86ef1a02113423f8abaabb70be440255d78172335aa58ccd7013652c2672ccf519ca154c2a895db05120cccaeb8cecabb7154c0ba55d9852a05d2aebc3131569575647d8a6eaba3154c2a895d09a5b02e469655d38f461e7c31292e094df146c53755d184e60ccaae7c76d0a364c72ae6c5fd0d81572e14582d2ab9315c405c55c799ca082467455c58aa605c2ae1c5712b831b0c35e55bf8bfa4abaadec035032956ee2b8809b00c202f2adad5b51c2a37540ea8d72ab7314ec2c555b78a821e8aadad5b51bca07646b755b583a2077c6bd55b386a22b32ad8c1d503b63bd2ad7c02f23f556b6033806108e54b3632a820b259956ae2e595a72b5349bc338553b8bd61714a9d95a7806a47eaad2c3fd0e2d568e048821b03e156860bc8176ab3f1fc49da559d8d5e1f9aacdc3c1090a116a0bfc53b02fe055aaccc64f0d2504f602c813d27e9565e299874f25d1565635a83cd08e1564e1df869d08f1564620185d700860eeaac7c17b28cd55462919550ab1b148c2be45978b7e165aa23c52307821214357857d288e23ea9fbc7b327ed529629486112949562e24586a32b121f8c27684f30aee51fc22c558992f225ec46a92e708b213ac2bb558784320802ac2c0430bae100c1dc5583a14e418436990a2aa8f1d94aa355818206138aabfc207042155f6abe90cf2172072c768557daafa06fc0eb8ee4aafb3c5c0e090f2aaf724ec480557987a618ca858c5dd0bc21f8276ecedd03aa07240f08ec69dbb42c40ed81c31db942c68588ec8aaef0a7c0718280aaeb070c0cb55738dc20262ab8c17900a955be5188611142955b60a18080aad70c4c88c5569907a241aab3c4a70b0d55960bf9318aac7062c0c790bea9e353c43c250b1839e42c2ab0c5250c264e842bc555f8a5e162aaaec5250af1556e2b28576aab3159424b8576aaaf149c24f80750afa4be4a0c555591fe4802aa9c71308ce1c2a9d7c0450092138a9aac5af0b661aea976c90b25ee4eba42dc53125da216c39480e926a955462b38576aa9f14b4099554d82ce05ca9d7c52d275e4832466c56d119951d62a58458a75f4ebc09948cd8f5219a4297886d08f61064a2689751192490c21e94750f99110620c86a3088223343f153558ece4d52aa5d20f0fb955263d495478f064cbc3f15545884600a2aa1c53110b555063d687ceaa7f455c0658fa6aa7b47eca9dc61d2a7323e443055378f665332a9ac5c523f64b1c0d555338eda4c72934c56324d152d6a5a83a4916f22dc2bc55318d221f72a97c467097954b620c845caa571a243ee55298d461fa2a93c119160d549628f8529152d548e3578fbca6c31ccc9b044f9a48a13e2a90c6690f5a1f42a8fc537096e163a9b0d36109ad54763b394e6aa3749b441755198422493410c55178d120862a8ad51515c20d4457b551586a60d3c57155138c222112553c525154d54460238b70aa1f4cbc3c2550d8a8e15e2a85c7e92a134af42bb55078232294a553c51f0a5a2a9aa82c56909b50fce20283f30a2d540e2fb85f50a2d54062b184daa9ff146c290851d15312aae5558527192529ae2ea8a6aa9fb129422554fb90620cfaa66d4cd0aed4bee97d9200a9f31d94a734e859cfe1f1c74254f7873e1362a7ac7a927921f92a79c78329e322042bb54ef8a5a242c97b878509ee04caa76c011040553ae257858ca9d307e42dd488f911e25f2a73c51f28e31ccc2b59470a6ab04649aa54e5896a1632a71c5370b15538690694dfa65e4e7aa6ec3df2129536e03a839f1e5553663b393c9273d535e7a68e9b01963ecaa6ac4a30af5534e1d9810d10c5534627f8586932f265c20554cf903a19c25ecd28b03e1))) (q (ReplayFast.packedGroup 6 0x8a4572892b84be1af45758af10d46227e74083891abd08a61a38ae2843f15c412f8ae30d7a2bac57886a31c6e0c3c6e340979a86154c2a88d0f0662087c1148ddb1bb236b4a8a830f012e227c0f68cdb125508a66a18d0f043e154c2a8833104ba143428782292a2a591444fc7c10ade0bd417c88051c5d08a66a187c104ba389c1148d97038a06f40e48e0d1aee39241488e530f8e396472686f51a1108a66a18d0f1b72389c10f85530f820974286850f045239440cd887110ee221444f8d9d1ca61f1c72c8e4d242234246c8963525b1484636186f50df639247228455242136766ce8d911aee0a4c14381d503a635046fc963701b60c4c150826a9b3b1434287829105160b4c96c42299c4e09742b8850d0a1e57cc92585fd1c9a06d43e38e530522572a10fcd9d0452087c6dc4d9d9bb608d46d64d0f9a1e1f042b78d9d2c960bd4aed564b9a86367412e85530a1a143cb22cd912c6b56ec1694d9d9a8609742a985511b3a364496c8175051257161979514ab6b077c0f08cb4a5b3376c70681c503ba077c6d04d9d9a1e350c3e0856f25b220141c38d9d2b893686b1b8d969b3b343c3e08d431a1209742a98551051e0a14149832f1262367470386f51b4254546ed81bd1aed4b6612e85530aa20c0c182879725b20a3c1428d9d065e24c296cd5c51d0b15bc0c04d0f9a8602ac12e96291b2257cc6878e2f2c6a37c2717c2f51cfe38bc5714e7f8aa6154496c4e2f95ca0cd471f4d438f8209742b78e2f06be57c4ada82f9056e2014b148d431b5237c40de8d829c0f35d46ec81bd1b29350e71795f106be56d43e0856f05f22014b14835d04e60c2c150820b1d0a360c1498e071cfe350c48282b3031157de6d48d83038639d2adace2f2be20d741af82730f8209742b795b52c2257dc14b829b2c5208244028d4d0f22077c6ae55f786be0d74139850f0a1a0b54af8818f03f21f0412e854f0a1615bc27e95f71b220a64105964519c2201438387030eae1d143aa844d2a2252c420581b12c8e5926b2481e303ae35eab24ccc703b23282b23c03f0109591612e835f06ba09ccb08850f0a1a0b546c181d903ae581aafbc18f0f821544286856f09fa067cb148295100a5124b1f87a0ab6b38bc1af835d04e657c46a895f7052e082467880c11ba938be717837b2b6a0e046a855b584ba56d40ef81dd038a38bc1c096071a8d590e16096369b4336843e38da6ac7f17e4a5856398ae21ba435e5607993a58b46ae55b59c5e0dfcb034d91ab6a58e46c88dd5037e075cb235639ab6a590c6b74e2f84ba38bcb1f9639048e56d46c896439ae607140ee8d672c5a32826c8c1bd03a2074c6c8962d196958e6b1f8e2f0f820974b1c96452c92590c6b7837d1a8959266ea837d1aa1590e12e81bf03ae591c1be8d470a1a0b0414b82990bb6327402d803f036e590c0405647ab6a362cb168caaac8b09747118d831d0a1f0428681bf03ae36a4160829719aa016c01f81b701021684b21c5ad0bf256dc0848760ac83016c0db5639ac820df46a88d4503b206fc0eb9638ac8356d46b78dd50c0a06fc0eb96371b1558fe717825d06ee0bd4b1ec3792c7735346a281bd03aa074cb1ccd472c6f06d40d985f900b6331ab1acd83037a074c6d48cd52c67016c0d94e2f8aa61544b148e2f05ea0a0c1998360ac6307146ca4e2f84ba38bc107962f9be2388c0ee81df038a335473a962d1b5138beb14825d0aa61544286850f1d0a0a2c199836105aa388c7178df106fa3592b14c25d041a0824b148da91d0a0a446f88e231c5f07740ef8cd500b606dc2fc8e749973376470581dd03be32e4717962d80b658ae2fc81b69d0b3a1471f56299c7e37c40e28e850522388aaf9d5f30426578caf28d9cabe715c4af9924b1b3b58a4b158d6703aa3672b15c1c9037a35eab14cd6f1bca070c6c549338aa254aa12ed61504ba15c467e80b9126533f667e8ab0ac4f359c1138d7eac4b1a943518b7aac472e043578bb8926724cc1c08d1484bb15442a99623065e09ccb008e27061658541b1825d066e226493695bd2b7635dab11cab12bfe572467e8d28ac4308dc11a8d32ac3f0de41bd8d6484eb143428782d304ea09dc406561da58e583266dccdb1bb20d946ea561b863e0d72687d61b1a17342c1158d0e9a17342c6ed561b9a6639441148deaac3358446ad5617a56a56f2b0ad6112bad584e1a5834715ed58462a995f702e9583e4028d82ac0b215c40f826cabef15bcafac1010301575e2a98172ab770a240ba54b1836e007c2dd4dcd83620b52696c34f1615344e02895f49a1f090411e8d212b76362a685c22d044e34a4add8d9699bb168c1034cd980b6226e2fe81b683530a9c0d4425d9136097466e8571018a336405c8d330d7a1bbc69b4d0180a206b2672c3e10c3933862a8856f100e20243a887de99bb226c1238ce50422097444d8cdd1a02342c64c95f31a0a17140cb88572536343c68995e519c1344e2b885ed035601340298cd7017b026c05e4d0f8ae2492c67082252961340644d824719ca086267ec57119f302bc55e4cf58602021a676c56f1ab632ec706814d0301336e1b383691c1533662b880d11a5924ce2b895f690ff19240f8487d8d9a209e2f5861c84bb226c1238cdd19ca086467a821119f2209c361951704ba21fc9368cd884bb15bc12e8d1306c6) (q (ReplayFast.packedGroup 6 0x75c6d04c9b9936087c2a9855104120cc41bd96189937142c10f825d0aa615446c88ddb06f656ec197450b843e09742a985510a16376464d835f1bb6389c1bd832f050657cc6f58d0b1a1d326e10f850b012e09742a8856f05f2326c40488050d861a243ef8de905220a4caf98d6f1a7e37ac2e589050c82330e430881d0cdd326e10f8df10a17025c12e85710aa2142c35e86e70dda1bc43ee8c9b06be57c415b82092bed326e2b78c9b05ee39fc0c08ca786f6356a64dc2db101e326c7248d97039e33b264dccdb15e9142e2858c9b1ca20dec66d8cf69937142c1338c9b0e0639bc12e835f2be20adc1048da3038635fa64dce810a17142cb088d64983315c45fdcc0b0d5e31aa285c57104ce02e4361809704ba1544285850d0ade1bf43818bfb031e0824b088c1906be0d7417c82b705ee07e440286030fbe1d6c3a485bb003e005c0408d471a8a070464e4c198aa658442b880b90aa2356c1bd832f050e1f7c57a82411a292fee2a985512be20cc41bd8e4d1b72392469485bf2426497c0cd4b6d8d4630621bdc2291a8609d61a88ae4843f15c410f827506f6097c1c1930e86f709d410f82f504ba154c2a88deb2be60a0c6f8837b2b8a376a407c5fd036909d610f82751a9a0e1c6f842758ae2097c1bb8383017234546af82411ab5087e10f8dd91c7e0e246aa421fab920d8c04b825d17f6087c6908d911baa09d46f58b6d1bca078c655805b0366203c6d6820d1bd2305e951892c96db087c13a8deb04ba3644ae48d2117f60d8c04b85f9036a06dc02d8cab101e02fcae3480f833621cc1de8339061e0c4c6ed82c11ba109d610f8dd517f6025c12e85710d7a57942fe8dad036a06dcae8805b1956078c6f2963912660e341608dd106262c6a10fcbfb031a572404b825d0ae2154c2a7825f0d7a330c653821f1c3a35fc0ce8275014639bc0f18ccd00b606cc0db80810b5e00a407c8120843f57245fd8ca704ba025c661825f101e17e40da95d104ea35ac64d8239043e2b8c6bb831316da35c213ac5f9036e007c00c800f036a15c435e818d0aa2153c0cf820f0c6a198497094b1242209d2407d5c917f6097404b8cc30ae2097c35e880f1a3a335c3248dc72c42361a407c25d012e0d8cae48bfb04be330c653880f041e305c12082391b720df46a54c178ae2154428684fd15e21a8c60c959f0fba305c1c486131ab9203e6b5880f1935329e12e8097198615c412f86bd06c6064c64d8d17194e34640ec81d71b8258dc11c95d1043e2b8c72483132c8637fa68ccdb3101f203c0cd4ca784ba15c412f86bd1a2e17e40da81b72ba2016c65381d71b6608e410f8ae31c1a0c4c5b68df4994f329c11c821f15c632ec1898b6d195d345e68b8e1c998715c412f86bd0412082c6618e1d1afe345e0ec81d71cde58b46664cc3998657b46a24cc38ae215bc6618e1919e219042e58035258a218440e8673084e10cc25e8e10998715c42b781d903ae330c02d81b70bf2341473680350c82172c9628861103a19cc2138433097a398a661c5710ade326466580350c82172c9628861103a19cc2138433097a330a64dcd251a2e07640eb8d2f2c5a326a5fdd5c904ba15c45fd825f0d7a346469982091abe362a699c25d0ae2097c35e8d19012e357c6994dc786c602440f88873077a0ce41878d879a2a0df46944d5f8ae22bc43518aea9a670d8c6998da31b8e362c1078e790c8a0b1443983bd0672357c187837d1ca134667228d191a66368c1188dc69a33346411f82331a39346668c82391b0d39161048d8b1c8a34641208d9706fe36a2722c23f1a4a06fc68b4d8b9b4638740df8d7e97f7572412e8d211baa362c0e68de517f608fc1188deb2bc636b25fdcdd504ba362c0e68de5012e15c42b78bfb1bd61af4b1c86eb1266378460c848d18452feeae48d211b16014c6ea825d1b220d8c04b85530be239140cd8dad041a05d46c58dd50aa214342878289052a374416a87df054a2fea722c87110e6219c1de81af06720a84153830b06c2376a5ecc64904662f6271bcd47038a354265cc50d0a1e5782495cdd9197258c4705489f80c206ca04bc89f012e09742a98551125638dc72295c91a3207140de8d251a2e0bd4141924b2b8a34a2925c28305ea154c2a8837b06c258a419952118aa21434a24872704f60d82722c89f012e4d6271bc57126ae572471b8d2f0bf206d40db82f500b634940ee8c9a9c6f077c0f08d2519360bd4b194e159c2a56d46634e2f99760784724422386ce088c5724e1583c2077470a4e279bb6154c2a88dad06620c3c6a1cb0b04530d34114492b812e15c405c892a99ef39fc687489f812e227c2b880b904be24aeb088d14913f025c1338571017234541c48d36812f350c04b889f125639641c48d5a925724ac6a1889f1c4e025c2a9855119ee0cc4571833515c924ae6a1889f1c4e025c12e8571125633dc6dc82392c16394267bc50b0a1a143c27e8209041635dc7268cf70b9600d472c92c519c21c1c37888610d863914728881d08663676320867092571f042b8856f04be1af4728823f0472365c6dc9289041635dc72687c71ca639641c288011c1a1e440ec8e48913f025c6a185711256090466d825f0d7a227a66dc34d06a20d4c5858e7f15f124ae04b8d4319b639fc4958d0f95ca34261a58ae0925715c44954cdb8ae2) (ReplayFast.packedGroup 6 0xbd41e24199830606621d4c0370751371e28d85632801370629784e29b7305ecadc4db38a7655926d6c7b3068e508a6d4c6a328ea1f9a6d3c47708ea0f3caa24da38aea12746d0c90112761b7a3c9c4c90f25365e2b0846d813a11b24a9c41912a5365614f82970e421d826c8c3971b17043c2714d878832566a6bfc7b32b1535f619a95209af74bac1b2836720a935de3fb955e9aeb1fc46b9c7510fc135c63fd83929adf14cc9744d6b82022f8a6b3d2430f99110624084409abf14bc9744d439a863b540e781db217535761cb8d289aab15c46994d51820205da6a6d1df229e1b248f04d4b8eca54da6a3c6b908f135162af87dc9a873d0c88081c121b93506ab78a2e9a33158ca6642a99dba346415490b903a63b9269fc07327a10c8e19185609a73561c1094d338736132c697c1670f721582696c4a9072e0e6ca634d298a6a5602692c6890fc1347600b801f0101346676e8eff218a07048744d17872e0e64a614d158a820222687c54109960e643b9811f0a2d342e10586969a0b083c3f04cf785da553a678c49b27f129ee2568a7a99af137c1dd47458a4a4faa287d2bd273d142e29694df272d0cee04b8aaf0a1e335c285961506760e1c3a2450f99ae142c28747459a8a1d146a6450f9b0633540e98df08a17585467882f519ae143c1c3850b1be133c666b8d9099c32e9c5d187331751335e66b8ce119e2335c72c4cf199ae58541c48d5b19c3025c564809719c239fcad94ced85120cba670cac906a62b2a66bc09719ae0df41304cdb815e2d3a66bcd651256025c1bf8ace999b06440c78332993b19842dd4911830a24423a2c1d31939143e2878d4c850f1d141434ccb86e621ec3f44205831e08142d98028998f19240f74cbb8bf206d265cc35f065d32be0ea8aae994f17e415b81b4925724acaeb4ca18bb2326e0208820993309cc1af4c19868e2c3a495c3632c211d163a28cc703a635ea3a2c1d50e89143e6a281bd03aa351c0d88d5c8a17360c0de81d51b5206c473a44fd88321ea4ac5433b867613f46b781d7195513f60ee81d119410cee6ea8d7303a632d218ec899110a09b2143cd6f1956076c6f242778fb6579c3ef425dac26088e696961315f1087e96592c4836317e402d81ba81b319140f8409784ba087c12580d9063a0d7c12e8097043e088c143827703610c7612e8097043e088c06c8287048e154c2a892d92a2a2bd41978331051608343ef428784ee154c2a884fd05060a4414792ef050e0cbca8a8d971ca635046fc81c703921c6406d8cbb1c925644720803b09aa173419d4277836a06cc2fc805b1c2a0a0c13b8287ac3e0d7a13bc5530aa20cbca8a8e2e81b3088c10f824704ba154c06c828702ea0bd4286850f04ed0ace02d8080850f097410f80d905ea0a1c6a881df03ba581a143c25d043e036417a8cb9036338dc12381b084ef0a2416981b1870258ba06cc21f048e097406c81b105ee24ac1b58cd68363097410f80d9048e15bc159892b06d606046a840d981b20bdc15940d9850e0a84111819f033a062c10f8247012e0974495827706ba57c4b0d830b03ee07e4af283391132221406c81b129621c54908826d0e92306470140d9836e16bc2fc802901b209ac6fa81df1bfd09de286850f1cfe0b4c1bd82771c1a077c0ee8e4919760c74b1f42b3850e088c2a9855105060adc1978e85194d0a1e15982f905ee0a1a159c50d0a1e0b5c16a961b2be10a1e11185510a1a15bc287828305220b6474295f1041a1f7c4028d648447087c123825d0ade364411182f505ee0a1c0de95ee850f097410f82471b22088c17b82f5056615bc0c08d468447097410f82470566381c6c88097044606f4285835f1b2e0d9c143450b843e09741598223037a091c7038d91012e0d8c28582878aa615446cb951506160cbc19c8287050a22646d38d3924da173c01c92c48447097410f82b3048e381caf98d91012e154c2a896271ace088c2858d772a2a2bd419782870fb60e1cb1d4223844648ba285c2472c7a3642159c2b3036a06cc2fc805b0a1635ec3a2c1e11941142e0ea81d32c6d0ace1238d9105ea0adc73f837b1aee07540e98cda843f025c286850f043e142c6668c9b2be2586c16a95e50566375470e8209041635cc70c8cf10b96190401a92c510c220743378e230d863382159c21f193657c4666850f0a1a142cb0d82d52bca063c1ae81f903ee0c2c04b8553056606740cf8209041a37446f58de90e8a52c4aec92108e8b0a842d785f9036200a46f280d9125a09ac442892485670acc10f8c9b2be23334287850d0a16586c16a95e5031e0d740fc81f706160a8404b825d1b220a5c14c8d711afe082c6be8745193216bc2fc81b12c9235ec01f892d0052248406c881f04d532660db94b100b61754b2447458ade1d243a2960e85673334287850d0a16087c64d95f12c360b540c7835d03f207dc18582a104ba064c0ec81d71b220a5c14c820b056659246658caf193217e42ea85cb006a52c496287152c090ace02d803f036e16bc2fc80291cda34146ff80d90b9600d413582b32589326e666850b043e0974286850f1cfe326c16b837b1c1a35dc0ec81d719b73924b168cba999b142c10f825d06be326c6668cf719da336c5724cf79c1635d40df81d903ae58dc6ca4ced86ca335eb088d50999b38346bb81bf03b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1582b40c56b25b559fe96793daacfb129c2c4567b8a761622b3cc49f2b1959de345844caceb159ca79c52529e5513e277944ea6cf124c9b3567385d659c612a8372a7df11fc9f7566f9a5242ec081804302a559b636f883d128159ae1cf9668a6cf15a41cf861126cd594e20c9652a6d305ec99948e3a6d2238ab34c51f0ad2135ab33c10302e959967c68f03017e3fd299fc101267d4f663bb93d8acc7093c12a8b7eacc31e949784e8390163a0ab2fc96b02b159762ee83b4a6cf14a49b3565b820625a608f82f702b109164b48244acb314dc2558586a6cf135c46f8623248a255c9b347818c261e02461c8c30f054bae12d92eaacaf0cc4212c65f084910fe241843ea6b3093c9ac5655873a45bab29c48308b559460b396449bb718446ed564f8a5e4bbab26c4f324cd4ade1cc92b6ac971fcca954fbda03e404c2c28fbcac9307dc10a5645821e05d2b21c2652465265e25583c70a6e265c965563f855e494e452837299ef1a2490c4c1fa4a60572441c76705c21e0a157c2ed12164bdc4458ddb241a33dc42782af05621c6406d8882977b2ef460f825716fd2ef612482511779220e138888312211d7e087875e9b2b0a7c2ed8d94ac7b1ccc3e74c9986663264198563b8aba05d2728c1811ca11d7e3af92eeac73184424986dcac6f1afcaf6963582ca1582b18c729250158be2af8174ac5316540dd55c98b425722b13c5a70b5e18ca86ec1650ab2047c7a190dd12ca03da6a3c5af073216cc1cd8d469bff01dc24a86171bfd056eb20815aac4355341b0561f88f21bbc239561b84161a62b0cc0570165584e95c87e8a9030124a40561180ea3b12b07c0871d89582e0be87f7072552ee0b387b92a9a0e1c1bc94bb25e1581e2d185ab0c6955deabb82988b4b168c2d287beaa1f1d94a1186132a1d581608793e8abb71844aed55f7836606d40328594a7e7043c29792ef27e63702af9c1b700ca0b4aaf8c10f02ed57be1fe896b0771463e364918eabdb028410355e78316063c108427d832209f440655e5a572508aaf1c61123c55786280850305a9576e1298844abaf01cc3098e02a6a357442ee85610f7a1a4a8cac51f26a146363618800a25b44b48ca86cf231957462ee86530d25572e32a8692ab9316ac34955c78caa081aae2c7ff2b77097c1c94beb86aa4c541398beaab731f1c8f755b58a02140c16955b180ae0202854c6692151567e2d185b10ec1566e1779072ab17083c34c5587ab025522a0ec29128015016a0289672839466689891990d9a464aac0c5a50b621a4aa96c6af015e54b2abad57505de2afaabac12f2ae701cc55f556f88fe556aab6c8dd11d555960fb8330aa9f4a045995401a5025002aa4c5db0ec109a617387671216222c90682af0e5209a414d5545a5ee382aa92c3cf08f154861778ac0a9632c6c3b294b0a9ef097c1c654df86a25332a63c67b0b7504860b18120a9872c6ca58c9e915e952363d98499299951d63d494cca72f4e5c593543183024cc29cbd3eb272d50b629f9308a44b1774a884e8580b60212214d2430c4615b428f873309ae10a4742449189220e7c9128576a72f2944a169397160922de3b288b6a72f2d649cb82f50a5a15b4213857911fe242c97b8ac305de14b4705807309ee04bc3c180e90e521ccc9f48b52a85b2d6452893970ada0464173852d0ef615e45f988ff16a6242c6ed92ed0a6218f2a0cc47508f20f1c2605405a5724ff29f4d3e925dd10a621487cca7d314c49f45397a72e2d82a00c71709d14e5e9f59396a7f3062c14b53eb820256829cbcb590aca2944296857911f623fc95c92f727d62c5c3b29396a7d74faca608b04a7d7059c08c82e727c7553c9e8c0e902e90ec629883b0a72f27a4578538b8cc61ca43ef5385a21652329b1d10b076d4d661a693b127f94d5e12887650d4a0d3466548d789361a9c98788d719e14c3e353952ca5d715b419a8d7d25cb4d8c1b852d9801e004405952cb8a6e12ac92e52a3a0ea16148cd525fa0de16148c2524b84aa2aba91dd38b0f0948ce9199160a3bf477c82a515584ae2aba88bd11720d9418e8b290630b0a4552919d05f0b0a4542917c347276236b2908d05723c344f42c29134a3bf44a42c29130a2df14bc6c55117a2fa16148c142d185a21f32885c10b02ed44060b28172a1d343a488b916f06264672874d0e922220c3488550e986320c3c8b450dd8732132c28b50bb9a5214d49f992e484f3140c9f140e784f2046c0734069823a01a285cc1650846028a7a1c191031a0b5276ec413081a3b562eb8b709d0b13142b488e691c354b446b86dc8f0f1d9447047818f0213b43c34e79892618446ff4e6f8fd2398e992952c93570a7c14b87210501269e4d389ab005139664ea89d90051394e08e807d02a939261a383351c9139460b38e4d821e05c2724c7650ad21ccc7774e458a6e12ac2c44e418cd22b6a71bc56d073e4d82717c7291c4f14bc711c10f25dd38662b494f69c2b0634a584e11831a58fa706c7652a91382e29693849c0f14b4a164e038a5a50c26ffc51d2465342e32a8d0a9bf300fcab64df583b256c26f5c76d247537a62e2957495572a9c555499b8606266a6f2c51b2809376e296939691ef14b4a0c44c7898e23da38ec4c70e39335e2f08cd69bb31ea494f4dd58be655ca6e8c52d2a4907fe04d81fe878b) (q (ReplayFast.packedGroup 6 0x14ec2c743f38e0a0fcc31d4d599ab6356428b504daf1641d4186831920995e3608f853f27b15e2e1868313209d5e2632281f2886b10d40dd80650a2d5e1e93792c4aee7100cbb9561dac3a47eabc2c0c31eb95e0e8328fbf01823da2bc0c01900220202bbfc6c91b395df63638d9c880b1e64202863aaeb70a94bad577b837e47eabbcc86910ee5dde0d5800503e15dd68e5908d0b0a474abb9c5d70c715dc629b8586a64714ac991560f80ea583aa75c7ff29d55dbe47d92b927ed3aee21384d1073e4d8c75d54a98fe653aa424c10b02e9055e4248e1882a7055ca548152aedb036c077576b8382074c87557698a7a14e42605767884211e2bb2c25504b2301abb1c6cd0da647dabb0c4392b550266ae48098aebf2b1c561975d8cd22aeaa78c52529e101a6afb8068aad355a4069575ba536207c680859b04dd5d669738a6eaeaf5d5c8ae86cb22ad5d5e36786cd23c55d5620d84a92ced5d4e2df85ed07c21b4430e5751829a0202ba7c09b040d5d36246971cae9701dc24a80f0825714ac27a812b07d125ae298896aae93096c924572782f20c1c1c797492e6a5c9c1b05749860e05e41c9838f0df24e74b105747ae825d1695e8dacae8713dc4b857418a4a15f222ec8cf257211729a9c52d05da1e0a17dc17905f64d4ab75c7710ede16ec5b396eaac9b4ae446786af2c9a1f8ab9fc5390b0d5cf632a865106615cee2388475079e02cab9cc5410f3d5cde0ea95a6844b014c11281aa87a316541e842b18eda0ac2b9ac7b90fb95cce49a893f119e4b9c2bd857d0a8a13ac22c56bd869a509aa22c49f2d794b7e1a492de88bb117c22e84f32889332e357834d049e332a157c8fb257236b448388ab111223fc176876502320d2c15887e906e6089c157573182fa162ab97c2b703655cb601685bf08725cae1ef83a4ae530c7c35f4c55a94237aa629cc5518a612846375727860e150408f832d17c61dcc9ce947b051a58b416a57258d464182b91c30b06c15b66b6c829aa66f1ccc99b54f78fea53daaf9c2cf0b5a1dd4af95721823e1dcc17f8f42ae3f09545b4571d8ace15eab8dc01d004602ca987c481261d11b62ae846caa03146ca8056c98a365b22ae8c4452ba1386628e8e189ca714fc72955ed8cbe57b2976c2e725d94c0e2959302a90f123ca4352a58a524a92985c5292615515e1e9945690b70b9c42d52238a3a488a4a3c187128d35f62b68d7cae3318a43cd5717883a1982b8ac2590c2a03541f480ab28df0efc279946f08f15c4e0438f40addf1a44226467988361ee466686788d0f17f42c946798d0e12a4b7786790fbe1784b5d5711813649aab87c10326dd5c3608094c8ad175a2c483570b8d16113ab84c68b096611324b8c97111415c1e30a8da2ae0b01dc30a8f44ae0723ec2bd570187360e5c227427d84fe09f2b7fc7a90fa15bf67aa80cb1fd95bee16e83729b531fa42798da8adf34b9c9ed56f7879a11ca4a1c2e31285549620d9524992b159c2b18c94ade301ccb7856f5894652e2b79c53325dd5286a50897aade30b8c09b56ef8f7a1accb4156ed803e00941cc80b308e55bae315879cadd3149c9ed56838ae2106c25496832669593623f964cac271a94b09538bacd24e2c21e47798bf61de2b70c62d2dc15b9e05f8f30adcb140c16c56e384960352b70c6270b755b7e08e8158a9df0bb4a7756dd883e028ab6dc691042d25ce2658972a6bb128c9ae897aadb34e1c14b4c55893e128c62a56d78c221b62b6ad6c302e94fe60c893f8ada7106c23a56d18d221f7ab67c4a30af95b36228844d09be51cab65c75d2d8922d642188b4ad93158c26b558d883612a4226535da5ce15f290bc4b30e191a0e2b8935c8cf315c420d84a92b2a485c341867926254c7e24f8075263d53be29286112b1a127447f94ef25495b1e8d787c723cd5b1634893ab02e95b0e2ae844e916318741d288b1122d225e44b8864aac30bbcab0412181f60482b02c2f52c09503603a940ca84b106c25296bf089a1a74a1256c18d1e08642f2844ea7c34f840ba56bf88361294a5356bd80ea0352b5dc5712b2a4c4ab5cc55b089a12cc2af855b2d4e05d2989c5bb082a4c4ab5bd63b08954c86087962f26412e3617782e7171943fe79c90db038243fa99dc6111b45211699d84da849b093442256b5879a145ab59d5030c695ac63d993a2ad5f181436c56ad8c264e62b55c5dd16e15aa60b38cccad4f113c66bc04719ad563624e857c924f0cf41de8926a8fb0f04ac688fb119e51f2b52d4ab11514e8e3b293a281cf03e407341698a4a05a2b51c7630a2d05a645088a925724b9c0b456a18322063416c569faaf61b72b27c75d2c9d5a760ce8210ad37071c689436986ca0da482b56999af641d2b4bc191031e0caa923c3e3248e4c5ab4ac3c108fa0f92b49c5dd0bb64ba2757d3fd1d5e46529f0c55d27c248a2b48c55d02e519d60318674a98b1d2ca2454938e06202aa47c51f29894d9e39993669c6f14a471b53b98a52523a612c51f0e664ee20b4d50d2845039e0b480e69783524c22542579bd24b1c9f242498492094412b8b84849330941248bc0ad1f23cc4a4568d8ad61ccc96d54ef81d253bab45c8ab06e15a2625a8588ad0f07dc19953af8ba24b124b5c3b312d64ebc025549788fa525ab42c52527b546562b5919486eb09541ba56838a0a) (ReplayFast.packedGroup 6 0x96c45dc2e702321d9c1a58e41245e58fa40ccadf02222064565853b274a36cc5678bdb07a62d9456e8adb270214a4170834b2e91206656f8111147a2f6c1e98b650a5601d456e8acb023223dc701876710324e043f994a91ac222ec56a547787a6583aa33c413081e0ebc95b535785da096c91748cd8e925fa2088c11111994d261cf914c919b4d3451e411195922b7c088834d119a14b43b282ed1c822b6c3f9824f245e230ca418acc919b2b7cbcb8adc82232b7c0938acf0fee044417a8055119a2f6c5b28add00ea049c557808705de3c7a999c585227d41861a695129c830bb49ab4da9849e0d34bf8450f8a1e48225f3c77504fe0b4a5f2c53b0ffe5cc2273c6db0f5e1ec42734be1a572233c351848f1b512f6e5f28ad120c24ccc722958f208236e49df8bdb15b62b3c7228e4115aa2b7c12d97ac97b72b3c5f08be717b541869df90611b6639145698ad528ee2b7a94bc4810cd21ea4b7f86a32f56259a830d58f15b539065668b6515ba2b3c29d858908f639146d6897912762b5435193bd155d2f965f28ad09acf0cd49a44be98f520cd41a3943897cb2f9451e4be784b641825f2cbe50a6e359ca718e450b122fa45b28acf252e39045f35297959e096ca3350619592577c132983120c12fa636193bf0d3214dc2c4847b1c8a538c567825b15a64a5c567825b0b122fa4a33c6c32bbe0994b925439a68a1f9a94bc6692c85390617697cc97cb359ca3385370b1211ec7228be5159e2b241329297015e093cc044d67919a2b42220d44d08321a8c22097ad12f20304a1c48cd8a6e4c649df8adf15a61ff4a33856d1c8a2b7456d8e4115aa2334a2687a915ae25d43998d66a8ef51dcbd64beb85ea2faac18c453252d60be0398ef4a60314ac980538195b62b743088ad090832b6c9c08ad087a321041e8582d88121302c12c56b304960ae08f828d05a9056e08f815ab0531dc431287a2b04f609c89490f1037a4332c13d8272186071485b5827837e074487349438232250a9c6cef51dbe06f4765459b86aa0e3a018c0310b35117e03a83c1015e122406a938d08bd609628e84dab04742d4770582182024fe29d3c079274d607e02383b6b03b149cb78c1192de14dd6acb874f21624dd2c0dc4ad294d60662ea87610b5a18e279ac39f010e3cd2c0bc39f1e6952e624c94b8a44715a491148bb878222eac0ac64f0dce1a5ac09d73b0171604623986c0b01f17ac30e8915253608cc488580d92121ac2c05c707101560267d990612fb6416a15ac03b05695d6e06d975a916b135445a5807808652cac02c5110f35600e14a8176b00342943be9072916b22d407a57ff87a6020ab7dc2552df55ff63449734a5474a8c8cf52ed82324bb28eacf3d07be4752bfdd0bb076d41060bd967aa05f410481781c11d655fe6176922eaa571fd4a9557f7820614d40ac57f58782122422f54038d5e500abf9c7b30fcd5fc60b48372afdf158cbcc567f866a59fc1b854f58a3e1ccc3b294f49b13374c6e782a51b115fb66eb87c71bd95fae3b296bcafd31ed4a2452698e6649a29bdd37b025d5bce3ab96f2a8531fdc2c6412ba85203a409781310efa04aabf3d20f1ae55f962a0830502b15f8e1d1843cafc31d5c9965569aa0618da2bdd5690af55f7e485948ea4a74bdc929437585d20dd2beec5d70f354f1629e93c4af47159423f97a28fd70d4435787b30fd5522e348948aafb7119c35e57d9ad22113abbbc5d92d655cae0c8818d059d166e2e1972a84df002400282a504de16662cd81ac858b17c432482332eed02ee94d928b0176166416257d7afae42dc0e790feafaf064c0ed90feafab1d943f457d38eca53c2be8c5d30d255f3e8de9113046643e299cc56b0e664ce29d4d3a90af1593e944838aab6756cc56441118eba1fdcb2794411abe1f843ed81110bba111c3db83b926521a5a9dec61327791e1e2478786af9b4d5c56457cb803a008c05b57c981520f740f857c7a9ce5f160748176af8705ec6a843e3887a1b141f157c184a62b927aecf5d017e3aca93cd27901515efe08e8962af7b1ccc58957bb823e0d5a94bc6a50d5e2f92905c7f91b710ffe2fa950307fe0eec299863aa36718dc31a8773252d46b68d6920b23521b148d551ada35a46cc36891b6af73460c86a81bf21f156e6adc91f4af6f01cc0438eb4af6b1be413150b583ae072c85a57b3a96e0e92ab2c02925325592911c495073e488a0a8c1510282145a963c1492f6534060178d01258e47eabd9c03f2b615ec62e595a6af5f089c358546d8d5e02bca3687e2af5b1a8c24787a919e224d4bd5c8cf2572499cbd4c4f30fc55e9e293931caf4b07dc01456f9adf225b2a8fc7ff2a3d53963ff94e48e431c84af952d58f524b52bd1c6af08325624ace57a18d121fb46b954178a4a505ab47d6a506e152ae27694aa8e775a3c39d579f8fde4e0aa89c2512a254aa63b992a8af3b019c0db579b899a145a3ecc2f90fb15e66292931b1b595e5e29c87ef01115e563ed879d0f3e17d49d65227823a01f4913413382320b9c099528f85be4a3abc9c87b273d5e463b282ed25255ac629c93caad331d542e9879cac8f0d44b5848f1872a23c26bdd6991af60da4836495192a20b1296bc05b081218ec043964725ae047c0d84c9d899613342aa855719395e3e2eb83ba9ab710bc1ed83a48b1f))) (q (ReplayFast.packedGroup 6 0x27964c283970b5e169c4f2817d131e53944db89c1137601d44ca86390c2e3cd2481c33b090a240c4c789bf0b6616dc2d785a7139227044f989d90ec21ccc72c89b72c4e184435b86a323e139660be93bf215127ce4e4833b090a240c0be89bf002e009400f8db30fee2614a7189b72c4e184405a808300ea3aa44efc0af1345240e4df89c51392122c4ca898d130a5d0417786130a4a240a4c6c48b072e34a44e08a6f120224ec35193bc890b39644ef898d090a26d44f985371d12272412d922f05da4c244c250a9937627242d985b70b4e263c4ec87610d26270439990a89d1327cc4ef898d136a05ec4e49357130927ce4f989c49cb3005c0138025003e269c4ef89c9136a2634170936d137d361e12d837299970b841b949df93be27ce4da898d137e1234ba349df931a26d44ef848513ca264417689bf0eca332c4f949df931a12144da958f13be0bac12a922e93cb0e5c00b8399003e14dc25b8e88931b0cec4e844e9821e0e5c3ae84e887c7122c53788ff118223f446485630a460f0420c839f07c651f2242c48513920cec4e889b5137e26dc6d686a312ee25e446088d512762632242c9b5090a26dc19d89e50fe6263c4fb89d1002e009c012801f1cb226ec72489c093ef261c4ce49e5872e005c1cd801f1b72020c4f284b5089527964f28db9130927964dd839700ea3cdc1cf916f138112164da833b137e121450c8a150a4a36b44bd92e72ade28344c389e4890b271424289bf136a0cec291956f11f6233c6c391ff015e27da8ffc5232e8a55ba4f6d2b91b5912164df89c5090a26d419d89ed2e8e28824f6c9c5136a261c4df848506765d1c4f651d5821e13a2744c081081934762988d909a331ccc5004be98f661d9435787e2931f14bc6c8498d891e14a430883c11d11261e1cb839b2e1524ae05796e286770cec495898713b226ec4ce84578d2235d219dc987137624ac5f4833b137e34642b385b7061616cc3e087bf091a1ecc00b8027004a007c4c291ff1a1e23ec4d392b908ae0bf44e493f71345115e4df848d130a47fc47f88c111f6007c01280b5072e005c1cd84cb010626dc03a93b7131a1fec7a0845719aa158222bc15f08ae1b94b61498d936e26fc1cb85b30b5e1adc4e484bf0d464752495c92b1369261e68c89bf091a159419d892b130e26348ff88fb0f6659344f849879a3226fc2b284191afe27241818427137e34642468be90676005c00f87fb1a3a1e74040863109725d244c3898f00ee3d02ba4c48d1e8201d44db4d1d8676346439487571a3a5d22248c51b0921347619d8d1cae9315944c289c1136e149c24854a1937e16cc2d786c30d461adc25e91e8a8f741d4bc590689a332fa44e2433ba7d60cec5f4892b137e0e5c501848d0f661db41a78d291402146c68c4d0fa9424e7a19dc92b136a005c0138025003e0cec4d383070b6616dc2d785a7023e1dcc70a82d686770c1c2a085af003e5d241c097e9023e343c3b9947b036e0b54145833aafd3005c0138025003e269aba4c017004e009400f89a7060e16bc00f811f1a1e1dcc5f181b705aa0a2419d520b872e005c0138025003e2704acb8e5882b71fec18385410ee62f8c0ad982b28f5115e6688eab08ae3d225f4c92b0ffa26d2495c9bf125627145f489852416272400f8025002e009c2b78d0f134e0d0c1b1830b0b6616bc820847b0d6e0d6c3519774925726fcba4892b072e2764acb89c1241223ec95c97e913920d1cb9257e9802e009c012801f0fda4e7c68a89a69257005c0138025003e5d3447d92b9273e24ac4d3574997d2261268ec397073214f43188d1d082153769229694a52f12dc68b4be9937e53745f487ad068e2714293974927b52fa6a6e89bf066a049c00b801f17d215b494b89c90ff2265404080731e512fa6a6e89bf13762fa4be6c5390ff24c125f4c9c90d46096c5f454dd93b20d1c3d989bf072e565c4e094dd138a4824ba4c8fb257256744d154dd802e009c012801f2f2e269c16f936d13925e8408850a5a9ba4292b92c7b30d461f9ab58c0bf1e5111261cb839b089125ce2b7816712e5590e1cf8f36ac7f0bb43b2948e925724ac687560f8ade34ca934c52524d1577e3ff838eab470d4ca9955638fae1a4aaaec5570aa2145a9dbc523276d49be32085cb0cde49bcad754c78d0a531aa89c773101152a61048c9aa92f1914ad154878182401aa41c4170d3a5062929c7f124a54d0e9a192bd24053a26a43938e94e7030474444e1b03e05ba22dc3c1073e1064b4a84e108b513e61e084f92d29295e5398a5700ea2dda539c07300ee29caa2cc7b328464af4aae54398682505a9bad375072e565a9d2d3db09da4fea9bac53326e94e061a09532a55706142f88912a193062c0c890c9031643541899562a4a70c0c1c94e078d465eaa128c251287135864bc88d5292d210608c8840908f1fcc25a92aa908301d429582df1033494c09b41119032044456f8acb108205f4567817b147a01d408c852b05be04dc97b88a5108e2b6c12d834b06e5211e0bd8a3d00ea0b7c2958119026e211c95c899d13321fcc6b096b115b93586703872925e24e7c566484190322b7c4208ad11ac22b74a0384ab02fa2b543f786c3159e096c56480b904ca51629b6c25b06962f849b64d6190323584701c17b1479358640c811115be05f45658841159e) (q (ReplayFast.packedGroup 6 0x5036139940c9b2f529c92e84232c3131d624d84a318e9051e1be80b906ba0d7c6cb81470302161c27f85010a0609cc16a926b013a56fc23851dba89a3e8c8eb843323b5051e1be835f06ba09cc0a353758ae214142358560828f0df41af8d97028e047c0809374a89b51348f384311f55513621784391f4d4dd696c815926ea58620a3c11f25b214040a382d526ea49aa6cbc37d06ba365c0c081452991507604d80b2a81b059c3dc9735259a0cca6cbc37d04ce0df42c384ff09f60d740b382db02ae02e42b8824706820984baa940d0d3a365c3d39248a727242c97b9392a8271254799540d8e1211c4966938ca4930dcc43d87e696d74ec4bea415781720df49c586f90e0a1c0c9e68b6b13ce18141238341271e5104b2c817b2e7e0d741af858702ce1404281851904e60b5416d817501d2055c591924916a9055ea06815724922cdc471c8e31c31055e6ff8ba718ae2a4c03b81569bff3abc62c8dff17515036a068c611d5e318aa06d24916854edeb868180a71f0df40c0970d06b931b662c839f18d92daeb9a835c8037006c5b5538d8ab632624a7c6b90b26253a9c5c37d04cd4dd600c8023004a4a0a680c5f11a014db61e994b2864f19241198326a6c31dcc1af43279a260c9c0f84323864a0c8a9aac3b5295a5f72992c5670a4a5424a1a531fa57a50d2984c33b25f712bca0452e38e6659aa96ac6111d7d351e6a38d55804a007c05949f59aaa0cea4f8c9f5140a094c4f849f584b6093c4fa52a5a9f64b1294bc6f32a5d03ce01980f2a4cf14ac98f48d784a6235a82ec56b20b93b9601e8ee4826714b4099521581365862905c7ed26e947fe0be95c4a1e71594a5c4d5b8b92356a248c56509212f3e0128bce856b173415a502f873640ba6a3cd47067511b62aa846c884b028421250e38ad24e2a86ec529281909a608c8268901b5cac40650b38aa64372850c65b2c6d34b624e92a48cf334b433c48458a3e211282fc52725f5235e05788d691c31204470505d8a3e4d82821c42728ad2f3e0118bce928f19144a3502fadda0cea816c10f2d95409e087941c9eeb4c94bfa4ee58ba252d40cc4e81892a12843384e1d8b9647ea699d0cf039e42ca5f2d02f1a662f948164d33838e07149c64be9a04e45925f2c1d12085284e5098be5242a077c0ee8ee497cb284c76f90e303c243ca509ca1317ca071c0e48f1697cb284c77a81cf2255284e0e281cd03963bfa4efd0990872424a4e4c5cb2b5d26feac189bf0d921b3485049bfa0be1b1482e49bb9eea3e2c11f8f4e934f2d445ae873316b526565958b230e662ca20f7c2210c920c4c0f7498d869a4b524b9cbe5146524ce8f191e70d8a47a2481c7b92c951ade29b97308a871ccc706448ba5d20a5427143e39206284a19dc48b07c625cc4e28525067626c44df86b713b2159c246857711f64ae42a194348d6f1adc3fa8be88d6f34cc499899c891726344df8973138a272424585b307c6149419d89b10b5e1adc3518e811a6627642b39509289926364df897307c6269c4e489c5131a26524d3c33b136226fc4b989c907c61dec9aa880910021a8ca608d33130a005c0138025003e269c17394bb1c3925ce19d89b112e6583c4ec4973931e0f8c4dd89b5067626c44df89c10e66147c3e085b70ef6169c3b089730f4e277c2a1954693bf005c0138025003e0b8417689a7267e26124ddc56f067626c41f1898f02fa34cc4e0933113b2147c0748eaf0eca236c1a0947113920b6caef43e393a20f8c3fe833b13620f8c2b789bf13a216cc8ff85af0d6e34cc4ec89c9136a1a8c1cb839b004a007c05a825b2f5a26ecaa6844b0b0a277c80f51ffa52e26dcbe689bb0ff20e5c00b801f1b72261404180751e6e0e7cb2889c087c70f8c4e2516f85be4db2854c45d2e053b2623f856509da13cc2bb947f24cd12160ef81d91d910f8e24289d1137e0f8c4ec87a9091a26ec27e85438d5e268a27ec56508325624bd587e311f613b42bb43e387c6007c01280b5067626fc4ef89b10fda34dc69943e3937e12342b98397073212f427e90a90f8226ec4e489b52416096c1f18a6f136e2404351853d081624ec2a150a989fa169c2d986930ae612f44df848d215245bc40393d5139113f64df91ff1376272427e89d8a3ff1fc42b989bf091a52844e451f18b86504a8b7c807294228da854ca1f100e528279ec53d0821345e127834925c513f62b284fc890b274479e8485137e345c4e486a302f226fc24689c92e660e5c1cd89b504b61b6c331844e9a2f345c4db8523091a277c4d186af2fea233c47d8a6f27b6482a242c9bf1346277c00f8025016a121279ec98513a242a48b7954d002e007c0418025016a26fc2468573030226dc03a8f3d0ff6277c7554f3d937e16cc2d786b7097e27243518f3ca2df149c4df848d1a2e2724b6786a311f6277c22e50a9867626c268bc4b31a2d3cd616d879c9d1318549c74e5991f64ae46ec4be9ac2a34ca242c5b30b5e1b04a91433b867612144e84be58e66289a4f0c76513c127ce3d9834f869e53324f0c5250f66537a4edc9db0c22185c4f049db942e184c4ed49e594521ccc51b49038e66286a242c485137e240c4f28be5138a12341cb8d2913822f944e285630a3e1ecc3b294cd06a2268a4f2c903090a0cec4df89850a5a27944e2848d0afa23ec95c8be91345) (ReplayFast.packedGroup 6 0x17140e185ed0c3906b60d68dd11a7506b602784c92b2236ec2e8803d000e36c40a4808707a610249628dbd10be4b241d2843119c501ee1e98086809f329403d8dbd009e031c68d404f994a013c1788dab13ce36140e081ad005e0654430881d10be4b2403d8dbd0aae155426684cb0992141413386f90dda370c6e284710cc2172c6ad977d2f965b846dd8427240906b61788bb91b5501ee1788dab000e36c45d7804f05e236ac3828266809f32940d881931b7e013c1f08dbd1cb6085a027cdbf194a00bc0ed819510c223e42e282f11b5606b40038db100f636f40278dc50bd6187430f86c30ef6372c1c2880880f732940668ce2809f36fc652802f03b6065442f882b05e236ac0d680071b6223d468d804f00f635240938383030123d61788dab0de606b40d881930a0a13ec233952f097e10442238216835b23d46528dab1bfe06b2672c2272d3523d665280071b6223d467282669bff37fc6e54e5b89920f4c1ef8dbb088e5972672c4fb07060e142c548f5805e1b0c47a8dc30b96396c6df81db032a218447c8dcb0de21c1c6e28dbd0bd6339272dc4fb0e061c142c34a6d8be629b26ffc5851a9132be2eb840c836332bc13081b09b2f1e5ca494caf83622ee60038baf1b6123d627d86fd11e92ebe1c18d4896f715640ba41b19b5606c46578dbe836306c46c281bd155d06c66da80071b622abc0e98ca503620adc6db836705ea2b3a536c4cd0996174ca3c4007800e36ac0e8819304222aba003cd97000e37146e586f104cd09be3618266800f1a746da85590aae13342678d9704de36dc1988365175e0a046e582a1000e37fc5dc8dbf03b22dd2003c0071b0a1554282847908e2279c3838dbf0b8a07640cb885d11260bcc3bd8d490b0a2022137c69d0aaa14141378d971b96001c6c282db032637fc6df85eb17722dec3518a6d00b658cc1608297180f37e46a44a6d83b2171416d81930992142427d8ca5005e4fb443088f90c3618743be83d307c20f7c6e48dbd1b761c1ca568cd714da301a5bdcdbf03b22dea5dccdff1b7e17ac35786ab0d4a2ee2536c44702b20bb410b8a6c977307642e28bb90e0e1bf46de8dc3032e218440e88f91d0218726ffc0071b0a17e43819641194a075cb12962284df09bc23c4d979b2e35225d7cdb706ca0b6c28385091b5e0b4c18682a3184d21964f380bf1a3516466d582f199c6032c652405187be2eba003c007099201442e885c51b7636fcac8886519c509be0a38d48835b03446de405180a2338a02ac6ed04cd014602885911b7600f442e889310ae4a6c00381bf032636d46ff8dc904de0a846a481ad09920bcc178877d024e36fc6e580550702084410b86f904cd09be0df800700a2217c42b929b103e21742c88dbb007a36d40c98dff099e1334419826f1b5e0a041858dc9077a0cdc19e836306d61f1c6d58dcb1b861bf41334dff832606fc003805110ae4a6c40f885f106616446dd803d1b6a09bc6d78559051a05d20d6c36306d636ac0a38d1b00a6587413081ad1b8a085c2f486e7246109be6e88d3b04de02a421884391b7a370c2ac84c902e604046ff82111b560dac02a4dff86fa1bfc1334dd18ab24f422c8c86111f2001c0df819319c6374443284cd099256446df85ed1bfe36f42c883d30c3a187c368877b0efa372c6e18dc90fae55222c8c555099216426ffcdb50aae13241fe83b72932111c6e48dc3042e1f7c3e38ade9ba3001c0218865994a166605f80cb1a3635240a38daa8b232f041db4051837e0142003c1bf000e219442c8051ab7a338a003cdb7054e06fc2648007103e215c02893e5035a36fc2c8977b007a00bc6dd9591194901460df84c900020144bbd93ed194a17446df95911b75001e6da8db7054e141c16d850903460b5c0df85590aae13342678331050236bc186826b04da001c2cc4d978712372a471c5eb005e076c1f0953c864b0764ad541fb87c254ea0abc19f0531051e05c832502ae4b641be8147030256c4965414781720c940a3815706fa48fc29f81fb1b2d1cfe2aa873e8cf310e472d43258cf20c92461d20916ad19e60a380b906fa230c471835d101220140b3867891c702e420d814706fa129c47186fd0899238e13296ef1005230e1be88c32f9a099a461c37d06ba0df40c0854126c2051c0ab947105fe1e8446187b9100e1bf4b5c48c3828e07ec1be81670172106c0a3968304ca201c34896a729910c961be835f028e35541be80b9289a4e3c2c2858302f651fcb28938b0dfa1bc43f988c30ab60c94aca973b00461054a2b82609187051c0b3938b0de209cc6aa92d9017215c41be824706824dd46668c9908e2026c33382090aaa2564a64851701d21d8c15d82990e52230c5948a53166e2d0c5aa8ac505d2238a461cdd11bfe230c17594a185da28ea6ffcb231bfe2c7aa3fc14706fa1fe4133547d8b42168c35c4e5f8866397aa38c37d06bd31de24f84a318ed515e0cf8216a81b13242b041478172051c1be8267095e0604080940ca89b0df41ae42b985720aecaae540d86fa53241ae414786fa051ca2681812e7e2ca41be944d0302161c29b85192e7e51040a38247068202ac1ae835f281a2914595899516462c743b293fd0ad601d44ba897712f2188c485883b09ae1dfc1ec80d4a89b0d041be8157028e0d741af939d165205ec59294171656)))) (q (q (ReplayFast.packedGroup 6 0x42bc62a909f0d7a15942528aba81c7128c5f792028037038c00d837f11aa57fc00d40e380360aacafe80e28557006cb008f61041240ccade8861103a2174449820b20fa172c1bb906d00362e441bf825f06c60a8456182f30ef61c843e082ab20fe412c93095fe8557190436286c70ce641ec83c84390c760fec83b40e384120ddc1b180e32062585c7af40e38412082c00d8b9106ee097c1558f671eb6172c0cb885d01c60a84b0042ab803657fc00d837f06ee0aac9309600855707dc104820b00362e441bb825f209658041508ac324d6038c42e95bd20763ec481e80c3017e1b1481b8eb125ae40e2071c36311260ef417983390f821c8200dcb9106fe097c1b1907500360c2c071820b0412422c81a92b51ec5038e1859075024e413c19582731ec6038c75c9633208a0aacad88fb5046220a2155c03f02ed038e04880bf019a3ed4843889f2fb64114193908c80370dfc7b1837f01c6422c83a83630036085c82780913006423c3e382ab02ed006e1b1825f06fe2e4409380e321160ddc8379075041240d42e597b1006a4a9442b885d0f824a6c449833f0d7e081c84685b10e420bcc1508b9912620a04822801b2c1a3ed2390c1270e410cfebc0809b1f6a02fc75c42aba11641d410b904f051235a419c82ab2f11038e1bf83771722097c107820b206a3d8cade803510ba217c44983bd106605dc1bf904f012241bc83a812706c60cdc19f80a91ad21f0421380e32b020a0415082f30e431dec390880097330a8483482a5208a32ec49890891ad21b145cc4b91a7d628ea5c6c4a30dbd2e2e2b3933a970b1654b2048d5ac060caa390c8d515861c849df853726322eec5c2947d25222e425c2cb8d215e41c483f8099278e0dfc85390ad211a2e2c3e38beb170a0d445ce4bbb9c8a58925c8c6bd28fa265a5c6d07121461df48569587214e5d745634b8b85ce2e343348b908e432354043863b17761a945bc8ec51d6a3afc760837f0fee0b9c3be861128fa2e2c76187210ec12de603a8ab891ab091c5618d7710da23545c28b792c4a12ac043863b17772ddc52b92d496f321b423d943512f224ec36e8cf10c222de49df8b7691ab35dc35288d5286a2b1a46ac6a510da11ec6bb897911aa24eca088611274a2aec6788bb109562eec057930ea74b4efc31e538fa57a37aa9a2c6a526894e2e0b993618abe54c2459c5ad1165413649a86daa09717f44a74d69a8f641346b4830f20954d169be8cf086ef0ddc1c282f52c02424295ad2b52f6144ae37d9562a19f09ec39350c5a19e075c0ee90c4a19f44ac0e990cea51b02bca01525b8b12163429c8802a0cf159c6be849729453a6ea29937d0db13a061b88e71914222a472fd2b925ce4e92099d2f704d203a40994667849e0d349a293fc8403080c333820102d6158253fcb8924b60ba416e8a7e9cb7150418293b49bff015c23380bc9b3b1b146ce4dd18b9200dc1d24dcb8d8a50ea6e4cdc90192034474d4dc99d66031c7d94b899712297492d8a62971337245c482e7174d372616f925b171d371637686f30825370e1a68ae69b7f083c9384dbd8b8a076c8fd4dbb905e49b49534db78c9208cc0f84db5812207041934db194da11c26d7c7410e4d36ae7d58fa70da23ea26c2c533077535e62998516955b176431a49df93be3d92555c55b07421622553caab154e146c2908aac995f32bc31d4d69a09a419a18cd19f22d60c648894d5b831617944a593d90b75352603c93ce997f32fc3e64d3b84aa2e1268dc25b15b521963d9834706de4a4ca5588a88cf3219433c8e6499c7172cbc38670994b172cad48904993f0c2c9264c3787fa503a603ce6b1cf61df470b4bb98d92190421c8670975f2ebc0ea81d319892ebe64f81e11af123d63e38e7090ff1554264948112960fec226422583920892432c4311cbd16662e792c48b2316144024359819e38aa156c1cb064d0a8e3e38cb68443088443f41ad8286354a0c4c0412ea100e6151830d251a0622003c0071ad206b40208ce3007236ac5bd8d49028656c40608d1a835b00e42c84051838a0a945c44039835a001c6b48051041e370c6da8ce3007232942ac8557055a37243ef87c706b22dec1448daf06662e7418685991b6d0d666d88039194a338c0e581e31b0a21946df42ad800e35a40d8c5592bb101460038d690ab2576401c8b7b000e35a40228dc9194a141428384fb24e20a3c4108dbb1b6217646df87a108221df40f1805080732dec01c8057180d00e60d68db1000e35a42ab850709f62dec14a8dc90072326c65085a10bbe36fc3d08db50fbe370c3be87c703622f0a01cc0071ad22dec14a8dc9035a01040c585590aae155426584c9099e083c0518db50fbe370c01487c700b600e46c28dc319c636c40038d690aaa141c2848dbb089e10e414482d51b5e0a9461b41b1839a59046c241ad800e35a4027c28f16f500e6a40894b07fa1132003c5590aae001c6d8804f035a36fc01c8d3b029200fc1428daf066606c496382b31a3636140e180531bd2215c94d93e505420ab46db837706b109be37d86928073352401c81ad1b7e171402780071b6205340d88383010e0f4c47a8d85038617b40ca886111f209bc30e48f5809e001c6d8814d010e0e0c0d6850509f60acc021840b28c2099a0d8c1b103260842112c5ed044920ae02196aa85e3) (q (ReplayFast.packedGroup 6 0x69656080731e522b045818aef2c6606929dacb43276a2d52a35d46b16255a0e585835d15ca0d448cf5677a00e030c7ce566b99b243e2b26cb5904a62bba04fc6552bda027c1034bdf8c26006a34cc69917be46eab1bca49149a0e7c523561d96720e7c5ab55dfabbe099c89e961d2c4a096c133913d2c3a5f04b125627963e19a45955625964e588e1a38b16ac3b0d748cf55dfabbe585e0be9082abbf239c84195df227a2d647ce80cf0182032c8d790071e521304a978409237a1b348da4811abda2042afed18321aa5ee40eb8cd91e51577e12395fc97bf2f7c56f4bf18302420a1eec3dd04412f7e5f8866917bd239e1ae95de91a32c6c9cf8b0888b31064351848111ce23444ba97a908b1583e0e390bc982b1a8c60a560386a65212afec931110557e6afc838eabd31ffc98255df9262467aaedc52d0c26591aae9c07500e62e7a600c6a50d463002a3cc25328f115261c283832105121e243852b0eda1a8c1e085489cdf1abc24180af1cdd056e3fd815aab8b097c3fd838cab7f02bc23e4d7184be35c2adec6390e19485e3459216ab5352cc10c4d8785c2361a5c0c24f170121a69558868ab07473c8e38585211155fe1a58b04904b0dbc412935289fb11fc27e556f8d165ae2ab1c5f12f5d052e0a4814a9b4f2fbc6d34d9d8b7e367253fc36314fd365e1c28d96aa93073cba94dbd805e36f26e8c4391ba1433e3dd90ce9b5f1dbc6d7554780c25cbaa9fc5c52e6d2f3e00c8bce88db153c236412b8a5204aa1ffc5a107fd3aee1e98ebaa1bb128486e553d839e603a859c7ed2e4d052e0a590b2a9af072cbad4f5d80d65f5a6e5c5eb1b9529cea6b8f5d018a29caa91c25b275150fe3bb943ea56f4adc20954c58f765312a1fc5110eea50fa0b5c16b083e4c4aa84c0c11d5553ee57980af169953c61748bb4a9db451c060900aa61f1abc98744218d6607e421054e58ae21ddcb5a446588ca145a23ec41908f941ee1cc839b20f5090e0d18242a9bf0eac22843f187e20212a5cc34d15e150560398eb488fb11f4a0a54b58f52094451f5039869640e269dc24f1a7552b639492eea8171dc4979841528154b7e1a68d6090f737ac43d92de9ac31abc6b0959ca9571dcc17c87a0a94711cc19d534b8cd24d2a9bdc67f2afd116e28e847d08b53b9e174807326f64dc213bc55f04ed3856773829885a709cc96e82cf2b6a0b4c0fc85951c2937360fc81f70b7600a43bb8dcc82af1d6c0ab5493a5e6574a16bd45705ad52361a68aee9a130d34684547f86962c0a53dc63114f551ee28185150f35244e17493708d5b18c429e8a7a8d531aa43568912a8f31a948b15461a8ae0b52082c10528c151c61cf8ab8a8d72c341cf8b0ea8c3067414f503d85be40f2883d1090b0a441a826c48f0d462f848264ee79dce0a5aa2fc4a72669515e28b92998b2a5e72073d299023e09cc07382d5005259040fb86012aba0ccaa26c12312b24a64b4342518d4a0d34128543b8d5e0d3492454038c2a0faa9ecc68f2bd14ed61cf8b36a767129c9e653b1829a420a9d4c24f15e14e962ca92aea4f71ca493d4e89890e3a229a5c4970db5240e3e0890302214cee25a96769cc71abc2418e6290830d2c4204e639cc650d2987c0af2fe919862b28525291910862108660849b184c12652ff968e11063b2849b0cd21ea42b684409f4f3e347ac80c91f4d4b5eaeb8abea5ab4bdcb7852cf8ab615741974f75ade24bfc4a147eb8fd61abc0578f749107220c89e837d233d220e1c08882a57b1284a0852b58942576a6c3c5251b0d4a4e1a383350e7549ee17f87732e7142b6af6844ea07740eca6a50ab8ab6112a0adc3070a8260a40ad50a781964152851c7652ac1421e1a8945891070e2489948819102220a83fc5d90bc61e8283dc479067541c60578ff298ab128c62a50699c1613dcab0499b85ea1fc43a893771335413e89e838720ad40f61a5852706de40f4947504baede480a822c527253e0b7c81c811912ee25ec97b92e72695266e17a87f10ee602244cd87511aea1e7416b853d2d324c4281ec5472d49361eb6792cf1b0d40ee12d968a8e771ea4bc885670a4e49ec9ed931d11f623f43b4876b2572490c3f396ff0b8e190439d5039a53e0b7c9d8503384aa0ba403983712526229427b84ed276540c60e18ede90a7109419142cd85960b341e8448b8e2e122a2a4d46b0a92214a744c52b00f23a225b6c6a516d93d9e0be94e49ec33ca486a81db23693b0e29393a89d831d9ca78460389fe140430140e581ca04925f7c399073611c419d4beb8cb61b025ddc4ff30092e66181945e972353b44104b678e1e17cc38947478f6a1d1c3ed4931962a0d4457748d58ab656549d64893859a0b043938e1090531504c148b672dd65ce2390c5250aed19ce3b982d685a7142428382d28b1f54fc7a04377848e034406296fc867f006c1c5433980362aba155c1670661006e1bb801b071e091c1558355067e0ce45588ac1156a1a9425193f712f225ec49d92e70db65d04b8e8663158a35d45634339867e006c19c433f84be2b0a155c25f1586006c15583399562097c35290af0d7a0ce42c684ab010e3b145bc8a3a867351f435e858f1b66129cacc975f21550aae559837700362ac41c7834104be1db41558ac315822ae4a1392bd2cf10aae00d8ab104be2b0c56086a50946) (ReplayFast.packedGroup 6 0x2348de9113200e0824a1740bb825a3e7406e83d3034a15cc86a85d1141646ec05d913d019e46bc20491b52a7e075443088f9018221f480391bd03671b94a9740bb9f3a03740968a0b237608d486a85d107a606942b98e3d1c7e23c421891af0dfe102420391b5128e444c05d91bd043e38f471f8057178e07640e1918321f24abc0d982bd0b292f1e3248e3d1c7e066442b929b25160b140f890f9046e4abc44f919f0596165210fd1bd0ba23e7401b9007043e066a05dd29719b2401c87c81c30176215c0cc49478416251cb0d48f1806e23c2505d0d50ba200dc1e994b71ba120fe2048dff236a36748de412d9f3a3ca4096866d819644f2096cf291f3a00dc0d285731c7a38fc3368a0b041e177cc0a8bc70dfe562c34b93110ca2194c93287db097a05940b6829105165064815926b230645ac87c812d29ae20fcbb64a0b8cda3ca47ce803701ba0f4c8dd84391ba222e441a8a0a978f31bc7944a0b834a15cc05f80a9200e033404891af2106444c94b8147251208248de919f21f208f45e3466d9e523e7406e83d321aa19b48dd88e7819a239c8d74947a8aa248a473c235034a15cc47391b51b7a215c94580bf200e4a5c9669083237a444c0a38649233e08dc0f848e78dfe06942b985d31a16444c05f84bd200e119c4f388e68cdb435479484391dca3d840e083c3a1f202fc4f3900681bb3e7406e913d0cda0f0c8d3940f008642ec060945d200d0f0e33680dd227a3e744a383c28973030425c90068787282c1e18f9d0cda037489e8bb910ae217c9458833019e46bc37291bd0182401c65380a504422f5a653c037183f030480380a901222f5e90a9112977343542e8803725890f0e7ce866d01ba0f0c89e8947a90e010425cc05701090f0e50589471f3a0374336806b034a435410c91bb087244f45eb85230d8646bc2e4857309720304b3c8453200e23fc2339553118246f4302864117720fa4ad589210786092cc064a0b928e46bc0d28573098127262f993ba928f3e7406e891d819e44f2336c0dd07af251c89e40dd81ba19b4c0391a701ba3e741eb866d0dfe46bc60f86f9236a08d401b83d90b8623c693c83a48cdb0f5c36180dd1f3a06942b991bb0cda46bc38286f3097246d48de8641123a435447891a700865fec043491d8082021c042805d00ae11e42ae8173028605d2478cf9d2ec207648c1808710a305340a481768cdb307c0d2861b893e2cb21ebc0dd1f3a06942b984c1235e307c63b40dd9f3a3ca465380dd23761bfc63740dd8d863ca40d28573019a46bc38286f3237a037422984b881bb19048da85eb0b7e3ca40d28e3b0cda469c38b90d51ec22724ad5926f2a76215c42f88610aca10b4aa8852307ae242447c88fb11fe1ac430d87650f52278442a88e901ba023c428466d8c8217ac2df802d08720f7cb968a0b259223c4494891d0cda187430c87650ace078c39594f2a62305dcac5829525fa05ca11ac091011a08d4889527b819a3ca2653cf291f3a06942b984c118dd307e21984312376601c8d34c19886610e48d78a6187fa469a473d1bd1b6a43e20fdcf2921aa3d840e085d3262243e20e9d1bd1bfe401a0d2c1a51b72239c5309329010e3ca40fd8c19227a074c5574c19ac2e09820fdc1a51b72239c5309329010e3ca40fd8c1f2279251e60f8f2883a738f471f81d3038e07740f090d521f2460c8da8cbb0bf2176415e82bf0c7214e4a2b41fb9b724ca40438f290d86251c37f86e70df2083c8d791bd236a3e7486a8f6103f5251e6dc9329010e1b0c18591bb183249ec88989471e5243547b081c103ae43e48c18cbb194e4b7293dcf2904123d847ce870518df03348d74c19a37636e499480871e521b0c1858c192226085c4a3c7171f3a251c8d34c19a3764ca40b3820921aa3e740ba85cb1392217c43092c9103a30648da972d234e5944c0f4c19a3761c143768bad235e476cbbe91bc94c3306489e8db92a4629840438f2918de07840e381dd236a43e48c1863b05f232ea637cdb92a4629840438f2914ae420c129817d1749298635b8a60983f032c7ce4c1984ce2fc60be954c977b3e7406791ae975b175c92c817494c3596405c969b200d21be1e984b88d3302fc7ce4235a59a401a0d2c8e7046a069489e8667ad162bba0d2c247034a420c34c814714c2401c1a08bf102ce38f471f8b3f15de2c941b888a32486199c5ae87b92e6a5ff460f86e7222608e48de46678ada199c437927b16b529861af8698834b420c0bc838314c2460c0d282fd1582293c1778b5a834b0694527488388ce48d2120c147210508d64738235048244f45de8c6f04a6301234cd19f291a2c92120c267046b08d4b26913c846b420c0bc8383230608d496c95b11e522b040e581e321f2279c8da4235a1060e0c12388830d32401c5608aef046a090488991bd041257f234cce3d1c7e515434c4a998eaa2dc2530ca61010e3ca40398bac94c3021c5308a991e5130563528c1491cf577cb4388e71b723062b52cb79148e01dc51d5683949212545234c19a6525a0c1ae919f18325a9c25796a4ad4f4ca46e18495235d2de60398b78ad4b02e4803922b2d4e02bcb528ae6ad4f02e4803922b165e5a9603a80871e515a6e59080af15c95a1eb0b95df2d0e2bbab45c24b15815a1e560824b227a097c56c4bad80ea2eb254cc0771531))) (q (ReplayFast.packedGroup 6 0x364185822f233e0c0c17c8356857f02f401886ed057e085c13142bf817a00c411ac5f30dda164a0ffc0bb017a00c47ce85f30dda46ec0ff90d50bb24eec11e9113046a090679488590806114211ac0bb084e00b411a882f24e908f6104865b172108d61e992771ba203348d383fb235d07fe05d80bd00623e742f986ed2376109c01a97b110be20cc0c280a92226023491a900708ce4f320a4c26707060ce209cc0310be602f43768e3d1c7e203c0db806700ca51f48d94031817a00c409c813d94163ca41078f9d019a46bc37f82628273435405d8427029246d42e28139222604f487c81c31f3a07560c2951b2b4d04f601891bd0c9204f405e80bb084e2abc0ec91831f3a08d40c2882d2516066c0f89007046e0afc44f4139a1aa052409e803121aa46d405d842702723e7404580351b7602a20a4d0d5027a00c4bda80bc827b00c48de80bd0176109c105868b1f3a444c11a8649030a20bc416926d251607c40cd97cf046e401c8cf89e7236a1714ad381d92576460a018d1bd237602f405d8427027a46d46ce8921124a4a2c93b814900623ca40ea90f903fe444c6db80911f3907fea5482090bc6179455791bf234e07340fe9183051e40aa0eac0411c7a38fc944805b2226066c80392af2b620214b19811f0a7e1652018c149237a02ec2138d9d125220cc49292771232248494d80bd1c7a38fc01891a703aa43e40e79549122258348d797cf047a401c221820903fe467a0eac0bd0176109c94491131f3a024401680a8829305248de41ab9f3a061601a9274829302ec2138d9d124a49b486a92ad1f3904f68dd91bd017a02ec213813d0bb23e740a48f292952444c048962d21f236dc43a8833015200cc01b902b234e0a54ac88403265a021a0a4c0bd1f3a46f405d8427005a05242ec86412512082487c8821155e49c40c285f1008a072c8d3902b23060e542e48291050646fc8b581fd0e3227aa09ed1bb237a02ec21390d51f3a00d409e8149a2260244054882d2516066c06c900713ce5f3a09ed0d5017646ec09e8f291f3a00d4213962d242a401c04680c3015246bc417840924da021cbd897b902922414815413da1aa172c8de8f9d078602f40e095af10ae4a6c689960d047a401c120919e817b2f1c05e813d07ae02ec7ce8447234e00dc89e842703aa46f442c91b50356444c04880a9105e219c66c90f9044a4d1c80341ab87ae07548de8f9d035644f20eac0bd027a177c1eb804101763e7422391a7006e44f421381d317ae444a0e9c09107ba02a209ec0bd01763e7422391a7006e0f5c89e84271772217c4198c1e817b44f45de91bb027a46d42df913d0da60f5c05d84271f3a02f48de8cd921f207242f681d5222606ae6ff9486817b46ec05d83d703a604f47ce83ff227a46d436984270c8217ac6ce892125364a2c48484b921f207241138225058a558c0d590072226114c02680bc8973010474243ff87ae44f441f8a60827b074c0c583d7017617646508215027a17cc42c865b08a20e5cac897730b761d0cb79853325e60a3c3cf413d83a60f5c2ec8041017638f471f84b90e1e1144ac884030c6e18ec1ff813d2de512e689e8f9d07ae074c020840909712166204885883a744f40e98bbc83ab191410d94cf2ef1074e8dd913d21aa02ec2138f9d043200d40e990f910fa46d436981d52a7e56ac42f86410c8a20cc8de91130152022c93141d3806a44f42e583d70176109c0de8e1d10ae2184945881d292e074a43ed62d07ad074e060977f03a6444a35dd2210d7507fe19181fe904f021c042805b21f2073441348598dd62722413d3b1230500062e285ed05e2245448b929b10b206ac00091fa8e5b1bdcc16466daaf6556215fc2b7233d069615f8516825b126463b40dd8d8a209a05dcf9d01ba02ec8d3812d0bba19b41fe91af034a251c48e41a5a1aa02ec8d3866d2b0a46d47ce80dd07fa46bc0968043072e069448e85c51f3a00d411a872d105e49b48fd81d90386460c87c818d00b648a4ba881728e5b1264054466d9e523e7433680bb234e1cb4024812d0bba083c410472d9f3a3ca4096866d21aa3e744738f28843f02fc803412d8176469c06e83d31f3a46ec096840107fa010cac28c19235e46d436885bf043e520448e85e52952444c087869981221914815867100664a1210fd1b5237646bc3688f9d21aa06cc87c8e3d1c7e030c80392af113e56c408f85948367070c17895392f6104b68dd8f9d1e5219b405d91a71f3a037409680492902062c794839707a606942b98e3d1c7e06cc8d783fb236a16fc34c9007252e46f4362815d222654f487c8061021e4a0a0aec209013605720d9d27b1f3904b6794866d21aa3ca41e981a50ae649ec8d783fb236a3d8405f9007252e46f4362953a8177037409683d30176087c7ce913d107e46ec5e38409236a170c23d8037072a06942b98ca72226061c04888f10aca030480381b3237a1b3432485eb044221c448c9277121a21f430c83a70ed2077c39694f2994f177c0208bd7841a20825e3cbbd227920fe1e98c190b92374496480cf11e2030449491af0122401c41f9112843f02ec096821f2376282e2ef8947841e326a10fc0bb025a03741e98f9d1832087c8d78409236a374496489290b9206942b988f11b3a02348de9297200d087e6e892c912521724478977d0122) (q (ReplayFast.packedGroup 6 0x1f1cb5787a0a34f2d845848b632d5a2b1a8d1caf30c0e2d3224ec4a304b201dc30a849d2b260fa28d0d6bf1695461e03b971496d309645b4518396c6532c52a516b84e60d5417a926125ba593c70a5113808200fc14f437f8c7a18ec8c9837f230d43e65288a411bd628fa86eca412b4628fa86ac9e115911cd61d187352d91432e39b942aa1771d5414f50b58d4a514a854c0772805429e352950a925701dc4954607815e181a827c94b19ae0a62633c48d18cd41160c8818b053140ae3c693c2893b15d424e86152d3d40863fa95baa02b18ec29f97769a0b0a5468250078d8a454a304c1910b52062c2dc87610531038e039825901c5181e24686af2151139ea0886a504a6182430384e728651cc638b95a88e57168c0cf86851a711aa6398872b0d5115262a4904e9c0f12047034001838600027fdc34b20893fe6af78c3685c70ba417140dd8b7e0372210c7bd08412e663f88b989b5f1ed46d74dcd831e37327d2c5072815356e1cb8d5a82d7008c0b54893912632ea414c7ed105100e61b280389ee3049ca3b4e63815e398a680c1c11a013d869fb8bc488bf1abc22f4f5fa6364e7a7a1c11f25513c9695c96029e435e6456e4edb891a316a75cc49913c1397e2fe871092db259c72f896c84eb0d1c13a42458d5e0914ace48c389ca4b9c4614e9f85de4dca1a1c343068a2fe26edc5671bb501e603c849d0c2a4c0a6edd6f92a8127ae5b08b091bb62ce2095c4a100ea242c46092f70256437206cc0d92ba627aa6ddcf8d1b764582743c0af1d413a16902965d0e2538fe12a93949c77181439492229c3b542474c4dbb887245326bcc1c31dd1344e2958075092a4f5a685c773023e0bfc16a4cd9a04203048b24ca78182033c80a4c779e823a640678f0298eb094c353845e8fd71d943f54c6f80ea12847a04c3180ba48da54ec56b15390c6e7a19609045d04d618d81349523030c7fd491f95221fe454942e3824e247c1718c3098af41647b180cb1d71307e75a90a71ebd208e250861100ea208c98b4c1980ea2cda5ebc2e9305d2f1e1749414977b0bfc94a4bb99c5e29325d5caf71b5a2c1a5d2c41f26752e463b6945b1bb12e069979352953b15b459e4a8d8192033c7434a61819a3d3a4f5c0771519272648f8b8892c738bc58949518ad658f2492c9251d51251e62b849518c108e611c823f1db5249674f81c31d39248e0398077153924862899298923b02fc7b8491992323d5c06690129233031c05f8fa4922308349384263841e098a482c64f08ce4dfa338c4ad010d0af63388904834b0af40d24909890612646324905a3523c8c1ef91a091cf0e641cd94a288c70064a5e442588c6109245cc18102ed21f60e281c922fd216665d87438bf258ac0338742907f010402d82312f1a021241ac0751d6d20be1e984c0904f46740a3907c901f01644b147c981863fe23cfc07718b11e2ea3187dc8e8701948d947278a7a021a35dc4a118e91ade35b982321dd1ade35b81c1216a432a35bcecd037e3c3a34ccb77015e2eaa34ad2851b3919c633891a307c23c82338c3d907b63c92299c28f070605da15bc773056e1e8a25dc4c91af1122e297848a897310e447840db81b6204a1ffc14f027e145a1eec2830e4d0f5e1eb824b2ec90f5e5c08ba48787176494842018bca08021dccbcf0673532410342c589ca520215fc5fb0d810ad693b82b4854f17cc2ec8638847b577432d95ed302108c602082b2845f256416a421fa8be13fcab34139816a04e43e44201809213941dd41ff8ae2118c191974e83f7032c7cd41ab9b721adc043413d810a021c2a097be8273017c05a40d9aba6297205ec3d3097502ee0a6907c80630f4c1dc4005817a001409e8031017a001405d842721aa036409c8f2919b243e40e191b50f160f4c2048403235e469c0ff803d0ba20e9488988b9106a06aa09cd0d50c9e1b9c03581c11ec207ec87c85f313ce1aea06cd0d5000a00c405d842701b23ca409c91af03fe444c7ce8035030a20bc93691fb033217148d391b508061e2a0ffc005017a4b34b3b4139800a00c405e80bb084e38f471f8447234e3e7409c9113030a546c0cc41398c9e1b9c105892304021ee4a3e869481b303648d780cd1f39036603590d5000a02ec2138447234e3e742e880d922260614a8d95ae81b300147ce80bd259a5ac48034005806202f405d8427237604e48da85bf1f3a001411e821f1e52336487c81cd230603648d784510da21794a54828f0d32444a06cc031017a087c7948cd921f20014020823d017646ec09c91b51f3a109c37981ff045e401c889808d0462036443a883324ea00dc5308826847b001405d80bd006246ec09c91b50b7e109c10f8f2919b2010487c85ed047a46bc22886d10bca52a4889864512a219c4803892500ae2464042824187a6187211eccd921f21bcc0ff9007045e444c3228950845f0824131421f9f3a31bc7ce821f017a07fc0184005827246d401890d5000a3d840e1966a800b02ec05e8031237604e48da8f9d006a109cbd8885710be4a6c41980a9000a023480381ff235e0334794908319b2015ca25814721f25d448cf93e5054e460a0ffc6f32fb504e68dd8031017a02ec37685f3027243e47ce81ff057e4eec12080bd0062176411e9113012217cc3768aad0176109c01681cb24ea460c416928b2f12) (ReplayFast.packedGroup 6 0x166a52cc6a528224df4a2949a785de576a44ec08714ae18ec78b488b86a62bba425cc55147d19862508b688a9340acab444f9abf20e2a0dfc361071506ae824903f037e41ca09ac135035654ac3fa87b704be222c34492d50fc110162b294f2860715942b18b3c83570c0c0d543838cfa483c979971886031a44bec817302ee137c9d541ab860204d41c1817d263250a43fb8537080a06ac31e8387ad4a3d121c1c30111160b6c1c18b1516b62d645278ac10c2614b4b238aee87070e0c180888b070e2ad45618a3b20962ac21c3c2db06c60e1c58c8b4316be294c90387b3092e159469f82590a4e038c47d84f109ee152405592b91c0e533418887e3169a520c4744387870e0e469cb8b40870f128c3098a5914921594be94385953e2aa454d80770c2e605a1c1c1350d220e141c3838324f50e1609a8691271605cc0bb838527560a5410c434f81fe568217ac7650cc104d6181834f158e0d3c09a825f11160b6c18082f509f205f43ff955f07220d0456294f5157d13e651d8ab3156a2b0429395fb2a650de658a8a4316322274589434f86060d3c5b1834f11162c6c1808a5525320bd4584434f89f205f40bc8c49026a0b6c1bc834f14a62d0c5ad82f510950d3e0be8179069e293c296929705ea2c0a1a7c2db05ea0d3a1bcc68b04be08641bc838702f20a3c1418175293612cc04396a5000a3ba41868f0c9097549c69f450b965e2b9c1258e8689f304d412f8cf505ea0c04624850b160e294c5a1950700e61db48798b5b29d6547c3ff858b0356557c5a68b370a3233449da84f88a170bd418087ad05b60d3c285951f0ffe162caaf83910a320d04a7a93a30c2e2cc2285ca4f160653842858729134e185c087954e869f1eb42b3834f00e63b0cb42884b01d223fc48592f7303a382c57d84f7289e523c394928116010d3e2928a4914821d9424c834e99eb05dc345828f0431322e08194d31ca531266248134989f1ccc9114c4985ea0c044458c4902fa322c58a4c499916290c67a8c4f2a3e1ffc7b3955f035601cc6248c4a99eb14b458a8af700e653aca8f87ff1ece557c0d581190ece33445888b0d161e51ac27c4c8b9486149c9ed88ff25ee607457b413586060bd409a4a7da72e322a52cd203257623fc27b95448f03159c9428d14826b1e0458381351d821e041808a5316be2d6c5b185672dea2b123c0c1351d8233d458283010f022c0c58492030ace23fc97b906915651e0616d8a8114fa1494b6788ff12022964485893b0c2609643c08b8d0f8e152267ac13519ea3b060be95f099eb33d47608b592bae2b02760ccf5026a0b6c7608b61252a2b0a760c10f1d8223fc9014ec18a5a242c696920d2d5a58c455c4cf586020b6c5278a511476295425186131d8104d609a8b6306024b5c09a8b5b158a2d7c529807304b2417467a863b0c7a3d141c28efea0bb05f49df8e4516865eb45a64c4998863aec6244135a5ae0c0416d81351612290458092ad2f8a3a5209ad2d706020b6c9889317023214b4956817701d241748d38ac700e604d282ec76705b64174a738b5116a64efc4118b30a55b05f41c3838316b22b045ae92ad16a1417682e931b16a54176296876705b64c6c55f905d16794c6e39994e0a62f4c4416d8a55149a1ccc28f94d8a55b096495653118ece222c16d8b1516362c4c0be97c6a5af0c0496b8c950ae62a9c2bc88ff25ee2c1c56296f114a54b5e18082db25ae2c145848a411566128c039856728d2558296bd2d714aa2b1caeb8b60a5af4b5c5a98bf314a14b5e98892d714994c462b387670e66128ca794e539ca648a214dc49905354be69739740a5ab0a4469c5171aad645c295dc5250c264e84b675297a52e4e7a956c7330c2645949e3915ca5334e7c2969297a5aa25da94ad81d25f25a12942d2f927b53b062b38ec0a4e315742254731808e1cc2445d4bb111506f60de92712ed6583a93dc7e10522086293cc5211ee9150e28f854291172fc4445505d84b24172774d1471e62032c7d041bda4e23b640de8ee8a4e33c0cbb590c6a4cb111c10c526396b62d74a7a8b50a0bb184c334849b2475222e17a9263060641745608b5d15de2d6c4458b02a4c741741808a4ea0bb0bd482e9263161134fe2b28d3ea4c7498c82e888d95ea2b1c4a1888d05866072931d05d0602295282ec30320ba498c55982db160e149c9ed88ff25ee242c2b392651096382c0878afb2c62513a69fc4991a7d49b6b4288ff2fbe2c02932d68511fe242c97b8e0b09ee523c5805263a0ba059c16d9263158a417429393db11fe4bdcc0e526382325a1447f92f727c5223e44795a31705223e4478af2a0bb0c04529852521b922763b285270f52159c99b873305a2417419b8e0d2cea190421785c9299e2272168c7650f521ccc168948e911f250c1a9888f2909222e4a18353111625dc9fe4c5594a231545204e7f804a006400880211cfd494e13f95f291371bbcae695ad1135127620d849c9cff5a5cab242d3a5ba07dc73f9697033a067c4ac82d2a46b09645c651bd825623fa851ca4316322c5c8518ab4a36712b459b51a196323d7c5834e5b893e12348d08b349a2b2c5c58c906915690a6e2518b40850334543a88e5b0ede55dc3b89377208a0a6cbf282811942009cbf342638ea235d4181829f04c6494a8d7ca43147e4fdc52851a98e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc3dd92dd03ee07e44248121026a20046a38b69101a082c104946305320eb4a4c417f8e6615ac311924302fd0b960a981790a4a159c9ed88fb11fe233c95c82e509f20d3c12f868b2eaa312424380b9010e2de49fe95ff2726142a243c179090d0d3e0a98179235e51441a7908715ce04ac57844f9aca20b92243ca4714964c3c51f42e58a4a054c9ed88ff25ee05e424382e504be1a2c10c894b2d8611440ba847b01d21d141bf4487890e0b9412f868b2e1257b410a42e585ca121e292815327b623fc97b88fd0c4605e4a6480e9232a0dfeaba8a4c869f290c586812b162d0b960a981790a4a4f6c47f92f70ace0b943d6834f149a2d4c8348abe869f14949ed88fd2486188c2b3873302ff05fc8ca42e58a4a054c0bc877b0f02290a0bfc4d70f9a03a41ce86632da9054e094813506c6054c0bf82e516ba29f412f9315069e23ec9038b44869f4ae4a5842e582fe054c094813506c60d3c172837f04be4c5449893fd12ea25dc311890b11822ccc59f92e3092a2d4408793e90e524c2c560437fa72e32221a9c4990c350d3e0bf8153025204d43bd836309f20d041aa839104be0e4c42a82e5285a293c4e18aef167e398c04b872b169212b41e3943f05ce043c3c9812327090b9e3bd952124c50b963bd943909f106fe5248a3f1d72290a0bfc15302ee05fc0df82e516c106fe0b9855d2e122d820bfc17702fe06fc172c25f0d160864bec810f129506fe0a9817f27d61dec27c8341026a20041c9885b14a21dec177837e82ff1dec27c834102e615740a9813527d65c24400885b02ee03a43bd88012be2566c7578aa882a71b0c09a877b02a6200442d8d512b3629520a9c6c3026a1dec400885b2be2566c0bb80e911b635445264129825206fc3fe8b07037e2c24094813523fe06fc582815302fe03a446d810f160105fe09a91ff160a05f43d493310a5a204c1b082ef067d054e0df8129026a054c4fc8a81069e04040bf811d05c906fe0df81290ffa2d8c24381bf026a04a48ff817d0ece0b9c1a98b6113d62ce44aa8823257203a499888d086a71d9c0be93bf1c8a2d145a78af506a639ba243c1bf27d629520dfc12902a606fc09a91ff0ffa05f4243892b0f522fc45a18b19166e2d7c2b6939f0cd225d431192430f9a1ca471389d916a924ae243812902a6049c09a91ff0ffa0b9c31d80870c7a2de478b44878252054c0df813523fe1ff40be8e45090e2d0c5af8b4d11ae2bca243c12902fa39140a981bf026a47fc173892b01d254740878b3d25fe2d4a0dfc17d02ee05cc2ae93bf026a47fc3fe81bf0f522cdc5af8487169a442c08784a71781054e09487fd02a6275452949d9af8a38624eac129026a47fc0a98a51125603a446d810f149924ae094884b82fa05da0a9c101026a04a40be834f109614ec0a9484b826a0d3c0be8e45244e0cec08082e5a5a64fe491441bf82fa553409a81bf06c2545400d82e520dd204e09a81bf2a2a543c00d44c784a61a949a5412990962c2442581291605127630292348253159c42581290ef604d43d484c70a4e15e447d92b910262c143fd95c506824c743f3876309e61dac3b492bf15c2149c2bc88ff1182049c355849d1352269457d849f00ea0fa48f883e4902724ac57040eb81da03ac409492b8946159c2938579120224ec47f92f711f64ae482582530d4a181c678945315ee2bfc57e84f729925094074930115f5212e495884b025213945778b5124f22b02495c84b0bdd223e1299344911b4a74645966e9097223c425888c91cb128c853488f909604a409a8a5513aa27640bc834f0a8235c45b084a3111e23444bd92e714de23945ab488f82f25532425c1290eda212c29397a706a64f6c47f92f7303a2ac2425c4e5026a212c6b8888f02f2146c526484b89ca159c42593eb0eda29345288a430a3623de25189f29097159c425954c911f04d444748e5a53a040c6458152911f4e04ae2484b82f2212a19fc135067d12765208afb00ea127c2bc8907107a23fc460824b1256021c781944515fe3d0412f80ab09821274582485b826a006c1c943d5acca387406280cb1eb104a60948b5b27d604a45b18a530a4e223c58342699a7e05d2094c3d516060f54094813510b62d7444593fd12ee043c134485b87aa17be9f58a4e87ab04a41ea84c716121d94bd396512a2913e609a84f8898f4fac52043d582520f542639557167214c442d92ed2aaa2d12263c52527b623fc97b92ed11ee14c45bc43d58a4a4fac729412982522d6c0948b0302524fac52782e71116498a094c12927d62a9c5838b63111e294a094d3eb154e0d8c7438bf316122c044d489a50eca4c743d4856727b649b426292691bca1ccc99b88fb11fa0bbc09480392572239492183d5098e50d43e683370bde172432094ae97e704641738bf31a2a2d5a5f9d3db11fe4bdc5f94e87a7d62a9c729d0dd14a934fe345949a9a2b4f3c0398ac697e72fccab988f6997f19a465f955899eb2ce45b08af5256a2d8a408c811040d21561cc839b06763554b0f43d58a4e4f6c47d92b9286a1d9447f890b11fa490c31185670f52131499b87332a023794a4783110f9a1dfc094842910aa0f546e54133826625da62aca3f2c6e5a941258efa989312cca6f4b69826a4f4a54fc0872b6237e44b54a9b84962bca0ebd0df2326075c7a2459b826a) (ReplayFast.packedGroup 6 0x3ac98a838b068201e49fe89750c4604c4722814b16822cd497193f316a5052e0a5856d0cd2501439487331c4e2c4c0bf8aec82972ba495a8b2c826302e435e813115e22d047318b4a826304c42208b1102fe2baa098cae91676094c352907081d704a401c817d0ffa04d48ff934d02564efc075412b94a6294451f82530d4a50d44bc893b19e229249df9241257a291a075c63d0c76021c5bc8ebe80f32bcc58c8b4302fe2d7a01cc12900f200e45b193eb14aa03ac12f82fd0ff62ce403a8af5224e2b1a075c07916ba00e45b1815316364fac52a8b6120962bd2056d64912b101e6056812900f200e45ad8aef0ff64fac52782fd166601d412f9127158102b60568567026a04a403c825f01d60bf4ae28d710ff60d540bc84e50e560ed4043812b0a4e15e447f88c125ee0d4c5bc8f031e3e3cdc0988abb28e22afa098c24b03be2ba45738aed2606488a095c08718aa28ea075c0ad0ace04d4094807904be00e45a187a909324fac8d18a530a4e480447d88fd120e4ae4311883d158a03ac0398a9b068203543f380ab0d3a4d940438eb307020f52075ca5315e62b140398a9b01d62c641a88ef90ce244fa075c9d12ca209cc929812b16a902b62b380790252097c3458219042a5d5401c91a305fa054c10090ac80f301e416980ad02a62c545ac8b3f02fe2bba056c14b00f20b4c2728b510a4215ac0a98b1516b2049c577893104a61a949fb897512f2188c49d813101d60df41c491d315821af403980ad1e6103ae03c8b5905a613945a8856b0296148457782530d4a054c58a93f712ea188c4bc893b026203ac1c094790d7a049c5608073015a3c0a098c17302ee157407484d9073a5f64225866308f61b6a075cb5915de1a941298931228a1af40938ac100e63be4056c0872f02586491040798296149c2b382d3015a0a6c2bc88fb11fe241c95c92f7107a01e457887a90c0e2d2c0a98b1706a227a43f384f70d3a2b0c039824b0262035407480ab2c76506203cc5270ace15e4480893b11fe4bdc46088fd248604a427280eb15d22bb43d486690f9a1ca41728ae700f22ac2172c53d2956127455840eb82a6149c2b38579120224ec82584c7161d02b60a585270ace0b4c2bc88fb11fa23fc95c924311824bdc2728153015a2bc45a987a9162e181c1a889e916961f9c27b84f30d3a396cb5f8b3500ea4c041f280e9073a13540ba895b2d8502b6169814b02a6139429385670af2240449d8907107a23fc46088fd248623ec95c803902520a841b184a305ca2b8c57687a921960bcc1a082e7048e2ac403980e301ae02ac0568ae70c2a3a241f48aeb083651ba056c08d133e2684251842707a650944788aeb1b8e02b407680eb25410bce3d4899f1342128c29385670af2241c41e88ff25ee230447d92b92f4e1f9cb9284f70ed61da434e869f15d623bc20d96bf11222b9c991918705e50b9e09484e505ca2bb429385670af223fc97b88c1026a0e341738ae700ea049c558808704b2185403c8f011dfd0b9e2728aed0ee604d4558853d07a61ea42b385270af223f492190cb0946240449d8907107a188c213807301c6096406b808d284a23c435e8aeb2d921a8c8d4913a85cb128c0a985270ace15e4480893b120e20f447f88c111f64ae412987a92096181c588841b284a2c348c38ab4829717bc169814b27d629445248a3f0d4a131c49a893f25724b9ca2984ed2ab1052e094814b14a228fc35282530f52128c2b3971d0c0e23ec47f89071202292c95c88c1107a24ec20d942528a6291c276918714750b4e01c812916b62d7c2b384a305a6294c901890112762bcc1299411098e181c5a18b4d284a18f2169cb5f16b605e417d8b5515e629bc47d92b910024fdc2cd8b18837f1aec63f8495191105fe44793f682971dcc0bc8be3065a052c0b94153825204d41aa972b0252048409a835502ce571495492dd1a8e048c42497a482570b4c70a403980722d7401c815302f229540958b45240223fc97b88fb25721d943bd94c3299203a48c18ac6825700e43b28427025605fc345975518922d3c59c944715e905fe4e989d70a4a2d84b6784a311f6240457a92b91276139a095c0390eca1dec5ab920911f60cbc95c94c2807304a4095803902a605fc0bc8a4f037e58143948b150eca2bbc4f4897712164bdc1a78ac0837f24c4173417f8072054c0bc8a4f299203a40878b512a4253e201cc12b025214949ed88ff12164bdc0bf81bf00725814394834f2bfe505a01cc31100721eb429293db11fa159ca0b908705ca2bb21a7c2ef289e382a188c0390256159c8438ae8807306fc0a98179025605fc29293db11fe242c2b3877b02520d8c58790a30d8600e4b02872926820bbc55a40398a4a4f6c47d92b9286a505c3b287a9135e26b447f890b11fa490c31192e70ace1dec58983790e661cd493493370f9a1dfc01c83370cca17ac38e94ae837f054c0bc812b02fe159c0df42e5a48610a4188895082ff14940a993db11fe4bdc0bc94c901d2043c934837e8257054c0bc82e502fe59440879543149e2c54599812b2eaa2d243f58aee82572d64095861109422bbc49c941082ff0b940a981790ef62a9c5a887a902fe25d4197893127f90cbe0948121026a0d540b392dd04e621240fc81f7065e4b3c3dd834f04be261cb60880c869f04a41aa816704e6)) (q (ReplayFast.packedGroup 6 0x56c56588ff12164ee4557417d95be0d04179415b8222158c28d849f0aee23f4311916b02222b340ad90d515b9044656c811104c22b3c0be8bdb05ce098c399856b065e03a43b2948910890cbe56c826110962b3a173cad904c22b3c3fe8adc84cb0ba417c8f1e84c32b64173832f02f62b7413082650ff24ca4043426595b20cbc70182e715ba098419f8acd02221ea456d825b20722b2c3b981670a720d8c2b782f904ca2abc1748dd312ca37e40ba433f95b20cbc70181110f520cd41a39033155d098629c8e0306c6044419f87f92f9a5024257932915a62b5456883c10a5601d46688b91159613943b98ad726aa492c1309348867f380c08887a915b6096c81c8acb15b6096c701836305f209945eb8aae865f2b641978111066a5534566432f82ee0cbc56c8bdb07a604443d482e70ade28f456e8539251e354c41a8acb27ea1dcc4b2432f95b20cfc1978ac8867f044419a810125a6059c566432f869a2b641738363269a0d7c56e923904ca346c89942e785ce0bb456c811104c64daca7a42e795b20b9c9b48a3c85cf2b645668111068e0cd4173432d85fe150408f810109ca5f9456b832d0e521d44b408ade865b0a7c65094aa86230bac55743018c4645aa158c5272a66046416f903d05624e7c1b98137067a225c67242f38ace51d2173c1112672098a172c48d0a4e117495942d3891a0d3430385470a8a4a34279946c84c72b5c131817b0537040c0bb426384c62b3c088829b1479098e131817d17b5098e1318a3d02222b6c169852f02221ffcaf4858715a612bc56a8e6315910b4e567829b85da4d64564426382221844250876514b22b220bcc24702f205fa033c0670349097e0c794e8849b3d140e091028403360c73a81db19a906febab916323e61b5c8f441ab8356453c8ac86c722b506ae0d586d10d96457a0d5d00722a105fe6a686cf0daa47b20bcc6cd0dae47920a9c153018203247ca41539ffa033c7a8414b9eba43fc9618ece827b107422641078a6a041cb2f41358f523302099c5670f5225b43e641318902381c35189350db104a69bd821881c74d840ba4097a49e3c5a01cc5c90971006e01c80e30fe2006c09a8129012e0df43a8899b1aea083c0a94097803605e407187fd00721fc409a838d02621dcc04b875108ae5e8404492572ed213ec29e813d00f25a947a0413182520d82096c5570aa2540c9d64129807229a4071c01b02fa038a075d3ad2a95038e0758b5b01d6006c0bc803901c604a412f94c11632294c579904b16bd04a6075801b02f200e407194c114a62bcc4e889cd1632412c5af87f50d121a04692952b26424eb4394956f16aa0c0c5b38b43092246cc8d140eb803605e401c80e301d6530449881290fea3494a9593210e521e9c5538a4f1582508c3b282ef279104a65778b1516b22b044d38a4e81d700e409a852501d61fd4a7b8d252a564c841a0956f0f4e0c0c2bc95e511f503ae07180392982006c0bc836301d60e445788b17205a052c84340eb8eca1494b67812d11f657fcb098ab081c704cc0988b07026203ac01c8a4116062b840948b0501c62aca0a9d30d2aed052e2b18b52826304c4099c17d003504c601c8131025204cc5af8b5b15e6149c0a54133807204a4098813502a62bbc5ac888b026637aa0a9c039026214b4094815315e23dd45614153826214b4aeb8ab102974e3cb67413181d600e45298a4f0a4a04c4094c7f5025104c6528935d21f104a609a94f72ffa0d82075c179003700e400d87f1026a40841c980eb10b635946b18d7504c62e64682868d0e8606aa075c1350072006c3f89621071d006e09a8039204204a4075813116b615bcb05931928521fdca71801b09f6140428183f3010e248c31e8f44826336cc5ad40eb807204a409a902102622d642b7960b263250a46d987f71aee538c00d84fb0a02140c1f9938b010e4d8c0758384826300e409a8d51026215bcb05931928521fdca71801b09f6140428183f3010e184c1c3413182523544527954d15de24c43b2942712ee242c560812b8a5a3a7a094c135007240846a3812915e62d7c09588fb25724fdcaa68b188257128c4e6920314de294c5aa8301111904a62b9813520420d8c3b2954d02520e445788b170d220c040b989e929362d4c4bd847b2eb104a6aa68d51025a0cfc1a0812915c64d0c51f41298eca04a4a13897b25ce480c0958301149904b63b2812d147e0bbc95d412d894609340718351148504ae3b28525147e29242b288e481c7480c480893b11fe21ac25193bd01c608fc5e941298d4a1d9429284a30ac629bc4728901068224ec9de833e80f304b40df403980f204d401c817d23fe1ff45b18b6115ea094c3528129168a126c0958e45167233d4294963906820d4449f833f1636231485481671c9a5872095c079007205f43fe813523fe04a45a28b6115ea1a941298b63169e02e435e80af11c22f7c7f9412995ea4efcaa68cf506a22c6a075c2ef282901e609a803923fe04a40be8d4722021ff42b7934d0242442c09580eb00f2091c00d807302622bcc5a18b5f139a417435288d702fe126c334802912b218f431d8087169a2c6474d8cc5079e0f14b5141318a5a0bbc0988af11682398c5a58e452f6d04c63b286130f0a1e1c4aa92b9286a1a945758e45113901e6094803902fa1ff409a91ff2216) (q (ReplayFast.packedGroup 6 0xc460ff83112d0a264419dc2ed26b10c461a981fe84070c0440241ff865a009451c801b072e34a46c8898f0a3228c42b391d50e520c0450393db11fa490c96d8e5113f50096274801b9a8e0cec012801a83a71a2c088401b80360cb419d839b06020c440e981ff1412281c50089ff0e6612444fe8203067e606a101c01b060207fc504832d140e280439981d313fe16dc2d387610b661a4c40592f5140907fe4d181d300360cec1cb839b0732080c0ff8a2d1446093c6aa847911ce587ca1086f32692286a0ffc1ff062214949ed835391f64ae41a8c34d27f90cfe34e8311264a126418842058cda4d2a101c5b30b5e1ae418881ff0a4a0dfc00d8bef08f615dc47d92b904065fac51b4203865a006c180831106fe07fc2928bef08f615dc47d92b91016169c0e985b30d2616dc3b089f10406263451442038a4a2fbc23d857711f64ae41cb873323ba47e4101898d143d080e83d80ab17de11ec21c857a83ff074c188832d003628ac51c8a210a3607fc51a955906a223ea0ffc311065a28ac28d81d31442006c51c833b073612649ed88fb120e4ae441e81ff20f6606c0558a192e3e278a0ffc69d0f520d343f341d393ee5c043318427065a005c1cd83531782074c0ff833f146907fe2db832d0b4e006c3b085af0c660c0440589db23e9074e23d85a70b5e0cb431983010036202c188837f06760e5c2d984cb04060cfc292820507c646d48ec8fa9006e15dc6d1890112765b5c34e81d320f644740ff91cf06ce3464504437f8036158c2b38a2c867f0c44196801b0602281c64a8a1904b65c1c4f14311865a006c180833f146225cc2db85a70ec2202c18883530c7635048fa433f93ee0c42197d75502210c46196801b0602289c5188973140616dc2d38761143a0c444d1824f067e0cbc402833b072e4774217839f23d612b450a433f865a006c18085b70b4e1d841bf833f22c90dfe1968804865f0cb400d83010b6e169c3b0880523f10c4650e832d1462006c4b98a33060216dc2d387610b6628bc349880b25e9081600d861107c5080e00d832d13ca28d2013c6f10429006e19d801b1a8e0096257902e8037006c4fa832d13a226d44e089b12fde271200dc9f5002e009c012801f00360814188801b0b66169c101832f0d2d080e00d8202847308e4924437d99b23eba197c33b07360e64197432d8676005c00f832d0602351c1be837f01060e041c28a15140601d41c384a908922fbc4d186e707110e1e1c08385143a0e141be83810602351c1bf8a15065a005c00f8083070e0604b084387940601d424a83870e0e268c1c4c24f03023aca1c3cbef1e821bc44d1824f1df90e169848d4687030c042b9832d002e007c6a3837f01060df41c081812c2226da1c0c8551a8d0dfe19d83970d590df6196898486f35e84088435587b23cba1a9c33b072e0e6ca7e4351a57226321a7c7a920710cbe8178d55065e11e219fc6ff0dce2fba197c6e50de60852101c32f0b6600941018216865f169c00b8820842b0854088432d8a820cec1cb801707360e64012801f060a04046a380b3205e29ecb0f84790dd656dc042923c86230cec6a384a9205d0c1e4f883018036044210bc21702210bf629288812d090bce3aa907f053d056e96093da822304440ad8ad709ca2b741798adf282e043ca6495b285e70bcc567815b15ae139456e8111117a4c84a0f8a3d0fea2b4456d91bd2cf10bce0ad8ad7021e04442b9836305e62b7c45e88b885e704440ad8ad709ca2b749b5941685cf3fec157950c84c714946a5415b82b60b9caa6415b959a098c0ad8acf0222158c790426382b62b3c088851b0ac615e447d88fd2572490c566939f04c60cb45654263959a044428d85630af223ec95c939f147a098c56542e785ce044428d85630af223fc485815b159e1ca41798add0eca0c443c142f38ea20bf4173c2f305ce044428d85630af223f4921815b159e4cfc566832d1e410bf6088815b159e2b7c17382f3023e146c2b1857911fa490c31184d10e525a04a8080e9159a09cc17b8e150bc60bf456e96d9282e0d045f342fd823e326cbf242f382b62b3c17981110a36158c2bc890711562b2cb7d8aae85e70d2c56542b18a36158c2bc8907115623fc97b88fb257222241a5876d05621fa2173c11102b65192131c11102b62b3c2b1851b0af223ec95c8dad15ba26644ce8347120e22ac55782e910ca0dcc19a915515be1f6456d426185d235220adc4d106c655c40ad417d8a36158c65f415b82fa044428d856302b62b6c251857711f623f4311916b04c1056e0be815b15a20bf456e81110a36158c13188fd0c4645ac5669087159105f6aa6817c84c74824088417d959a05f4287811082fb05f40888b05179248243d9815b1796134447d92b9178a27a41a8959d0eca1f9c5e68bd10d3a12b43fd853d0c6229ecb5f8709105649720bec1110a36158c0be8bc9094615dc47d92b91ec105f6566876d0222146c2b188f682b7098c088856302b615d447d92b902fa2b22131c2630222146c2b1815b0aea0c0447e42638222158c0ad857511f6098656492b927ee2b320becdeb1595056e0be815b147905f60be81110ac652fa0bec3d315b6056c56e87fb155e021c5338ec482b72b6c088851b093e056c565876d04c22b743fd8307216605f41c742618222158c28d849f0aee) (ReplayFast.packedGroup 6 0x21241a680ad1002228495c97d50fce1ea45b14801869a4c9a056c4af208215bc16d8a7f04e602b4a3084b90fff067c10c4735a0821cd4713875f0e96097a39aca3f0e6a2bca121c4af0486160c239954d2bd9090e257940908ee1a7491b823d0ffe090c1a691cd2016030c7d047ff8a7628fc29785370e6a30446078c1d00ea12541cf94371e811cd61768af50a862bb2121c4af08ee11cc211972906c60d7c1a0823d0a761a740f5873514aa093c3d487e7249225e416d88790486578239ac341095e08f491b847308ee502429b852f0d3a157439a82470dce05d4c0f91db0ffe0bb4a7847ffa4921ea45a24735868214bc29b8e850ffe1cd41278b6a8fff0bb439ad3b5049e453211ec4af0fe6161c3f584ff0d6a240c11e41ab83561cd2085c10b01f600a23fec12106111fee368820d2b791fde13983088feb2e7c24a8ba089830c14260401f81f6042c00f47f19f263c4406691848da3177c36847eba9a211da1d0c4af031e07e496783e30a8a179c10c87030dda0e842c347d987621142135d28b103e09ac13680090b3a07ca1bbc78506ee03c23dbce6d1cd615823c9ccab195215823c3c5012dc91e161bb8a8c825b17cc09647838a4a1df46d095588f0309cc17b82968eb3047c17f87730a820b5a3aac77306fd1d3e02b8c3088c7586405c84233036118a3a3c7250f7d1d16a88965d105648b20e8c1d11dfd1d0e06480c31d1906ae06381aa8e6b5bf40688a608e63431439881db21811cc60f090c48e57416c7b280c11f711c76395871d18a51cae24c849b16b11c76395871d2d7e128c62f471d8e3a319a395cb5918ba5afc38ec4a3091e319209ac52502691b5e3dc82aa83570ddcb7e80bf1f0905fe36f957b0af905e60d581790da605fa368c5d90e191aee2e183d90bd622c234bc39d0d233cfcb64468f82ce0f8a346d07f0eaa0a62345d2dd03ee0f12344c75124310bee17d8b59269a294217dc68916a6294417d97e116c21a2ca0b8b5e8d175944b12468981c62942342d32109ca2022071c30101c62c9a1c1c76f0ee20a7e1cd838b0fbd038e14f8db905022d6407183832e1a038c5af8685188e36b44bd932125ce482459e46858aca589458b849904c50e0e62f939718e5038e08080e285034e0c080939b060a0a02088c7ef0705038e071811084bf097c08840ad815a0442094c129022119fe39881108cfb5c24088426984d2044233dd519022119de93281108ce339fc088466d974a0442210c421022109de13b81108ccb485c088463d99ee044231bd7fd022112a6254811081cf039c088449d893a0442246c48d0221055e0ab8110820b04140884633a676044230dd531022117beb4e81108b77253c0884429885204422dbcd39022116cea4581108b5f5b1408845a7ac9604422cdd51702210e2e1c581108af719fc08845778cfa0442107c20f022106760ce8110841b0834088420984120442105c20b022107e60fc81108aeb19ec0884219843204422a8c68f0221152634681108a8b1a14088419f833e0442108c211022107de0fb81108a335b4408843b18d2204421c1d4410a5e4dbc3a795970e8e14643ed87e1008e1edc22394b307060ec2075c0eb0221146685887591abd143e0c8818b02020c1414b450b85d648ba27cd6db02210d261a48cca853f354408893a9053d0d4e22487a0853f0d8c0bd88070a1e2024b878b5309f2241c455850b160a544c17f811f0a82585408089690ea20bccb628bd5053e0b141a985488a1f05ec1b18807101213e448388ab0a82271c2858b052a26047c17f810112d21d441798bd5053e005c50587de8a170d2cb7d8ac289f30d8c0bd8b5910124824b878b5289d309cc14c44e78bf22ab2096c65b0711005e00b812c81d7005c075425f802e097a056c01701590e0e00b83828637005c18d44cb802e4f82117c017045d130600b94928973005ca1f44a9802e3732073c01701cd127600b93d8891b005ca264487802e3e9222ec01711a9115e00b88288893005c9794429802e531a20ac0170ced0fce00b96e087cb005c98943e3802e5aea13ec01704f909e600b8278878b005c4ac439b802e4eb21ccc01727950e5e00b92e081ef005c07b40fd802e03f21c9c01710190e4600b9282871f005c914438d802e10521c5c017241d0e2600b85ba8053005c01443878c4627621c2c2ef05a1075e0eb838503b2076c78f4385a6f243420b5c01702d50e061e9863686ff15043d043539bba4f0469e41fd916a07f219fcdc316390cb6490841286231a240884307a6c20442109c6ff042d07feaf3811080f3084c08840258f725aa200fc017031e4f9a00dc0170fc25a6429c9794802f0094180801b072e34a44c78181002e007c6c88531010601e44c289b710aa584203cc01b072e34a400d898f0b4e0c1c18081ff00360cb42d7880b06223644298833f00f218cc2608a1b2bc628da19fc01b065a0e5c00b85af0b4e007c28c8531010601e431984c123c6475c7a08bef1a820f7c34e8a0d142e096c1024311865a0c0440585a7060e16cc349801b1412280c4ff8a0527aa34742604307860207fc00d898f13ee0c1cb80866306a60c445048a0317162812188c01b131e35744d18311067d0d4e180801b1b22263c6ae89a30a6227f41888a1a867f27dc00d8d910a62263c6ae81ff1326286c51994ef146d)))) (q (q (ReplayFast.packedGroup 6 0x59c27f857f0a6e160c1218aab08e61b8cb8d8079033e0f8a121c0b9010e090a166c55b0f4e1fe40bd81670076019c37e86f10e0e410432d82cd09fe14dc297858308e2138405c84b529f63ee47db842f1f7512d612384b48cb70d0496e8d08859b1c1c82082470f4e0b3425ad42312fa22ac9c894a106e50b3638386f10dfa1fe40bd803b059a12d4195855b2e762f3c1448216896b02e4a7d900909062d32166c7070b121bc4123855b0ff200ec0a38475057253ec5a6870720821bc43fc803b09063ff480986af147e0ba45c142b986c60d7c16d82b906e60efc45088cf29f6594c5a6417b8ff21fcc01d97c3045205ec1b18b1916c60f1419a849506ba4a8a0bdc76502f62954521856d066a39245dc8eee82f70bb40bd8d671a7648ba0bdc2ed163605eca7a896283fb0b34108417b8eca2e049fe403b80ce12d41b186c30cb6049c820817b2b1e1bbc37d870726c604049a6936904ba0d6c6bd908b211a42148118641007607f4652908f052240d232dc067096a2cf43f987f916862d1452482ed29ea18ce1a68ae8896b1fcc3fc80672f862ba4b288e270e522d0c1a68765168a292458782ed066a209222ac74b07110f463718214878b0cb425b94092b1e294c1e280ad158a2bcc1a6824f06c61ea4174903324920cd434e8b193036059c9c643c594a61ea45a68ac504aa0ba4a1d8af2865b019c1968db9166e4bec5968b2f078a2bec1a5876d1cde2b9a1e2ca4705f2021c55c96a505d23c7a19dc25500e63c0a196c7f9166d0ca603a8f3285c7272453f8b8905c62a4a166c6fd042d0afe66d8af480cf12d482080668347292c19d8aea80cf019c29b852f096a068c2c1832f0c66074c134841d08a2011cbc783bb0e12168436042bb8bf2397a120cb9517620cd45cf41a3ad2218ca033cf672f9a12d4361856f260a0cbc31981d30cda09a42aa855b0aba1074228806703160a2414a828f021e03ec085894b0576068c05c824128ce203c15f866504120ccc1ae82cf065209747c98a9124bd0aee25a81d308a2019c134810f1296062c336810b01f60a3c14a8633083a15742ad8555065e4c147b397cd0d8615bc05c824128ce016c02c865b065251246ad424183161c0c1f982152892081c1af8cec80cf12d413481d308a2011c319841d0cda0cbc9828f672f9a211c21386c30432085c38186f1031e02e410382bb059a09043fe830900ce00a495b82a1009a0f141968f791dc202fc7eb43c59ede3b3405f8fc6865b095c39590028483085c0c78455065a196c1e287350bda070c2e28dbd10c25a9447c8240878b3a8c74780c31e290cb60238329021e03ec13992b7209d0b362aa856f2bee0cb416683c5259e0b241e8445588aa1a6474e8fcf1f920f8436846998d323a2c0618ece8d33031c48e44559da23f2c06390da80cf0c2c05c8217031e011c07485550ade0b6c3fe8309052600a495b82a1021e013403383bb0b7a115438f86990e575a9474b80c31e711c7e05c871f04ae1cac30b81db29f62492395c0b9032e21741de833d0e5633e4a7d94f916f91cae7ef87c71fb9095e0e182568e3f02e438f872b1d3a0f847e4472b8e5608fc6a18cf88e57295c57a8ed30f8e3b5a38fcf6b1f82030c85b44558172115434c8ab9124a076c0e78fc08da33f047e68e9d039e372a34ccfdb1d5240646808fca88ab1a640a58d4308aa2cba15dc633083a19b40e982170432081c19784b52d1202e4982870304d2114402385551ece5f3442386c30ade021c6fc805b101e0f4c1d6871f0da20a1418482bb259d1b4636882988e3f1c7c9ff46d1842e081c18f827d06521b4439587359f2e462c0618ffe8e57196c17895391bd11b467b690cd01863f1232dcf771faa030c8784329971229fc4e4832888d7367c6d287c71b2511a62ab85550f6e23d471643a19e523d2c3e38f4686ef318c24a8c5886530b8c48f415382a63dfc7f380c322510b6639582d91e9a033c7d942d981925e12121cdc920b63ee40628ebc847b31646318c6d17521e7ca09415d835603c41bb823c815b02b4257809b02ba57b496c961908d60cbc12185372ca23b72121c15d2bda12bc056809b05b258640c7824320825a9463b4243ad2202cc02f961908d60cbc236855525f60d8c257856f0b061cf4121835f29ca12e43ba84290da20862121d04104850b6605684af01360574af6961925f64104b48814704874b3c1b187f704e611a20aec56f095e02b404d832f25f6410412198132bba0b640b3832302ba49ac378856102ea586496c94412cb2161c19483b70f0e0e84149846994fe34243f842d9895e02b40c7865b2bba059c1f185450ffd090e2579595015a026c97d904109f614142ab85590b0e50f423885a72c321bc4374974f0d3a1cd4965824f2d4a1e4a11ec7431d4102b605683cf09fe12bc0c78587047a1bc4121423d895e02b427f8587079e063c11e86e3048711d42ae8423021605d211ec23d015a090c1e384af09fe161c37492fb079a1fec10c4243895e13fc2c392fb20820f341e385050a22144c1b1856f0e1a1a74234889b010e090c0b383230e6a158419482d914fe0c2450996012249090e82083c7010e196c28285110a260d8c2b7835d21421d1c16c825d14fe0c243f840ad847a12bc23984770d3a1ad412185870de21b8c257855d2bda502439a8555031e) (q (ReplayFast.packedGroup 6 0x33ac6778d03082a0c4c3be8c5088fb141c28482d509f61e847308e0f1bf6366472e87c7054a1df461c445f8a0e13ec3d08e291c7238247168cf31b2610e43be81cd17690b965bd828f1c2e0a247008d9f054a141c28482d5052a13ec3d08c071cd60b945c7445d86d6077c5c944578602297221fc2591751108620a84391cc21f1c714441599e61f1c6864039812200e21f9c3e3096212cc0c585590aaa133428285070a1213ec180844f076212740ba8101051e0a54144841508221e8411883f2882b141c28485f90c520fce16a880b05c638821f1c55508950f460f18484878b11cc23a83cd0de21ae21cccaef015e2d221c2c1011b290d8e407808085cb385c0e68d9e842746040e690f683d301140bb41e7a3623c9c0f1918083cb05dc0b9803f071d06be01e81d90709060e1c7817282df084c10841378e0a1bdc10c41178d5e0b9208ac1db1b01003617f800c81db1f6c08a87e081630d2c1b988a111524ae4973950d253d01e63a9932c801b15043f684573052168c2d880788017049c035836305d20dcc45088a511524ae497b92e7025e03a400684ef09ee1f942a38579001650c43d98b1480170ba41b988a12572229497b800d09ee1f943d9806b025e03a4485800b025602c2005c2e906e6228495c88a525ee003427b87e50f6601ac09780e9001602c601d94c9162d002e174837311424ae4452886b00d64bdc09780e91146003427784f70232045c3f285470f5e1fa432393fb114e20ec31181272a52509c350839901da05bc26b81830e7204dc4a4800b253620dc0d780b103ce1b2c06a41838b9e17040f441378e7204dc4a481e5030623ca0b7c647072a05bc2e1813703ca060c4798857258905be1ca81e903ce174409bc869035d003603582e9025e03a4093884f026e4e9c27685210fd24fec1e8816f010e003401d8b52801b37041fe9441001a2d84a038b5e82df149c290812716b20f8c34e816f078a1abc60d8c2326de30820b7d81b26ca157402b816f2b622a7c02186ad19250f8e6408c8326de31ea1e8c4ed0fd24fec2938521024e54a4a138399078a149c2908127010e0f441fe886318350f46043869d06c6529c2ae818102dd0f166468c9126de323a1ccc69d010e0e6404383d1280e2d541e28b4c87a3021c5ab8b4f078b25acad8921c87330ff42558dc1168d0e1636586ba86cf510c3424353a08a0d4a00dc7ef00350cee2b58384865b128485442d188f61e12166c0c70e850ae62b582d0856f0c041af4277807a4eba096c18f025909962ba842084870e3c2b040e785ee039a11cc30104ed068e286848682f7237ca6e88df11962364467839f0ad210fc05f847c822b1ed420a4079882a0e6c3ee406f82ce326201dc03b001a36e4994808700ce28ecb418a472d4a38fc7a086f3095e3d2452586af147d00ee0068db92652021c01d80672d4a01bc5638abb15721a0499083b52c862afa037c00d1b724ca4b52806f00f2021c033833b022a2cb42418f410de63d243578ae6822b00346dc932900765a940438255067601bc03c848908be3d0438286ff1e8a185c57a87e10ea22bca04ac2e92ce101be0068db926525a9400684af28824bec6dc9329010e00ec1b1806700de3cdc9da82ed1e3e0c2404a961d1689025625785870a0614042d386370d020d74b50845c80f3003401d8079157a09545a78b4d0c6e142c5884079807614e45a789bd073100ee01d800d26521dec19692fb1b72019c03c8ae9049e292422f8b3a80f300ec00693290ef60cb46dc8079069a28fc03a809480f30034994803b0ef60cb497d87a91b7201e451f8d61149501e601d87a9001a4ca43bd832d281214e497d8db900ce15bc03a8079012b025408a816184aa2ac208ac0871e0502563d4824720722ac4043826515c101e603a80b906c6093c6b0903915fe021c55e8cd31e063cc475582e90e0a0d7415b8853047100ee3d4800d265236e4033803b065a2bcc5a18a5318320d346b08495169a12bcb89406facba5204c0f83b7076a085c00894c919b900ee00693291b72019c01d8a47147e29241a88e6312ea068c31184af25c65104526403b8eca0bb46b3935915c62ba457396511c6e2bb2006c2cd0f5201e405687f9007600345a683c525be2bca006c2cd00f202b43f9817b00760ae43b2856d0f52063c0b3830b1cc6120c0fb89a1133e4da44248a3f048625544ab895d12be233c95c97ab248620ec1618dd927f62b840908029009a0f442788115293e003427a80952ca50036241856d0f52058440b86a9001a1f3c053806f06ce035a1e8ce0b15610b3603c80ad0ff21fcc01d8b63169e2bd43b2834d1cdd01e61b1817b02ce32640bd855b0f760b3403c84af2b2a0f44b8d842904290f4603c84af0ab60b341e8847485732d3c9b481a280f31fcc0bd80790f4e4da432d942312ee242c12182b903462d3a15cc7651cde00ea121c765147e2bd4b1f93531c5e2bb203cc17b26d20b343fc8079095e161405c94fb06423eca03cc2430ff205ec01d865b059a01e415c8321849e2bca15cc0b929f61eec3de830b06c61b0c7f68fe91fc21254241832106be0ae45128aa318f23f941508fe707e609ac1748fef122a188203cc17b059a1eec3de855b02ce565425a84750dc601e40c583e2896b5654b8d83e387c610a40cf8078848705ec16687bd0ab6) (ReplayFast.packedGroup 6 0x8767238e4f0d8a392a10dd6570ac1043608681768307060c07f817683e714e498341ef919a0e2a0f6c7f30fc1078e01d80d883bb0be433941c59f7e030c7b441b18ee614e43d141ada2fa039e3e48f9081c3150426040dfa1be42f40e78ed8814707340f18ec680ab1564407838e80a315043b9811f2fca5c8413987811a16010402d80e6809f19e467d8d07085e33fa022c04f00a21f040228049099252040c584cd0a0e142427d830100aa028c223891103a6127400380df08062dec14a82890f42038417282d5064d03862ac84cf00b617f401496dd2b62050cb3d880b1c7a399c6f78e2106d61c7206fc0450146244400384c92902062c266849d088e01542ac850509f6104c53685f902ea141c284828905aa0a92051c045060201443e084c9290217942aa850709f621fc226867d09622dec14a87a11016037c051800480ab011418084c92902155402a40df899a13243b08e8281471f1c73e40518362013c028828916f5014626480452902028c0e985570a320c040288249087e0f5a051c4c9008a52042ab8519060201442aa850709f621fc226867d0f420ff4258880b19a6032c6884051808a014426494810ab2155c18085190146374c6eb8dcf1bce08340d640a3899252042ab85190ab2141c27d8dbf041238c4700887f000e0ccc3d08c0706263142028c3010cc6011426494810aaa014402ac67d04cd014618085570fbe132402294810aaa141c27d8def10fe113433e87a10962202a022c3f316f60a3c14a830100aa014402280df01463774bf680e10872339a0d6c00706660c4c61e8b9d067a0b74135889481c3318c5db82e902022a82051c3f316f60a3c14a805500a2011406f86630ab2028c07081df03ba0714234846b0bf259041518cce81c3028c028804506022dec14a83f301c210845d040e181460f4c1f98b7b051e0a5402a8051008a037c1b58e290b92108420a88f1019e023412d8e2b1a4e02e42568bb281470fcc5bd828f052a0154028804501be0c04070836b1c5233cc21c80a281c3198c6318ba903be07740708cfb1cba32f4204867881c310bc21c8cff1a06102464b40df860238246e98e0f1c3e1f1c677843918c6028e12a8bb680a301545bd8289052a0a3c1e9818b0aae133426187c10fbe0e2c10685e9000e061c0288e091ba6383c70f8df319de0e542e687190626024401b833d113222544429277129a2434945826b04e20e9c39c864d0c9607b406f80e109a61d9c475821d04364e22028c55716f60a2414a87df031613341c5828f00a2141c28482d50602028c314832681470c0428384fb0f420c9a028c55716f60a543ef818b099a0e2c28284fb0bf20d62022c05506022dec1448295051e1324283850900a20b540228007041a38c473d8de71c2e0dac05193dd19c2077c0ee8e6b2c5a3322051c055008a001c1068de716f60a3c70b8e3106d60a5473d85070a120a2402882d5060213243438e77014633840ef84e71cd5028e02a8045000e08346f38b7b051e385c718836b05120144283850905aa0c0414a84fb0f4218a44f396411a62332411681dd16e90116283850916f60a3c144805105aa0a8402a819f052a0fcc1e9818b014601147048e1f1c2e37cc38c8313090a09b453688871c3621cc0f740a39bda37746eb8dcf1bce1c642e6831304d609b467388af110e024401b83a510e610c40f98def1bbe18fc137404596f60a242838509051e014416a8295008a141427d8221014610440d68230814707ac283850905aa15642aa84cf0bf24abc051831b08bd088628382a10602011426484fb06d60884702847d0f4237f40ef8ce088fb07ac283850905aa15642aa84cf0bf24abc051831b08f908861b5831304d62fb2028c0510442001a028c05506022dec144828f041a38c46f38e171c020dac24380511b3d121e28284fb197658cc20844858a0a13ec208805b1bf2353a110c18b07e62dec147829505120154110850509f632ec1ac447d995a0314691445f996e031469343598822040411842218602141c27d82210f420b94193c10105c50b9628384fb0f42155c2ac81eb066613247048dd31c3e384c6f98d8f062607245cb8b9d0e662e6a110c1eb042a0c0453682a508120b946778dd31c1e387c6f98d8f1c3602441ca85cd0e321924955887704410b9619382e506b2117c66f42e58aae15640f583331b9e362418982e488bf155c2ac81eb06660dac1ac8d8d1b32366c189843118750d661b5821b038a2dd2193cdd706b233ca152c45f054a375c6798d93196e0c9c71a445f99de374c6c78cb31c360c9e04881c7064d0a9618082a508be33aa152c5570ab207ac1998313054a0dac6c482e4854b2e4c6138d89054a0774651445f9b9e032c65642e5970e309c174810114f101560cf830116f60a2414a828f07e60f4c0c585590aae141c2848209041e001c19987df05ca015416a845f1c62385c7008d071b3e0c4c1528c2b170e19e40e58409199101562fc80551939117e22f8e29007233ca22fc5070a120b5422f847d0f8e121c01c8ceb090a337a243cdfb1b32121618982a5185911f673080391a19117e67780391c1d0b965bd82950aae083c3ef8559051208241998007051e0fcc1e9847d08be0b9223ec50509f6102c2088b7b0602016c6fc923f1ac5117e28384fb0f42117c23e80391a1a))) (q (ReplayFast.packedGroup 6 0xe459c433f96720c04128833f001a0904401955f09ce2cdc5868b2d1c922cc219fc24104a22ce459a833f09ce2c34596834725d50cfe29c800d09ce59f401c42519672139c19f835b08d6090459983351882139461f920911f64ae4128446b89ce321c19a8c4286b70c041208807001a420a120c46b09ca139c01d8b3308d60d6c12384c1187e2ff42b1851b069a5a3c18084e708d613045fe834d00762ccc61f851b188a00341208e712b46244c6148d6b1505130659c84e7068e00ec599846b06b6091c19a8e8088d70c0400684e700760cfc4028c870982310a1adc301001a139c2358d6b060a0d6c6bd446b89ce00ec599850909ca003428594ff0a1a2a0c2358c2905f241541748b948a1b2ce4273803b16660d1ca7f967e8a17139c61f8a11141e31f49498a96801b0034284c4e7049e09545bb44f781963e62267c24f1819121634592a8801b2b9c242800d2e1a291a242c00d090a139c27b8b3300765e7c59a8b390d4a139c1a687a9099e492227bc4e7090a13945989209120e22ac4898ab884a326345fe400d84a25f0c5998b0d09ee2cc4904800d11f62cd4280d2b927ee2b9a27bc4e50909003627383472f862ccc242850f0a36158cb3f8f5f1672003457d42518602139c586825109ee2cd2128c7b3148e1214273903915f613945988ae727ee09444bd833525ce2ce490497971665006e3a89045003513de01d8180890b139c27b8485096b12d427340858076021227bc4f709ce291c59b97c3067d13de27b84e7166e4d5c58644f789ce13c424284f12f86291c57384e71c822cda278c301276d13be33587370265139e1808b1c89c30ec422644d3950639045fe44cf85d22ae2261c10100a112d659b833f9666370c0b48245ace62ae2069c301030102be0c0954c8073130c599803b0f522cd401c825115cd00e619f8b3709862ccc597803b166a1a8c3d48539096a2bec3b98335161a059c13984e505f221243468ae71b8602e435e825b17c2123c1dd80af201a413441c80d300720912261cb2f05a62b9a260c335210512d659784b516663964ba644b5af86291c8b7848580762cd219fc4851666505c180833e890f1ccc09ad4170a4a159c09a8365116d12162428b2f090e0bb4598803b0a861a8c59a4485890a121ebe18a46890b0bb4296852f165e00ec59a86a31c1a043ca56446b85be02c2234c5851e510c26180830885ab0c0416a84991db50d5eaf68214863b1ca434b42b585d24f3a141c30117f5099e0ca92312da503e608d80f902b109761a397932df508de61197c314ed084e0c5818f09f107ee09d817483eb0e6c3ed41f186020d5a0f3c55f02e5078604d9812839f3eac80e80bf1e8d071e89e94871f3906a620f9634832b106cb7b418983220a720c3c341065609720a4c2e31e3d036e16f887a81770c7419b406d8ec24ffc271402f806a4fb2016c02f227200b40369004805b02ec0179139005a46dc0a48dff01b505260178214817711a4017c301005d0216be18a50805f00b48db82670de246ea016c0bb235600b40178e311c663e6c0a480cf019a44e4793907d0412065402080570312051c88895b1010a46048ce8649012214fc09f823703e24e9443890f710ce06a20a4cf9b017646ac061900481b707ec79340bb81763c9c24281fb227102ee24282151f36121489c921501824012016c02d200a02ec7cd80c3090a46aa05dc02d200a44e4036c0c11f3500b605d8f27005a071c89c402d805e02ec793802d13ce43dc0e591810a660522016c0bb1e4e00bc7cd802d2362079c0e790f72512551c1419111233a45a419590e9030e1924048828f046e07d44f7902900da036c43840bb805e38c471982b51f3600bc0f084690412444404891ab008256c402b808521ee36dc43a88330176084c8d88403234a00dc21880a888d346ac7cd80cf227107867cd802f008256c402b80850a7e38c4719840907ea46c40f0913903be07248c090f7034a227a0f0c02f1c6238cc10491110122078415ad2af107e227a0f0c02f0412444402b8041010a0ff48d2840923620f4c87b82131b6e0a44963887123720ad4814402f805e08620cac5f10bd611a2017c485005d05260f08266805f085c0178f27242a11aa017c46b21a601ac0178487227212d44f3814921ee460435b819521a611ac42b929b0f86209a25ad1ab0d3a46c48d685c511c50526243913908d6434c4f390f7038207840a4448781a246aa235c48708d512261808266890f0864242c301247e46ea23ec3d319ad11ae8028f9b018646aa0f0c7032375071e0e381e108d343dc4f391b088cb1fe43f68b5d0fda2344461897a88bf047440781588147028c22f42a58e620a9222fd57d08be40c4765445f83b634ca21fcf191e2610e4747442f87be4472210d401290110561e9925887e70f5c8f991ef0d9245721ebd76322c21b143699162874b2064ba1837286d75cd410586d686b3433c1c4435586aa0d64796436186aa03c41acd1c107be471a1aac3551e560f848e1435587b60d52193c16706c10c6e2b8846485cb00d434a42d59212317208bc0af022d028eabe81d901450a9678b8df51d950a8e181945884df0bfc3aa426d86022dd2135c6110a52491a124d51305a908c601b85c908724a1a098c7a90cd204c2116c61b0762518a110c6510f7d027e108809f0431) (q (ReplayFast.packedGroup 6 0x78cc0c83a10479028e25780d901fa15740b98083095e036407e855b2bda108c2ae92fb2f8602b40c7802700ce086438181752596078c1808477028e49ac48d80030d16028a180c423079e042a0a4c4af28820364013808304321bc407e96512bd9028e051868e81b3009c0418216804f020c06c81492f86163418092cb00ae118ca0e80268603052496c97c328ba019c38b800d02920364257818b010615bc19c81672a9a532413283010e1a1ad4236819f07c90c06104814706011636be1814901b212bc041806728821634b2c871329024b640a3800d28ba082419c94c906030a2419541878602061a124c30104911a5e18097c088bb0c0422e437b86020dea347c3010fe90dde180837685c70c04171423d860208f2345c3010fed1a16180980a86cf0c041b34275860209d233fc301117119f61808c6c84470c04111467986023002339c3012c4919b618096268cd70c04b4d46658602265232fc30124b5164618085908cb70c04bdd465186025852326c3011365192e1808c328c8f0c0462d463986022c7a31bc30118c118861808c5c8c370c04634460386022a3a2f8c30116411766180880a8b9b0c0463545c98602318a2e0c301156d16e61808ba68b630c045d445a786022a522bfc3011005150e18088068a770c04404435d86020d72299c301181514361808bfe89d30c0460144c186023012245c30117e911561808a70878b0c04592436186022c9a1afc30115f10d561808b2286630c0458542bd86022b9215dc30116550ae61808a4484f70c0463841bd860230ba0a4c30101b2020c25781bd0e1a1ad435981490316019c15c83c70a6e508420594810bca0e24a62827b06be4b3a15cc301001a06f406c84af2812019c15582b90576185cba5803b18c10aee18084af00ce5f0c0f180f100761fd215cc4af2f86078c77f8ea901923ce2155d7c3010d06f60a484af037a01be104830100dd0a9e3f987dc837b156c3de8473078a53420a4c0670292078438b80d9095e07840de800c83c34ca4378921e8293036404184af0e1a1ad4359806702921c5c00684af037b5f0c04383388293062c1e38537081652042f284551c450366257940901b205242ec8639054e17dc23b4149829212bca0480d9054d052625781490b1213fcb48847082930c040a4809b0bb2062c04184af0ade02ccc098209079e017c2aa855b0aba197caf6870f0b06145ca8184b907121c8c65c414981b212bc04182150e06161c29d8087095e5024a2080d90106176431c959508d660642c3853b001a019c0f180f1074212545a240d9a6521ba425783c708e211dc2ae93290dd214dc03397c302ea118c96c82951c4e3b72041c31106024bec06c84af01061bd437087eb06be0d74b2c800d00ce5104b2e85d30df218143318273029250f4238855b0aba161c199853b015a48541069819112613a416d81e3047a09fc0f081bd174509fe1808b2883c3313c15c4149895e020c37a94d081b312bc04186f52cb2161c29d80870602020c37084af0dea161c27f84710aba156ca1e853b281259643f580d92e9e05d448d8273050a078c0a440d98602020c37084af0dea161c27f84710ab60aac29d9659001a036403a803b148903ee8e283db23990366180837b1e61020e0f0855d0ab612bc07d806701064b2ca20965d001a0ce466680d905564b3c10587110d6a09ec21440d98602019c25780832596003407d94412cba0ce418581e10aba156cbe182bd06be0a8415d8715066209fc05680bb01b23c1c78583d91e110aee0f0855b0aba019c25780832596003407d94412cba0ce46668587067610a410586b50576180a19dc30119310ce6180835d06f60d52198c30106660cc413f835e83c312bc07d858709fe50f4033808325965104b2e800d08e211cc373971b03c208442ef868f06020d741bd836083c357742a2868e81f7020c25786fd0dc60ce4108854501f603f60f0847481f74b2c006806703fe12bc2b785550aba108cb4881750b0619fc424810b01f60f3c07e8da705521cf425c84c08673020c3f987f90cc60c0403392cb0e2e5f0c00684af0916078c0788495167a00ec522823d128e0cec3fa40fd805201846d34083895e019c2a280832882265c04384af0a76161a041c545095e019c37e86e303fe0ce402097c301064d944cb981b00ae108c07e83908107020ca2e83cf08ed0ce637e82110dc615d42868011007e0ce215cc3010572318a286d215095e4d9423b83cf2f86020a285d6c723d514260e9806704d21134b488501860257d2273cff50186455a269c53d1b09133e26480451295078e18081e289830c041af960106a90606180818102e512d6207800c8313143c2d4818b0b721d840c4446b8ab61f721add3bf00190d269999058867f106c128d4a700190916127834884830c0460440af8c16075201cc30109865e5c057402d8cd200b2006c33f001a0944599824109ce5f0c26984e71b5a25f4455834704890036273800d00720944599803b010a133cbfc403984a22ccc12084e700763102006c039001a09445998b6509ce00ec642433f807200341288b3316ca2cda128c30104a21b0c01c8367067e4824598433f84a20cfc28088fa867f0904586425184a215cc25a4251966a0de401c4241801a553201cc00d2a9a0c04120800d04a2496c273833f094e) (ReplayFast.packedGroup 6 0xeda209c3d30c750036209800c8817102c006440d881a00321d9c3b300191296252800c895b12b400643fb87f600321fec3fd00190eae1d5800c875f0ebc00643f587ea00321f7c3ef00190fb61f6800c8c1f18c400645f78c4e00321d6c3ad001914f6316800c8a6318a400643f787ee0032254c62f0019100e201800c8813102400643f987f20032203c40700191006200800c80fb01f4006407f80fe00321e5c53100190f261e5800c86c30f2400643518a7a003217dcbab06bd07ceb74852702320b7c40d403995860d8417d82552f86294403982e906a2148401c8b610f5252e41d241b185f206c471d81f286a30d845a984e500722d8417d97c314a22d7c176935915e10bee5ac84a90bee0bec29393db11f64ae41b08b5f06a22bc217dc5f709522d64307836116be0becabf94168c1f0d842fb84a916b2121c5af45f780722d82254cb5906c212a452884e516a6482448388ab15e2244c56144a980722d841b08b5909ca2d4c90488fb25723764582851b0986548c58b86732cfd055e1d8878b243605d466b87e081c723341398157095100e631e836101c629441b38b530c1e0ac4582803901c629441b38b5306c2183c2fb92088c1f038c528836716a614845ac97972f3e183c582463d96be0d840718a510c7a2c5c57894c9158603a4773463d86c20bb4a91922e8c1f2c5c94b8ac28bef241c45596230bee0ba456145db82860e42126c5db1e81037e06f824d03b635e2255c2d70956518225bc4b70019120e241952c896312c400645f7aa460dca2d6cfa12dce402a065c0cb1d26030c75240cb818e03347a940c5a0123e7c05f8f2c808b01142d680c501963d4a2d6ce9301823a922acc12307210a9e36a86c7225d021e0438101010e214404380432ff601f49fc8390810f021c02184f70ab2507c5b8875b2432168cbc082a68ab320aca0f9806881f054c3bb82e287c30a2415a40ed8b5a1d2407643db881e00341ed83e10ab23bf21f0c3d907c23bea1edc40f001a453c77f83db229517b622396aa8bb7478c1ef91d68b6f126c2478b3a89570adc139835c88db12ac0064349a2821c1c8e341df8692451a0e4c1c903be11b489b453f848e19ac06a446988d23c8a1cbc53f00190d661cb844906b103ee07d8f3087a3429476242a58ee615fa0e8c2a507a243140e88ed08b4f17dc2f98476856b059c1994261871a0cea114c75128f5044e11482f9068213943b982731e864b74954926112364d7cada948d022619743dd868d1c2252ac394834d15da28fc55882b50d2209841ce858d9e7a003215ac06b069a1634a468d0915622bcc95484c302260ad451f458da91a0d342438af5069a0d1c1a08d0926b62b8a2aecac7066a2ad22adc10b072115668a483df229d14dea4d96cd02e91046208800c89ef1c5ca0f9480896712cc006445dacb20032124c25b0d2d061e0c38249226a03347c0424981a213da0c3cef71e46033c74840459df23e0c05f8fe8803f08642ed8338803305dc00f803f020256c40c385372f060b640f481772d2214dc0c380190202007c043978305b2101c22e803f0102016c0ff8219042a0a24022819f0492156422482028ab307e42ad445da842150a00cc177051e084422e801904321954aa6820688bb007c0bb803f10a20202124c3630aa6060200fc01f183e29cc0bb828f04320844aa6924c83d31bec2a1401faa9a0b6c1ae81ff02ee007c108828903d24404085401f82ee35ec539801f00c207a41448be50b8107a653980612a9a15720c3c53703fe05dcaa681730abe15640f4829505120e3c3ed87df041a0c44147845d14e6018402f824903e2061c62b445d82ee15640f481730abe0a543ef828f0622083428c87db03fe0e3caa682890a6e016c02b805904920b640f881870e5a35a4837907520b21174844455982e6157c2a985592a9a027a29bc1730ab2059c2b7855f013e118e0b9816702ee0a24147853708c629ccb88835d0abb315c16795148a6f5f0c2ae8537010d15762c4817303fe07a41c7805700b605dc147816705125f0c04384ab0ab70d746bd82cf0cd654547da446382ee07a40b981ff071e059c539806106ba118c62b44af8bda070ca9a43c38dd20f0a236c87d21e9077e0ef81cd21c907268bf9123039243ba231c289051e0b3c0c3445f8ca21582211c6c309110f1e978863d0a7507ee08e838f03f605ca1d0d41f00190dde1d8821886730864ae58210866f0404a648175179e26ac2ac819d08be00a2194d2cb00190c06107845085571eac397817c854f081c10b427d8a86001211ec3c70019078e9e2800c83c314dc0064149aee2003207ec1f903ee09f206cc5c70f8e249c33740ad865e02e2051d3b30171020e0e983b10afd009e0138083042e02b400680a3004e020c90a81e1043102b61e982ab0147009c04184af00ce036405680a30d6603f4be192fb029209fc15c800d0c1e185c03a81e31d9e3c8c0cb885d077a3d0419b86f1061616da0a4c1492f8603f406c80ad095e019c00682b900ea3ce40f1c4950c71052697d97c301fa003405186b3029203640568027010612bc03386e90dda48142db890303c60ae403a98190741078e00685c906ee169c33e832881fb028c0138083078e14dc6e2821881474becbe1814901b202b404184af00ce03f42ad855d054e028cb2c8709175a))))) (q (q (q (ReplayFast.packedGroup 6 0x8da247c513027e003222ad79f00750efe2408419087a254c46483bf126e5abc00642d1804e00e2166c081001908de03e80288467161c63781e08193162401e84a103c10146028803a818711ec01c84a1091e08cc06480c3046e1b1c36582cd09123e22166c47709123e1c6738ce90ba621644dd8aea846f030c06484891f1508ce1198f57019e12247f9423380721b3c36386cb0466407480b81191fe108ce01c86cb0d9e12841668237093612247f78d1f1a42174c42c8fd31e9e100c7f5803705a23f0c1068fe10c92024411997c885a31744bd942cd88f612240d54237846e1224166423785a2122475040cb923201d40658335154a1a9c11b40cb8c061a9c22a40c581960312313c37b06ba16b2310c36100190936250824c893f0c2c33d44958dca177c22384f72b310fce1f9870b00710e0637986f101e90b6624a849f0c4107162f9838081eb00f47b48177038a0334762803f00ae3544040403da13e00f482d8699091100f634c82d901ea4fc401e854281eb0b6434c857f007b189c81b80f52126174401e90790f824a9216cc6992a4503d631382d901ea084408c909e81eb189c16c82170bba03d4af8951102ed03d631382d9212e1a6401c80f509f20d6c2a1909e8d3f0f24407800c81eb189c81b85c50c2a0b64313903720a2085c7b285dd2b4e217442180f5084e075207ac627206e00d401883b5008e010c26890251d7a01d407a469985b2189c0fe909e8c4f0b6483c81770512189c34bd54d00750b6616c868d8416006216cc2d90d1a1a4621182188d1b082400c42d98d1a0b64104868d05b2082c84f909900723d9481b803520f21bc484d86410d1e4274671842713be1e940bb468f8b961f1c66185988d1b00e47b290790d16416c9669099041240dc346909b0c82427c38190970d1e5ec4ad5817710c2109c4ef881d0f4a24b43e3909c8d1f026c93590468d1b1bc484f468b848e006231ec1e10b11189e828831320d5183e40797fe81b30c4c32280d882f305e438680388aa70cac01d43318c1e00e2058c5310c7900ee55a83310d162c5401d8039016225f42a9862715ee5e5c58d898d15c502c619880b105d222ac9b88ae2807700ec198468b8ae6154c0588331024e034c34582f90cfb19f43938bc68d17189c57b467d8ca20ba4093877305f22f1c6a7880f221602022aac07b047a56c404084730aaa203a313c55306620a8405884e52a2a2c4c29086271569176e0e9869a8aa70cc458c8553162a02c401d80391c822b8a043c40b010e00322a9cb1901620bb46d48ae28a9700ec01c4149896205222a3c41b063d0fa62b588ac8163290c05897c3162904d60338038825303a403581f282331c0c24440b18ae6046452180b1026a1dcc2a08129030719440808b7b101d04a652180b1020204a409a850f0a9604d4272920711fe230424c806b063a2c4a094c135161e1dcc08f850f0a8201ac0c1814302ea0e445bd8bcf0996154c03f8041008611ec28b85232cf25b541df88ff11820fa4302939d0df6122409443f18bb6060a18ec52309220e7c39483eb0c0a09ba09ac31d026a2c4c58d8331090e2c6209ad32d0e520c7409a8330866f203c1f88516826b2c6c09a8b18863b151c58c8337063a119617b9820863b040418e84650c5301f42a5c07f0721119690488ff118218a219bc573023102c62b98a43066202c419b8af7020211942a5831d241223fc4608b1912d20e5c314c94515690c760808b0f076216bc18e96d48ac7122400c454b88ca151e45e8b128a331c1c244446588ca0abc58944658202482447f88c1121625a41cb8b1b093e2c64399930b15690cde52185410ae60464080896885fb520485d8b7085cf00e4307866a82e3034c0b842b18c0a18a2157c5352cb507ce2a08bbc82d3074c01c411986622bdc058c1690162046429a934f1635046658a82a11626482448388ab02322ad20b4c7c101622c54150810102d207c40f9853525de1ca417e41f3962a1f0458c97bd05f907c6080817502c61944272850f0a820c1419b89ab0a2a1dbc3b8819d033e5f9424e83912daa0eec03e4169961e2c5472c920682335454b7d40b1948602c458a96e903e6241c03988ab1a2e2dca058c0b115162c542938ffb0a8e15e415882af189a139462840b1962a07c408c80390162128c4c4898b067a22641b3876d06962a1c6c3851b0ac64824544950b299a23f43a8869f0d42152c3d387af119214643ef890d150a198cbf1411986f22c5408c8a89069605a4b7d8a5a82330de458a82df0232499c1d082b1162a149c1738c4a83e32c540f8903d148507c623281f1162a4cb439488bd05fb2c6417e8b1a88cb13940f8c67d03e20b745cb41f1962a0b8428d82a12a2a54cc58a85630a360a84a8a81f1233e40ec01c8465234119f61508b15162654549684673914a4bdc9e8812e874b0e941b984ed12e119ae256865d847a102a31ec361081518ee302840a88ef08f423b40b18072096c16f8527016118c61a8862f847a0032316ce592dd118a61ce84b48c4f0b7c08c807304aa20622aec00d1daa103218fc23d08e503f618f80fc8a3b125c3c1417b8a3a05ea02ac55300a914de2ae85c0890b5a5c24244bf8bba1d12183c3b10a6d055e18381568223482c08841ed862207b21e9c3d3097d0ed61e983b487770f4c1dd43b787a6) (q (ReplayFast.packedGroup 6 0x128430a914e80df01bc05a808f0ca2133c0b386830ac2110c077c0b902b901be047806e81b30f84a6440b5811e01ec1fe80b5041e0824a4d83330512532205ac07b07fa012404080570a8e133c328840108061a7c05a808f0ca2133c0b381a10d7a05e205ac1d30e1a17ec5f58214815b0a4414792ee815301242f28603023a4cb4084829102b101a602485e5099e180c0344097889215fa047c0a90bb602a42f2818b071a023c1b087b90abe194402484cf012e0d6c0f081490afe068c298869f0a2e123c16640a9811e12c404bc4f12a99024624483d4811f157c02485e5006f59141dd403383d60cac01d8313061e459a004c0ad091202b401b8e8f041e3c641048eed0c8a002478e8f0f0f8e02441188f130b8e1b0c06c92131e0a24a414488331d5a00cc0548427084100de00480ad1d9608ac14c80371dda090c78c83110a8a1be47478f17006a0614953403784561b0c78780091e3a3b2c2e780ad04163c6474787c7006a1a3c962859d0c82217478d8bdd0dda1bc404b8738801302d4004808f02be05d2004c19b1e3200dc77680ad1d1e002407782091d960b04430881d0b96190c211866e811f00dc77680ad03363c64747800901de08247658f0f006a172c952843b085a091c658854d11d222ac47d8373016a00dc77680ad0496066c78c8e8f001203bc0bb82091d963c3c01a85cb254a10cc78a808f068a3c7c903858518450026047830b006e3bb405682091d9602d475682c110c2207442f883310ba210c747803503363c6412580a9001202340798ea309a2577478d8d9d052e3c7c0fe8f16811f00dc77680ad04123b2c78782c110be20cc42e83bd1d1e00d40cd8f19067a03bc054808d011d03be78f80ad086619a478a80938e0e00e2047cf0f03363c64160885d077a00dc77680ad04123b2c05a8ead067a1f2c3e28861103a217c41988431d1e00d42e58729048e32c405480090126023c07980ef11d623b429088dd1076035426b847b2efa0e7411382351e3502d6160885f1066215c40f80371dda02b41048ecb1d1e00d40c7824b196a32cc17e85e109be11f43d2828d084e3c14054808b0012023475183a9061607e413887150ec2097c1a884490a62188433a84a501690ea601b8eed015a3a3c1048ecb006a0b0442f883305fa1e9421380a9011a3a8c045824b09be218440e819b07b23c6217ec0e90582218440e885f259220cc42e83bd10ae207c01b8eed015a08247658e8f006a066c78c824b0e523c3c6588f13087e37441d480a909a2022c0048093011e0234751828d1e0a0bf418583d9abba081c78d959f1b3a3c7c3c88f1685fb09c419e871b0f9655b4c1242c1806e3bb405682091d963a3c01a819b1e32172c9624037833607ac01b821683fb1e449284037833607f4789843f006d07f60fe819b1e323c3c74785e30c8a01243d28ead24fe0bf20fec28b084e00dc789804903363c647878e8f0bc619141ec403783363c647878e8f012200dc93a882d25160a2c3679788833702b411586fd1e3d06167878ecb1d1e02440f5885710be4a2c4198185084e3c7c0fe95c92b323c6c0cd91fd1b6e3c4476f8061058206ea125c6c70f8202b47878f19049608242f18e8f1dda024432282311e26012414583d9852a3c1493f8eac859734bc01d424b9e32090e78f8ecb015a3a3c01a822b0d861c1c3788f151e3610cc3208ce284571224056cef5015a13ec78d822b1e2a090c78c86c9059600e2121cef5015a08ac78a86f7049200e2115c22b1de902b677a80ad0bfd08ae0678e8e844f3c5478b8f1307b212d2056cf171dea1b8405686d5007208343668eed1e363c7c7478c1f092a030404885851e263a8c2e184670a2612f421388f0815b1b8478b822704563bd412a8f190da600e47878f1f0dde3c6c05684b3182e17ac78c85bf0da63c3c3e087c71e3a090c3bd8619122e243c125977e85fb0a2c782424b852a06743ab82fd087d090e1018f1e815b3c6477a86d300723c7c3778f1b0c8217ac12a824b0b7e185c056886f08a61ac449782411e32243cbbf82c5087d02b601c8ef5015a1b2c747422b8c023c7a113cf171e321b9477a86d300723c7c3778f1b1d1e0304751826d0456089c78882431dbd1b9677a86e3849e2ac2370c2191dea092401c86d58df63c7a368c10f244908d611a84fa8d9f0c4c78246018b0a3ad227dcef51d1e180478c82150d9e13ec78a46cf8be61bac44186cb81823a8a300c6cb0c023a8a365cef501823a3a363c7d71e3d180637089051dea17fe74780cf1e2913ee36a80390dd23c7a165c7011e3d0ad625b803882c3093c0b0419b9d463bb40cd8f1a8487227c16582c1255e18042ff8061031a006405980b90022026c04e8571056a13ec2c080d3020258bc12142b5aaba0ad41ae465982020bdc08f81592fca1962354c1c70d520c3435c46c180760c662a983188d7707dc01d46b9a9da3e82354cff7224203047c745538d52154a35bc10f07751ad688f830d227d1ace3a8853a8d5b36bc29d424d849a12d2354c6a922e1070688d90bf1de243840e08ee48d4f06440c7969700760c6435386a9861e0c3488646a78322063cb4b803b22e20c62350cf8d019a3c0a34cc1e10a5e0eea153d12d054e463c8944649a026403c36290108c070e5c29a83ba8ba312cc24445138dde119c1e9423780fe) (ReplayFast.packedGroup 6 0xff41fc80090232002403883f907fa0fb41fd8115001201c41fe83fb050e07441f683f9007209640a980f8822b045438381d1050e03e45d781539bc635b40ed8ca8826f0aa428c80de82331224383811583ae080407c8e73022a334a07cc1a52bed02a6264951116f5022eb3094c880e301c404580a900120864a6485dd082902a6045807102a6002410c816f0bba15d437d803100865d3c1ea408b80e2054c37f8707011603bc05485e109ba00c47fc800f00220462077c00901de085a054c08b02a603e437f807100124cb410b80a90062011c33f40a98b46081c06991008117054c04587070e0a1bfc03880f90012085c0fb8137076a1784054413782ce03ceb33818081530edc1da8c37001e011c2d081b7053a037c13980b32c0216b2045c0e700e205d4023810f076d01c60a980f908f6002422384430cee0cbc09b86f30e0e03cc073817302ea051c054817501d205cc0048217084e0e740868109030a0c8c408808b033601c40d18077030d068e80f901d0d2a3d620cdce991db23d1c1728f48830f034c1cc8cf92cce371c5be4185840233f469b40f380120cbc21386c301e605e60b9850102e903ce10b816702ca03cc1bd820700f621448e8918921b23e848e7863f0649054e07c8009105e122433b410d9a22334c05f8d3481f303e42ee844700620ed400780110086011c08694c90b0a0462084cfa9203602fc7a240f981f211f4a6480f908fa05dc2c2817502ca58bc5bd8009042e15bc850837b06ba081c2d58109001e010c08cc0b30c4d04262f0847b077600c403380390eae55e48e897750d8a560a07cc0091c4e085c07c91012a9a442c10385a3077503e60048e27042e15bc2c287e101f20d74077837b00ce129c05180390d7a04241dd80430b5904262d185d70b4a081c10e81a881f3389c0568167109205e41db40ef876e0ed40088cdc815b002410c40a9828601ea037c1bf00710126b6f8390804f12b401c4009804e0024a4085e5009200c403480092902009c0848049031602a2034c18b00fa0e3cb33402780120b1400494810bca012401883cb09ee01a401395a508da12dc037857f0b1501be2c28489006702e41ea402780d20024a4085e5009200c41e59027021e13dc267818b004e00cc00683c9072100ce2c38e230e960a2c328818b05660204ad8880f0afe01bc05682092ca20d741bd82cf05c600cc0d640ad815a1c32037c77900de0b3c073c16706b902b60c5840f0851009e03485e500920024a4080310796161c813810f09ee133c20183ef015a046401340ad8dea0262013c587078619440c580ad0a2e156417182a7004e00e2056c6510a2a5ddc013c02701dd00ce019910e80df195c2fd838880d30024a40802981a657c2004c0490bca01a434c8009051e02b41dd80290522052403385af0afd00a603485e500921a6400480ad07760524258828f0ca2133c0c5878f0f2e1a7c1c8400980d203e400484b107621384a4d95d928e5002603480f9075617940248699005201bc267839d001217041ce818b009201bc014806901f20eac26785e50d32002415c81490962019c01c825900e615fc073949b0d3611340ba841d052a0a2422487a1293a14c41c440e78bca01240348699005201bc01d8651099e062c106820f0af611240738eeb02ba061c18986751de60a241c840e78092133c0408059066d00260a484b100ce039c5638a550ca2062c03982e900120204ad8880f02a6083c226841d012d039e033803904b612c401d833501ce2afc0c295ff06e1061645192430c460cd43d6856b0fa2198ca4d817501d213642908a3a81cf0cd4033803901ce0cd4a5a40e780e60ba488b80092b62039a07cc06900ce179402483bb01f2139420940f98bca01241dd80f90eae1d740348067007200a4037803b00f612840bc8185033601dc03a8a6508ae118c12d833523c1066e033803904923bfa0c2c0670072128403d86150c22298c5e185b908c601d419a846882f3019c24440f98bca01241dd8e2700d300a4034820f0cfe03e4a4d818081f31794024810f07761742034c02901a60062014c049031600a4034807d016b04041c84069af8600a403585e50092180c037818b073a0eec45e932d2fc20424056828b2cce0e4402a805700b601a405a85d9091200ec1ae86a8816b0424996828b2fc222f413480b50a6e354445e8591038d02d60bc803a80d31d8c0848bcf265a0a2c39497e1117a00ec03480b50c0a185401c81d304d203e40e4817984121c1c1ae831881f3354414588bd01f2085435f859107e503e6104870706ba154a05ac0b5007217642098259236a45d48ae83130412447205ac26908f602d41f384eb07d502d646088ff2cf22d6a034c5290c2e1dfc4ae9245065a0fac01c847b04d100a605a80290bca0124301806f0ca2133c0c5810112d20e440f8811d0792405400684a5017201a205ac5e50092062c05a40298bca01240c58029016b0eec08480a981520e42014c0b503a601bc25980290de203e2014c4b302f202d402481d30bca180c0c282090e061134b8b841f00510616259817903a601bca4d8651099e0d5c2b041798092074c2f2855f2c8a0eec259869a81f30854aee815c816b074c037958d01e500a60c5800d0c4214441e48389005202d407c40f38172189a05ac29107b901beb86806e811f))) (q (ReplayFast.packedGroup 6 0x203a00ac01509625f0c03d804080ab015c9ef97fe8083005425380b9002a01040338090808300542c2801500ce158a00ac001002a0104bec820f0031010603880d2802b01c406980df042e15ec2a880ff021201c433f8015008212cc0b980bf080e00fc02a8097207d02fe02084a5021202e47588fb1017e3d6a06fc07101a6000406f410980e2000406997d92a9a4404ae38193042201042e840ff808212cc00085b30d6608b206fc68d2fb10056038801d002a02040c5818f042e084c0c681910082000421380ff03d200140e080df021200ec86483131dca45ca084c071021103fe10981ff01fe365c3428791208903fe020818b031e063403884a50966000421381c1000a16d49bf80ff023300ec084c0d32a9903fe0c6819121920c4c8768f0d1f1e36d48bb4071800234a407f821300e103fe084804101ee000407f804b833a012a084c04101ee0e5c00084b3016a0f2408e84110002194408097e52daa2dec2a896b281ef214403e807f30420fc2020c1a90082158a038c101031101060d4800107a6106c22783b1008209f407b80ab03d201c4331803908f60464302810904b259b43304119876209f401c9705021304041d894c90a6d010607b800103520f4c20d844f076201c4694857b0aa2050c0a6813f029e015c0c48b7b06360e442248041070903de00081a907a6106c22783b103d201c401c81a30d4e03dc0a18bcf2992571c03881a900720f4c000841b089e0ec40f481a30d4e03dc0a194c900762dec0a7857106320424a92880f0bf61c8c24e4109834600040d483d30836113c1d881e900e200e435380f702860e4424485ee81ef000420d844f07aa083c1058119217204240d680f700960e420d6cb6f2a49068e038970d06b904de6888d35018237ba038c07b01a6068c09b81a90346034caa68173220200041e9841b089e119c00c820f04160dec059806100e1068e00081a907a6106c22783b103d1042621381090346182c30a81d51f460f7c74c41a98002074cb6a81010002074c06997d88347446c2178ef081fb453478183df22b9039e07e822e80e3039c038419ba5ba00ea0cbc1d301590616004830082d7078420641578f321e5c2c340838f2e020a056c0ad08a1048e269812282a311242fa863481630d4405841238bb203d2065c0470d6d028e0c297c30072000425080a301565b4c915824900ea032c2448efc81970614be1807a814700e40c284a12f8615cc0008009014605440919441043e055c1dd80b90086011c8008ea72992032a0a8c01d031a008c00a818f01665ffc7f18f551f92404c7ec8db51d4d028e2ee85d701461922091c039030a12842b78001027a018c0cb858322161a62031d6d3266a106c2828063079a02cc1c4809b02ca06a40b5872502a200ec1bd8122827b15ec09e41978172000401c818509424004be185730012065c02180471d4e0ee4a6484f90197032c01d4197817200e425090011a565f0c2b7857307760c1c04b860f1d4e032c0c3d65100750616be1856f0072000400483af03c205241d6833f0172030c244821103fe0ddc10c8655012e000405c816f035609241b18efc82df377c69580c119fd05461f2835c824745b48cd831322290456069803c821b050c01e40e58bee00e2037c71100dd02a668482ba81170cac36040719f42474c79890fd21b236d488c40658bba02a2019c065058e0392000c08b000200cc2c2807108da12dc1fd80f881170454038800108da00cc05c8585096e12c42b783fd021a048c045835c824717740739272822b01c4000846d006602e42c284b7096215bc1fd83fd01f204342d683d506f60dac0b3935081f31af424483f2816f02dc15f40dd82460a9428b40b7857a18e446b85f0806701c400084b102de01c400084b7007211b41fd80330d7a26fa019c071000212dc244402d866a00b2000c11500e20fb41fe83f908f600041d983ab005202dcc108032816f388c39484e50ca2132414d82db15822aec0a88763080a2b12019c103009100ae3618542800300ac00480330432065c08a807107f60fb41fe83f90b42061c36184ad01ba1bcc38380b70172061408c81cf021a00040db81b901f206d403282c905ad061e0048033030d00ae00480330055065e00480330bc200ae0158187891208620a2c14501a5054e185835c81bb00cc08a807107f60ff400484ad005602e42de85e102a6037410c8707023103760c38219053a1bcc38381970202218406988f901ba42ba0c3c2190e0e073a0a9c219016f1b0c379870721be46d4adc91ef1e8a49bc8f94001816e3dec7d68f59047e000205bc1b32a764412015c071095a12cc3618033022a0fec1fe800916e20864007801100561bcc38380b7021204649f6886111f20bc40a985c50c3a17ac8fb41538b7e187406e85e9036e441208ccfd11db202fc7b94033823201c401984ad02a6061c0698447033605d42a181650fae4cac059800f0bd9066e0819224830f111c0b74153888e054c069816f8da205da0a9c1190bba01c401984ad088e0fb40a986930fa644ac054857100124cb491294c90912027a0a9c64f2ecd04de7b48ec5017e3efa08cc11900e200cc2568488823301c401984ad088e17741fe800907aa19ec0458338806701c41fe8447097a1bfc37d8032822b01c41fd83fd001204dc03883fb07da) (q (ReplayFast.packedGroup 6 0x234c46082b507825f0c15c852b00ea344cb4a965506a9025ebcd8388811f001408f823d0ae20cc400e86310ee60bfc5ea804309762a62046c0df0185020e1ce839705e1018e002863906aa15a41cf817b09ae1ca40f6866480ab00149b6403b88fe159420c86af1d925624a2982ba806f0d3451f4023800a2d12010d31f2d0900761a882e6802b00145778af515d207c42b2827528b22bca003c07b01020f24205400581b200540028007094202c2003c0150492108c7c280071fda00f404681ab1dfa0014b69801d229e109c01180210c1a03dc47880d301464522011ccf91561001e2118015049200146f080ad0af615440ff806301710016073800700560012010c01d002a023a002c015000a108c1249156800b12840028007002a032a002c0210046001474c80cf08461a82002c023002a00740108037000a034406680c701ea1a846d58f590416051c7be8fa1061e074201bc015003a00dc25a8047000e570400a801d096a0eb4073823d001a0e5c0698122806f1284011c0150042108c2c7402181fe001eae0801508364ecc2258551001200dc02186990b120084011849f028e001a011c0150836112c021874f0a8e5f0cbff4007802a106c225803700864ecc2a886990b121d3c0109751193e161c0598bcf02ca15ec2a895c3003a039c113806704ea08841a981a1051a001a010c0150836112c9d98551006e010c34c85890b0e1d3c004857b01ce00ec23797c3012202cc01080230d76025c10881d500ce051caae82a9024900ee00a8266806f015401d80150836112c9d9855103a2024402380368077039c00a8083045a106c225800900aa128400e85fd029606549d9849f193e051c13a803a81074ecc2bd927c80ab007400a81e10c5d00ee00a841b0896002400e80c5007611bc0f0800c8077007400a84270942471c7cf9115015e435a00ec0d9026a05a400e8015010600ec0ab8301029100ee00e80830846007401d80550806214403d4055802a163c096810a8077005400e844b2d6e0514b48403982a64a8a00ec01d084600e200ec039003a00ec09c80150b0e13fc0a484a12e7e5f0c05685d3060e17cc99a80550b1d04e601d801d007200540ff810b025a163c02b81e50996050c069412d84b6094c25184c0821700548ab84a10d42032e07b80bf81a603d201dc01d002a3e9c2738015194d007606585d30072039c00a813d03fe025c01d8211001249c4a0d83e32156112cb5b81730d06153c05f801d0272057201dc0cb0072005401d844b02162dbc051410b807203fe073802a8077071c01d40bf8b061e548c6401d81ce00740854039807602fc01c40cb802a02b205fc015017e032c10b81c7089900e600a8038807700ec06cc015058d032e00a8184818703fc172403b807617cc00a813d24f900ee01d84a1002a02c619f80b9018500ee2118135019600ec0e880910ba600540ff8211016242ac0d481ad008e04b429880a301e60eea058c135019600ec048801503fe03640b781ab0af6174c0bc844505ca076c058824900f63bf20bcc09108bd036600a80b908361a0c9ba8db08197005410680092156036201dc423002a00ec225854f07c604d42e982490602097cc138015084e430c77291488077074409a85d301ce032c1d586090846084435d80470af6174c073801504924ac41808151225217e41d5803b070a0b8a09ac015084602b2073c3b1002a526c073813502f1039e00a83b1279a1f6407395c10145039e00a83b1089a51cc3a8804108d50076361801c8077039c01d4039832e00e2091c6c30245071636181c482a31b0c0a840a38d86028a07cc6c301f1037636180dc81df0c2c077431b8d8654ba04bc6c3012d036606c803a86331b0c35640ed81da00e2189c6c3105d02f636180bc86231b0c25e426184c200ea061c6c30185038e071803a860f1b0cabc43018d86104a17ec53d00710bee1c0803885e319ac01c42e586b200ea16bc3490071007e361801e859f0f1c01d42cd8616571a164c6c3067109f6361827c858f142401c42c1898600ea154c4850075099e361826683db07b401c42a786d600ea04fc30b013d086e10d803a84430c2c11042a58f0200ea070c0e100710a663618366852f166c01c428f8d1200ea145c6d70075099601c826500750a261888038850f1b0cb034025804a00ea139c6c3202909c6929803a84d319c401d425f8d862162111c30b0445092e18582fa84871b0c3434235897200e2118c48d007508be967803a845b1b0c32f40138d86004a115c6c32521089e36188b2843f0c2ca8a421da43200ea10cc6c30b7508563618cae84270c2caee42098d8649ca103c3230075080618589aa83fb1b0cbe841f98616196a0fbc681007107c61bc803883d75cf401d41e9ae6a00ea04cc6c30131076eb86803a83af50f401c41d5867600ea0e9c6c32b910746a64803a839f4cfc01d41c98d8657420e3c30b2bd907063619580837f1b0cac341b9a6b600ea0dbd409007106d69c1803a83671b0c2c941ad871a00ea0d4c7bb0075068e3dc803a83271fcc01c41918e0a00e20c7c70300710636380803883131bfc01c41678dfa00e20a7c6f100710426376803881ff189401c40df8c5600e205fc6f9007102460b3803a80e309cc01d40678d8615fa020c6c30a75001e7128007062637da00ec01d012e) (ReplayFast.packedGroup 6 0x1432010c005002a149c00e8093015e15e447d92b9012a030c18f825101561a7408480c50932172401087e30c6e1d8c02e40c5848e0054293801d012602bc2bc8907107a142c06a80730b61030e0028093003a018c16a850b0b920a0c27e85cc812b001400a801d024e018c0a7825105aa0452049c2892756018c00a81270301016600e80150482045c30d401d802a049c03180d30d2e01640bb801d05120a4c9d5817280b305dc0028059003a0a240b993ab0f4a0a5414b82fb0126063c0a98275007a41bc81a908b210a42348448f63086606ba02cc01d0512079c3ee401d802a018c00e84e50406025407a8f710002016204ac063002a049c06940598796362a00ec005002a016429383030af2241c455801d158e244c57a405980c62d7400ec01d002a18b402c408581a6419202ec3510f35016600e801500c6598c1a7401d810a0074583801d002a2acc039812700c601640698eb7066a1a5a02ccab3002a049c031807b06a2016404a808080b30054174812700c6016402e80d31a120adc8488d590f1e41ba04ac0d322150076042801500c60074b318095177e308417480730f520d341d24095802a049c03180d315820be400a81270cf90076061833500e2005403196e9120e22ac06282f90226007404a8ab0803b001400a96e9120e22ac47f88c111fa188c47d92b90a4e2a74127837305d22afc55d87a92f464fec70a8abd09e60b14689801c818b0054b748907115602145798ac512260052061c01500c6049c06180d30406420a061c005153a005406180c52dd2241c45580c706ea0052063c0c7002a049c03180d30dc6415a063c0150a42018c12381132d1d031617c8015024e018c06282e901a641b2062c0631581030e0318b51000a0054093806301a6420c17c906d05d22cf424c803d0002024c83b8369072a277439d408f86860dba042c085011d02c601380b8810b005407480b1010a01cc00a82ed1d2a2afa058c00501d20054176852d024e018c0698b5d06063b0c2bc807511f62d14467849920be00f427a8027169e0afc9f74085802a0bb40748084811f005409380630cfd021600a8063010a3a545a84085800a00541818ec28077043c00084e2802b018c042803b002a023c05880c305822c0ca3f8dd912fa22acb7d8ac081870c14328803b00c60d1c19a815322f6389456082dd0eb22c0a058c08f000a018c59f856d0076018c5ad80b116a24cb4394818725b627b44b340b180c62d6c058803b00c65232058c03b00c653d404bc2eb1581023e0318b5d03e22d6c0ed806300760d1c6d6897d115659cc560408d81660c7a00ac015010901a60028c12802b001400a84e500d202c4047808d167a573c57e408d800a023c058809700d200542728303060a143c2a0877b0076040424c920711f64ae406189a513522c0428d84ef263a213455987630ed21dac12a82f32cfe2b8430386ab15fe23cc132891501c202341a982d70e52124430c40c391f64ae40588dd90075023e034808e81630014034801503e200ec5a28b090152481c48388ab2df62b1a04bc2b700d300542a08101023e07cc028815303ba19445bd8b84802b00140808097002a34a429a875f011e047c17b82af020e00c403482750549023e684803a802b025c1a0803b002a023c0dc8d08811f025c1a08015011e00ec1a580b10152121c58040b182020bdc15281cf04e24e1a00ac005011e149401d83030af223f4921809700c60d1400a803b2d1a2bb204bc08f0a4a00ec0ed8097066a056c6ed82eb0e521ccc9968abe812f00140ed808f012e22f417a8b44812f0014151408f8076023c002803b1686481c47d92b902021944058809716c637649fd8b070ec613b408f82f701860a940e78009033e1ca4694876116aa133424883970955030e01d83212cfd025e0028b43240e23ec95c84990aca273414488bd03d203b46a287e103ee03ac5aa8d0f0496212439487770922025a058c00500762d0c90388fb257212644e789cb0202018c10187c105122bcc12781d113d25fcc0a987690162063c04982d70b2e4722058d143227e165c0c69140812f04041cb896903060e42047c34d15e500ee031803b0789020e00284bf01dd00ee00280630c720af40588565093223ec47e88ff119e188c485803b057607c413f848313c21d9429285f101220b3c394877f0c0a020c0798354810759a42488082807700ec04797e104fd023e002808f06be00ec31c8499057a00146948009020618e42b289e10549023e05888fb2572580c15e403b800a1f0405888ff121623f4311863906aa023c13f866525c65b241ce803b06be30942e0403b800a0e5c31c82bd0c9a047c04b803b0be1025e2b882f1004e08f417e80e503ae08d404b408f800a02c447f88c111f64ae4467863909320af424196030be20d7c047949502520c72047c541004e023a058c005240e18e2057c0050ace15942e4408580c6293c03180d30032018c06982470146126401e8085004e02b60498191000201ec1e840a3800a2922042c06301a602e49158fb301263efa031d7c300c6021415c4063800a018c2a5863880c7028c0db854b04fe14b40318587032602bc15d4063815a028c0db81e10a5e018a057c54b014606dc13f80ad1cc60af2056c2d10a9617c2051c54b000a18e416885f1056a028cadf82bc8147)))) (q (q (ReplayFast.packedGroup 6 0xb2c00f91650b32215c94d80ab21d6070cb068257034e3fd2055c20b059a37bc6f882cb03065c44b2083d480c31814105806f1bde37c405581f700c2327c0dd82cb030502f605e805304bd02ae105963307a9014e060820b015643ac0298f8d22c600d411f84ae815716042b780ab0002083410580210c0a04dc1ea8f8d07ea00d4066801f0faa1f0492a80cb2262053406d40cb8b8a0764065883123f5036e02d81a52c5208a418440cda29a1714831859910be4b241d38be9028600fc15940c18002030406680db041607f487540db806a02ac2e2820b0386014c8fd84af10ae08ec94d93e5054204dc35c81bf02525c8c2308206819b0004060820b1f19030608b80c11f46066442b929b044a07f47bd40cb859a0cf2056c1610226032a013c0ad004e12a429881f4815b02b420840cb82ae4df40d740bf8bba05ec0a58250816305841748073074902b63a88bba810b07c4898406983e23bf202ec25f000208f42c64023847a097a00bc01700460974067402380461a5c0ed80d280530a9c8a34023802e058401197c3014606ac0574023802e0584011825d0f6640e4be180cc80475f0c22a80cb01b601a200bc029002e028cbe1801c802f03cc01480a303b6008c45e80ef0a36047c2328161004202142a0877305fe04043a894ab05e6005c02e4085ae8e02ba02ec5730fb61f7c02086630a822f54302817e8053017405680b10052049c0b0802b03e20212014c26500520d4417c8751208a2f5429884a9073607bc3ef4029805202fa058c0ad016203ca00ac691002907160e2801480cb24cc00a4005800a019207cc0f9002902de00a8005016d037606e8014805b00b400a426d800a0c6c00a426b877e0052133c319002900c6002803084cb00141898014817b005400280bc84bf00540028310846708cc00a40c98192005212dc005076d096600283b4810f0014043424d849a005212ac0050ab9094e00284f6849f001476a401f802a001400f424b85560052124c015000a0b22123c27d0029036e06d801484870f5c00a424184d6005211ac249002904c609880148437001410d422f8a3a00520bfc17f002908b614c801482fb05f400a4205840a0052115c459002904ae0958014844f42d400a4221898e005210cc27300290856196801484232e3400a420998ea00520ffce07002907f6121801483ef001421241f1884600520f6cc15002907a6002866d0029079e33c801483cb413400a41ddafd600520ebc4410029074e81d801483932db400a4013802600520e3c005105507061138014837f570c00a41bda0ce00520dbc219002906ce00a8005041106be4c68014835b4d9c00a41ab917600520d4c005244906860029480832f2f8400a4195a0c200520c9ce410029064600281fd0029063ebd68014831b5af400a4099802a001404c4189ad5a00520c2c0052d55060e00a800503a506060028ff882f7072400a4179800a070400a416f800a06fc00a4169a33200520b3ce790029057691d801482b735fc00a415799e200520a8cd7d0029053ea5280148297005400295ea82930014a884147a7ee00520a2d4d5002904f699e8014827334b400a413583660052096c0050f4904a6ae08014824b1b3400a41238c26005208bc2590029044e352801482171a8c00a41098cd2005207fc005102a0052079c00515f903be0028b3c81db001431c40eb89020052073c4930029039624b801481c3126c00a40df8946005206cc6d90029035636d801481a3128400a40cf800a2aea066c00514bd032e0028aa0818f1b7400a40c584a60052033c067002900ae01580148083010400a40c38dbe005205fc00517ed02c60029797168902b600280ac815f00145a1405d800a0174056cb43012b00547208093800a2ba202ec127004200f4011940701a500a600280150d4a096c0108c350a4e15f4825890112761b6c331828e8043008400a8005093618e400a80052f86126c5248015000a00a424d8b4515760054002849b04b61ea417480730c660e92014c005002a128424d8029047a26e402e802080c749f400a405d800a005423d84a103c2021cbe19407005215bc143805d042a4ac411581510b4e1cfc128405d802a128423d805d007e58ec12885f324f9017600a84a108f61554ad88151063e17542e99472805300142db8014804f29ac3a0853101d5008600a849b094600760028b3e802b018c00a8127005200741aa8015004e049c03180d300421ca4be2893c80b306f479284c0804f007403183c48043007403183c5000a018c00e802105b2005409380d3007a02b400c402180420054293801d012602bc2bc88fb1112009c299864b128616c2013c005002a007401380bf0a19009e00a8527003a568c1af4021803a009c13f801d01260aeca0b8021068209d4038822e804f0d4419894aa8043024c010801d0f520aea010c021012a009c058805d0126018c101801d015e0054293857911f64ae402c87650fc60a0c2f8801d012602bc303800123aa13a4399837c80bb007404980af004e01741a88331003a17c400a801d012602bc30394ab017f122c879826c812b001400e8639002a049c03184990229008601081670312018c00a8127017d00860108027003a17c4013847b002a149c00e8093015e15e4483883d0c0e09b4039853e80bb001400e86470c0e) (q (ReplayFast.packedGroup 6 0x5c3d4856d021201740a6879d2b6e1ca43b18ee30f9900ee2a4874d0fbd00e613281e304bd00d60ed8005800a0ae200fc02b04ca07c411a9156803b024c00b400d8012096405085a10bae17742f0962f042e1f7c09a802b00c9001e006800108210016002812701a60072002c039024e01ec002846d00e6007a002c01701120384002803b008600d4254814b0322194c12880068087005c07080bf000d00d600b803b0a72007c32e8034800b001400fc0890575001600b801d00da161401d8539007203842b781270212399400287970f1a1e448898362800b001408982bc800b00e401d8539003a01b42c280730cba010c11e8127000a105cad88472800b005c3d4856d021200ec29c803901c215bc093801f0fc61d8c0024073802e00d62f88035031d01b601c803b2e7e102423680f88077023c01d846d00e500ee00b808900ce01b400e81e9011e160401c904300760d52047c01700da022403380e103d2479a036c0170112019c01c80e100da0d540e3808f0b0e475c1cf81e0811f005c03980890072019c0368355038e05bc236839f0cca4772039c27f002e022415d81d70be101b60bc852f28825a4c0c0806d013500e600b808f0112007407082bb03d209fc3d48539012a00e404b85f1047a103405f85c100e63cea04bc0170ada042c13582b1026100e62c2846d007217c204ac1e9057614ac03a801701c213941aa839f07d21ca404a80f100063cec79981a9053902562c280011e6d023e00b8089003a1dec03382bb0466075c2c080010be211b40d68d8b06a90226044822d06aa09fc3b285c1002e148407082ef024604ac08b807302ba255c4ae895f1192188c41d82c301ae04bc216843901d258bc871402780d601d40134089a80e0004acb87ef0a7215bc04481b50ea235cc11197230fb64bf42a4884906aa193400b8557024e0e6c1c1879b06c6536c298401f802e25d44bc88c9127610f406c839d0c75007600b801d003e1dec033808f012700b415d408f802e557c2c582bb06aa06b40f0401f803e023c2f880170d16063a047c01d057500e600b87a90ada04241a88419026207fc30288c712ce10f43e6839d0e522eec208401f84fe005c00e82bb0f52007c01c84e506aa0e1c45f89751a2613cc11382bc803f005c15d856d03d20f1407285272ab623f492187cd002e1ca41e2802b057615b407a8001212a35bc1aa839f09aa007c03584091e6a3b0a00fc02b1d8a01cc2e0401d803a09fc00b822d003e0d542b484c502e6057c34b87b3045605dc07485f1007201d40b3403988da18f200fc3c5002e00740728127045a2a9caad88fd0c4605cc0bb823901d21ca4a828354803b1d44116869702e64eac2a48177035215dc0b1910122162d9400e88cd05f2054c1c9401d802e057c3d98327043e355c8428f63086210dc21588e906aa57541e2401781da005c0768093003e00740798567011d007e0498039003e03b43e081610056034c028c1010ca2047c02881cf054a07c4004819f1bde34a43b0821902de07041f94093812603b40b097c30072024442480a30f5240e407982a9068202c40674093815e024c04a80ec81275f0c0514039804202dc00f80d301da0cd4be1801d0ace074c1a28092803f007c07687c102c200ac0f89064803f00e40768697066a02ac07780970f82032423d80af05da1ccc88b801f210100e60768697066a4fc423d8347007102de0768347066a00e2055c52f007621b204bcd510145023e72c8144810b5a6407f402d8f8200b4055808f04060584042408f812e02ac04780ad1841025e047809701570f14047c56d01ca02ac39088ff121623f492188fb2572149409e80ab0a4a023c07287c1040600b415e810902c205fc30282050d3a1ca41179801232e46440b480d30002026c107838481572bcc047d207120224ec110402d805a1f04047402d8f82080c01683c5030e007c16d827f06aa15b4072872111fe242c1258733291e46fc3b380bb22f201c41af402d8f8200b413f87c1005a02dc00f80ab06a902de1e287ad016e1ccc0be40b789a21eb43e0827b0cca05f2055c56d05b6388c08783cb01ce0f14390813911fd00b616d802c811f02b416d80ab005b1eb419a802d02a206f44b3896f257222ac047802b05b60be404c91b5068e1f9c092836c8157042400f82db015602dc0e782f91842199c5bf8a750eca14b409180e102b902de055801f016e2fe453a8d09290a4cb4182897716fe306c610890b184902de0558bf90f52058481c40ab805615b408482db02c205144838901115624ec1b9815704220d0434e81f11a12090c017819a80a7214402940a1808e096a003c0b9016e079c0949012800b0d8c00380051cc9026e9748d5f04ca0f2a037c16d036501862368250803f0a440f8801e80bb0934029c26500b900d608b85c0805f082c302806f0002453410690c70b8a458c2f58f8d006a44f46f78df100a6018487581c3005e215c42e885f10c24a6c1de92c911f258347fa81f70136327c165801f22ca0cf4050961901f902861d387330c3d014e105913d041a431c302806f1bde37c40298011013602847fa978307aa02f423c84ff0a2208f413297c30c1d014e105913d041a431c302806f01565a440fb963b1fea0f540a180d300f6014a055c20b22c60b34150820d218e3e3401a8def1be2) (ReplayFast.packedGroup 6 0x20c13a815304ca010407d4017809a051448388ab046a0b6c01682f7043d0046281811f023a050409f813b03f2087cc108049002202cc0f88044802b07c482c401383da04a40a9802104be472a007c007046a1fbc0149797056d00362368008800f004c00380d1003e003406280070046082403a80150012018c0378019001e14e40008d8b003a005c2c2806080475f0c01a400daf8601ec003c00d0042001c03481290172008c7de4039862e0c544748277126a215c5ec80d4801b07c40038039046a097c006403981be00ec01c40038162000a01bc0370005005e0d8801680fb09140014079aff2000a027c04f002d008e01182be80ef0b4c00140739cde005a038cd09000501be420800280db0774001406980460722033c45b002d01960ca800280c7064c00140619d76005a02fc18d0005016e1d1801680b310e400b4057814a005a02ac39f002d014e215801680a310dc00b404d8aca005a023c3650005010e1768002807f0b7c001403d80461ce201dc0eb002d00e60118c90806b008c52a402f868a000a016c373000500ae1708002803b008c5ab401980462d8a00ac023169d004e0118af4801f008c584400b802e47447d084392389001e005800908da08f4015800f030607c4001802302c2457483280d3072e001c4289641226243ac0e68ac6801f005c001800908da00ac0008161001d002e004846d0056002c0f880188017000c004840902c2002c0f88f028017005c0118003001211b40698013095214c423d840907f6002c052860502c215c40f883d51b7609246f7826d0cc608340379163018644240f98941292202a445590eb055a0dca009c003002e00241fd81610132003e0f88dba8017000c0b0800b001211b4015400b83e23e32004c035001e58ec0ba831f02ca02cc01a800f2c760c7c00a801d00c22dec0f0823d0ae2002c02f832902d6540c00481b6801f00d400a801d03c208f4016800f0072002e0118003001e005400e803508ba18f40f0823d02c215c402b8555005e141c009808714aa037456380a90015004e01a831f0f1a004c033402d802e005401a823d01c200f4069802d007e011c0b5402d802e00d400a80e1007a034c0f0823d005a00e60878254805b020400ac017006a08f40708397002a10340868035047a0e5c00a840d00fe01f442898210721005601681a1006a0e5c11e8039010e02fc00a4039806a175c1278149001e0044b1d808c805b00d408180092c7658bc0e88251063e084c0168216806b00e401a8571020258bc5bd81d103e2027a01cc003006a0404b1d803902c2062c129819f033a0e441e7847108e607c40e2805707b500e601a801700465f0c0708b5d0aca051447f803916ae4cb469484e50e520e740a78b628073005c01197c316ba15940a288ff1182148c1cf8215158d00d6001801701c2058403d806900ee01d451d4031824202440d1807103aa212411880e28027169c6ea801328e500be23b847500f6050cb1d402d8ae200bc01680b2805f00440b2809d281a0612016c00f030a01541d080be8047000c00b80ad002e03840018017005a0424011816103e248ca011c7c10306008c0f88003002e00b40188161006a174c2ee85df0b52478419a8091109200ec42b928b0086331c01c802f0b0a3e148a790c307b6029c02686bb0ab50136026805b095e439a017c02f22b9010e01691630b0a454a01dc02d007616148a48277218500ee8a68277218d00e6883802c806300c434b403580621f0407f8091030616d432a82608063005c0018161066a054413a92e4805b00b43e08246805b1f04015801700060cd4016809100620c1401a8017000604243e082b71a1247440f58084806b000c0188161066a1f04028403180060cd408c40238c9e018a00ec01701c20452006c02b22ad001613280228007005c01a8065000a5f0c010800d00625c8c111803b0ae2000c01582bb003a473472b8109060a016400091d10e52010cb4c806f26ee01e2001c017000a00d401882232e465f0c0108003239a000469483550ad200e413f8263078900e6002828100070014be180410a1e000c00080390f1a1e243b8876f07060e2c0cf85e68073000c00297c30082003402984a90071014e00180052f860104029875106fd00e628797c30f221e5c298829f099a00e408281fa8007019400297c30082143c006803b047a15c401a803104465c8c1cb80211c86021c3c887970f1a14c4254829f04ce46141ff84350b82000c0e590fa807701cc2f84031800a00341cb97c30042047c018877300da00ec015939d0952022401c8e690a2e0fdc32c40899cce040403cc4092fc900ee00680730be208f401d4073800a5f0c01a805d078900ee002800d006201b43b9811f08ca0e5caae803b00e6194428b4073899a1d4414f406daf8614c4137939d0ea200aa018c017000a5f0c01080310069003600b80052f86008401a800d006309fc1e287650a4a159413a9536801b0014036811f05fe0034694810700f200c2006c017000a5f0c0108265006a0d54006839f00e609d48e0407382a600d2036c017000a5f0c0108265006a5c8c11191cd00565c3c1aa839f001a4702032c0050536005c01a80e106aa019453788fb2572051c15e4065af860f1202ec0170aca10640ad4059802e1ea42b681090f9a04cc02c89668087))) (q (ReplayFast.packedGroup 4 0x46004847b000a003c5298a3f00ca01b4006897b25f2293a007c007000a260400894070fde04440008a4d001e09d40098a4b001a01540a991c48027001c0078275002208d43f781e50cc635ca007c011000a00dc0074011800e00143bd8a4f01be004452580090002565c5268a6f11f64ae451f80370226051c02f87e701221da43b587b102e203a406f8a6f11fa188c28d804d000a260c4bf8dc709b6016c2cf8bdd007900460028077147d001600380112f8622f45a8800500122d24009806b01ee0e640334013800e008400897c3117a2d440098b03000a00245a480191386040400b910102aa442c13c401980225f0c2a0839716b601541e0802b0ece090200bc0072f860044002800900262c0c4e188bd16a2040411a8021002e5f945ad851f15820624091895d127607b406340178202050408d801703a10016be1801113860404000826501ee001408e804b0169001600397c3000a09941cb800101ee1044302801100262c0c45e8b5102025f945ad851f15824e644b088ab00fa2bba009d7c30022270c080801304ca0e5c31489688027076cbe1801115de00bc0048012802f08040ce80488023076c08097c3002e6084026814511f64ae4008817502ca058c11b8265001201740a38aea80235f0c6a8801700225fdc0ac8541072e) (q (ReplayFast.packedGroup 3 0x64004800124220054023830d23be0a1489086b50b0a414a000c011000a19440038009003208d401080030d4e006c95191cd2122395472b80010b0247140058fa100b2014402985490416083c02b808b2232436401c828d21fa1f6c01985950735006e13a80088007002413a80070022003c00487ef046a01e43d980031589002600880070ca200640d1809104d20a2c00d8697054e082c2c2821d001204b4027821a8037001c00a81b900e100660e881f104ea005200bc001004d005600882350042077a009c0070036004600280d30d2e0014069823502a609d400a400f800a003c52987650022292c51f803700e5) (ReplayFast.packedGroup 2 0x3800f0006009400082db008600fc0098031160d0006008800f000e000c012809100020d0411a802d114219cc03a800d03c2002400294070fde005a004c011001e08d40018001068200b4048867300ea0034450800f0682018c0cb8aea800b065c5a6400382a6000600882350042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39229 : (runProg 6 (evenMask 217) (s39229,get4 s39229 0) p39229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h63 h64 h70 h78 h79 h84 h87 h90 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3311 u127 127),(R Z7139 u94 94),(R u1 Z3 1)⟩,⟨(R Z1090 u87 87),Z4568,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1878,(R Z5544 u87 87),Z1878,Z1878⟩,⟨(R u113 Z2617 113),Z6518,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3553,(R (R Z7368 u16 16) u94 94),(R (R Z188 u72 72) u84 84)⟩,⟨Z1306,Z5000,Z1306,Z1306⟩,⟨Z2052,Z5808,Z2052,Z2052⟩,⟨Z2771,(R Z6708 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3761,Z7558,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1451 90),(R (R Z5252 u15 15) u79 79),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2229 107),(R Z6080 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2883,Z6827,Z2883,Z2883⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R (R Z4054 u15 15) u79 79),(R Z7737 u94 94),(R (R Z828 u72 72) u79 79)⟩,⟨Z1661,(R (R Z5336 u84 84) u87 87),Z1661,Z1661⟩,⟨Z2479,(R Z6346 u64 64),Z2479,Z2479⟩,⟨(R Z3074 u64 64),(R (R Z6973 u70 70) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3333,(R Z7172 u64 64),(R u65 Z28 65)⟩,⟨Z1152,Z4640,Z1152,Z1152⟩,⟨(R u109 Z1930 109),(R Z5578 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2653,(R Z6566 u64 64),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z239 65),Z3614,(R Z7388 u16 16),(R u65 Z239 65)⟩,⟨Z1360,Z5034,Z1360,Z1360⟩,⟨(R u8 Z2068 8),Z5972,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u63 Z2792 63),Z6736,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u107 Z554 107),Z3810,(R Z7642 u64 64),(R u107 Z554 107)⟩,⟨Z1505,(R (R Z5270 u15 15) u79 79),Z1505,Z1505⟩,⟨(R u43 Z2246 43),Z6124,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2928 113),(R Z6849 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4199 u15 15) u79 79) u87 87),(R Z7776 u94 94),(R Z932 u84 84)⟩,⟨Z1745,(R Z5374 u84 84),Z1745,Z1745⟩,⟨(R u113 Z2506 113),Z6388,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3102,(R (R Z7015 u64 64) u70 70),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,(R Z7308 u16 16),(R u65 Z64 65)⟩,⟨Z1168,(R (R Z4925 u15 15) u79 79),Z1168,Z1168⟩,⟨Z1967,Z5721,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6604,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3654,Z7424,(R u8 Z356 8)⟩,⟨Z1397,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1397,Z1397⟩,⟨(R Z2101 u72 72),Z6006,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6776 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z597,Z3832,Z7662,Z597⟩,⟨Z1572,(R (R Z5288 u15 15) u79 79),Z1572,Z1572⟩,⟨(R u107 Z2278 107),Z6204,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2973,(R Z6873 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z992,(R (R Z4232 u15 15) u79 79),Z7797,Z992⟩,⟨(R u43 Z1789 43),(R Z5413 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6432,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3158,Z7068,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R Z7340 u16 16),(R u65 Z126 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z4947 u84 84),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2025,Z5765,Z2025,Z2025⟩,⟨Z2731,Z6646,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z423 1),Z3713,(R Z7500 u64 64),(R u1 Z423 1)⟩,⟨Z1420,(R (R (R Z5223 u15 15) u79 79) u87 87),Z1420,Z1420⟩,⟨(R Z2202 u110 110),(R Z6048 u70 70),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2867,(R Z6797 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),Z3864,(R Z7684 u64 64),(R (R Z639 u14 14) u15 15)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R Z5308 u15 15) u79 79),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6289 u16 16) u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z2993,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z1008,(R Z4300 u84 84),Z7834,Z1008⟩,⟨Z1856,(R Z5484 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z6472,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3210 u94 94) u110 110),Z7095,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3315 u127 127),Z7146,(R u1 Z12 1)⟩,⟨Z1122,Z4584,Z1122,Z1122⟩,⟨Z1882,(R Z5548 u87 87),Z1882,Z1882⟩,⟨Z2639,(R Z6534 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3572,(R Z7372 u16 16),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1341 90),Z5009,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2056 8),Z5828,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2775,(R (R Z6715 u16 16) u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u90 Z501 90),Z3765,(R Z7577 u64 64),(R u90 Z501 90)⟩,⟨(R Z1464 u84 84),(R (R Z5256 u15 15) u79 79),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2234 107),(R Z6088 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2887,Z6833,Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4077,(R Z7747 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1671,(R Z5353 u84 84),Z1671,Z1671⟩,⟨(R Z2483 u110 110),Z6354,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3079,(R Z6978 u70 70),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R Z7261 u94 94),(R u65 Z34 65)⟩,⟨Z1156,Z4680,Z1156,Z1156⟩,⟨Z1949,Z5654,Z1949,Z1949⟩,⟨Z2662,(R Z6574 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3618,(R Z7393 u16 16),(R (R Z272 u14 14) u22 22)⟩,⟨Z1368,Z5043,Z1368,Z1368⟩,⟨Z2078,Z5982,Z2078,Z2078⟩,⟨(R u63 Z2801 63),Z6743,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z568,Z3816,Z7646,Z568⟩,⟨Z1510,(R (R Z5274 u15 15) u79 79),Z1510,Z1510⟩,⟨(R u43 Z2250 43),Z6140,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2946,(R (R Z6855 u64 64) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z958,(R (R Z4207 u15 15) u79 79),(R Z7782 u94 94),Z958⟩,⟨Z1756,(R Z5380 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z6400 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7030 u64 64) u70 70),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R (R Z7319 u16 16) u64 64),(R u65 Z71 65)⟩,⟨Z1206,(R (R Z4929 u15 15) u79 79),Z1206,Z1206⟩,⟨(R Z1990 u110 110),Z5729,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u49 Z2694 49),Z6612,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3672,(R Z7443 u64 64),(R u8 Z363 8)⟩,⟨Z1401,(R (R (R (R Z5208 u15 15) u22 22) u79 79) u87 87),Z1401,Z1401⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6014,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,Z6781,Z2844,Z2844⟩⟩,⟨⟨Z605,Z3842,Z7667,Z605⟩,⟨Z1577,(R (R Z5293 u15 15) u79 79),Z1577,Z1577⟩,⟨(R u45 Z2306 45),(R Z6242 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2979 90),(R Z6882 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z996,(R (R Z4240 u15 15) u79 79),Z7804,Z996⟩,⟨(R u107 Z1818 107),(R Z5443 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6442,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3177,Z7076,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z139,Z3506,(R Z7345 u16 16),Z139⟩,⟨Z1254,(R Z4960 u22 22),Z1254,Z1254⟩,⟨Z2034,Z5771,Z2034,Z2034⟩,⟨Z2748,(R Z6672 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z459,Z3721,Z7507,Z459⟩,⟨Z1430,(R (R (R Z5227 u15 15) u79 79) u87 87),Z1430,Z1430⟩,⟨(R Z2206 u110 110),(R Z6056 u70 70),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2871,(R Z6805 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u109 Z663 109),Z3874,(R Z7701 u94 94),(R u109 Z663 109)⟩,⟨Z1630,(R (R Z5319 u22 22) u84 84),Z1630,Z1630⟩,⟨(R u45 Z2334 45),Z6298,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z1015,(R Z4350 u22 22),(R Z7841 u64 64),Z1015⟩,⟨Z1862,(R Z5492 u22 22),Z1862,Z1862⟩,⟨Z2575,Z6480,Z2575,Z2575⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7110,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z7159,(R u65 Z20 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4599,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1887,(R Z5563 u87 87),Z1887,Z1887⟩,⟨Z2645,Z6548,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3582,(R (R Z7376 u16 16) u64 64),(R u1 Z200 1)⟩,⟨(R u90 Z1348 90),Z5017,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2060,Z5845,Z2060,Z2060⟩,⟨Z2780,(R (R Z6722 u70 70) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u90 Z505 90),Z3773,(R Z7601 u94 94),(R u90 Z505 90)⟩,⟨Z1469,(R (R Z5261 u15 15) u79 79),Z1469,Z1469⟩,⟨(R u107 Z2238 107),(R (R Z6098 u64 64) u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2891,Z6840,Z2891,Z2891⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4104,(R Z7758 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1675 u94 94),(R Z5361 u84 84),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2490 49),Z6364,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3089,(R (R Z6992 u70 70) u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3376,(R Z7297 u16 16),(R u1 Z39 1)⟩,⟨Z1160,Z4700,Z1160,Z1160⟩,⟨Z1956,Z5669,Z1956,Z1956⟩,⟨Z2671,(R Z6586 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R Z326 u15 15),Z3633,Z7399,(R Z326 u15 15)⟩,⟨Z1385,(R (R (R (R Z5194 u15 15) u79 79) u84 84) u87 87),Z1385,Z1385⟩,⟨Z2086,Z5989,Z2086,Z2086⟩,⟨Z2810,(R Z6764 u16 16),Z2810,Z2810⟩⟩,⟨⟨(R Z587 u16 16),Z3823,(R Z7651 u64 64),(R Z587 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z5279 u15 15) u79 79),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2270 107),Z6154,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2957,(R Z6862 u64 64),Z2957,Z2957⟩⟩,⟨⟨Z982,(R (R Z4212 u15 15) u79 79),(R Z7787 u94 94),Z982⟩,⟨Z1771,(R Z5388 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2515 113),Z6410,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7053 u16 16),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3446,(R Z7326 u16 16),(R u1 Z91 1)⟩,⟨Z1210,(R (R Z4933 u15 15) u79 79),Z1210,Z1210⟩,⟨(R (R Z1995 u70 70) u110 110),Z5750,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u113 Z2712 113),Z6620,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3682,(R Z7452 u64 64),(R u8 Z372 8)⟩,⟨Z1408,(R (R (R Z5213 u15 15) u22 22) u79 79),Z1408,Z1408⟩,⟨Z2155,(R Z6025 u64 64),Z2155,Z2155⟩,⟨Z2852,Z6788,Z2852,Z2852⟩⟩,⟨⟨Z610,Z3848,Z7674,Z610⟩,⟨(R u63 Z1587 63),(R (R Z5298 u15 15) u79 79),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2320 109),(R Z6256 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2985 90),(R Z6891 u70 70),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z1000,(R (R Z4244 u15 15) u79 79),(R Z7814 u64 64),Z1000⟩,⟨Z1833,(R Z5451 u22 22),Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6452,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3182 u64 64),(R Z7081 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3521,(R Z7359 u16 16),(R u8 Z154 8)⟩,⟨(R Z1279 u26 26),(R Z4969 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2043,Z5780,Z2043,Z2043⟩,⟨(R Z2757 u22 22),Z6682,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z483 u26 26),Z3735,Z7525,(R Z483 u26 26)⟩,⟨(R Z1434 u26 26),(R (R (R Z5231 u15 15) u79 79) u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2218 43),(R Z6064 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2875,(R Z6817 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z3880,(R Z7711 u64 64),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5325 u22 22) u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6308,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u107 Z3033 107),(R Z6940 u70 70),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4384 u87 87),Z7846,(R Z1065 u22 22)⟩,⟨Z1867,(R Z5499 u22 22),Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R Z6492 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3303,Z7114,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3324,Z7164,(R u65 Z24 65)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4612,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u45 Z1892 45),(R Z5570 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2649,Z6556,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z213 1),Z3601,(R Z7384 u16 16),(R u1 Z213 1)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5024,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u8 Z2064 8),(R Z5956 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2784,(R (R Z6730 u64 64) u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u43 Z522 43),Z3795,(R Z7611 u64 64),(R u43 Z522 43)⟩,⟨Z1477,(R (R Z5265 u15 15) u79 79),Z1477,Z1477⟩,⟨Z2242,Z6116,Z2242,Z2242⟩,⟨(R u49 Z2902 49),Z6844,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4194 u15 15) u22 22) u79 79),(R Z7767 u64 64),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5369 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),Z6374,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3098,(R (R Z7003 u70 70) u94 94),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R Z7302 u16 16),(R u1 Z43 1)⟩,⟨Z1164,Z4724,Z1164,Z1164⟩,⟨Z1962,Z5705,Z1962,Z1962⟩,⟨(R Z2678 u84 84),(R Z6594 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3641,Z7406,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1392,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1392,Z1392⟩,⟨(R Z2097 u72 72),(R Z5996 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6771 u16 16),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),Z3828,(R Z7656 u94 94),(R Z591 u16 16)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5283 u15 15) u79 79),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2274 107),Z6180,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2968 u26 26),Z6869,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4222 u15 15) u79 79),(R Z7792 u94 94),(R Z986 u84 84)⟩,⟨Z1780,(R Z5399 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z6420,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 Z3141 109),(R Z7062 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R Z7335 u16 16),(R u65 Z116 65)⟩,⟨(R u8 Z1220 8),(R Z4940 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2017 u47 47),Z5759,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u113 Z2719 113),(R Z6628 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z3707,(R Z7467 u64 64),Z406⟩,⟨Z1412,(R (R (R Z5217 u15 15) u22 22) u79 79),Z1412,Z1412⟩,⟨Z2177,(R Z6036 u70 70),Z2177,Z2177⟩,⟨(R Z2861 u64 64),(R Z6792 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z615,Z3860,Z7678,Z615⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5303 u15 15) u79 79),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2324 109),(R Z6262 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2989,(R (R Z6900 u64 64) u70 70),Z2989,Z2989⟩⟩,⟨⟨Z1004,(R (R Z4248 u15 15) u79 79),(R Z7826 u64 64),Z1004⟩,⟨Z1849,(R Z5475 u22 22),Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R Z6460 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3205 u110 110),Z7089,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨Z161,Z3540,(R (R Z7364 u16 16) u94 94),Z161⟩,⟨(R u90 Z1286 90),Z4991,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2048,Z5799,Z2048,Z2048⟩,⟨Z2763,Z6692,Z2763,Z2763⟩⟩,⟨⟨(R u90 Z488 90),Z3756,(R (R Z7538 u64 64) u94 94),(R u90 Z488 90)⟩,⟨(R u90 Z1443 90),(R (R Z5248 u15 15) u79 79),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6072 u70 70),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2879,Z6821,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z815 78),Z3884,(R Z7732 u64 64),(R u78 Z815 78)⟩,⟨Z1657,(R (R Z5332 u84 84) u87 87),Z1657,Z1657⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6330,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3047 u127 127),(R (R Z6950 u70 70) u94 94),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1077,Z4508,(R Z7851 u64 64),Z1077⟩,⟨Z1874,(R Z5527 u87 87),Z1874,Z1874⟩,⟨(R u113 Z2605 113),Z6504,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3307,(R Z7128 u94 94),Z3307,Z3307⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3312 u127 127),(R Z7140 u94 94),(R u1 Z4 1)⟩,⟨(R Z1091 u87 87),Z4572,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1879,(R Z5545 u87 87),Z1879,Z1879⟩,⟨Z2626,Z6524,Z2626,Z2626⟩⟩,⟨⟨(R Z189 u72 72),Z3555,(R (R (R Z7369 u16 16) u64 64) u94 94),(R Z189 u72 72)⟩,⟨(R u90 Z1335 90),Z5003,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2053 8),Z5809,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2772,(R Z6710 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z498 78),Z3762,(R Z7560 u64 64),(R u78 Z498 78)⟩,⟨(R u90 Z1452 90),(R (R Z5253 u15 15) u79 79),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2230 107),(R Z6082 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2884,(R Z6828 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4055 u15 15) u79 79),(R (R Z7740 u64 64) u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1668,(R (R Z5337 u84 84) u87 87),Z1668,Z1668⟩,⟨Z2480,(R Z6348 u64 64),Z2480,Z2480⟩,⟨(R Z3075 u64 64),(R Z6974 u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,(R Z7180 u16 16),(R u65 Z29 65)⟩,⟨Z1153,Z4644,Z1153,Z1153⟩,⟨(R u109 Z1931 109),(R Z5579 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2654,(R Z6568 u64 64),Z2654,Z2654⟩⟩,⟨⟨(R Z244 u70 70),Z3615,(R Z7389 u16 16),(R Z244 u70 70)⟩,⟨Z1361,Z5039,Z1361,Z1361⟩,⟨(R u8 Z2069 8),Z5974,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u63 Z2795 63),Z6738,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u107 Z558 107),Z3811,(R Z7643 u94 94),(R u107 Z558 107)⟩,⟨Z1506,(R (R Z5271 u15 15) u79 79),Z1506,Z1506⟩,⟨(R u43 Z2247 43),Z6126,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2934 113),(R Z6850 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z936,(R (R (R Z4200 u15 15) u79 79) u87 87),(R Z7777 u94 94),Z936⟩,⟨Z1748,(R Z5376 u84 84),Z1748,Z1748⟩,⟨(R u113 Z2507 113),Z6392,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3103,(R (R Z7021 u64 64) u70 70),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,(R Z7310 u16 16),(R u65 Z65 65)⟩,⟨Z1170,(R (R Z4926 u15 15) u79 79),Z1170,Z1170⟩,⟨Z1970,Z5722,Z1970,Z1970⟩,⟨(R u49 Z2686 49),Z6606,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3656,Z7428,(R u8 Z357 8)⟩,⟨Z1398,(R (R (R Z5204 u15 15) u79 79) u84 84),Z1398,Z1398⟩,⟨Z2102,Z6008,Z2102,Z2102⟩,⟨Z2840,(R Z6777 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z602,Z3833,Z7663,Z602⟩,⟨Z1573,(R (R Z5289 u15 15) u79 79),Z1573,Z1573⟩,⟨Z2294,(R Z6232 u64 64),Z2294,Z2294⟩,⟨Z2975,Z6875,Z2975,Z2975⟩⟩,⟨⟨Z993,(R (R Z4234 u15 15) u79 79),Z7798,Z993⟩,⟨(R u43 Z1792 43),(R Z5415 u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),Z6434,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3165,Z7070,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z7341 u16 16),(R u65 Z127 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z4949 u84 84),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2026,Z5766,Z2026,Z2026⟩,⟨Z2734,Z6656,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3715,Z7502,(R u65 Z440 65)⟩,⟨Z1421,(R (R (R Z5224 u15 15) u79 79) u87 87),Z1421,Z1421⟩,⟨(R Z2203 u110 110),(R Z6050 u70 70),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2868,Z6800,Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3866,(R Z7686 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1625,(R (R Z5310 u15 15) u79 79),Z1625,Z1625⟩,⟨(R u45 Z2330 45),(R (R Z6290 u16 16) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2999,(R (R Z6924 u16 16) u70 70),Z2999,Z2999⟩⟩,⟨⟨Z1009,(R Z4304 u84 84),(R Z7836 u64 64),Z1009⟩,⟨Z1858,(R Z5486 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2557 113),Z6474,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),Z7101,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3316,(R Z7151 u64 64),(R u1 Z14 1)⟩,⟨Z1125,Z4589,Z1125,Z1125⟩,⟨Z1884,(R Z5549 u87 87),Z1884,Z1884⟩,⟨Z2640,(R Z6536 u94 94),Z2640,Z2640⟩⟩,⟨⟨Z194,Z3575,(R Z7373 u16 16),Z194⟩,⟨(R u90 Z1342 90),Z5010,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2057,Z5833,Z2057,Z2057⟩,⟨Z2776,(R Z6716 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3767,Z7584,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1466,(R (R Z5258 u15 15) u79 79),Z1466,Z1466⟩,⟨(R u107 Z2235 107),(R Z6092 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2888,Z6834,Z2888,Z2888⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4079,Z7754,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1672 u94 94),(R Z5354 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2484 u110 110),Z6356,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3080,(R Z6979 u70 70),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R (R Z7264 u64 64) u94 94),Z35⟩,⟨Z1157,Z4684,Z1157,Z1157⟩,⟨Z1950,Z5655,Z1950,Z1950⟩,⟨Z2665,(R Z6578 u94 94),Z2665,Z2665⟩⟩,⟨⟨Z300,Z3619,(R (R Z7394 u16 16) u64 64),Z300⟩,⟨Z1369,Z5044,Z1369,Z1369⟩,⟨Z2080,Z5984,Z2080,Z2080⟩,⟨(R u63 Z2802 63),(R Z6747 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z573,Z3817,Z7647,Z573⟩,⟨(R Z1513 u94 94),(R (R Z5275 u15 15) u79 79),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2251 43),Z6146,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2947,Z6856,Z2947,Z2947⟩⟩,⟨⟨Z959,(R (R Z4208 u15 15) u79 79),(R Z7783 u94 94),Z959⟩,⟨Z1768,(R Z5383 u84 84),Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 Z3111 45),(R (R Z7033 u64 64) u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3434,(R Z7321 u16 16),(R Z87 u70 70)⟩,⟨(R u8 Z1207 8),(R (R Z4930 u15 15) u79 79),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5740,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u49 Z2699 49),Z6614,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3675,(R Z7444 u94 94),(R u8 Z365 8)⟩,⟨Z1403,(R (R (R Z5210 u15 15) u22 22) u79 79),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6016,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,Z6783,Z2846,Z2846⟩⟩,⟨⟨Z606,Z3843,Z7668,Z606⟩,⟨(R u63 Z1579 63),(R (R Z5294 u15 15) u79 79),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2309 45),(R Z6244 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2982 90),(R Z6883 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z997,(R (R Z4241 u15 15) u79 79),Z7805,Z997⟩,⟨(R u107 Z1819 107),(R Z5445 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R Z6446 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3178,Z7077,Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z141,Z3510,(R Z7347 u16 16),Z141⟩,⟨(R Z1275 u26 26),(R Z4961 u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2035,Z5772,Z2035,Z2035⟩,⟨Z2751,Z6674,Z2751,Z2751⟩⟩,⟨⟨Z463,Z3722,(R Z7511 u64 64),Z463⟩,⟨Z1431,(R (R (R Z5228 u15 15) u79 79) u87 87),Z1431,Z1431⟩,⟨(R u43 Z2212 43),(R Z6058 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,Z6806,Z2872,Z2872⟩⟩,⟨⟨(R u109 Z664 109),Z3875,(R (R Z7704 u64 64) u94 94),(R u109 Z664 109)⟩,⟨Z1636,(R (R Z5321 u22 22) u84 84),Z1636,Z1636⟩,⟨(R u45 Z2335 45),Z6300,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6932 u70 70),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z1042,(R Z4352 u22 22),(R Z7842 u64 64),Z1042⟩,⟨Z1863,(R Z5494 u22 22),Z1863,Z1863⟩,⟨(R u49 Z2576 49),Z6484,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7111,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,Z7160,(R u65 Z21 65)⟩,⟨(R Z1143 u94 94),Z4600,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1888,(R Z5564 u87 87),Z1888,Z1888⟩,⟨Z2646,Z6550,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z201 1),Z3585,(R Z7377 u16 16),(R u1 Z201 1)⟩,⟨(R u90 Z1349 90),Z5018,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2061,Z5854,Z2061,Z2061⟩,⟨Z2781,(R Z6723 u70 70),Z2781,Z2781⟩⟩,⟨⟨Z512,Z3774,(R (R Z7604 u64 64) u94 94),Z512⟩,⟨Z1471,(R (R Z5262 u15 15) u79 79),Z1471,Z1471⟩,⟨(R u107 Z2239 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2892,Z6841,Z2892,Z2892⟩⟩,⟨⟨Z883,Z4116,(R Z7762 u64 64),Z883⟩,⟨(R Z1677 u94 94),(R Z5363 u84 84),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2491 49),(R Z6366 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3093,(R Z6993 u70 70),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R (R Z7298 u16 16) u94 94),(R u1 Z40 1)⟩,⟨Z1161,Z4704,Z1161,Z1161⟩,⟨Z1959,Z5670,Z1959,Z1959⟩,⟨Z2675,(R Z6588 u94 94),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3635,Z7401,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1387,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1387,Z1387⟩,⟨Z2087,Z5990,Z2087,Z2087⟩,⟨Z2816,(R Z6767 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z588 u16 16),Z3825,(R Z7652 u94 94),(R Z588 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z5280 u15 15) u79 79),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2271 107),Z6160,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2958,Z6863,Z2958,Z2958⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z4214 u15 15) u79 79),(R Z7788 u94 94),(R (R Z983 u84 84) u87 87)⟩,⟨Z1772,(R Z5393 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z6412,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7056 u16 16),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3447,(R Z7332 u16 16),(R u1 Z100 1)⟩,⟨(R u8 Z1211 8),(R (R Z4934 u15 15) u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1996,Z5756,Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z6624,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3683,(R Z7457 u94 94),(R (R u8 Z377 8) u16 16)⟩,⟨Z1409,(R (R (R Z5214 u15 15) u22 22) u79 79),Z1409,Z1409⟩,⟨Z2172,(R Z6026 u64 64),Z2172,Z2172⟩,⟨Z2853,Z6789,Z2853,Z2853⟩⟩,⟨⟨Z612,Z3854,Z7675,Z612⟩,⟨(R u63 Z1590 63),(R (R Z5299 u15 15) u79 79),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 Z2321 109),(R (R Z6258 u16 16) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2986,(R Z6893 u70 70),Z2986,Z2986⟩⟩,⟨⟨Z1001,(R (R Z4245 u15 15) u79 79),(R Z7816 u64 64),Z1001⟩,⟨Z1837,(R Z5452 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6454,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3186,Z7083,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3522,(R (R Z7361 u16 16) u64 64),(R u8 Z158 8)⟩,⟨(R u90 Z1281 90),(R Z4970 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2044,Z5783,Z2044,Z2044⟩,⟨(R Z2759 u22 22),(R Z6686 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3737,Z7526,(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1435 u26 26),(R (R (R Z5232 u15 15) u79 79) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2222 43),(R (R Z6066 u70 70) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2876,Z6818,Z2876,Z2876⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z3881,(R Z7717 u64 64),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5329 u84 84) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2435,Z6312,Z2435,Z2435⟩,⟨(R u107 Z3035 107),(R (R Z6945 u64 64) u70 70),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z1067 u22 22),(R Z4404 u87 87),(R Z7847 u64 64),(R Z1067 u22 22)⟩,⟨Z1869,(R Z5501 u22 22),Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6494,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3304,Z7115,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R Z7166 u64 64),(R u65 Z25 65)⟩,⟨Z1149,Z4616,Z1149,Z1149⟩,⟨(R u109 Z1918 109),(R Z5572 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2650,Z6558,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z232 65),Z3602,(R Z7385 u16 16),(R u65 Z232 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5025,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2065 8),Z5960,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2786,(R Z6732 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u107 Z542 107),Z3797,(R Z7617 u64 64),(R u107 Z542 107)⟩,⟨Z1480,(R (R Z5266 u15 15) u79 79),Z1480,Z1480⟩,⟨(R u43 Z2243 43),Z6118,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2911 49),Z6845,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z4195 u15 15) u22 22) u79 79),(R Z7770 u94 94),(R (R Z908 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5370 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2496 49),Z6378,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3099,(R (R Z7005 u70 70) u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R Z7303 u16 16),(R u1 Z44 1)⟩,⟨Z1165,(R (R (R Z4921 u15 15) u79 79) u84 84),Z1165,Z1165⟩,⟨Z1963,Z5709,Z1963,Z1963⟩,⟨(R Z2679 u84 84),(R (R Z6597 u64 64) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3644,Z7408,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1393,(R (R (R Z5200 u15 15) u79 79) u84 84),Z1393,Z1393⟩,⟨(R Z2098 u72 72),Z6000,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2836 u87 87),(R Z6772 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z592,Z3829,(R Z7657 u94 94),Z592⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5285 u15 15) u79 79),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2275 107),Z6182,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2970 u26 26),Z6870,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4224 u15 15) u79 79),(R (R Z7793 u64 64) u94 94),(R Z988 u87 87)⟩,⟨Z1781,(R Z5401 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z6422,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 Z3150 109),(R Z7064 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R Z7337 u16 16),(R u65 Z117 65)⟩,⟨(R u8 Z1221 8),(R Z4941 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2018 u47 47),Z5761,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2720 113),Z6630,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3708,Z7474,(R u1 Z414 1)⟩,⟨Z1413,(R (R (R Z5218 u15 15) u22 22) u79 79),Z1413,Z1413⟩,⟨Z2178,(R (R Z6040 u16 16) u70 70),Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z6793,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z616,Z3861,Z7679,Z616⟩,⟨(R (R Z1621 u79 79) u127 127),(R (R Z5304 u15 15) u79 79),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 Z2325 109),(R Z6264 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u90 Z2990 90),(R (R Z6917 u16 16) u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z1005,(R Z4280 u84 84),(R Z7829 u64 64),Z1005⟩,⟨Z1850,(R Z5481 u22 22),Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6464,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7090,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z165,Z3545,(R (R Z7365 u16 16) u94 94),Z165⟩,⟨(R u90 Z1287 90),Z4992,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2049,Z5802,Z2049,Z2049⟩,⟨Z2764,Z6694,Z2764,Z2764⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3758,Z7540,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1445,(R (R Z5249 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u107 Z2226 107),(R Z6074 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2880,Z6822,Z2880,Z2880⟩⟩,⟨⟨(R u78 Z816 78),Z3885,(R Z7733 u94 94),(R u78 Z816 78)⟩,⟨Z1658,(R (R Z5333 u84 84) u87 87),Z1658,Z1658⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6332,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3052,(R (R Z6958 u64 64) u70 70),Z3052,Z3052⟩⟩,⟨⟨Z1078,Z4544,Z1078,Z1078⟩,⟨Z1875,(R Z5530 u87 87),Z1875,Z1875⟩,⟨(R u113 Z2612 113),Z6506,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3308,Z7129,Z3308,Z3308⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3313 u127 127),(R Z7141 u94 94),(R u1 Z8 1)⟩,⟨Z1093,Z4576,Z1093,Z1093⟩,⟨Z1880,(R Z5546 u87 87),Z1880,Z1880⟩,⟨Z2628,Z6526,Z2628,Z2628⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3557,(R Z7370 u16 16),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1336 90),Z5004,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2054,Z5811,Z2054,Z2054⟩,⟨Z2773,(R Z6712 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u90 Z499 90),Z3763,(R Z7565 u64 64),(R u90 Z499 90)⟩,⟨(R u90 Z1455 90),(R (R Z5254 u15 15) u79 79),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2232 107),(R Z6084 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,Z6829,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4056 u15 15) u79 79),Z7742,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1669,(R (R Z5338 u84 84) u87 87),Z1669,Z1669⟩,⟨Z2481,Z6350,Z2481,Z2481⟩,⟨(R Z3077 u64 64),(R Z6976 u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,(R Z7182 u16 16),(R u65 Z30 65)⟩,⟨Z1154,Z4662,Z1154,Z1154⟩,⟨Z1939,(R Z5582 u87 87),Z1939,Z1939⟩,⟨Z2659,(R Z6570 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R u8 Z251 8),Z3616,(R (R Z7391 u16 16) u64 64),(R u8 Z251 8)⟩,⟨Z1362,Z5040,Z1362,Z1362⟩,⟨Z2076,Z5978,Z2076,Z2076⟩,⟨(R u63 Z2796 63),Z6740,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z559 u79 79),Z3813,Z7644,(R Z559 u79 79)⟩,⟨Z1507,(R (R Z5272 u15 15) u79 79),Z1507,Z1507⟩,⟨(R u43 Z2248 43),Z6132,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2937 113),(R Z6851 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z941,(R (R Z4205 u15 15) u79 79),(R Z7778 u94 94),Z941⟩,⟨Z1754,(R Z5378 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z6394,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3104,(R Z7024 u70 70),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,(R Z7312 u16 16),(R u65 Z69 65)⟩,⟨Z1172,(R (R Z4927 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1975,Z5723,Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z6608,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3658,Z7429,(R u8 Z359 8)⟩,⟨Z1399,(R (R (R Z5205 u15 15) u79 79) u84 84),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6010,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R (R Z6778 u16 16) u64 64),Z2841,Z2841⟩⟩,⟨⟨Z603,Z3835,Z7664,Z603⟩,⟨Z1574,(R (R Z5290 u15 15) u79 79),Z1574,Z1574⟩,⟨(R u45 Z2299 45),(R Z6236 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2976 90),(R Z6877 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z994,(R (R Z4236 u15 15) u79 79),(R Z7802 u64 64),Z994⟩,⟨Z1807,(R (R Z5419 u22 22) u87 87),Z1807,Z1807⟩,⟨(R u49 Z2526 49),Z6438,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3167,Z7072,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R (R Z7342 u16 16) u64 64),(R u65 Z128 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z4950 u84 84),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2029,Z5769,Z2029,Z2029⟩,⟨Z2742,Z6658,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z446 65),Z3716,(R Z7503 u94 94),(R u65 Z446 65)⟩,⟨Z1422,(R (R (R Z5225 u15 15) u79 79) u87 87),Z1422,Z1422⟩,⟨(R Z2204 u110 110),(R Z6052 u70 70),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2869,Z6801,Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3868,(R Z7687 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1626,(R (R (R Z5313 u22 22) u84 84) u87 87),Z1626,Z1626⟩,⟨(R u45 Z2331 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R Z6926 u16 16) u70 70),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z1010,(R Z4336 u22 22),Z7837,Z1010⟩,⟨Z1859,(R Z5490 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z6476,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),Z7107,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7155,(R u1 Z18 1)⟩,⟨Z1128,Z4592,Z1128,Z1128⟩,⟨Z1885,(R Z5555 u87 87),Z1885,Z1885⟩,⟨Z2641,Z6540,Z2641,Z2641⟩⟩,⟨⟨(R u1 Z195 1),Z3578,(R Z7374 u16 16),(R u1 Z195 1)⟩,⟨(R u90 Z1343 90),Z5012,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2058 8),Z5838,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2778,(R Z6719 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z503 78),Z3769,(R Z7587 u64 64),(R u78 Z503 78)⟩,⟨Z1467,(R (R Z5259 u15 15) u79 79),Z1467,Z1467⟩,⟨(R u107 Z2236 107),(R Z6094 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2889,(R Z6838 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4084,Z7755,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1673 u94 94),(R Z5355 u84 84),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2485 u110 110),Z6358,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3083,(R (R Z6981 u64 64) u70 70),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R Z7293 u16 16),(R u1 Z36 1)⟩,⟨Z1158,Z4688,Z1158,Z1158⟩,⟨Z1953,Z5661,Z1953,Z1953⟩,⟨Z2666,(R Z6582 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z307 8),Z3620,(R Z7395 u16 16),(R u8 Z307 8)⟩,⟨Z1371,Z5048,Z1371,Z1371⟩,⟨Z2081,Z5986,Z2081,Z2081⟩,⟨(R u63 Z2804 63),Z6754,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z579,Z3818,Z7648,Z579⟩,⟨(R Z1514 u94 94),(R (R Z5277 u15 15) u79 79),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2252 43),Z6148,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2949,Z6857,Z2949,Z2949⟩⟩,⟨⟨Z960,(R (R Z4209 u15 15) u79 79),(R Z7784 u94 94),Z960⟩,⟨Z1769,(R Z5385 u84 84),Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z6404,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 Z3115 45),(R (R Z7035 u64 64) u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z88,Z3437,(R (R Z7323 u16 16) u94 94),Z88⟩,⟨Z1208,(R (R Z4931 u15 15) u79 79),Z1208,Z1208⟩,⟨(R (R Z1993 u70 70) u110 110),Z5741,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u49 Z2700 49),Z6616,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3677,Z7447,(R u8 Z366 8)⟩,⟨Z1404,(R (R (R Z5211 u15 15) u22 22) u79 79),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6020,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,(R Z6784 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z608,Z3845,(R Z7672 u64 64),Z608⟩,⟨(R u63 Z1581 63),(R (R Z5295 u15 15) u79 79),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6248 u16 16),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z2983,(R (R Z6885 u16 16) u70 70),Z2983,Z2983⟩⟩,⟨⟨Z998,(R (R Z4242 u15 15) u79 79),(R Z7807 u64 64),Z998⟩,⟨(R u107 Z1827 107),(R Z5447 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),(R Z6448 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3179 u64 64),Z7078,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3517,(R (R Z7353 u16 16) u94 94),(R u8 Z147 8)⟩,⟨(R Z1276 u26 26),(R Z4962 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2038,Z5777,Z2038,Z2038⟩,⟨Z2755,Z6676,Z2755,Z2755⟩⟩,⟨⟨Z474,Z3724,(R Z7521 u64 64),Z474⟩,⟨Z1432,(R (R (R Z5229 u15 15) u79 79) u87 87),Z1432,Z1432⟩,⟨(R u43 Z2213 43),(R Z6060 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,Z6808,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z698 78),Z3878,Z7706,(R u78 Z698 78)⟩,⟨(R Z1647 u64 64),(R (R Z5323 u22 22) u84 84),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2337 45),Z6302,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z6936 u70 70),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z1063 u22 22),(R Z4360 u22 22),Z7843,(R Z1063 u22 22)⟩,⟨Z1864,(R Z5496 u22 22),Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z6486,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3301,Z7112,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,(R Z7162 u64 64),(R u65 Z22 65)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4604,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1889,(R Z5567 u87 87),Z1889,Z1889⟩,⟨Z2647,Z6552,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z205 1),Z3598,(R (R Z7382 u16 16) u64 64),(R u1 Z205 1)⟩,⟨(R u90 Z1353 90),Z5019,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2062 8),Z5860,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2782,(R Z6725 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u43 Z516 43),Z3793,Z7606,(R u43 Z516 43)⟩,⟨Z1474,(R (R Z5263 u15 15) u79 79),Z1474,Z1474⟩,⟨(R u107 Z2240 107),(R Z6108 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2893,Z6842,Z2893,Z2893⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R (R Z4192 u15 15) u79 79) u84 84),Z7763,(R (R Z904 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5364 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),(R Z6368 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3095,(R Z6995 u70 70),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R Z7299 u16 16),(R u1 Z41 1)⟩,⟨Z1162,Z4712,Z1162,Z1162⟩,⟨Z1960,Z5682,Z1960,Z1960⟩,⟨(R Z2676 u84 84),(R Z6590 u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3637,(R Z7402 u94 94),(R (R Z348 u72 72) u79 79)⟩,⟨Z1388,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1388,Z1388⟩,⟨Z2089,Z5992,Z2089,Z2089⟩,⟨Z2819,(R Z6769 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z589,Z3826,(R Z7654 u94 94),Z589⟩,⟨Z1523,(R (R Z5281 u15 15) u79 79),Z1523,Z1523⟩,⟨(R u107 Z2272 107),(R Z6166 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2960,Z6864,Z2960,Z2960⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z4216 u15 15) u79 79),(R (R Z7790 u64 64) u94 94),(R (R Z984 u84 84) u87 87)⟩,⟨Z1778,(R Z5394 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R Z6414 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 Z3137 109),(R Z7060 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3449,(R Z7333 u16 16),(R u1 Z101 1)⟩,⟨(R u8 Z1218 8),(R (R Z4935 u15 15) u79 79),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2006,Z5757,Z2006,Z2006⟩,⟨(R u113 Z2714 113),(R Z6625 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3684,(R (R Z7460 u64 64) u94 94),(R (R u8 Z378 8) u16 16)⟩,⟨Z1410,(R (R (R Z5215 u15 15) u22 22) u79 79),Z1410,Z1410⟩,⟨Z2175,(R Z6028 u64 64),Z2175,Z2175⟩,⟨Z2856,Z6790,Z2856,Z2856⟩⟩,⟨⟨Z613,Z3858,Z7676,Z613⟩,⟨Z1599,(R (R Z5300 u15 15) u79 79),Z1599,Z1599⟩,⟨(R u109 Z2322 109),(R (R Z6260 u16 16) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2987 90),(R Z6895 u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z1002,(R (R Z4246 u15 15) u79 79),Z7820,Z1002⟩,⟨Z1840,(R Z5454 u22 22),Z1840,Z1840⟩,⟨(R u113 Z2550 113),Z6456,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3189,Z7085,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3524,(R (R Z7362 u16 16) u94 94),(R u8 Z159 8)⟩,⟨(R u90 Z1283 90),(R Z4974 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2046,Z5791,Z2046,Z2046⟩,⟨(R Z2760 u22 22),(R Z6688 u64 64),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3738,(R Z7534 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),(R (R (R Z5233 u15 15) u79 79) u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2223 43),(R (R Z6068 u70 70) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2877,Z6819,Z2877,Z2877⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z3882,(R Z7726 u64 64),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5330 u84 84) u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6316 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R u107 Z3041 107),(R Z6947 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1068,(R Z4408 u87 87),(R Z7848 u64 64),Z1068⟩,⟨Z1870,(R Z5522 u87 87),Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6496,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3305,(R Z7117 u64 64),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R Z7169 u64 64),(R u65 Z26 65)⟩,⟨Z1150,Z4632,Z1150,Z1150⟩,⟨(R u109 Z1924 109),(R Z5574 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2651,Z6560,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z233 65),Z3604,(R Z7386 u16 16),(R u65 Z233 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5026,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2066,(R Z5968 u16 16),Z2066,Z2066⟩,⟨Z2787,Z6733,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),Z3799,(R Z7626 u64 64),(R u107 Z547 107)⟩,⟨Z1481,(R (R Z5268 u15 15) u79 79),Z1481,Z1481⟩,⟨(R u43 Z2244 43),Z6120,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2916,Z6846,Z2916,Z2916⟩⟩,⟨⟨(R u90 Z926 90),(R (R (R Z4196 u15 15) u22 22) u79 79),(R Z7772 u94 94),(R u90 Z926 90)⟩,⟨Z1731,(R Z5371 u84 84),Z1731,Z1731⟩,⟨(R u49 Z2499 49),Z6384,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3100,(R (R (R Z7008 u64 64) u70 70) u94 94),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,(R Z7304 u16 16),(R u1 Z45 1)⟩,⟨Z1166,(R (R (R Z4922 u15 15) u22 22) u79 79),Z1166,Z1166⟩,⟨Z1964,Z5715,Z1964,Z1964⟩,⟨(R Z2680 u84 84),(R (R Z6598 u64 64) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3652,(R Z7410 u64 64),(R (R Z352 u79 79) u87 87)⟩,⟨Z1394,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1394,Z1394⟩,⟨(R Z2099 u72 72),Z6002,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6773 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z593,Z3830,(R (R Z7659 u64 64) u94 94),Z593⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z5286 u15 15) u79 79),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2276 107),Z6186,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2971 u26 26),Z6871,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z990,(R (R Z4226 u15 15) u79 79),(R (R Z7795 u64 64) u94 94),Z990⟩,⟨Z1782,(R Z5408 u84 84),Z1782,Z1782⟩,⟨Z2522,Z6426,Z2522,Z2522⟩,⟨(R u109 Z3151 109),(R Z7065 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R Z7338 u16 16),(R u65 Z118 65)⟩,⟨(R Z1223 u22 22),(R Z4942 u84 84),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R Z2020 u47 47),Z5763,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u113 Z2725 113),Z6634,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3710,Z7480,(R u1 Z417 1)⟩,⟨Z1418,(R (R (R Z5219 u15 15) u22 22) u79 79),Z1418,Z1418⟩,⟨Z2195,(R Z6044 u70 70),Z2195,Z2195⟩,⟨(R Z2865 u64 64),Z6794,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z617,Z3862,(R Z7681 u64 64),Z617⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R Z5305 u15 15) u79 79),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2326 109),(R Z6276 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u90 Z2991 90),(R (R Z6920 u16 16) u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1006,(R Z4289 u84 84),(R Z7832 u64 64),Z1006⟩,⟨Z1851,(R Z5482 u22 22),Z1851,Z1851⟩,⟨(R u113 Z2554 113),Z6466,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R (R Z3208 u94 94) u110 110),Z7091,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z176,Z3546,(R (R Z7366 u16 16) u94 94),Z176⟩,⟨Z1292,Z4997,Z1292,Z1292⟩,⟨Z2050,Z5805,Z2050,Z2050⟩,⟨Z2769,(R Z6698 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u78 Z492 78),Z3759,(R Z7545 u64 64),(R u78 Z492 78)⟩,⟨Z1446,(R (R Z5250 u15 15) u79 79),Z1446,Z1446⟩,⟨(R u107 Z2227 107),(R Z6076 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2881,Z6823,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z819 78),Z3886,(R Z7735 u94 94),(R u78 Z819 78)⟩,⟨Z1659,(R (R Z5334 u84 84) u87 87),Z1659,Z1659⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6336,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3067,(R (R Z6970 u64 64) u70 70),Z3067,Z3067⟩⟩,⟨⟨Z1088,Z4556,Z1088,Z1088⟩,⟨Z1876,(R Z5533 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z6514,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3309,Z7131,Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3314 u127 127),(R (R Z7144 u64 64) u94 94),(R u1 Z9 1)⟩,⟨(R Z1094 u87 87),Z4580,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1881,(R Z5547 u87 87),Z1881,Z1881⟩,⟨Z2633,(R Z6532 u64 64),Z2633,Z2633⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3559,(R Z7371 u16 16),(R (R Z192 u72 72) u84 84)⟩,⟨(R u90 Z1337 90),Z5006,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2055,Z5814,Z2055,Z2055⟩,⟨Z2774,(R Z6713 u70 70),Z2774,Z2774⟩⟩,⟨⟨Z500,Z3764,Z7572,Z500⟩,⟨Z1458,(R (R Z5255 u15 15) u79 79),Z1458,Z1458⟩,⟨(R u107 Z2233 107),(R Z6086 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2886,Z6832,Z2886,Z2886⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4060 u84 84),Z7743,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1670,(R Z5352 u84 84),Z1670,Z1670⟩,⟨(R Z2482 u110 110),Z6352,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R Z3078 u64 64),(R Z6977 u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,(R Z7237 u64 64),(R u65 Z32 65)⟩,⟨Z1155,Z4676,Z1155,Z1155⟩,⟨Z1943,Z5653,Z1943,Z1943⟩,⟨Z2660,(R Z6572 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z260 8),Z3617,(R Z7392 u16 16),(R u8 Z260 8)⟩,⟨Z1365,Z5042,Z1365,Z1365⟩,⟨Z2077,Z5980,Z2077,Z2077⟩,⟨Z2797,Z6742,Z2797,Z2797⟩⟩,⟨⟨Z565,Z3814,Z7645,Z565⟩,⟨Z1509,(R (R Z5273 u15 15) u79 79),Z1509,Z1509⟩,⟨(R u43 Z2249 43),(R Z6134 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2942,(R Z6852 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z957,(R (R Z4206 u15 15) u79 79),(R (R Z7781 u64 64) u94 94),Z957⟩,⟨Z1755,(R Z5379 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6396,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3105,(R (R Z7026 u64 64) u70 70),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,(R Z7314 u16 16),(R u65 Z70 65)⟩,⟨Z1201,(R (R Z4928 u15 15) u79 79),Z1201,Z1201⟩,⟨Z1981,Z5728,Z1981,Z1981⟩,⟨(R u49 Z2692 49),Z6610,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3671,(R Z7433 u64 64),(R u8 Z360 8)⟩,⟨Z1400,(R (R (R Z5206 u15 15) u79 79) u84 84),Z1400,Z1400⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6012,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,Z6779,Z2843,Z2843⟩⟩,⟨⟨Z604,Z3840,(R Z7666 u64 64),Z604⟩,⟨(R u63 Z1576 63),(R (R Z5292 u15 15) u79 79),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2300 45),(R Z6240 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2978,(R Z6880 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z995,(R (R Z4238 u15 15) u79 79),Z7803,Z995⟩,⟨(R u107 Z1815 107),(R (R Z5423 u22 22) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z6440,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3176,(R Z7073 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R (R Z7344 u16 16) u94 94),(R u65 Z130 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R Z4957 u22 22),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2032,Z5770,Z2032,Z2032⟩,⟨Z2745,(R Z6670 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z455,Z3719,Z7506,Z455⟩,⟨Z1423,(R (R (R Z5226 u15 15) u79 79) u87 87),Z1423,Z1423⟩,⟨Z2205,(R Z6054 u70 70),Z2205,Z2205⟩,⟨Z2870,Z6803,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3873,Z7689,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1627,(R (R Z5317 u22 22) u84 84),Z1627,Z1627⟩,⟨(R u45 Z2332 45),Z6296,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u43 Z3009 43),(R (R Z6928 u16 16) u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1014,(R Z4338 u22 22),(R Z7839 u64 64),Z1014⟩,⟨Z1860,(R Z5491 u22 22),Z1860,Z1860⟩,⟨Z2574,Z6478,Z2574,Z2574⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7108,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z7158,(R u65 Z19 65)⟩,⟨Z1134,Z4597,Z1134,Z1134⟩,⟨Z1886,(R Z5556 u87 87),Z1886,Z1886⟩,⟨Z2642,Z6542,Z2642,Z2642⟩⟩,⟨⟨(R u1 Z199 1),Z3579,(R Z7375 u16 16),(R u1 Z199 1)⟩,⟨(R u90 Z1347 90),Z5014,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2059 8),Z5844,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2779,(R Z6721 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3771,Z7589,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1468,(R (R Z5260 u15 15) u79 79),Z1468,Z1468⟩,⟨(R u107 Z2237 107),(R Z6096 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2890,(R Z6839 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4088,Z7756,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1674 u94 94),(R Z5360 u84 84),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2486,Z6362,Z2486,Z2486⟩,⟨Z3085,(R (R Z6991 u64 64) u70 70),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,(R Z7295 u16 16),(R u1 Z38 1)⟩,⟨Z1159,Z4696,Z1159,Z1159⟩,⟨Z1955,Z5667,Z1955,Z1955⟩,⟨Z2668,(R Z6584 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z310 8),Z3632,(R (R Z7396 u16 16) u64 64),(R u8 Z310 8)⟩,⟨Z1383,(R (R (R (R Z5193 u15 15) u22 22) u79 79) u84 84),Z1383,Z1383⟩,⟨Z2083,Z5988,Z2083,Z2083⟩,⟨(R u63 Z2807 63),Z6758,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z586 u16 16),Z3820,Z7649,(R Z586 u16 16)⟩,⟨(R Z1515 u94 94),(R (R Z5278 u15 15) u79 79),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2269 107),Z6152,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2952,Z6858,Z2952,Z2952⟩⟩,⟨⟨Z962,(R (R Z4211 u15 15) u79 79),(R (R Z7786 u64 64) u94 94),Z962⟩,⟨Z1770,(R Z5387 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z6406,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7036 u64 64) u70 70),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,(R Z7324 u16 16),(R u1 Z89 1)⟩,⟨(R u8 Z1209 8),(R (R Z4932 u15 15) u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5744,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u113 Z2708 113),Z6618,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3680,Z7448,(R u8 Z369 8)⟩,⟨Z1407,(R (R (R Z5212 u15 15) u22 22) u79 79),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6022,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2850,Z6787,Z2850,Z2850⟩⟩,⟨⟨Z609,Z3847,Z7673,Z609⟩,⟨(R u63 Z1585 63),(R (R Z5296 u15 15) u79 79),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2319 109),(R Z6254 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2984,(R Z6889 u70 70),Z2984,Z2984⟩⟩,⟨⟨Z999,(R (R Z4243 u15 15) u79 79),(R Z7811 u64 64),Z999⟩,⟨(R u107 Z1828 107),(R Z5449 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6450,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3181 u64 64),Z7079,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3519,(R Z7354 u16 16),(R u8 Z152 8)⟩,⟨(R Z1278 u26 26),(R Z4964 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2041,Z5779,Z2041,Z2041⟩,⟨(R Z2756 u22 22),Z6680,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3733,(R Z7522 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1433,(R (R (R Z5230 u15 15) u79 79) u87 87),Z1433,Z1433⟩,⟨(R u43 Z2214 43),(R Z6062 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2874,Z6812,Z2874,Z2874⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z3879,Z7708,(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5324 u22 22) u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6304,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u107 Z3028 107),(R (R Z6937 u70 70) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z1064 u22 22),(R Z4379 u87 87),(R Z7845 u64 64),(R Z1064 u22 22)⟩,⟨Z1866,(R Z5497 u22 22),Z1866,Z1866⟩,⟨(R u49 Z2587 49),(R Z6490 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3302,Z7113,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3323,Z7163,(R u65 Z23 65)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4608,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1890,(R Z5569 u87 87),Z1890,Z1890⟩,⟨Z2648,Z6554,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z206 1),Z3599,(R Z7383 u16 16),(R u1 Z206 1)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5023,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2063,(R Z5954 u70 70),Z2063,Z2063⟩,⟨Z2783,(R Z6726 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u43 Z521 43),Z3794,Z7608,(R u43 Z521 43)⟩,⟨Z1475,(R (R Z5264 u15 15) u79 79),Z1475,Z1475⟩,⟨(R u107 Z2241 107),Z6112,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2898 49),Z6843,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R (R Z4193 u15 15) u22 22) u79 79),(R Z7765 u64 64),(R (R Z905 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5367 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2494 49),Z6372,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3096,(R Z6996 u70 70),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,(R Z7301 u16 16),(R u1 Z42 1)⟩,⟨Z1163,Z4716,Z1163,Z1163⟩,⟨Z1961,Z5685,Z1961,Z1961⟩,⟨(R Z2677 u84 84),(R Z6592 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3639,Z7405,(R (R Z349 u72 72) u87 87)⟩,⟨Z1391,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1391,Z1391⟩,⟨Z2092,(R Z5994 u94 94),Z2092,Z2092⟩,⟨(R Z2834 u127 127),(R (R Z6770 u16 16) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z3827,(R Z7655 u94 94),(R Z590 u16 16)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z5282 u15 15) u79 79),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2273 107),(R Z6168 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2963,(R Z6868 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z4220 u15 15) u79 79),(R Z7791 u94 94),(R (R Z985 u84 84) u87 87)⟩,⟨Z1779,(R Z5395 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z6418,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 Z3139 109),(R Z7061 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R (R Z7334 u16 16) u94 94),(R u65 Z115 65)⟩,⟨Z1219,(R (R Z4938 u84 84) u87 87),Z1219,Z1219⟩,⟨Z2012,Z5758,Z2012,Z2012⟩,⟨(R u113 Z2718 113),(R Z6626 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3686,Z7462,(R (R u8 Z379 8) u16 16)⟩,⟨Z1411,(R (R (R Z5216 u15 15) u22 22) u79 79),Z1411,Z1411⟩,⟨Z2176,(R Z6032 u70 70),Z2176,Z2176⟩,⟨Z2859,Z6791,Z2859,Z2859⟩⟩,⟨⟨Z614,Z3859,(R Z7677 u64 64),Z614⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z5301 u15 15) u79 79),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2323 109),(R Z6261 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2988 90),(R Z6898 u70 70),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z1003,(R (R Z4247 u15 15) u79 79),(R Z7822 u64 64),Z1003⟩,⟨Z1847,(R Z5473 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R Z6458 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3195,(R Z7086 u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3525,(R (R Z7363 u16 16) u94 94),(R u8 Z160 8)⟩,⟨(R u90 Z1284 90),(R Z4977 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2047,Z5792,Z2047,Z2047⟩,⟨Z2762,Z6690,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z486 78),Z3741,(R Z7535 u94 94),(R u78 Z486 78)⟩,⟨(R u90 Z1442 90),(R (R Z5247 u15 15) u79 79),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2224 43),(R Z6070 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R Z6820 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z3883,(R Z7731 u64 64),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨Z1656,(R (R Z5331 u84 84) u87 87),Z1656,Z1656⟩,⟨(R (R Z2457 u16 16) u47 47),Z6320,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R u107 Z3045 107),(R Z6949 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1076,(R Z4412 u87 87),(R Z7850 u64 64),Z1076⟩,⟨Z1873,(R Z5524 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z6502,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3306,(R Z7127 u64 64),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R Z7171 u64 64),(R u65 Z27 65)⟩,⟨Z1151,Z4636,Z1151,Z1151⟩,⟨(R u109 Z1925 109),(R Z5577 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2652,Z6562,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R (R Z7387 u16 16) u64 64),(R u65 Z237 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5032,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u8 Z2067 8),Z5970,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u63 Z2789 63),Z6734,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u107 Z548 107),Z3800,Z7637,(R u107 Z548 107)⟩,⟨Z1503,(R (R Z5269 u15 15) u79 79),Z1503,Z1503⟩,⟨(R u43 Z2245 43),Z6122,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2921 113),(R Z6847 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 Z927 90),(R (R (R Z4197 u15 15) u79 79) u87 87),(R (R Z7775 u64 64) u94 94),(R u90 Z927 90)⟩,⟨Z1742,(R Z5373 u84 84),Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z6386,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3101,(R Z7010 u70 70),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R (R Z7306 u16 16) u64 64),(R u65 Z63 65)⟩,⟨Z1167,(R (R (R Z4923 u15 15) u79 79) u87 87),Z1167,Z1167⟩,⟨Z1965,Z5719,Z1965,Z1965⟩,⟨Z2681,(R (R Z6600 u64 64) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z354 8),Z3653,(R Z7422 u64 64),(R u8 Z354 8)⟩,⟨Z1395,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1395,Z1395⟩,⟨(R Z2100 u72 72),Z6005,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6774 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z596,Z3831,Z7661,Z596⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5287 u15 15) u79 79),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2277 107),Z6188,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2972 u26 26),Z6872,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z991,(R (R Z4228 u15 15) u79 79),(R (R Z7796 u64 64) u94 94),Z991⟩,⟨Z1784,(R Z5409 u84 84),Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6430,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3153 u127 127),(R (R Z7067 u16 16) u64 64),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R Z7339 u16 16),(R u65 Z125 65)⟩,⟨Z1242,(R Z4944 u84 84),Z1242,Z1242⟩,⟨(R Z2021 u47 47),Z5764,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u113 Z2726 113),Z6638,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3712,(R Z7482 u64 64),(R u1 Z420 1)⟩,⟨Z1419,(R (R (R Z5220 u15 15) u22 22) u79 79),Z1419,Z1419⟩,⟨Z2201,(R Z6046 u70 70),Z2201,Z2201⟩,⟨(R Z2866 u64 64),Z6796,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z618,Z3863,Z7682,Z618⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R Z5307 u15 15) u79 79),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u109 Z2327 109),(R Z6284 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u90 Z2992 90),(R (R Z6922 u16 16) u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z1007,(R Z4296 u84 84),Z7833,Z1007⟩,⟨Z1853,(R Z5483 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6470,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7093,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z182,Z3547,(R (R Z7367 u16 16) u94 94),Z182⟩,⟨Z1293,Z4999,Z1293,Z1293⟩,⟨Z2051,Z5807,Z2051,Z2051⟩,⟨Z2770,(R Z6700 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z496 78),Z3760,Z7552,(R u78 Z496 78)⟩,⟨Z1449,(R (R Z5251 u15 15) u79 79),Z1449,Z1449⟩,⟨(R u107 Z2228 107),(R Z6078 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2882,Z6824,Z2882,Z2882⟩⟩,⟨⟨Z822,(R (R Z4053 u15 15) u79 79),(R Z7736 u94 94),Z822⟩,⟨Z1660,(R (R Z5335 u84 84) u87 87),Z1660,Z1660⟩,⟨Z2478,Z6340,Z2478,Z2478⟩,⟨(R Z3073 u64 64),(R Z6972 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z1089 u87 87),Z4560,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1877,(R Z5543 u87 87),Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z6516,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3310,Z7132,Z3310,Z3310⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39229 ok39229)
