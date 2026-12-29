import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s38974 : Store4 := (N (N (N (N (N (L 3589 206093 3589 3589) (L 7661178405 17347424090208 7661178405 7661178405) (L 5912387943877872648 8953896059334700 5912387943877872648 5912387943877872648) (L 64872167 14319189794830 64872167 64872167)) (N (L 27022140041 204101 27022140041 27022140041) (L 31855037069 24469072926 31855037069 31855037069) (L 15187877449 28369295372 15187877449 15187877449) (L 12814822679300140 22323153956 12814822679300140 12814822679300140)) (N (L 6581132813 215971 6581132813 6581132813) (L 49629845 33878505556 49629845 49629845) (L 126681 28369842232 126681 126681) (L 32408981712 16379960389680 32408981712 32408981712)) (N (L 9998687764228108 62971939 9998687764228108 9998687764228108) (L 25954184863 16522768597020 25954184863 25954184863) (L 114335 49877000 114335 114335) (L 17144231350488 32810002536 17144231350488 17144231350488))) (N (N (L 83603 220445 83603 83603) (L 14107828777 30102568976 14107828777 14107828777) (L 8177645701662856 8739906291539008 8177645701662856 8177645701662856) (L 16267907625 11704364717092 16267907625 16267907625)) (N (L 40705675 206161 40705675 40705675) (L 29120015 30108860456 29120015 29120015) (L 32401366729 28369299476 32401366729 32401366729) (L 66443949 15968194580516 66443949 66443949)) (N (L 28089589385 217471 28089589385 28089589385) (L 10915271776429094 13765120637980 10915271776429094 10915271776429094) (L 31765065 31999229038 31765065 31765065) (L 13097123365570644 16248963387440 13097123365570644 13097123365570644)) (N (L 7824008820896910 26213891100 7824008820896910 7824008820896910) (L 42966741040 8948396622106654 42966741040 42966741040) (L 58983 5992632050796556 58983 58983) (lf 66975475))) (N (N (L 51712645 216367 51712645 51712645) (L 15967659052168 8456088408053776 15967659052168 15967659052168) (L 62241489 8954174695340104 62241489 62241489) (L 31332864681 15965777612842 31332864681 31332864681)) (N (L 9432439139080708 215393 9432439139080708 9432439139080708) (L 8737020457 26891292726 8737020457 8737020457) (L 43603 14524548673572 43603 43603) (L 34288291535 8175441015762982 34288291535 34288291535)) (N (L 47000211 83484 47000211 47000211) (L 8668436978551958 16515789248540 8668436978551958 8668436978551958) (L 113363 9638992943112 113363 113363) (L 64342741 26356578372 64342741 64342741)) (N (L 84643 13770109259806 84643 84643) (L 104131 8881051534403614 104131 104131) (L 124579 14318920835084 124579 124579) (lf 17418838718652))) (N (N (L 43855495 210235 43855495 43855495) (L 6051088909 8953892301238288 6051088909 6051088909) (L 6020685853485732934 14518635730952 6020685853485732934 6020685853485732934) (L 28087851 31187877992 28087851 28087851)) (N (L 20717063 203117 20717063 20717063) (L 63794867 27701320776 63794867 63794867) (L 8599858840176788 55397414 8599858840176788 8599858840176788) (L 15195218481 14318928699434 15195218481 15195218481)) (N (L 48049811 47744566 48049811 48049811) (L 65372857 14183076237340 65372857 65372857) (L 32815701 6485350165793800 32815701 32815701) (L 66973367 64059508 66973367 66973367)) (N (L 85543 15420057501768 85543 85543) (L 27038279 8952246255009832 27038279 27038279) (L 61196997 12942115886094 61196997 61196997) (lf 203659)))) (N (N (N (L 69253 216337 69253 69253) (L 6587436553 17349571573872 6587436553 6587436553) (L 31325523593 8740317266225206 31325523593 31325523593) (L 60657319 8388193296097294 60657319 60657319)) (N (L 13766479907972 216393 13766479907972 13766479907972) (L 16241060825228 28495620126 16241060825228 16241060825228) (L 15187877393 14522126978062 15187877393 15187877393) (L 66444011 8315216164049956 66444011 66444011)) (N (L 10884489743 201607 10884489743 10884489743) (L 12944004434068 33881651296 12944004434068 12944004434068) (L 108183 16383603694648 108183 108183) (L 64349875 27966611504 64349875 64349875)) (N (L 19666394952726 65073187 19666394952726 19666394952726) (L 25819966622 17074673999900 25819966622 25819966622) (L 24202299619416 11014211902476 24202299619416 24202299619416) (lf 17144228196536))) (N (N (L 5509637 217375 5509637 5509637) (L 22726658697 34129116176 22726658697 22726658697) (L 106187 8741143242129472 106187 106187) (L 6489413298764681256 16239850215460 6489413298764681256 6489413298764681256)) (N (L 53302923 218453 53302923 53302923) (L 20768058526734 34135407656 20768058526734 20768058526734) (L 32401366673 16383594257428 32401366673 32401366673) (L 29679207 27960320036 29679207 29679207)) (N (L 28093784717 42803216 28093784717 28093784717) (L 25684176551 16513910193180 25684176551 25684176551) (L 59093705 55412804 59093705 59093705) (L 34021435093 61921328 34021435093 34021435093)) (N (L 30241275537 26894700572 30241275537 30241275537) (L 25953661601 8737565265909790 25953661601 25953661601) (L 120549 8314800625960972 120549 120549) (lf 13378667733375068))) (N (N (L 43330181 207153 43330181 43330181) (L 22027 7261194137665552 22027 22027) (L 62229133 8954175500646478 62229133 62229133) (L 33481396905 44646442 33481396905 33481396905)) (N (L 23257750149 221537 23257750149 23257750149) (L 15183667757 32260022326 15183667757 15183667757) (L 124627 14527769911332 124627 124627) (L 17487022118094 16380511968294 17487022118094 17487022118094)) (N (L 11416119827 42810398 11416119827 11416119827) (L 16257413687 13768341875740 16257413687 16257413687) (L 128735 12938356202504 128735 128735) (L 31780407 97468 31780407 31780407)) (N (L 84517 17068646789160 84517 84517) (L 5840189336398889988 8742238190362654 5840189336398889988 5840189336398889988) (L 28627557 31712139276 28627557 28627557) (lf 26267916754014))) (N (N (L 9802355207 220475 9802355207 9802355207) (L 14642600485 47737884 14642600485 14642600485) (L 6020685853350202382 15346490689544 6020685853350202382 6020685853350202382) (L 62248619 97440 62248619 62248619)) (N (L 21378702983 211313 21378702983 21378702983) (L 48588437 33338486856 48588437 48588437) (L 61017 55408688 61017 61017) (L 6633282059200667696 49370154 6633282059200667696 6633282059200667696)) (N (L 12528190825606 50366016 12528190825606 12528190825606) (L 32269867 17069305270300 32269867 32269867) (L 115421 12662652035080 115421 115421) (L 16271069753 31189946436 16271069753 16271069753)) (N (L 27029031 17481633430600 27029031 27029031) (L 60658375 8738254339730476 60658375 60658375) (L 62245541 25270181902 62245541 62245541) (lf 207763)))) (N (N (N (L 99973 202005 99973 99973) (L 14103629321 21244165136 14103629321 14103629321) (L 29178038921 7261750335934528 29178038921 29178038921) (L 15194181161 11703824700436 15194181161 15194181161)) (N (L 3938827 209227 3938827 3938827) (L 12867111 33864349726 12867111 12867111) (L 15192072721 28369820686 15192072721 15192072721) (L 63298277 25544384548 63298277 63298277)) (N (L 10884489737 215421 10884489737 10884489737) (L 16792832002196 34154282096 16792832002196 16792832002196) (L 126615 28374562896 126615 126615) (L 8813030826419378 96304 8813030826419378 8813030826419378)) (N (L 21650814607 66123811 21650814607 21650814607) (L 17480567057566 17488066179100 17480567057566 17480567057566) (L 15491736383696 5780426305054732 15491736383696 15491736383696) (lf 32831083))) (N (N (L 9705989 199973 9705989 9705989) (L 31317118601 12526286288912 31317118601 31317118601) (L 54367883 8882980243169344 54367883 54367883) (L 33481412297 25276530726 33481412297 33481412297)) (N (L 6047406603 218455 6047406603 6047406603) (L 12868113 27693980716 12868113 12868113) (L 63292113 28368257080 63292113 63292113) (L 33349227 8385585177187366 33349227 33349227)) (N (L 14313150027912 13426105548816 14313150027912 14313150027912) (L 25683650215 13766462820380 25683650215 25683650215) (L 47691 60925544 47691 47691) (L 34022484693 25550745656 34022484693 34022484693)) (N (L 30107057296 32263430172 30107057296 30107057296) (L 25953925280 8457464676646942 25953925280 25953925280) (L 120551 8315212942824460 120551 120551) (lf 34023009005))) (N (N (L 3936775 207155 3936775 3936775) (L 31452124834 8950044010512400 31452124834 31452124834) (L 16245766850700 8882982927523924 16245766850700 16245766850700) (L 8741766846058664 31180509232 8741766846058664 8741766846058664)) (N (L 73231 207203 73231 73231) (L 15179469329 26893914176 15179469329 15179469329) (L 15725791765 16383598451748 15725791765 15725791765) (L 15195757161 25277521962 15195757161 15195757161)) (N (L 55913093 44074536 55913093 55913093) (L 21456597838888 13769684058140 21456597838888 21456597838888) (L 128715 25274945544 128715 128715) (L 31247927 15970885226576 31247927 31247927)) (N (L 10280713976038404 17068647837740 10280713976038404 10280713976038404) (L 52791941 7471616398224424 52791941 52791941) (L 30726757 16376747580430 30726757 30726757) (lf 17557085609182))) (N (N (L 9293627404848132 215361 9293627404848132 9293627404848132) (L 25412589221 55617564 25412589221 25412589221) (L 32132402831 28369293320 32132402831 32132402831) (L 65918635 60899432 65918635 65918635)) (N (L 27824823943 219505 27824823943 27824823943) (L 47008405 30118821966 47008405 47008405) (L 48663 28374507568 48663 48663) (L 32409246441 31183130666 32409246441 32409246441)) (N (L 15899 52528712 15899 15899) (L 42176369690 16520352668700 42176369690 42176369690) (L 129757 35676168 129757 129757) (L 6777679273082794040 8600957656027216 6777679273082794040 6777679273082794040)) (N (L 31052353159 15421642156099 31052353159 31052353159) (L 8106588688450694 7895890987624492 8106588688450694 8106588688450694) (L 118375 37249038 118375 118375) (lf 198921)))) (N (N (N (L 99975 211229 99975 99975) (L 7661177353 25807585296 7661177353 7661177353) (L 7614145052117128 8880231464079424 7614145052117128 7614145052117128) (L 16267921993 38821908 16267921993 16267921993)) (N (L 37558923 216399 37558923 37558923) (L 29123111 25813876776 29123111 29123111) (L 59089615 16795909548046 59089615 59089615) (L 63298221 8175440747327524 63298221 63298221)) (N (L 19499129481 210303 19499129481 19499129481) (L 7664854551 11566088993820 7664854551 7664854551) (L 23374409 32804534388 23374409 23374409) (L 16808995429 15970863194160 16808995429 16808995429)) (N (L 25677872783 66649123 25677872783 25677872783) (L 42966741040 7892865451577374 42966741040 42966741040) (L 15491735330976 21511561228 15491735330976 15491735330976) (lf 63083))) (N (N (L 18106885 208165 18106885 18106885) (L 31321313929 6766963657297936 31321313929 31321313929) (L 62232205 7473269960645704 62232205 62232205) (L 32407669449 12667242704938 32407669449 32407669449)) (N (L 9431338016052228 218459 9431338016052228 9431338016052228) (L 29647401 33331146796 29647401 29647401) (L 30253879953 11429466623012 30253879953 30253879953) (L 34288819943 15965226033190 34288819943 34288819943)) (N (L 6040083 17068640497680 6040083 6040083) (L 6697699689188502 17339889242140 6697699689188502 6697699689188502) (L 38427 62498414 38427 38427) (L 65399509 49901624 65399509 65399509)) (N (L 18979 11566791020574 18979 18979) (L 35395 8739489411272734 35395 35395) (L 124651 15961736372236 124651 124651) (lf 17419646130364))) (N (N (L 43848327 214327 43848327 43848327) (L 88621 8742236311314448 88621 88621) (L 106063 8882984538136672 106063 106063) (L 29153899 15967656661048 29153899 29153899)) (N (L 20718095 202089 20718095 20718095) (L 14444051 32262643776 14444051 14444051) (L 32939281045 28369308710 32939281045 32939281045) (L 15195755057 8386135469876266 15195755057 15195755057)) (N (L 8138247 45123116 8138247 8138247) (L 25952612009 16518473613340 25952612009 25952612009) (L 113245 12941309003784 113245 113245) (L 65400503 16798740179048 65400503 65400503)) (N (L 60117669 17068653080640 60117669 60117669) (L 55937669 8951421621282856 55937669 55937669) (L 30722597 12941579013134 30722597 30722597) (lf 8989227831901374))) (N (N (L 27015844487 222127 27015844487 27015844487) (L 31859235499 66123804 31859235499 31859235499) (L 8389164252630158 15972884860936 8389164252630158 8389164252630158) (L 16806894187 11429457447972 16806894187 16806894187)) (N (L 14177456430726 203659 14177456430726 14177456430726) (L 64322233 34145369166 64322233 64322233) (L 6165082517612825622 15971285258290 6165082517612825622 6165082517612825622) (L 16593399697616 16379155080240 16593399697616 16593399697616)) (N (L 19520230533132 58769443 19520230533132 19520230533132) (L 66421437 16521157978140 66421437 66421437) (L 48671 14318919786504 48671 48671) (L 33484559065 31998401616 33484559065 33484559065)) (N (L 8104935117636742 17345813477460 8104935117636742 8104935117636742) (L 14112033289 8741140557774892 14112033289 14112033289) (L 62771943 14318921359374 62771943 62771943) (lf 208137))))) (N (N (N (N (L 5637 208141 5637 5637) (L 5513169417 17484854656096 5513169417 5513169417) (L 5912387943877871624 7894517940256822 5912387943877871624 5912387943877871624) (L 62770887 16380774112270 62770887 62770887)) (N (L 11564235426948 206149 11564235426948 11564235426948) (L 31859235469 25811255326 31859235469 31859235469) (L 10892382737 29979908108 10892382737 10892382737) (L 34020383467 11704335356964 34020383467 34020383467)) (N (L 10876100109 219513 10876100109 10876100109) (L 64322213 34146942036 64322213 64322213) (L 111255 14526164535352 111255 111255) (L 32408457424 48263216 32408457424 32408457424)) (N (L 19528687036428 62998128 19528687036428 19528687036428) (L 34276212407 17072526508060 34276212407 34276212407) (L 115297 27952979976 115297 115297) (L 17144231350456 32005741676 17144231350456 17144231350456))) (N (N (L 99987 210207 99987 99987) (L 14105727497 32250060816 14105727497 14105727497) (L 104011 8880643780942912 104011 104011) (L 6489413298765219880 22053675044 6489413298765219880 6489413298765219880)) (N (L 44899979 212309 44899979 44899979) (L 29117967 32256352296 29117967 29117967) (L 28105872017 14526155098132 28105872017 28105872017) (L 8882986311862444 16243072489508 8882986311862444 8882986311862444)) (N (L 28093784719 219519 28093784719 28093784719) (L 10915271776422934 14177439071260 10915271776422934 10915271776422934) (L 59093717 32804535412 59093717 59093717) (L 34022484723 16386402865200 34022484723 34022484723)) (N (L 7824008820894862 26217568284 7824008820894862 7824008820894862) (L 25954187961 7048715393062942 25954187961 25954187961) (L 58987 11288797267980 58987 58987) (lf 66975467))) (N (N (L 39131781 220463 39131781 39131781) (L 15967659051144 8737563386861584 15967659051144 15967659051144) (L 62235277 8458845508642894 62235277 62235277) (L 33483510473 16240655521834 33483510473 33483510473)) (N (L 23257750155 217441 23257750155 23257750155) (L 6588486161 27696602166 6588486161 6588486161) (L 42563 28369307684 42563 42563) (L 8953355324476622 24739606566 8953355324476622 8953355324476622)) (N (L 47001235 34332 47001235 47001235) (L 8668436843023510 17065547159580 8668436843023510 8668436843023510) (L 113355 12938087766024 113355 113355) (L 8883537143515348 27967191120 8883537143515348 8883537143515348)) (N (L 85667 14594742986782 85667 85667) (L 100933 8951420279105566 100933 100933) (L 100003 15968188289036 100003 100003) (lf 130687))) (N (N (L 52252295 212283 52252295 52252295) (L 14641550885 41434140 14641550885 14641550885) (L 6020121941324106766 14518904167432 6020121941324106766 6020121941324106766) (L 62773995 31724748908 62773995 62773995)) (N (L 20725263 207213 20725263 20725263) (L 16654588003474 28506630216 16654588003474 16654588003474) (L 8600133718083732 43564582 8600133718083732 8600133718083732) (L 15194169905 15968196153386 15194169905 15194169905)) (N (L 41758343 51211318 41758343 41758343) (L 65368745 14595394670620 65368745 65368745) (L 24422941 8174200038640648 24422941 24422941) (L 64868023 54623312 64868023 64868023)) (N (L 14438951 16519569137736 14438951 14438951) (L 19172871 8883526777761832 19172871 19172871) (L 61196965 13079554839566 61196965 61196965) (lf 204035)))) (N (N (N (L 71301 220433 71301 71301) (L 14105727527 17350645315704 14105727527 14105727527) (L 31327621829 8881054755629110 31327621829 31327621829) (L 8671741968485542 8599299530203150 8671741968485542 8671741968485542)) (N (L 13766481744518 197963 13766481744518 13766481744518) (L 16243074880652 30106239006 16243074880652 16243074880652) (L 15192072777 14523737596942 15192072777 15192072777) (L 34019333805 22860026916 34019333805 34019333805)) (N (L 6581131785 211325 6581131785 6581131785) (L 16792833582244 34150087776 16792833582244 16792833582244) (L 126687 16795920558136 126687 126687) (L 65924851 31187849264 65924851 65924851)) (N (L 19666394952718 65095288 19666394952718 19666394952718) (L 34141732534 17349552955420 34141732534 34141732534) (L 24202299619408 9776968768524 24202299619408 24202299619408) (lf 17143959761080))) (N (N (L 9703941 218399 9703941 9703941) (L 31317118629 10877012555792 31317118629 31317118629) (L 120523 8881880731533376 120523 120523) (L 33483510503 43073572 33483510503 33483510503)) (N (L 7118946179815563 210263 7118946179815563 7118946179815563) (L 20768056953870 24472742956 20768056953870 20768056953870) (L 59089609 55388180 59089609 59089609) (L 17075330639 31718430756 17075330639 17075330639)) (N (L 28093784713 51191824 28093784713 28093784713) (L 25684176535 17063668104220 25684176535 25684176535) (L 65389273 16248990390376 65389273 65389273) (L 66448115 62446640 66448115 66448115)) (N (L 30249665183 28496930844 30249665183 30249665183) (L 13288409755808 6767927609027614 13288409755808 13288409755808) (L 124645 22048425996 124645 124645) (lf 26130210416732))) (N (N (L 51718789 197939 51718789 51718789) (L 54827 7894512839983120 54827 54827) (L 62241421 8459670947676244 62241421 62241421) (L 8742248285587656 24738033712 8742248285587656 8742248285587656)) (N (L 38083205 197987 38083205 38083205) (L 15179471377 33333768246 15179471377 15179471377) (L 108179 15971281588260 108179 108179) (L 17487022116046 49368102 17487022116046 17487022116046)) (N (L 11416119813 41453086 11416119813 11416119813) (L 16255315497 14592978742300 16255315497 16255315497) (L 108235 19094576136 108235 108235) (L 33353331 14320007159876 33353331 33353331)) (N (L 10276865685341188 17343524698152 10276865685341188 10276865685341188) (L 11406619796866052 8882975679766558 11406619796866052 11406619796866052) (L 30724709 31980575756 30724709 30724709) (lf 13449173917031518))) (N (N (L 9808650761 209815 9808650761 9808650761) (L 14642600461 50364444 14642600461 14642600461) (L 32132931275 28355616776 32132931275 32132931275) (L 65920747 51462212 65920747 65920747)) (N (L 27821153927 213361 27821153927 27821153927) (L 49637029 33875359816 49637029 49637029) (L 45591 58554416 45591 45591) (L 12955629021863984 16243342497834 12955629021863984 12955629021863984)) (N (L 79387 51216448 79387 79387) (L 42157495322 17344184225820 42157495322 42157495322) (L 66437853 25268609032 66437853 66437853) (L 13237654830239832 31995255876 13237654830239832 13237654830239832)) (N (L 5299825683971458054 17481641819208 5299825683971458054 5299825683971458054) (L 52792967 7895066353897516 52792967 52792967) (L 64342725 14312731074574 64342725 64342725) (lf 208131)))) (N (N (N (L 71303 205077 71303 71303) (L 7663276581 22586347536 7663276581 7663276581) (L 31325522569 7895069038252096 31325522569 31325522569) (L 16267923017 42018836 16267923017 16267923017)) (N (L 11278859 210255 11278859 11278859) (L 12867087 34132786206 12867087 12867087) (L 11828556983734288 15971275821070 11828556983734288 11828556983734288) (L 32408717997 15964957597732 32408717997 32408717997)) (N (L 9575653213215756 217469 9575653213215756 9575653213215756) (L 16792833575060 33887942776 16792833575060 16792833575060) (L 8670640303869078 31193921640 8670640303869078 8670640303869078) (L 125557 31725246512 125557 125557)) (N (L 25677872795 66143868 25677872795 25677872795) (L 34141465758 17488603052060 34141465758 34141465758) (L 7931769028452512 6906326220285964 7931769028452512 7931769028452512) (lf 64123))) (N (N (L 18094597 202021 18094597 18094597) (L 24874666633 13213483677712 24874666633 24874666633) (L 62235339 8953348987871296 62235339 62235339) (L 33481412265 43597862 33481412265 33481412265)) (N (L 6047408653 210267 6047408653 6047408653) (L 29647405 28499290156 29647405 29647405) (L 59089553 58555552 59089553 59089553) (L 33349199 12666678566950 33349199 33349199)) (N (L 14315164081292 15419373043728 14315164081292 14315164081292) (L 25683650199 15415736553500 25683650199 25683650199) (L 63069 16386966215788 63069 63069) (L 66450165 13494298642488 66450165 66450165)) (N (L 30115185310 33337176092 30115185310 30115185310) (L 25953923232 8950045889560606 25953923232 25953923232) (L 124647 22853735436 124647 124647) (lf 34023004861))) (N (N (L 10228231 208179 10228231 10228231) (L 16103487915146 8458012553416720 16103487915146 16103487915146) (L 16247379039372 8953351672225876 16247379039372 16247379039372) (L 8742248285573288 31717382192 8742248285573288 8742248285573288)) (N (L 10607664647 209251 10607664647 10607664647) (L 15183667729 27699223616 15183667729 15183667729) (L 6128983214411523140 16795915315236 6128983214411523140 6128983214411523140) (L 15195757137 25545957418 15195757137 15195757137)) (N (L 28493292676 51204136 28493292676 28493292676) (L 50688695 14182002491420 50688695 50688695) (L 104091 42012680 104091 104091) (L 65400563 16383202090064 65400563 65400563)) (N (L 10280714512909316 13770115551286 10280714512909316 10280714512909316) (L 30791799493 7894516061208616 30791799493 30791799493) (L 28625477 42015758 28625477 28625477) (lf 17557085600958))) (N (N (L 9293627406684678 217409 9293627406684678 9293627406684678) (L 23264578189 58769436 23264578189 23264578189) (L 8389164252632262 28369817608 8389164252632262 8389164252632262) (L 61707947 61948012 61707947 61707947)) (N (L 10877042234502 221553 10877042234502 10877042234502) (L 64317093 32266313806 64317093 64317093) (L 60999 31197024304 60999 60999) (L 32409246417 31720003626 32409246417 32409246417)) (N (L 41760403 54101582 41760403 41760403) (L 21594303386650 17070110579740 21594303386650 21594303386650) (L 49759 8175436989231112 49759 49759) (L 13237654827085880 31193092176 13237654827085880 13237654827085880)) (N (L 12529537205382 15421668114516 12529537205382 12529537205382) (L 102985 8458840945240108 102985 102985) (L 29151847 7330600541250574 29151847 29151847) (lf 200969)))) (N (N (N (L 75403 212253 75403 75403) (L 14107824677 26881331216 14107824677 14107824677) (L 8177095005538440 8950600208781376 8177095005538440 8177095005538440) (L 16270021193 24734887956 16270021193 16270021193)) (N (L 40704651 218447 40704651 40704651) (L 29123087 26887622696 29123087 29123087) (L 63283919 55385102 63283919 63283919) (L 66444005 24739082276 66444005 66444005)) (N (L 21647138445 211867 21647138445 21647138445) (L 7395364375 11840967949340 7395364375 7395364375) (L 31765077 96339 31765077 31765077) (L 16808995413 16245742149680 16808995413 16808995413)) (N (L 25677344399 66668158 25677344399 25677344399) (L 83919416 8455815409192990 83919416 83919416) (L 52837 25274947596 52837 52837) (lf 66976507))) (N (N (L 37032581 197927 37032581 37032581) (L 12667110115464 7892863572529168 12667110115464 12667110115464) (L 58041029 7895894745720904 58041029 58041029) (L 32407669417 25277579306 32407669417 32407669417)) (N (L 9432437527680004 207763 9432437527680004 9432437527680004) (L 17064465 33868019756 17064465 17064465) (L 32401363601 14522132745252 32401363601 32401363601) (L 32409243343 16377544466470 32409243343 32409243343)) (N (L 13380115 17343518406672 13380115 13380115) (L 8668436978558118 17477328719900 8668436978558118 8668436978558118) (L 63003 64071284 63003 63003) (L 34021427925 26354944056 34021427925 34021427925)) (N (L 20003 11841668929566 20003 20003) (L 38467 7473264323501086 38467 38467) (L 120515 36724748 120515 120515) (lf 17419646122172))) (N (N (L 52236935 198969 52236935 52236935) (L 6588487205 8882973800718352 6588487205 6588487205) (L 10892383759 8953903038656608 10892383759 10892383759) (L 28628555 48316472 28628555 28628555)) (N (L 8134155 207209 8134155 8134155) (L 30174771 33336389696 30174771 30174771) (L 8600134121530564 28369832998 8600134121530564 8600134121530564) (L 15195742769 8386547786739754 15195742769 15195742769)) (N (L 14433815 51206188 14433815 14433815) (L 33470902967 17068231524380 33470902967 33470902967) (L 25475669 8174062599686152 25475669 25475669) (L 66973427 60913768 66973427 66973427)) (N (L 45435525 17343530989632 45435525 45435525) (L 8036632260609156 8459665042096168 8036632260609156 8036632260609156) (L 26511909 7329775907523598 26511909 26511909) (lf 197891))) (N (N (L 27022135943 198981 27022135943 27022135943) (L 31855040141 66649116 31855040141 31855040141) (L 8389164117101710 16246152157192 8389164117101710 8389164117101710) (L 16806894181 6485353923890212 16806894181 16806894181)) (N (L 14177456166022 211321 14177456166022 14177456166022) (L 48581269 30120394836 48581269 48581269) (L 111315 16246163167282 111315 111315) (L 32408983784 25281196080 32408983784 32408983784)) (N (L 9998687764228108 58803808 9998687764228108 9998687764228108) (L 34007775917 17070915889180 34007775917 34007775917) (L 115423 15968187240456 115423 115423) (L 33484559033 8390129521055848 33484559033 33484559033)) (N (L 15829951136902 17483252431956 15829951136902 15829951136902) (L 14114132489 8952246791880748 14114132489 14114132489) (L 64869095 15968188813326 64869095 64869095) (lf 199949))))) (N (N (N (N (L 9735 211217 9735 9735) (L 14103629349 17484863044704 14103629349 14103629349) (L 31325523653 7473267544726582 31325523653 31325523653) (L 62770855 49880078 62770855 62770855)) (N (L 13763258682500 209221 13763258682500 13763258682500) (L 12942525941900 26885001246 12942525941900 12942525941900) (L 15192072783 14519711049742 15192072783 15192072783) (L 63298283 12942121653284 63298283 63298283)) (N (L 6581132809 221561 6581132809 6581132809) (L 64322197 32271032416 64322197 64322197) (L 108231 15971286831160 108231 108231) (L 30729779 49903664 30729779 30729779)) (N (L 81439 62971971 81439 81439) (L 34276212383 17347405463580 34276212383 34276212383) (L 12391577405141072 31174217736 12391577405141072 12391577405141072) (lf 17144231342264))) (N (N (L 6836920372497540 213279 6836920372497540 6836920372497540) (L 14107824649 33323806736 14107824649 14107824649) (L 28089931 8951012525644864 28089931 28089931) (L 6489131342348980264 12666437398564 6489131342348980264 6489131342348980264)) (N (L 53288587 214357 53288587 53288587) (L 20768058528806 33330098216 20768058528806 20768058528806) (L 32405562063 15971277393940 32405562063 32405562063) (L 122479 49367076 122479 122479)) (N (L 21647137417 221567 21647137417 21647137417) (L 25684176563 14589757504540 25684176563 25684176563) (L 56994505 108222 56994505 56994505) (L 33484564181 60870704 33484564181 33484564181)) (N (L 7824008685366414 24470383644 7824008685366414 7824008685366414) (L 25954187937 7470927861274654 25954187937 25954187937) (L 6381115388755739682 12941310052364 6381115388755739682 6381115388755739682) (lf 17488635880682))) (N (N (L 43326085 201009 43326085 43326085) (L 87595 8948669620967440 87595 87595) (L 62241477 8951426721556558 62241477 62241477) (L 33483510441 16378094476330 33483510441 33483510441)) (N (L 38083211 218465 38083211 38083211) (L 15179471401 28501911606 15179471401 15179471401) (L 109267 28369831972 109267 109267) (L 17487022118118 25550736422 17487022118118 17487022118118)) (N (L 7400970914441363 99868 7400970914441363 7400970914441363) (L 94777 17477865592860 94777 94777) (L 128733 11014210853896 128733 128733) (L 126583 31188416616 126583 126583)) (N (L 87715 15415081746462 87715 87715) (L 13578310213 8741138678726686 13578310213 13578310213) (L 8530729332999330 16243066198028 8530729332999330 8530729332999330) (lf 26267917806686))) (N (N (L 6977933276680327 215355 6977933276680327 6977933276680327) (L 14641550861 44060700 14641550861 14641550861) (L 6020685853485732878 14519709476872 6020685853485732878 6020685853485732878) (L 65919723 96416 65919723 65919723)) (N (L 21378702987 209261 21378702987 21378702987) (L 49640115 30117249096 49640115 49640115) (L 45651 29979923498 45651 45651) (L 12955629021876304 16243074062378 12955629021876304 12955629021876304)) (N (L 48053911 50364451 48053911 48053911) (L 33470902953 15420031537180 33470902953 33470902953) (L 32815645 22315813896 32815645 32815645) (L 127609 60914792 127609 127609)) (N (L 7392742919 17069324955720 7392742919 7392742919) (L 27037191 8954170400372776 27037191 27037191) (L 64346853 7330050785432590 64346853 64346853) (lf 205711)))) (N (N (N (L 75397 198933 75397 75397) (L 7661178377 17488621141116 7661178377 7661178377) (L 28104297097 8951423500331062 28104297097 28104297097) (L 119401 27954552846 119401 119401)) (N (L 13766481744516 203083 13766481744516 13766481744516) (L 8316454338906252 32253730846 8316454338906252 8316454338906252) (L 13040390673 14524542906382 13040390673 13040390673) (L 62248621 12666410131492 62248621 62248621)) (N (L 10876099081 212349 10876099081 10876099081) (L 16792833582228 33348972656 16792833582228 16792833582228) (L 126663 55409852 126663 126663) (L 64874163 31724722224 64874163 64874163)) (N (L 19666394950670 65073219 19666394950670 19666394950670) (L 17480567057566 17486992433180 17480567057566 17480567057566) (L 24202299617360 12938357251084 24202299617360 24202299617360) (lf 128635))) (N (N (L 18092549 220447 18092549 18092549) (L 24874667657 11564209944592 24874667657 24874667657) (L 104075 8952249476235328 104075 104075) (L 32407670473 11704633152550 32407670473 32407670473)) (N (L 72205 214359 72205 72205) (L 12868137 25814925356 12868137 12868137) (L 63283913 22053692964 63283913 63283913) (L 33350255 31986867236 33350255 33350255)) (N (L 11014615144584 26210220048 11014615144584 11014615144584) (L 24878337687 17475986537500 24878337687 24878337687) (L 65385161 16386429344872 65385161 65385161) (L 64349909 64022576 64349909 64349909)) (N (L 30249665169 28505319452 30249665169 30249665169) (L 25953925304 7471615056047134 25953925304 25953925304) (L 117443 11701114131468 117443 117443) (lf 26130210412636))) (N (N (L 51726981 202035 51726981 51726981) (L 31586604683 8457462797598736 31586604683 31586604683) (L 16247379039428 8881883415887956 16247379039428 16247379039428) (L 8742248285587624 49365040 8742248285587624 8742248285587624)) (N (L 45425293 202083 45425293 45425293) (L 8737018385 33870641206 8737018385 8737018385) (L 109141 15972892200996 109141 109141) (L 17486886587598 49892390 17486886587598 17486886587598)) (N (L 18977855382532 51199006 18977855382532 18977855382532) (L 16257413673 17066889341980 16257413673 16257413673) (L 128723 11703821554696 128723 128723) (L 33353319 15969274613828 33353319 33353319)) (N (L 10280714513697314 14594746656812 10280714513697314 10280714513697314) (L 55939781 8883525435584542 55939781 55939781) (L 27576901 11703823127566 27576901 27576901) (lf 34291441343))) (N (N (L 9291425160367108 211265 9291425160367108 9291425160367108) (L 14641547789 52465692 14641547789 14641547789) (L 32132931215 29966229512 32132931215 32132931215) (L 62772939 54607952 62772939 62772939)) (N (L 27824824975 216433 27824824975 27824824975) (L 49637013 34143796296 49637013 49637013) (L 42567 55409712 42567 42567) (L 12955629020815408 49894442 12955629020815408 12955629020815408)) (N (L 8141339 52465699 8141339 8141339) (L 42176373802 17481623703580 42176373802 42176373802) (L 113365 25537044488 113365 113365) (L 13237654830239800 8319482677219408 13237654830239800 13237654830239800)) (N (L 24606232199 15421642156067 24606232199 24606232199) (L 60661447 8739491290320940 60661447 60661447) (L 64342693 15962004807694 64342693 64342693) (lf 209815)))) (N (N (N (L 75399 206101 75399 75399) (L 6587435529 23123220496 6587435529 6587435529) (L 31327621769 8458018995867712 31327621769 31327621769) (L 14119899689 6907426805663764 14119899689 14119899689)) (N (L 19667467 213327 19667467 19667467) (L 29123115 23129511976 29123115 29123115) (L 11829656495362064 16246153730062 11829656495362064 11829656495362064) (L 66446061 43016228 66446061 66446061)) (N (L 9575653213215752 219517 9575653213215752 9575653213215752) (L 93751 34156379256 93751 93751) (L 111193 31730792556 111193 111193) (L 16808995443 97328 16808995443 16808995443)) (N (L 21650812559 66123843 21650812559 21650812559) (L 98881 7048440515153950 98881 98881) (L 15491736383648 11291505739788 15491736383648 15491736383648) (lf 65147))) (N (N (L 9710085 204069 9710085 9710085) (L 31321313957 16512031143952 31321313957 31321313957) (L 62232261 8953898743689280 62232261 62232261) (L 31333388969 22858981418 31333388969 31333388969)) (N (L 6047406597 212315 6047406597 6047406597) (L 17064489 30109909036 17064489 17064489) (L 63283857 31999213678 63283857 63283857) (L 34288819947 25276473382 34288819947 34288819947)) (N (L 14315164081288 16514589712400 14315164081288 14315164081288) (L 33201942195 16515252375580 33201942195 33201942195) (L 47643 16799283079276 47643 47643) (L 33484557013 15968199823416 33484557013 33484557013)) (N (L 15418974878864 33874049052 15418974878864 15418974878864) (L 25953398944 7472852006637598 25953398944 25953398944) (L 118467 25269657612 118467 118467) (lf 34019326653))) (N (N (L 37556871 210231 37556871 37556871) (L 16103487915146 8458424870280208 16103487915146 16103487915146) (L 16247377463436 8883532683341908 16247377463436 16247377463436) (L 8742248285049000 31985818672 8742248285049000 8742248285049000)) (N (L 8135183 199017 8135183 8135183) (L 5480322201191206928 28504533056 5480322201191206928 5480322201191206928) (L 6128138514200037396 55396388 6128138514200037396 6128138514200037396) (L 15195757105 15965762904106 15195757105 15195757105)) (N (L 77335 45111331 77335 77335) (L 48590505 14594320924700 48590505 48590505) (L 128667 5851894024521736 128667 128667) (L 66974455 16795518953552 66974455 66974455)) (N (L 45437605 15419385626688 45437605 45437605) (L 28641168005 8457466018824232 28641168005 28641168005) (L 28625445 7329638468569102 28625445 28625445) (lf 17557083503806))) (N (N (L 9293627406684676 219457 9293627406684676 9293627406684676) (L 31855040165 62971932 31855040165 31855040165) (L 7825252091006094 14526151952392 7825252091006094 7825252091006094) (L 8812479994762410 62472302 8812479994762410 8812479994762410)) (N (L 14175577117830 205173 14175577117830 14175577117830) (L 49640101 33340059726 49640101 49640101) (L 36375 108080 36375 36375) (L 32409244369 31988440106 32409244369 32409244369)) (N (L 41760395 55658068 41760395 41760395) (L 21594303386650 17344989535260 21594303386650 21594303386650) (L 48719 24731742216 48719 48719) (L 13237654558650424 8390126299830352 13237654558650424 13237654558650424)) (N (L 15829951401634 16521179750484 15829951401634 15829951401634) (L 14114132549 8951422158153772 14114132549 14114132549) (L 27577895 7331012858114062 27577895 27577895) (lf 201993)))) (N (N (N (L 83595 215325 83595 83595) (L 14103628297 27686640656 14103628297 14103628297) (L 8177644761352328 7895481355115584 8177644761352328 8177644761352328) (L 16270021161 49358868 16270021161 16270021161)) (N (L 44898955 221519 44898955 44898955) (L 11292175 27692932136 11292175 11292175) (L 54894225 14521860114452 54894225 54894225) (L 34019330733 13494293399588 34019330733 34019330733)) (N (L 28089589389 213375 28089589389 28089589389) (L 15986353703 12528165338140 15986353703 15986353703) (L 25473609 108220 25473609 25473609) (L 16807938645 16383181627440 16807938645 16807938645)) (N (L 7821947101064334 66649155 7821947101064334 7821947101064334) (L 83919408 8737290388000798 83919408 83919408) (L 58981 16239308101644 58981 58981) (lf 66451187))) (N (N (L 39129733 212269 39129733 39129733) (L 15967659052196 8455813530144784 15967659052196 15967659052196) (L 62235333 8458844703336520 62235333 62235333) (L 33481411273 25546014762 33481411273 33481411273)) (N (L 9432439139080714 211297 9432439139080714 9432439139080714) (L 29655601 34136456236 29655601 29655601) (L 32405562001 29973569572 32405562001 32405562001) (L 34288819919 43540518 34288819919 34288819919)) (N (L 39660179 17480957361168 39660179 39660179) (L 8668436978558102 13766999693340 8668436978558102 8668436978558102) (L 6237280849675981850 5005819820644360 6237280849675981850 6237280849675981850) (L 66448101 31186800696 66448101 66448101)) (N (L 22051 13423424854046 22051 22051) (L 101059 8880639217540126 101059 101059) (L 120483 25550723084 120483 120483) (lf 17419644025020))) (N (N (L 43851399 201017 43851399 43851399) (L 6588487181 8953342545420304 6588487181 6588487181) (L 14919441935 8954177916565600 14919441935 14919441935) (L 28628523 49903776 28628523 28628523)) (N (L 20717067 199021 20717067 20717067) (L 10774259140674578 33873262656 10774259140674578 10774259140674578) (L 7755433910044820 16246160021542 7755433910044820 7755433910044820) (L 15195230801 25550738474 15195230801 15195230801)) (N (L 14429703 47737891 14429703 14429703) (L 33468804777 17343110479900 33468804777 33468804777) (L 32817757 22047377416 32817757 32817757) (L 64874167 61962348 64874167 64874167)) (N (L 60119717 17480969944128 60119717 60119717) (L 101959 8741140020903976 101959 101959) (L 62247653 8385307078052878 62247653 62247653) (lf 199939))) (N (N (L 22720877189 200005 22720877189 22720877189) (L 25412586125 22590017566 25412586125 25412586125) (L 107089 16383591111688 107089 107089) (L 16806894125 12941584780324 16806894125 16806894125)) (N (L 74257 213369 74257 74257) (L 64320165 32267886676 64320165 64320165) (L 114393 55403570 114393 114393) (L 16593399697616 25549631536 16593399697616 16593399697616)) (N (L 19528687039508 58769475 19528687039508 19528687039508) (L 66419373 17345794844700 66419373 66419373) (L 114383 49352712 114383 114383) (L 33484550841 31736256616 33484550841 33484550841)) (N (L 86569 16522790363232 86569 86569) (L 5912387943877872708 8742240069410860 5912387943877872708 5912387943877872708) (L 61198023 16380505676814 61198023 61198023) (lf 203021))))) (N (N (N (N (L 4650039322884967428 213265 4650039322884967428 4650039322884967428) (L 7663276583 17074693664880 7663276583 7663276583) (L 27030030985 7895480012938294 27030030985 27030030985) (L 64868007 8317824551395342 64868007 64868007)) (N (L 7048438653193348 214345 7048438653193348 7048438653193348) (L 16243074880676 27690310686 16243074880676 16243074880676) (L 13040393745 14521858541582 13040393745 13040393745) (L 32408721069 13079560606756 32408721069 32408721069)) (N (L 10876100105 199555 10876100105 10876100105) (L 64309909 33344778336 64309909 64309909) (L 126675 16246164740152 126675 126675) (L 65923827 26355992624 65923827 65923827)) (N (L 10069194215795726 63014512 10069194215795726 10069194215795726) (L 34275683999 17484844941340 34275683999 34275683999) (L 12391577405141072 31979527176 12391577405141072 12391577405141072) (lf 8777846451450040))) (N (N (L 3412485 215327 3412485 3412485) (L 24874667685 33860679696 24874667685 24874667685) (L 11618137542525962 8459668263321664 11618137542525962 11618137542525962) (L 6489413298765205544 15964972306468 6489413298765205544 6489413298765205544)) (N (L 44906123 217429 44906123 44906123) (L 20768058528782 33866971176 20768058528782 20768058528782) (L 30253883025 16246155302932 30253883025 30253883025) (L 29679211 16243340924964 29679211 29679211)) (N (L 28089588361 33337176099 28089588361 28089588361) (L 24878343847 15414394371100 24878343847 24878343847) (L 65385173 16246167885892 65385173 65385173) (L 65399539 16386939738160 65399539 65399539)) (N (L 25946308241 26220194844 25946308241 25946308241) (L 25954185889 8456090287101982 25954185889 25954185889) (L 118501 6907425731921932 118501 118501) (lf 129661))) (N (N (L 51714693 203057 51714693 51714693) (L 23083 7050087903559696 23083 23083) (L 58034829 8883531878035534 58034829 58034829) (L 32407655081 16790411339818 32407655081 32407655081)) (N (L 45423243 220075 45423243 45423243) (L 8737020433 30112530486 8737020433 8737020433) (L 108227 14526159292452 108227 108227) (L 16524813913294 15968195104806 16524813913294 16524813913294)) (N (L 76309 41436702 76309 76309) (L 8739122729 13218583964700 8739122729 8739122729) (L 113307 9776431897608 113307 113307) (L 33354359 31725287532 33354359 33354359)) (N (L 91811 14594745608232 91811 91811) (L 11406618186253316 8952244912832542 11406618186253316 11406618186253316) (L 117349 49354764 117349 117349) (lf 26267917802590))) (N (N (L 70153 219451 70153 70153) (L 6588484109 45111324 6588484109 6588484109) (L 6020685853485730830 14521856968712 6020685853485730830 6020685853485730830) (L 62248651 31725273196 62248651 62248651)) (N (L 27821153931 205711 27821153931 27821153931) (L 48588453 32264740936 48588453 48588453) (L 45639 55399466 45639 45639) (L 12955629021876272 16792829880362 12955629021876272 12955629021876272)) (N (L 48049799 50415168 48049799 48049799) (L 17068248624296 16519547359260 17068248624296 17068248624296) (L 59095765 12942114313224 59095765 59095765) (L 16271594041 62487662 16271594041 16271594041)) (N (L 14437895 17344202864712 14437895 14437895) (L 54366919 7471616935095340 54366919 54366919) (L 62245573 8385581955961870 62245573 62245573) (lf 206083)))) (N (N (N (L 83589 199957 83589 83589) (L 14107824679 37763088 14107824679 14107824679) (L 31329718981 8954172279420982 31329718981 31329718981) (L 15194181193 31981100046 15194181193 15194181193)) (N (L 71179 206155 71179 71179) (L 16243074877580 33327476766 16243074877580 16243074877580) (L 15187874321 28369296398 15187874321 15187874321) (L 34020383461 25275949092 34020383461 34020383461)) (N (L 10884489741 213919 10884489741 10884489741) (L 16792295131284 33885845616 16792295131284 16792295131284) (L 102039 28371417156 102039 102039) (L 65922739 31993158704 65922739 65922739)) (N (L 21650814615 65111672 21650814615 21650814615) (L 34141732510 17350626701340 34141732510 34141732510) (L 30255981217 7328126371634188 30255981217 30255981217) (lf 33356411))) (N (N (L 5511685 198949 5511685 5511685) (L 31321313959 11839088900112 31321313959 31321313959) (L 61710027 8742242753765440 61710027 61710027) (L 32407670441 22322110502 32407670441 32407670441)) (N (L 3896777227 217431 3896777227 3896777227) (L 17064493 26888671276 17064493 17064493) (L 54891153 28363538470 54891153 54891153) (L 29679183 11704603792422 29679183 29679183)) (N (L 7329364009621640 13424763366416 7329364009621640 7329364009621640) (L 33200369319 13216704909340 33200369319 33200369319) (L 17072551995592 16798746208360 17072551995592 17072551995592) (L 34022484709 49374258 34022484709 34022484709)) (N (L 25812090000 30115938332 25812090000 25812090000) (L 13288409755808 7472302250819614 13288409755808 13288409755808) (L 117411 12942115361804 117411 117411) (lf 13378667733375068))) (N (N (L 69127 205107 69127 69127) (L 23130358922 8738937776406544 23130358922 23130358922) (L 15146255222924 8952252160589908 15146255222924 15146255222924) (L 8460291869348008 49889328 8460291869348008 8460291869348008)) (N (L 11839114384516 204131 11839114384516 11839114384516) (L 15183667753 34139077686 15183667753 15183667753) (L 15726848533 16246159497252 15726848533 15726848533) (L 123505 31182082086 123505 123505)) (N (L 55913107 44123688 55913107 55913107) (L 21449081646120 17341768297500 21449081646120 21449081646120) (L 108187 21510512648 108187 108187) (L 33353271 51476548 33353271 33353271)) (N (L 5263725831013024772 16518892019756 5263725831013024772 5263725831013024772) (L 60134085 8953894180286494 60134085 60134085) (L 27576869 21512085518 27576869 27576869) (lf 34290392767))) (N (N (L 4758337232222555140 213313 4758337232222555140 4758337232222555140) (L 10558616212359180 54041628 10558616212359180 10558616212359180) (L 27836386959 14524541333512 27836386959 27836386959) (L 62772907 16386415975528 62772907 62772907)) (N (L 27824823947 218023 27824823947 27824823947) (L 64322227 28508203086 64322227 64322227) (L 61023 28371355696 61023 61023) (L 12955628752379952 27961892906 12955628752379952 12955628752379952)) (N (L 14875 52465731 14875 14875) (L 42176373786 15420836846620 42176373786 42176373786) (L 66435797 15961199501320 66435797 66435797) (L 13237654830231608 8389851421921360 13237654830231608 13237654830231608)) (N (L 31052354215 15421659725908 31052354215 31052354215) (L 54365831 8739903607184428 54365831 54365831) (L 60132005 16374323240974 60132005 60132005) (lf 220075)))) (N (N (N (L 83591 208149 83591 83591) (L 14105727525 24465402896 14105727525 14105727525) (L 8177645701663940 8739493974675520 8177645701663940 8177645701663940) (L 16270021221 12942117458964 16270021221 16270021221)) (N (L 19682827 215375 19682827 19682827) (L 12865039 24471694376 12865039 12865039) (L 54894281 16383592684558 54894281 54894281) (L 34020383405 12944000708644 34020383405 34020383405)) (N (L 9575653213214728 221565 9575653213214728 9575653213214728) (L 7664854567 34157427836 7664854567 7664854567) (L 25473621 31999228014 25473621 25473621) (L 16807945813 51415088 16807945813 16807945813)) (N (L 25677872791 66160252 25677872791 25677872791) (L 42966741040 7259546749259806 42966741040 42966741040) (L 15491736379552 11703822603276 15491736379552 15491736379552) (lf 63091))) (N (N (L 18098693 207141 18098693 18098693) (L 31317117577 17061789054992 31317117577 31317117577) (L 53316237 8954173621598272 53316237 53316237) (L 33483510501 12254925841450 33483510501 33483510501)) (N (L 4829408839209325572 215387 4829408839209325572 4829408839209325572) (L 12866065 32257400876 12866065 12866065) (L 32405562057 108192 32405562057 32405562057) (L 32409245391 25544908838 32409245391 32409245391)) (N (L 14315164080264 16518884679696 14315164080264 14315164080264) (L 25683644055 17065010286620 25683644055 25683644055) (L 63051 61974124 63051 63051) (L 65399525 49377336 65399525 65399525)) (N (L 30115185296 34142485532 30115185296 30115185296) (L 99907 8458014432464926 99907 99907) (L 118435 14312462639116 118435 118435) (lf 17419646130396))) (N (N (L 39654023 213303 39654023 39654023) (L 31451858058 8741136799678480 31451858058 31451858058) (L 16247379036300 8954176305952852 16247379036300 16247379036300) (L 120427 81968 120427 120427)) (N (L 10611335695 201065 10611335695 10611335695) (L 91699 30115151936 91699 91699) (L 6128983214411523092 14524549197862 6128983214411523092 6128983214411523092) (L 15195755089 44589098 15195755089 15195755089)) (N (L 8138259 45172268 8138259 8138259) (L 65368759 15418957791260 65368759 65368759) (L 8811378329097370 11288260397064 8811378329097370 8811378329097370) (L 65400551 54622288 65400551 65400551)) (N (L 44386949 16518897262656 44386949 44386949) (L 60140229 8740315387177000 60140229 60140229) (L 30722629 11426504657934 30722629 30722629) (lf 17556546632894))) (N (N (L 22720877191 220481 22720877191 22720877191) (L 25412589197 65073180 25412589197 25412589197) (L 8389164252632206 15971274248200 8389164252632206 8389164252632206) (L 121453 64045172 121453 121453)) (N (L 14177456430730 209269 14177456430730 14177456430730) (L 49640085 33876932686 49640085 49640085) (L 60951 28369314866 60951 60951) (L 32408720081 15966836646960 32408720081 32408720081)) (N (L 21247108234 55674452 21247108234 21247108234) (L 50690733 17482429013020 50690733 50690733) (L 65119 13494286059528 65119 65119) (L 33485089513 31729965136 33485089513 33485089513)) (N (L 15828072088710 17070935568468 15828072088710 15828072088710) (L 10890807817 8459665578967084 10890807817 10890807817) (L 29150759 13494287632398 29150759 29150759) (lf 206089)))) (N (N (N (L 99979 218397 99979 99979) (L 7663276553 28491950096 7663276553 7663276553) (L 8177645701663880 8458431312731200 8177645701663880 8177645701663880) (L 15194165801 31177363476 15194165801 15194165801)) (N (L 53287563 198993 53287563 53287563) (L 29120039 28498241576 29120039 29120039) (L 30253883081 14524544479252 30253883081 30253883081) (L 62245549 14318927126564 62245549 62245549)) (N (L 21647138441 215423 21647138441 21647138441) (L 10911011033336854 13215362726940 10911011033336854 10911011033336854) (L 31769177 114364 31769177 31769177) (L 13096848487663700 54566960 13096848487663700 13096848487663700)) (N (L 7824008820896918 66684542 7824008820896918 7824008820896918) (L 42966741040 8878027877404702 42966741040 42966741040) (L 54887 42014732 54887 54887) (lf 66451179))) (N (N (L 43324037 210223 43324037 43324037) (L 15965644998792 7259819748120592 15965644998792 15965644998792) (L 54889101 8883531072729160 54889101 54889101) (L 33481411241 13491876431914 33481411241 33481411241)) (N (L 9432439138292740 213345 9432439138292740 9432439138292740) (L 29647377 25817546806 29647377 29647377) (L 8459670569717904 14523743364132 8459670569717904 8459670569717904) (L 34288293583 12944001232934 34288293583 34288293583)) (N (L 40708755 17948 40708755 40708755) (L 8668024526163094 14591636559900 8668024526163094 8668024526163094) (L 114397 11013942417416 114397 114397) (L 66448085 32797419576 66448085 66448085)) (N (L 26147 13426109218846 26147 26147) (L 102083 8740314044999710 102083 102083) (L 124611 13494287108108 124611 124611) (lf 8918858818762940))) (N (N (L 52240007 205113 52240007 52240007) (L 14642600491 8883523556536336 14642600491 14642600491) (L 14918915599 8883536441438320 14918915599 14918915599) (L 29152843 27966652496 29152843 29152843)) (N (L 8134151 200045 8134151 8134151) (L 48064147 34141699136 48064147 48064147) (L 8600134121530516 16795915839526 8600134121530516 8600134121530516) (L 15195230769 13494294972458 15195230769 15195230769)) (N (L 41758355 47793718 41758355 41758355) (L 50688681 17480549957660 50688681 50688681) (L 25475613 11425699351560 25475613 25475613) (L 66973415 62486638 66973415 66973415)) (N (L 8033879178167428 14595423774792 8033879178167428 8033879178167428) (L 20746823 8881877510307880 20746823 20746823) (L 64344805 22317386766 64344805 64344805) (lf 201987))) (N (N (L 27015844485 202053 27015844485 27015844485) (L 31859235493 23126890526 31859235493 31859235493) (L 13040393801 55382024 13040393801 13040393801) (L 6561611630829422636 8174203796737060 6561611630829422636 6561611630829422636)) (N (L 2285640201 214393 2285640201 2285640201) (L 64320149 33341632596 64320149 64320149) (L 111303 28369317944 111303 111303) (L 32408983760 15967641956400 32408983760 32408983760)) (N (L 19528687039500 58820192 19528687039500 19528687039500) (L 33873296044 17483234322460 33873296044 33873296044) (L 130783 14319188221960 130783 130783) (L 33481405113 32004693096 33481405113 33481405113)) (N (L 6587436581 17072546181216 6587436581 6587436581) (L 5912387942937561096 8953346303516716 5912387942937561096 5912387942937561096) (L 61197991 49355790 61197991 61197991) (lf 204045))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x882caaa3dd620748090b1880ceae3a98b8987fdf3684c61fb82f831187dd21e4868f5987ccf1e84a61ef3caa12b84aa13182de0b648c61eb15d9cad879cd7a23961e32bf870a0cf8aaa3e961678599045877cf463d08b89876c9923d08e21875c1da23a61d32628ada26f61cf26289bd872c79a26d61c724e885222761c30ada10986fcaba2b990da45e92161ce8b163708f5986ed0ea415831586dcbba35161b321188a986bc15a0bf61ab0bf815a09661a726289b5868d18e462619f2f08b89046c2de0be41170458012046619b2b58f75865c5761ce60df31ba0dd864d04648da18f436873947bcbf22ee91ed862caf206a8319861c9d62c461833938e6e2e2617f15e873d85bceaa2bf8e463978f3685b617b2bc8311452c98245261072aea10585dd17e487921a85ccf263d5616f3e8a16b35a8d722e2615f2bba15d859d23645e60ef2bba0ed858c2ca0cf615f2c4917a48da0ef411923283b61232bba12183ccaca83c615b0ba81ca0ce61577c5a1531cda14f462918e43a614b2968c863c4614745ea14348d923184fcc86381613b2b88d2a3de613745e9f1584ccaee3a78f8984bcf8a84ad23248d90da1cd61273568f8d848caba82ba0fe48689d2487917e2c4611f3a7a0fd83acaf683a611b15e8739845c7ce20f61137d78f55843d21e486610b2bc82e20c461073c98f56840df5e7c560ff2bb8f1e82b8f8a83ed21a83dd21e48e60f32bb8f1e82b921a487904a48ea0ef0c489ee3e260eb295a0cd452c9ae452920240e82f9839cbf23e860e33d58b127d7df5e48660df3aa8afe3158b8a3d18d6a3e860db3898f55415d18e41560d73ac8f09834d21e40d60cf2b58b29832ca223c260c70338229481d18a4639205830df1e82fc73682ed04682dd23643660b32bf8eaa3e960af3c78f5582ac57a72b60a70b69f1e0bea0a3411a09f48d90317efcaf67ef609b3aaa09739ca0932938f09823c2ea0cf439f01c839d822cada1e689b9304c13a7f04c0f3048c0e28960873378d89820cec23e94fdb0e18c123f6607f04e819d81ed09641744ef2ee8c9912ac38a04e84ee12a60772968f0913dccd204e84f612a5ffb7fe906180ccbfe80c60733028d8981bc14e2ab606b2968a25819ccd2128606333185195cac9fe2809729817cbf2362605b0cc8711815cace26f60532968c923c3604f05184a51e5c7721e5510745d910533fcda233f604b1f580491e4c7722688791811c38e2d88b720fd802a17160430e3802600d83f62d985c533fccb233f416f048820205b603f268829980eca4a28951ef3788c9d3f6c0c60fc4f173f691ed3c1cf062808f1546cd1f246c60373318d4580cc0ba0fd4ff74848ff580bcae23dd602b2dc8d893edcfb6003602702e84a62d883f53eecfba00360232f48d45807cdb2311601b3388aad805d1f247060131dc8bae2688795803d02247c8ff9802c88a21a8aad425d20e42560072a888a53dccf722a28f81800c0c628951eb2fc8c9d440cbf23264e431dc8796390910247391e93f2c2764408fca40982997ffc0ba0fb5ffb48490897fdc3e60fa80262d884ad472cfda472507748390757fcd1ba34051a72d28fda46948e31df80be2388c061f85fef3328cce2ab5feb3318d890f8cb8a01283e22e2804a3b19fe70b386817f8c01200583ee2d884a542dccd2129509f3f2909d40ad09648390b53f4c77a0268bde1ed48af0a68fd240a400b0df800a02785ba18a83f1210c37e107862e210800a16e48a322b8a862285fdf21688a57f6d1c6400d1764005fd73fe9fd347c90fd7f3c3820268bde0ef5fcb470906747c90657f1cbaa01a83a5466cce605484a93f0cfc24668b497f0ccde1295fbf2b38a462c95fbb48d90457edcbf232541f32f08c9507bc1ee00981f17ecc69a1a4952d7ebc69655f5fab0548aad7e9ce122ef8e857e8c14633484ad7e7cc0a3318d997e6ce8e7e5cee67e4c73e5dbd1fe48090e15cacaf62c78fa22a888e532accaa5ca977230e976d444d1de4445f8f2bd8a5225c8b255ced50a5468c36547573700c80122f587b532accaa5ce8c365cd4cab30f8c425e44ca732a8b4e3295f8b2bd898a2918a256adc4160ff9ab57e1caf62958b297e0caf624c885223a5f7f207880a2895f7b3378d8d7ddcce21295f737ca834a7dbc2ea01248432fa83d520dc84227f88357dac1aa7da4cdb3368cd62ab5f6b06c950d451d17e314d21e4514c4f3148b363135f672af82f62c39f6340d9f5f487917d7d6c86223d51373ab8ea63cf8b893f7cfde44d5f572948af624f9f4e2a18b21278c9ee2788f897d4cafa1f3885224b88e97d3c7ce2bd893e23a5f4b2bd89562b48b217d1dabe6b4841e6b74d9733784ad364cd962d88d917d0cec21c75f3f2bc82e23ca83167cecf8a7cdd05646392457ccc2de1b75f2f05384a97cac2be0b983497c9cbbe3255f233448d362e25f1f2bc82da7c45f1b3458d3a2e25f172b98a2e2ad8b117c4c2b60c45f0f04d813e2ab5f0b0dc839d) (packedGroup 6 0x55e8aee3ca956e1678732436923648ca125902e1fa2758311900e0b61cc621728ba2158fecf3e3ce8b895f5c93a22657d355697d25f589fa2808a2a295956a9018f363e892ae4ada3f9443d20244363678d98f058d3ce663c257d75f497d63aaa34e3998f018d3d7d25f58f363aa8afe3e88c6e3788e663c28f723db85ca2a08e224ad92ae85a622f347a4015f5d7d2556952a5f697d655aa40e2b58b0288b57db1a3a3d255557d755e8f2a88589d284b57d3556952a5f597d229497d986ee38e1cb57d354a955a5f597f63cd8a0227e8fa235e97d28e4956a0b7a34e55894fe15a8aea86e634f54aa3923cda08290486ce8d363fb3cd8ae28fe63f7464811a410d0f241057d7556952a5f5a3fe5f6d56a8ca95715f5d52a556a3f65f597d290395695f4cf368ca97d25f657d790297d6903cad68e663f754a955a8e4a40e3cda0821b3a3f68d3956a904cad6894634f54a856a8d394298fdd7d28fd97d9903d52a55697f78e495728aa95795f5d7f65f5640b55c8a3e901e21655e64033418b898fdcae6896918a46390ea8fd63ff2b5a26d86ec1c686e63fb34a8f6e8efce5639ea1698aacaee3caa2a95fdd7f25fd8c42290869a8b962e33b991f67c4d2362bba2e15f7caf683357d32b98a3a0b797de3a297d21a6a25a310a3e95f4c2de5f78ec22b997d28ef97527c4904648d917a8eea3f98efcabe2b9a3f643a918e462a22a8fea3aa52157df2bf8ae63e88d7a8fe917a4629236463904643aa3f6820a3065d4a3be5f763fb28e8abe2b9a25a2c388fe5f763f78c197d28fcc68e8be63ef28fa2170b78abe2b98f2a8858b11426d1f242663eb4818ee58f9d23648ca0f58f8d17a8f7d23648ca3db3caa2418f5cd2a3dc63d33ac8e661ab8f0983dcf2a84c50c78e9a0f643163cf2af8f2a8f2c2de857e15e8f1c9d62749f398f0c2e67db62e72bb8f2a3a38ee68b991f5894caf60d4a25186ccdca2308cee86c63bf07183158eecafe35e8fa23ea8ec21c461d72c087ce251a1d58edc6963a48ee58ecd17e48790360bf60832c0870e82063af3478e7a3db63ab2c08d7a0768fa2286a2398e9cf2a3e2caee3e263a3065804926ac98226a639f28f8abe851ce8e3ca8aee851639b2bd8b2a2c8a39725e835d8e4c69a55c60bb2bca0b90c4caf21cf90da4389236480904647f831227b8ee58e3e0d243750b3413920242ca3018e2cc3a79261bb86e872d8e1c7be20063830a3a37f29389bd452cac6452637b1a3859e1cf63773aa8f098dcca8e3df636f4288fcf00391763f35fc30e29fc18dacbba2e263673788f7126bc9820a389ad8d8c15a0bd635f2bc9f11879c7ce879635b834900d454d18e454501743c9015449d23644963573998f758d4c59e16694818d3d52a0459ad2035955d8d2c07606763432bb8e8e8d063478cf8dd942dc38a42d63433568dda3e4a33f85091d18cecf02876a0dd8cdd0aa436633329d8a660be49bf26289bd8cbc9d627486458cac69a8c961cb262a1c9822c98a822632715a89b58c8d1de47660cb281a0c98c7cae234a8f6d8c6ceae3158f018c5ca263c08c861f863132b88f6d8bfcc3a3b949b72b9a2fd1e9c7a626d49bf39889bd8c3dada75b84067485f470f19d6d112dd721129f458c2cae23de508743c90858c1c69a8be63030f186458bfe27689662fb15a873d8bdd242420d1de42061fb2bca1f919dc67648662f31c39e918bbcaf215d81aa86e87398bae10e4375f3b2bb9f3984bcaee84b62e748da2e348c8f898b7e2da1868e5a3a08b898b6c2a20a780498b5cade3df62d32148aad8b3d18a46390ea84662cb2b98aba3c7a1458b1d0320bf467748791f919cc67228886758b0d03e463922988de2363b55f3b7ce83118afcec2898cafe89862bb1a9875d8adc28e0be62b32608e3626b62af30d8dd98aace8e84b60bb0c4a0ba1cf62a723681ed8a8caee3a38f2a1698f8a8a7e0b61ce629b15d8741858c28e0464a7f2a38a7e858629738da1718a4caf6894628f31491f98a2cc367b262873a3a0fd838cae628f8aba83850af1b790ae8a0d21e43150ab48d90a989fe14247d515748d915627c627b3ad8ebe2e260bf82fa1c189de14e1cf627329da13189bcaf625b8a522c850ef43c90ed89ad24244cd1de44c626734a896a22962633cd8fa5897ce7e2b78f7587fcaf287f625b28f8abe2c462572b98e923caa1473e2a1462c4625325e8b2d893c692892cae628f8abe8548b11891ca4230d8ee5890caee8494b0b28e89162c2623f0769f5188ec95223c6237279880188ccad288bc9622c860ef31ba0ee2e2519f42f8b4a473919d83bcd063cf8f6d827c2da3c782fa827a0ed87fcf1e87f9f1188aca3a2468b0d26fcade26f622748d923284c62233caa215861d0da43a92364639046462a1860c4621f2bb8d5a15e873a436923641192320c489ee3e4621b3568dd9815c98a81562172bba215416d0f2416621745e918a48d918e430923243a86e23e3a21314a8739883cad22598b25)) (q (packedGroup 6 0x3a3a2c993dc7be231623738d8c3688d64f32f28d45819c2ce81964ef415831993aca562c851472ad8e367c591462694f673d98aad939cabe90582da45e9fba0c364e3233a26a3e364df2308dca3f7cfde47864db2af8119935c2be01264d33a3a4cf3c78f89809cd5e809428b16f82898a3e28e26964cb21488e5931c7be23364c335788cd92fca562cc5ffb7c29ffa16a64bb29c88c592dc1a20c364b30af828992bcc0a0fd64ab3368d8d929cfce459607b81e85b9928d056491a3a9927cec23e9649b2948b21925c23e03e9f657f9c3da7f9648f9238ed5924cace2918b21923c9e61fe648b35ea4873cd8fa1920c5e2115867d917cf0e1e18c1a1fe625b89681758eec85223a63ab3568f918d4cad22c8625b3ef8ff9895d06e400818188ecace2ca622b0a3a1d1879c07a02089b986cc2ce02dc0b6289618739ca1a583bc7ae869609f0a389c1819c2c201260272baa1b17fdcc5683b5fe32baa45d7f1e3aa8ee5faf2b2a09d7dccae68614e432eb8e41002c3860025f672c09f716adcae67d95237167a389487ce9e8c0521328fa255483c9428795203160a35147fcafa88e51f32b9a2290e7cbb60e751df2b2a0ad473cae689651bf0e29ff5468c38a8094cff2e48cfd465c38a819518f2e9879545dc69a7eb51731049ab545bc38a7f850f30dc9fc50c5caf20c54b1b2b98b1916ec37e16e478f1dc878d0e6c3720e643a70dc83a5231caea23149a726089a52c5cae62c5430f2bc830d0c6caf20c64f8f2bb8f8d3e5caee3e548d32ba88d1233caea23348c32ba88c1232caea23243a30dc83a10e5c3720e550d343c90d1458d18e4585117463911540fd18e40f4fbf47c8fbd408d1f24084feb47c8fe93eed2123ee50fb48490f9407d2124075063484906145ad21246f50134779011448d202448515f48091fd456d21e456507b4879079435d23645750c348d90c141fd23641f4fd74358fd5442d0d6442511f45d911d450d1764504fef45d8fed42fd1ce42f502747390252d2d20e2d2484f483884d3edd20e3ed4b4b4658b49459d1a22d24a7b45b8a79458d17229e515f4598a79456d16a29e49f345789f1448d15a27c511745889f1213d116213511f447884d446d11a2134fd7448884d003cfd60034fc73f1800d3efcfbe003647f3a3a47b3ca82e27ce43d70dd83d52c2cae62c24b0f2b98b0d872ca4a2b6a1c93e4caee3e447a72b787a5839cafe839620f2bda20d823cb0282364770d6a291833cafe833601301ba01180cc38680c604f0e2a04d7ffc3867ff4c130e28c117e8c38a7e864733029f797ddc38a7dd5f5b2be9f59365c38a36547b71de87b5388c9923885f2f0e29f2d0a2c9960a243bf0e083bd0fcc3860fc43f70e183f5127c38a1274b2f2bd8b2d2cacaf62ca4b272bd8b252c8caf62c843ef0e183ed0fac3860fa43e70e183e5271c98a27149bb26289b9270c98a27048eb2be88e92cccaf62cc47e31df87e112bc38a12b44a30e284a1129c38a12948ef2be88ed239cafa23948f32be88f123dcafa23d4fb32bf8fb13e8cafe3e84fab2bf8fa9171c38e17143472c083450cecb020ce433f2c0833d0d0cb020d04fa72bf8fa53ebcafe3eb643b294a43982ccf3682c62bf1c1a2bd876ceb687644f70e284f5466c38a4665f4b2949f497cacb027ca646f3c28f068c68ea683b646b2968c863c364673d18f4235ca0de8608f050d2cb020d264631f48a25917c30e29c88c5916c85222964573218f0189fe27e3b74e7709581151e9c98a39d87a5839cebe839645339d8e5285a644f3cda081341cd0689e644b2fd8ca13e0cd1e39e8f81911cafa1f38a25910e282412615b2c0a159204c812289643f211815a229643b2bd8ad22558b25486d17e487921a90dcaca85c4b132b28ae640d8b11805c5a237650ff340a01643f503745f921e40da4332b2811990bc2da87f642b4549229909ce263c162332bda231908cbc6327641f3c28f12393a0dd906c1ca0748049411d236411a35d905cae62c4640f38da3273c9a0e15f6c8525f4cad248cc93222651db487921a3d549bf47e8ed526dc9b626f91da2959569476d7d248c8f3626f8eaa2bf8fa2352955a54a97da55b859e1cb90e647791da8c98ad62c888fa374ce663746393259835d374cf023db8c1a33b8dd18c9c9b655a49bf26d97d255689be55b952a167957255a8a5230e8ca679249bf556952a8e4923226da326167874243991de47690e248091fe3cd8afe55c956a30e8ad62c888fa37789be33b89d23db8e263b663275f4956d26fcafe43890e648091de47f91da3b98dda3a28d4a3e849b748c8f365f4955a54a8b0626d8a2a26f868e555956e820859e462c36672b49bf2af8ae655b859e1cba14e2c449b726d8abe5f6856a1cb90de43a921e4639036462811a0a389be7c5956526de39226da3265fe640723fa38526de39216789b655c61272458dd95fdcc3a0c45233556952a5fd923228a8a56901956948cd52a55697f65f6955a54a97d2) (packedGroup 6 0x4129fba456917a2118b0e23e88fe9ad9561919ceaa3e9a4663eb670b1b08f059c1cbfe0fd47c71f195659c0e43695ae10e412523315f9e29411c01604247c755687c60d5835a533904648ca56a9a6942a53fa6e73a3a6db06a9f3d9a6d57296dca568f4656b411a2be55e523355694ce1f190462b189820d5835a55d94fe2bc82da9a6957a3c7a5b655c8a363a38e362b49f4a5578c363b591f647ea1424358c52843a56a21189a63d495621e18cee48c65b755d942a29586b63ac8f123068ad22c888fa24c956206ba5b6474a2199a6d42a55d92b64ab8ac63b087063eb8d4a9a6957228d8e3690d922a48892267d2903e8c8955e0bf891e30da2360858dd99a6ca569a860d71ada0d5411c35655594fe411957a8bfdf1e41592467f8ce9e8ea50470d59fe253f95564ad92ae397957228d8e923cd82da2b586f23dd8e267d2955e30d8ed641191f5397cad62958e5d7f8c3560d6955653f82da50a95762b1a1fe55e9f4a5579fe28bf95717f8c91e2bc82b62608a3638d8e9230d8ed647d9fba44991560c39fe21ee81a27e095618bfca561b0a69a8dd904a3c98e2647647c7559955a1f1a2fe8af956a55ea65f8f89f1597ac08a06762ff99787c6995955a97a956a55c95567c58e9245e9182850915e8bfa6da1c2a6e5886c57e88666ff05180499bec0f601266f73f09119468c14646866f345e9fba86794fd8bfc68a1afa2fd9bbce663c166eb2ee8f71997d55a1f194ce997a6ea1ad87029b666eb556a65e55a955a8af94fe8f39579997e5ea55a9f1645ea14299795569b9e0f655e665f1c2a0b197ad56a53f9f1645e9fba867e1c255547c753387c6867956532fccbe3549165867d56a55d9f1645fa10e97a95711f1d5661f18d9e533955a2b192ae4ad956a55d94fe0d39f1645e917e850a10e86795563c9a4363d68e2633ba65e8909579997c7021ad8eb20b286823eba6e63c18c0a997619f7c5917e843a0d245ea1422b992b64ab8ac626082de3c9a0f690d82fe3d690d655e8e260568cee2118eaa1c28fae3e986c22a28f463d08f0622a8bf286766e70b287023ac86b63eba0828dd8a8a2a88aaa296889a0d288da25f47c71f1956655a95769b8e40e55c6023334a0211f1c7c6559665f2f0a65d1f1d4ce0c2836207e82da2bca65655689822b192aa4ac956a55d9f1645e917e46086c27eea0d2843910e870955690c8f2690d82fe0a582924358e2699d89a204a8f062968176306955e3fe89163ef87c61fe66df95888cd9b6c6f21d666d704e84a59b4e27245e66cf24d88ed9b2c7822ab64c7449a4c59b1c6b21d6668b9a2a4159b0c9a69afc78622766bb2ad8b0d9adcd7a23966b38599f159abdf363e44e5f3cd8eaa82c8fa21d3874a8dd8f123de8e5e3918bf299e66ab31f8f059a8c6b69a866a73a7a2c99a8ceb28dd87063c48fa63eb8e6e9a7cbf2877669b4ad92ae3aaa1c255587061ada6973e98fae8dd8f123d18f429a4cbf22ef8b899a3df169a2c2e29a1d04645e62ff8bf95299a0c2e20c5615f0b88f2a8574c8331a8c822e2667f2f2a67b3318b8999dce2638da0d655c6673320879e20b666f7f5878d96ec1ae96e88c999acc923c466670c28361998c1ae0c3665f1c1a1de3e9665b10a9e05995d56628b956978bd10a41c5c3378b89a270c66533608d7e2e2664f3e88d4a98ee63a233664b0b6a179991c7e2289647b0ada479990d2163d4663f3c990d598ed13a4168315971e5c60c3663706a831598cc6de98bd0d248b520b416920998adf629056627868a415988c132067661f1f388e5986df228fe8f6d985c2da0be66138688b15341cd1e341660f34a896a381660b2a988a5981cbd61ed660306b831597fc7b62f388a597ec0ba0fd65f7310a3b57f8c7be7f85ff32d29ff197cccb643565ef3aa8f11907ceaa90765eb38da435979ccee22a65e33cda5df3aa8fa1976c28e90c65d72c08a1a2828fb20c98aad974ce9e93365cf31f8b8988dd10e457a235930c7be9305fa71849fa618965cb44c9185971c9ea23165c33578dc996fcd5623388ca27aa5bb29c830d96de1424498f1e96ccd563e589e6233623b291a23996bc0b211e65ab1e18e2686965a72b49f85968c70e0cf659f3228f05966caa23df65972fc8d8d964ca220cf658f32286c63c1658b1aa9cb5961c2ca3b0870e19e65832a888a995fc3de3b18c1595ec15a22a65773b0870e3ec6573068834995bc0aa042656b3c7a5573a3a5557f8c1ae7f8656739c86c63c2656344c905126bce2626b655f3c78f95956c9ee3b765573558f95954c08201d88a1953caa2229a54b226808e1ed65472b58b21950c086067653f2158b8994eceba1708e2194dca6e3e547ab1ea883189cdfba850a2728d765332b4a26d94bccb22e48c4a340916b45a91ad94ace8e3e5652701e8109948cbbe7c982c32d98e850a2c2c20a2651f0519fc1946e27a3e865172688ed5944ccee375650f3caa50b3a38f89941cd663e465031e188a193fc7ce23a64fb))) (q (q (packedGroup 6 0x2bf8af62c0871e0d99965a53c71e19e694b2b28f268f26947056a9431228511a4fc0b2a4ecc0a0fb43d702983d5a4dc7f631269332be8afe364692f36ca92b2f98c49a49cafa2bf8de236469233468b89a47cbf236642f70b68abe0bd691b3c48f0a315a1819aeca2e9ae69178508f8da44cd9e364690f3029ffd190c0620e5463f19089ee18f690b18589b218469070159f09a40c0c602e88e9a3fcbaaa3da8fb7f28d01a3dc0627c24b3f2cd8b3e34068f34428ff1a3bcf262b282da8d7904a834a28284382fe1b884ca3d768eb3598f8d19bca223e88fa6302866e0fd68a302ba8a1a39ca4e2b78e628694d7735d87da23968e32098bc202087b5a37cbba2f28f01a36ca3a23f8b0da06ca3aa0668d787295a1273c9ce27a8b0e859a179a34c2ca1c0834e0d168cf2afa15290568cb28e89169c568c76da9d1e1369e199eae7aa12868c34d88c364d468bf092825622768bb12b8509a2cca3ea2c8b19a2de32246168b3a079185a2bc7e632568ab007803a06768a72f38bd63dc56635b38c3a5985aaf59a8c365985aab6ab842e10584466aa5aaf6ab843a1029abd97ee8a67885aaf97e9aada29dd4a1339b8d6e1dd426e184ce78568a301e8111a27c6260a085c5a26c01600d82a5a25c01200a82a5a24c40a1059d1d050c32205081e5a23d3fe30d93c1a22c07ea21cbd20ef5b2701a80720189b25a20c6be1d6687f1bc9e9132dca2e32d63eb1a5a3e9a1ec9322c868779ba8c99a1cdd3e6e084ce78444ab33784a9a1bc4d6775686b74a9b561359d55a19dce61329c91a18c48e7245f2f4668cde7cb8aad9cee73a3b9685f33784a197ec42273c63eb28f8c3a8faa4150c1cc0a97e42f30bc8a6a0c167573e1a7369d5685b28fa415a15e3e690568531239dd1a13c8caa12ca622c368471c2a419a10c1e20778049a0fc20a6e9683b389a325a0dce062368df5a0ccb6a2dd8d8da0bcc96a0acb5236368271e6a76d7cec2b63a48a3e8f99f3a90563e78f991799b4e6d290568232568d2a381681f8c88dd5a06caba2c3681729b88c1a04c7522ca680f2b689c59abe6ae7c7680b25d8c8e20f68073cd8aada00df2aa00834a7d98aa61f788e9a00ca1e0b188ea9ffc862012608b292a0899fede2e0e85c8b1498536722641b0cfa4199fde3fa3de67f3129919a806641b9069f6f0cf83460d082c67db67ef89e8fad9fac0fa03b80499f9c13207a67e32508d7a38067df04082699f6caa222667d70518d959f4c26a21f82599f3dfba7c766b39aca35d075c7de07588e9743c4d2743676f040a76d9f2e4421b7433f0b982be0cf67c778b878d92cc2e692c67c32b8a7bf3508f799eecfee46d67b70b98aad9ecc56278867af143a7ab147813a12b67a72af92119e8cd2e3de64d70b1a4d59e2cad29e2679f83d96059e6ca3629095c5622cd5e62265939648b2a878ca02281a1e1964ca8e2a2870a964a7971c28fa59cacad29ca679325c8102294883d9e3cc36738678b2598b2d9e1cf263d667839b7830d9dfc48e776677b3d18fb19ddc49e74267731429fa2147676f323897620d676b2818b299d9caba484676334b851d742dd0a9d9a762768676712d84ce6d767631309b69742dd1e74284ba6d2675f09e82d19d2ca3e9d2675b34b850d9d5ce9e5656753299a4159d3c2b6547674b28d95f59d1cbfa2fd8a259d0ca2e28c95c99bacbbe9ba67179c58b0d9cfcb022bf872589fcf1e89f8f899ced2062c367373a38e92567673300584a59cbc94a2cb5f3b29a8a667ce672b2588b2d9c9ca522ca5b9f1fc9cd56c4c2de2b282fd6a2db126a282166e767232488b156adca3e6ad66172afa615034c0d2559671f3e98faa3ad8d0685aa63b39e8f713b8d0a64728d011f1c2de0bf40d31f194ce55680d20d6835655b94fe3b895762b586f23e0a54f8ff8ad62588d2a953a1393b8c2da50a8ee2555a63a55ea3d655ca70f38da0fb3a38f1e90da0fa3e2663b3b087063e98fae2a28d4a35ea26e558955e06a87be241a6393b8c2da2b1a3d655c8e363b8a1fe55e4ee33a48a360ad8af2260a656412904e314915e44889a61ee87869c3955e294896e20b8c1a3238ee21a595299c3c7ba1ef95622528d7a93266570ada1898f5ca5688c40d353387c655680d255b86f255aa656555a70e8f5671b1ad8eb2852670f8af957a399a70e55c67177c49179995c6f2995667740f90cd995d2b255e8ac68f58e66867d21255c52b31bc91bb3cda13932de1669ae484f2b88d2a2264807399a59d034e6565338ac626087c6556a19e2bb92aa4ac956a55d956e3c79f1645e917e460a0d2843910e9a995561a982de8f3a43290d90d60bf94fe3d682960a48e2699d8e3a38d89a204a834e32d8d02280957250a91ba8528f062138fb65578c1a24380d2201671338d8edd9c3ce8e7c5917a850a3a59b8ca5a321882d867e6561f194ce556956a55d956e55ea6e24ad92ae2b189823aa82de3c986c2907a14a27f955e919870a53fa70e1c1a19d9c3cae6) (packedGroup 6 0x1dfa049af3c55e1cf672f1aa9fe596acff63f94eeb457910e3baa5aa1fe572b35e894a9cb972a2c86bcb9948fa1af1e16a3e86bc33b08fa1aefc94e0756bbb389aa39aedcc8e37e6bb3389868a1866baf3a486923b76bab2ee8c95ae9c59e30ea409ae8c6920ada1f9a91c6262f2aa45ae7ce363d56b9b0c6864614b873d727c5767276b9744988d1ae4cf369e86b8f040883dae2cd7aac0663398ca171ae1c3f61f68c0a23d6b8330284817b7cb7e2dd87827b76b7f2d68b6a3256b7b9d18c95addc47680c8485a88cb6a1df8b761e0aa21adcc0aa0796b6f1af87696c2c0d66c26b6b3798fa129ed12229e6b67839a875ad8c82a32946eb0de837e1ba6b5f3a3a3a9ad6c3aa189689fa278615ad5c13207940f796b80f61216b3b30dab39ad4c3e60fa80c23036b4f47dab4b8509fe1054c15212b6b470e0838a1426b4330d9ee5acfc48611d8bfe7c96b3b15fa341767c3ea7676b370ea851d8acca368ac6b3333484ada0fdaa6a0f9cadacbca022818679acace0e3d26b2702a8105ac8d0c21b7649f1c1a49dac7cb522dc8e85ac6c6621716b17ac5850dab2c47aab28485ac5cb529ea6b133b08fad990cf2698fa64127ec9fa2ab6b0f2f28bce271663f2bca63d61dca362909875ac2c56e6f86b0733b8515ac0c95223b6aff2f28e85abece2616b8619946cd7a9466af71d39cc9abccf363de6aef1438f3e9ea603b2be87ce80e67e30f68049946c39e9f88aa22178c729466aeb1239dadab9c55a78865af96b8485ab8c4b67156adf1f48c15ab6c7061d64d0f3438b89ab5e9e20eaa5af96b8109ab4c7061d76acf06888f5218c7ce2186acb02c83f5ab1c3821846ac312386e1aafcbda3df6abb29d8315aadc6763b66ab3376a3224396aaf0b8a2edaaae2ea1ce6aa7004801607960bb294893e8455f9b82e89d67e6640b0b8a409aa8d2021639529aa7c59e16495290c3c1fe0c36a9b389862182ece8e1cfa0ba4368a767c466fb294893e1f3882e20f80829be6403900a50daa5dfba850831629da509aa4c2e29ff6a8f3178c768775aaf1aa83aa11d56631df898e28941935988c426ab41870618192012628f28da28da1bcb522d88ca179fc38e0e1867d70dc4baa1b535779f9c362689e751f5c7d603240eb4d5935a01240e74d3934a0124003039800203a4edb3b689d23ba628f8a38ee998fc2e298f4e13189861238485c59dac3420d18a8e9da64ff251a4fdaa2c5921cc6a87294893e2c967df25da7ddaa0c94e2c989fe28188ea2a98339a9fcc3a30d9535a3fc4daa3f66d32afa6d18face928fa6a131b2aa11a78c6bea786a7b1bba881a9de74a57f514728b9145959ca4e959511f1dd911d446c7764464fd71dd8fd583cc2da83c6a731bcaa411b6cbd61b6687b2b4a87919bc0c219b675f02ba75da9bc14612765a3295a375483c2ca968439f2bf920d0dcc3720e7518f019918d386ce1a2dc8b663638e1e3ec69d7291a9d5964c3569646a6b2b5a4e91e9ca4a1e96a6716b86e612285161758511a98c6928304e5f397a0e9a97cd56a058f8da96c6de433a282415923aa8767ff864831523cc8f223b87de9ff6a572c28916a94d1868c88ddda93cebe3ada1de85a8fa980ec98a80e6a4b23f87be2306a4718986123848e85a90ce663dc6a3f25a889d5f4c77a1e097d1a8eca462b3a1a5a89c7822dd877e2da894ea896a371de87822b489662266a331de877e2da8b5a294897220b88320408c99a8bce367c06a2b1bb87697b7cf4a2ab5edb7b69e3236a9edda89cd8a2396a2336288f5a7ccaaa3de688f4c78c364b85aaba2393f945cdaaaa7c917273f842a6b16a1f0b8aa1b3e2aa1727ba179a84cc8a1206a0f1bd8769a82c02200f819ea81c96a2136a0324d884da7fc8fa213c77a1e0884da7ec9521e0877e9ad69f734b86fa3dc69f36aa9ade749840675c66e31de877e9b869ef2ada3b29ae69eb25a819d32dccb685e69e70b28681a78c3aa12169df1c185c5a76c3aa1854863073886223a69d72b389b91b6c9b21ed46d71b68a761b565cf319a5cda74cbf23358b899a5ca563aaa695a73c59633e8dd5a72c2b60c369c72c5a1660c569c3416924a94169bf45ea142a3a443ba69843908bc0ce08b69b7004801607d58d312784a2005a9b55dec1aa06c977910ed8d210e59671ca9965a6ec38a1298b760126887022a885a6dcb520ef69b304e849da6bcbc6a6ac08a0ef69a72ff83e9a66cbc611b99e701f83bd666c462a66597b3fb906d63cc5fa3dd58d363498f210a9999634c42e63458db20a810d10ed97a636843a67969a32ff83f1a67c662194861da66cbfe02c83f181ece0a09da07a0e958d311198d1a65cc0a0fa699302e83e5a63ccb2340698b02c83eda61c0b20f9698302ca97f2ff83eda5ec256380697707fa97302880d95cbc1b206a972da5bc5be19e634f1b0a34da5ad066190647b3a7a479a59e47211f6953a549a3da58caba857695f2af8a3a9b4695b45e9fbaa55c1c60c569531bb9967)) (q (packedGroup 6 0x1f89ba60098d9614e9c91902c25e3b295c21f98a5eb3b8e7e8098193064ace69026cef1a694c97e6c59e7e66ceb6a99c561019c659d4ca3e9d46ce715a857a59a62b78ada1cd9d4d0da43aa142868a751b38c38e0e18685ab8d0de834a3318a4eae272461af2b5a291570e1ae0978ad60b89f8e2cb897a25395ceb1795c1b37ce7e8156a97389a055946c6aa0c161af946a1ae0b8825eaa5869a550ac1a040a7fe06881c6578894609a6c1b157956aad7c6fa7326a970b887364369fba0c581a20719f5257867df554ab5e551658b7eeaa960c582da53d651b86b830ab018a3e097a58a45e917e4649fba83490ee0b88316b06a51a1a6a7de846acdd86acabe86a6cdf06882e253a8abe07182fe579815a2518265b36e11a55167df0688f367f1a7deb31c1c654e651ba339282071a17e537a51a53a6c1b068878293f81c64b9658b4739f16538a4b739fa1c98b5ce7e8b561af572a1ae57394da8b391cd86be1ae5729f1645e9fba2ad825e0b8a15e0c595da3cd9fc607195c186bd5ca571825e39f94da8f395da809cf368c7425f09c825e56e51db3c98ac2476425f9e282720978e368c995ad736cd32147425f09c95aab028272b3795a22908ada56b94d62ae82dab0a917a45f91824619126834910e8c8a1ae09795b230d8916736893a56987be1fe8786809425f09c94d60b695aeb3795a2290ac2a45e9fbab31827256ba32609c94d60b695ae2aeacde5688a42b0a917e834a1ae460910e45e9fba389ac1a0978ed2310a58a54c425f25a82725688a42097878625a95a203387fe27aa4b60996c1b2b6acda271425fb06825db37cada09ca08a7e3828e56b94d628fac2a45fa0d298563030ada301b36c28e98550b30ad90b28d76cd71ef81c63f76cd302182a5b33c8464356b8f2868a02323ab8db32e08a17fa1c98eec93a8ee6cc78d7957d61ecb62351587361c891623f988561cd87a2429871b30c2e2b2dcf26b2d6cbf48f915e3b56cbb48aa1a2b156cb71238cfa1b8a62e3d66cb32de8d45b2bc95e1e6889d396ce5a94e6cab1a98769b29e63e21188a5b28e4421b86c9f02a80499c4ca369c46c9b28d8ac238dabae19da17197dca4297d6c9730d94d9b22c73ab18e38e0bf6c1f0ad95999d4e75294265ff97f889d892c57615e94b509ce24a09cac1e72b6c43b1882fdb0bc9fe7e06c1f15ea72a5876c0b2599fbd892c2728929611b01c71e7346c0316b86dd892ec02473919243b9182443917e834917a7ee8abe28fa24a09c869a55382da84283161ce82fe27a81a20568202513826609688fa0338102575880230d896a5876c0309c94f1803e00e05d6bdf0b8aa59ae6c96a228655b9568735ac8c3c67196a9f16bab21656eac25f848af09d88ad09cebde09c995aa98ac0a56367cb05682da059942e25aac1d656ebde5398a3eb0a919243b917a42a9fba09cab9a5344273b10abdeb22827238d82dab0042730b6827228fac2a45e91927ee90c243bac0509ccaca0b6862aaf7872a2bc8f26aa782feb0b805e09c829a4069026425906a3ffa7ca1a6995a1bf956a1579c99656d54205684b234c83960ea995a711851215d848a05d86e204aabe345890cd9f2c2da3c9aa9eb0b82722b28736af890da38a90c216e86dd09cc27209da7c9b24e17248bac8f43ba119b10ebdeb10ac8b539ac0b28fac0ab0a6c43af7a0aab106c87214893a2296c432b282da5828f2628fac41aa8cb9e0e96a9f83490de40c90c27ee82dab01547b1698739480d202aa8aa9e51e48af22b90a1b20cac28a566030b8a601b1fc58e1ce6c7b53383aa5326bdf9caa78a88eac7690ea79a2b08e36b1ea43a0b8a1728bb921648894367ee915e30dabdd3f7cd5e3f76c7baab9445b1deaae50f6c7305982fdb1bc0ba0796c6b15a9669b00cf2690d921648b9fba43090eeb006193864a179b19d72a35e894a2a18a8a2398a1a3e86c6305682659f2e7ca8426c5f071857a9ff6c5b15d857a5116c5728fac29b0bc2dab0b62b32b0a2b1b14d21648aa63e9b0d152211a6c1b13c9023766c4b06688a1b11cac285c6c43b0a917a7dc9fba430ac01aaacf26aaa8f55b0fc5a606ba7fdb0ee14eb0a6c3724c8b25b0cc7aea8e6c2f2b282f9b0acaba9054fdf3768fde2336c27b09891224795c1b09d4362409439b08d5ce5798906511655b956a1f9af5ceea169abd5b02d17a4649fba43090eeb026b9b3a48692ae66c1f099ac1b0688315b05e2c20bf52278c89225b04dcae6a9842a715655b43889d69564eeb30d8a424578eea279a245b03c2da8bb6c0b0b8ac073c9ac030c5abff1ceabfb14986e12ccc97a2cc6bf715a9f99ae6c2b6ae66bf33238485918cec69186bef1678c3a1a6a409444ca424446beb3cdabe71c48fa5923ce7a3958b89453e0e6325493f294893e2c85113269914e314911247ea48d3b6cc3a3b64edf7e48eddaf8e1728ba8735956d15e9566bdf3b589ee8426bdb95aa1c1af5d0e21d06057291a055af4ca521f3893e20c604b) (packedGroup 6 0x82c95fdb58cd5e57c6a5f3e489e6a976d5f868ac2993be8ea49181c693b6d5b1f688e9a13ccda362582324281c6357a84e0c655c360895c260a5823245982162acaba2ad98a9b55ca4e87466139849245b54ecf25764bd72f58899b53c03200f877e07988e992ed1267ee81ae0c6831627aa4b9b52c6c21d65e777eeacf531cde761fc9e79218c9462184c5b31c8c59b51c68a19e4c5b3168b89b50c85a05566cb263a6c9b4fc55e1ce66cf35ea6cdb4ecd322294edb1a68ed9b4ac9222c6422f056822d523ed2a523892260a6d373018d8db4ccc363726d2f22a88a2214897db4ac91a2459499b49caba82b6ac70e3aac5b48c93ab47c85223b659b3508f7d26cc8a222989b29665f5f7d78f59b46cab62696d173c9ad1333e8f59b43c85224d88a5b42c1c650e6d07323882d9b3c8529b362d32bea2d11ecc7b226e65bf06ba5bdb40d0fa46b65bb06ba5b9944c85224bacf22298d4a94465bb96e89ea2336cff1658dddb3ece363b56cf70b8a635b3cc85224ba61da12c48eb3c48c74149fba44c917aa1288c5b3cc316153908241465cb3e88d4aa13831629a8a722c3a5ca2326cef3b087063eb65c706ba5c5a13d0527ee913245ea84d9adc85224da6b50e7c8520e76cd7254a6b5b10c25238162672b8a2659a1e6862c355c324595c1affc6fa145603f240a03dad6cc36a956a5b71592390bdcabe98a82f5608c90a608634315ca341962c7da28963b79d18c998c0e1da85a49cf30ea3b5097ce921a5a301064e78a064aa5a9e2a58a06489ce56a8a362b195ae9059182443915e45fa0d245e9fba09792ce4b5a1c255f8ec28ef95b2aff95a230d8916ad689ea27b87fa3b589a29856bff064a58a27395aa28d8ac656ba41645e9fba0b683160689f5207195a5ad6ca362b195ae905917aa93dfba99263bf3cda0268ef8fa1273e58a064825eb0295aea938e7ea35a02656c8c364b292d22b895ae2458a422afa416460910e457917e834917a7ee899a0b6a17a0c589ce27b82b20ab88021fe8ed61e1805a2eb89c61e5828e43d82f60488fb5ab8cd4206686faacd6a5b96295aea93e3ce56f682f1beab599f4c6fa556658b06494d586aea4e3e960ab127a77d80fc566b355f271ec89c5715e2821b855c323f983d482dc560ff9c65407ce921a49209354e12eab887351b6c71e19e85ae3caaa59064c192097a7d21b6a0aa86b8d4e58846db82a81929f486da5858d4f3a382da9438f2a7cf923a492a28243babfd1b6e7d206482da473917a96281a245fa0d22afa3ce588896ab10419357087e60978eca3cd86da3678c360648ad67388313839abaa7c98f6d064cd4e57086da30da7d20b681920fe8a4207e83121a4a7ca4ae92c22af91ce245917a45f91827eea0d2457910e273a17a0c588021fe89ee0ac82ae0168ed60368fe23f98fb6407812280f82f5353d5c21b68c36367825e3cd87e63b28ec23538ad62cb9ce23e8894e839a82d353c6da097a7d2570a1aa15e92fa4bc8c363cd82da290ac5e1cea7fe57890da43890e606881be06d9fba430915e443a32285e89ea27b82ae3b58e2694eacee3768dde20087fa3548d4e1508ba2016a4a63cb86e1b3bd2f64bf8f3623e8ae221488ea1f6ac2f7c88f6d86acc360b68a422af91ce245917a45f91827eea0d244389ce0c5880206880ce86a431357086da30da7d20b68a4215e8311b06ca6223046db09786da86b8b06b0b67cb1a4958d1b6c6da097ac1a72b46db9f491ce45e9fba7c786da564a7d2473917a7ee9f1e45fa0d22af82da0979cca1be82fe9f295551b6e7d2473919243b825e1b6a2e31ceab5eb3146db3b0a7d2473917e834917a7ee8abe0978f362bf82da06495c22908eca7f18fa235ca17a0c582aa068a8ceb108dea7388ed28b88e7e73b409702586d9b36c5921ce5ca71369ca5b31c57a157956db0be78a5826bf77dc8739ae9cd5e37667df2458b199f4c25e72b9cca1be855e53364832f787b5902c48292084758bedf3a53462e365b87e62978a261f888e203ba7d26e79aa5482df1e482a245849cc368495f9b98990e9737ce8e8b84b272b8819a350ac85064d5c21f98eca097a2fa86b8ca62b581927e69546554aa7e53282da9f78d5a15e9246737a3424158d9223e83162c981a2b0b5f9b5708a42310869a7e682da15a83117e6d5c2097a2fa86b869a310819253a9f9a53d62fb8be819290295428f39551902c1925708c421a6a40aafd9615902e32a8beecee06494ca53994f69d4a2f9064d5c21f9825e3b2819286b8ca67388c363109545064c1920b6a40a1a695422af91ce7dc917a45f9fba83483160bf81a20568266b318952b36640b06495c2097a40ab3c9542ae99609b3cca42a33640b0b68f362908eca72d86ce3b08fa63e8865235c9c66a33954229087e63b28c42738831232883fe2f19c55064ecee57087e69028191b39c8fe32d640b902825e57087e63b2acee3cd9fc665b8f362bf9cb61b38ec23e98fa2195865235c8a2671988e2)))) (q (q (q (packedGroup 6 0x88e6f630d387691d5c34e1d56f5f16baf5b0ea861dbd5ca4e39caf531b0a375bd3ce72b556f4b2b489322276f0b324af09bd1ceaa8146f430d597dd93dc90693d6f3f0b790d5bcee2da8736f372b78aadbcce2c24776f2f40ca0d2850917e3e289d29056f2b0b682fe40c9fba850a64a27ba4cdbc9ec1682b6f233caa3a6bc7d23a8a0aea989dd1ce1a6a275bc6e7463276c471a2a8cd458cf262608e36458922ab116f17910aea5bc4ca5a3276bcb1b08a5a3aaa3763c48e6e3938c7aaf26f0f296a445bc2ca5a20f6f072368d918edcbc68ed6dcf0e3838619c5ed72e6adcd6c3db0e7bf87f27b562872b08e368a16f033c7a29e9426eff15c8d5e1546efb1bc8e7e924aa3a21e8f71805cc3a8056ef7399a58dbbcc69284a6eef00b803a07a4fdf06c8fddbbac57e50f547315d94b1480d202556aeea5ea859651c6eeb161858a526414b05281e96a7db3207f9a9dbb9dfd605f6ee3bb89c45741c4ca741587b2d39879bb8dc6a1309b31b4dca26336ad35bb7c2da3c7a12e27ba1f9bb6c4723296ed7b79a85e3e84bf72fda7467df87b62938ca581acc9e3268eb281a642b2938adeb9862b338da43690aa2b17c3cae27c36cbf3a3acbe9436b67ad49d959e0dec23b49eb598ecf36ad94d1f347a63940ac7be24181ae9e04f831a8902ab854d073cd8ad68668f7a3e08e56341abc5bb4c6b63ac867942cc69642c6c372b4ac35b44cacab446ecf2528dfdbb2ca561b08ad61bcaa72399ae4eb986ec7843ad15431d0c6ba96ec38a0aea5bafd0c2ba96ebb01f8105badcf2aaf76eb30d5a0e9babc6f61d66eab0b7aac1ba9cf26ab06ea33c99f31ba7de2a1d19e05ba6cf1e8906e9734bade1ba4ca3e93e5f9b7e68739989c9d29896e8f8208aaa0db920dba2ca02352a485ba1e4360a385ae389861dba0dfba430abfbafea681b9fc6c60eaa5ce11e6b931beab91b9ec6921cd6e778f6ac8e4926e7303183edb9be0de3d0a5dda50c3aaa50617f46490ee85f66333c9a631b9ae53645e614728fa145b99cd5aa856e633dd8f063c28bf68fe6e5f82da0f5953deba75284c677463c78f1aa1a45e4bd72588d2a2b58f7a3dca54e2a88bd5b96ea168636e57843ad71b94cd222e26e4f39b8bba3c16e4b3aa8fadb91cbfe7ff6e432f087b5b8fcda624ac8ba24a6e3b12c849db8dcd3222843f33f683f20308a257f2dfca0e96e33209ae09b8bc026005810db8ac4eaa666e2700980160416e2336aa98db87cda6a636e1b09d8299b85ce0a16e43a32ec806a0e84b4318b8b41b84c2cab75ae0f2aa8349b82cbc2328497325ca499a1fc70aa1f6e070b98339aa0c94eaa06e030b8a19113ec4faa6b4e432688e0a3904407101842a75e6dff6be87f27a76dfb0c18c0a07ba8323648d8e8208b528776df736c8dbe7c1427f09f82eda71c2da9ac68f33a490b19ceca3e9ce443b10eab51939ca3e93960db0b6a9c57e3c3527e35ca3836a055712dca27124b4341d90960f58b4216e52072e687f2000a8f21e34f6b28f8c362c292063b54f673da8f65b7cde4a3b49e59b7bedee7928dae78f6def36d8db27b969cb0b8a9c9b7ac0a201381fe0376d4705184adaa5c0aa0429cb300581e96d2dcb26d268f745e919243090ee1b7873616bad457c4cf1e0b6a1921ce89ee7c46537449a14294d62bb2b2a0d2843a4328aea171a31d032485a43290da2bb0a3aa95751c7028ae521b4869f1574cc3c61545d1b00983ed70ac42ea3d5b4f04881756c9c0b211481116c8db2670a9b2201b9b4d70ac05e0199c29713dd1a74c841673d5c4b7119c4a1109c4d72cdcb2a3184ce6e25cb313684d26da5b4b7519b4aa315ca3728842e1099cb1728dca210d9c95991cc0e991619b3cda199b79cce21286de31beaa41971d1267eea5c5b77e29e9436ddb2b78f363db6dd73b08fb194dc8ce23289e694d62133e3a2121b86a83076aa820d48a862a388eab74ca1e0ce4a732ee8ca10c6c31a0c589ea27b8a7229d88d289a8f95b73c7f21e36dcb9849fe1b71c6ca1da6dc38a7a5d1b6fc2b6b6ec2da86464bf25ea4bdb6dccd28136db3870a166b156daf2afa415b6ac2ce19e6da71c4a0b1b68e16e8094c7b31e8c6287763c70b88f2a8f18b1937ccd2a37c65bb4499fba96e6d9f2ae8b15b46e5ce3c46b8f2aead1583bce6a293a0edaa0c352aa0604728bad1961dc976ae34ce728f9875054cce60546043198a04281184ad8c5e31a8c5623728ca23532fc77632f6d9b380887a37d4ceb2158ce985dcaba85dac29b65ce628726d8f293ad8db64c9e245e6d8f398a0d5a86c2e28509fba3caaa19b5fc8fa2296abb302a085278dfbaaae89e1b1bc146b1b6abb06aaab989ce272b5f6d8b2438b1692e9179b61cc621f4882d972c1c69725f137c490d9a85dfba8508f8e3e48a76a85618b850a1bd278e1427ee89e28625b4b1359b49b60ceae3c46d7f45e8b15b5ee5ce1216d771e0877a22a6d733c78f596c7db1e0859bd5b5bce2682b6d6b1a3873db59d602) (packedGroup 6 0x5f783565569ba655ca1af1cd90da850a0f6438915e3a4957a7d2955e290a246aeb956e389a0256e9c69255c57df83a8356295942a53389b61b194ce26d955a399a59e8dd956e55e85a68a7a0f51b6c6da555537b55d937a5f7835abda57df4de97de07e835d5f7c6da555937a0d794fe55695765339f1e7ee90da26d97de55bafeab9e95715f7cad625c955e40795722958e661b1a37691e9579234cad6234a3994dee78a55d86da5f78a022b58b2ebfc87e683aa72a4de957a53f95565339f1e416924a7f8956d4dec3129219ce28a9937a6e981aa50a572b1c69cd1234ca02afa46db55d8ad61b6a69a55e8f363b0aed6820abc2bf988d22cba1ae8a9b00d234d5761b6957a3cda0828af835ea0595761b6957a9a6afe63cda082af08d4a3b094ce0b68ad65caa3fe558955e07188d1bf9d56e8af8f36820955a3b28ad615eafe61f98c3679283133cd8311bf9eff20d789725576f7325c835da05d5761b6957a3cda08253f61e786ca1e6041652b1ef8902355a81694a6f6b0d7aefabf9676b1009dfd708ce56bdc46db55daf6a1b68e8e50aa3a6491924a41590eeb3d94fe708a1965565c23708b0191b6e76a2b5a41291d897a2c894ce2808a0626d86aa53f82da3e186d99dae76a556acc6b77676b9dab02f0d6a7899dace8e533942a55b8d5ac0b955a9da94fe0b68f92c0cdf3698d676b55b8d5a3e18ad60d587029da8b2ebc19ecdc0be2a250a702b15eadddc09c576b776f6b55daf6a55ca0eac09872ab6380d1c09d57250a94ce55689b615db01655bb023356b009bdad5762b581fa55caa6abda894e556afea3e1956e3568d92b319e55c07cd92795701b1bc9d45c05ca56c04ceb232286ba3c4700f7249ba61499cad9dac3561c0a769c02cf2abfb70072a9889931ec7063b086b631e8fa5c00c35688e6fff46490ee8656137a85a135bc2e416275a109286ca1abc26ffb39ca055a97e1424498d56244aa5dbfdc72a0d76ff390e955dbfbe29e3e36feb50a957625eaa69bf9c35e1ca80d15d1c70eac4537b5d3975230d97454ddc3860e08479234d3761ef88d14ddd13a416831653f48d32348a62211afe640c9fba0c593764dea3bdbf9c2fe056a265bf8c33207b466f19ba647800a645bf7e492a8e8bc2205896232760a30b6a616828a1799edc9969ed6fdb3ac8a25bf2c462a606fc73ab8c563c46fc33ab8ea6381a67e3806fbb3cea02db76c34e1d968f34309f31a19cade2938e6291b67bb1ca80d21d966872af82da9a15ed70169ed59a7ce7eb76648300c80460b4966131eceaa2968c7a3c46397760842e759614f25788a57dbceaab92a69e3e95c8f2388349720cafea65ab522a6a5dd42bc652a65463f42b863d71fc2e2a3c5c770faa9963afa48571cc3460d08a222aaa79571bc3eaa6483e62da80127db5c5b00f80460bba6c9710cb663285c230d594fd6e6c9629245a9b3de85f23db4fcb88ea3969244c4f1cba14e9ae4beb25ba4912d0cbba3788d451e4c0a21fc80de9ee8c4d014c05203844fb1239c76bf19c422d09c7e2e984fa1f98be901bc06e1e44beb3f2860201b9c212d0c4fa1f9afc671084b27f383fa6e69c722d09a9aa6684527209c6a7168b9236f8bea3129c7646a860617590764259c8e71b8e0a2104b436e69c72bf19c422d09c8e1819c756e6efc671085ea71d4b43bf19c4202684b27f383fa13e87e633b8b427168456a199c6a720afba36f8ed271d8c4e18091b67088fee014afc92d0efc671084b27f383fa13e87e60299b9a70880520388fe22d09c6e1759c752d0c2762d05b9bbf19c421809c753f2c6021819c2272387921819c8e2688fc913edb9a6a6afc67108cee12ca86671aafba71da48213e9fce7209c7e1fc844654d6483bf19c4271d86020feafc67108ceea19afba0229c761819c8e2e89b9a6a69c22014afda71fa48226685d617a9c6e71c8276382829a406902e2d08f167168e3e115afc1bf6c052bf19c4271d860672389a2bf68fcb3f285d671b6fdbbf19c4271d86068049c8d6e6efc67108cee12c807ea199c6abee9c76bf68452716852e6e682329886fdb12c86067239fce71f85d61809c6e708806e2688fca8046fd702b8105bf4c10abf3c0260676fcb038800202881fa9889b99bf1c4c67245cd72689cd5bf0ced27205b2fbf09b2e12d9b29bf0c4ce12e9c41befdb3e72b84ba7246fbb6cc9b3a12f9b2dbede38e8466d6b166ad69becc2da98d6faf0b68abeafd6fab4008175be9dfce270576f28d8e361cd976eaeb6fa38ae90ddbe7cabe0b781668ec8b15890e6367cda241a87d23a4128f2aa8768f70b7a8f5be6ca5a3ac86ba99a5e2f78b8371be5c0ba07a6f934838aaa95d6f8f9358a25863ea1a8636f8b1ef890623364e3359a4e1be1cf2a3e36e6bb9aa6b98ceceaa8ce6f8328f8e8e29b8a629c56f7f4219139bdee2068cb627f28fa27db0eec3a1ce6f7728da27f38d8e8e89f5a5b36a8dbe6966f733cea539bdbc3660646f6b0d69f85bd9c35a)) (q (packedGroup 6 0xf803220e810a4b8853e4a980d607a81b215b9a8d14fdbfa07d81fa008803220e810a4b99bc62439bba7b78b7600f8b6a12b86ca06c83f614f46cb1b28eaa1c1acee19ea8329b185de967453f00f803207a8b762daaa1225f8d8e6f29bb614f9c116fec1f620e9bba6f18eaa2819d761b08f124b9890e2dd8b6a6fe8c8a3635bfb4b881fa00880320428b6a2d68c9e4a98dea6fe483b6ee8eaa2bf8a5a598883a75dc04600cacee3eb870a0b4483b6ee8eaa2bf8a5a59881f607e883aa0c5d6329686ca99a483b296877a008877e8528c861b2afd620e5cab3cd8afe2b89c59701c1668ec5bbb7019bba1b092e607d9bc6243877a4cba8e6a9c8e666f78d424bb8cee3c1930e4ad8ab6c178c1a461a322b3f5c8b350aa71701dbc64cf8aba857929a6f18aba4b981f64cf9bba243877a2c0928abe7a5ca98492b645f92c61bba0d284382cac15a43290d92ee2689e9d6fec0d66c15bdf34aaa716f1dede4bf455706b8f2a244a5b107dc5564cf928a6ee92e6495af566f786b61c1b04200f803207dad4a1bba7ba2dd803e12b929a071848e6f15bdf0b792e67b79bba49592fe4bb86c26f392c63aa8afe920929a29682b6b3992e16f3c70ab7648c71ef88fe2315bbb20192d5155c80615592d56e8c9ee3e545573e19ede4b98b762da8d6636692564bf9ba22c09bba06885560b2b036c158a5a4bb92e223fae69155cd662df80462da803217192c60fd8e9e9419242420855612392b66f386ee7645bcf0f185224a99df21b2862e78045572dd803e12b855676c83c618b92a61af9db56eecb7600f84ae2df80462da8032a3485c64b183f66ee9bce76c9d6218b86c276d5bcf14e852675d5bbb6f39bba1489bdd6e8cb6a2dd8d9a00f92e600c929a07d81c67019bfa1d28b7600f84ae6e89c8a72a6613984a0f5827c43e1069d797b7c8067b792d64a683569695edf0c2880682792d68f58ad22958af6263804600f82ee7b78eaa920a832b3b609fa9aa09e2599255827e09e4b965b3416924a414913296c609f7d2884e06baa6a23e8ad60c28af64c392e21ef9c5a3cd933e355a6de9804807201a09e4a692e629582e22b4a3d64c3ac3e49589662c8480720192fd883c72ab69609f201a09e4bfa3d64c3609f20192e64bf8a568279256848c352883609f4a2b05a4bb8ac60b785a61ceac8a43690de056aa5e843933e2b4b046b5d932e33ba785201c8064b9929a8278aba848a5cba36a9be2c561230b8a959827c8064a692e61de932ea7fa8e68f192ee4cf8a2e3aa8f3697248074b9877a827a1224cba8e69788f364a292eea0ca08228ba8ce4b1868a1a388064a961233aa8b022aea1224b182ca1c3b0564bbb05e45e90c21ab867a16baea24a261232ae8f262df804618a85c6848928a0b7a8ceb0a868a1a3917a45f91924a990c2834a10e43b86e26c4811a3d5873a12e828e389af5a4ad705fa36a6baa6fd2e223e890a9b8930d848ca2e4bb8a3a4b88e72872609f1dea9be2ae933e4a282de8488e26c1792c683da6a648e8a2a28ba0d24bba09e046705fc0d8a2a888ac29a6fd32e4b9877aa39933e4bb8f2aa7fa9be9ae69ff4b9890a4c392e623f88faa7fa6e24f370473aab05ec11706b2b58a568e65b9f6e79ce1506c77a4fda8e650670671de8022011803e00c80eaa399369c18c70e82c705f82c832e83a705b1de8e72a8e70572938eb2598484f258884d47ee71238d91da47e7053964b04f3cd9c59c12c6eeacd70472bd8a5659870430d3b03f1c08765c0ec34e71b70373acb01b2c082ca5984a932a68a92289640728ea405a7cca8ea7c700f3579849343cd263436feb2e587f201b6fe73d386fdbdaca563c06f430ccab719bdc922be747c31ef87c29bd6cfb28c8c36b3e5a7f0809a7d72cc01272c6b23430aea197dd17e8349b1189fec2a274a4cd71bc6f25f75bbf34c8dfd5f7c6c21da4fdb54a8fda18a92ae0d39c6eac84fdb0d3952a1c28fda55ea0f648ea10e8a0869655c868a0f1862a86b95761c2957a3ca868a54a94ce0b7a4361b88e263c1a9a675e852615c843e1099bbe55b9aca74081d2321807e0444fdb1c2957a54a83c60d3862a2c08e9e83d923e491a206868a32e19182aa5f795721d18fdaa64a9960ce94ce2a38a9e2a99f86ad488f655a8a5a5588abe2c388fe55757df0d3952a0f1a0f648fa2068cb915e1c2862a2c0a5f6273aff2557956e55a97de89f95662628a4aad487470f19d8676687467656b4f1099d799c1eb4e273619f11da7061215cb72b8a2d15f7d2ae4ad957672d86f21da97de1d85cb74de956a533957a2afa19e55d89b6bd086c672d6f431a288059a6e142834a33284c5cdf15eafed5f7cd2a2b887463de896a34a8ae22a88f3a2268e0637f8bc2a74537b4de86da521c3529e246db1b6937a55da69a5f794867379ba65565cdf1a2a1ad521e69abfc97de521a592bd08a2a55c957a3ca9cde310952aa05c6be86bc6f21da54879a697de521a1ae5565487556a1ea521669b) (packedGroup 6 0x8d792c549cd32e2af82de1dea40e8c9ac564bb8e2645fa0d20be828ea03524f2b6aa3d201d28a03981f64b988064939276b15917e834a4320a39271493cabe213927a3a3a85a45ea1429414ce71a98759213e87e72a48074a28abe28f80e64b9890e2c3917a7ee884e339933e4bba40e4cba87e8af88064a64ce7243933e2bf896e4cb8ade2fae87ec13496f2af8a3e2c3917e843a0d21de87823c99b123d6815a2b6a5e5213d28a2af92e62439c1120ec48e0aa4833039a72a0d686c9201e1c24b1439b1a9aad90aac3c61569d5d039c83a0e692d607d80e60aa88324bf82aa213899a2df8b5a8ff8e86201877a00880467ec86ce0a99355213d2fe2fa92ed20cd28a473919243bae7a4b142ab1de82aa4a2884e9dba32a4a942ab1de928a0b78ce62bf8ec220ca76e4bf8a52598b01a0aa92a64a6869a87e48334bf877a008877e00c8a52201896e20c4ce74bfa3fe4e040e720e92d6039928a473919243ba11a4c340e707d839a039aa324bf40e70e692d64b980e649592fe339930d3b7ce921a48edd339c5a6244877a008878200f8ad2255889e226819e1419e1122fc8be1db8c730a3a08925fc28e389876e4cb46d329286d1039c83a0e692d6039897e2af91ce45fa0d2046828e46490ee8228c1f865943d25fca3e4d693624968a4ab4a917e84386d24da8aba85c88bf389a1c91b4c77a2b786d1039c83a4b592e6008804600f80322ad884e4d8925a24285a68518b164db917e464a10e43ba2964da8f3622f80e61a4872d22fd2e62adad8a4d0a83295d484f495affe473483b07d931d1dbcaca90c904248ba1711b4ce7e869439b07d931e2139d560e686d24bf92e64c38a3e2428b1a45fa0d21db828e93692891dbcade1de8e7e27146d34b5884e7558c1e07dab7e4b98b762da86d24ef93ea30d876e361924e4fd476f4b59d560e6884e3078ae21b493e661c93ea1db8b024ef8c361de80221e0804600f80323cda6ca03a82d64738abe45fa0d20bf897e95e476f4f993868f193f62bfb04d1b4d2d62139d564b986d24f0876e4f146d32609d564b5884e0e68c1e33981f6adf92e631c93922ad88fe2c3917a461a3224e7883a4d88b02850a50e4b98ae22ba877a1e08b762df804600f8c3625f88aa226819a08e936e4d182521298f361649bfa9b293a676a9bda17182d622f9dee1b490d525fccee15eaa5520ecae21de80221e0803e25f88394e7d2d62139d560e68c1e4b9939223f8ce62c3917a850a50e2b88782263804600f936e0bb9966a015393755935d31cc39a4b5884e7558c71493cd567bf4c734bf82de2b88c1e4b988fe473a9ee464815a43bad76350a11ab4f939d307c1f64b993fe50393ee1dbc90a8b3a6b90e6dd5607d884eadf92e61db9de64fe8c724ff924e4f298aa50593ee242a81a3c9917e834a10e85c8f5ab458e3a38b8cf24e893ce30f8c1e36893922d283aa417839aa0c9d594f3c77a7b489a290c936531ccb7e2d69d5607d884e7798e86adf8c726aa9402a8b93e531ccb7e2d69d564b981f64b5884e77993fa3a1ab7e1de890a83f93ce4fc8c369ae9ed27c09182268910e70fa4067ad80ce1de85ee1808c721a684864e560ff4b981f64b5884e7559de64fe890a33994132aea2ce2c353fb4f1940e4fe94124fa88fe9ae8e36476d1da45f5de74c381f64b9877a1e09de64ff93ca505890aa068f262ae917e8438f5ab458cee4e88adab5d889a066897d779c77a4a28ada4cb92fe2b291ce8c9917e389a0d285889c5755c1f6213ab7e4b5877a755930e4c79de6266a9d6a8e860e17f860a1dea88e7509e6a7a680722ed869a9fe8795779dde64c3931eadf8b7e2d68e86a2392eea8b932d779d30e4c78af6adf80220118ad63cd9c5a8209db20a99de67b7c77aa2392ee7c09c3e2689ed1779e88e4b19eb61a485f279e5db31de8e7ea8e5d57213930e2dd884e2da8d8607dab7e4b993d74cf8d56a239efd4e9c9028ab53537559b921309de5213c1f64d4884e1b253834c7932e2b2877a4cf932e3a3a70e83fabba4bb484f213897a9248b7e2d68e861de931e4cb92ee75d8e361bf9ec14d4d2d607d92e676c93524f093ca0b791ce45e9fba4e9a9564e053a74f093ca2afa1464f591ce46490eeb9e93a63b0a44e0b2870e4f39e033c9a8f576cd2e64b592fe76c88fe78052731de927249da3269038e26a03943d780ca3a2c6919243ba1964955df37749e2212f9eb976cc8fe76c8b7600f84ae1deaa0625a9d761bf9db655d5db32dd803e12b877a3d38f262aea81a45fa0d28438f5a33b9db225a9d764d186fe76dc48e7705db31de9b12056ab9975dc96a066ae3520cc10620c467738da71219da435704ce8e3ca8a3e9c55bfb2dd8b6a363af916f1c352b025bbb25e83527ef5bb72c183654b8c70eb8449bf3d5a10e26f483b227889a350819d201c77a1df8a5225bad051b2c77a008878200f8ad288c9f4a2588a4697f889a34c819d14fc70e82082cab8341f720192d64b981f607e8022))) (q (q (packedGroup 6 0x64f4643427a40a17c864214899bd190c4ba190905e4258276b85862a148a059427c27601884ba0ff99ae66c99b664485f266f8bb20e9905e425ae1618a995d0ecc39209d837a01884ba0ec9a0268685f26918bb20e9905e425ae1618a852664843b30e4837a01884ba0ec92a2190852641b909e40084ba04990ae8f1845a631821605d509f67f996242799194a8cc0a0fe842a42ba98a63743b36849a2e194996a64f852664b43930de839216b868a18483b214a8a0e28485264a8867a64852a365b85264a8993564cc992263a67d4a8c37a0e485ae1a286121d28a9a0cc9f42427c3321d28a8227d909e0918b220d9509f0cc8a8227d9ede0da43b31a285ae2838a1219f8522149a0590ded9aa0ec852a0dea3152a7c452a62437b0e085ae12e8126122837a0568a9e2a5898e2658526690862a90986066988156642992e64c805e09d8c0ab85909e4a883ae9f852a30fba98a02798c63f1843e4a85a6316b8a0e284868a19e8a9a698996a1d283327d05a63181a90e11583aa12e89f61a28a0e3c3957269d8ed269864bf0cc8365909c3821a28992263898a28289f61869a2e6478bda302a90e2e283fa11583aa1148cc668998e268a8216481942a36f9a1e55b94163f45a43648a42668b830664759236488306690642764d830664f99698c5c3b21a285ae2838a1219f852214999b2816d9b6644995f657993f1d2a0590ece316909838612e8992263852a125852692f993e67f9a1264682761818c0aa43830668583b2115862a2e29a0ab858cc62e590a668391ca36f8d0192fc5ea1139a2ea43991d909e316660998a194852a14999a20c1990d901c4166656317901a31617aa40b14899b1901c52265d63c7302a51a7ff63bf63785ea63863b301884260e5639726289a2559632b0568a821e18a9622a631714899ad312d10647191b62cf8c498abed0231262a708fab258a5c7e6045626b2ee8dee32761872fca18587ec6aa0fd6187264898e2eea679858ccc636360ff028820a03760ef01d898e2658132b275d132628996b3449fb27d89f96d8cada2295b537869b6a1329da16d0db4213384d612e9d116d0db426d484b66d85b4312f84d26d060db13384d666760630b68f1e89060232d38b5236241e700c803e0796003b649f157e9c2da9ff48df2be8a0a2378aad7d0c712af0871d7c2d3460da597b362a08681840e3015839665e80e17b7e2a62c85ed37d0871177bc04e08680dd779c2820a95dab1fa83716cbdb2ebb85d83b57924549dc59649d548352093ae15f9261520c57a15d926d45ac95a257948108ec13208e88dabe54cff2e48be633f916a3125d730d3a845481c05a4815d5f0e1adf9756db2a8ef437301c8371755c04ea5d5d272b2ad7173fc146bd05bb70c29bb571cc70a71c5cf73b0aed573cdb2ab685c2b1339c291e5cbb61e55cdb13aa02172aceaabda4b433318b4101bcbae01b5b2701f9b2561cc78261c42733d38271728ea220395c4fa8980e570fc502a215c332b6a0ed6fee9fa03957d35f480e56caea020395ae715d85625565adf7ff8b628135ad3039a3150f8edce0f85ac71aaa40926ccade26c5ac3244a5bd03dc01203d5aabb09ac2162ac19a7365873b5380e5598ca3a9f75417040a809503cadab2b54032b5a7a11e5c0721e553fb3e593f789aaf894fccddaa2da6b94fbe70287053eb9cf83f6030a0014e4c49ea1784a200993922d883f54f9c95a84f53d70b8af16b3d53cf0a39ca14f2c2dab1c53c743aa1a29c853c30ada0a14efc07698853a7123855a71a53a3181afa50dccbb69f183714e7cbaa7c247b313484d66ca444b2b687b110ddc3279644231088436112844210f9ac510dc4226b09d661119d81108c43610884121059ae5108c4366b4842277f4437103841e1069add102c4361029c4e103841e74944374e7a396109843675c539f73d9cf21109cfd102c3fe102a7690d0ea6e0d0539b2eaa9050d0c3424e5c2ea127539372b9c6614c9ce94e3c3aa32753872afa0d949cd27250053830ea9fa507dcb762d681f54d6cad22ab5357157af014d1cad64b9c35e2cb5277059822526ed12e48fa52920ce1a618389b907dea3620c81f5361c35a92f4c9b0b6831525fcad20d49f8525bcc8a90948071de8a4e2b6a18507dc77a1e089662b4889d039c1f64c7928a4b980e625f8a3e0b78abe361890a2c3917a7eea14249e880649d933d201c97e2af92e6039880628f8d862428b0e45fa10e83481f62da8b5a25b932e3c9ad1690d8e363d6939a33b86ee6c4815aacd8c9a4d18c3a7ad496f4b9897e361890a25b932d4d1d396903938d2facafe2fa527b3caa555361c8064c3497f4bf88064c38d861de92ee4a2a9d6a8e9db225f4d8720181f60088b7e0118b5a26682a63618f4e3a19f4aadf9edd361d32e20180e607d92e62dd8b6a49e8d867d2ab7e4f5527b2b58af6c14527338d93e520cc19a351480720c88064bf524f1de878249348074a28806a81927149de87e8af929a) (packedGroup 6 0x1b840a2628a0a0ec9fce5eb88422f499120ef916e30548436539a6a2689a4d0ecc58a17a86060de99ce17584e20dd806e102892a695994e69999f669a9a0e09d8e0a2e583b246a91b641d90963fbae16210862a66e91a2114992a75598f524ac37a67384e246547736e99555190da6a3b49a0d162c9f60dd860628385ea3c3837a67384e201b840a0568a962628a8233b84d616287863f488a61f9895a255881a696916a5f997fa5fb821663e98ee4518cfd162ccee0568a962a088a90ddc15a2a58a820dd991a22a43772f1837a673991213a837631783be00590b50ddc37a6739cda3d384ea3348bc60e28992263898a68e85d618190b600583be3208fd2655805e6949a7639099f901bc40a0de99ce2828a0e01b858a1048376190991213a8c16a6698fd190c58a0ff99a90ddc92a16284120ff840e102898a0dd993a190998266898ce667a8e26638ba6b8891c27f4a01266985f266143771628416104840e0dd840a0de99ce056a3be2ec994267f9a2a68b9a2617385fa32c8bee64699ee68c9a1e3828ba2268877245991064634bb313885eaa669a0924ac58a10384d624aa0da68a85ea683492b16184b216284120ff840e0fe837a673898a24a92a264e864266098ce64f85ca17c997e669a8e22ee8cd20568a962628a826638e422688f4e50faa3e351492ba22a3bd162d9c201bc3fa102837a673898a632805e43d98e201bae462ff858a836892a109842a2ec999aa38862a3c590f238f906e64b90026454f176839a4e17285f22ed99f681e9a6938fcbaa43c8daa32ca8f92ecd8c663e492b0feae46668864f14d990d162c38a264898e193406f63890f663283fa102837a67398e62ec84b2133a0da161858a6b799a2665990e110998263785f265f99a642782763828e3eb8590a242991064508f1601b998e2f3892938fc3fa642406f01b89a23108e3d24ac98a02087b61f9881a24a99912ecd0f663998e2632805e0fe98ea109842e68285ca17c99f22ec9a5e09d905e425ae16642c62aa6158eb63983fa665844266085f2a61a99e66258e343d98e22ff998610b9a25639d8e610b842a63b58e7633844666558e343d83fa0de99cea6283ea63886528108611638d98a10a98e543dd90a2a7837a673990a64483fa43d98e21389fce8ca98e943dd9460de99ce642991263283fa10f844643d84e217a9fce6859a0e68184d68e550f7017815a68a9a3267f9a26173ae4664699ee6479a1e0df827604880a21dc89a23ed90f6463594718185fa638843e67f58c714d98c5646ca962628a823f4881622959130e289922638cd22f48b89642cbfe642843e1119a0a17a9a25642cbfe64298ee110a3bd642c3fa0de99ce2d3807e0ef898e265838a02c804a05184e264783fa0de99ce2d3807e0ef84e2102853668b58cb102837a673838a263899665499126468bfe6528446632807e02c804a0519909646d91210299520fe8a9e6328446652ae46642c53664259130fe898a4a8993a133842e10a994a632ae46a38990a65181220808bb666b83a5193ccd28da440b655837a673a7d610246430ffa405102d96265784b219092a2102837a673815a19384f2644998264699b2683591365a997664499ba66cc12208090f266befaa41b596b3028d96009a1fa0fb464f12c8cde0e2899226399fe66199b21478c0a8618b8a64c9a262ec8bce1889a3241b9a1e1939106bfa83ea11698e1658c52e64d50af11390ad190d96217a8641658c37a673840a65899fd2e3c4b2a17440b102837a6738b8e658c4e2a174b8f10286430de99ce337838a264898e1908c0a2e283baa1746430de8642673440b1a2837a673838a1028626657815a147993230286439f5993614b99b1102c37a673995e102868a1878b8e2648996171a7d6337838a2a5898e2628a0a190847a6ab8bf2a388b8a31d9f7a23a898a69d995664d9a5265b8202268825650f4643657837a67384f2102868a1878b8e3378c0a19099622a68a0e3e98d8a36689363815963337838a26389923028b8a2a68a0e31d8fa63624b8f2e3992730283ee648c0263654b8f9f599362d1c52e670440b0de99ce657a7d613c84b24a8868a337838a17799222e3840a65899ce0e28cde648a7d68ec905e41b907642590022d1991704899ad2d1d916644992a649884236f8b452e3c37a673838a3379922177995e9f584f212c92a2264898e3028b8a3658b8e009811e0fb83f60fe862a65aa3b2417909666d9916642992a649827636f85ba2d1cb46a3f59b78ec906e40099af080817565ad2a264e990e667997e665820209d8dbe05d8ffa401909a47285ba2d18d01658d90e14b9975657c37aa1799cd64fc4ce6615923264898e9a4437b0de8522692864267058df17585ca6604bb3aa883a62ec9a5d4a8c0620179939427cb9e2e599a5284cb92340437b0de99f9190c992265ab190eccbe61108ed28074393194a9910ded95614a83920de83b216b8a0e284852619099fe6809962646867e)) (q (packedGroup 2 0xaf886e10ddc216060406f68e837a673806e13c919501bc40a01b83764a883b2138839641c91ca69c9a6e2eaae21138c37666a43b313383760de99ce83684b210299a2b6d864d0ddda3a0dd837a67384e218185ea16283b2465864269543b316289f60dd860628385ea3c3837a67384e2) (packedGroup 0 0xe5efe64de437b3c982de)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616028681),(2,5520509916798281223),(3,7316170302288301060),(20,9293627407995398),(27,28358763021),(37,32935873173),(45,4439367835568378503),(52,14591656755244),(56,2536303825785350),(57,105667),(58,3824198903642761244),(61,8175441434189959),(69,26887659657),(70,38141966868),(80,11084677324422),(82,14183496228486),(84,104107),(91,4829585862192536068),(97,3500891359399975558),(100,13215652442655),(117,14321487258247),(121,26213949583),(123,27690344591),(124,8742248285573317),(125,17349579474577),(139,9579857063206929),(142,16452050296461),(151,21319292572191),(156,11011925246495),(159,21247109770),(162,24602290323),(170,5992758082032681),(176,8883537140631764),(188,38125447180),(189,3418935574931468),(193,32125832847),(195,5153210478910249481),(196,4602590340760058056),(197,38394409998),(198,10071472575626766),(206,11016497343630),(207,25543392915),(208,13079830937759),(209,13078217174158),(210,13078081645710),(220,4957074903077),(221,4829585862192009732),(222,2255113477878731805),(228,13150294462095),(229,15487701702700),(230,34276210871),(231,34288803529),(232,20081801185813),(233,20079520532996),(239,15691170269828),(245,10351222039006729),(248,586227236880787430946968708),(249,24471752326),(250,30917873831),(251,30914203270),(252,2273100658525699920039),(253,30917873286),(257,22290909705),(264,15967658250281),(269,16793897839152),(270,1996037798770672472105),(274,29046941829),(295,45176458),(296,61429931),(297,31452124810),(298,32127669901),(299,61429386),(315,8742248823245992),(317,62215821),(318,22859012653),(335,34273574542),(341,10106657350368785),(366,21043474884114),(369,32528492178),(399,4296349080636442),(411,1206513735508808806535335),(412,13081444705446),(413,4406377427791901),(434,32405554832),(436,34013024963),(437,82338858),(438,15485005527084),(442,42176366106),(465,13285153861161),(469,6803665794973329),(475,16807639572),(476,8738254325314092),(483,22278551144964),(484,567718889554801260761604),(485,43508599333),(489,34017225417),(490,3898618669983928453),(492,5781250957926957),(493,15696547383940),(496,539329260566751084037130),(497,38141966860),(501,7083486392946823),(504,15833181032070),(513,65383107),(516,2273154701721233337481),(524,15147331848357),(525,15970888681608),(526,11704605628969),(531,34291943105),(536,27835835019),(552,31730010252),(555,21108167027204),(559,28641131037),(560,11759150178276422),(561,10104592410645006),(562,11759150178276366),(563,11759150178274318),(564,4602589857699687582),(567,8811239142405263),(568,32130567823),(569,16383207118022),(570,14321487285390),(571,16383207117966),(572,2198916836179791387780),(573,16383071587470),(591,30256766665),(603,17143544500853),(604,30256763537),(607,33479278225),(617,11970670340647492),(618,11969020535539732),(619,11979542804607061),(620,4565960999927097996),(621,8914863407519773),(622,14786179920862793),(623,1155123526658521348184),(624,16796599290004),(625,16797136160916),(627,13237654151786025),(632,55465229841),(636,7642263195390348310),(638,17209454072986),(644,12814822679302700),(646,8777910330937992),(668,8742042127143080),(670,295536007888346133676176406),(671,15212553781407),(676,17281662946454),(679,30913940105),(706,24204447889481),(707,24202299093072),(708,8602976795156),(709,47270115408),(710,47270113360),(712,30256771280),(713,34011437713),(714,30256771232),(715,30256767136),(716,16591649587345),(719,25028950543916),(720,17349448422060),(721,28363481615),(722,7011619336587609122),(739,62740013),(757,17418433177788),(762,17557481424577),(765,581386839519579392987704452),(771,8142874722520726),(772,32123213453),(775,22018724505665),(786,2999617366936407529512),(787,3418736002625584),(788,213845),(790,4367979984651125922),(796,55939605),(798,4602446367271775906),(806,38394411534),(809,17074703667368),(810,4476028846138249758),(813,3418735993697302),(815,7281835796474140194),(822,8425243860378778),(825,25953925303),(826,17211874989738),(833,4602589857700214946),(835,4367980190405057186),(839,34020379324),(851,8743630945821),(852,4476532892383764),(861,16592452820682),(865,17143555261073),(868,34154340046),(869,62740106),(884,456174833814424595567216205872),(892,17418436595920),(900,6627330807113874),(902,8988745981852851),(904,17212950832818),(918,33618242231),(919,4602590407456031394),(925,14389258306185),(950,13237654560997929),(951,4265292310277680),(952,10809313470236716),(954,1990149329748908232970808),(961,33484296376),(985,4565996803046603418),(986,2183901962205182025),(988,34021169340),(992,2165848316943552530),(994,51304526966),(995,51304526958),(996,51304524910),(997,26267917806702),(1000,34291182830),(1001,34291182782),(1002,34291178686),(1003,34290130110),(1004,17557085609150),(1005,7009925527627107332),(1006,7081983121665035268),(1007,7154040715702963204),(1008,7155734524663464994),(1009,7172055114212445188),(1010,16591648817310),(1011,7298155903778819076),(1012,28506688165),(1013,27983074596362),(1014,3482842190580051500),(1015,2039291714448416785),(1018,203529),(1019,207625),(1021,201485),(1024,207629),(1028,217873),(1029,221969),(1031,2183723078953745949),(1032,203541),(1033,204565),(1034,1984368422127414289),(1037,47411640852),(1039,219933),(1040,221981),(1041,13763259208326),(1045,219935),(1046,221983),(1048,201509),(1049,203557),(1053,199463),(1054,213805),(1055,211759),(1056,217903),(1057,221999),(1062,203571),(1066,211767),(1067,16449639108261),(1068,4265425313742362),(1069,31854777994),(1071,204601),(1072,211771),(1073,8744181717530),(1076,222011),(1077,7444245549811274778),(1083,222017),(1086,201541),(1087,11442632167835692),(1088,8742249091680424),(1089,207685),(1090,208709),(1091,215881),(1092,1118121352194846396996),(1093,7732335187937758230),(1094,27227160352266),(1095,27845635642890),(1096,7588219999861902358),(1097,211791),(1100,217935),(1101,4566491244654593186),(1104,207697),(1106,4087445892379668),(1107,4602484787643795656),(1108,219989),(1109,7444104811786046486),(1110,7516303143849202714),(1111,215929),(1112,2256063594709160986),(1116,15965241806889),(1117,13218598908457),(1122,30115183664),(1125,62216363),(1126,53303467),(1127,5642525049866978338),(1129,7335878509758284834),(1132,203625),(1134,34291966652),(1135,24472539303),(1138,208749),(1139,47276409373),(1142,47411685461),(1143,26130479638557),(1146,8460704588861608),(1147,16455825723560),(1148,24202299085329),(1150,8606205913656),(1151,8495816743920270),(1152,8457466570416177),(1153,7224816574473),(1154,11429486813737),(1155,17548070436506),(1156,8743639365687),(1158,8605529319965),(1159,10915890251715094),(1161,195441),(1164,49865233),(1165,15959188603433),(1171,16590033461900),(1180,4547524318470662752),(1181,4903897732230685198),(1182,26267917541967),(1196,34291966657),(1208,17555458440846),(1209,7931629972569232),(1233,8917135988440208),(1236,8315216172472365),(1237,8744182514221),(1238,8811584755963034),(1245,31186834083),(1246,30244141100),(1248,1192327954775174173512340),(1249,6676534802958),(1251,4331669437106182821),(1252,24472802976),(1253,23130357403),(1254,10281332988987913),(1255,10281332988987908),(1256,3898617360413706900),(1257,22858979881),(1263,11839114910345),(1264,6673179359764),(1265,22074144110609),(1266,9998689913027089),(1267,6853402571380930581),(1269,16789028369),(1273,33483512009),(1274,4439649310555860135),(1275,8605518282269),(1276,2039504472368259120),(1277,13483184274809358),(1278,1173570164624384598542),(1280,8918858413209773),(1283,14664413291148),(1284,4405824854204481),(1285,8494304110138001),(1286,8953967865821268),(1308,4476024991393022513),(1310,42979328529),(1312,16518897279025),(1313,59063953),(1315,4330505730185798208),(1392,4330717392616596032),(1432,47274312265),(1482,17480564687006),(1483,7259546739286543),(1485,16864778488455),(1486,8742243837465118),(1489,34288004767),(1499,4406372993364023),(1502,8880639217508879),(1524,61981379),(1525,8318657933969553),(1526,31734472388),(1527,33470904480),(1533,572450173025299424624154),(1544,3982511667166742),(1564,27968486544),(1565,17006110003857),(1566,17349582638764),(1570,4583130481444576852),(1578,16586672261265),(1588,23130362021),(1590,4204719950711295108),(1596,8918855584936613),(1606,8319551822711436),(1608,62740103),(1609,32122949799),(1612,8636626986706594),(1622,2900181515761556170778),(1625,114241),(1630,2347068377899075979404),(1638,31320526473),(1657,15691170269833),(1695,2887238926039522824),(1698,5639276526051854),(1702,17419644025017),(1703,5639138527158799),(1706,16520375771217),(1707,12598928297096),(1709,2183160605197215756),(1712,6026880575145262609),(1713,4437992409335933576),(1716,603209015174944097327197318),(1721,25814917649),(1730,8172134151246353),(1731,8389849818127433),(1732,38150617612),(1735,3752000702277491721),(1736,13491068016645),(1737,26887408265),(1738,66446019),(1739,11704364767277),(1744,8315216172442157),(1746,16243072505901),(1747,9432437528205828),(1748,8316453928329261),(1752,16246439515276),(1761,8175715634696237),(1766,63292117),(1767,15969267257865),(1768,26267917802519),(1773,25812058655),(1774,16591648800401),(1775,32408969389),(1777,30254907025),(1779,17549418905233),(1783,34022482625),(1790,34288797329),(1793,12426411586630673),(1796,8743639365712),(1800,66447031),(1802,10281065629633037),(1804,65391317),(1805,8316591343426061),(1807,31853726349),(1808,8742454443479208),(1810,15967657738281),(1811,17487018428049),(1813,56000795674),(1814,17209723291294),(1819,34022458016),(1820,17549412613774),(1821,17557471449255),(1823,8322587316767),(1824,8989155071185063),(1826,34022458029),(1827,4312491818902959254),(1831,25543344657),(1832,34154317454),(1833,8314513383508493),(1834,17556950864097),(1836,27686674053),(1837,17419637202586),(1845,13490522991125),(1846,17349582608037),(1847,8743777786945),(1852,17557489050274),(1853,34273581227),(1855,6731987746365065),(1857,3068225480511735821),(1858,12942121703469),(1859,3428728344693463594),(1860,55388813),(1862,30914203275),(1865,26130479634461),(1868,10633246907847182),(1873,13288139997343),(1877,18147314506249),(1878,17557488263842),(1879,8460700948963471),(1880,17144220058281),(1884,4600510672747176580),(1885,32397941393),(1888,51438207576),(1895,8178604275978278),(1898,3699934619521061),(1900,34016176835),(1901,14318928699437),(1913,28501158532),(1915,4758656093816885766),(1916,31724753965),(1920,3260288568669595009565),(1931,22343102517285),(1949,108281361),(1951,16929735394966),(1972,33202208414),(1973,43514104329),(1974,4295746327935242320),(1986,8915965601725584),(1987,8918855859116683),(1988,4477013926624797),(1989,92324437),(1990,4566173758381447842),(1991,38400704029),(1992,8918308121838754),(1993,16797136136325),(1994,25543124622),(1995,4512023977606600875),(1996,42176373789),(1997,196383),(1998,8743639346719),(1999,17076600334),(2001,13078995165225),(2002,115401),(2003,15489718391438),(2004,54366862),(2005,30253355662),(2006,16383070510219),(2007,24274784540764),(2008,181021),(2009,1792762621681473227908),(2010,27690279439),(2011,4602448570858699938),(2012,22071995285018),(2013,33733826186),(2014,16524812852395),(2015,4439755275991616150),(2016,30253354126),(2017,33479309472),(2018,16935246204054),(2019,15491462938257),(2020,50617151536),(2021,2183901134207610928),(2022,6678160376368),(2023,17486887361703),(2024,62215823),(2025,4473216580110),(2026,4511425704489727115),(2027,8744158902804),(2028,12529525097017),(2029,8742249091680456),(2030,211743),(2031,30254932128),(2032,32123213450),(2033,8989227152670865),(2034,25096042334724),(2035,26486067365),(2036,203589),(2037,166669),(2038,187149),(2039,16247379007627),(2040,51304522295),(2041,8668436978553479),(2042,17487022119654),(2043,8354875116201114),(2044,539384764021271089928226),(2045,1197059743847644161737890),(2046,529828537933653616107524),(2047,30914203279),(2048,8740414963217),(2049,17280321822860),(2050,8812409389681306),(2051,9749096876479492),(2053,6633563740597932561),(2054,4241209726855632538),(2056,34154340069),(2057,34291968241),(2058,17487425036006),(2059,34022746300),(2060,31320526479),(2061,8882986581084332),(2062,16933634019990),(2063,3982991493978655),(2065,23380216818244),(2066,7085755747341444),(2067,31452124815),(2068,8777846443307177),(2069,32808217236),(2071,17487022118121),(2072,4477020364618257),(2073,6838365632402564),(2074,581386830296207356271087766),(2075,4511425704497862283),(2076,17487022118055),(2077,17144231334584),(2079,11842739051140),(2080,34291150495),(2081,17487022116011),(2082,55939732),(2083,13078217174155),(2084,17144231340728),(2085,33484810936),(2086,34290903736),(2087,22295106057),(2088,6669957606420),(2089,6329581976084),(2090,25546527789),(2091,26130479638620),(2092,34291970750),(2093,196417),(2094,15973171958408),(2095,8738860575),(2096,4474296614429),(2097,9579574526485006),(2098,33484271767),(2099,17557482746016),(2100,213789),(2101,17143955554999),(2103,4602449191089046690),(2104,8606340933729),(2105,34291176167),(2106,34022474400),(2107,14521590422153),(2108,8744181186077),(2109,100204087),(2110,8744182540317),(2111,4758337853920645636),(2112,99926613),(2113,16807674453),(2114,74989078),(2115,213885),(2116,24274784544860),(2117,8177645703238280),(2118,83944001),(2119,8744181217335),(2120,30255693457),(2121,6633563740602405424),(2122,8743765176375),(2123,8743779074616),(2124,51304526903),(2125,8742162967071),(2126,34022744764),(2127,17143558152393),(2128,211839),(2129,17077420636),(2130,17144230548152),(2131,8318657262592652),(2132,92570168),(2133,13041435192),(2134,11016496292491),(2135,17071126559),(2136,16524814699726),(2137,181023),(2138,4602202831495201954),(2139,4602590410152707234),(2140,51035564124),(2141,16807674456),(2142,38394410006),(2143,47408513592),(2144,8777776389260450),(2145,16455825729186),(2146,13484220848849473),(2147,17062715423),(2148,4473216578582),(2149,83919377),(2150,17557487731388),(2151,6486454134968454),(2152,220001),(2153,16797136956100),(2154,4602484304986602658),(2155,34007773344),(2156,4439367835577029255),(2157,8882986311865004),(2158,38269120560),(2159,14504567639425601),(2160,75001375),(2161,15146119406220),(2162,64072393),(2163,16797136956052),(2164,32805857940),(2165,14252096437905),(2166,34289608370),(2167,8989294401258658),(2168,17552642490527),(2169,595841901650061528242659465),(2170,41976337),(2171,17062719543),(2172,8744167829559),(2173,28672831051868),(2175,8744165195290),(2176,8777913827689634),(2177,215863),(2178,17418834507931),(2179,8989434378271809),(2180,6892780824683905562),(2181,8740414980637),(2182,12956591496142865),(2183,8742557203994),(2184,47412183578),(2185,55465276471),(2186,32805857813),(2187,4566174034208326818),(2188,63292120),(2189,3885295692415298998792),(2190,59091616),(2191,27835842193),(2192,4476814206186513),(2193,13237654829437496),(2194,8882973800694321),(2195,8328092872221),(2196,16591650635409),(2197,10312048441301508),(2198,312082629362987473308676),(2199,34022730428),(2200,34291969214),(2201,17418427114124),(2202,8354738748100776),(2203,32405567689),(2204,4475093413555743),(2205,4263983548748317),(2206,8989020060222626),(2207,26298118109793),(2208,213819),(2209,17078481493),(2210,15968451748425),(2211,2183830766005553208),(2212,11704364720685),(2213,22586397257),(2214,42966741009),(2215,100434480),(2216,8743643546129),(2217,11566518702724),(2218,17077404216),(2219,5858627394517110824),(2220,8606197234196),(2221,2623840927136948959770),(2222,28686276688413),(2223,34291942071),(2224,195357),(2225,28324780061708),(2226,8744181744216),(2227,92594753),(2228,17209452240538),(2229,17419644021436),(2230,7507624615810182),(2231,566865395950370963338105990),(2232,22024252637249),(2233,8743641198648),(2234,195393),(2235,8732292113),(2236,34274897567),(2237,196399),(2238,6412299359501852),(2239,8742554582557),(2240,2356363878522562372770),(2241,42981425705),(2242,34022742204),(2243,6696460177399849),(2244,34022746348),(2246,17143962128088),(2247,34022746353),(2248,217969),(2249,16808994913),(2251,21314997874214),(2252,38150093332),(2253,164663),(2254,2356454056204054389922),(2255,196465),(2256,4476745505873961),(2257,13483394602147888),(2258,11839114384521),(2259,17419512426689),(2260,59093200),(2261,17419647432892),(2262,146193),(2263,38400704026),(2264,10002063475094548),(2265,4566420531510606008),(2267,5532744849849584644),(2268,8918858818746523),(2269,17556950855864),(2270,22005416226345),(2271,34022468244),(2272,34022468117),(2273,5912387943879447048),(2274,15959188594729),(2275,164637),(2276,15489984184990),(2278,8494925140295838),(2279,17077420573),(2280,3500503231660102790),(2281,100204150),(2282,51304524913),(2283,17419645340380),(2285,1173364702221172109036182),(2286,27835048590),(2288,6836922121784452),(2289,32126619279),(2290,4476812074696221),(2291,17071095325),(2292,34022469815),(2293,65397473),(2294,100204145),(2295,108330609),(2296,92601969),(2297,92601911),(2298,4265087366884905),(2299,8743639351837),(2300,42966740521),(2301,47402990100),(2302,8918925657080994),(2303,34020377289),(2304,8743630958640),(2307,16808985173),(2308,17418433150609),(2309,47270115416),(2310,3501489495608205956),(2311,4602449119003898018),(2312,8460291861991589),(2314,1197059743353133564260514),(2315,8744165195293),(2316,38150617620),(2317,51035564061),(2318,59085472),(2319,16247378974221),(2320,161567),(2321,8670227180917398),(2322,8742729321386152),(2323,34291936927),(2324,2356526148985556403362),(2325,8777846453809353),(2326,16247379041932),(2327,406647541900328432476769784390),(2328,4169151857939541654),(2329,4602449116050059426),(2330,8777846453801656),(2331,1197059743811014392115362),(2332,16524806543015),(2333,16591650652817),(2334,33320479),(2335,17077386774),(2336,8670640299928734),(2337,34291969262),(2338,17557488263887),(2339,8918513877615778),(2340,59091664),(2341,469962029316103769843634822),(2342,30256767177),(2343,34291155639),(2344,38553840753),(2345,276136600307031751799606276),(2346,2217922837779799710874),(2347,32125832838),(2348,23932512403),(2349,66431689),(2350,28391902035473),(2351,15418982744719),(2352,11759356336706062),(2353,14538715573293582),(2354,31998451398),(2355,51304528502),(2356,51304528505),(2357,6836922120737924),(2359,1044226431070402024518),(2360,4476809789606926),(2361,4263978980355086),(2362,33479309520),(2363,8743768833558),(2364,8883330312688812),(2365,11757019067589134),(2366,8744182530648),(2367,14252096430734),(2368,31729981509),(2369,51304524879),(2370,51304526969),(2371,100204153),(2372,3398171374231100891184),(2373,3470171786991608564245),(2375,32123213455),(2376,4548371017212733640),(2377,13763931607686),(2379,1035021108688099235880),(2380,63292105),(2381,14539887831195150),(2382,33618519735),(2383,8530454180103330),(2384,11839786261130),(2385,34016178384),(2386,2180830838716247937165),(2387,16243074091053),(2388,31729980037),(2390,4265289220898330),(2391,26267918593134),(2392,171807),(2393,33484810921),(2394,195359),(2395,13763260256900),(2396,13078081645583),(2397,17557083483807),(2399,8389854532038313),(2400,17280321816716),(2401,17548210693279),(2402,4439684908055109270),(2403,33484300969),(2404,34284602015),(2405,16524813914830),(2406,8918858814552237),(2407,17143962103977),(2408,17556950860472),(2409,65389216),(2410,137993),(2411,4186389995727167620),(2413,34022474423),(2414,14538715573272081),(2416,12955628752379983),(2417,7442766772962079761),(2419,4494115958587740834),(2420,51304528439),(2421,2356471858051344581279),(2422,38156958237),(2423,34291184366),(2424,34291970798),(2426,11841933744778),(2427,17556947710136),(2428,3811454250301361529882),(2429,47411640844),(2430,25275996205),(2431,3970641079784511620),(2432,38406995473),(2433,16864778488452),(2434,16247379015308),(2435,34020380817),(2436,8740416823351),(2437,19529358653972),(2438,2337917169014756443298),(2439,16383207118025),(2440,11839114910340),(2441,57610650204),(2442,38277527640),(2443,195387),(2444,8605527991322),(2445,38394410001),(2446,4602590340760041640),(2447,14539747976844319),(2448,2255888634920604703),(2449,2272956331818542517910),(2450,38394411542),(2451,1206513730503194565161998),(2452,4602202692574348450),(2453,38400704017),(2454,12651910679049),(2455,17075323477),(2456,10068163423644689),(2457,30107050015),(2458,8777842685210793),(2459,18498979924484),(2460,8072092585397417),(2461,161565),(2464,74989070),(2465,3418942158421533),(2466,6678160371231),(2467,13041430047),(2469,4602448016538431650),(2470,14700281365019156),(2471,34291964117),(2472,4602447398063926946),(2473,8744176234551),(2474,17143958958249),(2475,4476538931920413),(2476,6677212184090),(2477,34288803526),(2478,47270111824),(2479,15146255194181),(2480,2027928114927871742487115),(2481,13288409755305),(2483,34288803470),(2484,4475092870118941),(2485,31452124813),(2486,17076600337),(2488,17143550808771),(2489,17077386769),(2490,34018282172),(2491,34022478008),(2492,24282448084012),(2493,7778331802129),(2494,1097668018799954570585226),(2495,3500820990655270020),(2496,38553315357),(2497,4476745501666857),(2498,33484296385),(2499,8744182524445),(2502,17143548969655),(2503,2356526324901371017378),(2504,24204447889425),(2505,30256763552),(2506,63292064),(2507,16930540704391),(2508,31452124805),(2509,34139075191),(2510,2183901135422660664),(2511,58556086),(2512,30117245525),(2513,8213862748890262),(2514,30120407641),(2515,17063668117015),(2516,43117245025),(2517,33333771895),(2518,8918232810738852),(2519,12528190827145),(2520,8918232810735756),(2521,8744182530615),(2523,16588423123601),(2524,12942524358284),(2525,6626503751177261),(2526,17556546639550),(2527,49894445),(2528,16798740181561),(2530,59064465),(2531,15964425216585),(2532,8178263236629137),(2533,17557085586079),(2534,28506649177),(2535,26284987033655),(2537,8743639346717),(2538,16249252828836),(2539,16249252829860),(2540,49306129),(2541,8811378326978195),(2543,17419639814317),(2544,34022717613),(2546,7893822558208569),(2547,55446355485),(2548,17411846996012),(2549,62740111),(2550,17280321822916),(2553,14175577119366),(2554,3500750621911618697),(2555,4602061611485199522),(2556,4006951485185012874),(2557,2337772631475696007330),(2559,4473216578574),(2560,1922197203003926977668),(2564,7931631046589113),(2565,34007765664),(2566,24206058496073),(2567,14961138230927408),(2568,34020380873),(2569,16590035047057),(2570,16524812864206),(2571,8918438432297620),(2573,16593130200719),(2574,32916173409),(2575,21512130577),(2576,3735817413582200452),(2578,3873585512592398),(2579,2347068377903651726490),(2580,49370157),(2581,8740416827447),(2582,47276409436),(2583,62740651),(2584,44646445),(2585,4566420321582280866),(2586,16239844940324),(2587,17074032578728),(2588,7331290704551981),(2589,4566385071184509096),(2590,59093199),(2591,34291942047),(2592,25953925289),(2596,12941300879911),(2597,55650951),(2598,55650955),(2599,8601642184305828),(2600,13766483585673),(2601,34017217212),(2602,23128252557),(2603,8742248285587529),(2604,2183725627356782640),(2605,189281),(2606,8246085593143434),(2607,7754469542797961),(2608,8458019400897052),(2609,28342679304733),(2610,2292129228189382729),(2611,6677617471517),(2613,16796191068224),(2614,24202299088457),(2615,17144229513944),(2616,31328406153),(2617,34022468292),(2618,51304526927),(2619,4406025364192797),(2620,55463928861),(2622,10316732260993068),(2623,3948154334497293),(2624,14321487269511),(2626,7507834273096868),(2627,32122162831),(2628,34154060913),(2629,55465276526),(2630,2301059674753244688546),(2631,17486886589134),(2632,4367838971611929250),(2633,32140284639),(2634,6489131755068493864),(2635,6489096157701104168),(2636,63037151),(2637,3322435247282680254473),(2638,32122162822),(2639,32122162825),(2640,16241060550699),(2641,16241059190285),(2642,8744176205341),(2643,2347174807462878985366),(2644,114349),(2645,38406995482),(2647,4475090856853021),(2648,17078469151),(2649,2217922907042444822664),(2650,27287548348941),(2651,8668436978543763),(2652,9291425161941508),(2654,8495820089664137),(2655,31316856454),(2656,31316856457),(2657,24471752329),(2659,12814822948522028),(2660,24471752335),(2661,32125833383),(2662,31317904009),(2664,16036109831814),(2665,31320527015),(2666,15691170269837),(2667,16034767653517),(2668,45176461),(2669,27690344069),(2670,6063482661833860),(2672,38553840719),(2673,6677212184093),(2674,38400704014),(2675,6633704478086289937),(2676,4530145099213014178),(2677,30254925972),(2678,8597930794113705),(2679,8988670950205074),(2680,15968868061832),(2681,8668436978551967),(2682,8493819166528644),(2683,3418735993173004),(2684,34019047579),(2685,34021171885),(2690,17418425292941),(2691,17411979958944),(2692,8777495992421512),(2693,55465270303),(2694,108330527),(2695,109116959),(2698,25952344736),(2700,8742247204226705),(2702,32808217284),(2704,34022480060),(2705,2328765677407750408340),(2706,11759152459977801),(2707,55440062998),(2708,12427863171047472),(2709,2039434103625912880),(2710,51437392922),(2711,28398219206161),(2712,8323795271197),(2713,5664836967833072666),(2714,34022474448),(2715,45176463),(2716,34022480065),(2717,17072550621780),(2718,25953917609),(2719,13766475702889),(2720,30253334161),(2721,15491464532640),(2722,22005416226861),(2723,4602519490029769378),(2724,8736751118),(2725,14183093575305),(2726,12943195449461),(2727,55478907930),(2729,21244223109),(2730,8605527999024),(2731,17055249),(2732,11301963532640304),(2733,26198391443512),(2734,17487022085799),(2735,4566455164511287461),(2736,42176371226),(2737,25281250964),(2738,8178604548117156),(2739,16383071587343),(2740,8985303022923424),(2741,2143431995503665291396),(2742,17549419966647),(2743,8671741968487078),(2744,34002522769),(2745,49306153),(2746,44589101),(2747,8918926451890852),(2748,17557485631676),(2749,25954187449),(2750,12943996545587),(2751,8883537143519956),(2752,8495816744968846),(2753,12942525929581),(2754,19069673998),(2755,16317309627028),(2756,34288008375),(2757,16248581741220),(2759,17350658479828),(2760,55464715293),(2761,11564237001348),(2762,17488635882218),(2763,14937676148402),(2764,62215818),(2765,16243074880140),(2766,4476745499578897),(2767,2291818250792744601736),(2768,8177084245778505),(2769,25278367372),(2770,55465271863),(2771,11415094316069),(2772,7825802244214951),(2773,10877042236038),(2774,2183725488440119856),(2775,66411168),(2776,8742248280051849),(2777,4006810749847031846),(2778,8989227832695505),(2779,25953391264),(2780,10877042234505),(2781,6486454134972040),(2782,1173364702432691474763926),(2784,8425038900449928),(2785,7297070828166278),(2786,8988604112642702),(2787,26130208047661),(2788,17557486942381),(2789,14538715437763598),(2790,16593120731788),(2791,13378667734677589),(2792,8323795271194),(2793,12955628209217072),(2794,8742248823246024),(2795,13237654554444343),(2796,12943191239225),(2797,8495820638884521),(2799,15489718362759),(2800,34291178679),(2801,2356472141043391890594),(2802,4602446780528427682),(2803,42966741037),(2804,15489718126728),(2805,532949358552704091370582033),(2806,99905055),(2807,17077658655),(2809,8989227819822238),(2810,8989433978252446),(2811,8330240348703),(2812,8493271028680840),(2813,3419215021227546),(2814,11067562993663514),(2815,17417748436108),(2816,42191352858),(2817,34141716638),(2819,8732293649),(2820,22053720105),(2821,26194476282892),(2822,11759151923371590),(2823,17341768285719),(2825,14183093559889),(2826,47277458008),(2827,2338025326599459669154),(2828,32809272021),(2829,30255718048),(2830,8602976813616),(2831,3981271616992273),(2832,8495682650710669),(2833,12726145417757),(2834,16245765266065),(2835,6633282058657239600),(2836,472188065874116731154183005215),(2837,47277470305),(2838,32250036785),(2839,7775921126938),(2840,22071307678732),(2841,34288812751),(2842,8455809222861340),(2843,11773486375055),(2844,9998689912501265),(2845,14587878474271),(2846,22157479964),(2847,42966735377),(2848,51035566677),(2849,16247378748044),(2850,3241435448226828),(2851,113566273),(2852,8605533517889),(2853,13760165368348),(2854,8606197252663),(2856,38552491034),(2857,1952518043721520208978975),(2858,25953398432),(2860,8882986310260899),(2861,8605125335578),(2862,51169784417),(2863,8743644352600),(2864,8605125335583),(2865,32257376817),(2866,55939769),(2867,7447097408366879770),(2868,28493292685),(2869,8988604112669841),(2870,42979328557),(2871,34016176788),(2872,16930540701334),(2874,11429486858281),(2875,34288009911),(2876,62496457),(2877,74989073),(2878,6777820217000372809),(2880,185157),(2882,14175547695119),(2883,16593127054988),(2884,13378667732556317),(2885,26130208045101),(2886,1178142571488059790021282),(2887,31998451342),(2888,31998157454),(2889,26130479638625),(2890,24204447887377),(2891,2217868583337911722124),(2892,6633563740605292617),(2893,595927079599154979709465750),(2894,8494579928619660),(2895,83919405),(2896,11703017871499),(2897,61429391),(2898,33470905532),(2900,17486745238600),(2901,33484286612),(2902,15902170780814),(2904,17482429031023),(2905,8986608945655892),(2906,21998971146769),(2907,26146317859420),(2908,26130479634524),(2909,31733155468),(2910,1178105532475147027563656),(2911,16247377434705),(2912,17142348886200),(2913,8776811894903492),(2915,17419503764151),(2917,34022468297),(2918,32408981701),(2919,47277458000),(2921,8989434380905630),(2922,8668436978558087),(2923,47270113309),(2924,8606200393247),(2925,31854777999),(2926,4473216580118),(2927,4474160561693),(2928,8744167829040),(2929,17137103098528),(2930,4476193599430711),(2931,25549696675),(2932,13696692466830),(2933,17557083487415),(2934,13288408694417),(2935,17077404208),(2936,34022480045),(2937,65886379),(2938,9293627406424585),(2939,31193096815),(2940,16798722585136),(2941,16386940523057),(2943,13494286078537),(2944,8736751126),(2945,11016496293518),(2946,8741766838717096),(2949,21043877537298),(2950,18977863248388),(2951,12814753958240812),(2952,12814753958224428),(2953,22586398345),(2954,16317833628297),(2955,13766481745545),(2956,8741766837915785),(2958,44897325),(2959,6056750865801289743),(2960,16040144767620),(2961,31316856463),(2962,34290916542),(2963,33482459832),(2964,4367980190951376034),(2965,28673100273756),(2966,8742154559519),(2967,84213303),(2968,612894588597052188140859554),(2969,55465271839),(2971,4602449121966916770),(2972,30922330279),(2973,33350209),(2974,42981425719),(2975,2300987368114045144226),(2976,28397531315738),(2977,6851956644852283925),(2978,34291954287),(2979,8987433863298704),(2980,17078481505),(2981,34022482605),(2982,51304528497),(2983,25953595440),(2984,42177160221),(2985,42177157658),(2986,42176371229),(2987,17411981537453),(2988,17419506909855),(2989,33317919),(2990,11567055835782),(2991,55464712730),(2992,56001583642),(2993,28672828684333),(2994,8918787538125474),(2995,16593399694031),(2996,8774197058561174),(2998,8742248277701257),(2999,4477013928721949),(3001,11437948347356164),(3002,14587886086193),(3003,27691655311),(3004,8743779861047),(3005,34022482601),(3006,34016176833),(3007,10633456285666318),(3008,8744182514224),(3009,17487022105231),(3010,24227667556383),(3011,8777841881485974),(3012,4494045520730370728),(3013,38553279002),(3014,1135521116681964424876182),(3015,51437394461),(3016,17076607517),(3017,2292234641030263820),(3018,4477017546045964),(3019,19602128552540),(3020,19602129348637),(3021,4566454200288515226),(3022,2254473559152351843462),(3023,7444245549811274781),(3025,8989158834270377),(3026,15489718388876),(3027,65383060),(3028,17556950855873),(3029,34290903745),(3031,8597654437439539),(3032,13288140258961),(3033,30254924433),(3035,7894514731905567),(3036,7931629033046686),(3037,8744182524472),(3038,28942859791910),(3039,171823),(3040,8743639359563),(3041,100204142),(3042,11759150042456590),(3043,595841864647958121852769412),(3044,17555458441375),(3046,33472999081),(3047,6676538472977),(3048,22089206921757),(3050,14252696503849988),(3051,6674525994525),(3052,38394411537),(3053,74768961),(3054,34021172924),(3055,22859028525),(3056,2301077830372430021794),(3057,17143556845752),(3058,61165193),(3059,11839114382980),(3060,7048713532150404),(3061,11565176787588),(3062,4493411031109430934),(3063,8601029356923560),(3064,14181890072719),(3067,8743776977456),(3068,15485009694764),(3069,21650546753),(3070,33479305876),(3072,30254924447),(3073,16247379036315),(3074,17074520624),(3075,4582918413139369536),(3076,17143552896681),(3077,17143555255977),(3079,17487013403696),(3080,17075307056),(3081,17077404177),(3082,17077428801),(3083,59081361),(3084,51413529617),(3085,17140191948447),(3086,17419498503825),(3087,13287603126431),(3088,13287603125905),(3090,16243745968780),(3093,8776193013542550),(3094,33479305923),(3096,17557489020575),(3097,17137354713116),(3098,8918789693735070)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38974,get4 s38974 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38974 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x4829bc26d99b46347874ea699bb16f0db666d19b5669a845e11c826e1d39bb378a9ba77669b931489dd96d9db466d59d0a347872a1da80d24ad8ade394843254a9b6608f999a14edb9276b9be214e9d796e4dbfe6e2c52677444336e28432666840278183fe7614403100ab4d6e2dd3674a843e1039aba6669d016d5db461ca9b561daaa0a092a8520348ade3949b6654a9aeb10c9d3674a843e6ae443310c9aea1099ae110cc4329965b679ba8c5e11d838688ba7f56d8ddc212d9e11482d20a666ac116d5cd2a6d548e71df878223980e56d5da6a6d18d1e3dca54e37f86be1ca952a39f80d2a65920969adb4637b9b56094824e1da846a6d8a54e69a5b636d58252adb446b11aa9ad6d5cdee3dc89766d19a766d8876a17e8f721daa6ea1af9b5654a8bfe4825b6337b9b4669d8f721ca8e7e0345b476d1896a34a919a37f8c128995b5f1b0a6ed6d6e7320ef44ab37fa51e12a82656d5c6be3bd8ca16d4db429235b476d186f634b8f7217e98a96d1cd1e1bd876a0d3875a34b8f720e287266fea16e6d18bda6d4a27a9218d729235b531bd8d2e3dc8bda35a8dfe37da4860ea89769125b471bd8d2e9d8a7aa0948d6a37f5adf465ade63de4d1f34a86f26b78d1d6d0cdfe2fc8e056ccc252b108bf237f5adf39f8f71394cade3ce8e523dd5a631df9a620395a736d2a9b29534d6f84e896a9838d2a6b74d1f6cc9a721bc872a1a98d1e7089b3a34a8d6d6cec01e01082a6ab15b3334aa2be1bca13a25aa60e3cfa91e37f4d6f2548e0637f8bf235b8b8a00f877e1e084ae69882361459a760345adfa748dfd675c2629f58dfd672c4ba6e3590767599ca12e990569ddb5269d9ade12e9b896b7ddca69dc4d612f9b5d69cc6a686b5a6f262af3569aec1254a520b4829cad699c07e0965a6325488e9680c48e76959f767d9a01697eb2e8745a5b13e9c851ece9b269687b271484ce6ce5a5b7119ca66cc5a530d09a51695c1daac05a531239c79136db421365a4f0b79a41692c49ea9b9a470538339690ce8e68ccf2a123aa5a8e95a2f246af9d689cade2715a1f3aca0ca1a05a1b12d84ce6d95a0f6839d294d4ccc6378a05d136d35268684da7415a1b6d184c66d65a036809d21685d41e1589e29684c036006819d683ddae1309b75682de521369b75681ea1a40c5a0378984c676959ff6d59d2a12e9d1567ec2e2b28a1c167dd9f675384b677559f712f9d0d67cc48a71559ef023ae41670c2220829b1d66fe86a13484ce6e442c32d382c166ecbf2bc459b70a3aaf9668c67230299a166ccec20b28682be4a90e0d159af0779f5966acb6680a59a72b8a599668c3ea0fb8ec2b6a599f3caa241665c2de98c59932b68a4e869598b06ca4e15ebcba27fc427709d94f959be2ce7c5427709d954132de282ba8427754b8276b6c82e20ad966e828a1c29ac828e4129fba5eba10e45e8cb55ebedb25eb4cb72aea4369058e2628aa1d109dd52e5328f4e32d82754fbce264fb4cb7664998a54a95423c982da2b282b6870a0a2412828e834a282314a10e6c4aea205685ae1b086ee826861a54f8e2632d8f5e81188fa33ba501664c2da87f9551662c2dabc5a1c109dd52e66286fe12c94ca09d9541663df1e7ee90da846427754c82b6828a1c2412a282ba882768349b120178f260b686e27eea10e2b2a1be9aca1723d6829a2e88cba40bcd02472902d662d4ca66297a6661df1e412a282ba885ae8438aca829828e661a0c1662c2da2b282b63c9a1c2828904a0a3a28284386de16b953282f9987aeca171660cd3275d819a25a98aa1458fd20549b6165fcdfe3818d72b8c57d721497d565dc35283a4f233c8a5f23d6596b295a879658c73a43690ea657e142868a27d655c576bc05953437a195653ec621cb594b86eac71651c6927e55943779861564fd90e7ec868e565593b2968eaa915592f2838cda880591302a88da090991164acda2a63591f2e980661e35917368a52d644c14607a590f54c9fb2552590b8528a5a17c8f0163fd4ea35794dd63ec4c266158f72b888a563bc6c63c458eb29387b5639cada8b458e32b8889d637c456a4358cf3a0a1cd632ea769d28a2e58358c772b874a78857e70b78acab05a4354facf423d1a16a9fb53c798880129f952a301c9ff946ade226ff91a314b9d95463c48e6f0463f0f1863d45bcd3245ac19a22951670f786812efca4e2ef51471df80e66fe81e635e88f52efcbbe39a8f0143ddf5e2c350f32fd8c9d2fbc6b62fba0d52efcbc22efa1a5434c9169a1509f7eea681425cabe47c505f2af8fcf4f1a1953c5dd9224ac3c6762a3f271890da0cc90c224a9bb122bc27601788aeb854e430d99cc938fcc0e4fa4cff0cb8711320ceaa295a5a22fbcbbe3c44bb390ca676ba84b970c19d9524ac5421b8484375a8546787464f1429d0a55d46434349191162d0c243644f324c8852952a459138cf2a1cda12e98990e9102d56638d9571069c122400817605f81a60a48fcd0eccbaa7f28d01) (packedGroup 6 0x46805e803ae1986ed19243bad3d86bca8a2a8889d85bcec280991ba33a85f279f53870b78abe7dc873a84f82fe08782024e1613f40ca0d27ee917ebc2613b1be91b95dfe1427eeacf65df612f2158d99804c56272b5f333f485117b4ce9e68c5d3f1bd9cc9696c96a34c9d76a388e0566dc48e69657a3a99861d417efaa4284f57843a0d23c9a4323d599b60b797a21b94c7b0b7ac71274ec02186440b102905e2748c7a748c62a0b78abe56a95fa84690da43790ea7dc90c2834a10e868951222b91ce1c3ad6531ed5aa57eae7658149d3102905e2748c7a8af862a58098ae57f5a2fb15997fac8917962bd1ce606d17a45f97eb430a0d25ece10e22b4c7b3b087063e98f1a1adadce2af92ee57ea6a231e8a065718b0a45e90c25ec49d32af8b0657e96063caa3da274923a49182ca1c0a28286897b2632a4155eceed216b9f31417c40a41797ea5ec58171c393ea8204ee32e88f260b7aea6ba886e2b8584963b857eb3b0905e18a8abe2c192ea5fa98ca905917a45f90c2834a10e756981322b96015fad5aa4ba82de73c960254f95664ac943e0dbac0e734870e54457b35e08eb21ab97b14e5c6ae3ac8ae26ca93955ecc2de2af95aa581a2229058a3a85295c5417d05e5e087061a9a12e73d87069df95655e1c5aeba8577f5e1a50e5df57832af960685195fd417c6b6417a71a1ad95c65818f2a8f395120b28702b76aed250f85ae425a8f245e53978f49c223998a0679f9f95417c706ac4adce35e80e6919440b10293960b78abe56a95fa846905e43a9f7250fa1a2544966274f8b154e5d3965e08b0663282de2af958a57e97eaa1f9602b2d97b255957eb2afa68a544578356296069e995fd4e5d58a5e08abe57e93965808f265ec9566b4597cf98baea95eccf260b78abe1bb9e921c2951287099fa41297a3122a0115e0cabe1b0960657ea3da3ca923a834a282843aeaa55986ee7229602ba8a17216b8e2697686194e5cae23cd86f28d553932b886f6350aaf1102c40a56293925d64ceb46e86fa8098e5639e8f362bf9b2a34a8ae2756a1aa85a8a0e89e9ed22158cea4e58aad5d6d5fe89395a94e4d3923d782de2c195aa580953e55992b250f974b0dba1e954feea6162ad3d4e4d58a0b78abe58195aa3caa0f63a784e2bcb923a68c868e0bfa282559953e05686e234ca9414acc96a34c9d76066a13e3818fd2a3890c767585113d7ce66809440b0b78abe2c18f5e50f90c6632a41645e917e850a0d284393924ac840a6058f266c4ac723d6815a5f38cee1bbb04a788856e5e8440b50f8b066328abe905917a7eea1c245fa0d20b795fe58095123c9a0e2b1c870a10286ee7a453939e7981a9439811431cf5e50f8b061b090c63aa9392852956668b95c5431d58a6f7943e5818abe431a61234c891a4f995c54e4c6c27d0aa2a1c283613d7cb063d798ca5d693925628d1e2afa41645e9fba430974a1c2834e734574b87082de5e0aea65d2575b347975a605981aba498115d6cd1e0b796025818f26431a0f634c819a1bb923a67c85154e4c96a34c9d76066b04a1bb851665f99d53d7cd1e2af86c25ec93923d79bce62b97ce5fa95654e4e3ce431975a5f3834e123939272450c70b78e9e58090c655958af56297eb54482de870904abb096015ecc6ee7484f5f1b08d1e62b8f2684e834ea8a97ea4e4848ebaa84fa71a90c215692165ec896e3d7613b34798ae3c9981a1b0872a1c997861d99f4267e848e034612f1bb8759836cc76aa3a16ab7560d7071a4c181ecd0ab94605f0f1868eb5a90da43a90aa868a32e905605b2f18bda3c3604788798ad810e5fa80ac4f6a14601f23d80e5804e0d284382fe3d6815aac15ff375391cd7f2c95aaed4587161869677d5fb3bf08f057e5dff63c15f5b2aaa0817d0c6eeb525edf45fadad78bc6f23395e2715eafad274cd5a544aa1645eadae27589d2928a649779c18a8e85dd76e3ae268d25dcbb1c8a76b445d8721f851d5e0df1e5e05d4f9f3917974fc90a571a23e5775d37248adc9748dd7634c98aa4f98fd1745c1660bc5d0f1aba465741d19243ba299729c6ae9a55c87087873971ec1666e35c63356857ab9648afba8a43690c88ae6c45c5735993f9714d7aeb5c5c471c0a419710c6ee9eb465f1ef8f1e710465b197865a9915c43071a4e16f0e3de48548df2b4a2d1052c0be2828aae23781496ecc01e00e86ee067479778b87956d9dd0a14295296d8c3820e2a54e14392ad6d5d20a9fa82696d1c85207551ff076895223b91fe2a9add16ccdb6274f5a6b2d59c4135bc43254a4d1f35b86f66d1a75a0e08d2e1458f723479a6a0d382526cc823637f85fa482aeae9238d6a1c95a6b35b86f66d1a75a34b8f7217eaa0d35bc6f235ba60d698edf278147930168791482c7826984d6f48283829ba8d6ea6baa0a317a3fa84e4d6f35b9b46672de22394d9ca7744d6f69a920a6d583829ba872a0348e524ad8d6d6d5e99a1da846a09b520b6d18d1e6d59d0a6f0952a)) (q (packedGroup 6 0xa582925f3857a3c982de2b1898284698f2aaa90da43a899e38b8e3a43086e2125849205d8ffa3ef8fc202782ba0f38be23a887ca0fd99c6445665b5638ac63c982de0469032834904243090de48b86e28deacda3d6848a550956a33b83aa06685118eec1da8ee620f3aa8ac60b2870e82ca20e28ba41659ba633780961d8b8cc3e376620f3aa82ca1c3a0b2584960a1ab867a16ba11a162aea157fefb6046400f003a3968838ac657f872a0d98ac60b68f363aa8e6670886ae8328f0679fa0e698c9f728b866334bf9f228c4400f8e58ac600395fe0b6a632582a6b25646633789a3ff663958d003cac600395ff546951628ba2ce905400f18a8ac6003961e5828a2eb6b917a45f90c2834a10e98582923c9921a3b88f59003d66e0b6862a2b1898258492fa4bc8f2671982920a595fe1f1ac5e15ea11a7e990da04881be430a63e00386e23308fd557fd032834904243090de48baea21cd873a57fa171719c2da0be876e2ec90328349fba437a10a1cd873a0ab95ff1678f81559c9668d44d4f3898d4d4bbcad69788f36399a5a272a8f6e1b191ed4bac68a1cd4d4f1aba5a1307cc1e57f4d07ba8ae8690c4c1f307a5b22328d4e58195120b692ee4ba976ab03aa6250f81920d9ac66577a956071904a9ffa0d28a0a10e15788ae55996021be8d05353cd4e544575b34995c731d8e0540bc962b4e4c1f57fa5b2232976a307902e57d975a473958a606a44e580502fb1995de40b9602913a4128ff958a50f95c61a4857606c87be241872e436912688cae8a233502fb1995de367902e56282ca1c38ec25d1a0827348a8a2aa835289b834a50f95c623889062a48b1e7b1502f2b282de54f8f26b9e90da43790c2834a10e6c4a43290d8f5a0178e3240b57837199c921489cad307d606943978249295f643ba632580a41230766335818f2a943923a8a0a10e834aef222b66032998c797cce53275d8d327cc575b5d695f58dcc6fa9ef62eb06caf8985fc2dab2249cf0f1a32e2735d2307480c963cc2deb2248cb23295f95faef729c94fff11f848217a98f1232cffe96c88ca57f86923a4857a1cc90e2457a2467d295c5232cffe96c88ca56295fe5fa9512913b02a58157eb5fa9c6258157eb70882de4bb92ea3cdabc2b1795de9948f362b58e7a34d8f6d3ffd5fa96c8ffe57f95f61a4a17e4734fff5da958a57d9d225e04d7f3cd86fa0768d8235f834a7c6a48e8dc48cb57fa5b25fa958a232960257e8f260b786923a48aca8ba873643690de43890e64309126834a10e45790128c8aea21b89b120468f5a89185b2049815a017829a33b95c64098ad22558ffe9168176577857a08948cb96c97ea562a24e57d4227357891206c8dd6232822690fccee90f65f3b3c87ce99ca651979e142ba657b38a097b1972c30a0d7827196fc57ab6e57eb5fa960196cd76a56a5c8f483870e0b28ec22558b1e82097462aa9c8e2a462eb2b2ad168baaa89966c57a78a57eb5da95fa18a95aa5faa1193aeceba19e634330ea341681cc8a0eaaac932dccb648e58a76819b11622c57279258876228d663569885622d88a629657b1bb839995ac35aa8a65571b0aa29952c7061a9876594be1429745e2f1c09e2d2a1ca862a88f7594ac362732651b8f696fd93ac5be9fa64e31bb834eb2a6407430aea98eac55698053f79418d6606c93f584bdb4237f99ee214a12d8d5c2da6ece6367cda4d1604cbf23c4577fc0ca3a95ddcd56489576b8d5976a9caa40657e576b538a35690183560d6943e93895fa7d289622b4872a5df8bd66ec80d234c99ee37f885235298125da97762419ead604cf2aa86a47a3e39032485923a8a098116ecc4b2059a51a6e3aaa6988577f8d5835a50f83566eca4061bc95fa8f5a4ea059977e6c496015dfd77e40c64e36ec96058d8c61a145828e8d84ce71c08ce56ece4068d5a4e26eca4e20d695fa50fa592258ac6607ba51b7ab9bfe0849e21938e72a57e5bb357e835a1d29f4a2b4896288c86ca2808fa63eb8aa23d08d7267ba07a0079bb297f59ef381889a67b88a586ac48e67e53eb4faa1a9901e4e290186ee55964eb1ca86ee0344c83295a6963aa8c8200b8b6e0e1801e0e08f12327810a11d634730d8d568d19279938d4e290186f20b7a356901a4e29e2943e9129601489ed12489a9cd938c74a0d6943e1659e29936c902b4c6407732a4068d564c335593f95f3cf265f3ad11928c48e774a457a17ade6977644b3c9a2c32b2ad128b0ac71909cf2abc7a3d9902cc363f7c7be15f8fdd901de220d6aee98efc48aac163b333bb0498e8c91eace63578d595f58e5cad2259a4e98dac2e289050f72ae8f2643d635710294e18d2c58aab0632b33ba9457d6c58a1b7520f7d6920d5fad0da5fa90dd803cf2686f90c21b7a00e1b85c873ca9c858c5cabe9c8629b059858eb2262232e8902f1b886de32e902eb865c870b78abe84ca612bcb924a0bf90ee72161fb8708f2695aad11803c2de15ea11a124ac8a437a0d2) (packedGroup 6 0x267c00e565961a267998e547499f003961a0338ac626796262b58f360b79486512a29a8dc9571267cf26003857a56593124c680ce2b1873a57f98f2437899e056a10e2b48f5a33b90ba1dc95e942ecad215e873a439a32240490da4498d5e089872e25595d11f5c902835477324ca459033c7724a7862a00393124c6951e583872a0d987d626698ca2b1a41645e917e46091927eea0d244390ee4e1a8ce842a68204687c61ce944a0ab82b206881220a5815a3ee825a09990ba03388fa25489761a895ea57484428e1529f003929e1dcc7d6003899a632872a2b197f21c3960e905a8ce45e917e464868a64f90c2834a10e43b87c6b4f815a1dc83aa34196261bea7615fcc00e26698ca2b1960e90597f23b082ca9139e0258957f3003899a6328ac6583a41646490ee45fa10e834917a43093164c787d61caa8ceb4f868a64f87720ea8d065898f361bea71d4a9c57a0b6abf54a7d60e547a9c65654d17b3886aa19ea4ea12147d700387d6464ac8e58649b71728685231cec21c3a9e5212e486345a279210c8426f447d726698ca2b1a41658342c70b187d51dcc77285597f100ec38a0e0801e00e89b6a7a84d91e2cd969f59a450dfcc126d2400f003a3d60df43e750b944e49494260b78f261e2a3390dfc3e6b0383e6003837e3d786c61a2872a07e836e99e872a07e836e64ea742212961257585762468c4d212c84a741ac29212c1fa04595ca55080d66a9437f0038eaa852a7421ca83e607e836e231884a65f92a69678e2639b8e4e719929e0df959a1a3954d4a7d2be1a3929d719c57672552a74b192a64bf868ea33597f003872a0f981fa0db88c62128c8a73286fe6818d7259bcd3237d48c7266920e65f43e700383e6266966e0c291464768e4e39b8e663898eaa1aba14a9d082da2b19c66486932651395d6907a16a27fa5de2a8acd657b81c6231a955719c6ae0c2914626691da39b8e4e7198e663899612550856aaaa5c673aa8c8a3c4937627fa16a95fa67159bc72a0c2836659b4efb9b2958d0f9c00e26683e63be997f45191da3898e663c551db1ab861e47651471e09145476c6ae3c18c5631ba0de877a5393c5e68a5459522476ac293bec72a1c49292495a67e91943e700383e624aceaa0b2870eb3897467438d7a03943e70038f5e0f9484b3d7800d0f9c3e61b1868a495884a39b8e4e17c8efa7208f164c9959a55382de85a83c69779d923c689293c5e1564bd958e550a16a0b78f260f18f15212d2563aa993a21296124c9954e575a30215a8f0231389fe23fa6b657b484b855899a563944255082de8fc90da430aea64ac95691e2c5ae18f43e73aaa14a495a59e3898e6e393a6920f996125139326566954e575a16a907856a1a3a5de27f8c4e2a888feb3595ed0f9d2569678e2639b8e4e9a4837e0e1929e4af83c61a3856a759437f3aaa14a9d08ac685aa41e837a5de27f997e3c68aa28778be230583e6a64809e23da1120dfa7422b18982550958e57292fa5789c668fc85b616c82de2ba829643690de43090d631486e204b884a269878a92966934958c8a4dda16a9b7a69251366df9778f1a3aaa14a9d08ac69b7a113844ac299b7cc8a510a69325a8e01967ceaa852899a3c1a59e187a301495dbfa495630331ba742b9ba30235e85ae65f9612566954e57b95d615a868e23f8c4d65fe69265fac299a4d58e9a4a6cb1a395419a4d5420b78f2618f461f0e3801e01083820a9861d99fc68a99f668b28b951599fe156545667b17c9cc999dcb663f06673877a5dd5e8c28e0568cee5e8625b1ce90da89690dd969d0da43783aa896d0c28349f478438d05729ca8e0ce5c67046a38e8fc5baf8398a9a9d1511f71981b606f82ae0a5a259374c2765ef400f1ca800e447a5a6b168dd27299f462b49f4a7e183320cb9bae4bb961d6ebec5a5649f46511930e4c18a563aa8afea1e9f4a57995ce06c872e3528fa22a68f463d08e3e6eb86c6b465baf55183c66eb472f06caf8a44a913a8a090ee421aea21cb862e1545f47564930e4c18a569a586c65519c827d14dd31ca8dd2969c35e96951e77d292ed374ec5a479aa6a23ea5e23528ad63cd8a563aa873a439a32237451e7b1691e61ce90e68c890de8348a562b1a65a306811a0a3a676389aaaaa1e9f4a99c95ed99dca563aa8afe96886c667a9cae10d832e2f09f7ebc666736aaaba5479ec5a2958eaa3eb8fa63528a8a2c888fa9968c1a376ac8e479665b2958eaa72a8f1217c9e21883cc1aaac5ca72958eaa0b2870ec0dace272959c7510ac0e545511f003911eb168a2e2b19f99447d60a51085a61ca836e72b4cbf4478cbd59bc712734400f8e5800d445c54a18b86d53f0cb723634fbf350a311003c00e2b1a20e3ef8a2e905917a45f9192430a0d284390ee59b959204687361ce828e1a2868e551acc60ea8d065878e66a0b4fbf003a20e5828fbe584a5e2582857a3f086fa7884fc355aa85eaba4fbf56392fa4bc81fa267a6593a8c1dab48499f))) (q (q (packedGroup 6 0x548a1f23f5c68e53e46a37c5917e843917a8508a2e2b195224a5928e855a2ca3c7a0aeb5c8e2e38e86a23a68f8e32c919d16ec5763ca82de2bb8ac6260a0b68659aa6c02ac8a3a590da4378d62359815e435a0d23f5811a429829216e5f338a0a10e7cc548b8a7a50547cc576bfb4c4f15d855e522437b13fa3d613f800e0de8c4e88591f1653df1645ea14228b8e662b89b2a8c78f1a3cea1324afac467e551f331393963b8d58e39992fe4bd8ae28c78f3a7e5868a87b4c4f0b796163998d2a2b8933e4cd8ac6266a31e2a88f3a7e59ff61a28c4e983a82267b8df651495da23e893635291f2a7b95f245e82029314c4f2b1994e313815ab5f437b00384fe3b8a21600384fe3b887225848aee3678ac62608f1e3e090de48e873a8658f8ea3a9442352852a578837a25481da21188ed3e0cac6834a282843a4323e0a1713b8d62e1c88d9e2b196163c98a2eb0a917a45f90c2834a10e90ca1723b88f591c8c62a1c8a0d618a8ac61ca8f1e847a5d2389a12a48e92461a2a0d28a0a10e8689f163be9f332748d060ea86fd1c8d62e2b196160b78f2628bac2a8559f9a45e917e1a28722430a0d284386e26c48d0612e83aa55e59df15d996165dc952076ad1d1c8c68e55444ff13f9f321c8994b83a8a56889472300384fe7cc872258899762b1872a399a5b6564871667794451c8c4fe7cc800e65287218dcc57a3569e551c8c72a96d8722966594b7cc84fe003857ac08997665294517cce3720039f3288596218e9ce9e82de19682da3a58dcdf3258249d30b78f2a27481198b0ce9e9ab5f33003ae767cc625b2b8a619889c72a871d5660d759df3d39e921be86da16399dd652d94a83ccd42b78594b96d959e3d381fa1b68e662b58a561698ac64cf93360b7994a1a2868e3c28f065548eae3a98c7e9865aa70b78f2a6a95d932449d91274c28e2745d9349d8d5694d9009677cad607e8f4e8dc86fa1ce8f764368f1a889597f355b009646c6faa7650a32b8a1c513fc4fe58784fe428800e2b196225118576aaaadc21ce90da43790c2834a10e0468f837498ee30a48ee13d5e0f2bb78f827eb44ff13f800eb9d962d13fdc6676490a2003a59e99e85a62958af62b1997e0b2a5a60b78f268b095fe55ea11aaaa90da43789a2430aaaa38982deb22815a3ac8a562bd86ae8968f0e3d584fe175867e8e1991a67765a716986ba969597f169872a1c5959e993997e554664f1b1a64d1e7d11e1e7667b295800e1ca835e0b7952694fec3eb0d95f11e7c8a2229879e94f664f169a5a70b78f268b0873a9699579967d0a2003945195fc9a244387fd13ccad213c64eb8a686d98fcc932214a9020fb87da302a4c926bc9ae18463af24ca4c98e1ca26303ae718dcc6da1cea29a4368a768895d1774586d98c0ee7662e6213169aaa9764c00e764a10a58b5d93428800e7649c665829f1646490ee8659445764d6222b194521699d917e9e42e9a29c957d1ee5e8de50a34289f467e9a123b9d961d7e9ca5607e8ac67199fa6848951a85fef2a7ebaa1e417c2960a4905d7e9e42e84895193e0ebde0a48f81428c00e58b800e5889f467e9862a0038a564ce933284890a2549616b259ac497e9c00e5888a56003959e663a1225495f477d19fa6842e21658460d75849f1645ea14283d95997e9dc6688596097d6d0c285090de8845f4700396220039f332b1857a764d61628b9f9a5855d070e1838211d4a1b81481022865cdf6f59591725d51654995229a99501719cd5a3c79cdd6f5cd5a7375aa77d68739691e85e17584d9417cf260b68af22b189828a0a10e456aea21b8a1723d6812ab8584ca417588f1bea7c161fc932255988e1f5987d676da3aad9597f67683c6ad49d6d5fcc68e83057eb0ea9473412931b834a2827d1511f34fa9211cbce7a34da311069c57a51c40cf28b9f99003c00e4c5931e1cb8ec2033872a069951e44796263cd8ad670897ea574931a586a3aeaf1531b9218ad63cd82de4c5931e4c495ea9948d8239eac2d4c4c1c61ef8902993511f00381a65478af22b180ce1cb82de4c4931a18a89823c990a2586ac6657aa956412a0d28a0915a2b482feba98846056902e55c50a32b1857a5f3ae0285f9fa6aab911d069c00e1cb80ce4c5931e26681a658698168208b4e2d58a8a2a8a26e723a07a67b41a7003872e033a44e5898f260b2870e2b182de4c4931a3b0862a15e97ce1ceac8aaaa90da437815a38b907e430a0d28439c8e2b4aea20468f5a16b82920a58cee19e868616ea45a1aa83c242895ea55281a6bbf499f0d4920d1cbc0ce003872a565899e1cb97f223496255fcc00e565899e1cb951e7c7904a8a0a0d20b680ceb1995ea2ba872a2b1899a2608f4e82982fe0a3815a4a7897a3c9aea267e915a16b848a2119f322b4a53222795721bf8fd2aa6a8ed4a7c35e9ca472f00393161ca872e33a96251cbc00e03390ba512ac6657a81b215d896294ca72a88c95d228089061cb8d4a3eb83326f550bb0d4a729) (packedGroup 6 0xb6baf4628e95cd40dd52239c951a872af4e542828e40d9661358d2964a34d538ff96092dbc3e654546db985a0a283489d67b746a30ee851116ee18296343e700385ba0f986a2358a5b68f58b6e8df828e44d91e61b68d524cd91e776c8ad6479aa69354cd524af46db3d3858e83c86d9479e8e68df8e6270c887a3dc8f6e17b8f3e880a09544dddb22b5aa6a514925244da37e0a38d5250b51371caa8e63989c3283c887a4808f6e44da565358d43e358a44e8f58576581b02257e4d638f591e6581943ea9a8d6256485a6c028d5624c9809358e0f649295fa43b94791a8c3e61a88d628f5a1222db962d495c98a8794d630f986a216e8d6247ce2ba6544d638f58d612dbf05a2db4d63c168b6e3588f1e0b7a2ba7d6a8c5358d4ba2efefa28464b6f2b38eaa2ef9f862628a562c08e729599caabf78b6e9d1832e7db46a300396020f9a3d60f98a56a1e800e16e943e1a88f863c7988647c46a300385ba50f83e658195fab1695de996a11a2448d5e88343e716e800e0f98d621a892568df828e3be525710286a351086a24959cf256352573ca82de8659bd64369896430ae9665646a318a86a257d4d630f985ba0038d6249593da721998667795994f6d3da5ec944d4f6dd265134d6316e83e651096124be92f235852b32938e72bce5257102943e4f893da6268d632b282de8a68f2a15da0b68659bd6aaab00a3a68e964378d625ebae55354cd521ce43e700383e646792562af9d168df828e046a0d2b6592b1495dd16585467f15daaa90f9d28e0f9867e2af8e72bd3a1ca0a3a3f66a9467f4a396160f9c5ba0f9867d25feaaa3898f010f9c72a0dbae8e0f9a1ea50b43e71caae8e65383e63aa8e72826a56664e868a2afa8ce28ea05e54d43e765392566538eaa2938e72826a5661a283e519fc67e16e872a5d2467f51085bb25f85ba003919e19fa37e0a39cf26278efa563589f73ca37e0a386a23becabe3caaf2e0464d53436a69a43746a3a39877a8df828e3988ade2938f2a0b792f63a78d5283d868a3be923a492a46e8a090ee58286deb3685ae646956919fd19e627867e5ec9986566467f39c8a4e2628b025638eb20b286ae658a38655086a219f57b33c78abe606af2e89f97b248e589f6278abe7cc9d26553868e1385d272af8f1eb70a11e974af2e48ea14204687c60b7a282843a1be01786e274984ba8885f336278abe39c872a1b182de3caa0f6bcb923a046a2820a389d21b7af5e1bf589f18a961287c989e3be42d72a382d68ad5cf3293a3d1658ceb21aea091627caca39c872a1b1a5663a2a4ce48ea0d27cc540787485f662a53df3ac86ae3c353d38cda32d4acd17e6a94ee30b7953e80345d323a80e516ec97e003989e1749b2a3b885ba398a37eb658a4e70ca31e8c6828e2a8a3fa89994064f4815a2af8a3a98a82f13b8dcf2745840a4f745d317485ba25aaf4e39c82a20a3a1ca20199861ca871658593363b881daa004ee32af95f2576811a7d8a8d9174cee22939bfa3aaaf4e39ca09617d85ee17498aa8ce902f4ab838aa144ee340b92b20b7953e3b8589f0039962467a37eb659d160a3989e5855d17293a37e3988ae23cda37617b8f756a9cabe9058a3a57659873ac86ae82559634a39296653ef4e39c828e872989f2af811a83490de45fa41628ea11a5735297582961215e8aca4a5aaaa5f8c28e389ad55530cd1aa2e5387257ad854a5caca57f528f003919d487dfee351519f10295f540bc40a6264ee310297e116ec40a627437b2b4902d003c37a0038ee216e50a734baaee5004f8307e937a745a38eb1f4ee30dea3a60034d070d79cc90dec00e0de8ac634182da8878f2aa86a18ea87a47aaf790da40c856a1578f8216b87360be954a55c96261a2828e0ea86fa1844d070038ee20de90a6547944aaa0a41257a96263598f1ebfb8f8e15a855e48e924a5529572834a28284390ee0ea87361a28d05429c00e0deae76586505f35087713d5ca8e88249af26b86153c5c2da3caaa1e863a2821b8852a3e3852649190569a04ee33b8a2160034ee30de960d003c00e0de96291c8ec0e53046a316b856a6a9459b34c896a62a9d7637e8c863f444ff7c7904a843a282834872a82f9986341868e1bf83aa09d437b0de84fe003872a1668f161a8b06a1ab994e3b846a31ab868a1c886a13c5d5261ab86c625bd59e5fc95511c8eede566ac1e7c7904e1b1a206487954d1a8c68a548a1f21ab9501166c4fe0de800e166872ac1a8366b01459b13fa3d625b862a1a887222b18f565848f167c4859a85f4f57a52a1093c5d6123ca8f5525bc4fe0de86a21c8800e8f5a0d6a529fa656347231a884fe003872218aa3d658b8ac65859f1684f938645fa4324179b111c8d59e8f587211a8c4fe0de800e25b8eb254986a28f594fa5488f1e2b18f169a295163899f16a33af2e658a2ca91a918290c843e11089e695f95091a8c37a18a84fe0feb0161a8951525bc4fe0de800e2b195225499502429896e84750a7)) (q (packedGroup 6 0x822879a872828e18385fe389860a0bc9d2e3b69e660598795052ca4611291364cb93262b38af62628ec21c382ca7e2814a495954e8e1a30e78285d61a149d347c81a5052c2ca3b086aa2319fe60f79f66877814205241a7069961e51183520b78f26a31951a7ee90c2afe91e5069c1a60d48bbe51341a7291a225003c00e00b8c1e06989d247587239248e7e9a7887aa8e41a700b872207e89d24758a4688c81a629d916d4a3c5da177a055475c72215d802e1ce90de475962544dce82b0c49e706c89e51c8c72200b944a6f189d11c8c9d21ca8fca4a3802e44d87229d3a5bd1c8c72200b95954a3c02e5474a6f17b8a6d112c2a2112516f00b962929bc5f2815472300b800e307802e1c896264a389d26f1916e47c89d200b8bbe52c49e73598576865948abfb90da2798a6eae5528f1c8802e4a3979a0b6916e62f89d24a594be98d905244c987e92452972748a46559528f45b89d22ef9135479efa21ce51d78ae89d145bdb9a274505f8ae92391c8c02e0038c1e2748a46417916e2749566274802e1ca835e833872145bd05e00ba44e58a505f41789d2291a23200b916e44d505f00b89d2291a2326f181a629dc9d288c8ad63d3802e586944a8469bd64368a76299aa5eb22a4ea57a815a417516f718951d44dc02e586509f359a2e93bec96a7f74d53389a8ed2becafa3b1a5891c8c7225e74b6f28eac29274cb6e00b960e58a8abe00b8f2abcb87c63be828e138868a0b7800e3078d522b78e7e8738a2a9059f9a45e90c227486e21be84ba55c4d5300b800e5899d265ec4d4f0b7a34aaf3458bb4f858abaa4b6f4798b6e3b0862a3538abe003802e3078d5245182de4c5951e7dc873ab4f95724279136589509f2afa13e00391d645b88ae149909e48551e71ca802e2db8d520b2870e3b08d4e2bf800e307898a479836ebe4a08e0d18d7a07a80be02e8a262318a2ab1151e791382ca1c38ec218a8abe2bf800e00b8c1e262962645b981aba8a41616b8a2a28e8686574a8268e14c733b082ca1c3ace28364b6f3538d5231c91e615d8abe003802e3079f9a0b78a3ab22a29a574815a55c895a34c8b6d479c02e5124c733538abe003802e3078d52479873a7e690de28ea0d25748c7204651e7157928e4798f36003802e30795721bea25d4a3c02e56591d6148855e15a8abe00b954a55c83aa4a3868a4c6917e9058a3a5748102afc528f1cd93d2a3351e700b9625475c2de3c986e245bcabe003802e30790ce430a1a240f9216905a43285c8a2a01051372b78f3634ba4869148f6d1a8cd261a850f30b78aca3c99b121b8a32a3d64fcf1df87828074d5300b8d523538abe5128fce5864ee33caa18a83d4e6b1be9f1a8b54d5335381fa354800e00b88ca39f8ade00b8abe00388ca586857a57f9f9a0a38a2a8734d5300b8abe00396263b89619353c02e5834b6f1e688a10f9c4ca0c0402f00ba3d60f949c3195af191a3caca66543e71a3802e0f98a561caa1c688e468f00b83e6652800e0f9802e1a395120b689c22dba0466284b6f57e857a7c49605270ca561ca8b6e3539602b2495f91a3c00e1a389c25624b6f2ac8b2a8e48b21270edbe15e95f91a3c3e6003951100bc3e600b928e293a3d21ca83661caada65ca44ff7df90f10b4c6fa64699a60e3a3f900bc3e600384fe00b82d266184090b4d516661ac75010ce2688a402f0f984fe003868e00b8f86010919e39c82d287293e10b4cf864a5404300b951239c95123e1951687293d900bc9c24678b6e2af802e010981e829828ebd3404339ca1ca4dc402f39c8a4e26299661ca8eaa9208e6a8c6913600b80420b49ad235ea5de2a2a1ce0a3a0a64af4b6f5858e7229399661ca8eaa9208e6a8c692f644d49c31ca836a544952639c8a4e26299661ca8eaa64ea48239aa5668c681160fc91d644d468f13f800e2db868e0b6ac1e892a1911a3d19e35489c2467868e3544b6f003919e6538b6d39aca4e39a8c6e3c04fd70398afac15496f25a916d13fd28e661928e0f984fe47992a63f593e251e896e56697f2553496fa52896d51ed87695953e34dc962e566a95e5755373a529aa645e9fba7c7959d3f5d5224f891e64dc8fd654053e3479a56661d93db5428a3a7255373540a1f254952a70f9928e13f91e6545929758492030b6958e87f9615479c72a6fe8eaa2bf8a4e2628e726618f028c68c6e44d802e01082d26b48d7a1c4ae49475c382b3a937144de1deaf95037357ac4d358cdca93791d629ba1f52c5ca3a54244ff3588abe4a383e61ca836613f998640d89c258b961e566a2c289c8db672b49c3661a94a567998e58844ff0f98d622af928e40d84fe4a9961d13fd28e00383e635884fe2938e724f7862a40d872a0d98abe789a13e6069b12046adae2c5815a0a38a3a23e826e270882657344ff40d82da2af8e7213fac1e7dca64a587959a8de87367ee954e1a2917abd1966257544ff7899592830868a13f468f39c9e265649f1e8309fba1a2868e45e9546) (packedGroup 6 0x3ad899e3cd9c5a3b68ec2af0944626c830a1d0872a4d18f362b5ab6a35c8d6a37a803a3db4edb26c830a1d0872a4d1814a50f800e28d89822bc8eda5648e927c782b641391227d2893252987be52a4edb26c830a1d0872a25893453adec0e26c4c4f1a697f526cc2f226c4b33240a3450bcc2f2b9d8b321d0800e56295de1a69546ab8acc50bcc2f22ccc14a00b8c1e2b187423d3800e0b78f2a94395de48ea0d28a087c61b8815a12284ba4de8d2eaff49b33b68eb61d08ad626c897200b8b320c48c4e3d3973a7ad86fa4de85927924edb2cc8c4e5464eb75498c4f52189b12ccc9b21d08ad61ca897a904a5462808b323cd9bfa921abea35c8d6a7089292923a22e3db4b3326c8742904952526cc9b2267403bae4a48e6a6937600e49b326c8b321d0a44e5084b3326c800e2ccac5a50b94463a486921cc90e2457a2467d294352ccc9b21d0872a4948ce926cc2de052802e3078ac61d08f363d3988e93a499f1e5945231387423d3937a052802e307816626747971e587421be814a3509f4a3dc8e7a13c8d927afad62588499f2b198f11e5c7421be814a2f547431d08f161e5899e5219521267c796513800ec0987411e5c742003814a00ba28630747431e5874226c899e0b68ac6003932a4c88b32587857a846abeeb17a1929ff90de43895ee27a89ee0ab82b206881b6834915e443811a0a58fb63f880da0699f5657541a728d8c3694581a52ccc99e26c82da58bac6657ba9567ee90da1d0944e25e814a003ad3e8c1937a55383aa39a499f3ad8b323b689b226795212ccceda3ad89b254889b22cc959a26c961e0038e920d489b21e58a3615e994630da43a5754b330d48b328948a022818a8a2a3a15a3e8833a36583065e04edb26c87425134eb726c962d2c7d15eb3e49b31e58b1e26c4e6b34c9a5a06690c52efc59e3b64b1f0b6800e38d8ac63c9ac82aaaae8248549b31e587422c789b20038e362b18a362ef899e0b7ac82485922a48b90c245490eeba989a653f878675da11a5464bbf3b0800e38d94220b2870eb20868e48b85ae43b92ea19e49b30038eb626c950245b976d26cc00e26c90ba15e8e6926cea820038e362b18a3642e8e6a2ef95860b7ac82b2d8aea48a9556458915221189b22694eb7b26942d2efce3628d8edd2c7c7960038e361d08ac628d89825149526aa082de3c9ac8257c921648a8aea43090d6454aea621189a655e89b32b48966066a6bd1d0ec0e1d048e3216a5fd1d0c79626c8bbe548857623887422b1870e0b28ec2b3881fa4cba11a0b790da439ac8a93a9126404a3220568ad2723822657ba45a2c786aa231867a0f785c24474b1f1c38ec20b2a3f278289b726d88c5238c7420038a362bd959a3a4a11a65193264cb90da4398c3630e9126404a322575954e2948ad290e895608995ee97c9f521f389923ad832a28947431d0961e1c38ec20b2ac66483ab128208a8a2aaa26e0d288e22a48b1e57b95d62419ec51d0c1fa2b1800e56686921d0961e436ac660b798f244995ee93a815a06ca5320de95d6211a4f53e0c9129024bbf2ef87953b6c69a7e48ed939aec9a5644cab81e88992efc00e2b1867f38d867d26cc79626c962e2b1800e38da21258849b31e5962e2b1800e28d8e36b2097e648a815a059915255e89a62588d329404797052802e30747233298caa7ad42d38fe8e69052c2d22ef814ab378f4e1e586fa3508722259819a26c47974de859257747236e682d20bcec5a57742d305282d21c895260b693324ce800e2efacde0a38e7e3d3a1ca5768a4230d901e1e5abee554aae24de8592b36aa9286490da43790e227b82ae0ac90c2834915e0bca3323b5812205a86de8dbae151e5c72a05282d21c895260b68bbe291835e94f94510b4c14a1c8800e2efacde0a38e7e76c8f4e291898a44da1ca6f195da5148c361e5868a1a68692554959e0b28f822bd86fa0b4a7467ad4bbf052acde0a38e7e6e68bbe5468722588800e0b68f4ea86a18ea878f2a562aeb640ca2821a2869a16b82f21b8954664684ba4de4bbf6f19b9a5119b9a05287222ef96211e5c91e1e55663035955123cc8e623c4efb0628ef9581cb9264a56031c399b157fc72a64f55fb08da6212fbceb22fb53a318093a157de27600355dfb77800d562e2aa0035513893800d4efc2324ef54bf08f9cfd522ea62003547b2e79c294f8d76a5aa53db473800d00bceca00b53d335c8d6a35e80e62e253cb35e9a562a891fe0d39fc51f0c7761f04bf72d38bf54dcce6290a52a7741ad794a5c6beab55257b9e800d47ccbe6645501f407800d479caca4f2414b052a239475da8a6a7820a69f516f1a495012eff0260034a77812883d182e08a182a1c9274c57650b414b6e681491ffdbfe14b9e211e5c00e2b38a46af541a730d8a421ff414b003814a069961e588905e94341a7003814a2efb02a58b414b069814a47c961d052c1a61ca81fa0d789d2169800e266814a5668e921a4ae7a43790e2834915e89195d6)))) (q (q (q (packedGroup 6 0x1ca803a0d9816a064802e05894fd05ac03a003872a04683660388192545414b3c7ad11046c00e0468e8ebc8802e00e800e8fb9569046c02e046814a00e81621ca96161c3a44e1bf855e782414b046814a00380e200e81629f2958e3a482de12397ceaa2961243690de438907e42a90c2834907a45789cebaa86d68918a663cc8f2e16c95ca069816a88f95e105ac03a0038e9289195ca4bc92fa1648d5e152854e0f481ba05aa4b69d2416b0038e921648ede3b98c2e92991a605a90720c083a213741a70f38589052c11a052816386e93d9052c11a00e9616582803a15782de003a7ca4bd872a1cc90da430aea633a9611046c02e55e811a913862a00b803a55a93da45fa10e834917a430800e0699575046c02e00e956a5449555038c162038829a4f6919243bacda0a693da45e9fba046802e05294290a6c11a00e99c5038c0e2058c00e8fb803a00b956a510858e57740e304680e24f6919243b802e058ad3e50a41634f6917e834917a7ee8abe31e814b00bafb253f40e304680e200e802e585960a55a94425458ec216382da0a6a48a578a4860718d4aa12411b038803a1ca836e00b811a2af93da45fa0d2052920e514414b00e872a0db802e4838c7a55e411b1ca836e585956a510a44e16386fe72640e3003816200e802e003956a510a7caaf390de834a602353402f038800ec0a802d038c00e00ba3ee003802e00e960a0b78f2a943958a48e869a834a28284395421b883aa12290f258486fa9d6402f0528736003803a1ca82de00b836654581928bb944100bc02e1d0a44e052873600b800e052803a9f2958e00e800e3a49256438915e89195ca43690aa522951612c872a15e89ce55086fa0ea9c9a0db81026b59e0a74780e20cc80a26f4402f003803a0a6802e54595224f6a40e544981900bc03a1ca814a3678742003802e0b2870e3b0a0825d1920e2aa8f460db834a08d81da08fad463638c0a2fc88c61a19aae48d85ce1729b6500bc14a0ab800e367803a00b96129f2958e2b2ae7a3a490de43891fa834915e232811a891828e82295c91d0c14a00e96161cde2ce4f6414b052829a0c2803a1ca87410a6c00e00e872a0c2836609c82da58493da45e81927eea636513414b0a6803a1ca873605287430d9ab5d052c14a1d096224f6917e8348abe1f1815a3b0870e5d1930e4c182ca46490ee0038a3ea3387961ce868a551ac5a231867a0ea83de17086fa35f9f7a142474334ba44e1be93da45fa0d22af87c60568796acd9551052c14a84e951256447370a6803a585960a545803a913958e3cd800e00b9256438915e1bea9f68978e26632abad0a6c00e0a6862a1d08736473917a45f90c2834a10e23481a654848d300391ce3b0870e0b2a6321c38ec20b2ace200391ce46490ee28f88d24cba8ce86587961a2944e25e954d234c00e78091cd1e5c56a57d47373b0862a00e800e4bd92fe5829516584870e0b2879623487368c1868a550897b19e83aa1708c72249dfe60b28d16121a49685648d300390da43790c2834a10eb2088ad1e5c72a0db9c9e51047430a6862a00e800e58b96161b7e40e62b429b0ab803a00392fa4bc96129f2958e0b78f26b9e8e9243690de47e90aa430a0d284386e21b7a4326c490f204985b201783aa0a6954240683c63ed858b0ae8645058cabe473919243b81610bcc2a22b69f250abc00e473919243b917e843a0d245e90c21cd869256681a790388ad058ca3e7e687361a489d1052c03a5859512567403b26c803a71882f100ec00e0bc8d9e052802e26c87422b5803a3078ac607e82da3d38b06162937a164948a25c81a63cd83121e5abc273d8d4ab36a192b2290e60ab82b205a81628c888d230d92de4b68fb6b17848e44f89262599ddd234dde21328dcd1e5c30a1ca958230d87127b241a71d08ad600e89720bc8f4e162937a164800e052802e26c8c1e2b18a3607e82da4cc933a576acda313a192b2290de43889ea27b82ae0ac816a058a0d2457910e3ee811a3f980da069458b1d08eb61e542f3052802e26c87423078ac63d3858a23482f24de48d3052802e00389b21d0803a307858a2b18a36234aa1ebad958a1be8c5216b868a1a689ae0ea9545234ce8e25e8d2e37f8e063528c1aa8591f63b58e26a7d458b052802e00389b21d08ad600e8c1e2b182da3d38d064de948a23496224c293025648972b319cf65738312123858a9ffa192b229de23cc8f2e06f81b60ab816a3098c3292948d326c948a1d08f4e4de872a2b5803a0c2a39a28188d21ca8d2a3bea16e1c7a0a9234c8d25674d071d0803a34196223adcf366234d071be8ad625eab925008d2ea7d933e4cd8f3e6d4499f1579e210bcc2da3caaa1e577a0d28a087c612e86e100ec2f226c830a1d0872a00e86fa341403b1d0899e3cd8eb6af08d4a26c830a1ca934623e803a367802e05288ca2b182da3d3937a73d8592b369daeb2290e6132a81d3adc9b25228eb650b44f380884f100ec9b20c287422b58af6) (packedGroup 6 0x637845647b9f52363441300283767889afa01480da1048de213aa51e31244137889ebe4959ebe7889afa7ab822213aadb66ff8262b4788ba51f40db6be80527ab88921409c3e7a787ee036883659e40db1159d9614c91027af405321e88867a79b8e01682160608ffa7f49ed67ad805276585327af8ff25ce405337b887a7a783822ff845689a84ee1f9892e1e380e62eb972a7b09dd2334a181002c3766be9e227ae8bb66e3804e13582160608ffa401909a46c8fea4728a127748ba67ab88a23708bde2cf800a0149eb62e48446a4d40536e384d6013821606090064728ffa3fa8a12774805276580a610480d9014ccde2fc845674684ad002deae7ae9e227af8dfeb8785325818b3a2e89d967ad9ec22ff845617e860e1798c9e79b9c3a79787e610f800a0144a131358cba5ca9eb636f8a112e9c4d62e99ebe3fc9eb6111a7d67559bfd3fccdea2fc93da312dbfe4688bf22f1a4721159f523274ba7b8885325818ba62e89d967ad9e9e7b08bfe115809a205ae0a39ca6052eddeba0dd9e222ed84b277c8c126be91067ab82227af8ff27f383fa3129eb62e487f65ec91b6450ae3e442ea6e6ff510721f97f63fcde9e2e99afa3fc9eb6111adfe7b5ad025ec4ff3a6b8c4b11593092eddeba7888bb67ab8dc2312968237f8e060dd91067884c4b7889afa2ed9eae0889eba370837606684e651a9dd237f8e0625e83766029e212eddeba0dd9afa788887e7a78ba63fc8bb67ad8dbe111adfe3129ed52edde227ae8bb67af9107a6b8456765910330490ff1489dd13fcc87e7a78ba60dd9afa78884e67748cba3fc9eb636f90fe7b54ff30dd84e6774819a7889afa2ed9ebe2f18dea3fc946a44183fa10f859e4409e6e1b09465441c376788945a11598053fcde220dd9afa082980a6ff4bb721f9e9e2e9ae224709fd214c9ed67659eb62ff8456a6b84e677485265bb43776be9e22752805610a83762ed9b8e97e82160608cafa5a8ff92edde22752842a01588862249eae7a78bb61fb83721e384b2a14910a3fca0fe5fc43776be9e22752842a0159eba134939e41b900232b83766e34caf7889eba7528baa1349afa015842a4e7907247291067ab8dc23408cae32ea7aa77451077889eba7528baa1349afa015842a4e79072472ae227af910661d9bfe1498c127745877788a51e08e984b6019dd1441de227ae9d4a2ea84d2015842a4e79072472ae227af906e441887e7a79ed67ad8bf26128fee14393da6ff820aa5c584b3678dea3408cb27af58370ef84524c254ab77494aa732581f14b9bfd46bcdea46b580b6379805402d00a78858071489d955fdcc127af57f3b6d9bfd5edc07609398d95eccda2a4a579f14985226ff9d96114a90d5e0ee2a5ced72a77456e71f98ba664784d65b991065db974a08091c67ab81266ff973a774576f019821e99b81815d2c066bb9878d5cec82a6449eb65819ebd5cac52276585262ff84565bbdffe6ff56e701984d66479fd606056ab090810d57ddd4a2ed80660e955df114a93d46bcbf211ba421418c44614a9dd233487f22e6a92e46b91b64188fee51eadea7529bfe13aa04d572c1827f6ae1d562c236732558314d9ebd544c8ba5b854bf4029dd152ad4be7a454a715f9701522c81a7a7543f7af99126ff540360183c65e953db2369f7945bd16e538534712394cd4cdd92292b530b14c9d954c0edfe7ad52fb2b5aaf14bcc57e15e946543ccd5a43c52eb4659eb94b7c3ce1b84ce3338ad454b6c19253b525714a9dd1494d43256892370359531469c48e556516f53b94f6bdd94f1459debe6ff8542774516346f9d9544fec9653b51235c48d565b950f35c68d5e5bb50c791e96990f3c522149852a0f350bb334815281b84ad41ed6b638d93e1413ce36aad501f35694f5403c152806500b14a9ebd2dcc4fa7334b572d58b723514fbb3388f493dbc5968d14f3356a8e3656d4cb732da0f53cbc7be3c799890a6c29a83d4f172b2af253bec4fa7314eeb01dafd13b9c07696b4edf1049d011d5c7021d54edb94b921526ec9ba4794df3a70a95535fd1264274d4fbcc91e5345c9066fc4d0769395b531dc1665f94c4f0b681ae49d900a403a5c68348a62b1c4c3315f856e5ed4c2f79b8c27abd9e912e5c00e56b49eb5768f8257c49d30d6aa0d273c2da66749bb27890311ccc73261249b779da8c526cea1aa3145571558d569989ac227b9132490a55d25ec5266ff48e33568d6660f48d315b9e21200c15a8ef47c7765852e14885326ff9dd21e9e7d67af47978f7a8c51d0c57274c473730d8a422478e8e93089ba1efa346443820a20047333e098351b5c3561d8458b0d59cc9152cec645942d31e98a4a91882d1137e06680e43df0f79aad125c2ca1c38ec226d43cf7af8b966ff43a3aa38c764f48fb10c0c9eea9342af03981da4829ca10a6d31a48e41bb0ba8349069d17e834816b2af8c79058c48e152411b00588e1038c91e3ba403b3cc84961b8402f25a8df1003c11a038800e)) (q (packedGroup 6 0xc19bfd01ac3fa002800e1188dea01a9af9450cffa6ff51072f191032eda9a543fddd2002800e41890fa43f84561149e2277c9afa5568ffa1459bfe402823a3819eae088958a52650ff7ae9dd2002800e75284c6143955943eddd24189e2243ea90e25e50fb52f9e21426deb6a609af941de99645950732ffa87541bc0ba0ccab55419c332b1b4a130258a126b54bb72ffa97e0318bb5004c012bf350637659e2214c9001401c4b212950036129e213fedb8a7884ff3aa38fa13f9caae0538d95284ca127844fe33cda7c11e9d46a003949914cc52e14c87a66ff406b015806a7ab40b702b80b53bbe836bf848133bb8ef220481153eac4b20674ee72a3b005340ca4e2968fd1312ca8a8014c472a2a581300c00e53a4bf72a3a6092f9d84e00397012edc0c281a4baf2f191e92e9cba67a687f66bb4ba71fa87ee6bd4b3fb798fa12ceede63ea4b37337a595284c20e6f448bbb1a96b1019d2f2019482b00980160444183392a091041c18204147c741e96b91e3cf4aaca8e1e186466fa6b83be1b08e6e3c1462f12c84a111acb02be3441393583490f5cc02366437335e80e635c8d6a2bf93d289ea1de264866d060c2220859b8105fce162a440970259af20849a9105ec47a302aac905ccee6121416f8eb89fea1e412309d9671001c17a0018181047c4be7a3410f2838a9a3e841076a1821e6c140db15b9469029cbaaa3e9399025c2220829bf101ac2227fe406751a85765ac40631c08759016cbe66be88862249eae7a7adfe36b8b9a8ab9ed5002de22018806a016800a0198bd201f84ea9478105019d79e7744063016a0427529e2205c9eb610b80667ab8062016406b016800a7889ebe01a84b2810807e2f4983501ade227af92560199ebe01a8096380805a7ab9e2236d84ea5a04097016800a5e09e2101ac0667ab805a7889d4a01a9eb610b80630189b8e2249daa7a7406b788806a6ff8372468406b7889ebe4c2806a0024067016800a7888886019807e2f480da12c8e520ef8452765809602940db0168066002807e2219b8e21e9e9e78880967af80da7ad8b9a0439dd2049974a1f995de765852e6ff824295b410f00280660259ebe0168bd201f9e2213a9912041c3be6ff8452468409701680662f4800a01f9e2214a9dd213a9835019c05a221a5fa6e3887a7a780660029e2257d906e400816e05f9bfe04994a901ac462b91405b0029e227ae806a0259eb636f805a7ab8e060419b8e135821e0439ebe5779d9614b9bfe51a823e732410f2e4960657291c6001900205e4107788806a00284127ae9ebe01680963819e227ad8dbe002806a04782324c2807e114ab25016de2201a800a0419ebe577805a76541077ae800a01a80960419b8e11a9e221359eb658191c6400930a01f80b211483d60439bfe07e812205e446b0029e225b99489041c10678884135779d961489dd20ddc4e630441077889ebe4c2824e01f80b21148105025c06a0e0800a2f1a99a11b809614583762fc80da33788a21dea8e2b8c8b8a392af4e293a20217d8f090ddc09601a800a11b8bc601f9a3a68f837637f88a2a3888263278ca62fda8a2bd34377788800a01a846e2f1807e20a8376765981e0f5c0aa5aa437720a80b22ff810e25a8c9d036c82a46b4097788806a002a99a1399dd211ba982601406b7ae9e2275284d20369eae05c9eb601a9b8e018c21e018a25651e406b7529e2205c9eb610b80da3819eba7ab8dc2002806a765852e6ff823251a966a15d847a30996b101add4a78881720368e067ae9eae370800a95484d201a80961439681025ccde9eb8c1101ac00a02c9e227ad842e7ab8dc21348baa7af811eb8791f22f9823247087e61fa810e41991b27a7845a4e78c4679b806a9e0809670e417378883721f1411f7af9eae6ffad1e54440db7ae9e2275284d20369b8e147806205c9d960dc9eb636f842e51ea8fe41b8cb232e90027af9dd205f811e7f041730189e221348baa00283fe4e7906e41c9002472852205c4373bf2800905cc16eb88943e77440db7ae9e2275284d22ea800a01d887e0939e9e01c80da7ad8dbe10b939e0dc90721f991ca5818d027af8cba77499126ff852e76580b204240db75280727ae9e221348baa0149d960ff939e41c91cab889ebe016d0fe644981d014c0b211897b5002de226be8376002805212c84127ab82220169b8e3948cd20369eb611187f605ca04e6ff41730138122b7aa5aa05c40db6be9e220dd800a01484b21049eae0168e520369d9614c80a77afa51e607405b088889270f9e9e0fe87ee01692067ad405b01683fa11a845679b9d9602980de3f88fe641d90fa1e38b362eb83d67b0862e1799e5d104c4b221e88867a79b8e394805a08584127afa51e6ff812205c8ffa7f49ed67ad88ba46844132219b8e21e9e9e4189eb64c280db2ff845674690b5014c00a0dd9afa78880527ab82220369b8e01381823fe8fea1049eb611187f600044130dd9e22104973922ecde22fc8cc6) (packedGroup 6 0x2b08e3605da6429b092293dbd43256f95a2569ac263db43939e695ba5688f3255f95aa3c98c363a483912e9cba657b4fef3c98aca56d88ca3cc898228dac52ae74feb541819256d4b832d78b823a1861d3f9ce266f091dd3bbe0f655f4e534a38aca4b592ce55f88d63c98e9244d8c36290891e26f8e26a8ea05687687860a3a43240e910e1fe87ba1ef95a6994a3ad0c3cf2656c891e2908c360b68aca3b288ca3ccab9e5f989be485922227b9fba0c3a235391e42655c47ff58887fe5464ca30b7a4492edd04e05d4ba73ca8735238c8e2c0348638438175137c86213749bb30da03d220c882a8e48d718295a1220c48611d88162ff81f11ffd44626e956d1fdcf1e2bb8aca0b7a0f648ea0d2843915a6c4a43eb5c476317b85da19e46b735594dd1acc00e16485a651745ab66b84690dec00e53c418f216818e0de452b4f382f9148c7be662445f714a0ad029c00e029444700394c5087c2120879a79086c21a6c543f345d990d0e4cac226f420b30793e105dcac2ae740a78a194e1028c00e507405b51280d6574404f00396da5b496d68a196c5002c00a0009e9292f9cc9002dbfe78895827889afa6ff820a000800a003804e1ff9d960169eae3fea47213d82625259f52523405b0139a3a3feaaba91c88d67a4888225e40036be9e22000843e30b40571f98ca1000c00201685220159bfe0e4a90e7afae46380824602890667a440a34959e21015c0020169e226be8056560407313a9fcd015c20a0288d9e002800e0138de63789eae7ad87f60158fee42485aa14984b2a179dd1000c0027af845e01c400301c83fa0168d9e78885226be800a003804e3798de20c19eae7ad86b29b182221fd84861da8e460298e5216a908e3fa800101cc05a7889afa6ff95826ff9e2208280727ad83fa367800a003804e3799eae1fd817677484f66e3adea3fb90922e385a905ddbfe037c52678840730138de205d405b78885226be80727ad844601680dea439ebe36c9545016c04e14880de0fc9ebe7889afa01c9eb6111852a085805a6e3452b788804e0fc9ebe36c8446002800e14a9dd2b6d8e4612c86b675243f30c186b22e98759037de226ff95827889bfe148804e3318c0a1498d8a0fc9e9101cc5220379ebe01c845f788804e7e8925501cdebe01c9bfd037de2268f9a3a01380de117875a4d487064cd83ce77443f377487064cd40df2ee8bb60fc40570139dee0379b8e0159c3e752452346a9d96788804e1489fa277443931da83921d84ba73318c0a36287060c1484b2e98849391c4eab6d44ef331a07105ce14a05c43f3a6880322ff84ee2ee8c9e2968386331a186a49a2020fc44d31349a8537aee4e99c4bab617800e5c44b9f68482ed2e4ddbe70b89a2773497b2bf8f9a3f9484b7a89af21fc9e95194c116ac98a5a020882d134dace1309ab1080c4d208086511adcb9e0159ff90afc2beb8145d31df878217444d31349b1910acbba10a46536f4820678444d36da82126e044c70099045080c21e0809bf1118dd62042444f103841679a41070419ad66da821a784442b89e8ff1109d9ce63e990101ace46bee405334e8849013d0620029eba003806a0149e2210983fa11584527ad9afa36f842a0dd9b8e135821616a908a3fda7d66ff804e78882167ae84d66d3442b7ae805241884261159eb62e4806a7888dbe1149afa11383fa002800e7af842a1da875a14d9bfe02990666e381fa09184d616a9eae42387f646c97b110ac05241884261159eb67ae8df67888dbe05d9bfe0ea800a003955a6b984d6526958a6e34427418806a649906201a9ebe01c9bfe7ff8b62b5141777af807314d9e21014c06a0148cde9ea405301c805278890627af817614785367a49bfe029ab6d05dc06a7889ebe14d910901cdd4a7ae9e22134806a002800e556851e04e8d96002800e7529eba78884d2556851e4189ebe14d9e926ff80a673240537529eba78884d201a90626499ebe014807254a851e14d9e926ffa99202986521da40730149eba7529e2213499267af8cb236a842610a842e79b9afa7ad999a2ff86b6b8c9e9e01c83b1014dd4a7ae9e221349926002800e556851e7ae9e221348baa002800e7af8daa05d97aa37d8dfeb91887e0149bfe7a79afa08292a105dde2210a842e426406b7ae9a3e68e906201a8d9e05d9e2236f9eb6116c456441417701a8d9e774800a0039eba4189d4a1319e221438dc236f8daa5569eae7ad9ebe05d845e1d68ffa6ffa0321c1af0505dc00a003955a54a842610a9e6e6be999a1adab6101addd2002800e41890fe43e83fa01a84521139e2277c9afa1da875a3fe9bfe0299b8e049821601385aa4228ff605d40a708d906d01ad0fa43f9eba774800a4189d4a1319e22143806a5fb8abe14a9ebe0298dea02c845a1d6a4ae01887065d3a15e5ff40a777483fa7ae84c632e84620299af901ad0627ae9dd243f90fa75284c67888baa402806a3818dea116876a1d682563bb897937ac4863fe86b2))) (q (q (packedGroup 6 0x39a41afb3388a5029cad27d280a6295a3d62c8a87a2ca88fa03981e2a0483561bc874a32081ae50e9436508944e197945106bc0e632088fa29583b213c850623e86ee1488aca0e495f255e81ae31ea35a49d43930b683921559561148d62e8ea95ed141d5220e486ee53f44f329588fa0398c820ec961e1bb87fd0ecd4c653d94de53694ea53c8d563c781ae96e93fa15592163a28a6ab5b8f09078cad20298a562ca9f4a0d781e20ec94324bb9f4a5688a56a1e95a61ef8aea8f595b25358ad22c89c8e55f95ba13c95aa2608a3215f855113cca6e82643b302981e23aa8ad22958b2223ea87a8f59f4a00394de50794da53a87be16998fe0ec92ee53c43b31ce90da43991268c888c23768a62306897d078cad20298a562c888faa1ea3d67d281e23d3a5b683c937a0ec800e50c95a256995b256f957e35587be3ca8e9e3e5923a490a0d244cac1a31e43b353594de53d94ea1ac997d078cad20298a562c888faa1ea3d67d281e200395ba50c95a25698f2e56f430f3ac86ae3f98f09078d4d653794f253d941e53a85a63558f1ebfb40a702981e2a1e89fe7e08ad224c8b2e0d5a4922149f4a1bbaaa657ea5fd078c0a67d2830e07895ea574944a0ec86f2964951e24196261bb957213c91e50ecc3b21bc96250ecd62a3c78aca7d295d224186ee55c83b29ca977658643b30d58c7a13c951d078c0a61bc83b2029830e141a59250881e288e874a07bad0a70241e30ec80a61bb942a0c38506964942250e9f4a50d80e607889ba511450751486f251385065daa23a0d589b250845079c394510ecc30e02983b288e874a1bc8356924896223e86ee141923255b93d6546450758795ee5488c4e4de43b302983b2964830e5da8ac6039872a7d286f21bb850638d81e21489cee31da52255ba78e55741e39ca87521d281e113ce4ba40c43b30c380a65da8ac67d286f21bb83b21418e3613c950e57c8d4e55844f37d28ac61418e361ca863214884f28a1952513cc2da06b84f118cc72a9ca852331d80d1141d5d657b937a54882de241816692ea2c50ecd76a7d283569ca83b238da0fa58897ce55e44f313c850630d9ce29489ced141d62255b81663c544f357695ce764aff10ecd62e5878ba65754393059859633e9b762219e51078cad27d2a2322588a02078430f7d294da53b80a650794de0c394f60e48f8253a4393537941e96494c606b9f4a53689069ca89621d281ee700430f1bc9f4a536890653b94f23c7873653aa72a258874a7b141e33e98fae2a88f4235c99ee2e0a079029cad27d28af602981e20c3816e24c8852a1e8b2e9249f0a27d89fe2809f820cc83228988f6613c430f0c3800e07880a62b49f4a56c95b65688c360e4831200395a656c94321be955a16581666dc81b24f19bd90e4c00e3dba7d10c3d4d60789f4a0c388fa53a941e53694de44f8fdd0c3c1e20298ad27d294ee53a941e53694de6aa913e1699ee68d1831253d41e30298ad27d2a23234a896229181e221499ed078c0a688c8a027d281e24b3943256d95a25699d5a56f8e8e4fd41e300380a688c8a024a0941e53789e675694f5029cad27d280a6078830eb198932214a49208286fe14187860e495b62b1943256c95a256e8f3218d43935a896ba51996b65ac907a2b086350c3c1e27d283b20e4835e88e94d650c95b656895ba0c395050e4c3b207880a67d28632148943256c95b656e8e520e446337d296a251996b65a98f825ac43b307880a67d2a72a258a2329248a2a1bf818e56d86fe34c820a0d795ba535943238d8ac212c898236780e64b395a256981422ba89061ef82de3c981b255f914a3a4829619f9c1670385f21778606ac79bea6f99baa12b86320ec9bca3308a7919fc0e6bf8aa964fa9afe5d69235078c0a62b481e2b198932a1e8b2e27f835e7e08332003806678a41e300394ee078800e507800e7d294ea5368f8253745235d1853e7578495078c00e258a49253b800e0de94e25078ac219f4143605974614f84965d6a90d029cad22bd80a605b8932a1e8b2e27d89fe0d79f8207881422378cda2ea99aa3d240a70299f4a2ea852261994a21cc9869148cbaa0299f4a56e8f261e5949e617982e610891e14847973c99f4a3a394d62c7820a1e587a641194911e5c79635f5047417927935fd82a35f983d2c7cacaae7922256c8b1e5684bab029896256e95b69249045029cad22bd80a62ea816e24ca87a2cb89f627f835e7e081e205099aa2378cda3d24bab029800e53c906e3c78baa53aa2a25074bab0038baa51b9122413506f00394f5029c962924800e53c94f602994ed419c00e53b50633ca86e1413c5a6bfb50473c98eca0828176485a14294395bd35fcd7ea31503b0b89bb12efcc365a449f318294d918ece362ef463730d891e444455306c8d5ebe2912a44e91328a09086ba8855218d863a27c45072268506227500b58fa47a5a34ffb5d7800e5924ff70b89a313fccf262608ac205d8ff233baca64854ff33c98982) (packedGroup 6 0x22bd31a45f47cb1bb95b639c8eaa1b1a0520ea86ee0b78f262af877645e917e430a0d28439b1290c97a23d64777b0a8a3a56846eb02982391a8c0a6539409f1ba80a6027823b00394e5050c496050974614f981608ea7d61a841e325a81e11baceca057809e0f4c0a656b41871a4a155027c1860278379061c09e3b2815e56e409f061809e3b2815e003827253143cb87294d9061ec5646490ee45fa10e0278eca05780a6b9eac821bf82ba1c382ca1258ec21d883a6061ae8d0e9c00e5384187b15919243b83a60e1800e061a30653243a70039bfa84693610aec00e534409f3b2815e02794d5061cec21c383aa1aa9fe6249a58616f85c20619746820853e9f5a9d22a2ab0e144409fb15917a45fa0d284390c290388ae2b98abab15917a1dd917e834a4320b782fe01790c242aa32638c8e2a3c983e29038eca057891a5568a3e18a8e921baaea21b885b232e8126b86901a4098b4a3ed906a2f883d21f2809e0ae83ca0e983f645595320ea99711ddc776261863509cdbb609c464725a9bbd0f2ce921a583ca19149b32608ac2456497fa179a4a2888b3d254ccfa123856676b9196794491b12c815e1bf48830c2af6d1ffc12a1f047af2b2897d180caca701ac5510ac69679e41a7af6ad11057c6ee05781a653342f33898e360bc9769069c1a605786ee531870a1aca77d0d0cabaae3922a8688b0e2c2892224294da507a23e53741a705780a653994ee53c82e2b15aebe45e415f1bb80a605781a655d95720d094fe0d39bce48386be3f695550d0c91a55a425f20e954d069c1a605786ee09795220d38881097c1a602996125898a3eb6b917a7eea1c25668ec21c190c23e98f1abaa41a705781a6097842a18086ee1eb951e1c29bce4839c720d0848e1af9596a6482aa55247af3c98aca1ff870abaa90ce430a1a2485896a05d8f5a5da8cee1828dfe5428d7aa36950d180c34e0e7951d10ac25e1bb842a3c9891a4c5848e67e95961c187ad10ac74a1ac9bfa24693164fa848e769855a552896a34895c5097c6ee029960e09795160d3870a6f3920e71c83421af958ea64883a550425f0298f260b79bfa1bb860212386e243290ce8819056097a54a563425f4bd9bfa097a9ca55081a207195e22548d7aae28e0237f885e10a46030298f260b792f62b2874a4fa86b212386e276990ce40f8d2270d82fd069c6ee06986025f3951a220c70a71caa6e9df46030298602220891bb15a40e22dedb260641a72b2815e029834e069951e54588b6546490f33e83e1069c0a618086ee1d286b205781a6220d7ce58641a73c9874a1d48aca1bba40eb6c83e25da8cfa0699591180d7ce58243e37d7ac55069cada2628afe3b0adce0698fa62aa8f423d1921e18084da09482360628196174a066a5b83e1180c60618085d669741a72b681a51ffdcae1bb87661ac85ea8a447af6fe86ee1ac93ea3488b7112ad19612a41a71eb8e8286989c6176ab2d057c6ee029815e06995762b2956a55c942a4ab92b6473a40e3c9a32645e917e5da8e26834a10e1828ada6c4a4323d6955e056828e33b891a271ad0e1eb956292e93ea1c294fd069c0a6069944e510944a0e7cf260b78acab15917a45f90c2834a10e6c48f5a13286e1069c15e0298166069960e0b78abeb1ca0d245f9096574860a0e7840a57a890ea7b41a70698abe28f888231ea0d245f8b0e425890e575839e57b41a702996120b781666c4aebe40c415f1bb81a655d956e2b286ee029956a55c942a4aa8ae624891ce28f82de3c9a40e8c990f645e917e460976a38c8e2a33b8cf2834910e1828ada6c4955e056815e30dad2e1e187fa27687c243541a702987fe582961a51181a6473488305988811ffc0a626c87fe51349b30298ca29bd961125fe31645fa0d28439dc922dec56bb1917d220e5f6b1547ff510944ab2eab8d1e9c6eeb3b9a4696147971b08706b73a6a11cdc4b21bf473345c94c91cbd9a2b3b46b3a178b3919fe41e83785f2172a1d9197e4925da46373c9af3d18cd0ce40f8c79155d4ca03594d901bd8c201b98d5154eb3e220452300395b9141de566e584ba77a44f37099cd673b44c31bc971d0e5c2da427a562a5540a7029a78a559835a295839653b800e56d439702995662958a2a280a78a0d4835a259a4922b49f4a13c850600395064b395a20b683963cda262756872e56c87129218f364b392d6708a6524c495a50e5c0a6259a4925598a561418c1e260a78a0d69f4a2b4835228a84f200395062b186fa0e589fe56f8f2a3a382da2bc800e9248ad27d2a50e7cfaa1a48e81a240ca2824569f820bf86e221195a605684c222788b63f49d51141c0a67d28ad2259a4929e2835a0d4956627d8a0228a8a5613c86fa2818af64a094da1418f369219d5a7cb831253a8c364d19de1141d4d653182e253da2aabadaba21a285aea5394d113cc4f2003950656e86fe078819a3fb44f353194e253c86fe0668ff10ecd6ea00398450e4d8620039715078c6fe75d8fd2)) (q (packedGroup 6 0x4a800e53c809e04a872a0ac8eaa16c85aa07841c31b1a58e9078e2607042b32ae800e53a857a7e6825f28b8a3a27c94e1027c12a003809e53b412f0b78f262b986dab6ba17645e917e6069fba43089b20a5829299286e2ba8812eb8582b28db41c328aa175057d47287041430e2a6fe7d9412b0f4812a05786c2050825e45181c216d8706177872d070c12a057814209786ee91586c2826976a0f481c205791461bba4561b0834a4c983c2553434b1bb80a609d8f260d2934653499fa531434b45186c282686ee915834a0f0e4661d293a50d2d2921878d524af41c303481c27249f164d1955675394fd097c6ee91586c28268eaa9e5870a6f38aaab928d7a039a4660e0aeeea2a9c720d280d228184da378a5ed058cab633e9f5e7c5414304a815e1b0a09a5da86ee0f48afe0508706261acee92784962d08bf22a68aa23d19cf61cb8d8e17685de175a37668789fe440a90e2f088ea09799b6029836209484d9050c14204a81621bb81c2029961256395163c9a1a9070c0a655a416304a815e1b0a09a3aa86ee0f4a7961c28f461ac863e03481c2058860693c99f5058c70ab928eaa9e58aaa2a88a8a8dd8f068328a5a2d091ea0d28bc22368899050c12a05786c2826976a1bb83d22bf81421c18986b3ba49e1258bf23528a9a2a88f461cb8d8e17685de8dd9a1e27f83c2440a90e2f088ea23e8ab628b8b0e45e907e430825e13c961e159816113cc5ea2799519097c0d213c4143097812a05786c2826976a28b86ee0f481424c9932e566952253c961e9a182b6608891657babca57541435da8ab628b80a609d89da55b814215c98c5097c12a05786c2826976a3aa86ee0f4a7961c2ade6b92a99618f80d219f85ea097959919fd54620e959118fc70a1d945eb840ab8d070c70ab9286ee3aaa796b798f462aa86c23638bf261e8f063c48606281a1e20d2834e4f184d9050c0d2734412b02995ae07083d202786fe04a80a656d92d64b395321ab85b690781421818ef20d99c4916dd986476412b56e809e0f485b656d8ae60708aba4b294d654c95b254182de17a95aa2608a2e4869f163898e3a38b917a45f91827eea63e834a10e443884690c9b123c889a204a863e5688a5a4f78c1a15cacf69a087ba50c81a293f95a518fc91630f87c21fe45eb2ae862a2668e726068b0aa3545b707083d2125c4965d1a90e14f41c302981c256b45b33219909070c7ca070957e53595060b685aa9ac95a916ac67e8264493245890a12495a1070c5aa1f28eaa0f486fe12c95ba4b492ca55f94d654c8aba07095b264295a20f185b216da8da42595a64f2943116dc2de3c9917a45f90c2843aea200ea1723d685b65eb45b32f88c2a76741c353582de56e8f262ae83d254c957e1bf85aa1f28eaa24995aa28b87a6296865245fa10e85c8e2638b8f0e1a285ea17b83c618f85b207046538c58b0e50c890a124e23e56941c329689820b78f262ae95322b9917a45f907e43090d6314a10e1b8803a211a1723d684922e881c25699f5224b87ce875865284541c315c8a2e4b292d2bbf87ba07081b2308a4a650c829606689aa1e19b211e9c98254c92ca5688c3e15c87a5249ce722938f0e19fc5eebd345cb519890a88f96a516ac7ca3aa83d217292d64b3953216a8c6e315867e83784328778ef21758e2116ad4d60f4953255f92ca56e85ca30687ca02995b216a95aa260a9a60f185721e995a21ee95a6214a1d60db9c5d1eec90a35793f11e9c2de3c98aba2b989162c2aa5645e917e4618cf633c90c218da10e8c8aea21b8a17240d8dda382849232f45ab56c83d256e8eaa39c85f2569860a2938e7226295b256e8aba4b392d65688a3a2458b0a460910e70c844a24991ea1ee85a917ce8d62428aba28e8b0a1ef91824438925172c7ca0f48efe17285f24b592ce55f95328ce95b2a6983c610dc57275e43d310d86aa0f4815e1e989871c18ec29c28f12177ab2d1e9c4363b083d21c1815e3e98f463d086aab739986b9286ee3198c8a2d0a5ce36380221e98a8a029877a1d997d60d847a71bb86aa483853e57e87a603443d326183d1279c2e2ba949bb393a5391f2c09e56d443702987ca26e815e584843638986be826976a2b086ee0298f2685c921643094e6baa956910dc6be82686ee963861e3c1a0ca3198c7e10d80a6539956a563960a87e951526ec0a656b87cb26186be057a09a5da89ba38987ca27995229a39599279c6be826a1065da47cb261815e26e8e261afa09a3aa87ca9e5870a3c689e6b79a77d279d76a2ad8a2e844957526ec98605786be826976a2ad8a2e3aa9d621f2a58e3c1a0ca1878c6631f843626e89da53c95d6548959a434961d276c9da0b889e6b2d94e9279edae45e917e7eea10e870ab8e56449db53197ce54649bb5da8a2e55da6f2b0a44375da8eaa9e5870a2aaa1de0d28046008877aa9ba0320a99ba610d49871f286fd249ca4e91799911f2c6ee53586ee02795ba0ea86ee1f295b61b195aa246df16) (packedGroup 6 0x2ae8d9e0d2ad26b5ca14a568877628e917a606a2ca4308e2e3a6803a5eb445f003927e4a18aba0d2ad721a28d9e3aca14a5368a3ab0aa2ca45e8e963a6a1423e38cb2117434355fa6a628b8a3a0d046530bc86ee027957aba486521d4805e0bc872a1bb80d21ac86ee661867d194c2f21bb809e194957a2aea15e53f46530bc86ee027865255e46b31bb9571194c05e0bc86521bbae9255c46530e486c21bb86525da867f39c8a4e9638f064e88d6d194c6ee28ba6a6555463f692a86116cc4b216c919666f9a0aa1a45b36839a1a67f44ab25a8dfe3808c5681e42f30bc87350fac4b271a91961ec42f30bc809e01041bba9b81ba12740433c994f6baa90ce430a1a240f9216b0a9f1690ca43628a80425da42f312c82f21bf434b485995e48a42f30bc83ea16c82dea528aba540a0f648ea0d28a0a10e418834ab5c43eb01782f212a94d283d923a843ad2638983ea12594ed0fad4d212c86c28328f069638c560fa94ca0f1883a766874a692461f4849449180e756bc844ab0bc805e3c98aba0b784aa180860bbcb8c79180ded250b44ab0b7834ebaa9ed28a0923abe1a8ea35291fe56142f30bc8aba85794c63c9860a661976a1809f150bcc05e12a82f20d3874a68544ab0b782f20d382ca1d28f262ae84aa125af2eb1c944912ac6a6661aed25da85d624642f318784aa0bc8aba8578496595461f12a82f2182e94a17646039019179176da4e54744ab1c084b269442f32ae8392661976a0bca15e12384aa804945512ac4b225a84aa72445b32aea15e53142f328b8f262aeaeaa433a282430a1a248e92162c38f8eb5c88fa3528cee37f405f0bc80a6017809e16c98568c098b116cc0a601782f25c286ee55d98b2027a42662e42f30bc80a6027805e58545230298b950bcc2f2017852202996ae7198be5148c0a60178b960bcc05e02982f258243931b0b03d0bcc6ee01780a655a80a6017a426539405f02782f2017839261b800e5c943930bc805e0e4805e0bc85223ca9bd65ae44c38f8a3150c3ce8e3fd42f3017961e02782f2017962e1bb95760c384c2125ce8e68c8a6a851430f1bba42655d42f3017809e58b805e0c386ee0bc95750c3d98616c42f38f68d5a1238566909923a490ae9e5a7a2824209115017c30e01781a730095b1017c30e0698aba857951a01781a60c386ee12582f2ba497f90bcc05e069830e1bb84963c786a61c0adce53a930e58682de83886020bc94460d39c45125caba8579986546976a7c5917e834872a2ae870212580d20d385cb53a8c7a51144973ac86a62ae82ca29f83468238682a9b80ba125976a7c5917e843ad7213e956d0d0c8d656a430f01783421ab8eb2069830e003a3da2ae923a491a10e868a0ae2c28e2681d94d916de3e22c2430f0d081a62aea15e0c395061bb94c6132c4ca5da85ea53f44cb39c94feae3922a40fa5dab55430f01783421ab8eb20698f1e0b2830e1c086821328a7e0d1a08e02e849616ce65e5da44cb1bb998603481625da44971ab8eb279f8fd64ac430f017834206999860c3a65e4f8430f66186ae3c78aba2b982de3f992ca0c395aa3c18a2a29689827c58c1a85d8b12568917a45f918238e8e2e2688916435a10e44387faa7b8f221ff43430698f1e6f581a612586ee3c78aba8578342547890e53f434313294ce53b8a3e0d044cbba48e45125c1a60b5ee9256d41a7069809e58841a7027906e069805e02782b21bb957aae3922a40f84960b5828e53da61654944971bb957a3ac82ca1c087620b5c5eabd397690acc09e56f41a70278f262ae95be1bb957a2439629017c05e300805e027906e0038ee2534405f0ac8aba12581a60b5805e13284f38579651132e3ce546405f0b586ee2ae805e132a15e58e44cb8f39501017e0f648ea10eae3a47a01796350b5c2d656494ea2aea0f648ea10eb5ca28283486ee0b7906255b834b1329b110b5c6c21bb82d653486ee1b082d690983490b5cf262ae8e9e83da8ca48ea10e82bab8e38994ce83d9246868a316557942a2578a1a3f641a702782d658886ee53d8f26549957a069959d0b5c09e588809e53d86ee0278b023c98aba55e87aeb448cfa17a945248a976a0d3903e2628e7229382d670c8ada4879ce5125c09e12595be16c84f25aca3ce5d845b35d5a3ce5a344f30179009125c09e56c95be3c98aba125968e9748e9e491a8ca86896a218293e29ae89221724497017957d049c652568405f2aea0f648ea10eb5c82de8a0906232e9246868a0d232d8f262b9a6a698482fe0be9f16272890a049805eb86915a40891190f4d7528f396850f0c36673442b302782b2564957e567834a6f0ab8d0d2c6ee55542b302782b20d296223a786ee55baf2253a434b1bb8f262ae834a3a7a0f6a32923a843ab8e1bb9572ae7976a182955d0d2c95255e42b302795be9a98a3e56d412b29a8a66ab0409f02786ea04a41e31b18e6e9aa40cf1ab9601027c12a078809e00394f22ae800e16a941e538857603341e3))))) (q (packedGroup 4 0x19e85c24cb84aaa179a010b5c6ae28182ce832b012bf185de0fb86710a6c4b21ab8eb201782ca1bf8702bb4868217785d6b76a58e3c1a97e00485b100ec29a029809e00e96150a6c29a0b542b334c819a25a8bf50a6c29a00e85210a6c2b20a6803a1bb80a655a80a653982de2b28f1e0299a420bc94ad0acc6ee00e80a655a82b20a6803a029843e5c1830e593443f02982de690960d0acc6ee00e80a655a803a02994e6017803a0e4834e3c782b10e4c6a6c1043434d7800e4ea42f318caea90a6c29a0b5c03a1a8429b003803a029829a0b595ad0a6c4b21bf829a2b2aa1a40c92166c4ad7213582f10b5c0a61bb95690a6c03a01780a612c86fe0b595160d086c2029829a9638f060e48c861d2811679c9e2a6c0843e550429b1b080a6181829a56343931b084b2832863d0d0c6c202982ca1c0a71abb485de175a58e0459aea55042d712c86fe00e805e02982d654542f36319e290b5cf1e0d383920acc0a60b7aeaa7b4a28248ea8ea3e3980e35291fd097d65a003976500ec03a027906e00e86520ac403b00e8aba097a146419425f19482d600ec2f2017803a2ae84e20038f2611794d2097a6a500ec6520bc805e0d094d618a8eb21ab82de4b492ca) (packedGroup 2 0xa6c03a0a682d656e803a1bb849655d42d700e96250a6c03a0a695761bb95b90a6c03a56e82d60a6803a12395223ca82e241890ce8a0905648ea68285e85366e842d701782d61d2848e12c9c6a0fa860696398d10b5c05e0a684b21ab8eb200e80a6b7387660d882d6)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,30115461256),(1,18422732693517),(2,32271071368),(3,33309),(4,23123270279),(11,17418436595857),(14,66157181),(16,8950110313824813),(19,4584540754111664193),(20,4602589653152389794),(21,8741766846042185),(22,8739487532208649),(23,66183357),(24,13288140271263),(25,16518481994268),(26,34022483644),(27,14519710584840),(28,16313001791653),(37,7331287750697489),(39,66975933),(40,37782032),(41,115389),(45,8670640303837831),(51,8989150638325919),(54,8454159951221276),(55,49305103),(56,1990149329748908231127057),(65,14318920863761),(67,66968787),(70,7755158358399115),(71,8316593759345195),(72,4547522253272141852),(73,851991939928610020469538845),(74,82360877),(75,1154672002029752696349),(80,1792762938340823075972),(82,13378805574162973),(87,6485211250179613),(88,4406445479340589),(90,19529362323985),(91,62505679),(92,1178142553401090152407181),(93,26130210419285),(94,8425032591692452),(95,17281260293270),(96,17144231078584),(97,8328098120247),(99,32405543563),(105,63012976),(107,999689238385418141109888026),(110,13079830937238),(112,2356453947414806067809),(120,65391273),(128,14318921390097),(130,33341614144),(134,2562975973163408393),(135,2562979757172204040),(137,1740916379627604210901009),(142,58769473),(151,17480558378014),(156,6764005641454111),(157,7893828882725416),(166,8879474342675008),(171,34142502545),(172,32391902865),(174,47743542),(175,21516592782),(176,17350658477780),(177,7083487600906375),(180,313785000369622240083307742358),(192,55463132701),(208,30115987552),(210,51170310753),(220,2356309764200766459554),(221,32122948237),(222,66123841),(223,4313757697971144749),(228,25952075409),(229,4473853899979281),(231,8606200388125),(232,1206476770632736498602658),(233,55617601),(236,17345007384654),(240,30115200158),(242,32804999196),(243,25280668203),(244,4473633417105293868),(245,17487961642190),(247,15898806407816),(248,4406446555972188),(249,2621404467964677469204),(252,8738942889292345),(256,22295106085),(258,28479629341),(260,1792762621682010100868),(265,7436844632447021),(266,8175434975964713),(268,16036381935657),(269,22309786150),(273,41452062),(274,56732293),(275,8175718295163431),(278,8460290790870693),(280,2301057981426939792516),(282,1163698193149439382459524),(292,3464368808498864704),(293,17077420589),(304,8742565591569),(305,26881365641),(306,1177652469081934177516573),(308,3392699551858055688),(310,16240656586797),(311,1163670469095689225314948),(315,17487022119591),(316,4329023515497117724),(319,595927024367079104310226052),(321,16378089233453),(330,1797122761891474159188506),(332,25277784615),(334,25277582478),(338,8140671397221014),(340,600762653587887262752131208),(341,13766451274249),(353,3393189166697435665),(354,30249679007),(358,4494081046273415825),(362,34290903741),(364,43063341),(365,8742565623881),(366,4494080773812998818),(370,10008873704405037),(372,54625934),(374,8736599012817949),(378,8605126666797),(380,308843015510775397090748309056),(384,17066891172381),(386,2292127782248135185),(391,4472646120349134352),(395,61429293),(397,7444351102927541277),(398,4406376756707881),(400,181051),(401,32408951441),(403,8879403888089212),(406,2051487105161051336359),(407,30253613652),(411,4492387655016061572),(419,16807650333),(429,14173287538204),(437,15487836190879),(439,8606200392733),(456,4476028848825252894),(460,8174341519904796),(461,33873295917),(464,10633460450087438),(469,6803527818886801),(476,16248053276300),(477,12398668673237568),(482,16446948195990),(483,4584540963219796116),(484,1108825956161721212425),(485,8989155074343607),(487,1144938034922790919160972),(497,4548368742997065756),(501,22967492579871),(509,3970494765652799005),(512,12942509889037),(516,1178133185563808069394569),(522,26887657097),(528,16380511984688),(530,8177094331797577),(536,28672831058517),(544,15418970665503),(555,24282714405405),(557,6363489048456085021),(558,8457466018816540),(561,17548210687135),(562,17074698102813),(564,49304081),(567,17210123329178),(568,4584115652721434176),(569,62496963),(572,4294759441364491396),(586,17556950052511),(603,16590974835345),(606,4602095831370792619),(607,17546596925599),(615,49316397),(619,3139339685628973461589),(621,7931137753889297),(622,33619830455),(624,297670047611476882197838130856),(627,8742548290065),(628,8917133973084817),(633,42177157663),(634,4582918962897281553),(644,14318921388049),(669,1097585026463819270525060),(673,34021152444),(702,8142461599575702),(709,13765127221790),(716,4476745499316784),(717,16524813638827),(725,17349986081452),(731,47277457993),(740,4402422315360496170),(741,30115151901),(743,6062590518172298),(747,8460704581505189),(748,16790338068),(749,4406446554917432),(751,3609291587867405340),(763,17141942289079),(768,62971969),(775,33341614109),(777,50690233),(779,50690104),(780,8459665037877777),(785,33750616204),(786,33750622348),(796,2356327849308660257439),(798,19528691235345),(810,1145039672581875997705378),(811,18491455326733),(824,65885839),(825,25953398431),(826,17557486928034),(831,13219822912151),(832,33477200549),(833,8738935480015389),(837,3753619320712995342),(839,34020360849),(851,2292234634722556433),(856,591340036789777664613958),(884,4547522253272170536),(890,2356453844824823001250),(892,8743231962650),(911,2272956331816524533398),(912,30115199134),(936,31998164625),(941,66976429),(942,8562883862291606),(950,51170310711),(951,5851882348365833),(953,31730010267),(954,13767018617481),(955,26276657692224),(958,16243074089005),(972,8740318609730112),(981,34021144731),(983,34291970801),(992,8330244035089),(1002,9914565593133),(1006,17488635880619),(1007,34022746285),(1008,16731107871950),(1011,62490254),(1015,3982991629783569),(1016,34291939501),(1018,8738939933893184),(1022,14594340333598),(1023,4566454888412040328),(1024,49370278),(1025,31451845677),(1027,8283612747749018),(1031,34120982044),(1035,49371299),(1038,8744182496785),(1048,42177680410),(1049,65073217),(1051,66649153),(1052,4566385071173488807),(1053,6627191758605966),(1063,22969371628049),(1064,17413862138508),(1065,8918237780728484),(1070,8812409392309419),(1073,8738248299920924),(1084,8953350863511068),(1095,8530935482505890),(1101,60146389),(1104,49370254),(1105,34288797342),(1112,12943734165542),(1113,31993189518),(1114,8318658068175505),(1115,8954181160300572),(1123,12942115887630),(1127,30120388637),(1128,25276473871),(1129,25814925355),(1130,49368206),(1141,11014211964945),(1152,4583551044503485981),(1154,32397664910),(1155,34273575071),(1159,1192254240421764630403226),(1161,1155123244628941486609),(1172,7050091143659529),(1189,4186390614740639876),(1191,16591643294864),(1193,2300987368115521538184),(1196,4493340454049879174),(1206,8738939930426908),(1207,11060836557152794),(1210,25278109292),(1214,17557485634236),(1216,15969274630217),(1229,32125834919),(1233,45110812),(1236,34154076905),(1244,2338006747253291708578),(1249,8776811893065873),(1252,34291942061),(1253,34022482615),(1263,23123008137),(1266,17555867385489),(1268,8988677405264034),(1271,17143959761079),(1274,8988606929140898),(1275,16853063450141),(1280,4041993195083563047),(1281,2254851861520251706001),(1321,8459655361869841),(1328,8351638709409930),(1359,16794278426),(1369,59093137),(1407,17066901930553),(1432,8948392313233929),(1435,32408981677),(1498,55673428),(1499,923798907987768129549),(1503,4476539328279569),(1505,42191354397),(1525,16247378774161),(1528,33476110869),(1530,10110582437247517),(1540,8777845780099256),(1542,24274774551581),(1570,31168188457),(1571,66450605),(1577,8744158902796),(1586,33344825433),(1587,15766344805012),(1592,17413997955212),(1593,17208512716442),(1594,8776605868591748),(1595,17144228196521),(1597,17417757627532),(1599,32266313244),(1601,15349720881197),(1611,1178151740606210692957338),(1614,17556950868681),(1616,4402985267197192836),(1621,8744182514193),(1626,65389263),(1629,16593392058001),(1632,16588286810769),(1633,65383095),(1641,17419646105773),(1642,34155127023),(1645,31720030253),(1646,4494045933449884328),(1648,7328126363509257),(1650,25277569069),(1653,4349787869238597768),(1654,7825799291424806),(1660,56013681690),(1665,4494080492757932713),(1673,17418832677012),(1675,8606200390685),(1680,17077393946),(1683,17077393949),(1685,8495816744976017),(1686,16589893477001),(1688,16798739132976),(1689,5816436009801861),(1690,17075106320552),(1691,8918855859934362),(1692,16243074615341),(1693,16243074078765),(1719,17415604885675),(1740,7331291516149805),(1742,28503535779),(1744,32408456912),(1745,27971625607),(1749,1140011833899481420864650),(1750,8248834239844517),(1751,34022478017),(1752,61962403),(1764,25545957927),(1771,8988057583333526),(1781,17077690945),(1808,16249254140580),(1813,2292129223619650062),(1822,12938063919633),(1827,17553720438431),(1833,15208520952974),(1847,8456773323751990),(1859,4602449116050058914),(1864,3572702457211719815),(1869,4476193599417873),(1871,34007767712),(1889,8317900673866404),(1909,6626504289096204),(1913,6836920374336134),(1931,34007772831),(1972,17060092442),(2000,33470905517),(2001,8742557216297),(2028,2301077689013241475234),(2034,16593399681705),(2044,8328090238493),(2058,31858956845),(2064,31858968621),(2070,8777844433973413),(2078,8531211309384866),(2123,4584152902461923528),(2138,16248046967441),(2154,16389003807),(2155,33743276172),(2198,4566244470731932834),(2232,6633282055434428457),(2245,24204447857169),(2256,8743643553833),(2261,4477021438360081),(2264,352166043172824761328863296026),(2266,8743777746449),(2268,31977169473),(2273,4439367835573112470),(2277,65389201),(2280,8743643550225),(2284,13286123051117),(2286,27835055761),(2313,17075296797),(2325,34290882731),(2344,17556936153133),(2358,6633563740605292105),(2360,13287466286737),(2374,13457913368848412),(2378,30114135184),(2389,33470896800),(2394,15487834610321),(2398,34276208301),(2412,55617600),(2418,6765311854674463),(2425,55465278065),(2460,4602448914733434018),(2461,32677945038)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (packedGroup 6 0x514942650ba6a60f18a2a676490f28f803a2afa3262c488e31b98e260a388d716b8619153c54e51448cf1c29e9105ac16a1c288af00e9e91200db123c98f5a056a3b11b9c2de6c48f263d688021b9483b22b91cd1ffc11600047cb0d39cb905acb0605a46372b286350f8caba0f847c336788e11eec1362e7466f022866d175ca0e17547b300ea89d1ebc03a38447a70299e6d1d9c5d2a00476329693851d4c03a6ce474b2c1a665004db46004474300e83991cec03ab52472f02987691c6c03aa4246ff5da8ff9060cea606046fb00ea2d51bbc0a62f546eb00ea25d188c03a188461b00e8619189c03a189461700e8615184c03a18446db029a1991acc03a68f422715f82251a8c03a8b7468300e940519fc0ee92546739cf8e3d194c03a4e0463f00e89ad18cc0a642945d727d98ed160ca1664b454700eaa45138c0a67a444c32478fdd121c72a972408700e83b6189808614242bb984959508ac03a350aaee623416b05a96220ae9e2e5648e9e08aa7a6722961908bce263508f7108aef2255b416b0ae8abe00e84c213885821759452248a3164649186405a32205a959e8fa95521af863e0ea822e1218d5e6f8863257c8542151802a76b9d7a054ab8505ae316461a322464901645fa0d2248803a1c082ca05a957aa9e955230ea0163778d4a3578cee57ca9f295c8229160e3e247344e313082ba78b84e258a85d65149b5ea9c89228c58c1a33baa51138cabe1609b5ea9c93527228d5a138856679544c30ae8abe00e834e751b03a130a7368e7863ea8a85ee1a286be9ce8c3a554463f55e848e7748ae26b744c300e834e7518b022af962a909957212886be130857255242d32629c220b4422f248822d18cc3aa1af803a0b78e120a39ab60568d4214745ef24285cb2c995f1160cabe5129d3656544c3565a3da491a1a24909082356954a0f1874206884c22c38a2a16098c9130c8fa066826508bc57e08b42bb0ae961e0ae85220bf959200e96223c785ee97442bb14882ba17295761308abe00e834e1daa5561af85725f1a1465f245cb14882ba07885d62af82fe172857215f942e5099fe21af860748e85ab834a28284385a917bd23a8a085df0b792dd175c57e51445cb15f942916acf1e00e82deba8a0aeb5c86e216b8e2633b848a8d84583262ab5275a44c358b84c2513454fba49449148c03a7884487068a0c6add422f3768dd63068cee121822e147422b08a9662b5444e350a9d3655544ab8bd8741128c03abd842ff00e8ce50aec1e22af82ba58796221728f26bcb42bb9bda42651441e30d3812b00e9cc9017dd4600ec0a6017803a539409f2b8919a465809d00ec0a6017803a1bc8b95027c4a2127a9b205388aa2d4801669b87b5017c03a017809e04a82fe12a90660ae90ea86881e239fa0250aeee7a0ae44ab00e812a3d7809d0daca2e53842ff00e812a017800e1be86f2029a44e73d83664d19c9104ac12a00e805e00386fa533849653d412b04a82fe017800e00e86fa157968504ac2fe017803a1be800e04a94ed0bfc03a017836a027aef61be800e0bf843e16094cd10fc00e53242ff0038f4e1ce90da0bfa142266a37ec1985ee41ba86683d93490dac03a4e5809d0bfd0da43aa1428689f165bfa0f65a542d7a8694c5027c03a017800e1beacc6027873a43690c243aa1a207885aa4198a3e7e68a6629a93461b841e37c583a5027c03a1be805eb31800e1ce90da027a14204a81e2661873a436a14241b8f2a83d9cdd04ac00e1ce90da4308a3e9d49f9a04a9689078d7128f69721027d0da43aa1428689f1694696f1017c03a1bc94d6078803a01786f24b38ce9017c05e00e80a61bc809e0da82de07886fa54182fe0b595590bfc03a34a86f21be955a39993968c7871a0bf8f1a733904a67c84f90bfe1c255f41e300e86f202786fa0789559027c03a2b8805e02986f20d986fa3fa955a541a3ce56f8afe3cda5e265b9f2ea18405f027805e00e86f24b38cea56f42d72af94320b595b5027c03a1bc86fa556809e01782de00e86f21be955a7b4939655f405f00e86f21be955a078805e00e86f21be82de2af955a06995b61238566473917e461a0d28c882fe0568ae212a95a210fab5a5698ceeb2144ab124955a159895e94495a6357a8b233b88a64669ddd078d4329bd81a5017c03a1be81e21bc805e029836e55684aa56f41e3017803a1bc86fa56fa0b2978870ea1781e1017c03a1bc86fa017955912ac97ea18445f153af7e233443f1598d5e84942ab214893ab2181d677941e300e86f21be955a123a5e24b392d639982aa1b181e28dd8f0627f8c668ee8fc289642ab55f955a71d82aa54c409f34194d5017c1a690994d500ec03a0299612027805e00e962d0a6cf2abaa405f017800e00e94f1017c03a0a695ba00e86ee55d805e548959a3caa1a9017c03a1bb957601783eb56694f23ca8e9ebaa8abe433a28240f923a9418f9657b8d4a31e9976513430f53c82f38e796250b5ca3e98a8c79) (packedGroup 6 0x10a3ce543951a2428d569aea8b637241635da816214c962d058c6c228b8f2613296227c581621619579132c6c228b80428f3951a7c584ca161d17a45f90c2834a10e14645337c5917a85080428f3a3da5e5451b00e8abe1808b110b4c2d21f7a3c113fcb6a2dd8d8a23944ab12a9fe1124c38e0e086150eec03a1da434b3689e390becb660b087b10b4c98a63942b32b8a3ba282a2d105cc03a34c819a75d896a3819b4214580ceb8c99d503dca4e39c898a0ac864670c8ada1a08582336a919033c03aacd404301082d23ad8171010c0ce010800e56e8f2603d95b605c803ab1583e245e917e33b90c2834a10e6c4890e056ab361b340f703da44e0b4c0ce0108abe00395b685195bd049dd761e6998103dc0ce010800e56e80f656d803a2c181260b4a83a05c804200e8b068729982ba342d3002920e14f823e0db4127003804203395ba56d8a3e93e95bd03dc04200395b63cca325033c0f60338e6605cae960108abe00395b20b481262c28a2ea3595a90b4ce6600e917a8508eee56f8f3666940f703d80cd070cbc213f40f705cae961abb0620b28eb279f82ca05c80422c08abe00392d656c95be8f6924686881262c28a2e56882d256a40cf010800e56e80ce0be800e010957e4b592ce00e834a56f81c27329e9254c83320f1916203d434b2af800ea15834a28b8a3a90d95aa389a8d50bec00e01095b2033803a2c182fa0ee836e50c857e72643bb003804256e80420038f260b781722af819a12483ba12281521b890ce8688b0a9ae95a250395a90eec1720668eaa3c9804200e8abe00383ba56a8e722b6af4ea358b0a45fa10e3d68cee146ac8617d85f256943bb010800e12481720668f2600e8abe9ae917e843ab063d642fb1c59e91033c04200395ba033800e01092d614c95be3ac86ae3c982de2af834abcba43685282fa38987760a3917aaa78619033c00e01095ba56c86ae0b2803a2c183ba1c388c696185ae161836e50c80cebe4834682389220f681ea2369cbd161c042003817200e8abe124ad9e45e917e430a0d284386e50eec00e01095b22af95be8f6998649195aa8688a2e049cb0a04941730ee817200e91ba0038042556858656e800e0e795b5161c03a010800e556a4a20ee45331ab870e661875291943eb788815a13592ea67243bb00380425568abe56f829a433a626bc842f339c81823c1a99a1ec417301081a600e8b06010800e556800a732836e092825616c9eae78899caa668db6371a85e7bf416b3cda02d03dd07614e405b3cd86e9010c05a0fa83aa08a805a00e86be0ae804258b816a010805a0fa83ba0bc83aa1af803abd88c8a681a9e203d8b623ab846205c801612b864d0fac03a05a805a1af82ba0fa8d1ebbd82fe2af861e14ca7b255e45332afa14618243eb010957600e816a01686be0ae962e0fa83bb00e805a1af82ba010962e1c0873a0bc40d71708eb9016c16a14c805a035a87e0bf8d2e1d1ae963479552514962a567856e0f1869671783ba1d39d650eee9f600eaeae75b85fa46fa759035c05a05a853201080d60ee44a300e86c2bd843bb58b93264cb870a4fa40d700e8b520ee8d269eb405b05a853203582feba584a23e18b022af861eba58b06a7d8e7e3958f8600e8abe851897e4c5931e55283c615b805a9f0a8223cf8c59016c116297805a635ab526af40d716187021288532010816a553944e0bc959a15b83c6513954e34c93e657581160359abe1d1e996a698df5161c5320109f420bc44a314ca4e205a8d1e0108abe566954e128868a1b0962628f9c128b988fa3068e02a65874514cc04216187f6161804205a803a2c1883a20085321f24803ab997c9161c5861b088028e79571200c16a2008d1e00e87c9200c5861a980420fa81691f2cb0620046df9e09e6d161c6de010816a1f28585235c56e781483b34788031238002774ae26127458716187f755da87e55e458700e87f6a1f8d1e0189552514858656747f700e88ce58b47cb8e786df1b7804205a87ca1c2803a58a962e71baa72399a3660cc919645947cb010816a1f295766f795711f2c6de1c0804205a803a2c183ea34787caab994251f2c1667758001182cf863ca86091b7c03a1d64603238a435153ce2623545331c287c9010c0421a986be00e8b060009e22a6183ce7658532774404300e80420aec70a1d6404315382ba05a86021fd80421b747f73c9803a9639e2238985de98ba435180c54e0ae8abe200897e010c7f62af8602484804255e460358a860255c480305a82ba00ea58ebd88e26514834a90d461f50b861e514454f0ae803a18a87021d5873a15386df1b787f70ea883a3c98abe58a834abcb88011b7cf261b7860b2af962a18295710aec03a233816a00e82fe24689522af897e30b82ba554869658a42bb2af8b069e9a6a60ae89ca63288fa2b687f525fd59e8519595254c1fa00e8b0679b8002045a9863219d963c19eb6389841e90d834a55449273c98606942491b0bf803a2c0af62)) (q (packedGroup 6 0x186881251494225139faea86828e485aeb6153a435204c39a204483b39ca0963c18eaebf7481318a861a234883a50b462b018842a0109e2215b9441036d60a22d958d018c12a0368062204a3d60d5862a507481304a80da018835650794f253d94c653a86433c7a36918ad4f253d94c640e94ed10ced9e24894e9018c12a18684320188361182e14653b4433534860a50740db95e861a233a5920368642b19914610c8a56907443318a891a16194d1036e5922bf80da2498a563aaa5a23c49c8278199ea10ca09e6b8807ebf58811249c0da781891a249869653448cf04a88ce0d849271829699246d456518946e1a59c7d243cd5a886a33e95748e358789ce54846e71b9960d1d7c7021d748db8f69659235c0a61d74607186954e54b95522b2860697448b71a583c67f8a706bde923d20ec0a62bd83c679b9d9668e8696ad48a5651244ab35684a9200d4f653a89222aea6111fdd6161b996111f7c1ae58347cb18687691d1c61a1f281ae5ef94761d1a3565f047cb5999672ba496751ecee2eadc47775c1971e1d8d656a5897211d1d73e58c86e65d0472337481ae04846e72b289251b5c2da3a490b1182c3c618245430f18572150469f06b9611049c12645b468353dae9253b464f4319721191ca46112461f029861d190c3820e28d32143462b07b946e59581aaac2461f1c086d5186c03a309460b15b85431509d79178c36272b454346fa996a649dae79585426f840db15c80d9140caa62a3889e1408899177c8ea23b87da821440717885de1018edd17bd4ca509954a55494fa8d5954d178c5de6ae83fe6b245df6b8840674a45337d2896234c8ad284b443b21e9d85103e76653443eba6184390f8e1b2bae439f0799ca10c3c5e287442f322684f6227429b1039d95060d98606041af2c1804217781ad03dc96a00e819aa54ab4662a8d3275d924e03d83aa3819b421e6ae09060e9522628a4e70c8e721b0a1ca3c18182832a7464e387b106fc6a618641af06b81be3b280420a695220c391ce58b917a7eea68206881c69b395ed0a6c1be28f812e266829a22dadad0a6c1ae06f812e010942200e839e04994fd06bc2f20a681be06b8a3eb6b917a7eea1c21d095990bcc29a06f8a3eb6b917a7eea1c204b899a606429b010952200e81be28f8eca04b804222fa3262c48e260a39a2e16b861a1af872106bc1be0a6a3ce58b8b06010803a06ba5290a6c1be010853254881af3c982de2c1812e2b68abe2b9803a0009a3647383e2732917a33b825609281ad06fc12e06f829abd5804204b8b0600e9cca00083620929b8e04983ea55c429b06f82f217b860a58982de04b88be2af961a0a695d28598b09182d62618a812e26688be2af961a6068b0a57445ef010951d0bcef5604b41bf06f82f258a81be0bc80428f3951d0bcc60a8f38042508812e2018b0600e998639c86c20009a3e12480f60bc41bf17b962a17ba3ce010812e2af979a22f81bd17bc5ee182d62e04b88be5768a3a2c497e285d45ef8f3804217b9521180c79a87287622578e4a1e745ef04b804239caf4e872828e2c58b11177c1fa10a45b73a4acf9161c696235412f04b803a2c1804207ea529146c5ee9a1429b8d795950a5c07e01e862506de14a3219fb1058ce66124412f058812e2c18042347842904bc29606d976a0a6812d10ac36204a429b5da87427c5917a7eea1c21824297058829634785310a5c58606dc6c206d81625da80422c1875210a829a451a4660b78a2e9ac82950a6c16206d976a2c1804210a812f0b78a2e9aca3ce58b93324ce812d06dc162010976a0a691461b0803a2c187529198706146842a06d451b7c5917a4308f261779e210a6c0422c1829a10acd1e0d89c6d0a6c6c228b80427c5917a45f90c2834a10e0a6851a548429b01094fe0a6952506dc042548416305881b600e976a7c5917a7ee84ca870839a564429330e842906dc5b65da9f1645e9fba87081620a4a2be4ae92c206d429316d976a7c5917a7eea1c20a48602182d59a9039595180c5b60a4976a7c5917e834917a430a10e1a986024c8932a06d460328ba40e17a851a55c45b70a48162010942200e804216185b61afa63a54794fa17ccc3a62245b78af803a010951e5408b060009e6e1a594fa040876a54282562459ead161d76a0109522010a40e547429305886c200e976a28b816a0a49f1645e9fba870875a0a5c7064ae92c204b959905ac03a39981690a4c03a5da80425488f260a49e2217786427c542931b0803aab641bf5e485b65dc4163058976a8f396224ce933206ddf1645fa0d245e9fba003a6160a58292870803a9a081b606f9e2230b8fc615c90be1a741630109526058976a0109f1645ea1428f6a50e5e445330109421132c0425464163058976a01082de13285327c5917a7ee803a3998a86a9c9b5e549a1c2567a3d227f9352ab3831514ce3ce010a65e54644cba9c8cee6d78c1a5da84ca7c591868c895f2588890a97044cba9c8cee6d78c1a) (packedGroup 6 0x1884f205787de0d6af6615b819a90e8966099826e9dc80aa0ed811115bc062186856d057c54e13c815e18681ae1fd44f305784f2153877515bc3aa021ab1e9eb8546a26819aa2e44f3018861a95a94e605794f2ba494f5057c54e13c815e1f7439b3d08e59057c39a15b854e545856e15384f218685860ea958e0579611161c56e15384f237486d6563456f15381ae13c454f018861a95a44f353b94e6186875a1c194f253483e3b1582fb45e9fba0b3e1c253142873ab981108bc08634e99b9060c1aa06c9645036d36e04b9409018c062722828601880da8af82ce0d581820be951e53b962a06a82da98d8f2a7cf905a89089ee492961a93b8f8e34b822e57a42fb060944908bcd4abb341830188286036a2be0b383560be83e208b81829b9951a8e89f4a5424183588857e7d2818257689322479e3d0f8c3aa18c422f01880da0b382860d58ad68af942251482e23a38df250e893e50d822e3068c365118d2e2528e0508bc0620b380da8af94520a1835650886f63a3a47e275aa1a47d822e3b542fb01886f618680da0b382860d5a2be0be84f20f884036e686ed0f8c3e253e954615395510f8c56e78183e27928c3a3b3951a9b696210f8d9ea2bda87641c8ca63b184028278a5274a83e26b844f3531a6e653d42fb2b59422514942691f8e8e2759f3eb42893e50d8c42b2f8e26a7d944632985f10b3c0da0b380621868702bab40db0a182fa03684f20d5950113cc0da0b384c7534804256342bb58582a301094f5036c2ba03680620a183560a840db0a18362036822b583804253b40db0a183620be84c60ae80621bd861a036855234b8f7216184f208a954113cc04253d860a2ad8e7e5da40db0a183620188d9e13c961653980da22d822b0ea8229154d60a01094e913cca3eb4a804245eab4a53d44c75088463510843b010941d0bec30a01886f618682ba1c987590b3c3620a142bb4e48061014c05283981790a8c61a1c9aead0a4c3fa98e82910a1dd3e018418327a962101ec7062354063186806206084f201e82860ae84c6c05aa7a1c185510a1c07a018861a0ae872e0d5aa7a1c983aa186af5611887aea2585ed01ec0620ae8286a9e870601e9b9a14c407b018828600eaa7a0ae83aa18682ce10e80790a1c2ba0a19b9a0be42870ae82fa0ae8062a548a462b382a219198ce0a1455351388e258b44f306094f10aec1821a794f109fc1ae53c4183018861a0ae818209f8a4688c82cf92499860ea8a462628af61919f4a44da5ae15484f2ade82ce94944f32628626822ab3e96b810a0b3ab79131c0a60d5875d0bfd00e12b427f06082ba09fa57a14c427f01882ba060861e0ea80a6186875a1c1807a1d4839e10e8a560bf8e4e1318612a26827e44780620ea80a62bdb04a1439d123ee81524d644c718680620ae80a606083aa1d6807a10e8e4e1d4861e1c1839e29582febe68af619885be6ab84c60bbab72447850e3ee81522b48aae64d8b4667a443b18680620eaab1e7108546a259f4a10e40870ea861a1898282a269942b348086accb04910ee526acf407b1898616650866a199866201e9ac5060c2ba01884f292486066e681820a8c2a21868062a8a83569248a4626283aa0298af67d2913610e85e2a8e46070ea80a610ea9d5178c3aa1869296adea75eacf428726283aa18686121eba08a0a1ab7a4a544f301883aa0ae80a6186aa2a1d6835613c85e2a25872617bc61a3aaa19e758a525178c61aa8a8356029875a0ea87ae1c98463006802a1868eaa118a19d13cc2ba0bec0620ea861a0beaaca194a8968679f4a949443336e9e1510aeaca325abaaac542ff319ad810aec2ba01883aa186842a0a382fd10acbb21db85ae38986150bfc6121898e2616b868d0aec062186842a00e83aa0ae8c8ab71a9e211e80b210ca4ae0bf836110ccc8a59b42bb5398682186803aa8a82ba0d842831898282185442b178842a13c8702507843248c970110cd41e10a94ea53da3e210c44f350784f25939702190970d13ccaba17b84f25c645ef248ad9e45ea14279d88d9178d4e6507842a20094d110ac06210a870aa9e442b10a9652515857e178442b0d89cae507acf67ee917a10c94a5018c062553842a18aa3d604a862a0d5860695e806217b462b204806222d8812181842a018862a9c681ae00e94765cc81aa1ec800118ac812181a57a01881ae1d197b910ac61a18187223ac842a2958f1204a80620d5881218a88ce53e95468189551233c0625094723018812a181842a1c8835617b4723029839910ac062204842a010947600e80422344607233806204a87220d594ca18180a6b1981ee509972e6ff47b31ec9bfd234cc3278848cf018812a1c8835650994fa551952e9959f4a414953644c891e1f5953a65a89325528ca6a9f9ee51c8c06220488b6018872122dc0425504813532806300e80611e5e702b3d462b2958bee927acee1e58aa247a80e60799f4d018c8d2018454f0b68e8e5df406304a862a0d58062))) (q (q (packedGroup 6 0xe97dd017c07a533800e556805e04b8a4e26280d21de81ae3988ade00e86c28d3aa72a298f561248a167fba201034c05e533800e556807a04ba8e606b407b01e9569017d57201e956a533805e0109ff253f405f017955501ec03a533800e0b580d2732405f533835a01e800e0b3955a01794fd01ec35a533800e01e82cf0b580d101ed4ce0d6937a003955a1a9807a0d2937a0b38e3690d9216a8695790d2c00e5569802a869faebad92160d2435b533800e556806255a434b90d828e16b8e2606f431b6ff83327a4430f7cd83190b3c2ce0b5c2d60c3955abd994290b5c2d653f830ec0095590c3c00e53342d753389b64de42cf5da955a003967d05ec17a06e42bb062885a63d429bb7b9e567bf8dc67bc42930a49e327908da679142930a48dba36b9e4d0a4c34a78d41bb7b68db63709ef505ecdb23719ee9018c0628af81ba0a4817a04bad8e0a68d1e1bc9e220aea3ce17642bb15996210a6c1ba0a6417b018a2be53d829212581ba018817a53b429301494ce01480628af957a06e806204bad8e2af80528afa1460a441bb0b2870201080524d181ba776429b00e8b0694a42930f4980105ee2be0b5406306b94f205e8392018417b1d08291018c29a018812e05e429b3c9829a018976a7c5917e843803a04b81760ae429b00e82ce2c1829a1c0a71aa2087fd0b3c06204b976a00ea7b20b342930188aba0a442cf17a94690aee7b251b40631d0998601886810a6c0621a9803a2ae8b060d8aad216a427f051a7f109ddb4a81fa54d08bc1ee707417b01494cd049c5e60c341230dfa54d021ca3a53640633d381ad014c0860188052347854e584803a018805204981229c69981048c0620148d1e1538086049a57a048861a1fd960d049c052018817a128803a021854e34781260a6417b04880861538062186817a6f386e60ae417b021854e048861a545958e58386d67c797ea09d4127186805200e80621da83aa322817aa78412315394e6021c062014822e021806218680526f3834e01780421538d1e00e84a213194ee53286960494087018805234781ae048808505ec17aa5e41232ae827e048a57a661829304b85a9048c0520188d1e06b8aba53485aa09faf56048976909fc2920188052347827d0a4c0620148d1e06b829295e8762ba480620148d1e95e82a306b94f50a4c0620148d1e06b94d20f894ed08bc03a0ea98a9021c0620148d1e53c40530219c8a02182a208b960e0148062ab88085014c0860a8822e582822e02182a2014a2be0a495420b3806202186f618680521d582a208b951630e80862b78062a8691d235685728d08dce23e8cee1be8aa245a42cf02180528af80621bd861a1d582a208b82920b3976a550951630e8ac62608aee0b68f2a0edaa1a35685728d0923a47488fa4568dce2118cee06698f50a4c0860a8822e585405302182a208b960e02180521bd8062186aa0e1d6834e1c9405302182a208b86f618680520a49609014c61a021805a1d48062a838f361bd83aa0d6a19e095823e0928102174b04a01484290d6c02aa2587ad0a4d58e0a495410b3c0860a8822e53942a3018861a274422f0a880861bd8062186822e1d582ce04bad8e54780860a8822e0b3a3ce04bad8e8af96290b3c2ce72280850b5ed8e0b5422f0a8808608b812e0108abe0d683ca857951d0f2c61a39f84922b786f6a9ca8e62938d3a1deae610d6c12e016962a016861a39f849226686f63d3aa725068d3a4dc422f021806208b82cec0e94c50b3c2a253b422f08b8f860a88086722864d08bc2a202180620b3822e596b03a5c8422f0a880861bda87e3cd86ea5958e66a9c9b5e978822ebd442cf53d830a0218f361ba82ce5da42a30a8a39e0d642a3186806202186f60a8a2be1d595260d6806202182a28af91ce45e9fba0b6831607185c90d6c06202186f618682a21d594c60d680620218a3e53aa50ea86924245e9132ab88b2653294de30e890a355acbebe0a6ba389aa4a0f297690d6c2a20d680850a8c06202185ee0a8a39e010851a54942a353a82a20188086180890a8d085f1180cb2653742a317b82a213c94f517ceae253245ef0218f361ba812e5daa87e0b3df1645e9fba0b345e32afa7365888f6a576451b588959e28f85190b3e2be0b394d113ce2fa531435b8af94f50bec19a2b68601021c03a018861abd88085057c5728b841230be9f15021c0621f2835a048961205780621f2835a021812217885ee018835a661861a5da84f258545ef018835a15045e3018819a186af561d6870617883aa0a645e31618036a2687ad0a6c61a3749e6e0009e22a618299150d202545412306b808701887ca0d694e6178815ebd5976a2ad8062186875a1c187ca0da835a7c5917e31494ea02181225344087bd5976a018861a1d6819a0ea8086161863e3938036a77412315081210b5c2d65da45e316a8aba53c45ab531a15e53d42d77c594f60b59179161d4c2147456f2afa3c913ccac616a923a0ede3da582415f) (packedGroup 6 0x5984a26e3a8aa58785aabbe8c1e2b18c7a40caa1a58844a3029858a54643e758283e61289622014805e05998a654644a3c0b94450f9d60a0f9861e56482de014805ec0b9ed252e43e7582805201780a69ec438f1a6a4010a8c5f23c341e323296f25bd8c365b140931bc80520248bda0ef8016a6a805e07890b667241e31bc80520248bdaa6a81e1024c0520a88bd20ef801642d9fce0249a261bc976a014805e1238b910a8c6f23dc41e3634835906fc19612741b70ea86aa184414b337839d01ec07ac0b964ec0b84a25c1407bc0b807a62d84a25e3407b00eb02e052896a06d834ec0b807a58341b7014805e5e2938a1b081b601e9e22000824a08fa5fa6ff9b26468414b00eb02e014805e5839612545960a1b087560528eda13140db0e381e203686660a883e60a38f1e3a38f8a83e923a389a2825e181bd0f9c2a20368666014805e2b28f1e3a38f8a48ea0d28a0a10e3d682de0f99061078c0da19981e2c0b8541199f02e53940db0a88e8ec0b80da5c24023008879d0bec0220be42d300882d1194c022a1041b700881b5050c02205042ab00882a9137c022137464f0088de911ac02211a44130088411191c02299c45bb00885b90e8c0220e846430088c7118cc02232a462b008911d186c0224ac46170089de5182c02281e4607008867d180c02274345f3008a201160c02216045ef00893e917ac02234345e3008a7e9176c0227db45d3008a48d172c02293545ab008aec9153c022b9f451b0089d71145c0224a9450f008aa8d13fc0229be44fb008a5cd13cc02239744a7008a695127c0229064497008a651124c0228fe442b008a181103c0228b6440b00886a10f8c02283743d3008a2790f2c02287743bb0089f650edc0227c8439f0088b89012c022012438f0e382a201094f20188042103438f06b82a201884f10a8c2a2c0b96150dfc6be0ee434b2d7acb10d0c05269c805d0bdc7e632742ef570982660e890261342d7008987a3518b7a331a67107dc1f603ac0ea4b342af34b805d07dc00e4a0419f3b083860e3870e0b28685064c38a0e0ab46742805d056c50e953805d03ac03a014902d039cb4ea0a40472a2a7d900fc05246540330088f72b938ad6295ae61008d28a01180424a680220f8804601880ea28fa6d24b1402300880321de80e60a39a2638986d201183e20188ade2fa803e17880e9039c03200883e22b78bea05680e64cf415b01180424a640e70f8804601880ea28f80520178022039877a0bda6d20568166428925d011c0ea00c80222b783e22fa80465028e8e036c052bc8805d00fdb2a008c3e2014802200f80da06782ee04a40db00c80e61de87822dd8b5a2b6837d011ddb200cc1920ab800e2df81f62d680da3a18b6a00c93660118c96a309f01011c2ae036819200381f600c80462df8b5a3a1aa320b59e59064c19201142af01181920ab80da4ed80520118b762d68d465f442af0d081f60828e364c741930d2a72a0bb86c903ac1f64c740470d080320ab819203681f6003840a4ed8e364ec403303681f6008804600f80324da936638d80e90d0c1f60368b7e2d68e860c5c03a7b042af0648341079c03a7ae41934a2803a036812e07d93fe49c8b7e2d68e867b040db07d82ae064800e03693fe04b93b1036c19200382ae03683d207983424df93ba47382da45e9fbab9989e20c593ae0f281a248241e703683d20798d1e13f893a03941e701480222dd803e06781e60e741930ab80da0f481f6008804600f80324db936603a93424d781920189f3a4d34193800925a07d9366064a13635288e60918fcd0abc3d20ab9c4e036839d0abcad60ed80db0f4802200f83e2014976a10a80da0ab819e124804200e92660149c7a0174493014802200f819e4d780624d384928f9a6b9124c77a1e088fa638442b0f880e62b583560fdc9322cb43d321383e1079c4a607943b7039894a61ca4760f841e703987821df81e50bbc25208d85d107dc1f601483d20bb80e61de8b761df8b6a2d6893a8ee85d22398d8a2138d4622882360ed41f70f482ee039893a0fdaa6a07d43f74b582ee03983d21dfa3ba003936215e91890f4c2ee0f48d860f843d34bf83d24a292d6201812d0bbc2ee0f8d2d60f4c00e4a243cb496800e49842ef0f28b76014803e1298b5a0bb8d460f442ef00882ee0f284fe0e780e600caeb224b810a00e80010f4c052008803e06783910f2c052008803e06780e61e08b761df84a60f281e761c81e60f488f50f2c73a2dd805200f84a6008819e0178b6a2d680321c083f60f283d2174a6e20cc810aa8483be6cb43d337983910f2c0e624d88e50bbcb7e2e18b5a0bb93d2451870ab9242ef039898e011803e0f2a87e3cd82ee72d43cb00f805212780220678b762d68d460e443b7014805e00c804600f8022a6e84fa2dd8b5a4518d46739439300e83590dfed762278936351435b69d8516017434b039877a1e0af490b5d482014805e158856649b42cf221a351034e152b0a407b)) (q (packedGroup 6 0x896a0068d2a00a8262ae68c4a1a086fa154402b006838225a8d2a0ae800214385ca0138d1e09280ca0f68bde00e91ba00a8aaa1248412317802e12c86aa1c5402b00683da00e91ba25a8d2a000850e032886e0e082ba172804e0928ae20dc86fa3df802a3f4827e0b19fca3238a7633789fa0c9811d0f6c96a0068d2a000850e03283820ae85ca013824a2b8889a011885609f833b00e8f7d09fc38217e85d231784b200b40cb2b886820ef803a011aabd02bc04256b401b000896a0e0801a0d382be099826a02b804f25a80021438382032833a1a084ca3b9401b00085f21668b8e17b896a0e08c0a1cd850e0068a9e098811e1c590ae198827e34284ca3789f9e21c88920f6930216e9dd2875840a013876d09fc59a2e3827d047c76676e9e0a7e7811d17cc0021cd859a2e3853917bc18a0baad4102bc0ae18540cb25a826606280c9166c002166818a00eae3a459459b25a800209886ca380450f022807e09840cb0af9b55006c382000801a062819614680cab8e873645940cb00680ca0e08196146818a35a900609fc73677c40cb065818a000896a0e08b022f4889613288720328d724f485ee0f289920dc8aae00a83266d540cb0e084ca172896a09f80ca1438e01032c00225a83820dc802a03b80ca9759b5509fc96a1158e01006c00225a8262006827e1b4ab9a1a085530408fd109fc67e2b686d2229401b25a8002099834e1cd826201f835a13284521cd8539000c1ca006863e1bd800222584a1006c0022b6801a00e827e08dab9a0d686823f486a67f2427f25a801a00e8dfe1a98ef905cc00e0109855006c1ca07483821bb809a01280022b68fd22f7819a00e827a120835a05ca46a1668cde17c4003000827e00684ca15487ca066885600ead460d64553000827e00684ca25a83be2f18e05132cbd20ef863d09fc96a0e081d218581ca012809a1bb88a200e81ca132400307481ca00083aa0eb838201282e62c0899609f83aa00e835a08d8ef912ccc5eae0400307281d20e0800232283ae1b1804a1208f05000c1ca07483820eb804a1208002154889208da76e12c89c69ca8a5d12cc29e12c4553072803a18f84cb1bd99c9131de0a6de84ba76e44b38948a5d000c1ca18f86f6074896a000837221c84a300e99c9120c60e179a4b10dccb029ed817f0e0804a1858481000cd0a2f483822a88002875a76e32394161f483ca366ad99000c96a1288aa218f83820008de21b28c5e695817e172818a0728261000c96a128803a0e08002172818a07282626c991a9000c63e2f4896a128803a2aa8aa20e08b020dc83ca05f81da69587660ce86e60d387161aa8002672437325a84a22aa8aa22a68a8a2c08c0e0dc818a072889e0558b8eb6644a32a88a8a0228483026889d0dccaaa2a88a8a0e0804a09e84820498fd297fa8be1c98339049c382103812692c427b17d85ce92c417f18287e205f400300e800204c813a4504003224889620c808a3428d2237893760fe88868d48a9a21c8d2a18f8d9e1cb81fa08d824a9db84820dc8c0a1828e0e3878e161e382a600a827a991ab8619e80021c786de0c69e9e7ad87926be41a706b951a1289622069a59215441af06984c6511b02e53a84b206b9609131c4b258781a64f5805112cc1a600e84a2588930601694ea04b960a1b68ad639eaaf212ca48634483d112cc4a2588805a53a812e58286da3958e7a8af95920ad82e24c18d4a1259f4ac0b95e6573902a51140bf02f8049128cf86018d4ea12883e604b806256484b2588a42e7ce93c2587a38258644b312884ca0f944a330096b212884b25d8a3ce13144b330096b201084c506dc4b29b5405f06d805d200c4b280d42d712c82d50d2c4b20d2427f12c827d1ffc4b29dd4023008805d0bec2fa0174587161805d09dc4b209d412312c81211fde16a0174503140805d1f7e772017453314c805d1f2c96e01740f703d805d014c05201740cf033805d1eec4b2915409f12c809d05cc17201747b312c8ee91e7c4b261e418f063805d1e0c4b2679477f12c87b91decfe2017477712c8b551dbc4b2469466f12c866d1d8c4b2950475f623805d18ac62a017475b12c921d166c59a017475712c9b591d4cfbe01747479f0805d004c4b20044743696805d1cec4b26b7472f12ca5e91c9c4b24ef47232c9805d1c2c4b286d470712ca9b11c0d97a01746f712c90b517ac5ea01746f312cadb51bbdd76017454f153805d1b9c4b2b7946d762a805d1b4c4b246546cb12ca9991afc4b2a6b46a712ca51d1a8c4b2988469f12caa6d1a5c4b2304468312c9fcd19fc4b2466466b12c9f75199cd1a01744e7139805d13ac4ea017449b126805d0eac3aa01743bf12c83bd18fcd32017451f147805d144c512017461f34f805d142c50a017461312c8d45162c05e0ea863d150cd4201743df0f7805d066c19a01744c70f981a5128d86600397190f9d4ea58283e6c0b805201784a252d926a52e85aa0b79a4252c44a3c0b805201780a6) (packedGroup 6 0x52d5be56995a23c78e8e71540d39ca80520d740979ca81fabfd40470118402025800e03494f1025c046003a3d653b4047075a3d6100804656d944a589805296493d65474047075ac66029804650c943a014a59207b814a50881c646340478f5a232258a4920608c1e0758a029ca8ad289bac6610080a6025805218f818e56995a256e92e62418e3606c9eaa6fc833207a8fa65cd8045025c1820758ad289bac6625880a602595a656889060529db5025ec6696482ba54381b202542bb06a8097b1981d696481ee05989622b4a26e0299b1a1ec80966f44183075840253594f250780524f581d62b4a26eb198962029a592590945659181ee0608d15075cad291d82ba53584022b4a26e91da252029896292481d60ae95bab1995a654181c6279a44232642bb0298ad289b8962924899e075c6ee3f486d5052cad2258867e0bc814a04e808e3ea414b19f8ad225888a61bda2322948a4604640870219b0605281d50acc69a53b41d70759a8d06fd2da531408702181bd0aac6f613a429315088a109cc042597414b05299c26c1421f5ad804261441af6cf9ce61359cad052d9c208740e32fc8149037ce7264e40d300380de531803a3c9928203894ea06b94d209c94e628f8aba838a146b0e80d238d8ed253d856a538839a1c38ec253283a27a2427300381ae53480e253a80de531803a8bc94f6655a2865079bba53841af00380e253a80de531803a3c986923a4ae7abbc91fa43a94f6538a1a2b1594e66eeac6650794de73281b20c640e300380de5318f266f5a11a53d90de43890ea843a1a2b20ac5653894e62b38a466f1941e06b94d21a480e2536acca1e941af1c384e1037c03a3c982e254f827206ba11a03790d909cc00e0b8872a09c94e60c282aa9568e360a442ab003848600e869ab1e86d50a4cfca53840df0b89fba430a68203786e109fc67e22942231bc8261086cf361d442132bf8cda977420f0838db63709f05083deee081cdaa7bc41131f9811107fc7ea2e6976d075c2120819a81021c20e02141bf6c7822208641bb0f28aad05fcafe19286568769bae18a417b3b0868500bc2ee003802d049cde22cd40876709b1e07f9b6d01ecbd21844003021804e000838205e8bd2331811e2b88f3601e8d8e00e8b8e3018c0a3dd812618385e692c817e178878105fc38205f808a672417f1729d22012417b021803a2e39df1049c1ca17b40870ea8085036d6a615e96e1021c0da0498042535812601094f20e08126010808600094ca05e88bab0e417b04983820108086167ac39021ca3e06e8085049c03a013812600094861de960a1599e21049c126000817a7368cc63638c0a400417b521800205f817a0cd83321e2800a08c835905fc00252191aa3028a9e002417b0728d9605e82360d6417b0e081be0d64127013893a21481d6076853eae191a901ec85224e81d60138ae23cd82b20ba8371013c00200e804e01e893a07688528ee81d687587da1778d8a17b8cc633583722b68fd22289df2066407b0138002364404f0139486000806201e800e010985a049817300e9ebd049cd4a3558ea260e407b000806201e8d4a3a890f1047cbd2200407b0008062521804e01e970e5af857a047893a214a1d65b6891678f411f018857ac07407b04780020189486013807a0e0817205f96ae0498d925a9890a05e9ef228e895e5a8412752196ae018893a076ad1e214a1d604996a206689161cd9ead05ecaba3c7890a05e8b0d05fc11e000838205f8062979917a4368aba2c294dab0aa85ab3681bb0da82fa53b417305c817f52194e5033c19a03341732b68172018417ba45917905cc36a760ae99047c0020189486013807a05c970a5c9811e2b6a65e5be411f521807a000804e05c97260188382356817a066818a1cd817e7af8d9224e88528ee81d687597d60aa89fe047417f2f488027af417b521807a000804e05c80620e081265c9a3725ae4127364a02266aa3bab2187da200862901ed486049872201e800e000806215e8d9243c9e55049c002018807a1648521036c03a049407b036804e00e8ae2000838201e8f763dc8f3a3cf8bd2150800a1b2878211980921b7985101ec0da013985a000806205e819a01e875d05ee4265ab4127150819a1d1807a3dc40db01080d9047c1263f440db01394d5024c6c613e8f0501ecaa22b88f6239f88aa8538fd1013c052024811e013803a1ce404f01e80020c2804e0108d920d380da018411f000807a364834e0c28ae2018804e01080db43c9ce9024c0da074834e0e08092185803a09e8769024c34e047a816024411f000807a014830a0138042364806243c850503dc8a22278bd22158611036c34e036808a69940db0d3837e01483be00e8bd277c407b0d3800224e81da214a3ba07585de0af85ee05f8a1e729404f036807900bc02e5b789025b2402f245890a5b0402b377a8b62c6401b0a4817a36f81b9000c01a1bb800203d8fd1000c01a06686ee000896a098879a1d0401b)))) (q (q (q (packedGroup 6 0x5ac42d30b49efe7be8daa79242d70d9804e0db42d3b7d9e523688dbe795428726e839d04bc6ba04b42372b48b2d083ccd2184417f0839e21024cbbe564406b344806a399809105ac1321a881d201241270498dc210c41277a88dbe784412390e8fd103bc4ae365a779000c00200e80ee05f8122b518125048c05200e850a04982360a140ef1b1816a00e817e0b481221dd879e1c2834a145a16211e80ee03e81da0b342d31b18c8a35c937616e4127000803a0cd817e1b1819a064814a161802600580360b388c611e854e1eb81263d0a89a0b4a3b9000c3820eb851a00042cf92b870e0b283b90aac03a14e42870a1a7d60c180021b1803a11d8232052428706786ba1c3a5860b2849e00e86020aa83460768e1a0eb817e14542133649ef102bc0ae53540a70299402010821105ec70e05e42730f48fb105ec2ca05e42130f1968d083c20213581e5080c03a6e340bf92c841202f8469053c14e7ea41bb0839e527958da678f416314290ba01140c303180c2bf6ab5104fcac28a340d30ec8902034413b3acaf0e2a0893d04bceb22958f11046c3d23e840cb2968f02ab78429022c08a03240a709c97a5023c6c699a406f2b4806e029808e0cd806e029808e056804604ea5de3d184ad023ca5604b8eaa02385fa3c4408f04b81f62f68e4e0298a568e5808e01b9f860c2811a0e785da2fc81620d7411b17682120c9835d043c0a64be406f65a806e29582cd01bca5604b806e0439f4a0468ef6023a39606e813e00381163bd86ae720873106ec6c6046413f2bf811654c917219683e9046c0a6046810e142806e2958ad22c89f863aa808e8e581f62bf8f12129886625e81ba193410f01b8a562b49f863aaa8de023a39607d8afe0438f12129813e0f281bb9d1832e0d7413f0438a563aa8f12007a5de839a161043c5fa04b406f295812e07d810e64c828617e810e295812e07d99320a1a3962a09f86302a1860238a562a08b227d285d617f8e7601b917210f9251046ca563aaa8de04b801e39982d5023c1f60078eaa295805213c808ea3782d5023c05207d8a561eea5928e5812e3aa80a62bf83420d6811a0238bda17e82021df813e3c48c662b481b90cdc17e082412f96886c604b417f3378cc6056412f7d29caa0d39f4a72a801e0298f4604b8a562a28b227e18f462aa8a9a7d2a5a272a86da07d801e0298afe3e6874e05f81620cd417f1d38afe2ee875a89a817e33fa7450d3c01e029a5de47a91ee2eb8b52082433708287122f189c1058cafe0cb820a9d18bc6191412fb9291ee2eb8209016c3360169442014812e00e9e22159801e0f9405b04b9452016944e3c7843a508856e507412f04b80a250ca592118412f0d39422148855e159855a50c81a6509801e510874a0df405b0cd81625148f3600e805a5108ad600f8f79016c162514805a04b941d058c1625078356508834e8f3944283a8369058d41e00394320d5834e0d881620dada4e51243573e1834e10e94420289432007941e90983e50d3c0520cdc0a250c416316a86c2058431b0d7a7920d9430f15c88b90c2c03a68e42fb673990212e99d10b8d76a0e995a900fc03e014803a0b899c90bcc6b653d42e3014803a80a42a32d88b4e29382a10b6db4a1c1a54d0b1c67e1b9a06eb8e42bb3649ecd0aac0fa181849d084cf4608442a307d82a1082e7aa056420319b8051038c38a03841d71368511063d0f2018414b6728509025c00e53740476d2851d007c0468f58402029814a025800e063801e1b594f253b94f6934924a43ba306b1e418f0528096011a3d6100800e53c94f64d594ed007c14a025800e007941d052c01e011a3d62588402c0b865e514941e513a70e51240970078ad202580468f5840254195be56e95b63c794d60b68aca934a0fa48e8e36834a10e14a8209025e25250c401f9ca8096258801e7d280a605241830fc95fe56d414b07e82021ec8a11046d9ce67484be68a401f007809788c80462918531007c09605281fa2b489620299b9a00786a2060a2a60639f4a07e86a297f811a21581d609dc1fa494800e15541d740184d1063c68213288a1060c1fa00786a2029818209d86f2742418307e809600786a20cc8962029810611b818205186a60aa8df5060c1fa1a884c5007c0960c8801e07e9cb1023c35a1cb8159007c962924809607789622148d7607e8ad2060801e063872e1d8808e18c89928b48e1e3838621063c8522b48962029a45a22786f61e88fd274241832148ad225886a27d2a5fd052c3569ca409707e8ad225880962149f4a060805288ca49227f9f82aa98149060c1fa4a7414b1a8a5fd034d6d60039831025c402025977a07e81ee03480462b48962100989289b9c1a2419881034c402025977a8f5814a0348e8e589414b025840254840d310095ee359830e3e44097011a3d67d2809658a95ea57494ee0e5951d025c1fa03489627d281ee01180967da814a1978e36706818224194da5768d4e542418353795f2353950d) (packedGroup 6 0x19f423300f950508ac6d20ab421f00f95bd082c20a342889218b84a1082c33608283f221f869637f420b21f837637f41e329698e9061c42a4f7415320d8685045c4a20cd9cda16c410f3b082ca91140ff0ea867d028d06602840d790e868502bc9461f380ae3b084dd02bca4a03f87a9029df4a1a140a300f95b5024c852987868500ec03e0d7402f24087be30d8a421f5a03e357912e449910e47487fa936878633b87f5000c03e00b94d600f800200b95ba00f80a200b809201b80021a1803a56d803e01b88ca28c89822b28f268ac8e3605d828e069921648a922230d91524578bb626f89a616d8ad21a289de1e1957e231a58618d9c8e1708846226889eabf854670f845612f403b00f809229180a200b806e1a1a23a0d4805aa1e95a600e95b5028c01e024409f00f95b900bc02e00394d21c388ad00bc02e000837900bc09200b83520288576148402f00b86923a4809247ea23a0b8409302488ae05f833204a409302485220f3853614b83ea05c93360ec409301482ca067870e180822a029809e1aa8091029c67e3b0870e0b280ae0298406045882a03b814a08c824a0d140a702b80520678602029a86e2ff8a7208240a7029870e15740af029805206786021c380ae157a86e69a8bfe2f1839d02bc8c61738179029c686014819e180822a3068c4219f809f1aaa58602785e6177409f06782ca1c386aa035854a3b0a72e96185be019864e0ea85ea0fc40930358641014c00a014853e483823e0df405300a802e3b2800a1a180921a48052bb682fa30d8c01024d59215e852100ac03e02b40033cd86ea0e5810e3cd8f4e2bf809200a80020c1805a15f85da027aae9024cf36820839604386863b2815200380a630d8092078818658240a73b280a60be41530e58eca029810e3cd8afe1a1830630d8606150809e1239de1029cf36166914d000c03e3cd83960438f4e00a821e0c1a5de000803e3cda08219f9c760298435043d486054806e1b6810e2f283962b583123cd8afe03a85da344809e0d883d2395a4860ed8c0a1289c3e1ec8ffd08ec03e53541530e5806e00b8ad60c486860be8c360694143247ab4100ecf82069402f419823a00b800219f856a148402f419802e00e806e00a800e53986860258aba9778f423c6a8da45fa10e3d68cee37d860e0f8402f300906601b803a00b802a1a1856e050906500ec23a4f2823a07690663aa86164b88c0215e84f2102815230088f615e89fe2878a0a19c8039185d066003823a14880020c3c03e0c3456f28e941108ec67a419402b003802a53b814301b823900ac02a4194067050801603b402b1a18a3a1a8837a019868a0698e66185891615e8f0633b8c1a00a406700fa5e23cd800e399856e2aca41646490ee1cf8066000830f0c3867d1a8c00e3d794f1180c70e180469b00f87151a1c68600f95a100cce661b180311a1c00e536436f00f836d19fc03e532800e54c459300f86cd14ccdee0d0442f12b847a1fb851d0c1c03e0c142170ef84b210b8591080c52208582010d0c5320d087ee0da467b01b837f00f837d188c03e188466f0548391198d93a35c8d6a10a42ef1009feab47402f00f82ee00b800e5b396e223f9609197c03e1c7465b12886d20cd438b0e0838a0d8465700f8711193c3da0b6464b1b484a118ccaae3d8875900ec03a210462b00e8849049c03a049406b00e8069188c03a390461700eaa41183c03a6d8416300e8161182c03a284460700ea30917fc03a4c0403300e8031064c03a06445f300e87fd161c03a16145ef00e87dd177c03a1b7444f00e844d041c03a04145db00e87790f3c03a0f345d700e9941174c03a1c045bb00e9b3116ac03a6e1420b00e8209166c03a9ba414b00e8149164c03a73e457300e9d8d15bc03a3dd455f00e9e89156c03a6de455700e9d89154c03a6df454f00e9bed14ec03a7a0453300e9e9d14ac03a76f451f00e9e0d146c03a3de451700e9bf1144c03a7a9450f00e9e1d142c03a74e450700e9ab113cc03a78244db00e9a21134c03a7a144c700e9e1512fc03a7ac44bb00e9e6912cc03a75a44af00e9e11129c03a6a1449f00e9b35121c03a75f447b00e9ad511dc03a6fd446300e9dc110fc03a771443b00e9acd10cc03a77d442700e9e610bec03a7ad417f00e9bfd01ec03a01e9cda3328cce64182fa2ab405300e9e6d00fc03a00f805277c870605f440b00e91650edc03a12483b68c24403214ad59056c03a052888605643e700e84250d8c3620f943ff23187ad0acd4d600382b10fcc03a05643eb00e9dd10f9c03a1508159002c03a00243db00ea0410f1c03a810863d0ddc03a05f837677c43bf00ea89278583fe75043b300e9d950ebc03a752404700e80450e9df4a05b996a8089fb50e8ccfa0e6c03a123856676886d2786439700e91b90dfc36e04a437300ea8710dac03a7ab436300ea8510d6c03a730435700e9aa10d3c03a77c434b00e8f710b6c03a0b6434300e9af90cdc03a05f43075828042)) (q (packedGroup 6 0x25980c9030c0c20fb40cb7d29ef2240868500cc032521805900cc01e00b806200a9f4a1a18f8213080a23068c3e04b867d00bc01e06988b22bd801e2b48d5e00a8ec200b82ca00084367238a5290e805a24481b213685121458322b4d402f0038232071806e02881ae027801e22c8f2605f81ee00b868632688be4128862232402b00c802a069408f00080ca3aa8a5a023402b037800e0078029037c0de03a803201b801e01840df03a8032003815e02781a60de84920dfa42e7c7a9c60879fba0b8917a0378b6e1a1415f08a81a503ac032069801e003837a03a805a06581aa028800e0ada4e60df40eb028800e03a840612440eb00c80d300781a500cc03219584e2062403306280d2088805a060809e7d2800e1a1891e05a9fe2356a3a249080a28c8815e19f80ea00c416b0008169060c18a3678182068800201b88be23241a30608222016857e0628d9e00381a202888ca2919f4aa1e821e1a18b320e741a30628a56060822201680d200382e208780eabfe8e721129fe20a783b64909132427839e24c86521a68765060c222016818a0348d9e0038182028806e29582621a18ad290e895608780ea7f8924244c90128c882260e79f52b3c81de068832a0c8a02212a858219fa446324899613f4263088805a0628182028899a03482623898ad2247806e15f800e0878e9e7f88d5a2438f1e4908c3e48991328c8867e0ea909e37586c618982820e78ceeb348771098ca320628182028806e2b2822201680d2003821e7f88f1e48e9242314a10e44c89a63d4909e1e18cee5f6839d060ce360348a363a48eca2b2a4360e8868e19d922a16b868a06091521624223521818b06281bf0108219062c0d2065818a06f919ea71821b003837d06fc1ae02793ee06f80a206b809e2b2ad560a3a0a506fc00e7c79fba45e91ce0df41b73898e36027804e08641af01385d9062c18a065c00e08c418b034a2fe05ac00e08741372558685034c00e0de408704981e501dc08601ac26201640530348061013c04e2b88052196404f19284f60048076013805a2b8838a34a836234d88721b29c3e08886b20c28faa04d9f0e01a86323cd80a2018859669840531468f3e06d834d013c04e014824a0044167154850a133851d014c64a014408b0c78341014c3360d38ae20628339013c1be014818a0b6808a259895e25a804e05982bd022c2be022826a06f860e01481960b1816a06281670598e6606b42c706f82da01486b22b882c60afc1be66d408b06f82da014818a183824e02285e266d82da1ac8ae20b141bf014818a1bd805206280121c9838a0d89c3e17882be9e2862106bc1be00383e9014c1ae1b4afbd013c05201343430c883260ee433b19a85190c4c3b22428375097c6ca004409f53c800e02742030809f4609742af105841e10c84c5042c0aa01f9f4a042422b399834a0ab864e0c484a208a83490c4eef670f42231199c3d032c0ca000420723b88f2217842a0a0420358e800e0d141f3082a1ad063c6563eb41071139a95034c18e00383e1004c106004889207c80d200241330e5800e5b740d307c8132004810608080d20ac8bba088820e225820625c8685088c202004810613d8361080c0120418886041801270f81f206982b20888c6a2fc8686080842d088c2b207c80120888a52295aba9088d56604c420710b831216e82221fb84b614241f304c801204184be1a189760d7864d04cc012041805a034860a04c872e0f640d300488860414013004805a1588521004c1e6041833a118847a06982060498bf2065818a0d08bc2b90888e07c81e604982062fc8cfa183861a39c801212180d2129c56612b43430ce847a0d0868511ec46211e449300a8231121c4928c4447b7d28009118c33a041820a0d0864e1a1835f0aca76e1af433b25a8339088c52a1fb8461041c3361288106088835e0ce81050d7c35e04184b209886a6380435f04186f20988dee0cec96600242030da8db605c4107016820204141672b8866a0ce4107041847a1298486163859605981e60d784b321e8dee25685fe1a143576e783550efc47a0ef84c5121c47a13584a5113c4761fc854d110c0467e88149096c25a4758059081c2063708da6143420708184ad10cc44e15c441f110841e12c441712e843210584850efc7f214742170ef821615c44df12b84c61fa851d12fc53217f42b320d82b1126c1fa00e448f7ef812111fc7ce1a140ef1a780ee126ad45115ca521a1443b9268685032cc8664e8eaa2969c821988e6e0328b6219144377e380010acc62a1a1403f00f82b10b5c03e0b540d300f80d10c6c03e0c6427700f8275060c03e06041bf00f81bd036c03e036440b00f87c50f0c03e0f0425f00f825d101c03e22043eb00f8fe90f8c03e1f043cf00fa4bd0edc03ea35436700f83650ecc03e5a9439f00f95a50e5c03e60e437f00f95ad0dec03e55f437700f96ad0d7c03e5ac434700f97550b1c9960b184e50c4c47a14184b610e430745c847e) (packedGroup 6 0x5a807206a832207381c6103804a09e84820a2a1d2a6480561084073018812a0d982d60ea867e01c8d02028803e310805679e853e16440573408a062808bde026806209383aa1ac81c20158bf2132821e37f40732f7809a018816a04a82d60ea867e0a480723aa8ebe028803e0158c4212e40732f7809a0ea806205a82922b6812a0d9867e093819a1ac830a02d807221682ea0558aae07c826e02182ca0cb91be6b69dfa1069d6d021c30a8e1808501cc09a0c283aa1ac806202d8bde05a829204a836619f824e0668382172846a01c808a031808701a842208781c101cc09a0c283aa1ac806202d8bde05a8ada093819a0bf828e01a40630e0830a026824e04a8bde0ea80de17d85ce03a81e20b58eaa02f836602381a609e8102042819a01aa8e2018808a012885a055807202140bf0d983ce0c881c602f40eb04a82d602683aa03785ce09381020d9819a1ac830a16482ca05e8ec28e180f202580768f18285037c24e04a83660b583aa19f80de00f80ea0f3842503ac102042867e066809a2f7830a0e0806a07ea8e2025806203a808a090885a0558072006a93a0ab42430e0846a104829e3e78241037c3aa093812a0d982d63aa80de0e0809a2f781e2040810a19f819a1ac830a01aa8e201880ea0ae808a11a82ca216815646f82ad037c09a2f781e21ac830a0e081ce071832a012848203742bb026830a28980b603a41c3026830a07042b70e4878a0bf88762b6805aa388019037cf0e0378a250a7c38218f866606983d20f582990a5c0aa044429317e85f687441f3066821e07c428f21e83910a1c01a13282830a681a509dc1a615f869a78a4003000831109bc0020c3426b00082f107fc00207f40db00080d9099c0021024263000901d095c00263f4007000800508ec00208e41832f38181094c4562918169092e4b2092424f0898129092c65207e41430178141091cbd206884e9090c2d237d81a508fc3f2224814900fc00200f40b702d8111006c01a37e81a5032c0ca04e41f331281f218f423304d843907ec85207e422f33b8cfa08b418b05d866e062422f06688a104ec05e04e41fb11f88e907ac1fa07a422b07ea295089c1fa0db405b09b8059088c26601641030408059033c0ce01640630188059066c19a016421f25a8059086c966016420f24e8059081c24601641f7094805907bc24201641df0958059076c24e01640fb03e8059074c35201641cf0748059072c1da01641c7072805906fc24a01641af073805906ac23e016407b0138079067c3860b340f706780f5045c04e045408f24a808d068c04e083419f0138291047c04e04741970138801062c17663d41870138709060c04e184417f013879d05dc04e150416b1f987b5057c7e6329414320f868504ec82e1a1412f2508685049c8161a1410f2068685042c79a1a14103257868503cc81e1a140eb2038685037c80a1a140cf0408685032cc621a140af2098685025c8221a1406303c8685017c7d21a14043296868500ec44608c4033025839d00bd06e087402ba4ca4a9003c5f216140030038002188400f003800219788ad008c0520ae400f034802e003839e01b80a206b809e3c98aca36780020038022306802a2328e3628d817608c89be0c0921500ac002010803a008806e06b809e3c98aca367802a389a0560a3a432410922eb458f5a33b88be0338ca500ac002010803a0088c1a01b80a206b809e00c8029010c06e06b809e0108c1e291ac35010c0a2000800e018402301b80a206b809e367800200380420178022232806338d82320fa879601640232b39fbeaa1894e1a18c36008405f0288f262b2803a253831638d8c1e815828e90c904248b81263d6404301b80a206b809e3c98aca36782de000802a0038e2690d921648a90c2454804223282c22608a368ac89a608c828e1e18796b30a63e016868e1b88846253abbe0fa85ae12282b2017823e0fb82a9010c06e02880022b3804230e8c3619f86861f3831aaa1404301b80a206b809e000802a008803307d803202b868500ce4364859fba3c98aca000800e29089be27ba64a08c402300e8359000c02e000800e0e7400306f80222b48001008c93206f400306f801e000806e018aa82016802a0088686247857e0b286ae3ac9e7e29580322c08042032a05a6788afa037a84e23b40df2a8885e0a1404306f80422cb40cb018868624782ca1ab8eb279f8b026788afaa1386ae23b82062a8885e26e818610a84fa0a582766c1404306f801e000806e018aa82016802a0088686247833213440230b28139000c02a06faa822b489320328ec206780021c380422949f52b3c810e03b810a360899283b83e600840cb06f80a200780627d28932aa0805a00786860e98141010c2ca3b0819e0008a521f3a0baaf4810e2a48bc2264849695d403306f8a8e0fd81be0c984e100bc02e086802e010862100bc8b2003801e00b80620f88d9200c80ca07e81b208b40cb007802e01888b200383e2364805a))) (q (q (packedGroup 6 0x9c0fa228801e18780160028002021935219780ce11b826e0bd9e562fea4ca014401f03e88a200580a6000400b002801703e8092082864a228400b03e801e2bf81920028016088805a07381c6020804a17289960b982b6110888a01e802d005c0fa062801e00281a60278002005870e03383260e880822bf80b2187802e010816a0038f9a3d0802600d85c6023811211c8719005c0fa007800a0698afe0648002005811602c8666187802e222816a0f4814a17b800e262806a7ca802605380660448f420b285c61c684721b1a28a028404302c861e802898a05a401703e800a005809a00340130748235002c0fa86b8192228800a0528cd2000809618783d23e980fa00088a2002814a02580ea86b81a60078afe03385ee0038162009801600d8ada0a98112004819e0ff847203c401303e800200288a2052809686b861e3348061002c0fa062809e069822e228801e000824600480ce01781aa072823601080fa00780ce06a8236002405f00781a603e8222074839a002401303e80ae22882460078192004807e01780a902bca8e03d850102aed42104405f02a81aa071833e012401300780fa01680120748009007c0fa000801e01780ae02e806a06480b218786660f48afe03b85ee00b80ea10b82b26e4845a15540bb03e819202b80b21878666007805e00080ba052802e86b827203084de156855e13481fe14e40bb00780fa02b80b2091819218786660f4805e0008fa603b800e86b8222005816a924836502bc01e03e8115029c4a2025ccd2091818606080b9007c01e188409318f80b1017c05e188400b03e80b218786660648002052802e86b811a02180c2002408703c81a5017c0fa04580b218786660698192000a35201b89f60288c36017814a00b850286b88de0218119017c002069806e0288c368d489f603e8ad204580b2091805e25e886a214808703284de7b98902036405f01b80fa062819202c861e19983d2000808e063815ea2b80de0f740431298916240813100ac39209f80b1006e9b601a400303e801a02c80022228232006800200b823e00a80fa02c861e19981920108afe0f480922a68ce20f2806a021805e02b8096289862230582caa61409301080fa00680b200a861e19980630648119010c01a00a809203e80b218f8061000c02a024801a03e80b218f81a61878666064a1ae029811a0148042084857a00040cf01a8332016404300a809200680fa02c863e00fc052795402b00680fa02c863e0108ad2115803e03a889e2a9885200a80ca04e403f01080d6074845600680fa02c863e1e1810a039a16236480ca01b8142033803d039c0fa006802e17b81f9010c01a03e80b218f804207e81ca188404300680fa0328042033815200ba96608f404303e801a03281a609b867e039802e228a162010a38a02840e703e801a032814a91c8215038cbf285840cb039a6762fc80e285880ca228401b03e801a08288a20f1801a03e820a2288d0a34884a21bc80861d5401b03e81a6043829a03e810e006817e858811e33181fa05281ae401401b03e88a2011839200686821a98085043c1a6013809e33e81e62ee81a2097814903ec19a04a81be00440f314882fa371836903aca822a5889d037cad29248b2208c8a56057a8ae03e84720b085d618940b302c88a1032c02e07540c7240891615e8395030cbf211b82f502fc33604785b102ec37205987ea16a404301080c902dc1a212840b300b8045001ccae001408f3808281022dece78a8db67b14087033806901dcbce2f08019015c05604d805601d812e043800901dc0560438076049802e021887e052814607a80ba0c14087089a83d01dc102015c02e04a805607d887a011405704a8226034823a015821901ccd9e01183f20b481da91c8305015c02e21e887e075848a24c88fa0154063364805205c40571698d9e09580321ef81b2117403b0be8dbe148402f0ea809a2f7830a1e18056094803a17d829205a812204d807200b806200fc03e19f402f0ea859204d85ce17e801e06986b20e0867e12680a2168824a0b28c3a8ed82e208e80320e3891200b81b67b8407301583aa00e801e01b86ae09d801e069806219f823a1678086080403b015801e0698bde02682520ea878601c810a04d8076018867e00f806e08e859e00e8087863802d00fc01e06980a200f8c3a951809e021abee18e86fd01dc05601c8bde026825201d813695140770158072042801e06983aa19f809e3c98076028803e30e8bb60b84087028809e96c826604f4077015801e069823a01b8f260ea867e168802e098afed01cc0560078bde02683aa05a807220e815d01ccbde026816a015801e06983aa01c8e7219f8c3e00f84b901cc05600781a60ea867e30f807208a9b0901cc07201583aa026819a086867e01d811202c82ad01cc05600781a60ea8bde026816a19f8c3e09486b20c2829609b9dfe108803e0a880c1018c21a074848d015c3aa0268bde0e0824e04a867e0d98062) (packedGroup 4 0x805608181de002821e08381020ef8476004852610f401306984ea0b4a47214b8571003c002086810208781a600281de0818016015815a083830691c81f601181760048cee23e81a6003810614d9b0d005c00207d821e04540130ef8db26c3400b000820e087800a33b81a6306821a23e810205d809e038800e004a81a461a3223728d5e036401315e837d003c09e37791e2868a81a04c8d5e143400b000800a015819a311820e087810201183922cd83aa09b815e977803d002cc1a000821e069820e040821a23e804e027856633e8dde47491e2449a1a2a0681321ef8d5e2308a62358400303e800a005801e0008ad22cb802a2f3800e364819613b93520bb802e06a8305003c01e03e80022b4802a2f380128d4a49205b808e094a8e20064003007800a03e8016069800200881ba01d803602dad1e06b802e0034023005801e03e80be00b8042188401f00280fa00588a2007866600980220128d92362840207283c1012c016009808a0694023009800a03e80162b4889e2148021009c0fa03aa1ae2288026052804a2bd8ad242e404b009801e002865e010c01600280fa0108d9217481ca1004043005800a0008036072ad1d00dc1a60149e560319ef1)) (packedGroup 3 0x28ad208c80d200180022479e3e1698239001c00e028800a034813624c8006000400f00280d224c806e09aa91205c400b0938001001cf8200c4003002800208781a6083801205680721b48016000821e002800e004820e069807222183fa0eb80061274017002800208781a6040867e30f82f9004c00a000821e0698102004826e19f8c3e1314013004800208781a6002803a079401300380020878886091801209684520aa401300081ee21e800e0028356040400f000821e0698102005800e0048c3e03f40130038016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s10544 : Store4 := (N (N (N (N (L 3589 13040390673 207763 3589) (L 19499129481 24422941 32250060816 19499129481) (L 15967659052168 33483510503 32271032416 15967659052168) (L 16929735402662 65399509 12254091698212 16929735402662)) (N (L 9703941 8459670569717904 215971 9703941) (L 21247108234 24202299619416 58801248 21247108234) (L 6588484109 62773995 11703821554696 6588484109) (L 50690733 17144228196536 31720003626 50690733)) (N (L 9808650761 111255 83614 9808650761) (L 18979 118467 33868019756 18979) (L 12865039 66444005 7329775907523598 12865039) (L 55939781 17419644025020 55939781 55939781)) (N (L 6047408653 6237280849675981850 65111672 6047408653) (L 15829951136902 62245541 66158716 15829951136902) (L 21043474088978 12955629020815408 13491876431914 21043474088978) (L 62235277 215325 62235277 62235277))) (N (N (L 83589 59089615 217441 83589) (L 13380115 66437853 25807566864 13380115) (L 23130358922 32407669449 33348972656 23130358922) (L 50688695 8883537143515348 31718430756 50688695)) (N (L 39131781 109141 212349 39131781) (L 7821947101064334 15491736383696 130206 7821947101064334) (L 23264578189 61707947 21511561228 23264578189) (L 25953661601 66976507 61921328 25953661601)) (N (L 11564235426948 25473621 45172268 11564235426948) (L 85667 124579 55667796 85667) (L 29123087 29679183 8388193296097294 29123087) (L 20746823 34291178718 20746823 20746823)) (N (L 20718095 128735 26220253224 20718095) (L 7663276581 61197991 33338486856 7663276581) (L 64320179 32409244369 44646442 64320179) (L 16247379039372 197927 16247379039372 16247379039372))) (N (N (L 99975 32405562063 199017 99975) (L 41758355 49759 93212 41758355) (L 31451858058 33483510473 26893914140 31451858058) (L 33470902967 66973415 12254360133670 33470902967)) (N (L 3936775 7755433910044820 211867 3936775) (L 15277104901262 58983 30108860456 15277104901262) (L 16241060825228 12814822679300140 8314800625960972 16241060825228) (L 35395 26130210416732 54622288 35395)) (N (L 40704651 31765065 100032 40704651) (L 45437605 28625477 66153596 45437605) (L 12868113 17487022118118 31177363476 12868113) (L 102985 209815 102985 102985)) (N (L 10877042234502 128715 28505374804 10877042234502) (L 22726658697 60657319 30118821966 22726658697) (L 49640101 125557 51462212 49640101) (L 32132402831 222127 32132402831 32132402831))) (N (N (L 99987 54891153 218023 99987) (L 79387 114335 45169708 79387) (L 14642600491 8460291869348008 33873262620 14642600491) (L 65368745 16271069753 8315766725174314 65368745)) (N (L 43851399 60999 17068640497680 43851399) (L 30249665169 117443 28499290156 30249665169) (L 25131 32408717997 36724748 25131) (L 104131 34019326653 31189946436 104131)) (N (L 44906123 59093705 55674452 44906123) (L 31052354215 64344805 55672916 31052354215) (L 15179471377 123505 22858981418 15179471377) (L 31327621769 198933 31327621769 31327621769)) (N (L 74257 25475669 23123220496 74257) (L 31317118601 16267907625 32267886676 31317118601) (L 64322213 13096848487663700 11704335356964 64322213) (L 10892382737 203083 10892382737 10892382737)))) (N (N (N (L 9735 15187874321 211297 9735) (L 21647138445 32815645 33323806736 21647138445) (L 15967659051144 33481412297 33344778336 15967659051144) (L 16929735402646 66448101 43016228 16929735402646)) (N (L 18098693 43603 199555 18098693) (L 19528687039508 24202299619408 62995568 19528687039508) (L 14642600485 62248619 49352712 14642600485) (L 66421437 17143959761080 16241715602480 66421437)) (N (L 9293627404848132 126663 99998 9293627404848132) (L 20003 118435 66672684 20003) (L 29123111 34019330733 7330050785432590 29123111) (L 52791941 17418838718652 52791941 52791941)) (N (L 9432437527680004 113355 66160252 9432437527680004) (L 86569 60132005 130240 86569) (L 63794867 12955628752379952 15965777612842 63794867) (L 16247379039428 218397 16247379039428 16247379039428))) (N (N (L 99973 63283919 218465 99973) (L 76309 113365 16518482026512 76309) (L 31452124834 32407669417 66707568 31452124834) (L 48590505 66974455 6274522836128806 48590505)) (N (L 43326085 15725791765 213919 43326085) (L 15277240431766 15491736383648 23129511976 15277240431766) (L 25412586125 121453 16239308101644 25412586125) (L 50690232 66975475 64022576 50690232)) (N (L 13763258682500 31765077 51206188 13763258682500) (L 87715 8530729332999330 58813536 87715) (L 22055 34288819947 11703824700436 22055) (L 27038279 34290130142 27038279 27038279)) (N (L 21378702987 108235 14594745608232 21378702987) (L 6587435529 62770887 33875359816 6587435529) (L 49637029 32408983784 81968 49637029) (L 16247377463436 201009 16247377463436 16247377463436))) (N (N (L 83595 32401366673 207209 83595) (L 41758343 115423 98332 41758343) (L 88621 33483510441 28504533020 88621) (L 33468804777 66973367 49368102 33468804777)) (N (L 10228231 8600134121530516 42803216 10228231) (L 25946308241 6381115388755739682 47798316 25946308241) (L 16243074880652 63298283 11701114131468 16243074880652) (L 38467 26130210412636 60913768 38467)) (N (L 44898955 59093717 52528712 44898955) (L 60117669 28625445 130230 60117669) (L 29647405 16524813913294 11704364717092 29647405) (L 14112033289 198921 14112033289 14112033289)) (N (L 14175577117830 104091 32263471216 14175577117830) (L 31317118629 119401 33340059726 31317118629) (L 49640085 16808995443 60899432 49640085) (L 8389164252632262 204101 8389164252632262 8389164252632262))) (N (N (L 6836920372497540 63292113 209269 6836920372497540) (L 14875 115297 93342 14875) (L 6051088909 8742248285573288 108220 6051088909) (L 33470902953 13237654830239832 15968196153386 33470902953)) (N (L 52240007 111315 17343518406672 52240007) (L 25812090000 117411 30109909036 25812090000) (L 12867087 66446061 49354764 12867087) (L 100933 17419646130396 32810002536 100933)) (N (L 53302923 65389273 58803808 53302923) (L 15829951401634 61196997 58818656 15829951401634) (L 15179469329 15195230769 12254925841450 15179469329) (L 8177644761352328 205077 8177644761352328 8177644761352328)) (N (L 10884489743 32817757 50405392 10884489743) (L 31317117577 6489131342348980264 33341632596 31317117577) (L 64322197 65399539 6274522567693348 64322197) (L 15192072783 212309 15192072783 15192072783)))) (N (N (N (L 69253 15192072721 213345 69253) (L 28089589389 59095765 33860679696 28089589389) (L 87595 33481412265 33881651296 87595) (L 16929735396502 66448085 8315765919867940 16929735396502)) (N (L 37032581 109267 201607 37032581) (L 19528687039500 24202299617360 65092728 19528687039500) (L 14642600461 62772907 27952979976 14642600461) (L 66419373 128635 96304 66419373)) (N (L 9293627406684678 126615 51204136 9293627406684678) (L 26147 120515 98486 26147) (L 25103 8882986311862444 15962004807694 25103) (L 60140229 17557085609182 60140229 60140229)) (N (L 38083205 128733 130243 38083205) (L 14103629349 27577895 28506630216 14103629349) (L 16654588003474 32409246441 16240655521834 16654588003474) (L 15146255222924 220445 15146255222924 15146255222924))) (N (N (L 71303 54894225 220075 71303) (L 18977855382532 66435797 80924 18977855382532) (L 16103487915146 33481411273 66711672 16103487915146) (L 65368759 65400503 12942122177574 65368759)) (N (L 51714693 6128983214411523140 219517 51714693) (L 15277240431758 15491736379552 26887622696 15277240431758) (L 31859235469 16806894187 5992632050796556 31859235469) (L 50690208 66975467 49374258 50690208)) (N (L 3938827 25473609 100022 3938827) (L 91811 28627557 63007856 91811) (L 29120039 34288819943 42018836 29120039) (L 54366919 203659 54366919 54366919)) (N (L 21378702983 128723 17343524698152 21378702983) (L 14105727497 62770855 66687048 14105727497) (L 49637013 32408457424 48316472 49637013) (L 16247379036300 197939 16247379036300 16247379036300))) (N (N (L 99979 59089609 203117 99979) (L 48053911 114383 55617564 48053911) (L 6588487205 8742248285587656 32262643740 6588487205) (L 50688681 64868023 12254897004586 50688681)) (N (L 39654023 8600133718083732 51191824 39654023) (L 30241275537 118501 50419756 30241275537) (L 16243074877580 34019333805 8315212942824460 16243074877580) (L 101059 13378667733375068 61962348 101059)) (N (L 53287563 56994505 54101582 53287563) (L 8033879178167428 30722629 52527176 8033879178167428) (L 12866065 17487022118094 43073572 12866065) (L 5912387943877872708 206089 5912387943877872708 5912387943877872708)) (N (L 14177456430730 128667 37763088 14177456430730) (L 24874667657 16270021193 33876932686 24874667657) (L 64320165 16808995429 61948012 64320165) (L 7825252091006094 214345 7825252091006094 7825252091006094))) (N (N (L 3412485 59089553 203659 3412485) (L 41760403 12391577405141072 98462 41760403) (L 14641550885 8742248285049000 114364 14641550885) (L 26155 17144231350456 49370154 26155)) (N (L 43855495 111303 34142494736 43855495) (L 30107057296 120551 32257400876 30107057296) (L 29123115 34020383405 31712139276 29123115) (L 5840189336398889988 17419646130364 5840189336398889988 5840189336398889988)) (N (L 72205 65385161 58820192 72205) (L 15828072088710 61196965 63012976 15828072088710) (L 10703752284622864 15195218481 12667242704938 10703752284622864) (L 11618137542525962 208149 11618137542525962 11618137542525962)) (N (L 6581131785 25475613 28491950096 6581131785) (L 12667110115464 6489413298765205544 33878505556 12667110115464) (L 16792295131284 66448115 12942121653284 16792295131284) (L 13040393745 217429 13040393745 13040393745)))) (N (N (N (L 71301 54894281 215393 71301) (L 28093784717 115421 66658320 28093784717) (L 23083 33483510501 66699360 23083) (L 16929599868054 64342741 49367076 16929599868054)) (N (L 43324037 108227 211325 43324037) (L 21650814607 30255981217 66141308 21650814607) (L 14641547789 65918635 11703822603276 14641547789) (L 33873296044 64123 51415088 33873296044)) (N (L 9293627406684676 8670640303869078 45111331 9293627406684676) (L 84643 124611 54094926 84643) (L 56881 122479 49355790 56881) (L 8036632260609156 34291182814 8036632260609156 8036632260609156)) (N (L 11839114384516 113307 24471750184 11839114384516) (L 14107824679 62771943 30117249096 14107824679) (L 49640115 32409246417 16790411339818 49640115) (L 16245766850700 202021 16245766850700 16245766850700))) (N (N (L 83591 32401366729 202083 83591) (L 28493292676 129757 45111324 28493292676) (L 16103487915146 33481411241 66713724 16103487915146) (L 25952612009 66973427 22860551206 25952612009)) (N (L 51726981 8600134121530564 221565 51726981) (L 15277240429710 52837 28498241576 15277240429710) (L 16243074880676 16806894125 11288797267980 16243074880676) (L 50688160 129661 49377336 50688160)) (N (L 37558923 31769177 98467 37558923) (L 5263725831013024772 30726757 65105016 5263725831013024772) (L 56875 34288819919 38821908 56875) (L 8106588688450694 205711 8106588688450694 8106588688450694)) (N (L 27824824975 108187 14594746656812 27824824975) (L 24874667685 64868007 28508203086 24874667685) (L 64322227 30729779 96416 64322227) (L 32132931215 210235 32132931215 32132931215))) (N (N (L 83603 63283913 216433 83603) (L 48049799 130783 130076 48049799) (L 6588487181 8742248285587624 33336389660 6588487181) (L 65372857 127609 44589098 65372857)) (N (L 43848327 42567 26222862352 43848327) (L 30249665183 120549 26888671276 30249665183) (L 12867111 63298277 15961736372236 12867111) (L 102083 34023004861 62486638 102083)) (N (L 44899979 65385173 55658068 44899979) (L 10351220159693830 62247653 54100046 10351220159693830) (L 29647377 17487022116046 11704633152550 29647377) (L 5912387943877872648 199949 5912387943877872648 5912387943877872648)) (N (L 14177456430726 8811378329097370 41492496 14177456430726) (L 31321313959 16270021161 30120394836 31321313959) (L 49629845 16808995413 64045172 49629845) (L 8389164117101710 216393 8389164117101710 8389164117101710))) (N (N (L 5509637 63283857 213369 5509637) (L 41760395 12391577405141072 55655508 41760395) (L 14641550861 28628523 9776431897608 14641550861) (L 21594303386650 17144231342264 27961892906 21594303386650)) (N (L 52252295 126681 99868 52252295) (L 15418974878864 124647 33331146796 15418974878864) (L 25127 63298221 11703823127566 25127) (L 11406619796866052 17419646122172 11406619796866052 11406619796866052)) (N (L 3896777227 17072551995592 63014512 3896777227) (L 8104935117636742 62245573 65110136 8104935117636742) (L 91699 12955629021863984 25277579306 91699) (L 106187 212253 106187 106187)) (N (L 10884489737 32815701 30102568976 10884489737) (L 15967659052196 6489413298764681256 66693204 15967659052196) (L 12668992310422 65399525 8315216164049956 12668992310422) (L 15192072777 210267 15192072777 15192072777)))))
set_option maxRecDepth 524288 in
private def p10544 : Prog := (q (q (packedGroup 6 0x1e041cb07287521e483462c08b210d6c0aa0d6433b1708b8206a41cb0d18b861c8871e1d48b9214787820728196226819d072cb922e1871e1c883461d4851e1e08b362d186aa19e879a1df8b320ce8b1a1e08b0a2be81ca23388d20674b4706481be008819d2cdc32a0d54b330ba83552c8c33a2ce4b0b0ce8b35028c41211a405302880512bacaea08f8ad12c0c64a0854af72bd8b022d1822a2c24b0308c823a2c04af72cc8b2a0918af50a5c2720a58b212e0c0120058b891afc5da2e044ab160858a1a943f320686bd04fc35214a41271458449048c4aa0fc40370488036048815e056812604f4bc32e287952efc09e039484b13883c504ec0ae155412304e812205540a709a80a6088443b14384391ffc7fe14a847e12088491ffc4ce13287fe1e34bbb11f878d2ebc50e2eb4bb717a8ae510ec43a1544497127849627b4bb310885512ebc4361544b4f04d850605240ab25c896a2d380a9159c4b603540ab15980a919dc51e19d83c502ac0aa25a8976260897a2618bae22588920cb86031c5878e18087952dec32e1ce40ab25a80aa2d3c16e24c40ab02a85672598b9226141af15981ad02ac91e2d3897225d898202a880a20d8b7a25f4b4f25c86b2247896a14088922258976260893205980aa2028836259874e18387661b8865626183221c6812a0c287962ec873a1768b4d2ecc12a1c683221e5873e17c84ca13884ea12e83c605883de1104baf20b897d2d3c5b62d344ef0dc84ed2eac31e0d54ba713c853d2e8c69e0f94b9f0c8871a2e6c78e1e585f21d0875a1d585ce16c85952d3c8461e34a9f2d384562a7439f0e7848d2e5c09e033439b0e683e516fc38e16f83d12e0c0720704b7f1c587412dec6ee183486319583d5215c7161e248531218789210c61e165454b129854907fc06e07f482b1438b7d200c6261ce47ff12281550ccc6260cc87391fcc12a1c983051fbc3c6016838d014c052033457f16c866a15f87111f7c6561af476f1db84ed1edc3be0f947371c9878d11cc4721cd45e314284a611a447311c83a9152c50a14a453b13d8829107c41e17844031488401116c52214e42c31488549062c18a0b044471118459151c52215143bb21883b91eac8621f744c320087a90eec7fe13041af1fc83b9061c18606b449b148849914fc52214f438312a85160e0477b14b87ed0dfc0460df468706487790f6c1920f640ef06580ed156c1962e0455706586850e3c36a0e341ab06381a906fc19206f41c306481c1084c1960844553149855914ac526155446b149855106ec19206e41b706481b5112c44a11a446311284610fac52a0fa439f0db839d088c196088421706582150f9c52a0f943ef14a83ed1e2c52e1e2479314b87910b2c19a0b2415f14c815d054c532054415714c8155056c532056478f14b878d1e5c52e1e546ab1d487b502dc19602d44b312c86a9180c75a1d5869a18086f61ce416314c816120cc3be0f447ef1c887ed183c5061d842b70ad86c1036c50618340d71498b7900dc0d60368035150c522150482f1bb87e71d387e51fac3fe1b047e310683c51f2c8421fa47bf1f887c91bec6fa1c186951e7c80a21587be052473f14c879d17cc7161cf45e30e68851073c196073438311283810fcc44a17843af17c84a202083920fc83ad206c83220b47cf12087cd0c0c51e19d87750bfc2fe12283011f1c7c620688592e4c7262e1c52e2e14b8f04581451f9c52212784f61f94b8b1c787221654b871d4878d146c70a146877d14ec49e13e8541126c49a0ff85391abc0de1ab4b7b14384361544403126840214f48531a783e5212c52e05584ea1e348471d6875616544671128516119445f11284650e0c3821174817112845d1bfc81a205460f04d8145180c60e18046f71bd86fe16547631d387611a5c6961a6859520ec4ba188874120dc856214482b1d8881f1f680a91fbc5ce1e247e71d885421f6cb7a21446031c5852e18085961d686961e247d321587bd1f3c48a1cf47b714b87161e347af1c587a31c084ae1cf45e3145838211840ef02980ed177c5e2177848d1e7c7261e3479b16b862d1dec5d21de478712e848d0dec47a11f87ed0d8c36211583791d1c7a220d473b1ce847e1d1477b01c81c116ac84a1eb437f0d885aa115837d191c8461f645ff1de84ca1e145d701f848d0f8c1121f9879e1ed81190f6c07206e421b21187d101dc36e01d83e2175839d073c646086400706281ce17f80060b043cf0f684c60f34653063805e17181a9087c82a20e87cd02dc65202d821d159c79a207856503bc64a08640eb03a801a03b4b8302b864608847ef149854e1e284e20f9463b20c87ed18dc63a15a86352dfc52612d85551fdc52610483be0fa413f04f803517fc5ca06b45fb21587f5157c5fe15785f92dec85620246af14a839a0ef840e0fa46ab149842a14385511a1c64a088457b1ab857a1aa466b16c8629067c66a1a1859502ac52212484f215040a302880aa13b4183060819d) (packedGroup 6 0x128880a1f480da04580f1086c19621e420321f88a222a821a23288b220b8201086c3fa23281da080c19623141db13e849e14f880a20d87d20da83721d38b4e1d980ba1458861070c8a22eb817202241af04586e2231850603687be217876106ac36a10f88b22dd8aa21158b71061c36a1c284f1057cb1229e82362d040f30da887221d87e620b86e204988f9039cb3a2d282322da408b0da80160dc802a14380d612c843612984220f1867e03340831cf812a095406b22888aa06180f2005802a008806a02588a6022888a02080e603482aa28f408b022818603c8016008806a02588aa06a83fa232815e162802a160822207680d207081ad076c3361c586620c184aa2ea82de20041af00a8022039858a160820211086a62a18a820a68a91022c18601a88ca06a871612087960cb874222a83fa162858202286261a9408b22980f20058022025858215c863222286d206b406b23287161e588ca1c5852e12e808a06180f212a84ba0da80160db883a188833601a83b506fc0c21e741af0208a4906ac15e22e4187228886a226832201d8885057c8a2221816e20a40470988752011415b0d08269050c4da134848d046c40a11941130e4839606b410320287d22d340931d485c5017c7260c8805e1e34087175839d01dc1660d7406718484ad017c71612e86061d0405701d8161013c15e056848a13a878d011c02a00c8142113403f0598155001c5ae1b28689000c20e2af87022a980022b085a201383a201582ee0118a95000c04e0e887022a9822619481c600f8aba0008a4206f81e22b18ab22ab859a1ad85ca17d8abe20882f20b5821a1918ace2ad86de001400300f8aba1c08aa60008ace0bc8abd00fc7022a982e22af40031c08aa6017822619481c601383a219580662ab81e62ba8ab22b184e61ad87322af855e0bb88262a584c200f8001019c7022a9822619481c601383a201980922a5803e02187a60408ab60b58abd040c11206140931c08aa60bb8abd015c2ee0bc8a962b383620bc8ace1158101013c04e29087022a986560898aea2ac84e62af805606a86522b18ac20e981da25640571c08aa62af82ee07187022a986562ba84e60158abe0bc8ace167804e2908a9600f80922b085be11482d60b88ab62ae81121b7811a1ec87ba06187462ab86f20798545024c03e1c08aa62af82f22b3845602481030f882d62ad40931c08aa62af82f20df8acd013c7022a98656089804e2ba8ab21398abe02481e22ab828229f81022e5409308982f22b386522b082d60bb8ab62a5804611583e20df406b01a8091018c01a0334003021800201880f22e58a7d1c0c23a2b446fb1158ae11b1caee2b987322b645471cc8ac5139ca522958232293446713e8136030879e151407301c80e50e1c70211940cb13984ce10c838603283c91a0c19a06482fd0adc5ee0ad467b0078026039466b0ab88f908fc23e2bc464f0858b021e2461b18c862e1c68785067c0de06745df0c8871a0c1440f141840d165c83618a457b19b8595158c7161e5438f16d838d095c4ea05841ab09581a9062c6be17680ea12a857a1a9873e15b8845061c21a19181861588189031c7721db409b02680c50e7c5de0e74217193821504bc12e0c14607186860621144ef13d862912bc66e1b6446712b8465113c44e13b43d70f583ce0ef844118ec7da1d9462b1d3840f19787650e6c3be103839a0f4868e1f7439b0ef840e0e644170ef84162e8441f0ef841d146c5ea14645fb1d483021be8789142c50a1e345c71de862a19a877516fc5c60e3454317a87e9117cb8e11741ff07f8ad10c0c7520c044c721686fe128442316f83c9106c3be10683d10f9c0c2052437b0de869e10884c613288520f944a312784f615044731f18149111c4a211187fa17e863a20f84710dec69e1088bb20de846918ac5ae18a463715c858218a43b30ec863509ac1a209a467711f84820c146631c98795023c08e08141ff08a8aa9023c1fe025400f002800e038408b0db844e1234003022800202342030cd820117fc49627d40a314380a102bc0ae08445c312d85f1055c12a055441f14b841d0d6c4a60d6426305b87fd082c2be0cf820a09982d6098451b12683fe204881a1b1450b1c8871e21186961e444f3129850a205443f23085ea22942031898201109c43e109446310584270da837219d43f310983720db8ba1087c4f21e7821d0f6c12a0c2435b14284610cec60a21042eb12d87162e641ab16e805606a41f717481b506fc5ba07d804e06a406f07c85d201b81bd0b2c5d206e41870198185087c4922e9418317683d9010c04206041cb0878661067c12a059815d029c0a608541972e1871e0d1819606780320728b920b28b590a5c49e0b083f220441970728196064819a0a58b1609f8b290b4c01200980cd067c7520d185c22e187521e483460d5851a0ca819e0728b8a190864a17f825e0d682d22bd419f1c8871e0ba85fe190819e0ce451b0d1875214645c31478682)) (q (packedGroup 6 0x2989be14088f626e89aa270808e01f40a72888a322448a2e28a819e13f807d026c93a02689c60298989026c9c62eb84360d38176011889e0268989029c662020818a00b409b03c8662020802e03a818101fc5ea101844501ec3c609683c901cc5761648712004406f04d8209010c2e60b6830500ec04200e855a2d282722ce40432d2828a2a3403b0738b6a010806e2d2807207181e60788b6629186b601e80ee29d824a03e82ba1f585aa04e8a8e00e8b4a03e8b6a092809901ec06e0738072077835601b81ce01c81e62d98b6a1b58b4a1ad807a2a381a225a814609289160418a7501ecb6e0a48b4901bc04201b864a029406f01b8b4901ccb4a01081ce070806f0a38b6d010cb6a28e8a3607380421ac806e2d286b62d981e601f406f01086b22ce8b6a0738b0e08e8b4a09786ba1ad896a2d88b6601b81ee0d5406f25a895607481d62d78a4601b83220ec4043073807201e80420778355010c07a01c8b3a0738b0e2d2827a2db80e62ce81c62da823a18f81f20108a45039c0e607a8355039c20605f831e1af8a8d01fc5ba018c06207d40732ce81ce01e807e07981e22d280e6291896a05f82662a381b601c86da2d880fe041891501fcb6a2ce8b0e08e825e25a407b2ce81ce2d2807a06081f901ec24e2d2406317482ca01f8079002c00a01841cf2c98b4a07382562d2417f05f8b49073c2820a181ce2a3407b01e8619072c2161e4404b0128205057c15e11e80a1010c5a6072804103bc25203b42570958b3906dc1b62d2425709b8b25041c1062b7424f06d8b39091c20e247419f28b86ee06741b709e8b6d014c84a0f383c61358051023c9b21bb89bd012c04a02341870898b0629c818606d421b030825507ec2762a341cf04e8b6d06cc72a06c4187073824e2d4402f04a872600b41332ee813103dc80a1f484fa017402b00a818500bc0f600b40e309280e1076c1062e5419f0098a25044c366044412304882f60e041331338132117419b1c6831a1e841930c98801061c50e076415f10487b5050cb020b5815103dc2ce0c3402f1c983d9008c3720084013066801200b818e04782f903ac67218586d9025c02626c4057019812a1c9842a153873e19884ea0158141022c3120d7402727f8096061808a009808a05c89f223e826210d837a03a8b622a380f62d2408b2eb89f1009c9f205c84b21438436035808a11f878e1e584e21d5869a01680860048026108405b1b683c601683d1055c2461424097055819e0d08971007c4b60ba8716086801e1618192004818e1d0863202581f9055c92a067834604d8186055815e10e88fa08289f9067cade067818508ccb020858855082c74e141840e1f183e5067cb4a05c8669061c15627b415f27b816e24f415b13d874e08c415700d8929019c066055410b083815d032c20a0be405f04d83e500dc9b226480ca27f805e14d826a2e4872604d88ae22c89f227e89f61d3831224f812a0c2830600d82be23e84a2046840a201880a204897204287aa1f4881a195833e2d3829e02e82b6056895d017c7261e3875a1d285621a383221a0813613e88b227c8b9e017848219d89ca0c282be0ff849a176880620486f61ea881a1ce833e17982721b040cb032899103cc2461cf40cb26c89fe0c480ca198869e277897224f807603c88f9033c3021c187520618509032c3420d540871998579019c4ea1cf403f10b806500dc72604a853200d819e00f80ca1378085009c0120098342033423f09f82722c7417f09d8b39021c4be021415f0008ac9054c17e05740b308480ae02c815108dc2a22cb41bb1c687ce0c241b706d8b05057c15e06e824e08f41bb297823a29941b72cb823629c405b016838d04bc2fe17681b606e872604b429b0ef87e109ac5fe1258492281425704d850611c860d091c7561d686962f042432e5800a2ef41b306c8309008c36e0118196008869e0fb423318e853d08bc0de013422b1218795088c4fa100421b1c584b617085b21d042030608661076c4120ef87ee20c41c317681ba006855505fc17e090824a08b8afd05fc0e2298822a29a40e308c8246296402b15a856e1a84023008802a038406b01a817d042c2c213d8639027c8e60ab886d01cc09e04283de01c40370598035062c19206241af06185f906ac72619340071908005065c3f201141871188045051c2a225a41272a78b55010c5a601040f30fe846501ac51205d8551011c06a230887e228804606588c9011c04613e88aa22880f212781260fd853e20288361f4806a160857206188c61d3862a18386ee1d988de19583422d380ba09a862e05185ee2d9418722a804604983f607688c5051c8da20b88d5049c0f222f404722e80f222f80460da88b221f835a13c818606b404703c806a005858e00c8572114811e011875e1c484b218d81a9011c8c622888ca144852601140f307088ba21f80f210988c613e81360da882e1f984a222c86e220287d2051811604940f321f88a201a82020868876) (q (packedGroup 6 0x1958419005c01625a82a610c839a26b86920a586560f480b62cf401323d811a26e400b00083461aa89c5001c2a61a48541000c006287800e0018a0e00780020d0800626140030018952004806a001812a008892e04d820e006874e13d860e1d986e20008166243800a00d8a19006c74e213885a1ea86fe0cf84a20af85de28640030898001002c31208985de0cc873a06e82d60b2801a00282120388185008c00e0018a0e0088006287400302c8001008c0220018a15008c022004800600789520d089861c6812a01080560e18025008c0061d384f627183422618052286401f00189c5004c9a6001c03e00a8006004802a008832e2208601004c34208c832e1eb87161e3807613a85621a78046180818e19e82d2013816202a848205486ca2df400700f802a0cb87ae0098342004852e00c804a198873600b800617384da138875a06a805a1a982da0b782d617c81ba11e806206085b60fa801e042800e05e810e054403300c803e00a832e1eb80260d0801214b805e012873600b84da01682da0b781ba01885b6007894e0158945007c0aa007405f00f802a0cb87ae00983420d780aa26689a2015c81e13b403f24e898a004802f00b86620608081005c3fe0fd89aa1ab89ad004c0120c5803e00a8016012c7262de87420b78675005c0121c9803e00a878e1d687560c5868206685620d0860a18980060ce86a6005804a132800e0da835e0a68179012c3420c5806602081da01e80a900fc93a004803e01283161fc82de0c58739012c93a00483161c9812a1fc804206c86820b782c6198873e020875a00f8192066833a1a9836a23880de027812500fc03e26f401300480330038995004c05600a80121b8832a1eb80261c5878e268874a14e4013015802a0ca87ae012873a1f38012182861e24d80261c5878e13a88460588032005836a02b8686047823e04940570d3804b0d0898900fc72e00a803e00389b500fc03e1cb802a270403f00f872e00a893900fc72e00a89261cb882e02584f604d84a220287d205280ba036811620187aa1d3804a19587e61b8802a00f896a017812a00b806e0808056058406f0688316032405f1cb802a262405713a813100fc22600a834d00dc50606f84a100ac34200a891e00a891a00f816600d403f019892100dc8ea0d08246015823500ac34200a803624c8166019896500dc03600a894e0598066268403700a805e01b803e0658166252888200d406f0038942059806d017c02a003805e01c807e2528066267407f01f8946019899901fc49e14184ee21686fe14f83f6022893608b898d01cc94201bc066265405f141802a003816625289420238945014c65e012c63a128403f2b583420d780560b881fd00ac342003806e00a898225d897e224889600d402b01b800e00a890a23f890621a886600dc82e12887e6009880a1b885161f480da045844a0e2815500ac06e00380c200a8a0604d84fa0f987d220282222748122107803627983fa087402b00a84fa127807e01787d2202853e08883fa275841e27a402b0038a0a00a85060308b4e1ef885e003874e22d88ba0d0805200986ee021402b0038a0a22d88ba03083420d48b4e00f807205587c227389e219b87ca0eb896218581a61b686d60128029014c5160d0852e055866e1c3838a205844a11f82e601487961b486c501cc69e08a841500fc12200f807205540871da8056000406f0d0806e260897a1418342003897625f88f22238522102845a12781361d3882e1f9815a201880a20380261ba86e6195865a1f487ca04885162d3896e02e80be17a83d60dd83aa11b81120ee406f003806e2808a1224080f6116407f030808501bc00e01b807e242406f003806e0468a09023c4a21658809021c102128407f23f890613184ed01ec34219881421fc406b089834d016c12e19840572c081c900ac6ce2c08151007ca9a1be8aed003c00e10e817205a8939003c50e12c800e12d856611a80a214a802a04f816e0d188ee246801e253807a0d08931007c0460078a1500ac50e00384b614a817627184b6143846a0158989003c02a01680a211e87f61438412154816e17883be12c834200381da108405b00a805a2868262252405b016802a243826223b405b01a802a016854a0d1816e17884360d0894e251807a24c405b00a807e098806a009804612c83460d0894e1bb805a0218aee086857e25e8bb625b405b2eb8352016407f00a834601f8951021c21a02a407f12c816e2eb8a1e00986ee05b89da28585ea2b9857e2bb407b03082b21978a720f08b51016c50e12c80d610d847e016406b00a892e0988919016c78e1e584e21d5869a0168072021402b14384b2149807a01f808e05784120ef80a215485e201a847611e847e1fd814e2e180c600a408f249807e01e850e12c89ba26f89aa17a89c602489ae26e88f60d2896a0ac80c229b80d20908a8901fc07a035847e22781ae271407b14384b2271809a0de84120ef85e2025834e01e8376) (packedGroup 2 0x3a0038006000834626d400700083462498002001834624e400700180020d1889e03389c5001c0020d1834a25a801200280020d1834a04d84fa25a89ba26f820e0a9845a20288121f4881a05280ba147801626a800614689ae))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10544 : (runProg 5 (evenMask 217) (s10544,get4 s10544 0) p10544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h12 h16 h23 h29 h30 h64 h76 h78 h87 h88 h90 h93 h102 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zu 33 1 [35,37,41] (by decide)
  have Xab:=zu 37 1 [39,53,5] (by decide)
  have Xad:=zl 37 1 [36,39,45,53,5] (by decide)
  have Xae:=zs 35 (by decide)
  have Xaf:=zu 38 1 [34,54,6] (by decide)
  have Xag:=zu 35 1 [39,51,3] (by decide)
  have Xah:=zu 39 0 [38,35,7] (by decide)
  have Xai:=zu 33 1 [35,37,1] (by decide)
  have Xaj:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xal:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xam:=zu 35 0 [33,51,3] (by decide)
  have Xan:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xao:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xap:=zu 39 0 [38,47,55] (by decide)
  have Xaq:=zu 33 1 [37,41,49] (by decide)
  have Xar:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xat:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xau:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xav:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xaw:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xax:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xay:=zu 39 0 [38,47,7] (by decide)
  have Xaz:=zl 33 1 [32,35,41,49,1] (by decide)
  have XaA:=zl 37 1 [36,39,33,53,5] (by decide)
  have XaB:=zl 34 1 [35,32,38,50,2] (by decide)
  have XaC:=zu 38 1 [39,54,6] (by decide)
  have XaD:=zl 35 0 [34,39,43,51,3] (by decide)
  have XaE:=zl 38 1 [36,34,46,54,6] (by decide)
  have XaF:=zl 33 0 [32,37,41,49,1] (by decide)
  have XaG:=zu 36 1 [37,38,44] (by decide)
  have XaH:=zu 39 0 [35,47,55] (by decide)
  have XaJ:=zu 7 1 [6,5,3] (by decide)
  have XaK:=zl 19 1 [18,23,27,3,51] (by decide)
  have XaL:=zl 26 1 [27,24,30,18,58] (by decide)
  have XaN:=zl 12 1 [13,14,8,4,28] (by decide)
  have XaO:=zu 21 0 [23,17,5] (by decide)
  have XaP:=zu 29 1 [31,25,21] (by decide)
  have XaQ:=zu 3 0 [7,19,35] (by decide)
  have XaS:=zu 22 0 [23,18,6] (by decide)
  have XaT:=zu 5 0 [7,13,21] (by decide)
  have XaU:=zl 18 1 [16,22,26,2,50] (by decide)
  have XaV:=zl 24 0 [25,26,16,8,56] (by decide)
  have XaY:=zl 20 1 [21,22,16,28,4] (by decide)
  have XaZ:=zu 27 1 [26,25,31] (by decide)
  have Xbb:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xbc:=zu 21 1 [20,17,5] (by decide)
  have Xbd:=zu 31 1 [29,27,15] (by decide)
  have Xbe:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xbg:=zu 22 0 [23,6,54] (by decide)
  have Xbh:=zu 6 0 [7,22,38] (by decide)
  have Xbi:=zu 19 0 [17,23,27] (by decide)
  have Xbl:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xbm:=zu 27 1 [26,31,59] (by decide)
  have Xbo:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xbp:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xbs:=zu 17 1 [19,21,25] (by decide)
  have Xbt:=zu 23 0 [22,21,7] (by decide)
  have Xbu:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xbv:=zu 19 1 [18,17,3] (by decide)
  have Xbw:=zu 25 1 [27,29,17] (by decide)
  have Xby:=zs 12 (by decide)
  have Xbz:=zu 21 0 [20,23,53] (by decide)
  have XbA:=zu 27 1 [25,19,59] (by decide)
  have XbC:=zu 15 1 [7,31,47] (by decide)
  have XbF:=zu 18 1 [19,26,50] (by decide)
  have XbG:=zu 23 0 [21,7,55] (by decide)
  have XbH:=zs 7 (by decide)
  have XbI:=zu 19 1 [18,3,51] (by decide)
  have XbJ:=zu 25 1 [29,17,57] (by decide)
  have XbL:=zu 7 1 [6,5,15] (by decide)
  have XbM:=zl 19 1 [17,23,27,3,51] (by decide)
  have XbN:=zl 26 1 [27,24,30,10,58] (by decide)
  have XbP:=zl 13 0 [12,15,9,29,45] (by decide)
  have XbQ:=zu 21 0 [23,17,53] (by decide)
  have XbR:=zu 29 1 [31,25,61] (by decide)
  have XbS:=zl 3 0 [2,1,11,19,35] (by decide)
  have XbU:=zu 22 0 [23,18,54] (by decide)
  have XbV:=zl 5 0 [4,7,1,21,37] (by decide)
  have XbW:=zs 19 (by decide)
  have XbX:=zu 24 1 [25,26,56] (by decide)
  have XbZ:=zs 9 (by decide)
  have Xca:=zl 20 1 [21,22,16,28,52] (by decide)
  have Xcb:=zu 27 1 [26,25,19] (by decide)
  have Xcd:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xce:=zu 21 1 [17,29,5] (by decide)
  have Xcf:=zl 31 1 [30,29,27,23,63] (by decide)
  have Xcg:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xci:=zu 6 1 [7,4,14] (by decide)
  have Xcj:=zu 19 0 [17,23,3] (by decide)
  have Xck:=zu 25 1 [24,29,17] (by decide)
  have Xcn:=zs 21 (by decide)
  have Xco:=zu 27 1 [26,19,59] (by decide)
  have Xcq:=zu 15 1 [14,7,31] (by decide)
  have Xcr:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xcu:=zu 17 1 [19,25,49] (by decide)
  have Xcv:=zu 23 0 [22,21,55] (by decide)
  have Xcw:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xcx:=zu 19 1 [18,17,51] (by decide)
  have Xcy:=zu 25 1 [27,29,9] (by decide)
  have Xcz:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XcA:=zu 12 0 [13,28,44] (by decide)
  have XcB:=zu 21 0 [20,17,5] (by decide)
  have XcC:=zu 27 1 [31,19,59] (by decide)
  have XcE:=zl 15 1 [14,13,11,7,31] (by decide)
  have XcF:=zu 22 0 [23,20,6] (by decide)
  have XcG:=zs 33 (by decide)
  have XcI:=zl 18 1 [19,16,22,26,50] (by decide)
  have XcJ:=zu 23 0 [19,7,55] (by decide)
  have XcK:=zu 7 0 [6,23,39] (by decide)
  have XcL:=zu 19 1 [17,3,51] (by decide)
  have XcM:=zu 25 1 [29,9,57] (by decide)
  have XcO:=zu 7 1 [6,5,39] (by decide)
  have XcP:=zs 20 (by decide)
  have XcQ:=zl 26 1 [27,30,18,10,58] (by decide)
  have XcS:=zl 13 0 [12,15,5,29,45] (by decide)
  have XcT:=zu 21 0 [23,5,53] (by decide)
  have XcU:=zu 29 1 [25,21,61] (by decide)
  have XcV:=zl 3 0 [2,7,11,19,35] (by decide)
  have XcX:=zu 5 1 [7,1,37] (by decide)
  have XcY:=zu 19 0 [18,17,51] (by decide)
  have XcZ:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xdb:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xdc:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xdd:=zu 27 1 [26,25,59] (by decide)
  have Xdf:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xdg:=zu 21 1 [29,5,53] (by decide)
  have Xdh:=zl 31 1 [30,29,23,15,63] (by decide)
  have Xdk:=zu 22 0 [20,18,54] (by decide)
  have Xdl:=zu 6 1 [7,2,14] (by decide)
  have Xdm:=zu 19 0 [23,3,51] (by decide)
  have Xdn:=zu 25 1 [24,29,9] (by decide)
  have Xdq:=zu 21 0 [20,23,17] (by decide)
  have Xdr:=zu 27 1 [25,31,19] (by decide)
  have Xdt:=zu 15 1 [14,7,47] (by decide)
  have Xdu:=zl 21 1 [23,17,29,5,53] (by decide)
  have Xdx:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xdy:=zu 23 0 [22,19,7] (by decide)
  have Xdz:=zl 6 1 [7,4,14,22,38] (by decide)
  have XdA:=zu 19 1 [18,27,3] (by decide)
  have XdB:=zu 25 1 [27,17,57] (by decide)
  have XdE:=zu 21 0 [20,17,53] (by decide)
  have XdG:=zl 15 1 [14,13,11,7,47] (by decide)
  have XdH:=zu 22 0 [23,20,54] (by decide)
  have XdI:=zs 5 (by decide)
  have XdJ:=zl 18 1 [19,16,22,2,50] (by decide)
  have XdK:=zl 23 0 [21,19,31,7,55] (by decide)
  have XdL:=zu 7 0 [5,3,23] (by decide)
  have XdM:=zl 19 1 [18,17,23,27,3] (by decide)
  have XdN:=zl 25 1 [24,27,17,9,57] (by decide)
  have XdP:=zu 7 1 [5,15,39] (by decide)
  have XdQ:=zu 20 0 [21,22,28] (by decide)
  have XdR:=zl 26 1 [24,30,18,10,58] (by decide)
  have XdT:=zu 14 1 [15,12,6] (by decide)
  have XdU:=zu 21 0 [17,5,53] (by decide)
  have XdV:=zl 29 1 [28,31,21,13,61] (by decide)
  have XdW:=zl 3 0 [1,7,11,19,35] (by decide)
  have XdY:=zl 5 1 [4,7,1,13,21] (by decide)
  have XdZ:=zu 19 0 [18,27,51] (by decide)
  have Xea:=zu 25 1 [24,27,29] (by decide)
  have Xec:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xed:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xee:=zu 27 1 [26,31,19] (by decide)
  have Xeg:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xeh:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xei:=zl 31 1 [30,27,23,15,63] (by decide)
  have Xek:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xel:=zu 6 1 [7,14,38] (by decide)
  have Xem:=zu 19 1 [18,17,27] (by decide)
  have Xen:=zu 25 1 [24,29,57] (by decide)
  have Xeq:=zu 21 0 [20,23,5] (by decide)
  have Xer:=zu 27 1 [25,31,59] (by decide)
  have Xet:=zu 15 1 [14,31,47] (by decide)
  have Xeu:=zu 22 0 [23,20,18] (by decide)
  have Xex:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xey:=zu 23 0 [22,7,55] (by decide)
  have Xez:=zl 6 1 [7,2,14,22,38] (by decide)
  have XeA:=zu 19 1 [18,27,51] (by decide)
  have XeB:=zu 25 1 [29,17,9] (by decide)
  have XeE:=zu 21 0 [20,5,53] (by decide)
  have XeF:=zl 28 0 [29,24,20,12,60] (by decide)
  have XeH:=zl 15 1 [14,13,7,31,47] (by decide)
  have XeI:=zu 5 0 [4,7,13] (by decide)
  have XeJ:=zl 18 1 [19,16,26,2,50] (by decide)
  have XeK:=zs 24 (by decide)
  have XeL:=zu 7 0 [3,23,39] (by decide)
  have XeM:=zl 19 1 [18,17,23,27,51] (by decide)
  have XeN:=zl 26 1 [27,24,30,18,10] (by decide)
  have XeO:=zu 39 0 [35,47,7] (by decide)
  have XeQ:=zu 51 1 [50,55,59] (by decide)
  have XeR:=zu 57 1 [59,41,25] (by decide)
  have XeS:=zl 39 1 [38,35,47,55,7] (by decide)
  have XeT:=zl 47 0 [46,45,43,63,15] (by decide)
  have XeX:=zu 53 1 [49,61,37] (by decide)
  have XeY:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xfa:=zl 55 0 [54,51,63,39,23] (by decide)
  have Xfb:=zu 39 1 [38,37,47] (by decide)
  have Xfd:=zu 51 1 [49,55,35] (by decide)
  have Xfe:=zl 57 1 [56,59,61,49,41] (by decide)
  have Xff:=zs 41 (by decide)
  have Xfg:=zl 47 1 [46,45,43,39,63] (by decide)
  have Xfk:=zu 54 0 [55,38,22] (by decide)
  have Xfn:=zu 55 1 [54,51,39] (by decide)
  have Xfo:=zu 39 1 [38,47,55] (by decide)
  have Xfq:=zu 51 1 [55,59,35] (by decide)
  have Xfs:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xfu:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xfx:=zl 54 1 [55,52,50,62,22] (by decide)
  have XfA:=zs 57 (by decide)
  have XfB:=zu 39 1 [37,35,7] (by decide)
  have XfD:=zl 51 1 [50,49,55,35,19] (by decide)
  have XfE:=zu 59 0 [57,51,27] (by decide)
  have XfH:=zu 53 1 [55,49,21] (by decide)
  have XfK:=zs 55 (by decide)
  have XfM:=zu 51 0 [59,35,19] (by decide)
  have XfN:=zl 57 0 [56,59,49,41,25] (by decide)
  have XfO:=zu 39 0 [35,55,7] (by decide)
  have XfQ:=zu 51 1 [50,59,35] (by decide)
  have XfR:=zu 57 1 [61,49,25] (by decide)
  have XfT:=zl 47 0 [46,45,39,63,15] (by decide)
  have XfX:=zu 53 1 [49,61,21] (by decide)
  have Xga:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xgb:=zu 39 1 [38,37,55] (by decide)
  have Xgc:=zu 45 1 [44,41,37] (by decide)
  have Xgd:=zu 51 1 [49,55,19] (by decide)
  have Xgf:=zu 41 0 [33,57,9] (by decide)
  have Xgg:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xgh:=zs 53 (by decide)
  have Xgj:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xgk:=zu 54 1 [55,52,62] (by decide)
  have Xgn:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xgo:=zu 39 1 [38,55,7] (by decide)
  have Xgq:=zu 51 1 [55,59,19] (by decide)
  have Xgs:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xgt:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xgu:=zu 53 1 [52,55,37] (by decide)
  have Xgx:=zl 54 1 [55,52,50,38,22] (by decide)
  have Xgz:=zs 51 (by decide)
  have XgA:=zu 57 0 [56,59,61] (by decide)
  have XgB:=zu 39 1 [37,47,55] (by decide)
  have XgC:=zs 47 (by decide)
  have XgD:=zl 51 1 [50,55,59,35,19] (by decide)
  have XgE:=zl 59 0 [58,57,63,51,43] (by decide)
  have XgH:=zu 53 1 [55,61,37] (by decide)
  have XgK:=zu 55 0 [53,51,23] (by decide)
  have XgM:=zl 51 0 [50,49,55,35,19] (by decide)
  have XgN:=zu 57 1 [56,59,25] (by decide)
  have XgO:=zu 39 0 [47,55,7] (by decide)
  have XgQ:=zu 51 1 [50,59,19] (by decide)
  have XgR:=zu 57 1 [61,41,25] (by decide)
  have XgT:=zl 47 0 [46,43,39,63,15] (by decide)
  have XgX:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xha:=zu 55 1 [54,53,51] (by decide)
  have Xhb:=zu 39 1 [38,37,7] (by decide)
  have Xhd:=zu 51 1 [49,59,35] (by decide)
  have Xhf:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xhg:=zl 47 1 [46,45,39,63,15] (by decide)
  have Xhh:=zu 53 0 [52,55,61] (by decide)
  have Xhk:=zu 54 1 [55,50,62] (by decide)
  have Xhl:=zc 2 (by decide)
  have Xho:=zl 55 1 [53,51,63,39,23] (by decide)
  have Xhp:=zu 39 1 [37,35,47] (by decide)
  have Xhr:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xht:=zl 41 1 [40,45,33,57,9] (by decide)
  have Xhv:=zu 53 1 [52,61,21] (by decide)
  have Xhy:=zl 54 1 [55,52,62,38,22] (by decide)
  have XhA:=zu 51 0 [55,59,35] (by decide)
  have XhB:=zu 57 0 [59,61,49] (by decide)
  have XhC:=zu 39 1 [37,47,7] (by decide)
  have XhD:=zl 47 0 [46,45,43,39,63] (by decide)
  have XhE:=zl 51 1 [49,55,59,35,19] (by decide)
  have XhF:=zl 59 1 [58,57,63,51,27] (by decide)
  have XhI:=zu 53 1 [55,61,21] (by decide)
  have XhL:=zu 55 0 [53,39,23] (by decide)
  have XhN:=zl 51 0 [50,55,59,35,19] (by decide)
  have XhO:=zu 57 1 [56,61,25] (by decide)
  have XhP:=zu 39 1 [38,37,35] (by decide)
  have XhQ:=zu 45 1 [44,47,37] (by decide)
  have XhR:=zu 51 1 [49,55,59] (by decide)
  have XhS:=zu 57 1 [49,41,25] (by decide)
  have XhU:=zu 47 1 [43,39,15] (by decide)
  have XhW:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XhY:=zs 54 (by decide)
  have Xib:=zu 55 1 [54,53,39] (by decide)
  have Xic:=zu 39 1 [38,35,55] (by decide)
  have Xid:=zu 45 1 [44,37,61] (by decide)
  have Xie:=zu 51 1 [49,59,19] (by decide)
  have Xig:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xii:=zu 53 0 [55,61,21] (by decide)
  have Xil:=zu 54 1 [55,62,38] (by decide)
  have Xip:=zu 39 1 [37,35,55] (by decide)
  have Xir:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xis:=zs 59 (by decide)
  have Xiv:=zu 53 1 [55,49,37] (by decide)
  have Xiy:=zl 54 1 [55,50,62,38,22] (by decide)
  have Xiz:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XiA:=zu 51 0 [55,59,19] (by decide)
  have XiB:=zu 57 0 [59,61,41] (by decide)
  have XiC:=zu 39 1 [37,55,7] (by decide)
  have XiD:=zl 47 0 [46,45,43,39,15] (by decide)
  have XiH:=zu 53 1 [55,37,21] (by decide)
  have XiI:=zl 43 1 [41,47,35,59,11] (by decide)
  have XiK:=zl 55 0 [54,53,63,39,23] (by decide)
  have XiM:=zl 51 0 [49,55,59,35,19] (by decide)
  have XiN:=zu 57 1 [59,49,25] (by decide)
  have XiO:=zc 4 (by decide)
  have XiP:=zc 5 (by decide)
  have XiQ:=zc 10 (by decide)
  have XiR:=zc 3 (by decide)
  have XiS:=zu 19 0 [18,17,27] (by decide)
  have XiU:=zu 3 1 [7,19,35] (by decide)
  have XiV:=zu 21 1 [17,5,53] (by decide)
  have XiW:=zu 39 0 [38,35,55] (by decide)
  have XiX:=zu 7 0 [6,5,23] (by decide)
  have XiY:=zl 55 1 [54,51,63,39,23] (by decide)
  have XiZ:=zl 13 0 [12,9,5,29,45] (by decide)
  have Xja:=zu 30 1 [31,26,14] (by decide)
  have Xjb:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xjc:=zu 19 0 [23,27,51] (by decide)
  have Xjd:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xjf:=zu 22 0 [20,6,54] (by decide)
  have Xjg:=zu 53 1 [61,37,21] (by decide)
  have Xjh:=zu 7 1 [6,3,39] (by decide)
  have Xji:=zl 26 0 [27,24,30,18,58] (by decide)
  have Xjj:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xjk:=zl 31 0 [29,27,23,15,63] (by decide)
  have Xjm:=zu 37 1 [39,45,53] (by decide)
  have Xjn:=zu 51 1 [49,35,19] (by decide)
  have Xjo:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xjp:=zu 23 0 [21,19,31] (by decide)
  have Xjq:=zu 54 1 [50,62,38] (by decide)
  have Xjt:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xjv:=zu 6 0 [2,22,38] (by decide)
  have Xjw:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xjy:=zs 18 (by decide)
  have Xjz:=zu 19 0 [18,23,3] (by decide)
  have XjA:=zu 35 1 [34,51,3] (by decide)
  have XjB:=zl 3 1 [2,1,11,19,35] (by decide)
  have XjC:=zu 39 0 [38,55,7] (by decide)
  have XjD:=zu 53 1 [52,61,37] (by decide)
  have XjE:=zl 25 1 [24,27,29,17,9] (by decide)
  have XjH:=zl 14 0 [15,12,10,30,46] (by decide)
  have XjI:=zl 30 1 [31,28,26,22,14] (by decide)
  have XjJ:=zl 22 0 [23,18,30,6,54] (by decide)
  have XjK:=zu 54 0 [55,50,22] (by decide)
  have XjL:=zu 26 1 [27,30,18] (by decide)
  have XjM:=zu 57 1 [56,61,41] (by decide)
  have XjO:=zu 20 0 [22,28,4] (by decide)
  have XjP:=zu 37 1 [33,53,5] (by decide)
  have XjQ:=zu 51 1 [59,35,19] (by decide)
  have XjR:=zu 5 1 [7,1,21] (by decide)
  have XjS:=zu 23 0 [21,31,55] (by decide)
  have XjU:=zu 9 0 [8,13,41] (by decide)
  have XjV:=zu 27 0 [26,31,59] (by decide)
  have XjX:=zs 17 (by decide)
  have XjY:=zu 3 0 [2,7,35] (by decide)
  have XjZ:=zl 38 0 [36,34,46,54,6] (by decide)
  have Xka:=zu 25 1 [24,27,9] (by decide)
  have Xkc:=zl 55 0 [54,53,51,39,23] (by decide)
  have Xkd:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xke:=zu 28 0 [24,20,60] (by decide)
  have Xkf:=zu 18 0 [22,26,50] (by decide)
  have Xkh:=zu 19 0 [18,3,51] (by decide)
  have Xki:=zu 35 1 [33,43,3] (by decide)
  have Xkj:=zu 51 0 [50,55,19] (by decide)
  have Xkk:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xkl:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xkm:=zl 30 1 [31,26,22,14,62] (by decide)
  have Xkp:=zu 5 0 [4,13,21] (by decide)
  have Xkq:=zu 54 0 [52,62,22] (by decide)
  have Xkr:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xks:=zu 26 1 [24,30,18] (by decide)
  have Xku:=zu 57 1 [59,61,41] (by decide)
  have Xkv:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xkw:=zs 6 (by decide)
  have Xkx:=zu 55 0 [54,53,51] (by decide)
  have Xky:=zu 9 1 [1,25,41] (by decide)
  have Xkz:=zl 27 0 [26,25,19,11,59] (by decide)
  have XkB:=zl 17 0 [16,19,25,1,49] (by decide)
  have XkC:=zu 21 1 [20,17,29] (by decide)
  have XkD:=zu 6 1 [2,14,38] (by decide)
  have XkE:=zu 25 1 [24,17,9] (by decide)
  have XkG:=zu 12 0 [14,28,44] (by decide)
  have XkH:=zl 28 0 [29,30,20,12,60] (by decide)
  have XkI:=zl 59 0 [58,57,51,43,27] (by decide)
  have XkJ:=zu 18 1 [26,2,50] (by decide)
  have XkK:=zs 50 (by decide)
  have XkL:=zu 19 0 [17,27,3] (by decide)
  have XkM:=zl 35 1 [34,33,39,43,3] (by decide)
  have XkN:=zu 51 0 [49,59,35] (by decide)
  have XkO:=zu 26 0 [27,24,10] (by decide)
  have XkQ:=zu 14 1 [15,6,30] (by decide)
  have XkR:=zl 31 0 [30,29,27,23,63] (by decide)
  have XkS:=zl 47 1 [46,43,39,63,15] (by decide)
  have XkU:=zu 19 1 [27,3,51] (by decide)
  have XkV:=zu 37 1 [36,53,5] (by decide)
  have XkW:=zl 5 0 [4,7,1,13,37] (by decide)
  have XkX:=zu 23 0 [22,19,55] (by decide)
  have XkY:=zu 39 1 [35,47,7] (by decide)
  have Xlc:=zs 38 (by decide)
  have Xle:=zu 24 0 [26,28,8] (by decide)
  have Xlf:=zu 41 1 [33,57,9] (by decide)
  have Xlg:=zu 55 0 [54,51,23] (by decide)
  have Xli:=zs 45 (by decide)
  have Xlj:=zu 33 1 [37,41,1] (by decide)
  have Xll:=zu 3 1 [2,7,35] (by decide)
  have Xlm:=zu 21 1 [20,29,53] (by decide)
  have Xln:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xlo:=zu 25 1 [27,29,57] (by decide)
  have Xlp:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xlq:=zl 55 1 [54,53,51,63,39] (by decide)
  have Xlr:=zl 13 0 [12,15,9,5,29] (by decide)
  have Xlt:=zu 59 1 [57,51,43] (by decide)
  have Xlv:=zu 19 0 [18,17,3] (by decide)
  have Xlw:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xlx:=zu 53 1 [52,55,61] (by decide)
  have Xly:=zu 7 0 [6,5,39] (by decide)
  have Xlz:=zl 13 0 [15,9,5,29,45] (by decide)
  have XlA:=zu 30 1 [31,26,62] (by decide)
  have XlB:=zs 36 (by decide)
  have XlC:=zl 51 0 [50,49,55,59,19] (by decide)
  have XlD:=zu 22 0 [18,6,54] (by decide)
  have XlE:=zu 39 1 [38,35,7] (by decide)
  have XlF:=zu 7 1 [6,15,39] (by decide)
  have XlG:=zl 26 0 [27,30,18,10,58] (by decide)
  have XlH:=zu 57 1 [56,59,61] (by decide)
  have XlI:=zu 31 1 [30,29,27] (by decide)
  have XlK:=zu 5 1 [4,7,21] (by decide)
  have XlL:=zu 23 0 [21,19,7] (by decide)
  have XlN:=zl 54 1 [55,52,50,62,38] (by decide)
  have XlQ:=zl 38 0 [39,36,34,46,6] (by decide)
  have XlR:=zu 6 0 [14,22,38] (by decide)
  have XlS:=zu 55 0 [51,39,23] (by decide)
  have XlT:=zu 18 0 [19,22,26] (by decide)
  have XlV:=zu 19 0 [18,23,51] (by decide)
  have XlW:=zu 35 1 [33,39,51] (by decide)
  have XlX:=zl 50 1 [51,54,58,34,18] (by decide)
  have XlY:=zl 3 1 [2,7,11,19,35] (by decide)
  have XlZ:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xmc:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xmd:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xme:=zu 36 1 [37,44,52] (by decide)
  have Xmf:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xmg:=zl 22 0 [20,18,30,6,54] (by decide)
  have Xmh:=zu 54 0 [55,62,38] (by decide)
  have Xmi:=zu 7 1 [3,15,39] (by decide)
  have Xmj:=zu 26 1 [27,30,10] (by decide)
  have Xmk:=zl 31 1 [30,29,27,23,15] (by decide)
  have Xmn:=zu 20 0 [22,28,52] (by decide)
  have Xmo:=zu 37 1 [45,53,5] (by decide)
  have Xmq:=zu 9 0 [13,1,41] (by decide)
  have Xmr:=zu 27 0 [26,19,59] (by decide)
  have Xmt:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xmv:=zu 38 1 [39,36,54] (by decide)
  have Xmx:=zu 6 1 [7,2,38] (by decide)
  have Xmz:=zl 28 0 [29,30,24,20,12] (by decide)
  have XmC:=zu 35 1 [33,51,3] (by decide)
  have XmD:=zu 51 0 [50,59,35] (by decide)
  have XmF:=zl 39 0 [38,37,35,47,7] (by decide)
  have XmG:=zl 7 0 [6,5,15,23,39] (by decide)
  have XmH:=zl 25 1 [27,29,17,9,57] (by decide)
  have XmI:=zu 14 1 [15,12,30] (by decide)
  have XmJ:=zl 30 1 [28,26,22,14,62] (by decide)
  have XmK:=zl 47 1 [46,45,43,39,15] (by decide)
  have XmM:=zu 19 1 [17,27,3] (by decide)
  have XmN:=zu 37 1 [36,39,53] (by decide)
  have XmO:=zu 54 0 [62,38,22] (by decide)
  have XmP:=zl 7 1 [6,5,15,23,39] (by decide)
  have XmQ:=zu 26 1 [24,30,10] (by decide)
  have XmS:=zu 57 1 [59,61,25] (by decide)
  have XmT:=zl 15 1 [14,13,11,31,47] (by decide)
  have XmU:=zu 6 0 [7,2,38] (by decide)
  have XmV:=zu 23 0 [31,7,55] (by decide)
  have XmW:=zu 55 0 [54,53,39] (by decide)
  have XmY:=zl 17 0 [16,21,25,1,49] (by decide)
  have XmZ:=zu 33 1 [35,41,49] (by decide)
  have Xna:=zu 25 1 [24,17,57] (by decide)
  have Xnb:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xnc:=zl 18 1 [19,16,22,26,2] (by decide)
  have Xnf:=zu 19 0 [17,27,51] (by decide)
  have Xng:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xnh:=zu 26 0 [24,18,10] (by decide)
  have Xni:=zu 14 1 [10,6,30] (by decide)
  have Xnj:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xnk:=zu 37 1 [39,33,45] (by decide)
  have Xnl:=zu 23 0 [22,31,7] (by decide)
  have Xnm:=zu 39 1 [35,55,7] (by decide)
  have Xnn:=zu 54 1 [55,50,38] (by decide)
  have Xnp:=zu 57 1 [61,49,41] (by decide)
  have Xnr:=zu 38 0 [39,36,6] (by decide)
  have Xnt:=zu 6 0 [4,14,22] (by decide)
  have Xnu:=zu 24 0 [26,28,56] (by decide)
  have Xnv:=zu 55 0 [54,39,23] (by decide)
  have Xnx:=zu 17 1 [21,25,1] (by decide)
  have Xnz:=zu 3 1 [2,19,35] (by decide)
  have XnA:=zu 21 1 [20,5,53] (by decide)
  have XnB:=zu 53 0 [55,49,61] (by decide)
  have XnC:=zl 6 1 [4,2,14,22,38] (by decide)
  have XnD:=zu 25 1 [27,17,9] (by decide)
  have XnE:=zl 13 0 [12,15,9,5,45] (by decide)
  have XnF:=zu 29 1 [31,21,61] (by decide)
  have XnG:=zu 59 1 [57,51,27] (by decide)
  have XnH:=zu 35 0 [39,51,3] (by decide)
  have XnJ:=zu 35 1 [34,33,51] (by decide)
  have XnK:=zl 21 1 [20,23,17,29,5] (by decide)
  have XnL:=zu 7 0 [6,3,23] (by decide)
  have XnN:=zs 14 (by decide)
  have XnO:=zu 30 1 [31,14,62] (by decide)
  have XnP:=zu 19 0 [27,3,51] (by decide)
  have XnS:=zl 22 0 [23,20,18,30,54] (by decide)
  have XnT:=zu 7 1 [5,3,15] (by decide)
  have XnU:=zu 26 1 [27,24,30] (by decide)
  have XnV:=zu 57 1 [56,59,41] (by decide)
  have XnW:=zu 31 1 [30,29,15] (by decide)
  have XnX:=zu 37 1 [33,45,53] (by decide)
  have XnY:=zu 5 1 [4,7,37] (by decide)
  have XnZ:=zu 23 0 [21,19,55] (by decide)
  have Xoa:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xob:=zs 27 (by decide)
  have Xoc:=zs 58 (by decide)
  have Xod:=zu 33 0 [35,41,49] (by decide)
  have Xoe:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xof:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xoi:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xoj:=zu 18 0 [19,26,2] (by decide)
  have Xon:=zu 19 0 [18,27,3] (by decide)
  have Xoo:=zu 35 1 [33,39,3] (by decide)
  have Xop:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xoq:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xor:=zu 53 1 [52,37,21] (by decide)
  have Xos:=zu 7 0 [5,3,39] (by decide)
  have Xot:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xov:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xow:=zl 30 1 [31,28,26,14,62] (by decide)
  have Xoy:=zu 36 1 [37,44,4] (by decide)
  have Xoz:=zu 51 1 [50,55,35] (by decide)
  have XoA:=zu 23 0 [22,21,19] (by decide)
  have XoB:=zu 54 0 [55,62,22] (by decide)
  have XoC:=zl 7 1 [6,5,3,15,23] (by decide)
  have XoD:=zu 26 1 [27,18,10] (by decide)
  have XoE:=zu 57 1 [56,41,25] (by decide)
  have XoF:=zu 20 1 [21,4,52] (by decide)
  have XoG:=zu 5 1 [7,21,37] (by decide)
  have XoH:=zu 23 0 [19,31,7] (by decide)
  have XoI:=zl 54 1 [52,50,62,38,22] (by decide)
  have XoJ:=zu 27 0 [31,19,59] (by decide)
  have XoL:=zl 17 0 [16,19,21,25,49] (by decide)
  have XoN:=zl 3 0 [2,1,7,11,19] (by decide)
  have XoQ:=zl 28 0 [29,30,24,20,60] (by decide)
  have XoR:=zl 59 0 [58,57,63,51,27] (by decide)
  have XoS:=zu 18 1 [19,26,2] (by decide)
  have XoW:=zu 51 0 [50,35,19] (by decide)
  have XoY:=zl 39 0 [38,37,35,55,7] (by decide)
  have XoZ:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xpa:=zs 26 (by decide)
  have Xpb:=zs 43 (by decide)
  have Xpc:=zu 14 1 [15,10,6] (by decide)
  have Xpd:=zs 31 (by decide)
  have Xpf:=zu 19 1 [17,27,51] (by decide)
  have Xpg:=zu 37 1 [36,33,53] (by decide)
  have Xph:=zu 51 1 [50,35,19] (by decide)
  have Xpi:=zu 5 0 [1,13,21] (by decide)
  have Xpj:=zu 23 0 [22,19,31] (by decide)
  have Xpk:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xpl:=zu 26 1 [24,30,58] (by decide)
  have Xpn:=zu 57 1 [59,49,41] (by decide)
  have Xpo:=zl 31 1 [29,27,23,15,63] (by decide)
  have Xpq:=zu 6 0 [7,14,22] (by decide)
  have Xpr:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xps:=zu 55 0 [54,53,23] (by decide)
  have Xpt:=zs 10 (by decide)
  have Xpu:=zu 33 1 [35,41,1] (by decide)
  have Xpv:=zu 21 1 [20,17,53] (by decide)
  have Xpw:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xpy:=zl 28 0 [30,24,20,12,60] (by decide)
  have XpA:=zl 59 0 [57,63,51,43,27] (by decide)
  have XpB:=zu 35 0 [33,39,51] (by decide)
  have XpC:=zu 19 0 [17,3,51] (by decide)
  have XpD:=zu 22 0 [20,18,6] (by decide)
  have XpE:=zu 26 0 [24,18,58] (by decide)
  have XpF:=zu 57 0 [61,49,41] (by decide)
  have XpG:=zl 31 0 [30,29,23,15,63] (by decide)
  have XpJ:=zu 37 1 [39,33,53] (by decide)
  have XpK:=zl 5 0 [4,7,13,21,37] (by decide)
  have XpL:=zu 23 0 [22,31,55] (by decide)
  have XpM:=zu 39 1 [47,55,7] (by decide)
  have XpQ:=zu 38 0 [39,54,6] (by decide)
  have XpR:=zu 6 0 [4,22,38] (by decide)
  have XpS:=zu 55 0 [53,51,39] (by decide)
  have XpV:=zu 17 1 [21,25,49] (by decide)
  have XpW:=zs 34 (by decide)
  have XpX:=zu 3 1 [1,7,19] (by decide)
  have XpY:=zs 39 (by decide)
  have Xqa:=zl 55 1 [54,53,51,39,23] (by decide)
  have Xqb:=zu 59 1 [57,43,27] (by decide)
  have Xqd:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xqe:=zu 19 0 [18,23,27] (by decide)
  have Xqf:=zu 35 1 [34,33,3] (by decide)
  have Xqg:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xqh:=zu 53 1 [52,55,21] (by decide)
  have Xqi:=zu 7 0 [6,3,39] (by decide)
  have Xqj:=zu 25 1 [17,9,57] (by decide)
  have Xqm:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xqn:=zu 30 1 [26,14,62] (by decide)
  have Xqo:=zl 22 0 [23,20,30,6,54] (by decide)
  have Xqp:=zu 39 1 [38,47,7] (by decide)
  have Xqq:=zu 54 0 [55,52,22] (by decide)
  have Xqr:=zu 7 1 [5,3,39] (by decide)
  have Xqs:=zu 26 1 [27,24,18] (by decide)
  have Xqt:=zu 31 1 [30,27,15] (by decide)
  have Xqu:=zu 37 1 [33,45,5] (by decide)
  have Xqv:=zu 51 1 [55,35,19] (by decide)
  have Xqw:=zu 5 1 [4,21,37] (by decide)
  have Xqx:=zu 23 0 [21,31,7] (by decide)
  have Xqy:=zu 27 0 [26,31,19] (by decide)
  have XqA:=zl 33 0 [32,35,37,49,1] (by decide)
  have XqB:=zs 49 (by decide)
  have XqC:=zs 3 (by decide)
  have XqD:=zl 38 0 [39,34,46,54,6] (by decide)
  have XqF:=zu 6 1 [7,4,38] (by decide)
  have XqG:=zu 25 1 [24,27,17] (by decide)
  have XqI:=zl 55 0 [54,53,51,63,23] (by decide)
  have XqJ:=zl 27 1 [26,31,19,11,59] (by decide)
  have XqK:=zu 59 0 [58,51,27] (by decide)
  have XqL:=zu 18 0 [22,26,2] (by decide)
  have XqM:=zu 35 1 [33,43,51] (by decide)
  have XqN:=zu 51 0 [50,55,35] (by decide)
  have XqO:=zs 4 (by decide)
  have XqP:=zu 53 1 [55,49,61] (by decide)
  have XqQ:=zu 7 0 [5,23,39] (by decide)
  have XqT:=zu 14 1 [15,12,10] (by decide)
  have XqU:=zl 30 1 [31,28,22,14,62] (by decide)
  have XqX:=zu 51 1 [50,55,19] (by decide)
  have XqY:=zu 23 0 [22,21,31] (by decide)
  have XqZ:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xra:=zu 26 1 [27,18,58] (by decide)
  have Xrb:=zu 57 1 [59,61,49] (by decide)
  have Xrc:=zl 31 1 [30,29,27,15,63] (by decide)
  have Xrd:=zs 2 (by decide)
  have Xre:=zu 23 0 [19,31,55] (by decide)
  have Xrf:=zu 41 0 [43,57,9] (by decide)
  have Xrg:=zu 9 1 [8,25,41] (by decide)
  have Xrh:=zl 27 0 [26,25,31,19,11] (by decide)
  have Xrj:=zu 33 1 [35,37,49] (by decide)
  have Xrl:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xrm:=zl 21 0 [20,23,17,29,5] (by decide)
  have Xrn:=zu 38 1 [36,34,6] (by decide)
  have Xro:=zu 6 1 [4,14,38] (by decide)
  have Xrq:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xrr:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xrt:=zu 19 0 [17,23,51] (by decide)
  have Xru:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xrv:=zu 51 0 [49,55,59] (by decide)
  have Xrx:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xry:=zu 26 0 [27,24,18] (by decide)
  have Xrz:=zu 57 0 [56,61,41] (by decide)
  have XrA:=zu 14 1 [15,10,30] (by decide)
  have XrB:=zl 31 0 [30,29,27,23,15] (by decide)
  have XrC:=zu 37 1 [36,33,5] (by decide)
  have XrD:=zl 5 0 [4,7,1,13,21] (by decide)
  have XrE:=zu 39 1 [35,47,55] (by decide)
  have XrF:=zu 54 1 [55,52,38] (by decide)
  have XrG:=zl 7 1 [5,3,15,23,39] (by decide)
  have XrH:=zu 26 1 [30,18,10] (by decide)
  have XrJ:=zl 15 1 [13,11,7,31,47] (by decide)
  have XrK:=zs 32 (by decide)
  have XrL:=zs 52 (by decide)
  have XrM:=zu 6 0 [7,14,38] (by decide)
  have XrN:=zl 41 0 [40,43,45,57,9] (by decide)
  have XrO:=zu 55 0 [54,51,39] (by decide)
  have XrR:=zu 17 1 [19,25,1] (by decide)
  have XrS:=zu 3 1 [2,7,19] (by decide)
  have XrT:=zu 21 1 [20,29,5] (by decide)
  have XrU:=zl 38 1 [39,36,46,54,6] (by decide)
  have XrW:=zu 55 1 [53,51,39] (by decide)
  have XrY:=zu 59 1 [58,57,51] (by decide)
  have XrZ:=zu 35 0 [33,39,3] (by decide)
  have Xsb:=zu 19 0 [23,27,3] (by decide)
  have Xsc:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xsd:=zu 51 0 [55,35,19] (by decide)
  have Xse:=zu 39 1 [38,35,47] (by decide)
  have Xsf:=zu 53 1 [49,37,21] (by decide)
  have Xsg:=zu 7 1 [6,3,15] (by decide)
  have Xsh:=zl 26 0 [27,24,30,18,10] (by decide)
  have Xsi:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xsk:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xsl:=zu 37 1 [39,33,5] (by decide)
  have Xsm:=zl 5 0 [4,1,13,21,37] (by decide)
  have Xsn:=zu 54 1 [52,62,38] (by decide)
  have Xsp:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xsr:=zu 38 0 [36,54,6] (by decide)
  have Xst:=zu 6 0 [2,14,22] (by decide)
  have Xsu:=zu 24 1 [25,26,8] (by decide)
  have Xsv:=zu 3 1 [1,7,35] (by decide)
  have Xsw:=zu 21 1 [17,29,53] (by decide)
  have Xsx:=zu 39 0 [38,35,47] (by decide)
  have Xsy:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xsz:=zu 7 0 [6,5,3] (by decide)
  have XsA:=zu 25 1 [27,9,57] (by decide)
  have XsB:=zl 55 1 [54,53,63,39,23] (by decide)
  have XsC:=zu 59 1 [51,43,27] (by decide)
  have XsD:=zu 19 0 [18,17,23] (by decide)
  have XsE:=zl 35 0 [34,33,43,51,3] (by decide)
  have XsF:=zp true [7,11,55] [] 0 0 (by decide)
  have XsG:=zp true [11,47,55] [] 0 0 (by decide)
  have XsH:=zc 8 (by decide)
  have XsI:=zp true [11,14,47] [] 0 0 (by decide)
  have XsJ:=zp false [3,15,20] [] 0 0 (by decide)
  have XsK:=zl 59 1 [58,63,51,43,27] (by decide)
  have XsL:=zp false [20,53,63] [] 0 0 (by decide)
  have XsM:=zp true [11,14] [16] 1 0 (by decide)
  have XsN:=zp true [11,21,61] [] 0 0 (by decide)
  have XsO:=zp false [6,18,39] [] 0 0 (by decide)
  have XsP:=zl 61 1 [60,63,53,45,29] (by decide)
  have XsQ:=zp true [11,59] [32] 0 1 (by decide)
  have XsR:=zp true [11,31,61] [] 0 0 (by decide)
  have XsS:=zp false [15,20,33] [] 0 0 (by decide)
  have XsT:=zb 13 2 (by decide)
  have XsU:=zb 47 3 (by decide)
  have XsV:=zp true [7,13,31] [] 0 0 (by decide)
  have XsW:=zp true [11,55,59] [] 0 0 (by decide)
  have XsX:=zp false [17,53,63] [] 0 0 (by decide)
  have XsY:=zb 61 1 (by decide)
  have XsZ:=zp true [11,14,62] [] 0 0 (by decide)
  have Xta:=zp false [5,15,23] [] 0 0 (by decide)
  have Xtc:=zp false [23,53,63] [] 0 0 (by decide)
  have Xtd:=zp true [11,21] [16] 1 0 (by decide)
  have Xte:=zp true [11,26,41] [] 0 0 (by decide)
  have Xtf:=zp false [6,39,54] [] 0 0 (by decide)
  have Xtg:=zl 62 1 [63,60,54,46,30] (by decide)
  have Xth:=zp true [11,35,59] [] 0 0 (by decide)
  have Xti:=zu 25 1 [24,27,57] (by decide)
  have Xtj:=zp false [15,20,63] [] 0 0 (by decide)
  have Xtk:=zb 18 0 (by decide)
  have Xtl:=zb 51 0 (by decide)
  have Xtm:=zp true [11,13,26] [] 0 0 (by decide)
  have Xtn:=zp true [13,31,35] [] 0 0 (by decide)
  have Xto:=zc 6 (by decide)
  have Xtp:=zp true [11,19,47] [] 0 0 (by decide)
  have Xtq:=zp false [5,17,53] [] 0 0 (by decide)
  have Xtr:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xts:=zp false [29,39,63] [] 0 0 (by decide)
  have Xtt:=zp true [11,31] [32] 0 1 (by decide)
  have Xtu:=zp true [11,26,61] [] 0 0 (by decide)
  have Xtv:=zp false [9,51,63] [] 0 0 (by decide)
  have Xtw:=zp true [11,38,47] [] 0 0 (by decide)
  have Xtx:=zp false [15,33,63] [] 0 0 (by decide)
  have Xty:=zc 11 (by decide)
  have Xtz:=zc 9 (by decide)
  have XtA:=zp true [11,14,21] [] 0 0 (by decide)
  have XtB:=zp true [13,31,61] [] 0 0 (by decide)
  have XtC:=zp true [7,59] [32] 0 1 (by decide)
  have XtD:=zp true [11,21,41] [] 0 0 (by decide)
  have XtE:=zu 22 0 [23,20,30] (by decide)
  have XtF:=zp false [5,23,63] [] 0 0 (by decide)
  have XtG:=zu 61 1 [53,45,29] (by decide)
  have XtH:=zp false [33,51,63] [] 0 0 (by decide)
  have XtI:=zp true [11,41] [32] 0 1 (by decide)
  have XtJ:=zp true [11,31,41] [] 0 0 (by decide)
  have XtK:=zp false [15,20,23] [] 0 0 (by decide)
  have XtL:=zb 9 0 (by decide)
  have XtM:=zp true [7,11,21] [] 0 0 (by decide)
  have XtN:=zp true [11,41,55] [] 0 0 (by decide)
  have XtO:=zp false [17,20,23] [] 0 0 (by decide)
  have XtP:=zb 36 2 (by decide)
  have XtQ:=zb 47 0 (by decide)
  have XtR:=zp true [7,11,59] [] 0 0 (by decide)
  have XtS:=zp true [11,47,59] [] 0 0 (by decide)
  have XtT:=zp false [17,23,63] [] 0 0 (by decide)
  have XtU:=zc 0 (by decide)
  have XtV:=zp true [11,14,55] [] 0 0 (by decide)
  have XtW:=zp false [3,29,63] [] 0 0 (by decide)
  have XtX:=zl 59 1 [57,63,51,43,27] (by decide)
  have XtY:=zp true [11,14] [32] 0 1 (by decide)
  have XtZ:=zp true [11,21,62] [] 0 0 (by decide)
  have Xua:=zp false [6,20,39] [] 0 0 (by decide)
  have Xub:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xuc:=zp true [11,61] [32] 0 1 (by decide)
  have Xud:=zp true [11,31,62] [] 0 0 (by decide)
  have Xue:=zp false [15,20,51] [] 0 0 (by decide)
  have Xuf:=zb 13 4 (by decide)
  have Xug:=zb 47 4 (by decide)
  have Xuh:=zp true [7,31,55] [] 0 0 (by decide)
  have Xui:=zp true [11,55,62] [] 0 0 (by decide)
  have Xuj:=zc 7 (by decide)
  have Xuk:=zp true [11,19,21] [] 0 0 (by decide)
  have Xul:=zp false [5,15,53] [] 0 0 (by decide)
  have Xun:=zp false [23,57,63] [] 0 0 (by decide)
  have Xuo:=zp true [11,21] [32] 0 1 (by decide)
  have Xup:=zp true [11,26,47] [] 0 0 (by decide)
  have Xuq:=zu 22 0 [20,18,30] (by decide)
  have Xur:=zp false [9,15,20] [] 0 0 (by decide)
  have Xus:=zl 62 1 [63,58,54,46,30] (by decide)
  have Xut:=zp true [19,41] [32] 0 1 (by decide)
  have Xuu:=zp true [11,35,61] [] 0 0 (by decide)
  have Xuv:=zp false [15,23,63] [] 0 0 (by decide)
  have Xuw:=zb 23 1 (by decide)
  have Xux:=zb 51 4 (by decide)
  have Xuy:=zp true [11,13,31] [] 0 0 (by decide)
  have Xuz:=zp true [13,31,41] [] 0 0 (by decide)
  have XuA:=zp false [18,29,63] [] 0 0 (by decide)
  have XuB:=zp true [7,11] [16] 1 0 (by decide)
  have XuC:=zp true [11,21,26] [] 0 0 (by decide)
  have XuD:=zp false [5,20,23] [] 0 0 (by decide)
  have XuE:=zl 61 0 [60,63,53,45,29] (by decide)
  have XuF:=zp false [29,51,63] [] 0 0 (by decide)
  have XuG:=zp true [11,35] [32] 0 1 (by decide)
  have XuH:=zp true [11,26,62] [] 0 0 (by decide)
  have XuI:=zp false [15,17,20] [] 0 0 (by decide)
  have XuJ:=zb 3 0 (by decide)
  have XuK:=zp true [31,55] [32] 0 1 (by decide)
  have XuL:=zp true [11,38,59] [] 0 0 (by decide)
  have XuM:=zp false [15,51,63] [] 0 0 (by decide)
  have XuN:=zb 33 3 (by decide)
  have XuO:=zb 57 5 (by decide)
  have XuP:=zp true [11,14,26] [] 0 0 (by decide)
  have XuQ:=zp false [29,63] [40] 1 0 (by decide)
  have XuR:=zp false [20,29,51] [] 0 0 (by decide)
  have XuS:=zp true [7,61] [32] 0 1 (by decide)
  have XuT:=zp true [11,21,47] [] 0 0 (by decide)
  have XuU:=zp false [5,29,63] [] 0 0 (by decide)
  have XuV:=zl 61 1 [60,63,57,53,45] (by decide)
  have XuW:=zp false [51,57,63] [] 0 0 (by decide)
  have XuX:=zp true [11,47] [16] 1 0 (by decide)
  have XuY:=zp true [11,31,47] [] 0 0 (by decide)
  have XuZ:=zp false [15,20,24] [] 0 0 (by decide)
  have Xva:=zb 9 3 (by decide)
  have Xvb:=zp true [7,11,31] [] 0 0 (by decide)
  have Xvc:=zp true [11,41,59] [] 0 0 (by decide)
  have Xvd:=zb 41 1 (by decide)
  have Xve:=zb 47 1 (by decide)
  have Xvf:=zp true [7,11,61] [] 0 0 (by decide)
  have Xvg:=zp true [11,47,61] [] 0 0 (by decide)
  have Xvh:=zc 1 (by decide)
  have Xvi:=zp true [11,14,59] [] 0 0 (by decide)
  have Xvj:=zp false [3,39,63] [] 0 0 (by decide)
  have Xvk:=zs 60 (by decide)
  have Xvl:=zp false [23,29,63] [] 0 0 (by decide)
  have Xvm:=zp true [11,19] [32] 0 1 (by decide)
  have Xvn:=zp true [11,26,31] [] 0 0 (by decide)
  have Xvo:=zu 22 0 [23,30,6] (by decide)
  have Xvp:=zp false [6,23,51] [] 0 0 (by decide)
  have Xvq:=zl 62 1 [63,60,58,54,46] (by decide)
  have Xvr:=zp true [11,62] [32] 0 1 (by decide)
  have Xvs:=zp true [11,35,41] [] 0 0 (by decide)
  have Xvt:=zp false [15,20,53] [] 0 0 (by decide)
  have Xvu:=zb 13 5 (by decide)
  have Xvv:=zp true [11,13,14] [] 0 0 (by decide)
  have Xvw:=zp true [11,59,62] [] 0 0 (by decide)
  have Xvx:=zb 61 4 (by decide)
  have Xvy:=zp true [11,19,35] [] 0 0 (by decide)
  have Xvz:=zp false [5,17,20] [] 0 0 (by decide)
  have XvB:=zp false [24,29,63] [] 0 0 (by decide)
  have XvC:=zp true [11,26] [32] 0 1 (by decide)
  have XvD:=zp true [11,26,55] [] 0 0 (by decide)
  have XvE:=zp false [9,15,63] [] 0 0 (by decide)
  have XvF:=zp true [19,61] [32] 0 1 (by decide)
  have XvG:=zp true [11,35,62] [] 0 0 (by decide)
  have XvH:=zp false [15,27,63] [] 0 0 (by decide)
  have XvI:=zb 24 0 (by decide)
  have XvJ:=zb 53 2 (by decide)
  have XvK:=zp true [11,13,41] [] 0 0 (by decide)
  have XvL:=zp true [13,31,55] [] 0 0 (by decide)
  have XvM:=zp true [7,11] [32] 0 1 (by decide)
  have XvN:=zp true [11,21,31] [] 0 0 (by decide)
  have XvO:=zp false [5,20,53] [] 0 0 (by decide)
  have XvP:=zl 61 0 [60,57,53,45,29] (by decide)
  have XvQ:=zp false [29,53,63] [] 0 0 (by decide)
  have XvR:=zp true [11,38] [32] 0 1 (by decide)
  have XvS:=zp true [11,31,35] [] 0 0 (by decide)
  have XvT:=zp false [15,17,63] [] 0 0 (by decide)
  have XvU:=zb 3 4 (by decide)
  have XvV:=zp true [7,11,13] [] 0 0 (by decide)
  have XvW:=zp true [11,38,61] [] 0 0 (by decide)
  have XvX:=zp false [15,53,63] [] 0 0 (by decide)
  have XvY:=zb 35 2 (by decide)
  have XvZ:=zp true [11,14,31] [] 0 0 (by decide)
  have Xwa:=zp false [29,63] [46] 0 1 (by decide)
  have Xwb:=zu 28 0 [30,24,20] (by decide)
  have Xwc:=zp false [20,29,63] [] 0 0 (by decide)
  have Xwd:=zp true [7,62] [32] 0 1 (by decide)
  have Xwe:=zp true [11,21,55] [] 0 0 (by decide)
  have Xwf:=zp false [5,53,63] [] 0 0 (by decide)
  have Xwg:=zl 61 1 [60,63,57,53,29] (by decide)
  have Xwh:=zp true [11,47] [32] 0 1 (by decide)
  have Xwi:=zp true [11,31,55] [] 0 0 (by decide)
  have Xwj:=zp false [15,20,27] [] 0 0 (by decide)
  have Xwk:=zb 9 5 (by decide)
  have Xwl:=zp true [7,11,41] [] 0 0 (by decide)
  have Xwm:=zp true [11,41,61] [] 0 0 (by decide)
  have Xwn:=zp false [17,20,29] [] 0 0 (by decide)
  have Xwo:=zb 41 3 (by decide)
  have Xwp:=zb 47 2 (by decide)
  have Xwq:=zp true [7,11,62] [] 0 0 (by decide)
  have Xwr:=zp true [11,47,62] [] 0 0 (by decide)
  have Xws:=zp false [17,29,63] [] 0 0 (by decide)
  have Xwt:=zb 61 0 (by decide)
  have Xwu:=zp true [11,14,61] [] 0 0 (by decide)
  have Xwv:=zp false [5,15,20] [] 0 0 (by decide)
  have Xww:=zu 60 0 [61,44,28] (by decide)
  have Xwx:=zp false [23,33,63] [] 0 0 (by decide)
  have Xwy:=zp true [11,21] [16] 0 0 (by decide)
  have Xwz:=zp true [11,26,38] [] 0 0 (by decide)
  have XwA:=zu 22 0 [23,30,54] (by decide)
  have XwB:=zp false [6,29,63] [] 0 0 (by decide)
  have XwC:=zl 62 1 [63,60,58,46,30] (by decide)
  have XwD:=zp true [11,35,47] [] 0 0 (by decide)
  have XwE:=zp false [15,20,57] [] 0 0 (by decide)
  have XwF:=zb 17 2 (by decide)
  have XwG:=zb 48 2 (by decide)
  have XwH:=zp true [11,13,21] [] 0 0 (by decide)
  have XwI:=zp true [11,61,62] [] 0 0 (by decide)
  have XwJ:=zb 61 5 (by decide)
  have XwK:=zp true [11,19,41] [] 0 0 (by decide)
  have XwL:=zp false [5,17,23] [] 0 0 (by decide)
  have XwM:=zs 61 (by decide)
  have XwN:=zp false [27,29,63] [] 0 0 (by decide)
  have XwO:=zp true [11,31] [16] 1 0 (by decide)
  have XwP:=zp true [11,26,59] [] 0 0 (by decide)
  have XwQ:=zu 22 0 [20,30,54] (by decide)
  have XwR:=zp false [9,23,63] [] 0 0 (by decide)
  have XwS:=zp true [21,41] [32] 0 1 (by decide)
  have XwT:=zp true [11,38,41] [] 0 0 (by decide)
  have XwU:=zp false [15,29,63] [] 0 0 (by decide)
  have XwV:=zb 28 0 (by decide)
  have XwW:=zb 55 3 (by decide)
  have XwX:=zp true [11,13,62] [] 0 0 (by decide)
  have XwY:=zp true [13,31,59] [] 0 0 (by decide)
  have XwZ:=zp false [20,23,63] [] 0 0 (by decide)
  have Xxa:=zp true [7,31] [32] 0 1 (by decide)
  have Xxb:=zp true [11,21,35] [] 0 0 (by decide)
  have Xxc:=zp false [5,23,51] [] 0 0 (by decide)
  have Xxd:=zu 61 1 [60,53,29] (by decide)
  have Xxe:=zp false [29,54,63] [] 0 0 (by decide)
  have Xxf:=zp true [11,41] [16] 1 0 (by decide)
  have Xxg:=zp true [11,31,38] [] 0 0 (by decide)
  have Xxh:=zp false [15,18,20] [] 0 0 (by decide)
  have Xxi:=zb 5 1 (by decide)
  have Xxj:=zp true [7,11,14] [] 0 0 (by decide)
  have Xxk:=zp true [11,41,47] [] 0 0 (by decide)
  have Xxl:=zp false [15,57,63] [] 0 0 (by decide)
  have Xxm:=zb 35 3 (by decide)
  have Xxn:=zb 59 1 (by decide)
  have Xxo:=zp true [11,14,41] [] 0 0 (by decide)
  have Xxp:=zp false [3,6,23] [] 0 0 (by decide)
  have Xxq:=zl 59 1 [58,57,63,43,27] (by decide)
  have Xxr:=zp false [20,39,63] [] 0 0 (by decide)
  have Xxs:=zp true [11,13] [32] 0 1 (by decide)
  have Xxt:=zp true [11,21,59] [] 0 0 (by decide)
  have Xxu:=zu 22 0 [23,18,30] (by decide)
  have Xxv:=zp false [6,15,20] [] 0 0 (by decide)
  have Xxw:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xxx:=zp true [11,55] [32] 0 1 (by decide)
  have Xxy:=zp true [11,31,59] [] 0 0 (by decide)
  have Xxz:=zp false [15,20,29] [] 0 0 (by decide)
  have XxA:=zb 13 1 (by decide)
  have XxB:=zp true [7,11,47] [] 0 0 (by decide)
  have XxC:=zp true [11,41,62] [] 0 0 (by decide)
  have XxD:=zp false [17,20,53] [] 0 0 (by decide)
  have XxE:=zb 44 0 (by decide)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u38 := (R u102 (zs 37 (by decide)) 102)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xac:=bk43.1.1.2.1.2.2
  have Xak:=bk43.1.1.2.2.1.2
  have Xas:=bk107.1.1.2.1.2.2
  have XaI:=bk1.1.1.1.1.2.1
  have XaM:=bk1.1.2.1.1.2.2
  have XaR:=bk1.1.2.2.2.1.2
  have XaW:=bk65.1.1.1.1.1
  have XaX:=bk1.2.2.2.2.1.2
  have Xba:=bk65.1.2.2.1.2.1
  have Xbf:=bk65.1.2.2.2.2.1
  have Xbj:=bk65.1.1.2.1.1
  have Xbk:=bk107.1.1.2.1.1
  have Xbn:=bk1.2.1.2.1.2.2
  have Xbq:=bk1.2.1.2.2.1.1
  have Xbr:=bk65.2.2.1.1.2.1
  have Xbx:=bk65.1.2.1.1.1
  have XbB:=bk65.2.1.1.2.1.2
  have XbD:=bk65.2.1.2.2.2.1
  have XbE:=bk65.2.1.2.2.2.2
  have XbK:=bk1.1.1.2.1.2.2
  have XbO:=bk1.1.2.2.2.1.1
  have XbT:=bk1.1.2.2.2.2.1
  have XbY:=bk65.1.1.1.1.2.2
  have Xcc:=bk65.1.2.1.2.2.2
  have Xch:=bk65.1.2.2.2.2.2
  have Xcl:=bk65.1.1.2.2.1.1
  have Xcm:=bk107.1.1.1.2.1.2
  have Xcp:=bk1.2.1.2.1.1
  have Xcs:=bk1.2.1.2.2.2.1
  have Xct:=bk65.2.2.1.1.2.2
  have XcD:=bk65.2.1.1.2.2.1
  have XcH:=bk65.2.2.1.1.1
  have XcN:=bk65.1.1.1.1.2.1
  have XcR:=bk65.1.2.1.2.1.2
  have XcW:=bk1.2.1.1.1.1
  have Xda:=bk65.1.1.2.1.2.1
  have Xde:=bk65.1.2.2.1.1
  have Xdi:=bk1.2.2.1.2.1.2
  have Xdj:=bk65.2.1.1.1.1
  have Xdo:=bk65.1.1.2.2.1.2
  have Xdp:=bk107.1.1.1.2.2.1
  have Xds:=bk65.2.1.1.2.2.2
  have Xdv:=bk65.2.1.2.2.1.1
  have Xdw:=bk65.2.2.1.2.1.1
  have XdC:=bk1.1.2.1.2.1.2
  have XdD:=bk109.1.1.1.2.1
  have XdF:=bk65.2.1.1.1.2.1
  have XdO:=bk65.1.1.1.2.1
  have XdS:=bk65.1.2.1.1.2.2
  have XdX:=bk65.1.2.2.2.1.2
  have Xeb:=bk65.1.1.1.2.2.2
  have Xef:=bk65.1.2.1.1.2.1
  have Xej:=bk65.2.2.1.2.1.2
  have Xeo:=bk65.1.1.2.2.2.2
  have Xep:=bk107.1.1.1.2.2.2
  have Xes:=bk65.2.1.2.1.1
  have Xev:=bk65.2.1.2.2.1.2
  have Xew:=bk65.2.2.1.2.2.2
  have XeC:=bk1.1.2.1.2.2.1
  have XeD:=bk109.1.1.1.1.2
  have XeG:=bk65.2.1.1.1.2.2
  have XeP:=bk45.2.1.2.1.2.2
  have XeU:=bk113.2.2.1.2.1
  have XeV:=bk107.1.2.2.2.1.1
  have XeW:=bk113.1.1.2.1.2.1
  have XeZ:=bk113.1.2.2.1.2.2
  have Xfc:=bk109.2.2.1.1.2
  have Xfh:=bk113.2.1.2.2.2.1
  have Xfi:=bk43.2.1.2.1.2.2
  have Xfj:=bk113.1.2.1.1.2.1
  have Xfl:=bk109.2.1.1.2.2.2
  have Xfm:=bk113.2.1.2.1.1
  have Xfp:=bk43.2.2.1.2.1.2
  have Xfr:=bk107.2.2.2.2.2.2
  have Xft:=bk49.1.1.2.1.2.2
  have Xfv:=bk43.2.1.1.2.2.2
  have Xfw:=bk49.1.2.2.1.2.2
  have Xfy:=bk109.1.2.1.2.1
  have Xfz:=bk113.2.1.1.1.2.1
  have XfC:=bk107.2.2.1.1.2.1
  have XfF:=bk43.1.2.1.2.2.2
  have XfG:=bk113.1.1.1.1.2.2
  have XfI:=bk107.2.1.2.2.2.1
  have XfJ:=bk113.1.2.2.1.2.1
  have XfL:=bk45.2.2.1.1.2.1
  have XfP:=bk45.2.2.1.2.1
  have XfS:=bk43.1.2.1.1.2.1
  have XfU:=bk113.2.2.1.1.1
  have XfV:=bk107.1.2.1.2.2.2
  have XfW:=bk113.1.1.2.1.1
  have XfY:=bk109.1.2.2.2.1
  have XfZ:=bk113.1.2.1.2.1
  have Xge:=bk107.2.2.2.2.1.2
  have Xgi:=bk43.2.1.2.2.1.1
  have Xgl:=bk109.1.2.1.2.2.2
  have Xgm:=bk113.2.1.1.2.1
  have Xgp:=bk107.2.2.1.2.1.2
  have Xgr:=bk107.2.2.2.2.2.1
  have Xgv:=bk107.2.1.2.1.2.2
  have Xgw:=bk49.1.2.2.1.2.1
  have Xgy:=bk109.1.2.1.1.2
  have XgF:=bk107.1.2.2.2.2.1
  have XgG:=bk113.1.1.1.1.2.1
  have XgI:=bk107.2.1.2.2.2.2
  have XgJ:=bk113.1.2.1.2.2.2
  have XgL:=bk45.2.2.1.1.2.2
  have XgP:=bk109.2.2.1.1.1
  have XgS:=bk107.1.2.1.1.2.1
  have XgU:=bk113.2.2.1.2.2.1
  have XgV:=bk107.2.1.1.2.1.2
  have XgW:=bk113.1.1.2.2.2.2
  have XgY:=bk109.2.1.1.1.1
  have XgZ:=bk49.2.1.1.2.2.2
  have Xhc:=bk109.2.1.2.2.2.1
  have Xhe:=bk107.2.2.2.1.2.1
  have Xhi:=bk43.2.1.2.2.2.1
  have Xhj:=bk49.1.2.1.2.2.2
  have Xhm:=bk109.1.2.2.1.1
  have Xhn:=bk113.2.1.1.1.2.2
  have Xhq:=bk107.2.2.1.1.2.2
  have Xhs:=bk107.2.2.1.2.2.1
  have Xhu:=bk113.1.1.1.2.1
  have Xhw:=bk107.2.1.2.1.2.1
  have Xhx:=bk49.1.2.2.2.2.2
  have Xhz:=bk109.2.1.2.1.1
  have XhG:=bk107.1.2.2.2.1.2
  have XhH:=bk113.1.1.2.1.2.2
  have XhJ:=bk107.2.1.1.2.2.2
  have XhK:=bk113.1.2.1.2.2.1
  have XhM:=bk45.2.1.2.2.2.2
  have XhT:=bk107.1.2.1.1.2.2
  have XhV:=bk113.2.1.2.2.2.2
  have XhX:=bk113.1.2.1.1.2.2
  have XhZ:=bk109.1.2.2.1.2
  have Xia:=bk113.2.1.2.1.2.2
  have Xif:=bk107.2.2.2.1.1
  have Xih:=bk49.1.1.1.1.2.2
  have Xij:=bk43.2.1.2.2.2.2
  have Xik:=bk49.1.2.2.2.1
  have Xim:=bk109.1.2.1.2.2.1
  have Xin:=bk113.2.1.1.2.2.2
  have Xio:=bk49.2.2.2.1.1
  have Xiq:=bk107.2.2.1.2.1.1
  have Xit:=bk43.1.2.2.1.2.1
  have Xiu:=bk113.1.1.1.2.2.1
  have Xiw:=bk107.2.1.2.2.1.1
  have Xix:=bk113.1.2.2.1.1
  have XiE:=bk49.2.1.2.2.2.2
  have XiF:=bk107.2.1.1.1.1
  have XiG:=bk113.1.1.2.2.1
  have XiJ:=bk113.1.2.2.2.1
  have XiL:=bk45.2.1.2.2.2.1
  have XiT:=bk113.2.1.1.2.2.1
  have Xje:=bk65.2.2.1.2.2.1
  have Xjl:=bk65.1.2.1.2.1.1
  have Xjr:=bk65.2.2.2.2.1.2
  have Xjs:=bk109.1.2.2.2.2.1
  have Xju:=bk49.2.1.2.2.1
  have Xjx:=bk107.1.1.2.1.2.1
  have XjF:=bk107.1.2.2.1.1
  have XjG:=bk113.2.2.2.1.2.1
  have XjN:=bk65.1.2.2.1.2.2
  have XjT:=bk107.1.2.1.2.1.1
  have XjW:=bk43.2.2.2.1.2.1
  have Xkb:=bk43.2.1.1.1.1
  have Xkg:=bk107.1.1.2.2.1.2
  have Xkn:=bk1.1.2.1.2.2.2
  have Xko:=bk109.1.1.2.2.2.1
  have Xkt:=bk45.1.2.2.2.1
  have XkA:=bk43.2.2.1.2.2.1
  have XkF:=bk43.2.1.1.1.2.1
  have XkP:=bk43.2.1.2.1.2.1
  have XkT:=bk1.1.2.1.1.2.1
  have XkZ:=bk1.2.2.2.2.2.1
  have Xla:=bk45.1.2.1.2.1
  have Xlb:=bk113.1.2.1.1.1
  have Xld:=bk49.2.2.1.1.2.2
  have Xlh:=bk43.1.1.1.2.1.2
  have Xlk:=bk49.1.2.2.2.2.1
  have Xls:=bk43.2.2.1.1.2.1
  have Xlu:=bk1.1.1.1.2.1
  have XlJ:=bk49.1.1.2.2.2.2
  have XlM:=bk43.1.2.1.1.2.2
  have XlO:=bk65.2.2.2.1.2.1
  have XlP:=bk113.1.1.1.1.1
  have XlU:=bk43.1.1.2.2.1.1
  have Xma:=bk107.2.1.1.2.1.1
  have Xmb:=bk113.2.2.2.2.2.1
  have Xml:=bk113.1.1.1.2.2.2
  have Xmm:=bk65.1.2.2.2.1.1
  have Xmp:=bk107.1.2.1.2.1.2
  have Xms:=bk43.2.2.2.1.1
  have Xmu:=bk49.1.2.2.1.1
  have Xmw:=bk113.2.2.2.1.1
  have Xmy:=bk43.1.2.2.2.1.1
  have XmA:=bk107.1.1.2.2.1.1
  have XmB:=bk113.2.1.1.1.1
  have XmE:=bk1.2.2.1.1.2.2
  have XmL:=bk1.1.2.2.1.1
  have XmR:=bk45.2.1.1.1.1
  have XmX:=bk107.2.2.2.2.1.1
  have Xnd:=bk49.2.1.2.1.2.1
  have Xne:=bk65.1.1.2.2.2.1
  have Xno:=bk45.2.1.1.2.2.2
  have Xnq:=bk65.2.1.2.1.2.1
  have Xns:=bk49.2.2.1.1.1
  have Xnw:=bk43.1.1.1.2.2.1
  have Xny:=bk49.1.2.1.1.2.2
  have XnI:=bk113.2.1.2.2.1
  have XnM:=bk107.1.2.2.1.2.1
  have XnQ:=bk45.1.2.1.1.2.1
  have XnR:=bk65.2.2.2.1.1
  have Xog:=bk113.2.2.1.1.2.2
  have Xoh:=bk43.1.2.2.2.2.1
  have Xok:=bk43.1.2.1.1.1
  have Xol:=bk113.1.2.2.2.2.1
  have Xom:=bk65.1.1.1.2.2.1
  have Xou:=bk113.2.2.2.2.1.2
  have Xox:=bk1.1.2.1.2.1.1
  have XoK:=bk43.2.2.2.2.2.2
  have XoM:=bk49.1.2.1.2.2.1
  have XoO:=bk113.2.2.1.2.2.2
  have XoP:=bk45.1.1.1.1.1
  have XoT:=bk107.1.1.2.2.2.2
  have XoU:=bk113.1.2.2.2.2.2
  have XoV:=bk65.1.1.2.1.2.2
  have XoX:=bk1.2.2.1.2.1.1
  have Xpe:=bk1.1.2.2.1.2.2
  have Xpm:=bk45.1.2.2.1.2.2
  have Xpp:=bk65.2.1.2.1.2.2
  have Xpx:=bk43.1.2.1.2.2.1
  have Xpz:=bk43.2.2.1.1.2.2
  have XpH:=bk49.1.1.1.2.2.1
  have XpI:=bk65.1.2.1.2.2.1
  have XpN:=bk65.2.2.2.2.2.1
  have XpO:=bk1.1.2.2.2.2.2
  have XpP:=bk113.1.1.2.2.2.1
  have XpT:=bk43.1.1.1.2.2.2
  have XpU:=bk107.2.2.1.2.2.2
  have XpZ:=bk107.1.2.2.2.2.2
  have Xqc:=bk113.2.1.2.1.2.1
  have Xqk:=bk107.1.2.2.1.2.2
  have Xql:=bk113.2.2.2.2.1.1
  have Xqz:=bk43.2.2.2.2.1.2
  have XqE:=bk113.2.2.1.1.2.1
  have XqH:=bk43.1.2.2.2.1.2
  have XqR:=bk107.1.2.1.2.2.1
  have XqS:=bk113.2.2.2.2.2.2
  have XqV:=bk1.1.2.2.1.2.1
  have XqW:=bk109.1.1.2.2.2.2
  have Xri:=bk43.2.2.2.2.2.1
  have Xrk:=bk49.1.2.1.2.1
  have Xrp:=bk43.2.1.1.2.1.1
  have Xrs:=bk107.1.1.2.2.2.1
  have Xrw:=bk1.2.2.1.1.1
  have XrI:=bk45.1.2.1.2.2.1
  have XrP:=bk43.1.1.2.1.1
  have XrQ:=bk107.2.2.2.1.2.2
  have XrV:=bk43.2.1.1.2.1.2
  have XrX:=bk43.2.2.1.2.1.1
  have Xsa:=bk49.2.1.1.1.2.1
  have Xsj:=bk49.1.1.2.1.2.1
  have Xso:=bk65.2.2.2.2.2.2
  have Xsq:=bk109.1.2.2.2.2.2
  have Xss:=bk49.2.2.1.2.2.1
  by_cases h31 : (∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
    have u95 := (R u31 (zs 30 (by decide)) 31)
    have u32 := (R u31 (R u29 (R u23 (zu 30 0 [31,28,22] (by decide)) 23) 29) 31)
    have u27 := (R u31 (R u29 (R u23 (zu 30 0 [28,26,22] (by decide)) 23) 29) 31)
    have u15 := (R u31 (R u29 (R u23 (zu 30 0 [28,22,14] (by decide)) 23) 29) 31)
    have u63 := (R u31 (R u29 (R u23 (zu 30 0 [28,22,62] (by decide)) 23) 29) 31)
    have good : Claims4 f s10544 := ⟨⟨⟨⟨⟨XaI,XeO,XiO,XaI⟩,⟨XaJ,XeP,(R (R XsF u12 12) u76 76),XaJ⟩,⟨(R XaK u88 88),XeQ,(R (R XsG u12 12) u76 76),(R XaK u88 88)⟩,⟨(R XaL u95 95),(R u90 XeR 90),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R XaL u95 95)⟩⟩,⟨⟨XaM,XeS,XsH,XaM⟩,⟨(R (R XaN u78 78) u93 93),(R (R XeT u16 16) u64 64),(R (R (R XsI u12 12) u15 15) u76 76),(R (R XaN u78 78) u93 93)⟩,⟨XaO,XeU,(R XsJ u16 16),XaO⟩,⟨(R u90 XaP 90),(R XsK u128 128),(R (R XsL u64 64) u128 128),(R u90 XaP 90)⟩⟩,⟨⟨XaQ,XeV,(R (R (R XsM u12 12) u15 15) u76 76),XaQ⟩,⟨(R u49 XaR 49),XeW,(R (R XsN u12 12) u76 76),(R u49 XaR 49)⟩,⟨(R u23 XaS 23),(R u102 XeX 102),XsO,(R u23 XaS 23)⟩,⟨(R u102 Xaa 102),(R XsP u128 128),(R u102 Xaa 102),(R u102 Xaa 102)⟩⟩,⟨⟨XaT,(R u45 XeY 45),(R (R XsQ u12 12) u76 76),XaT⟩,⟨(R XaU u87 87),XeZ,(R (R (R XsR u12 12) u32 32) u76 76),(R XaU u87 87)⟩,⟨(R (R XaV u26 26) u27 27),(R Xfa u64 64),(R XsS u16 16),(R (R XaV u26 26) u27 27)⟩,⟨(R u102 Xab 102),XsT,(R u102 Xab 102),(R u102 Xab 102)⟩⟩⟩,⟨⟨⟨XaW,(R u102 Xfb 102),XsU,XaW⟩,⟨XaX,Xfc,(R (R XsV u32 32) u78 78),XaX⟩,⟨(R (R XaY u87 87) u93 93),Xfd,(R (R XsW u12 12) u76 76),(R (R XaY u87 87) u93 93)⟩,⟨(R u90 XaZ 90),Xfe,(R (R XsX u64 64) u128 128),(R u90 XaZ 90)⟩⟩,⟨⟨Xba,Xff,XsY,Xba⟩,⟨Xbb,(R Xfg u128 128),(R (R (R (R XsZ u12 12) u15 15) u63 63) u76 76),Xbb⟩,⟨Xbc,Xfh,(R (R Xta u16 16) u88 88),Xbc⟩,⟨Xbd,bk109.2.2.2.1.2.2,(R (R (R Xtc u64 64) u88 88) u128 128),Xbd⟩⟩,⟨⟨(R Xbe u76 76),Xfi,(R (R Xtd u12 12) u76 76),(R Xbe u76 76)⟩,⟨(R u113 Xbf 113),Xfj,(R (R (R Xte u12 12) u27 27) u76 76),(R u113 Xbf 113)⟩,⟨(R u23 Xbg 23),(R u23 Xfk 23),Xtf,(R u23 Xbg 23)⟩,⟨Xac,(R (R Xtg u95 95) u128 128),Xac,Xac⟩⟩,⟨⟨(R u23 Xbh 23),Xfl,(R (zp true [19,26] [32] 0 1 (by decide)) u27 27),(R u23 Xbh 23)⟩,⟨Xbi,Xfm,(R (R Xth u12 12) u76 76),Xbi⟩,⟨(R u90 Xti 90),Xfn,(R (R (R Xtj u16 16) u64 64) u128 128),(R u90 Xti 90)⟩,⟨(R u102 Xad 102),Xtk,(R u102 Xad 102),(R u102 Xad 102)⟩⟩⟩,⟨⟨⟨Xbj,Xfo,Xtl,Xbj⟩,⟨Xbk,(R u45 Xfp 45),(R (R (R (R Xtm u12 12) u27 27) u76 76) u78 78),Xbk⟩,⟨(R (R Xbl u87 87) u93 93),Xfq,(R (R Xtn u32 32) u78 78),(R (R Xbl u87 87) u93 93)⟩,⟨Xbm,Xfr,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),Xbm⟩⟩,⟨⟨Xbn,Xfs,Xto,Xbn⟩,⟨(R Xbo u95 95),Xft,(R (R Xtp u12 12) u76 76),(R Xbo u95 95)⟩,⟨(R Xbp u88 88),(R Xfu u38 38),Xtq,(R Xbp u88 88)⟩,⟨(R u49 Xbq 49),(R (R Xtr u30 30) u64 64),(R (R (R Xts u30 30) u64 64) u128 128),(R u49 Xbq 49)⟩⟩,⟨⟨Xbr,Xfv,(R (R (R Xtt u12 12) u32 32) u76 76),Xbr⟩,⟨(R u90 Xbs 90),Xfw,(R (R (R Xtu u12 12) u27 27) u76 76),(R u90 Xbs 90)⟩,⟨(R u23 Xbt 23),(R Xfx u87 87),(R (R Xtv u64 64) u128 128),(R u23 Xbt 23)⟩,⟨Xae,XiP,Xae,Xae⟩⟩,⟨⟨(R Xbu u87 87),Xfy,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),(R Xbu u87 87)⟩,⟨Xbv,Xfz,(R (R Xtw u12 12) u76 76),Xbv⟩,⟨(R u90 Xbw 90),XfA,(R (R (R Xtx u16 16) u64 64) u128 128),(R u90 Xbw 90)⟩,⟨Xaf,Xty,Xaf,Xaf⟩⟩⟩,⟨⟨⟨Xbx,(R u102 XfB 102),Xtz,Xbx⟩,⟨Xby,(R u109 XfC 109),(R (R (R XtA u12 12) u15 15) u76 76),Xby⟩,⟨Xbz,XfD,(R (R XtB u32 32) u78 78),Xbz⟩,⟨(R u90 XbA 90),XfE,(zp false [20,24,53] [] 0 0 (by decide)),(R u90 XbA 90)⟩⟩,⟨⟨XbB,XfF,XtC,XbB⟩,⟨XbC,XfG,(R (R XtD u12 12) u76 76),XbC⟩,⟨(R u31 (R u23 XtE 23) 31),XfH,(R (R (R XtF u64 64) u88 88) u128 128),(R u31 (R u23 XtE 23) 31)⟩,⟨(R u113 XbD 113),XtG,(R (R XtH u64 64) u128 128),(R u113 XbD 113)⟩⟩,⟨⟨XbE,XfI,(R (R XtI u12 12) u76 76),XbE⟩,⟨XbF,XfJ,(R (R (R XtJ u12 12) u32 32) u76 76),XbF⟩,⟨XbG,XfK,(R (R XtK u16 16) u88 88),XbG⟩,⟨Xag,XtL,Xag,Xag⟩⟩,⟨⟨XbH,XfL,(R (R XtM u12 12) u76 76),XbH⟩,⟨XbI,XfM,(R (R XtN u12 12) u76 76),XbI⟩,⟨(R u90 XbJ 90),(R XfN u26 26),(R XtO u88 88),(R u90 XbJ 90)⟩,⟨Xah,XtP,Xah,Xah⟩⟩⟩⟩,⟨⟨⟨⟨XbK,XfO,XtQ,XbK⟩,⟨XbL,XfP,(R (R XtR u12 12) u76 76),XbL⟩,⟨(R XbM u88 88),XfQ,(R (R XtS u12 12) u76 76),(R XbM u88 88)⟩,⟨(R XbN u95 95),(R u90 XfR 90),(R (R (R XtT u64 64) u88 88) u128 128),(R XbN u95 95)⟩⟩,⟨⟨XbO,(R u45 XfS 45),XtU,XbO⟩,⟨(R (R XbP u16 16) u30 30),(R (R XfT u16 16) u64 64),(R (R (R XtV u12 12) u15 15) u76 76),(R (R XbP u16 16) u30 30)⟩,⟨XbQ,XfU,(R (R (R XtW u30 30) u64 64) u128 128),XbQ⟩,⟨(R u90 XbR 90),(R XtX u128 128),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R u90 XbR 90)⟩⟩,⟨⟨(R XbS u12 12),XfV,(R (R (R XtY u12 12) u15 15) u76 76),(R XbS u12 12)⟩,⟨(R u49 XbT 49),XfW,(R (R (R XtZ u12 12) u63 63) u76 76),(R u49 XbT 49)⟩,⟨(R u23 XbU 23),XfX,Xua,(R u23 XbU 23)⟩,⟨(R u102 Xai 102),(R Xub u128 128),(R u102 Xai 102),(R u102 Xai 102)⟩⟩,⟨⟨(R XbV u38 38),XfY,(R (R Xuc u12 12) u76 76),(R XbV u38 38)⟩,⟨XbW,XfZ,(R (R (R (R Xud u12 12) u32 32) u63 63) u76 76),XbW⟩,⟨(R u90 XbX 90),(R Xga u64 64),(R Xue u16 16),(R u90 XbX 90)⟩,⟨(R u102 Xaj 102),Xuf,(R u102 Xaj 102),(R u102 Xaj 102)⟩⟩⟩,⟨⟨⟨XbY,(R u102 Xgb 102),Xug,XbY⟩,⟨XbZ,(R u109 (R u102 Xgc 102) 109),(R Xuh u32 32),XbZ⟩,⟨(R (R Xca u87 87) u93 93),Xgd,(R (R (R Xui u12 12) u63 63) u76 76),(R (R Xca u87 87) u93 93)⟩,⟨(R u90 Xcb 90),Xge,(zp false [18,20,24] [] 0 0 (by decide)),(R u90 Xcb 90)⟩⟩,⟨⟨Xcc,Xgf,Xuj,Xcc⟩,⟨(R Xcd u95 95),(R Xgg u128 128),(R (R Xuk u12 12) u76 76),(R Xcd u95 95)⟩,⟨Xce,Xgh,(R Xul u16 16),Xce⟩,⟨(R (R (R Xcf u88 88) u95 95) u128 128),bk109.2.2.2.2.2.2,(R (R (R Xun u64 64) u88 88) u128 128),(R (R (R Xcf u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R Xcg u76 76),Xgi,(R (R Xuo u12 12) u76 76),(R Xcg u76 76)⟩,⟨(R u113 Xch 113),(R u113 Xgj 113),(R (R (R Xup u12 12) u27 27) u76 76),(R u113 Xch 113)⟩,⟨(R u31 (R u23 Xuq 23) 31),Xgk,(R Xur u16 16),(R u31 (R u23 Xuq 23) 31)⟩,⟨Xak,(R (R Xus u95 95) u128 128),Xak,Xak⟩⟩,⟨⟨Xci,Xgl,Xut,Xci⟩,⟨Xcj,Xgm,(R (R Xuu u12 12) u76 76),Xcj⟩,⟨(R u90 Xck 90),(R (R Xgn u88 88) u128 128),(R (R (R (R Xuv u16 16) u64 64) u88 88) u128 128),(R u90 Xck 90)⟩,⟨(R u102 Xal 102),Xuw,(R u102 Xal 102),(R u102 Xal 102)⟩⟩⟩,⟨⟨⟨Xcl,Xgo,Xux,Xcl⟩,⟨Xcm,(R u109 Xgp 109),(R (R (R (R Xuy u12 12) u32 32) u76 76) u78 78),Xcm⟩,⟨Xcn,Xgq,(R (R Xuz u32 32) u78 78),Xcn⟩,⟨Xco,Xgr,(R (R (R XuA u30 30) u64 64) u128 128),Xco⟩⟩,⟨⟨Xcp,Xgs,(R (R XuB u12 12) u76 76),Xcp⟩,⟨Xcq,(R u49 Xgt 49),(R (R (R XuC u12 12) u27 27) u76 76),Xcq⟩,⟨(R Xcr u88 88),(R u102 Xgu 102),(R XuD u88 88),(R Xcr u88 88)⟩,⟨(R u49 Xcs 49),(R (R XuE u30 30) u64 64),(R (R (R XuF u30 30) u64 64) u128 128),(R u49 Xcs 49)⟩⟩,⟨⟨Xct,Xgv,(R (R XuG u12 12) u76 76),Xct⟩,⟨(R u90 Xcu 90),Xgw,(R (R (R (R XuH u12 12) u27 27) u63 63) u76 76),(R u90 Xcu 90)⟩,⟨(R u23 Xcv 23),(R Xgx u87 87),(R XuI u16 16),(R u23 Xcv 23)⟩,⟨Xam,XuJ,Xam,Xam⟩⟩,⟨⟨(R Xcw u87 87),Xgy,(R XuK u32 32),(R Xcw u87 87)⟩,⟨Xcx,Xgz,(R (R XuL u12 12) u76 76),Xcx⟩,⟨(R u90 Xcy 90),XgA,(R (R (R XuM u16 16) u64 64) u128 128),(R u90 Xcy 90)⟩,⟨Xan,XuN,Xan,Xan⟩⟩⟩,⟨⟨⟨(R u65 Xcz 65),(R u102 XgB 102),XuO,(R u65 Xcz 65)⟩,⟨(R u45 (R u29 XcA 29) 45),XgC,(R (R (R (R XuP u12 12) u15 15) u27 27) u76 76),(R u45 (R u29 XcA 29) 45)⟩,⟨XcB,XgD,(R (R (R XuQ u30 30) u64 64) u128 128),XcB⟩,⟨XcC,(R XgE u64 64),(R XuR u30 30),XcC⟩⟩,⟨⟨XcD,XgF,XuS,XcD⟩,⟨(R (R XcE u76 76) u78 78),XgG,(R (R XuT u12 12) u76 76),(R (R XcE u76 76) u78 78)⟩,⟨(R u23 XcF 23),(R u102 XgH 102),(R (R (R XuU u30 30) u64 64) u128 128),(R u23 XcF 23)⟩,⟨XcG,(R XuV u128 128),(R (R XuW u64 64) u128 128),XcG⟩⟩,⟨⟨XcH,XgI,(R (R XuX u12 12) u76 76),XcH⟩,⟨(R XcI u87 87),XgJ,(R (R (R XuY u12 12) u32 32) u76 76),(R XcI u87 87)⟩,⟨XcJ,XgK,(R XuZ u16 16),XcJ⟩,⟨Xao,Xva,Xao,Xao⟩⟩,⟨⟨XcK,XgL,(R (R (R Xvb u12 12) u32 32) u76 76),XcK⟩,⟨XcL,XgM,(R (R Xvc u12 12) u76 76),XcL⟩,⟨(R u90 XcM 90),(R u90 XgN 90),(zp false [17,20,24] [] 0 0 (by decide)),(R u90 XcM 90)⟩,⟨Xap,Xvd,Xap,Xap⟩⟩⟩⟩,⟨⟨⟨⟨XcN,XgO,Xve,XcN⟩,⟨XcO,XgP,(R (R Xvf u12 12) u76 76),XcO⟩,⟨XcP,XgQ,(R (R Xvg u12 12) u76 76),XcP⟩,⟨(R XcQ u95 95),(R u90 XgR 90),(zp false [17,24,53] [] 0 0 (by decide)),(R XcQ u95 95)⟩⟩,⟨⟨XcR,(R u109 XgS 109),Xvh,XcR⟩,⟨(R (R XcS u16 16) u30 30),(R (R XgT u16 16) u64 64),(R (R (R Xvi u12 12) u15 15) u76 76),(R (R XcS u16 16) u30 30)⟩,⟨XcT,XgU,(R (R Xvj u64 64) u128 128),XcT⟩,⟨(R u90 XcU 90),Xvk,(R (R (R (R Xvl u30 30) u64 64) u88 88) u128 128),(R u90 XcU 90)⟩⟩,⟨⟨(R XcV u12 12),XgV,(R (R Xvm u12 12) u76 76),(R XcV u12 12)⟩,⟨(R u49 XcW 49),XgW,(R (R (R (R Xvn u12 12) u27 27) u32 32) u76 76),(R u49 XcW 49)⟩,⟨(R u31 (R u23 Xvo 23) 31),XgX,(R Xvp u88 88),(R u31 (R u23 Xvo 23) 31)⟩,⟨(R u102 Xaq 102),(R Xvq u128 128),(R u102 Xaq 102),(R u102 Xaq 102)⟩⟩,⟨⟨(R u102 XcX 102),XgY,(R (R (R Xvr u12 12) u63 63) u76 76),(R u102 XcX 102)⟩,⟨XcY,XgZ,(R (R Xvs u12 12) u76 76),XcY⟩,⟨(R XcZ u93 93),Xha,(R Xvt u16 16),(R XcZ u93 93)⟩,⟨(R u102 Xar 102),Xvu,(R u102 Xar 102),(R u102 Xar 102)⟩⟩⟩,⟨⟨⟨Xda,(R u102 Xhb 102),XiQ,Xda⟩,⟨(R (R Xdb u12 12) u26 26),Xhc,(R (R (R (R Xvv u12 12) u15 15) u76 76) u78 78),(R (R Xdb u12 12) u26 26)⟩,⟨(R Xdc u87 87),Xhd,(R (R (R Xvw u12 12) u63 63) u76 76),(R Xdc u87 87)⟩,⟨(R u90 Xdd 90),Xhe,(R (zp false [18,20,29] [] 0 0 (by decide)) u30 30),(R u90 Xdd 90)⟩⟩,⟨⟨Xde,Xhf,Xvx,Xde⟩,⟨(R Xdf u95 95),(R Xhg u128 128),(R (R Xvy u12 12) u76 76),(R Xdf u95 95)⟩,⟨Xdg,Xhh,Xvz,Xdg⟩,⟨(R (R (R Xdh u88 88) u95 95) u128 128),bk109.2.2.2.2.2.1,(R (R (R XvB u30 30) u64 64) u128 128),(R (R (R Xdh u88 88) u95 95) u128 128)⟩⟩,⟨⟨Xdi,Xhi,(R (R (R XvC u12 12) u27 27) u76 76),Xdi⟩,⟨(R u113 Xdj 113),Xhj,(R (R (R XvD u12 12) u27 27) u76 76),(R u113 Xdj 113)⟩,⟨(R u23 Xdk 23),Xhk,(R (R (R XvE u16 16) u64 64) u128 128),(R u23 Xdk 23)⟩,⟨Xas,Xhl,Xas,Xas⟩⟩,⟨⟨Xdl,Xhm,XvF,Xdl⟩,⟨Xdm,Xhn,(R (R (R XvG u12 12) u63 63) u76 76),Xdm⟩,⟨(R u90 Xdn 90),(R (R Xho u88 88) u128 128),(R (R (R XvH u16 16) u64 64) u128 128),(R u90 Xdn 90)⟩,⟨(R u102 Xat 102),XvI,(R u102 Xat 102),(R u102 Xat 102)⟩⟩⟩,⟨⟨⟨Xdo,(R u102 Xhp 102),XvJ,Xdo⟩,⟨Xdp,(R u109 Xhq 109),(R (R (R XvK u12 12) u76 76) u78 78),Xdp⟩,⟨Xdq,Xhr,(R (R XvL u32 32) u78 78),Xdq⟩,⟨(R u90 Xdr 90),Xhs,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R u90 Xdr 90)⟩⟩,⟨⟨Xds,Xht,(R (R XvM u12 12) u76 76),Xds⟩,⟨Xdt,Xhu,(R (R (R XvN u12 12) u32 32) u76 76),Xdt⟩,⟨(R Xdu u88 88),Xhv,XvO,(R Xdu u88 88)⟩,⟨(R u113 Xdv 113),(R XvP u30 30),(R (R (R XvQ u30 30) u64 64) u128 128),(R u113 Xdv 113)⟩⟩,⟨⟨Xdw,Xhw,(R (R XvR u12 12) u76 76),Xdw⟩,⟨Xdx,Xhx,(R (R (R XvS u12 12) u32 32) u76 76),Xdx⟩,⟨(R u23 Xdy 23),(R Xhy u87 87),(R (R (R XvT u16 16) u64 64) u128 128),(R u23 Xdy 23)⟩,⟨Xau,XvU,Xau,Xau⟩⟩,⟨⟨(R Xdz u87 87),Xhz,(R (R (R XvV u12 12) u76 76) u78 78),(R Xdz u87 87)⟩,⟨XdA,XhA,(R (R XvW u12 12) u76 76),XdA⟩,⟨(R u90 XdB 90),XhB,(R (R (R XvX u16 16) u64 64) u128 128),(R u90 XdB 90)⟩,⟨Xav,XvY,Xav,Xav⟩⟩⟩,⟨⟨⟨XdC,(R u102 XhC 102),Xhl,XdC⟩,⟨XdD,(R XhD u64 64),(R (R (R (R XvZ u12 12) u15 15) u32 32) u76 76),XdD⟩,⟨XdE,XhE,(R (R (R Xwa u30 30) u64 64) u128 128),XdE⟩,⟨(R u31 (R u29 Xwb 29) 31),(R XhF u128 128),(R (R (R Xwc u30 30) u64 64) u128 128),(R u31 (R u29 Xwb 29) 31)⟩⟩,⟨⟨XdF,XhG,(R Xwd u63 63),XdF⟩,⟨(R (R XdG u76 76) u78 78),XhH,(R (R Xwe u12 12) u76 76),(R (R XdG u76 76) u78 78)⟩,⟨(R u23 XdH 23),XhI,(R (R Xwf u64 64) u128 128),(R u23 XdH 23)⟩,⟨Xaw,(R Xwg u128 128),Xaw,Xaw⟩⟩,⟨⟨XdI,XhJ,(R (R Xwh u12 12) u76 76),XdI⟩,⟨(R XdJ u87 87),XhK,(R (R (R Xwi u12 12) u32 32) u76 76),(R XdJ u87 87)⟩,⟨(R XdK u32 32),XhL,(R Xwj u16 16),(R XdK u32 32)⟩,⟨(R Xax u38 38),Xwk,(R Xax u38 38),(R Xax u38 38)⟩⟩,⟨⟨XdL,XhM,(R (R Xwl u12 12) u76 76),XdL⟩,⟨(R XdM u88 88),XhN,(R (R Xwm u12 12) u76 76),(R XdM u88 88)⟩,⟨(R u90 XdN 90),(R u90 XhO 90),(R Xwn u30 30),(R u90 XdN 90)⟩,⟨Xay,Xwo,Xay,Xay⟩⟩⟩⟩,⟨⟨⟨⟨XdO,(R u102 XhP 102),Xwp,XdO⟩,⟨XdP,(R u109 (R u102 XhQ 102) 109),(R (R (R Xwq u12 12) u63 63) u76 76),XdP⟩,⟨(R u29 (R u23 XdQ 23) 29),XhR,(R (R (R Xwr u12 12) u63 63) u76 76),(R u29 (R u23 XdQ 23) 29)⟩,⟨(R XdR u95 95),(R u90 XhS 90),(R (R (R Xws u30 30) u64 64) u128 128),(R XdR u95 95)⟩⟩,⟨⟨XdS,(R u109 XhT 109),Xwt,XdS⟩,⟨XdT,XhU,(R (R (R Xwu u12 12) u15 15) u76 76),XdT⟩,⟨XdU,XhV,(R Xwv u16 16),XdU⟩,⟨(R (R XdV u78 78) u93 93),(R u45 (R u29 Xww 29) 45),(R (R (R Xwx u64 64) u88 88) u128 128),(R (R XdV u78 78) u93 93)⟩⟩,⟨⟨(R XdW u12 12),(R u107 XhW 107),(R (R Xwy u12 12) u76 76),(R XdW u12 12)⟩,⟨(R u113 XdX 113),XhX,(R (R (R Xwz u12 12) u27 27) u76 76),(R u113 XdX 113)⟩,⟨(R u31 (R u23 XwA 23) 31),XhY,(R (R (R XwB u30 30) u64 64) u128 128),(R u31 (R u23 XwA 23) 31)⟩,⟨Xaz,(R (R XwC u95 95) u128 128),Xaz,Xaz⟩⟩,⟨⟨(R XdY u78 78),XhZ,(R (zp true [19,26] [16] 1 0 (by decide)) u27 27),(R XdY u78 78)⟩,⟨XdZ,Xia,(R (R XwD u12 12) u76 76),XdZ⟩,⟨(R u90 Xea 90),Xib,(R XwE u16 16),(R u90 Xea 90)⟩,⟨(R u102 XaA 102),XwF,(R u102 XaA 102),(R u102 XaA 102)⟩⟩⟩,⟨⟨⟨Xeb,Xic,XwG,Xeb⟩,⟨(R (R Xec u76 76) u78 78),(R u109 (R u102 Xid 102) 109),(R (R (R XwH u12 12) u76 76) u78 78),(R (R Xec u76 76) u78 78)⟩,⟨(R Xed u93 93),Xie,(R (R (R XwI u12 12) u63 63) u76 76),(R Xed u93 93)⟩,⟨Xee,Xif,(R (R (zp false [18,20,63] [] 0 0 (by decide)) u64 64) u128 128),Xee⟩⟩,⟨⟨Xef,Xig,XwJ,Xef⟩,⟨(R Xeg u95 95),Xih,(R (R XwK u12 12) u76 76),(R Xeg u95 95)⟩,⟨(R Xeh u88 88),Xii,(R XwL u88 88),(R Xeh u88 88)⟩,⟨(R (R (R Xei u88 88) u95 95) u128 128),XwM,(R (R (R XwN u30 30) u64 64) u128 128),(R (R (R Xei u88 88) u95 95) u128 128)⟩⟩,⟨⟨Xej,Xij,(R (R (R XwO u12 12) u32 32) u76 76),Xej⟩,⟨Xek,Xik,(R (R (R XwP u12 12) u27 27) u76 76),Xek⟩,⟨(R u31 (R u23 XwQ 23) 31),Xil,(R (R (R XwR u64 64) u88 88) u128 128),(R u31 (R u23 XwQ 23) 31)⟩,⟨XaB,XiR,XaB,XaB⟩⟩,⟨⟨Xel,Xim,XwS,Xel⟩,⟨Xem,Xin,(R (R XwT u12 12) u76 76),Xem⟩,⟨(R u90 Xen 90),Xio,(R (R (R (R XwU u16 16) u30 30) u64 64) u128 128),(R u90 Xen 90)⟩,⟨XaC,XwV,XaC,XaC⟩⟩⟩,⟨⟨⟨Xeo,(R u102 Xip 102),XwW,Xeo⟩,⟨Xep,(R u109 Xiq 109),(R (R (R (R XwX u12 12) u63 63) u76 76) u78 78),Xep⟩,⟨Xeq,Xir,(R (R XwY u32 32) u78 78),Xeq⟩,⟨(R u90 Xer 90),Xis,(R (R (R XwZ u64 64) u88 88) u128 128),(R u90 Xer 90)⟩⟩,⟨⟨Xes,Xit,(R Xxa u32 32),Xes⟩,⟨Xet,Xiu,(R (R Xxb u12 12) u76 76),Xet⟩,⟨(R u23 Xeu 23),(R u102 Xiv 102),(R Xxc u88 88),(R u23 Xeu 23)⟩,⟨(R u113 Xev 113),Xxd,(R (R (R Xxe u30 30) u64 64) u128 128),(R u113 Xev 113)⟩⟩,⟨⟨Xew,Xiw,(R (R Xxf u12 12) u76 76),Xew⟩,⟨(R Xex u27 27),Xix,(R (R (R Xxg u12 12) u32 32) u76 76),(R Xex u27 27)⟩,⟨(R u23 Xey 23),(R Xiy u87 87),(R Xxh u16 16),(R u23 Xey 23)⟩,⟨XaD,Xxi,XaD,XaD⟩⟩,⟨⟨(R Xez u87 87),(R u109 Xiz 109),(R (R (R Xxj u12 12) u15 15) u76 76),(R Xez u87 87)⟩,⟨XeA,XiA,(R (R Xxk u12 12) u76 76),XeA⟩,⟨(R u90 XeB 90),XiB,(R (R (R Xxl u16 16) u64 64) u128 128),(R u90 XeB 90)⟩,⟨XaE,Xxm,XaE,XaE⟩⟩⟩,⟨⟨⟨XeC,(R u102 XiC 102),Xxn,XeC⟩,⟨XeD,(R XiD u16 16),(R (R (R Xxo u12 12) u15 15) u76 76),XeD⟩,⟨XeE,XiE,(R Xxp u88 88),XeE⟩,⟨(R (R u29 XeF 29) u30 30),(R Xxq u128 128),(R (R Xxr u64 64) u128 128),(R (R u29 XeF 29) u30 30)⟩⟩,⟨⟨XeG,XiF,(R (R (R Xxs u12 12) u76 76) u78 78),XeG⟩,⟨(R XeH u78 78),XiG,(R (R Xxt u12 12) u76 76),(R XeH u78 78)⟩,⟨(R u31 (R u23 Xxu 23) 31),(R u102 XiH 102),(R Xxv u16 16),(R u31 (R u23 Xxu 23) 31)⟩,⟨(R XaF u38 38),(R Xxw u128 128),(R XaF u38 38),(R XaF u38 38)⟩⟩,⟨⟨XeI,(R XiI u76 76),(R (R Xxx u12 12) u76 76),XeI⟩,⟨XeJ,XiJ,(R (R (R Xxy u12 12) u32 32) u76 76),XeJ⟩,⟨XeK,(R XiK u64 64),(R (R Xxz u16 16) u30 30),XeK⟩,⟨(R u109 (R u102 XaG 102) 109),XxA,(R u109 (R u102 XaG 102) 109),(R u109 (R u102 XaG 102) 109)⟩⟩,⟨⟨XeL,XiL,(R (R XxB u12 12) u76 76),XeL⟩,⟨(R XeM u88 88),XiM,(R (R (R XxC u12 12) u63 63) u76 76),(R XeM u88 88)⟩,⟨(R XeN u95 95),(R u90 XiN 90),XxD,(R XeN u95 95)⟩,⟨XaH,XxE,XaH,XaH⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p10544 ok10544)
  · have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
    have good : Claims4 f s38974 := ⟨⟨⟨⟨⟨⟨XaI,(zb 5 4 (by decide)),XaI,XaI⟩,⟨XiS,(zp true [47,61] [32] 0 1 (by decide)),XiS,XiS⟩,⟨XaD,(zp true [21,59,62] [] 0 0 (by decide)),XaD,XaD⟩,⟨XiT,(R (zp false [6,30,39] [] 0 0 (by decide)) u31 31),XiT,XiT⟩⟩,⟨⟨XiU,XuN,XiU,XiU⟩,⟨XiV,(R (R XuP u12 12) u76 76),XiV,XiV⟩,⟨XiW,(R (zp false [5,29] [40] 1 0 (by decide)) u30 30),XiW,XiW⟩,⟨(R Xfu u38 38),(R (R (zp false [17,18,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xfu u38 38),(R Xfu u38 38)⟩⟩,⟨⟨XiX,XsH,XiX,XiX⟩,⟨(R u90 XeB 90),(R (R Xwm u12 12) u76 76),(R u90 XeB 90),(R u90 XeB 90)⟩,⟨XiF,(R (zp false [27,30] [40] 1 0 (by decide)) u31 31),XiF,XiF⟩,⟨(R (R XiY u88 88) u128 128),(R (zp false [23,27,54] [] 0 0 (by decide)) u88 88),(R (R XiY u88 88) u128 128),(R (R XiY u88 88) u128 128)⟩⟩,⟨⟨(R XiZ u30 30),(R (R (zp true [11,55] [16] 0 0 (by decide)) u12 12) u76 76),(R XiZ u30 30),(R XiZ u30 30)⟩,⟨Xja,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Xja,Xja⟩,⟨(R u109 XfC 109),(R (R (R (zp false [3,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),(R u109 XfC 109),(R u109 XfC 109)⟩,⟨(R Xjb u128 128),(R (R XuW u64 64) u128 128),(R Xjb u128 128),(R Xjb u128 128)⟩⟩⟩,⟨⟨⟨Xeo,Xvu,Xeo,Xeo⟩,⟨Xjc,(R (R XxB u12 12) u76 76),Xjc,Xjc⟩,⟨Xjd,(zp true [31,38,59] [] 0 0 (by decide)),Xjd,Xjd⟩,⟨XfM,(R XuI u16 16),XfM,XfM⟩⟩,⟨⟨Xje,(zb 39 4 (by decide)),Xje,Xje⟩,⟨(R u23 Xjf 23),(R (R Xtp u12 12) u76 76),(R u23 Xjf 23),(R u23 Xjf 23)⟩,⟨Xic,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),Xic,Xic⟩,⟨(R u102 Xjg 102),(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),(R u102 Xjg 102),(R u102 Xjg 102)⟩⟩,⟨⟨Xjh,(zb 62 3 (by decide)),Xjh,Xjh⟩,⟨(R Xji u31 31),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Xji u31 31),(R Xji u31 31)⟩,⟨Xfv,(R (zp false [30,54] [40] 1 0 (by decide)) u31 31),Xfv,Xfv⟩,⟨(R Xjj u26 26),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R Xjj u26 26),(R Xjj u26 26)⟩⟩,⟨⟨Xdf,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Xdf,Xdf⟩,⟨(R (R (R Xjk u16 16) u30 30) u64 64),(zp true [14,19,62] [] 0 0 (by decide)),(R (R (R Xjk u16 16) u30 30) u64 64),(R (R (R Xjk u16 16) u30 30) u64 64)⟩,⟨Xft,Xvz,Xft,Xft⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨Xjl,(zb 22 3 (by decide)),Xjl,Xjl⟩,⟨(R XaK u88 88),(zp true [7,21,55] [] 0 0 (by decide)),(R XaK u88 88),(R XaK u88 88)⟩,⟨(R u102 Xjm 102),(zp true [35,61,62] [] 0 0 (by decide)),(R u102 Xjm 102),(R u102 Xjm 102)⟩,⟨Xjn,(R Xue u16 16),Xjn,Xjn⟩⟩,⟨⟨(R Xjo u38 38),Xwp,(R Xjo u38 38),(R Xjo u38 38)⟩,⟨Xjp,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u12 12) u76 76),Xjp,Xjp⟩,⟨(R u45 XfS 45),(zp false [17,27] [40] 1 0 (by decide)),(R u45 XfS 45),(R u45 XfS 45)⟩,⟨Xjq,(zp false [18,27,51] [] 0 0 (by decide)),Xjq,Xjq⟩⟩,⟨⟨Xjr,(R (R (R (zp true [11,13] [16] 1 0 (by decide)) u12 12) u76 76) u78 78),Xjr,Xjr⟩,⟨XcQ,(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),XcQ,XcQ⟩,⟨Xjs,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Xjs,Xjs⟩,⟨(R u90 XhS 90),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u31 31),(R u90 XhS 90),(R u90 XhS 90)⟩⟩,⟨⟨(R u113 XdX 113),(zp true [14,35] [32] 0 1 (by decide)),(R u113 XdX 113),(R u113 XdX 113)⟩,⟨(R u113 XbD 113),(zp true [14,41,61] [] 0 0 (by decide)),(R u113 XbD 113),(R u113 XbD 113)⟩,⟨Xfj,(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),Xfj,Xfj⟩,(R Xub u128 128)⟩⟩,⟨⟨⟨XdF,XwV,XdF,XdF⟩,⟨XcB,(zp true [7,59,62] [] 0 0 (by decide)),XcB,XcB⟩,⟨Xjt,(zp false [3,5] [40] 1 0 (by decide)),Xjt,Xjt⟩,⟨Xju,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),Xju,Xju⟩⟩,⟨⟨(R u23 Xjv 23),XvJ,(R u23 Xjv 23),(R u23 Xjv 23)⟩,⟨(R u90 XbX 90),(R (R (zp true [11,35,38] [] 0 0 (by decide)) u12 12) u76 76),(R u90 XbX 90),(R u90 XbX 90)⟩,⟨Xjw,(R (R (zp false [18,63] [40] 1 0 (by decide)) u64 64) u128 128),Xjw,Xjw⟩,⟨XhL,(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),XhL,XhL⟩⟩,⟨⟨Xjx,(R (R (zp true [11,26] [32] 0 0 (by decide)) u12 12) u76 76),Xjx,Xjx⟩,⟨(R u90 Xer 90),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u90 Xer 90),(R u90 Xer 90)⟩,⟨XiL,(zp false [3,18,27] [] 0 0 (by decide)),XiL,XiL⟩,⟨Xgr,(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xgr,Xgr⟩⟩,⟨⟨Xjy,(zp true [35,47] [32] 0 1 (by decide)),Xjy,Xjy⟩,⟨Xak,(zp true [19,47,62] [] 0 0 (by decide)),Xak,Xak⟩,⟨XgJ,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),XgJ,XgJ⟩,Xhl⟩⟩⟩,⟨⟨⟨⟨XcN,(zb 7 3 (by decide)),XcN,XcN⟩,⟨Xjz,(zp true [55,61] [32] 0 1 (by decide)),Xjz,Xjz⟩,⟨XjA,(zp true [26,41,59] [] 0 0 (by decide)),XjA,XjA⟩,⟨Xfz,Xtf,Xfz,Xfz⟩⟩,⟨⟨(R XjB u76 76),Xxm,(R XjB u76 76),(R XjB u76 76)⟩,⟨(R Xbp u88 88),(R (R Xxo u12 12) u76 76),(R Xbp u88 88),(R Xbp u88 88)⟩,⟨XjC,(zp false [6,18] [40] 1 0 (by decide)),XjC,XjC⟩,⟨(R u102 XjD 102),XxD,(R u102 XjD 102),(R u102 XjD 102)⟩⟩,⟨⟨XcK,Xvh,XcK,XcK⟩,⟨(R u90 XjE 90),(R (R Xvg u12 12) u76 76),(R u90 XjE 90),(R u90 XjE 90)⟩,⟨XjF,(zp false [27,54] [40] 1 0 (by decide)),XjF,XjF⟩,⟨XjG,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u88 88),XjG,XjG⟩⟩,⟨⟨(R (R XjH u16 16) u31 31),(R (R (zp true [11,59] [16] 0 0 (by decide)) u12 12) u76 76),(R (R XjH u16 16) u31 31),(R (R XjH u16 16) u31 31)⟩,⟨(R (R XjI u87 87) u93 93),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R (R XjI u87 87) u93 93),(R (R XjI u87 87) u93 93)⟩,⟨(R (R XeT u16 16) u64 64),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R (R XeT u16 16) u64 64),(R (R XeT u16 16) u64 64)⟩,(R XsK u128 128)⟩⟩,⟨⟨⟨XeC,(zb 14 3 (by decide)),XeC,XeC⟩,⟨Xbv,(R (R Xwq u12 12) u76 76),Xbv,Xbv⟩,⟨(R u109 (R u102 XaG 102) 109),(zp true [31,47,59] [] 0 0 (by decide)),(R u109 (R u102 XaG 102) 109),(R u109 (R u102 XaG 102) 109)⟩,⟨XiM,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),XiM,XiM⟩⟩,⟨⟨XcH,(zb 41 4 (by decide)),XcH,XcH⟩,⟨(R (R u23 XjJ 23) u31 31),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u12 12) u76 76),(R (R u23 XjJ 23) u31 31),(R (R u23 XjJ 23) u31 31)⟩,⟨Xgo,(zp false [9,54] [40] 1 0 (by decide)),Xgo,Xgo⟩,⟨(R u23 XjK 23),(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R u23 XjK 23),(R u23 XjK 23)⟩⟩,⟨⟨XdP,(R (R XuB u12 12) u76 76),XdP,XdP⟩,⟨XjL,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),XjL,XjL⟩,⟨XfI,(R (R (zp false [33,63] [40] 1 0 (by decide)) u64 64) u128 128),XfI,XfI⟩,⟨XjM,(R (R (R Xtc u64 64) u88 88) u128 128),XjM,XjM⟩⟩,⟨⟨Xdt,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Xdt,Xdt⟩,⟨Xbd,(zp true [14,21,59] [] 0 0 (by decide)),Xbd,Xbd⟩,⟨Xiu,Xtq,Xiu,Xiu⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩⟩,⟨⟨⟨XjN,(zb 23 4 (by decide)),XjN,XjN⟩,⟨(R u29 (R u23 XjO 23) 29),(zp true [7,31,38] [] 0 0 (by decide)),(R u29 (R u23 XjO 23) 29),(R u29 (R u23 XjO 23) 29)⟩,⟨(R u102 XjP 102),(zp true [38,61,62] [] 0 0 (by decide)),(R u102 XjP 102),(R u102 XjP 102)⟩,⟨XjQ,(R (R (R Xtj u16 16) u64 64) u128 128),XjQ,XjQ⟩⟩,⟨⟨XjR,(zb 47 5 (by decide)),XjR,XjR⟩,⟨XjS,(R (R XvD u12 12) u76 76),XjS,XjS⟩,⟨(R u109 XjT 109),(zp false [17,39] [40] 1 0 (by decide)),(R u109 XjT 109),(R u109 XjT 109)⟩,⟨(R Xhy u87 87),(R (zp false [18,29,54] [] 0 0 (by decide)) u30 30),(R Xhy u87 87),(R Xhy u87 87)⟩⟩,⟨⟨XjU,(R (R XsM u12 12) u76 76),XjU,XjU⟩,⟨XjV,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),XjV,XjV⟩,⟨Xfl,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),Xfl,Xfl⟩,⟨XjW,(R (R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u30 30) u31 31) u64 64) u128 128),XjW,XjW⟩⟩,⟨⟨XjX,(zp true [19,59] [32] 0 1 (by decide)),XjX,XjX⟩,⟨Xaw,(zp true [14,55,59] [] 0 0 (by decide)),Xaw,Xaw⟩,⟨Xhj,(R (R Xwf u64 64) u128 128),Xhj,Xhj⟩,(R (R (zl 62 0 [63,58,54,46,30] (by decide)) u31 31) u64 64)⟩⟩,⟨⟨⟨XjY,(zb 28 5 (by decide)),XjY,XjY⟩,⟨XbQ,(R (R (R Xtm u12 12) u76 76) u78 78),XbQ,XbQ⟩,⟨XjZ,(zp false [3,17] [46] 0 1 (by decide)),XjZ,XjZ⟩,⟨XfU,(R (R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u31 31) u64 64) u128 128),XfU,XfU⟩⟩,⟨⟨Xdl,(zb 55 0 (by decide)),Xdl,Xdl⟩,⟨(R u90 Xka 90),(R (R Xth u12 12) u76 76),(R u90 Xka 90),(R u90 Xka 90)⟩,⟨Xkb,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u88 88),Xkb,Xkb⟩,⟨Xkc,(R (R (R Xwc u30 30) u64 64) u128 128),Xkc,Xkc⟩⟩,⟨⟨(R Xkd u76 76),(R (R (zp true [11,31] [32] 0 0 (by decide)) u12 12) u76 76),(R Xkd u76 76),(R Xkd u76 76)⟩,⟨(R u29 Xke 29),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u29 Xke 29),(R u29 Xke 29)⟩,⟨(R u109 (R u102 XhQ 102) 109),(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),(R u109 (R u102 XhQ 102) 109),(R u109 (R u102 XhQ 102) 109)⟩,⟨XfE,(R (R XtH u64 64) u128 128),XfE,XfE⟩⟩,⟨⟨(R u23 Xkf 23),(zp true [35,62] [16] 1 0 (by decide)),(R u23 Xkf 23),(R u23 Xkf 23)⟩,⟨Xkg,(zp true [21,26,59] [] 0 0 (by decide)),Xkg,Xkg⟩,⟨XeZ,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u88 88),XeZ,XeZ⟩,XiO⟩⟩⟩,⟨⟨⟨⟨XbY,(zb 9 2 (by decide)),XbY,XbY⟩,⟨Xkh,(R (R Xxj u12 12) u76 76),Xkh,Xkh⟩,⟨Xki,(zp true [31,35,38] [] 0 0 (by decide)),Xki,Xki⟩,⟨Xkj,(R Xur u16 16),Xkj,Xkj⟩⟩,⟨⟨Xdi,(zb 36 5 (by decide)),Xdi,Xdi⟩,⟨(R u23 Xeu 23),(R (R Xwu u12 12) u76 76),(R u23 Xeu 23),(R u23 Xeu 23)⟩,⟨XgO,(R (zp false [6,30] [40] 1 0 (by decide)) u31 31),XgO,XgO⟩,⟨(R u102 Xiv 102),(R (R (zp false [17,23,30] [] 0 0 (by decide)) u31 31) u88 88),(R u102 Xiv 102),(R u102 Xiv 102)⟩⟩,⟨⟨XeL,(zb 61 2 (by decide)),XeL,XeL⟩,⟨(R u90 Xkk 90),(R (R Xui u12 12) u76 76),(R u90 Xkk 90),(R u90 Xkk 90)⟩,⟨XgV,(R (zp false [29,39] [40] 1 0 (by decide)) u30 30),XgV,XgV⟩,⟨Xkl,(R (R (R (R Xvl u30 30) u64 64) u88 88) u128 128),Xkl,Xkl⟩⟩,⟨⟨XdT,(R (R (zp true [11,61] [16] 0 0 (by decide)) u12 12) u76 76),XdT,XdT⟩,⟨(R Xkm u87 87),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R Xkm u87 87),(R Xkm u87 87)⟩,⟨(R Xfg u128 128),(zp false [5,9,17] [] 0 0 (by decide)),(R Xfg u128 128),(R Xfg u128 128)⟩,bk45.2.2.2.1.2.1⟩⟩,⟨⟨⟨Xkn,(zb 17 1 (by decide)),Xkn,Xkn⟩,⟨XbI,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),XbI,XbI⟩,⟨Xko,(zp true [31,55,61] [] 0 0 (by decide)),Xko,Xko⟩,⟨XfQ,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),XfQ,XfQ⟩⟩,⟨⟨Xkp,(zb 42 4 (by decide)),Xkp,Xkp⟩,⟨(R u23 Xbt 23),(R (R (zp true [11,21,38] [] 0 0 (by decide)) u12 12) u76 76),(R u23 Xbt 23),(R u23 Xbt 23)⟩,⟨(R u102 XgB 102),(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),(R u102 XgB 102),(R u102 XgB 102)⟩,⟨(R u23 Xkq 23),(zp false [18,20,54] [] 0 0 (by decide)),(R u23 Xkq 23),(R u23 Xkq 23)⟩⟩,⟨⟨(R Xkr u88 88),Xxa,(R Xkr u88 88),(R Xkr u88 88)⟩,⟨Xks,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Xks,Xks⟩,⟨Xkt,(R (R (zp false [51,63] [40] 1 0 (by decide)) u64 64) u128 128),Xkt,Xkt⟩,⟨Xku,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u31 31),Xku,Xku⟩⟩,⟨⟨(R (R XdG u76 76) u78 78),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R (R XdG u76 76) u78 78),(R (R XdG u76 76) u78 78)⟩,⟨(R (R Xdh u88 88) u128 128),(zp true [14,31,55] [] 0 0 (by decide)),(R (R Xdh u88 88) u128 128),(R (R Xdh u88 88) u128 128)⟩,⟨XhH,XvO,XhH,XhH⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨Xbn,(zb 24 4 (by decide)),Xbn,Xbn⟩,⟨(R (R Xca u87 87) u93 93),(zp true [7,31,62] [] 0 0 (by decide)),(R (R Xca u87 87) u93 93),(R (R Xca u87 87) u93 93)⟩,⟨(R u102 XaA 102),(zp true [41,55,61] [] 0 0 (by decide)),(R u102 XaA 102),(R u102 XaA 102)⟩,⟨Xkv,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Xkv,Xkv⟩⟩,⟨⟨Xkw,(zb 48 4 (by decide)),Xkw,Xkw⟩,⟨XcJ,(R (R XvS u12 12) u76 76),XcJ,XcJ⟩,⟨Xgf,(zp false [17,54] [40] 1 0 (by decide)),Xgf,Xgf⟩,⟨Xkx,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u88 88),Xkx,Xkx⟩⟩,⟨⟨(R u90 Xky 90),(R (R (zp true [11,19] [32] 0 0 (by decide)) u12 12) u76 76),(R u90 Xky 90),(R u90 Xky 90)⟩,⟨(R (R Xkz u12 12) u26 26),(R Xtn u78 78),(R (R Xkz u12 12) u26 26),(R (R Xkz u12 12) u26 26)⟩,⟨Xfy,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),Xfy,Xfy⟩,⟨XkA,(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),XkA,XkA⟩⟩,⟨⟨(R XkB u26 26),(zp true [21,59] [32] 0 1 (by decide)),(R XkB u26 26),(R XkB u26 26)⟩,⟨(R u102 Xai 102),(zp true [19,26,41] [] 0 0 (by decide)),(R u102 Xai 102),(R u102 Xai 102)⟩,⟨Xik,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Xik,Xik⟩,(R Xvq u128 128)⟩⟩,⟨⟨⟨(R XbS u12 12),(zb 31 2 (by decide)),(R XbS u12 12),(R XbS u12 12)⟩,⟨XkC,(R (R (R XvK u12 12) u76 76) u78 78),XkC,XkC⟩,⟨Xaf,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),Xaf,Xaf⟩,⟨XhV,(R (R (R XuM u16 16) u64 64) u128 128),XhV,XhV⟩⟩,⟨⟨XkD,(zb 55 4 (by decide)),XkD,XkD⟩,⟨(R u90 XkE 90),(R (R Xtw u12 12) u76 76),(R u90 XkE 90),(R u90 XkE 90)⟩,⟨XkF,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),XkF,XkF⟩,⟨Xha,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xha,Xha⟩⟩,⟨⟨(R u45 (R u29 XkG 29) 45),(R (R XuG u12 12) u76 76),(R u45 (R u29 XkG 29) 45),(R u45 (R u29 XkG 29) 45)⟩,⟨(R (R (R u29 XkH 29) u30 30) u31 31),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R (R (R u29 XkH 29) u30 30) u31 31),(R (R (R u29 XkH 29) u30 30) u31 31)⟩,⟨(R u109 (R u102 Xid 102) 109),(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),(R u109 (R u102 Xid 102) 109),(R u109 (R u102 Xid 102) 109)⟩,⟨XkI,(zp false [39,51,57] [] 0 0 (by decide)),XkI,XkI⟩⟩,⟨⟨XkJ,(zp true [41,47] [32] 0 0 (by decide)),XkJ,XkJ⟩,⟨XaB,(zp true [21,41,47] [] 0 0 (by decide)),XaB,XaB⟩,⟨XkK,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),XkK,XkK⟩,XuJ⟩⟩⟩,⟨⟨⟨⟨Xbj,(zb 13 0 (by decide)),Xbj,Xbj⟩,⟨XkL,(R (R Xvb u12 12) u76 76),XkL,XkL⟩,⟨XkM,(zp true [31,35,61] [] 0 0 (by decide)),XkM,XkM⟩,⟨XkN,(R (R (R XwR u64 64) u88 88) u128 128),XkN,XkN⟩⟩,⟨⟨Xej,(zb 38 3 (by decide)),Xej,Xej⟩,⟨(R u23 XbU 23),(R (R (zp true [11,19,31] [] 0 0 (by decide)) u12 12) u76 76),(R u23 XbU 23),(R u23 XbU 23)⟩,⟨(R u102 Xfb 102),(zp false [6,57] [40] 1 0 (by decide)),(R u102 Xfb 102),(R u102 Xfb 102)⟩,⟨(R u102 XiH 102),(zp false [17,27,51] [] 0 0 (by decide)),(R u102 XiH 102),(R u102 XiH 102)⟩⟩,⟨⟨XaJ,(zb 62 0 (by decide)),XaJ,XaJ⟩,⟨XkO,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),XkO,XkO⟩,⟨XkP,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),XkP,XkP⟩,⟨XhB,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),XhB,XhB⟩⟩,⟨⟨XkQ,(R (R (zp true [11,62] [16] 0 0 (by decide)) u12 12) u76 76),XkQ,XkQ⟩,⟨(R (R (R XkR u30 30) u31 31) u64 64),(zp true [14,19,47] [] 0 0 (by decide)),(R (R (R XkR u30 30) u31 31) u64 64),(R (R (R XkR u30 30) u31 31) u64 64)⟩,⟨(R XkS u128 128),(R (R Xta u16 16) u88 88),(R XkS u128 128),(R XkS u128 128)⟩,(R u45 (R u29 (zu 60 0 [52,44,28] (by decide)) 29) 45)⟩⟩,⟨⟨⟨XkT,(zb 17 5 (by decide)),XkT,XkT⟩,⟨XkU,(zp true [7,19,31] [] 0 0 (by decide)),XkU,XkU⟩,⟨(R u102 XkV 102),(zp true [35,38,41] [] 0 0 (by decide)),(R u102 XkV 102),(R u102 XkV 102)⟩,⟨Xfd,(R Xwj u16 16),Xfd,Xfd⟩⟩,⟨⟨(R XkW u38 38),(zb 44 4 (by decide)),(R XkW u38 38),(R XkW u38 38)⟩,⟨(R u23 XkX 23),(R (R Xxt u12 12) u76 76),(R u23 XkX 23),(R u23 XkX 23)⟩,⟨XkY,(zp false [17,18] [40] 0 0 (by decide)),XkY,XkY⟩,⟨Xhk,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Xhk,Xhk⟩⟩,⟨⟨XkZ,XtC,XkZ,XkZ⟩,⟨XeN,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),XeN,XeN⟩,⟨Xla,(R (R (zp false [54,63] [40] 1 0 (by decide)) u64 64) u128 128),Xla,Xla⟩,⟨(R u90 XeR 90),(R (R (R (zp false [27,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),(R u90 XeR 90),(R u90 XeR 90)⟩⟩,⟨⟨(R u49 XaR 49),(zp true [14,19] [16] 1 0 (by decide)),(R u49 XaR 49),(R u49 XaR 49)⟩,⟨(R u49 Xbq 49),(zp true [14,35,59] [] 0 0 (by decide)),(R u49 Xbq 49),(R u49 Xbq 49)⟩,⟨Xlb,(R Xxc u88 88),Xlb,Xlb⟩,(R Xwg u128 128)⟩⟩,⟨⟨⟨Xes,(zb 26 2 (by decide)),Xes,Xes⟩,⟨Xcn,(zp true [7,55,59] [] 0 0 (by decide)),Xcn,Xcn⟩,⟨Xlc,(zp true [47,55,61] [] 0 0 (by decide)),Xlc,Xlc⟩,⟨Xld,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Xld,Xld⟩⟩,⟨⟨(R u23 Xbh 23),(zb 51 2 (by decide)),(R u23 Xbh 23),(R u23 Xbh 23)⟩,⟨(R u29 Xle 29),(R (R Xwi u12 12) u76 76),(R u29 Xle 29),(R u29 Xle 29)⟩,⟨Xlf,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),Xlf,Xlf⟩,⟨Xlg,(zp false [20,24,54] [] 0 0 (by decide)),Xlg,Xlg⟩⟩,⟨⟨Xlh,(R (R (zp true [11,21] [32] 0 0 (by decide)) u12 12) u76 76),Xlh,Xlh⟩,⟨Xee,(R XvL u78 78),Xee,Xee⟩,⟨Xli,(R (zp false [3,17,29] [] 0 0 (by decide)) u30 30),Xli,Xli⟩,⟨Xhe,(R (zp false [29,51,57] [] 0 0 (by decide)) u30 30),Xhe,Xhe⟩⟩,⟨⟨(R u90 Xcu 90),(zp true [31,59] [32] 0 1 (by decide)),(R u90 Xcu 90),(R u90 Xcu 90)⟩,⟨(R u102 Xlj 102),(zp true [19,41,62] [] 0 0 (by decide)),(R u102 Xlj 102),(R u102 Xlj 102)⟩,⟨Xlk,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),Xlk,Xlk⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Xll,Xty,Xll,Xll⟩,⟨Xlm,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Xlm,Xlm⟩,⟨Xln,(zp false [3,51] [46] 0 1 (by decide)),Xln,Xln⟩,⟨Xhh,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Xhh,Xhh⟩⟩,⟨⟨(R Xez u87 87),Xhl,(R Xez u87 87),(R Xez u87 87)⟩,⟨(R u90 Xlo 90),(R (R (zp true [11,38,62] [] 0 0 (by decide)) u12 12) u76 76),(R u90 Xlo 90),(R u90 Xlo 90)⟩,⟨(R u43 Xlp 43),(zp false [24,51] [40] 1 0 (by decide)),(R u43 Xlp 43),(R u43 Xlp 43)⟩,⟨(R Xlq u128 128),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),(R Xlq u128 128),(R Xlq u128 128)⟩⟩,⟨⟨(R (R Xlr u16 16) u30 30),(R (R (zp true [11,47] [16] 0 0 (by decide)) u12 12) u76 76),(R (R Xlr u16 16) u30 30),(R (R Xlr u16 16) u30 30)⟩,⟨(R u90 XbR 90),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R u90 XbR 90),(R u90 XbR 90)⟩,⟨(R u45 Xls 45),(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),(R u45 Xls 45),(R u45 Xls 45)⟩,⟨Xlt,(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xlt,Xlt⟩⟩,⟨⟨XeJ,(zp true [41,61] [32] 0 1 (by decide)),XeJ,XeJ⟩,⟨Xam,(zp true [21,47,59] [] 0 0 (by decide)),Xam,Xam⟩,⟨Xia,(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),Xia,Xia⟩,(zb 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xlu,(zb 5 5 (by decide)),Xlu,Xlu⟩,⟨Xlv,(zp true [47,62] [16] 1 0 (by decide)),Xlv,Xlv⟩,⟨Xlw,(zp true [26,31,47] [] 0 0 (by decide)),Xlw,Xlw⟩,⟨Xgm,(R (zp false [6,30,54] [] 0 0 (by decide)) u31 31),Xgm,Xgm⟩⟩,⟨⟨(R Xbe u76 76),(zb 33 4 (by decide)),(R Xbe u76 76),(R Xbe u76 76)⟩,⟨Xdg,(R (R XvZ u12 12) u76 76),Xdg,Xdg⟩,⟨Xah,(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),Xah,Xah⟩,⟨Xlx,(R XtO u88 88),Xlx,Xlx⟩⟩,⟨⟨Xly,(zb 59 4 (by decide)),Xly,Xly⟩,⟨(R u90 XbJ 90),(R (R XxC u12 12) u76 76),(R u90 XbJ 90),(R u90 XbJ 90)⟩,⟨XeV,(zp false [27,33] [40] 1 0 (by decide)),XeV,XeV⟩,⟨(R (R Xho u88 88) u128 128),(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),(R (R Xho u88 88) u128 128),(R (R Xho u88 88) u128 128)⟩⟩,⟨⟨(R (R Xlz u16 16) u30 30),(R (R (zp true [11,55] [16] 1 0 (by decide)) u12 12) u76 76),(R (R Xlz u16 16) u30 30),(R (R Xlz u16 16) u30 30)⟩,⟨XlA,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),XlA,XlA⟩,⟨XgC,(R (R Xvj u64 64) u128 128),XgC,XgC⟩,⟨(R XhF u128 128),(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R XhF u128 128),(R XhF u128 128)⟩⟩⟩,⟨⟨⟨Xbx,(zb 14 0 (by decide)),Xbx,Xbx⟩,⟨Xdm,(R (R XsF u12 12) u76 76),Xdm,Xdm⟩,⟨XlB,(zp true [31,38,61] [] 0 0 (by decide)),XlB,XlB⟩,⟨XlC,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),XlC,XlC⟩⟩,⟨⟨Xew,Xvd,Xew,Xew⟩,⟨(R u23 XlD 23),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u12 12) u76 76),(R u23 XlD 23),(R u23 XlD 23)⟩,⟨XlE,(zp false [9,33] [40] 1 0 (by decide)),XlE,XlE⟩,⟨XgX,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),XgX,XgX⟩⟩,⟨⟨XlF,(zb 62 4 (by decide)),XlF,XlF⟩,⟨(R XlG u31 31),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R XlG u31 31),(R XlG u31 31)⟩,⟨Xgv,(R (zp false [30,57] [40] 1 0 (by decide)) u31 31),Xgv,Xgv⟩,⟨XlH,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),XlH,XlH⟩⟩,⟨⟨Xeg,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Xeg,Xeg⟩,⟨XlI,(zp true [14,21,35] [] 0 0 (by decide)),XlI,XlI⟩,⟨XlJ,(R XwL u88 88),XlJ,XlJ⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨Xba,(zb 22 5 (by decide)),Xba,Xba⟩,⟨(R XbM u88 88),(zp true [7,21,59] [] 0 0 (by decide)),(R XbM u88 88),(R XbM u88 88)⟩,⟨(R u102 Xab 102),(zp true [38,41,55] [] 0 0 (by decide)),(R u102 Xab 102),(R u102 Xab 102)⟩,⟨Xfq,(R Xvt u16 16),Xfq,Xfq⟩⟩,⟨⟨XlK,XsU,XlK,XlK⟩,⟨XlL,(R (R Xwz u12 12) u76 76),XlL,XlL⟩,⟨(R u45 XlM 45),(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),(R u45 XlM 45),(R u45 XlM 45)⟩,⟨XlN,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u128 128),XlN,XlN⟩⟩,⟨⟨XlO,(R (R (R (zp true [11,13] [32] 0 0 (by decide)) u12 12) u76 76) u78 78),XlO,XlO⟩,⟨XdR,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),XdR,XdR⟩,⟨XfY,(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),XfY,XfY⟩,⟨Xfe,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u31 31),Xfe,Xfe⟩⟩,⟨⟨(R u113 Xbf 113),(zp true [14,41] [32] 0 1 (by decide)),(R u113 Xbf 113),(R u113 Xbf 113)⟩,⟨XcG,(zp true [14,41,62] [] 0 0 (by decide)),XcG,XcG⟩,⟨XlP,(R (zp false [5,29,51] [] 0 0 (by decide)) u30 30),XlP,XlP⟩,(zs 62 (by decide))⟩⟩,⟨⟨⟨XeG,(zb 28 1 (by decide)),XeG,XeG⟩,⟨XdE,(R (R (R Xvv u12 12) u76 76) u78 78),XdE,XdE⟩,⟨XlQ,(zp false [3,6] [40] 1 0 (by decide)),XlQ,XlQ⟩,⟨XeU,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),XeU,XeU⟩⟩,⟨⟨(R u23 XlR 23),(zb 53 4 (by decide)),(R u23 XlR 23),(R u23 XlR 23)⟩,⟨(R XcZ u93 93),(R (R Xvs u12 12) u76 76),(R XcZ u93 93),(R XcZ u93 93)⟩,⟨Xht,(R (R (zp false [18,63] [46] 0 0 (by decide)) u64 64) u128 128),Xht,Xht⟩,⟨XlS,(R XuR u30 30),XlS,XlS⟩⟩,⟨⟨Xcm,(R (R XvC u12 12) u76 76),Xcm,Xcm⟩,⟨(R u90 XbA 90),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u90 XbA 90),(R u90 XbA 90)⟩,⟨XeP,(zp false [3,18,51] [] 0 0 (by decide)),XeP,XeP⟩,⟨Xhs,(R (R (R (zp false [30,39,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),Xhs,Xhs⟩⟩,⟨⟨(R u23 XlT 23),(zp true [35,55] [32] 0 1 (by decide)),(R u23 XlT 23),(R u23 XlT 23)⟩,⟨XlU,(zp true [19,59,61] [] 0 0 (by decide)),XlU,XlU⟩,⟨XhK,(R (zp false [6,20,30] [] 0 0 (by decide)) u31 31),XhK,XhK⟩,(zb 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨XdO,(zb 7 5 (by decide)),XdO,XdO⟩,⟨XlV,(zp true [59,61] [32] 0 1 (by decide)),XlV,XlV⟩,⟨XlW,(zp true [26,41,61] [] 0 0 (by decide)),XlW,XlW⟩,⟨XlX,(zp false [6,39,57] [] 0 0 (by decide)),XlX,XlX⟩⟩,⟨⟨(R XlY u76 76),(zb 36 0 (by decide)),(R XlY u76 76),(R XlY u76 76)⟩,⟨(R Xcr u88 88),(R (R XsI u12 12) u76 76),(R Xcr u88 88),(R Xcr u88 88)⟩,⟨XaH,(zp false [6,24] [40] 1 0 (by decide)),XaH,XaH⟩,⟨Xhv,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),Xhv,Xhv⟩⟩,⟨⟨XdL,Xwt,XdL,XdL⟩,⟨(R u90 XlZ 90),(R (R Xwr u12 12) u76 76),(R u90 XlZ 90),(R u90 XlZ 90)⟩,⟨Xma,(zp false [27,57] [40] 1 0 (by decide)),Xma,Xma⟩,⟨Xmb,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u88 88),Xmb,Xmb⟩⟩,⟨⟨(R (R Xmc u16 16) u31 31),(R (R (zp true [11,59] [16] 1 0 (by decide)) u12 12) u76 76),(R (R Xmc u16 16) u31 31),(R (R Xmc u16 16) u31 31)⟩,⟨(R (R Xmd u87 87) u93 93),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R (R Xmd u87 87) u93 93),(R (R Xmd u87 87) u93 93)⟩,⟨(R (R XfT u16 16) u64 64),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R (R XfT u16 16) u64 64),(R (R XfT u16 16) u64 64)⟩,(R XtX u128 128)⟩⟩,⟨⟨⟨XaM,(zb 14 4 (by decide)),XaM,XaM⟩,⟨Xcx,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Xcx,Xcx⟩,⟨(R u109 (R u102 Xme 102) 109),(zp true [31,47,61] [] 0 0 (by decide)),(R u109 (R u102 Xme 102) 109),(R u109 (R u102 Xme 102) 109)⟩,⟨XeQ,(R (R (R XvT u16 16) u64 64) u128 128),XeQ,XeQ⟩⟩,⟨⟨Xmf,(zb 42 0 (by decide)),Xmf,Xmf⟩,⟨(R (R u23 Xmg 23) u31 31),(R (R XuC u12 12) u76 76),(R (R u23 Xmg 23) u31 31),(R (R u23 Xmg 23) u31 31)⟩,⟨(R u102 Xhp 102),(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u102 Xhp 102),(R u102 Xhp 102)⟩,⟨Xmh,(R (R XsX u64 64) u128 128),Xmh,Xmh⟩⟩,⟨⟨Xmi,(R (R XvM u12 12) u76 76),Xmi,Xmi⟩,⟨Xmj,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Xmj,Xmj⟩,⟨XgI,(zp false [51,53] [40] 1 0 (by decide)),XgI,XgI⟩,⟨(R u90 XhO 90),(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),(R u90 XhO 90),(R u90 XhO 90)⟩⟩,⟨⟨Xet,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Xet,Xet⟩,⟨(R Xmk u88 88),(zp true [14,26,31] [] 0 0 (by decide)),(R Xmk u88 88),(R Xmk u88 88)⟩,⟨Xml,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),Xml,Xml⟩,(R (R Xtr u30 30) u64 64)⟩⟩,⟨⟨⟨Xmm,XvI,Xmm,Xmm⟩,⟨(R u29 (R u23 Xmn 23) 29),(zp true [7,31,47] [] 0 0 (by decide)),(R u29 (R u23 Xmn 23) 29),(R u29 (R u23 Xmn 23) 29)⟩,⟨(R u102 Xmo 102),(zp true [41,47,55] [] 0 0 (by decide)),(R u102 Xmo 102),(R u102 Xmo 102)⟩,⟨Xhr,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88),Xhr,Xhr⟩⟩,⟨⟨(R u102 XcX 102),(zb 48 0 (by decide)),(R u102 XcX 102),(R u102 XcX 102)⟩,⟨XbG,(R (R XwP u12 12) u76 76),XbG,XbG⟩,⟨(R u109 Xmp 109),(zp false [17,51] [40] 1 0 (by decide)),(R u109 Xmp 109),(R u109 Xmp 109)⟩,⟨(R Xiy u87 87),(R (R (R XuA u30 30) u64 64) u128 128),(R Xiy u87 87),(R Xiy u87 87)⟩⟩,⟨⟨Xmq,(R (R (zp true [11,14] [32] 0 0 (by decide)) u12 12) u76 76),Xmq,Xmq⟩,⟨Xmr,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Xmr,Xmr⟩,⟨Xgl,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),Xgl,Xgl⟩,⟨Xms,(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),Xms,Xms⟩⟩,⟨⟨(R Xmt u26 26),XvF,(R Xmt u26 26),(R Xmt u26 26)⟩,⟨(R XaF u38 38),(zp true [14,55,61] [] 0 0 (by decide)),(R XaF u38 38),(R XaF u38 38)⟩,⟨Xmu,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xmu,Xmu⟩,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31)⟩⟩,⟨⟨⟨XaQ,XiP,XaQ,XaQ⟩,⟨XcT,(R (R (R Xuy u12 12) u76 76) u78 78),XcT,XcT⟩,⟨Xmv,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Xmv,Xmv⟩,⟨Xmw,(R (R (R Xtx u16 16) u64 64) u128 128),Xmw,Xmw⟩⟩,⟨⟨Xmx,(zb 55 1 (by decide)),Xmx,Xmx⟩,⟨(R u90 Xck 90),(R (R Xuu u12 12) u76 76),(R u90 Xck 90),(R u90 Xck 90)⟩,⟨Xmy,(R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u88 88),Xmy,Xmy⟩,⟨(R XiK u64 64),(R (zp false [20,30,53] [] 0 0 (by decide)) u31 31),(R XiK u64 64),(R XiK u64 64)⟩⟩,⟨⟨Xby,(R (R Xtt u12 12) u76 76),Xby,Xby⟩,⟨(R (R (R u29 Xmz 29) u30 30) u31 31),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R (R (R u29 Xmz 29) u30 30) u31 31),(R (R (R u29 Xmz 29) u30 30) u31 31)⟩,⟨Xfc,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u88 88),Xfc,Xfc⟩,⟨(R XgE u64 64),(R (R (zp false [33,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R XgE u64 64),(R XgE u64 64)⟩⟩,⟨⟨Xex,(zp true [35,62] [32] 0 1 (by decide)),Xex,Xex⟩,⟨XmA,(zp true [21,35,47] [] 0 0 (by decide)),XmA,XmA⟩,⟨XmB,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),XmB,XmB⟩,(zb 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xda,Xva,Xda,Xda⟩,⟨Xbi,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u12 12) u76 76),Xbi,Xbi⟩,⟨XmC,(zp true [31,35,47] [] 0 0 (by decide)),XmC,XmC⟩,⟨XmD,(R (R (R XvE u16 16) u64 64) u128 128),XmD,XmD⟩⟩,⟨⟨XmE,(zb 38 0 (by decide)),XmE,XmE⟩,⟨(R u23 XcF 23),(R (R XsZ u12 12) u76 76),(R u23 XcF 23),(R u23 XcF 23)⟩,⟨(R XmF u38 38),(zp false [6,51] [40] 1 0 (by decide)),(R XmF u38 38),(R XmF u38 38)⟩,⟨XfH,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),XfH,XfH⟩⟩,⟨⟨(R XmG u16 16),(zb 61 3 (by decide)),(R XmG u16 16),(R XmG u16 16)⟩,⟨(R u90 XmH 90),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u12 12) u76 76),(R u90 XmH 90),(R u90 XmH 90)⟩,⟨(R u107 XhW 107),(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),(R u107 XhW 107),(R u107 XhW 107)⟩,⟨XfA,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u31 31) u88 88),XfA,XfA⟩⟩,⟨⟨XmI,(R (R (zp true [11,61] [16] 1 0 (by decide)) u12 12) u76 76),XmI,XmI⟩,⟨(R (R XmJ u87 87) u93 93),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R (R XmJ u87 87) u93 93),(R (R XmJ u87 87) u93 93)⟩,⟨XmK,(zp false [5,9,33] [] 0 0 (by decide)),XmK,XmK⟩,(R u45 (R u29 Xww 29) 45)⟩⟩,⟨⟨⟨XmL,XwF,XmL,XmL⟩,⟨XmM,(R XsV u78 78),XmM,XmM⟩,⟨(R u102 XmN 102),(zp true [31,55,62] [] 0 0 (by decide)),(R u102 XmN 102),(R u102 XmN 102)⟩,⟨XgQ,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XgQ,XgQ⟩⟩,⟨⟨XaT,XxE,XaT,XaT⟩,⟨(R u23 Xcv 23),(R (R XtD u12 12) u76 76),(R u23 Xcv 23),(R u23 Xcv 23)⟩,⟨(R u102 XhC 102),(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u31 31),(R u102 XhC 102),(R u102 XhC 102)⟩,⟨(R u23 XmO 23),(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),(R u23 XmO 23),(R u23 XmO 23)⟩⟩,⟨⟨(R XmP u88 88),(zp true [7,47] [32] 0 1 (by decide)),(R XmP u88 88),(R XmP u88 88)⟩,⟨XmQ,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),XmQ,XmQ⟩,⟨XmR,(zp false [53,54] [40] 1 0 (by decide)),XmR,XmR⟩,⟨(R u90 XmS 90),(R (zp false [27,29,33] [] 0 0 (by decide)) u30 30),(R u90 XmS 90),(R u90 XmS 90)⟩⟩,⟨⟨(R (R XmT u76 76) u78 78),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R (R XmT u76 76) u78 78),(R (R XmT u76 76) u78 78)⟩,⟨(R (R Xei u88 88) u128 128),(zp true [14,31,62] [] 0 0 (by decide)),(R (R Xei u88 88) u128 128),(R (R Xei u88 88) u128 128)⟩,⟨XiG,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),XiG,XiG⟩,Xxd⟩⟩,⟨⟨⟨Xcp,(zb 24 5 (by decide)),Xcp,Xcp⟩,⟨(R Xdc u87 87),(zp true [7,35,55] [] 0 0 (by decide)),(R Xdc u87 87),(R Xdc u87 87)⟩,⟨(R u102 Xad 102),(zp true [41,55,62] [] 0 0 (by decide)),(R u102 Xad 102),(R u102 Xad 102)⟩,⟨XgD,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),XgD,XgD⟩⟩,⟨⟨XmU,(zb 48 5 (by decide)),XmU,XmU⟩,⟨XmV,(R (R Xxg u12 12) u76 76),XmV,XmV⟩,⟨Xhf,(zp false [17,57] [40] 1 0 (by decide)),Xhf,Xhf⟩,⟨XmW,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u31 31) u88 88),XmW,XmW⟩⟩,⟨⟨(R (R Xec u76 76) u78 78),(R (R Xvm u12 12) u76 76),(R (R Xec u76 76) u78 78),(R (R Xec u76 76) u78 78)⟩,⟨(R u90 XaZ 90),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u90 XaZ 90),(R u90 XaZ 90)⟩,⟨Xgy,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xgy,Xgy⟩,⟨XmX,(R (zp false [29,39,54] [] 0 0 (by decide)) u30 30),XmX,XmX⟩⟩,⟨⟨(R XmY u26 26),(zp true [26,35] [32] 0 1 (by decide)),(R XmY u26 26),(R XmY u26 26)⟩,⟨XmZ,(zp true [19,31,47] [] 0 0 (by decide)),XmZ,XmZ⟩,⟨Xfw,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xfw,Xfw⟩,(R XwC u128 128)⟩⟩,⟨⟨⟨(R XcV u12 12),(zb 31 3 (by decide)),(R XcV u12 12),(R XcV u12 12)⟩,⟨Xbc,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Xbc,Xbc⟩,⟨Xan,(R (zp false [3,30] [40] 1 0 (by decide)) u31 31),Xan,Xan⟩,⟨Xfh,(R (R (R XvX u16 16) u64 64) u128 128),Xfh,Xfh⟩⟩,⟨⟨(R Xbu u87 87),(zb 55 5 (by decide)),(R Xbu u87 87),(R Xbu u87 87)⟩,⟨(R u90 Xna 90),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u12 12) u76 76),(R u90 Xna 90),(R u90 Xna 90)⟩,⟨XfF,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),XfF,XfF⟩,⟨Xib,(R (R XsL u64 64) u128 128),Xib,Xib⟩⟩,⟨⟨XdD,(R (R XvR u12 12) u76 76),XdD,XdD⟩,⟨(R (R u29 XeF 29) u30 30),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R (R u29 XeF 29) u30 30),(R (R u29 XeF 29) u30 30)⟩,⟨(R u45 Xfp 45),(zp false [3,27,51] [] 0 0 (by decide)),(R u45 Xfp 45),(R u45 Xfp 45)⟩,⟨(R Xnb u64 64),(R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xnb u64 64),(R Xnb u64 64)⟩⟩,⟨⟨(R Xnc u87 87),(zp true [41,47] [32] 0 1 (by decide)),(R Xnc u87 87),(R Xnc u87 87)⟩,⟨Xae,(zp true [21,41,55] [] 0 0 (by decide)),Xae,Xae⟩,⟨Xnd,(zp false [6,24,39] [] 0 0 (by decide)),Xnd,Xnd⟩,(zb 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xne,XxA,Xne,Xne⟩,⟨Xnf,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u12 12) u76 76),Xnf,Xnf⟩,⟨Xng,(zp true [31,35,62] [] 0 0 (by decide)),Xng,Xng⟩,⟨XhA,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u128 128),XhA,XhA⟩⟩,⟨⟨Xbr,(zb 38 4 (by decide)),Xbr,Xbr⟩,⟨(R u23 Xbg 23),(R (R Xvy u12 12) u76 76),(R u23 Xbg 23),(R u23 Xbg 23)⟩,⟨(R u102 Xgb 102),(R (R (zp false [6,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u102 Xgb 102),(R u102 Xgb 102)⟩,⟨(R u102 XeX 102),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R u102 XeX 102),(R u102 XeX 102)⟩⟩,⟨⟨XbL,Xto,XbL,XbL⟩,⟨Xnh,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Xnh,Xnh⟩,⟨Xgi,(R (R (R (zp false [29,63] [40] 0 0 (by decide)) u30 30) u64 64) u128 128),Xgi,Xgi⟩,⟨XiB,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),XiB,XiB⟩⟩,⟨⟨Xni,(R (R (zp true [11,62] [16] 1 0 (by decide)) u12 12) u76 76),Xni,Xni⟩,⟨(R (R (R (R Xnj u16 16) u30 30) u31 31) u64 64),(zp true [14,19,55] [] 0 0 (by decide)),(R (R (R (R Xnj u16 16) u30 30) u31 31) u64 64),(R (R (R (R Xnj u16 16) u30 30) u31 31) u64 64)⟩,⟨Xih,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),Xih,Xih⟩,bk109.2.2.2.1.2.2⟩⟩,⟨⟨⟨XcR,Xtk,XcR,XcR⟩,⟨(R XdM u88 88),(zp true [7,19,47] [] 0 0 (by decide)),(R XdM u88 88),(R XdM u88 88)⟩,⟨(R u102 Xnk 102),(zp true [35,41,47] [] 0 0 (by decide)),(R u102 Xnk 102),(R u102 Xnk 102)⟩,⟨Xgd,(R (R Xxz u16 16) u30 30),Xgd,Xgd⟩⟩,⟨⟨(R XbV u38 38),XiO,(R XbV u38 38),(R XbV u38 38)⟩,⟨(R u23 Xnl 23),(R (R XsN u12 12) u76 76),(R u23 Xnl 23),(R u23 Xnl 23)⟩,⟨Xnm,(zp false [17,18] [40] 1 0 (by decide)),Xnm,Xnm⟩,⟨Xnn,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Xnn,Xnn⟩⟩,⟨⟨XaX,XuS,XaX,XaX⟩,⟨XaL,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),XaL,XaL⟩,⟨Xno,(R (R (zp false [57,63] [40] 1 0 (by decide)) u64 64) u128 128),Xno,Xno⟩,⟨Xnp,(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xnp,Xnp⟩⟩,⟨⟨(R u49 XbT 49),(zp true [14,21] [16] 1 0 (by decide)),(R u49 XbT 49),(R u49 XbT 49)⟩,⟨(R u49 Xcs 49),(zp true [14,38,41] [] 0 0 (by decide)),(R u49 Xcs 49),(R u49 Xcs 49)⟩,⟨XgW,(R (R (R XtF u64 64) u88 88) u128 128),XgW,XgW⟩,(R Xxw u128 128)⟩⟩,⟨⟨⟨Xnq,(zb 27 0 (by decide)),Xnq,Xnq⟩,⟨Xdq,(zp true [7,55,61] [] 0 0 (by decide)),Xdq,Xdq⟩,⟨Xnr,(zp true [47,59,62] [] 0 0 (by decide)),Xnr,Xnr⟩,⟨Xns,(R (R (R XvH u16 16) u64 64) u128 128),Xns,Xns⟩⟩,⟨⟨(R u23 Xnt 23),Xux,(R u23 Xnt 23),(R u23 Xnt 23)⟩,⟨(R u29 Xnu 29),(R (R Xxy u12 12) u76 76),(R u29 Xnu 29),(R u29 Xnu 29)⟩,⟨Xig,(R (zp false [18,30] [40] 1 0 (by decide)) u31 31),Xig,Xig⟩,⟨Xnv,(zp false [20,27,54] [] 0 0 (by decide)),Xnv,Xnv⟩⟩,⟨⟨Xnw,(R (R Xuo u12 12) u76 76),Xnw,Xnw⟩,⟨Xbm,(R XwY u78 78),Xbm,Xbm⟩,⟨XfL,(zp false [3,17,51] [] 0 0 (by decide)),XfL,XfL⟩,⟨Xif,(R (R (R XuF u30 30) u64 64) u128 128),Xif,Xif⟩⟩,⟨⟨(R u90 Xnx 90),(zp true [31,61] [32] 0 1 (by decide)),(R u90 Xnx 90),(R u90 Xnx 90)⟩,⟨Xaz,(zp true [19,47,55] [] 0 0 (by decide)),Xaz,Xaz⟩,⟨Xny,XsO,Xny,Xny⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨Xnz,(zb 33 0 (by decide)),Xnz,Xnz⟩,⟨XnA,(R (R (R XwX u12 12) u76 76) u78 78),XnA,XnA⟩,⟨XaE,(zp false [3,53] [40] 1 0 (by decide)),XaE,XaE⟩,⟨XnB,(zp false [17,18,27] [] 0 0 (by decide)),XnB,XnB⟩⟩,⟨⟨(R XnC u87 87),(zb 59 0 (by decide)),(R XnC u87 87),(R XnC u87 87)⟩,⟨(R u90 XnD 90),(R (R Xxk u12 12) u76 76),(R u90 XnD 90),(R u90 XnD 90)⟩,⟨XgF,(zp false [24,53] [40] 1 0 (by decide)),XgF,XgF⟩,⟨(R (R Xgn u88 88) u128 128),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u88 88),(R (R Xgn u88 88) u128 128),(R (R Xgn u88 88) u128 128)⟩⟩,⟨⟨(R XnE u16 16),(R (R XuX u12 12) u76 76),(R XnE u16 16),(R XnE u16 16)⟩,⟨XnF,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),XnF,XnF⟩,⟨(R u109 Xgp 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),(R u109 Xgp 109),(R u109 Xgp 109)⟩,⟨XnG,(zp false [51,53,54] [] 0 0 (by decide)),XnG,XnG⟩⟩,⟨⟨(R XaU u87 87),(zp true [41,62] [32] 0 1 (by decide)),(R XaU u87 87),(R XaU u87 87)⟩,⟨XnH,(zp true [21,47,62] [] 0 0 (by decide)),XnH,XnH⟩,⟨XnI,(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),XnI,XnI⟩,Xxi⟩⟩⟩⟩,⟨⟨⟨⟨⟨XbK,(zb 7 0 (by decide)),XbK,XbK⟩,⟨XcY,(zp true [47,62] [32] 0 1 (by decide)),XcY,XcY⟩,⟨XnJ,(zp true [26,38,41] [] 0 0 (by decide)),XnJ,XnJ⟩,⟨Xhn,(R (R (R (zp false [6,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),Xhn,Xhn⟩⟩,⟨⟨(R Xcg u76 76),(zb 33 5 (by decide)),(R Xcg u76 76),(R Xcg u76 76)⟩,⟨(R XnK u88 88),(R (R (zp true [11,14,35] [] 0 0 (by decide)) u12 12) u76 76),(R XnK u88 88),(R XnK u88 88)⟩,⟨Xap,(zp false [6,9] [40] 1 0 (by decide)),Xap,Xap⟩,⟨(R u102 Xgu 102),(R Xwn u30 30),(R u102 Xgu 102),(R u102 Xgu 102)⟩⟩,⟨⟨XnL,(zb 59 5 (by decide)),XnL,XnL⟩,⟨(R u90 XcM 90),(R (R XsG u12 12) u76 76),(R u90 XcM 90),(R u90 XcM 90)⟩,⟨XnM,(zp false [27,51] [40] 1 0 (by decide)),XnM,XnM⟩,⟨Xio,(R (R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u31 31) u88 88),Xio,Xio⟩⟩,⟨⟨XnN,(R (R (zp true [11,55] [32] 0 0 (by decide)) u12 12) u76 76),XnN,XnN⟩,⟨XnO,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),XnO,XnO⟩,⟨(R XhD u64 64),(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R XhD u64 64),(R XhD u64 64)⟩,(R Xxq u128 128)⟩⟩,⟨⟨⟨(R u65 Xcz 65),(zb 14 1 (by decide)),(R u65 Xcz 65),(R u65 Xcz 65)⟩,⟨XnP,(R (R XtR u12 12) u76 76),XnP,XnP⟩,⟨XnQ,(zp true [31,38,62] [] 0 0 (by decide)),XnQ,XnQ⟩,⟨XgM,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),XgM,XgM⟩⟩,⟨⟨XnR,(zb 41 2 (by decide)),XnR,XnR⟩,⟨(R (R u23 XnS 23) u31 31),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u12 12) u76 76),(R (R u23 XnS 23) u31 31),(R (R u23 XnS 23) u31 31)⟩,⟨Xfo,(zp false [9,51] [40] 1 0 (by decide)),Xfo,Xfo⟩,⟨XhY,(R (R (R Xws u30 30) u64 64) u128 128),XhY,XhY⟩⟩,⟨⟨XnT,(zb 62 5 (by decide)),XnT,XnT⟩,⟨XnU,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),XnU,XnU⟩,⟨Xhw,(R (R (R (zp false [30,63] [40] 1 0 (by decide)) u31 31) u64 64) u128 128),Xhw,Xhw⟩,⟨XnV,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),XnV,XnV⟩⟩,⟨⟨Xbo,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Xbo,Xbo⟩,⟨XnW,(zp true [14,21,41] [] 0 0 (by decide)),XnW,XnW⟩,⟨(R u49 Xgt 49),(R (zp false [5,17,29] [] 0 0 (by decide)) u30 30),(R u49 Xgt 49),(R u49 Xgt 49)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩⟩,⟨⟨⟨Xcc,Xuw,Xcc,Xcc⟩,⟨XcP,(zp true [7,21,62] [] 0 0 (by decide)),XcP,XcP⟩,⟨(R u102 XnX 102),(zp true [38,41,62] [] 0 0 (by decide)),(R u102 XnX 102),(R u102 XnX 102)⟩,⟨Xgq,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Xgq,Xgq⟩⟩,⟨⟨(R u102 XnY 102),Xug,(R u102 XnY 102),(R u102 XnY 102)⟩,⟨XnZ,(R (R Xte u12 12) u76 76),XnZ,XnZ⟩,⟨(R u109 XgS 109),(R (zp false [17,30] [40] 1 0 (by decide)) u31 31),(R u109 XgS 109),(R u109 XgS 109)⟩,⟨(R Xfx u87 87),(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u31 31),(R Xfx u87 87),(R Xfx u87 87)⟩⟩,⟨⟨Xoa,(R (R (R Xxs u12 12) u76 76) u78 78),Xoa,Xoa⟩,⟨Xob,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Xob,Xob⟩,⟨XgY,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),XgY,XgY⟩,⟨Xoc,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u31 31),Xoc,Xoc⟩⟩,⟨⟨(R u113 Xch 113),(zp true [14,47] [16] 1 0 (by decide)),(R u113 Xch 113),(R u113 Xch 113)⟩,⟨Xod,(zp true [14,47,59] [] 0 0 (by decide)),Xod,Xod⟩,⟨(R u113 Xgj 113),(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),(R u113 Xgj 113),(R u113 Xgj 113)⟩,(R (R (zl 62 0 [63,60,58,46,30] (by decide)) u31 31) u64 64)⟩⟩,⟨⟨⟨Xoe,(zb 28 2 (by decide)),Xoe,Xoe⟩,⟨XeE,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u12 12) u76 76) u78 78),XeE,XeE⟩,⟨Xof,(zp false [3,9] [40] 1 0 (by decide)),Xof,Xof⟩,⟨Xog,(R (R (R (R XwU u16 16) u30 30) u64 64) u128 128),Xog,Xog⟩⟩,⟨⟨Xci,(zb 53 5 (by decide)),Xci,Xci⟩,⟨(R u90 Xea 90),(R (R XwD u12 12) u76 76),(R u90 Xea 90),(R u90 Xea 90)⟩,⟨Xoh,(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),Xoh,Xoh⟩,⟨(R Xoi u64 64),(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),(R Xoi u64 64),(R Xoi u64 64)⟩⟩,⟨⟨Xdp,(R (R (zp true [11,31] [16] 0 0 (by decide)) u12 12) u76 76),Xdp,Xdp⟩,⟨XcC,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),XcC,XcC⟩,⟨XfP,(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),XfP,XfP⟩,⟨Xis,(R (R (R (zp false [30,51,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),Xis,Xis⟩⟩,⟨⟨Xoj,(zp true [35,59] [32] 0 1 (by decide)),Xoj,Xoj⟩,⟨Xok,(zp true [19,61,62] [] 0 0 (by decide)),Xok,Xok⟩,⟨Xol,Xua,Xol,Xol⟩,XiR⟩⟩⟩,⟨⟨⟨⟨Xom,XtL,Xom,Xom⟩,⟨Xon,(zp true [61,62] [32] 0 1 (by decide)),Xon,Xon⟩,⟨Xoo,(zp true [26,41,62] [] 0 0 (by decide)),Xoo,Xoo⟩,⟨Xgz,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xgz,Xgz⟩⟩,⟨⟨(R Xop u76 76),XtP,(R Xop u76 76),(R Xop u76 76)⟩,⟨Xoq,(R (R XtV u12 12) u76 76),Xoq,Xoq⟩,⟨XeO,(zp false [6,27] [40] 1 0 (by decide)),XeO,XeO⟩,⟨(R u102 Xor 102),(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),(R u102 Xor 102),(R u102 Xor 102)⟩⟩,⟨⟨Xos,XsY,Xos,Xos⟩,⟨(R u90 Xot 90),(R (R XsW u12 12) u76 76),(R u90 Xot 90),(R u90 Xot 90)⟩,⟨XfV,(R (R (zp false [29,30] [40] 1 0 (by decide)) u30 30) u31 31),XfV,XfV⟩,⟨Xou,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u88 88),Xou,Xou⟩⟩,⟨⟨(R (R Xov u16 16) u31 31),(R (R (zp true [11,59] [32] 0 0 (by decide)) u12 12) u76 76),(R (R Xov u16 16) u31 31),(R (R Xov u16 16) u31 31)⟩,⟨(R Xow u93 93),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R Xow u93 93),(R Xow u93 93)⟩,⟨(R (R XgT u16 16) u64 64),(R (zp false [5,6,29] [] 0 0 (by decide)) u30 30),(R (R XgT u16 16) u64 64),(R (R XgT u16 16) u64 64)⟩,Xvk⟩⟩,⟨⟨⟨Xox,(zb 14 5 (by decide)),Xox,Xox⟩,⟨XdA,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),XdA,XdA⟩,⟨(R u109 (R u102 Xoy 102) 109),(zp true [31,47,62] [] 0 0 (by decide)),(R u109 (R u102 Xoy 102) 109),(R u109 (R u102 Xoy 102) 109)⟩,⟨Xoz,(R Xxh u16 16),Xoz,Xoz⟩⟩,⟨⟨XdI,(zb 42 2 (by decide)),XdI,XdI⟩,⟨(R u23 XoA 23),(R (R XvN u12 12) u76 76),(R u23 XoA 23),(R u23 XoA 23)⟩,⟨(R u102 Xip 102),(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),(R u102 Xip 102),(R u102 Xip 102)⟩,⟨(R u23 XoB 23),(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u23 XoB 23),(R u23 XoB 23)⟩⟩,⟨⟨(R XoC u88 88),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R XoC u88 88),(R XoC u88 88)⟩,⟨XoD,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),XoD,XoD⟩,⟨XhJ,(zp false [51,54] [40] 1 0 (by decide)),XhJ,XhJ⟩,⟨(R u90 XoE 90),(R (R (R Xun u64 64) u88 88) u128 128),(R u90 XoE 90),(R u90 XoE 90)⟩⟩,⟨⟨XbC,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),XbC,XbC⟩,⟨(R (R Xcf u88 88) u128 128),(zp true [14,26,41] [] 0 0 (by decide)),(R (R Xcf u88 88) u128 128),(R (R Xcf u88 88) u128 128)⟩,⟨XfG,(R XuD u88 88),XfG,XfG⟩,(R (R XuE u30 30) u64 64)⟩⟩,⟨⟨⟨Xef,(zb 24 2 (by decide)),Xef,Xef⟩,⟨XoF,Xuh,XoF,XoF⟩,⟨(R u102 Xaj 102),(zp true [41,47,61] [] 0 0 (by decide)),(R u102 Xaj 102),(R u102 Xaj 102)⟩,⟨Xir,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u88 88),Xir,Xir⟩⟩,⟨⟨(R u102 XoG 102),XwG,(R u102 XoG 102),(R u102 XoG 102)⟩,⟨XoH,(R (R Xtu u12 12) u76 76),XoH,XoH⟩,⟨Xff,(zp false [17,51] [46] 0 1 (by decide)),Xff,Xff⟩,⟨(R XoI u87 87),(R (R (R (zp false [18,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),(R XoI u87 87),(R XoI u87 87)⟩⟩,⟨⟨(R (R Xdb u12 12) u26 26),(R (R XtY u12 12) u76 76),(R (R Xdb u12 12) u26 26),(R (R Xdb u12 12) u26 26)⟩,⟨XoJ,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),XoJ,XoJ⟩,⟨Xhm,(R XsJ u16 16),Xhm,Xhm⟩,⟨XoK,(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),XoK,XoK⟩⟩,⟨⟨(R XoL u26 26),XwS,(R XoL u26 26),(R XoL u26 26)⟩,⟨(R u102 Xaa 102),(zp true [14,59,61] [] 0 0 (by decide)),(R u102 Xaa 102),(R u102 Xaa 102)⟩,⟨XoM,(R Xxv u16 16),XoM,XoM⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨(R XoN u12 12),(zb 31 0 (by decide)),(R XoN u12 12),(R XoN u12 12)⟩,⟨XdU,(R (R (R (zp true [11,13,35] [] 0 0 (by decide)) u12 12) u76 76) u78 78),XdU,XdU⟩,⟨XaC,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),XaC,XaC⟩,⟨XoO,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XoO,XoO⟩⟩,⟨⟨Xel,XwW,Xel,Xel⟩,⟨(R u90 Xdn 90),(R (R XvG u12 12) u76 76),(R u90 Xdn 90),(R u90 Xdn 90)⟩,⟨Xit,(R (R (zp false [23,30] [40] 1 0 (by decide)) u31 31) u88 88),Xit,Xit⟩,⟨(R Xfa u64 64),(R (R (R (zp false [20,30,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),(R Xfa u64 64),(R Xfa u64 64)⟩⟩,⟨⟨XoP,(R (R (zp true [11,35] [16] 0 0 (by decide)) u12 12) u76 76),XoP,XoP⟩,⟨(R (R (R u29 XoQ 29) u30 30) u31 31),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R (R (R u29 XoQ 29) u30 30) u31 31),(R (R (R u29 XoQ 29) u30 30) u31 31)⟩,⟨(R u109 (R u102 Xgc 102) 109),(R (R (zp false [3,23,30] [] 0 0 (by decide)) u31 31) u88 88),(R u109 (R u102 Xgc 102) 109),(R u109 (R u102 Xgc 102) 109)⟩,⟨(R XoR u64 64),(zp false [39,51,53] [] 0 0 (by decide)),(R XoR u64 64),(R XoR u64 64)⟩⟩,⟨⟨XoS,(zp true [41,47] [16] 0 0 (by decide)),XoS,XoS⟩,⟨XoT,(zp true [21,35,59] [] 0 0 (by decide)),XoT,XoT⟩,⟨XoU,(R Xvp u88 88),XoU,XoU⟩,XiP⟩⟩⟩,⟨⟨⟨⟨XoV,(zb 9 4 (by decide)),XoV,XoV⟩,⟨Xcj,(R (R XtM u12 12) u76 76),Xcj,Xcj⟩,⟨Xag,(zp true [31,35,55] [] 0 0 (by decide)),Xag,Xag⟩,⟨XoW,(zp false [9,17,33] [] 0 0 (by decide)),XoW,XoW⟩⟩,⟨⟨XoX,(zb 38 1 (by decide)),XoX,XoX⟩,⟨(R u23 XdH 23),(R (R Xuk u12 12) u76 76),(R u23 XdH 23),(R u23 XdH 23)⟩,⟨(R XoY u38 38),(zp false [6,53] [40] 1 0 (by decide)),(R XoY u38 38),(R XoY u38 38)⟩,⟨(R u102 XgH 102),(R (R (R XtT u64 64) u88 88) u128 128),(R u102 XgH 102),(R u102 XgH 102)⟩⟩,⟨⟨(R XoZ u16 16),Xvx,(R XoZ u16 16),(R XoZ u16 16)⟩,⟨Xpa,(R (R Xvw u12 12) u76 76),Xpa,Xpa⟩,⟨Xpb,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),Xpb,Xpb⟩,⟨XgA,(R (R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u31 31) u64 64) u88 88) u128 128),XgA,XgA⟩⟩,⟨⟨Xpc,(R (R (zp true [11,61] [32] 0 0 (by decide)) u12 12) u76 76),Xpc,Xpc⟩,⟨Xpd,(zp true [14,19,35] [] 0 0 (by decide)),Xpd,Xpd⟩,⟨(R Xgg u128 128),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R Xgg u128 128),(R Xgg u128 128)⟩,(R u45 (R u29 (zu 60 0 [62,44,28] (by decide)) 29) 45)⟩⟩,⟨⟨⟨Xpe,(zb 17 3 (by decide)),Xpe,Xpe⟩,⟨Xpf,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Xpf,Xpf⟩,⟨(R u102 Xpg 102),(zp true [31,59,62] [] 0 0 (by decide)),(R u102 Xpg 102),(R u102 Xpg 102)⟩,⟨Xph,(R (R XtK u16 16) u88 88),Xph,Xph⟩⟩,⟨⟨Xpi,(zb 44 1 (by decide)),Xpi,Xpi⟩,⟨(R u23 Xpj 23),(R (R XuT u12 12) u76 76),(R u23 Xpj 23),(R u23 Xpj 23)⟩,⟨(R u102 XiC 102),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R u102 XiC 102),(R u102 XiC 102)⟩,⟨Xgk,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u88 88),Xgk,Xgk⟩⟩,⟨⟨(R Xpk u88 88),(zp true [7,55] [16] 1 0 (by decide)),(R Xpk u88 88),(R Xpk u88 88)⟩,⟨Xpl,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Xpl,Xpl⟩,⟨Xpm,(zp false [53,57] [40] 1 0 (by decide)),Xpm,Xpm⟩,⟨Xpn,(R (zp false [27,29,51] [] 0 0 (by decide)) u30 30),Xpn,Xpn⟩⟩,⟨⟨(R XeH u78 78),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R XeH u78 78),(R XeH u78 78)⟩,⟨(R (R Xpo u88 88) u128 128),(zp true [14,35,41] [] 0 0 (by decide)),(R (R Xpo u88 88) u128 128),(R (R Xpo u88 88) u128 128)⟩,⟨XeW,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u88 88),XeW,XeW⟩,XtG⟩⟩,⟨⟨⟨Xpp,(zb 26 0 (by decide)),Xpp,Xpp⟩,⟨(R Xed u93 93),(zp true [7,38,55] [] 0 0 (by decide)),(R Xed u93 93),(R Xed u93 93)⟩,⟨(R u102 Xal 102),(zp true [41,59,61] [] 0 0 (by decide)),(R u102 Xal 102),(R u102 Xal 102)⟩,⟨XhE,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),XhE,XhE⟩⟩,⟨⟨(R u23 Xpq 23),Xtl,(R u23 Xpq 23),(R u23 Xpq 23)⟩,⟨XdK,(R (R XtJ u12 12) u76 76),XdK,XdK⟩,⟨Xpr,(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),Xpr,Xpr⟩,⟨Xps,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Xps,Xps⟩⟩,⟨⟨Xpt,(R (R Xwy u12 12) u76 76),Xpt,Xpt⟩,⟨(R u90 Xcb 90),(R Xuz u78 78),(R u90 Xcb 90),(R u90 Xcb 90)⟩,⟨Xhz,(zp false [3,17,18] [] 0 0 (by decide)),Xhz,Xhz⟩,⟨Xge,(R (zp false [29,39,57] [] 0 0 (by decide)) u30 30),Xge,Xge⟩⟩,⟨⟨(R u90 Xbs 90),(zp true [31,47] [32] 0 1 (by decide)),(R u90 Xbs 90),(R u90 Xbs 90)⟩,⟨Xpu,(zp true [19,31,55] [] 0 0 (by decide)),Xpu,Xpu⟩,⟨Xgw,(zp false [6,17,39] [] 0 0 (by decide)),Xgw,Xgw⟩,(R Xtg u128 128)⟩⟩,⟨⟨⟨(R XdW u12 12),(zb 31 4 (by decide)),(R XdW u12 12),(R XdW u12 12)⟩,⟨Xpv,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u12 12) u76 76) u78 78),Xpv,Xpv⟩,⟨Xav,(zp false [3,33] [40] 1 0 (by decide)),Xav,Xav⟩,⟨Xpw,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xpw,Xpw⟩⟩,⟨⟨(R Xcw u87 87),(zb 57 3 (by decide)),(R Xcw u87 87),(R Xcw u87 87)⟩,⟨(R u90 Xbw 90),(R (R XuL u12 12) u76 76),(R u90 Xbw 90),(R u90 Xbw 90)⟩,⟨Xpx,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88) u128 128),Xpx,Xpx⟩,⟨Xfn,(R (R (zp false [20,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xfn,Xfn⟩⟩,⟨⟨XeD,(R (R Xxf u12 12) u76 76),XeD,XeD⟩,⟨(R (R u29 Xpy 29) u31 31),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R (R u29 Xpy 29) u31 31),(R (R u29 Xpy 29) u31 31)⟩,⟨(R u45 Xpz 45),(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R u45 Xpz 45),(R u45 Xpz 45)⟩,⟨(R XpA u64 64),(zp false [39,53,54] [] 0 0 (by decide)),(R XpA u64 64),(R XpA u64 64)⟩⟩,⟨⟨(R XcI u87 87),(zp true [41,55] [32] 0 1 (by decide)),(R XcI u87 87),(R XcI u87 87)⟩,⟨XpB,(zp true [21,41,62] [] 0 0 (by decide)),XpB,XpB⟩,⟨XgZ,(zp false [6,27,39] [] 0 0 (by decide)),XgZ,XgZ⟩,(zb 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xcl,XsT,Xcl,Xcl⟩,⟨XpC,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u12 12) u76 76),XpC,XpC⟩,⟨Xao,(zp true [31,38,47] [] 0 0 (by decide)),Xao,Xao⟩,⟨XiA,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),XiA,XiA⟩⟩,⟨⟨Xct,(zb 38 5 (by decide)),Xct,Xct⟩,⟨(R u23 XpD 23),(R (R (zp true [11,19,38] [] 0 0 (by decide)) u12 12) u76 76),(R u23 XpD 23),(R u23 XpD 23)⟩,⟨(R u102 Xhb 102),(zp false [9,17] [40] 1 0 (by decide)),(R u102 Xhb 102),(R u102 Xhb 102)⟩,⟨XfX,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),XfX,XfX⟩⟩,⟨⟨XcO,(zb 62 1 (by decide)),XcO,XcO⟩,⟨XpE,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),XpE,XpE⟩,⟨Xhi,(R (R (R XuQ u30 30) u64 64) u128 128),Xhi,Xhi⟩,⟨XpF,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),XpF,XpF⟩⟩,⟨⟨Xbb,(R (R (zp true [11,62] [32] 0 0 (by decide)) u12 12) u76 76),Xbb,Xbb⟩,⟨(R (R (R (R XpG u16 16) u30 30) u31 31) u64 64),(zp true [14,19,59] [] 0 0 (by decide)),(R (R (R (R XpG u16 16) u30 30) u31 31) u64 64),(R (R (R (R XpG u16 16) u30 30) u31 31) u64 64)⟩,⟨XpH,(R Xul u16 16),XpH,XpH⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨XpI,(zb 21 1 (by decide)),XpI,XpI⟩,⟨(R XeM u88 88),(zp true [7,19,55] [] 0 0 (by decide)),(R XeM u88 88),(R XeM u88 88)⟩,⟨(R u102 XpJ 102),(zp true [35,41,55] [] 0 0 (by decide)),(R u102 XpJ 102),(R u102 XpJ 102)⟩,⟨Xhd,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u31 31),Xhd,Xhd⟩⟩,⟨⟨(R XpK u38 38),XtQ,(R XpK u38 38),(R XpK u38 38)⟩,⟨(R u23 XpL 23),(R (R XtZ u12 12) u76 76),(R u23 XpL 23),(R u23 XpL 23)⟩,⟨XpM,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),XpM,XpM⟩,⟨Xil,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),Xil,Xil⟩⟩,⟨⟨XpN,Xwd,XpN,XpN⟩,⟨XbN,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),XbN,XbN⟩,⟨(R u45 XeY 45),(zp false [3,5,6] [] 0 0 (by decide)),(R u45 XeY 45),(R u45 XeY 45)⟩,⟨(R u90 XfR 90),(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 XfR 90),(R u90 XfR 90)⟩⟩,⟨⟨(R u49 XpO 49),(zp true [14,21] [32] 0 1 (by decide)),(R u49 XpO 49),(R u49 XpO 49)⟩,⟨(R u113 Xdv 113),(zp true [14,38,61] [] 0 0 (by decide)),(R u113 Xdv 113),(R u113 Xdv 113)⟩,⟨XpP,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u31 31),XpP,XpP⟩,(R XsP u128 128)⟩⟩,⟨⟨⟨XbB,(zb 27 1 (by decide)),XbB,XbB⟩,⟨Xeq,(zp true [7,55,62] [] 0 0 (by decide)),Xeq,Xeq⟩,⟨XpQ,(zp true [47,61,62] [] 0 0 (by decide)),XpQ,XpQ⟩,⟨XiE,(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u31 31),XiE,XiE⟩⟩,⟨⟨(R u23 XpR 23),(zb 53 0 (by decide)),(R u23 XpR 23),(R u23 XpR 23)⟩,⟨(R XaV u26 26),(R (R XsR u12 12) u76 76),(R XaV u26 26),(R XaV u26 26)⟩,⟨Xfs,(zp false [18,53] [40] 1 0 (by decide)),Xfs,Xfs⟩,⟨XpS,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u31 31),XpS,XpS⟩⟩,⟨⟨XpT,(R (R (zp true [11,26] [16] 0 0 (by decide)) u12 12) u76 76),XpT,XpT⟩,⟨Xco,(R XtB u78 78),Xco,Xco⟩,⟨XgL,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u128 128),XgL,XgL⟩,⟨XpU,(R (R (R XvQ u30 30) u64 64) u128 128),XpU,XpU⟩⟩,⟨⟨(R u90 XpV 90),(zp true [31,62] [32] 0 1 (by decide)),(R u90 XpV 90),(R u90 XpV 90)⟩,⟨XpW,(zp true [19,47,59] [] 0 0 (by decide)),XpW,XpW⟩,⟨Xix,(zp false [6,18,54] [] 0 0 (by decide)),Xix,Xix⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨XpX,(zb 33 1 (by decide)),XpX,XpX⟩,⟨Xce,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u12 12) u76 76),Xce,Xce⟩,⟨XpY,(zp false [3,54] [40] 1 0 (by decide)),XpY,XpY⟩,⟨Xii,(R (zp false [17,18,29] [] 0 0 (by decide)) u30 30),Xii,Xii⟩⟩,⟨⟨XbH,Xxn,XbH,XbH⟩,⟨(R u90 XdB 90),(R (R XtN u12 12) u76 76),(R u90 XdB 90),(R u90 XdB 90)⟩,⟨XpZ,(R (R (zp false [24,63] [40] 1 0 (by decide)) u64 64) u128 128),XpZ,XpZ⟩,⟨(R Xqa u88 88),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u31 31) u88 88),(R Xqa u88 88),(R Xqa u88 88)⟩⟩,⟨⟨(R (R XbP u16 16) u30 30),(R (R (zp true [11,47] [32] 0 0 (by decide)) u12 12) u76 76),(R (R XbP u16 16) u30 30),(R (R XbP u16 16) u30 30)⟩,⟨(R u90 XcU 90),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u90 XcU 90),(R u90 XcU 90)⟩,⟨(R u109 Xhq 109),(R (R (R XtW u30 30) u64 64) u128 128),(R u109 Xhq 109),(R u109 Xhq 109)⟩,⟨Xqb,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xqb,Xqb⟩⟩,⟨⟨XbW,(zp true [47,55] [32] 0 1 (by decide)),XbW,XbW⟩,⟨Xau,(zp true [21,55,59] [] 0 0 (by decide)),Xau,Xau⟩,⟨Xqc,(R (zp false [6,29,54] [] 0 0 (by decide)) u30 30),Xqc,Xqc⟩,(zb 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xqd 1),(zb 7 1 (by decide)),(R u1 Xqd 1),(R u1 Xqd 1)⟩,⟨Xqe,(zp true [55,59] [32] 0 1 (by decide)),Xqe,Xqe⟩,⟨Xqf,(zp true [26,38,47] [] 0 0 (by decide)),Xqf,Xqf⟩,⟨Xin,(zp false [6,39,53] [] 0 0 (by decide)),Xin,Xin⟩⟩,⟨⟨Xqg,XvY,Xqg,Xqg⟩,⟨(R Xeh u88 88),(R (R (zp true [11,14,38] [] 0 0 (by decide)) u12 12) u76 76),(R Xeh u88 88),(R Xeh u88 88)⟩,⟨Xay,(zp false [6,17] [40] 1 0 (by decide)),Xay,Xay⟩,⟨Xqh,(R (zp false [17,20,30] [] 0 0 (by decide)) u31 31),Xqh,Xqh⟩⟩,⟨⟨Xqi,XtU,Xqi,Xqi⟩,⟨(R u90 Xqj 90),(R (R XtS u12 12) u76 76),(R u90 Xqj 90),(R u90 Xqj 90)⟩,⟨Xqk,(zp false [27,53] [40] 1 0 (by decide)),Xqk,Xqk⟩,⟨Xql,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u88 88),Xql,Xql⟩⟩,⟨⟨(R Xqm u16 16),(R (R Xxx u12 12) u76 76),(R Xqm u16 16),(R Xqm u16 16)⟩,⟨Xqn,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Xqn,Xqn⟩,⟨(R XiD u16 16),(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R XiD u16 16),(R XiD u16 16)⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩⟩,⟨⟨⟨XdC,(zb 14 2 (by decide)),XdC,XdC⟩,⟨Xem,(R (R Xvf u12 12) u76 76),Xem,Xem⟩,⟨(R Xax u38 38),(zp true [31,47,55] [] 0 0 (by decide)),(R Xax u38 38),(R Xax u38 38)⟩,⟨XhN,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),XhN,XhN⟩⟩,⟨⟨XbE,Xwo,XbE,XbE⟩,⟨(R (R u23 Xqo 23) u31 31),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u12 12) u76 76),(R (R u23 Xqo 23) u31 31),(R (R u23 Xqo 23) u31 31)⟩,⟨Xqp,(zp false [9,53] [40] 1 0 (by decide)),Xqp,Xqp⟩,⟨(R u23 Xqq 23),(R (zp false [17,30,53] [] 0 0 (by decide)) u31 31),(R u23 Xqq 23),(R u23 Xqq 23)⟩⟩,⟨⟨Xqr,(zp true [59] [16,32] 0 1 (by decide)),Xqr,Xqr⟩,⟨Xqs,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Xqs,Xqs⟩,⟨Xiw,(zp false [33,53] [40] 1 0 (by decide)),Xiw,Xiw⟩,⟨(R u90 XgN 90),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),(R u90 XgN 90),(R u90 XgN 90)⟩⟩,⟨⟨Xcq,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Xcq,Xcq⟩,⟨Xqt,(zp true [14,21,55] [] 0 0 (by decide)),Xqt,Xqt⟩,⟨Xhu,(zp false [5,17,33] [] 0 0 (by decide)),Xhu,Xhu⟩,XwM⟩⟩,⟨⟨⟨Xde,(zb 23 2 (by decide)),Xde,Xde⟩,⟨(R u29 (R u23 XdQ 23) 29),(zp true [7,31,35] [] 0 0 (by decide)),(R u29 (R u23 XdQ 23) 29),(R u29 (R u23 XdQ 23) 29)⟩,⟨(R u102 Xqu 102),(zp true [38,59,61] [] 0 0 (by decide)),(R u102 Xqu 102),(R u102 Xqu 102)⟩,⟨Xqv,(R XwE u16 16),Xqv,Xqv⟩⟩,⟨⟨(R u102 Xqw 102),XiQ,(R u102 Xqw 102),(R u102 Xqw 102)⟩,⟨Xqx,(R (R Xup u12 12) u76 76),Xqx,Xqx⟩,⟨(R u109 XhT 109),(zp false [17,33] [40] 1 0 (by decide)),(R u109 XhT 109),(R u109 XhT 109)⟩,⟨(R Xgx u87 87),(R (zp false [18,29,51] [] 0 0 (by decide)) u30 30),(R Xgx u87 87),(R Xgx u87 87)⟩⟩,⟨⟨XbZ,(R (R (zp true [11,14] [16] 0 0 (by decide)) u12 12) u76 76),XbZ,XbZ⟩,⟨Xqy,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Xqy,Xqy⟩,⟨XhZ,(R Xxp u88 88),XhZ,XhZ⟩,⟨Xqz,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u31 31),Xqz,Xqz⟩⟩,⟨⟨(R u113 Xdj 113),Xut,(R u113 Xdj 113),(R u113 Xdj 113)⟩,⟨(R XqA u38 38),(zp true [14,47,62] [] 0 0 (by decide)),(R XqA u38 38),(R XqA u38 38)⟩,⟨XqB,(R (R (R XuU u30 30) u64 64) u128 128),XqB,XqB⟩,(R (R (zl 62 0 [63,60,54,46,30] (by decide)) u31 31) u64 64)⟩⟩,⟨⟨⟨XqC,(zb 28 4 (by decide)),XqC,XqC⟩,⟨XaO,(R (R (R XwH u12 12) u76 76) u78 78),XaO,XaO⟩,⟨XqD,(zp false [3,17] [40] 1 0 (by decide)),XqD,XqD⟩,⟨XqE,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u31 31),XqE,XqE⟩⟩,⟨⟨XqF,XiR,XqF,XqF⟩,⟨(R u90 XqG 90),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u12 12) u76 76),(R u90 XqG 90),(R u90 XqG 90)⟩,⟨XqH,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),XqH,XqH⟩,⟨(R XqI u64 64),(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),(R XqI u64 64),(R XqI u64 64)⟩⟩,⟨⟨Xep,(R (R XwO u12 12) u76 76),Xep,Xep⟩,⟨(R XqJ u76 76),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R XqJ u76 76),(R XqJ u76 76)⟩,⟨XgP,(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),XgP,XgP⟩,⟨XqK,(R (R (R (zp false [30,54,63] [] 0 0 (by decide)) u31 31) u64 64) u128 128),XqK,XqK⟩⟩,⟨⟨(R u23 XqL 23),(zp true [35,61] [32] 0 1 (by decide)),(R u23 XqL 23),(R u23 XqL 23)⟩,⟨Xas,(zp true [21,26,41] [] 0 0 (by decide)),Xas,Xas⟩,⟨XiJ,(zp false [6,20,54] [] 0 0 (by decide)),XiJ,XiJ⟩,(zb 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨XaW,(zb 9 1 (by decide)),XaW,XaW⟩,⟨XdZ,(R (R (R XvV u12 12) u76 76) u78 78),XdZ,XdZ⟩,⟨XqM,(zp true [26,61,62] [] 0 0 (by decide)),XqM,XqM⟩,⟨XqN,(R (R (zp false [6,54,63] [] 0 0 (by decide)) u64 64) u128 128),XqN,XqN⟩⟩,⟨⟨XqO,(zb 36 4 (by decide)),XqO,XqO⟩,⟨(R Xdu u88 88),(R (R Xvi u12 12) u76 76),(R Xdu u88 88),(R Xdu u88 88)⟩,⟨XfO,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),XfO,XfO⟩,⟨XqP,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u88 88),XqP,XqP⟩⟩,⟨⟨XqQ,Xuj,XqQ,XqQ⟩,⟨(R u90 XdN 90),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u12 12) u76 76),(R u90 XdN 90),(R u90 XdN 90)⟩,⟨XqR,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),XqR,XqR⟩,⟨XqS,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u88 88),XqS,XqS⟩⟩,⟨⟨XqT,(R (R XsQ u12 12) u76 76),XqT,XqT⟩,⟨(R (R XqU u87 87) u93 93),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R (R XqU u87 87) u93 93),(R (R XqU u87 87) u93 93)⟩,⟨XhU,(zp false [5,6,39] [] 0 0 (by decide)),XhU,XhU⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨XqV,(zb 17 0 (by decide)),XqV,XqV⟩,⟨XeA,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),XeA,XeA⟩,⟨XqW,(zp true [31,55,59] [] 0 0 (by decide)),XqW,XqW⟩,⟨XqX,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),XqX,XqX⟩⟩,⟨⟨XeI,(zb 42 3 (by decide)),XeI,XeI⟩,⟨(R u23 XqY 23),(R (R Xxb u12 12) u76 76),(R u23 XqY 23),(R u23 XqY 23)⟩,⟨(R u102 XfB 102),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u102 XfB 102),(R u102 XfB 102)⟩,⟨(R u23 Xfk 23),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R u23 Xfk 23),(R u23 Xfk 23)⟩⟩,⟨⟨XqZ,(zp true [7,26] [32] 0 1 (by decide)),XqZ,XqZ⟩,⟨Xra,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Xra,Xra⟩,⟨(R XiI u76 76),(zp false [51,57] [40] 1 0 (by decide)),(R XiI u76 76),(R XiI u76 76)⟩,⟨Xrb,(R (R (R XvB u30 30) u64 64) u128 128),Xrb,Xrb⟩⟩,⟨⟨(R (R XcE u76 76) u78 78),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (R XcE u76 76) u78 78),(R (R XcE u76 76) u78 78)⟩,⟨(R Xrc u128 128),(zp true [14,31,41] [] 0 0 (by decide)),(R Xrc u128 128),(R Xrc u128 128)⟩,⟨XgG,(R (zp false [5,20,29] [] 0 0 (by decide)) u30 30),XgG,XgG⟩,(R XvP u30 30)⟩⟩,⟨⟨⟨Xrd,(zb 24 3 (by decide)),Xrd,Xrd⟩,⟨(R (R XaY u87 87) u93 93),(zp true [7,31,59] [] 0 0 (by decide)),(R (R XaY u87 87) u93 93),(R (R XaY u87 87) u93 93)⟩,⟨(R u102 Xar 102),(zp true [41,47,62] [] 0 0 (by decide)),(R u102 Xar 102),(R u102 Xar 102)⟩,⟨XfD,(R (R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u31 31) u88 88),XfD,XfD⟩⟩,⟨⟨(R XdY u78 78),(zb 48 3 (by decide)),(R XdY u78 78),(R XdY u78 78)⟩,⟨Xre,(R (R XuH u12 12) u76 76),Xre,Xre⟩,⟨Xrf,(zp false [17,53] [40] 1 0 (by decide)),Xrf,Xrf⟩,⟨XfK,(R (R (zp false [18,51,63] [] 0 0 (by decide)) u64 64) u128 128),XfK,XfK⟩⟩,⟨⟨(R u90 Xrg 90),(R (R (zp true [11,19] [16] 1 0 (by decide)) u12 12) u76 76),(R u90 Xrg 90),(R u90 Xrg 90)⟩,⟨(R (R Xrh u12 12) u26 26),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R (R Xrh u12 12) u26 26),(R (R Xrh u12 12) u26 26)⟩,⟨Xim,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),Xim,Xim⟩,⟨Xri,(R (R (R (zp false [29,33,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xri,Xri⟩⟩,⟨⟨Xek,(zp true [21,55] [32] 0 1 (by decide)),Xek,Xek⟩,⟨(R u102 Xrj 102),(zp true [14,59,62] [] 0 0 (by decide)),(R u102 Xrj 102),(R u102 Xrj 102)⟩,⟨Xrk,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),Xrk,Xrk⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Xrl,(zb 31 1 (by decide)),Xrl,Xrl⟩,⟨(R Xrm u30 30),(R (R (R (zp true [11,13,38] [] 0 0 (by decide)) u12 12) u76 76) u78 78),(R Xrm u30 30),(R Xrm u30 30)⟩,⟨Xrn,(zp false [3,27] [40] 1 0 (by decide)),Xrn,Xrn⟩,⟨XgU,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),XgU,XgU⟩⟩,⟨⟨Xro,Xtz,Xro,Xro⟩,⟨(R u90 Xen 90),(R (R XwT u12 12) u76 76),(R u90 Xen 90),(R u90 Xen 90)⟩,⟨Xrp,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Xrp,Xrp⟩,⟨(R Xga u64 64),(R (R Xxr u64 64) u128 128),(R Xga u64 64),(R Xga u64 64)⟩⟩,⟨⟨(R u45 (R u29 XcA 29) 45),(R (R (zp true [11,35] [32] 0 0 (by decide)) u12 12) u76 76),(R u45 (R u29 XcA 29) 45),(R u45 (R u29 XcA 29) 45)⟩,⟨(R (R (R u29 Xrq 29) u30 30) u31 31),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R (R (R u29 Xrq 29) u30 30) u31 31),(R (R (R u29 Xrq 29) u30 30) u31 31)⟩,⟨Xhc,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Xhc,Xhc⟩,⟨(R Xrr u64 64),(zp false [39,51,54] [] 0 0 (by decide)),(R Xrr u64 64),(R Xrr u64 64)⟩⟩,⟨⟨XbF,(zp true [41,47] [16] 1 0 (by decide)),XbF,XbF⟩,⟨Xrs,(zp true [21,38,59] [] 0 0 (by decide)),Xrs,Xrs⟩,⟨XfZ,(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),XfZ,XfZ⟩,XiQ⟩⟩⟩,⟨⟨⟨⟨Xeb,Xwk,Xeb,Xeb⟩,⟨Xrt,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u12 12) u76 76),Xrt,Xrt⟩,⟨Xru,(zp true [31,35,59] [] 0 0 (by decide)),Xru,Xru⟩,⟨Xrv,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),Xrv,Xrv⟩⟩,⟨⟨Xrw,(zb 38 2 (by decide)),Xrw,Xrw⟩,⟨(R u23 XaS 23),(R (R (zp true [11,19,26] [] 0 0 (by decide)) u12 12) u76 76),(R u23 XaS 23),(R u23 XaS 23)⟩,⟨(R u102 XhP 102),(zp false [6,54] [40] 1 0 (by decide)),(R u102 XhP 102),(R u102 XhP 102)⟩,⟨XhI,(R (zp false [17,27,29] [] 0 0 (by decide)) u30 30),XhI,XhI⟩⟩,⟨⟨(R Xrx u16 16),XwJ,(R Xrx u16 16),(R Xrx u16 16)⟩,⟨Xry,(R (R XwI u12 12) u76 76),Xry,Xry⟩,⟨Xfi,(R (zp false [29,54] [40] 1 0 (by decide)) u30 30),Xfi,Xfi⟩,⟨Xrz,(R (R (R Xwx u64 64) u88 88) u128 128),Xrz,Xrz⟩⟩,⟨⟨XrA,(R (R Xuc u12 12) u76 76),XrA,XrA⟩,⟨(R (R (R XrB u16 16) u30 30) u31 31),(zp true [14,19,38] [] 0 0 (by decide)),(R (R (R XrB u16 16) u30 30) u31 31),(R (R (R XrB u16 16) u30 30) u31 31)⟩,⟨(R Xhg u128 128),(R Xwv u16 16),(R Xhg u128 128),(R Xhg u128 128)⟩,(R u45 (R u29 (zu 60 0 [56,44,28] (by decide)) 29) 45)⟩⟩,⟨⟨⟨XbO,(zb 17 4 (by decide)),XbO,XbO⟩,⟨XcL,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),XcL,XcL⟩,⟨(R u102 XrC 102),(zp true [31,61,62] [] 0 0 (by decide)),(R u102 XrC 102),(R u102 XrC 102)⟩,⟨XhR,(R XuZ u16 16),XhR,XhR⟩⟩,⟨⟨XrD,(zb 44 2 (by decide)),XrD,XrD⟩,⟨(R u23 Xdy 23),(R (R Xwe u12 12) u76 76),(R u23 Xdy 23),(R u23 Xdy 23)⟩,⟨XrE,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u128 128),XrE,XrE⟩,⟨XrF,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u31 31) u88 88),XrF,XrF⟩⟩,⟨⟨(R XrG u88 88),(zp true [7,55] [32] 0 1 (by decide)),(R XrG u88 88),(R XrG u88 88)⟩,⟨XrH,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),XrH,XrH⟩,⟨XrI,(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u128 128),XrI,XrI⟩,⟨(R u90 XiN 90),(R (R (R XwN u30 30) u64 64) u128 128),(R u90 XiN 90),(R u90 XiN 90)⟩⟩,⟨⟨(R (R XrJ u76 76) u78 78),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (R XrJ u76 76) u78 78),(R (R XrJ u76 76) u78 78)⟩,⟨XrK,(zp true [14,35,55] [] 0 0 (by decide)),XrK,XrK⟩,⟨XfW,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),XfW,XfW⟩,(R XuV u128 128)⟩⟩,⟨⟨⟨Xds,(zb 26 1 (by decide)),Xds,Xds⟩,⟨(R (R Xbl u87 87) u93 93),(zp true [7,47,59] [] 0 0 (by decide)),(R (R Xbl u87 87) u93 93),(R (R Xbl u87 87) u93 93)⟩,⟨(R u102 Xat 102),(zp true [41,61,62] [] 0 0 (by decide)),(R u102 Xat 102),(R u102 Xat 102)⟩,⟨XrL,(R (R (R (R Xuv u16 16) u64 64) u88 88) u128 128),XrL,XrL⟩⟩,⟨⟨XrM,(zb 51 1 (by decide)),XrM,XrM⟩,⟨XeK,(R (R XuY u12 12) u76 76),XeK,XeK⟩,⟨XrN,(zp false [18,27] [40] 1 0 (by decide)),XrN,XrN⟩,⟨XrO,(R (R (R XwZ u64 64) u88 88) u128 128),XrO,XrO⟩⟩,⟨⟨XrP,(R (R Xtd u12 12) u76 76),XrP,XrP⟩,⟨(R u90 Xdd 90),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u90 Xdd 90),(R u90 Xdd 90)⟩,⟨(R u109 Xiz 109),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u109 Xiz 109),(R u109 Xiz 109)⟩,⟨XrQ,(R (R (R Xts u30 30) u64 64) u128 128),XrQ,XrQ⟩⟩,⟨⟨(R u90 XrR 90),XuK,(R u90 XrR 90),(R u90 XrR 90)⟩,⟨(R u102 Xaq 102),(zp true [19,41,59] [] 0 0 (by decide)),(R u102 Xaq 102),(R u102 Xaq 102)⟩,⟨Xhx,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),Xhx,Xhx⟩,(R Xus u128 128)⟩⟩,⟨⟨⟨XrS,(zb 31 5 (by decide)),XrS,XrS⟩,⟨XrT,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u12 12) u76 76) u78 78),XrT,XrT⟩,⟨XrU,(zp false [3,51] [40] 1 0 (by decide)),XrU,XrU⟩,⟨Xgh,(R (R (R Xxl u16 16) u64 64) u128 128),Xgh,Xgh⟩⟩,⟨⟨(R Xdz u87 87),XuO,(R Xdz u87 87),(R Xdz u87 87)⟩,⟨(R u90 Xcy 90),(R (R XvW u12 12) u76 76),(R u90 Xcy 90),(R u90 Xcy 90)⟩,⟨XrV,(R (zp false [24,29] [40] 1 0 (by decide)) u30 30),XrV,XrV⟩,⟨XrW,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),XrW,XrW⟩⟩,⟨⟨(R (R XaN u78 78) u93 93),(R (R XtI u12 12) u76 76),(R (R XaN u78 78) u93 93),(R (R XaN u78 78) u93 93)⟩,⟨(R u90 XaP 90),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u90 XaP 90),(R u90 XaP 90)⟩,⟨(R u45 XrX 45),(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),(R u45 XrX 45),(R u45 XrX 45)⟩,⟨XrY,(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u128 128),XrY,XrY⟩⟩,⟨⟨(R XdJ u87 87),(zp true [41,59] [32] 0 1 (by decide)),(R XdJ u87 87),(R XdJ u87 87)⟩,⟨XrZ,(zp true [21,47,55] [] 0 0 (by decide)),XrZ,XrZ⟩,⟨Xsa,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),Xsa,Xsa⟩,XvU⟩⟩⟩,⟨⟨⟨⟨Xdo,Xuf,Xdo,Xdo⟩,⟨Xsb,(R (R Xwl u12 12) u76 76),Xsb,Xsb⟩,⟨Xsc,(zp true [31,38,55] [] 0 0 (by decide)),Xsc,Xsc⟩,⟨Xsd,(R (R Xtv u64 64) u128 128),Xsd,Xsd⟩⟩,⟨⟨Xdw,(zb 39 0 (by decide)),Xdw,Xdw⟩,⟨(R u23 Xdk 23),(R (R XwK u12 12) u76 76),(R u23 Xdk 23),(R u23 Xdk 23)⟩,⟨Xse,(zp false [9,27] [40] 1 0 (by decide)),Xse,Xse⟩,⟨(R u102 Xsf 102),(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),(R u102 Xsf 102),(R u102 Xsf 102)⟩⟩,⟨⟨Xsg,(zb 62 2 (by decide)),Xsg,Xsg⟩,⟨(R Xsh u31 31),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R Xsh u31 31),(R Xsh u31 31)⟩,⟨Xij,(R (R (R Xwa u30 30) u64 64) u128 128),Xij,Xij⟩,⟨(R XfN u26 26),(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),(R XfN u26 26),(R XfN u26 26)⟩⟩,⟨⟨Xcd,(R (R Xvr u12 12) u76 76),Xcd,Xcd⟩,⟨(R (R (R Xsi u16 16) u31 31) u64 64),(zp true [14,19,61] [] 0 0 (by decide)),(R (R (R Xsi u16 16) u31 31) u64 64),(R (R (R Xsi u16 16) u31 31) u64 64)⟩,⟨Xsj,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xsj,Xsj⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨XdS,(zb 22 0 (by decide)),XdS,XdS⟩,⟨(R Xsk u88 88),(zp true [7,21,38] [] 0 0 (by decide)),(R Xsk u88 88),(R Xsk u88 88)⟩,⟨(R u102 Xsl 102),(zp true [35,59,61] [] 0 0 (by decide)),(R u102 Xsl 102),(R u102 Xsl 102)⟩,⟨Xie,(R XsS u16 16),Xie,Xie⟩⟩,⟨⟨(R Xsm u38 38),Xve,(R Xsm u38 38),(R Xsm u38 38)⟩,⟨(R u23 Xey 23),(R (R Xvn u12 12) u76 76),(R u23 Xey 23),(R u23 Xey 23)⟩,⟨XeS,(zp false [17,24] [40] 1 0 (by decide)),XeS,XeS⟩,⟨Xsn,(R (zp false [18,27,29] [] 0 0 (by decide)) u30 30),Xsn,Xsn⟩⟩,⟨⟨Xso,(R (R (R (zp true [11,13] [16] 0 0 (by decide)) u12 12) u76 76) u78 78),Xso,Xso⟩,⟨Xsp,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Xsp,Xsp⟩,⟨Xsq,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Xsq,Xsq⟩,⟨(R u90 XgR 90),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 XgR 90),(R u90 XgR 90)⟩⟩,⟨⟨(R u49 XcW 49),(zp true [14,31] [32] 0 1 (by decide)),(R u49 XcW 49),(R u49 XcW 49)⟩,⟨(R u113 Xev 113),(zp true [14,41,59] [] 0 0 (by decide)),(R u113 Xev 113),(R u113 Xev 113)⟩,⟨XhX,(R (zp false [5,29,33] [] 0 0 (by decide)) u30 30),XhX,XhX⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨XcD,(zb 27 3 (by decide)),XcD,XcD⟩,⟨Xbz,(zp true [7,59,61] [] 0 0 (by decide)),Xbz,Xbz⟩,⟨Xsr,(zp true [55,59,61] [] 0 0 (by decide)),Xsr,Xsr⟩,⟨Xss,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30),Xss,Xss⟩⟩,⟨⟨(R u23 Xst 23),(zb 53 1 (by decide)),(R u23 Xst 23),(R u23 Xst 23)⟩,⟨(R u90 Xsu 90),(R (R Xud u12 12) u76 76),(R u90 Xsu 90),(R u90 Xsu 90)⟩,⟨Xgs,(zp false [18,57] [40] 1 0 (by decide)),Xgs,Xgs⟩,⟨XgK,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),XgK,XgK⟩⟩,⟨⟨Xbk,(R (R (zp true [11,26] [16] 1 0 (by decide)) u12 12) u76 76),Xbk,Xbk⟩,⟨(R u90 Xdr 90),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u90 Xdr 90),(R u90 Xdr 90)⟩,⟨XhM,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),XhM,XhM⟩,⟨Xfr,(R (R (R Xxe u30 30) u64 64) u128 128),Xfr,Xfr⟩⟩,⟨⟨Xdx,(zp true [35,41] [32] 0 1 (by decide)),Xdx,Xdx⟩,⟨Xac,(zp true [19,47,61] [] 0 0 (by decide)),Xac,Xac⟩,⟨XfJ,(R (R (zp false [6,18,63] [] 0 0 (by decide)) u64 64) u128 128),XfJ,XfJ⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨Xsv,(zb 33 2 (by decide)),Xsv,Xsv⟩,⟨Xsw,(R (R XtA u12 12) u76 76),Xsw,Xsw⟩,⟨Xsx,(R (R (zp false [3,63] [40] 1 0 (by decide)) u64 64) u128 128),Xsx,Xsx⟩,⟨Xsy,(zp false [17,18,51] [] 0 0 (by decide)),Xsy,Xsy⟩⟩,⟨⟨Xsz,(zb 59 2 (by decide)),Xsz,Xsz⟩,⟨(R u90 XsA 90),(R (R Xvc u12 12) u76 76),(R u90 XsA 90),(R u90 XsA 90)⟩,⟨XhG,(R (zp false [27,29] [40] 1 0 (by decide)) u30 30),XhG,XhG⟩,⟨(R (R XsB u88 88) u128 128),(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),(R (R XsB u88 88) u128 128),(R (R XsB u88 88) u128 128)⟩⟩,⟨⟨(R (R XcS u16 16) u30 30),(R (R Xwh u12 12) u76 76),(R (R XcS u16 16) u30 30),(R (R XcS u16 16) u30 30)⟩,⟨(R (R XdV u78 78) u93 93),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R (R XdV u78 78) u93 93),(R (R XdV u78 78) u93 93)⟩,⟨(R u109 Xiq 109),(R (zp false [3,30,39] [] 0 0 (by decide)) u31 31),(R u109 Xiq 109),(R u109 Xiq 109)⟩,⟨XsC,(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),XsC,XsC⟩⟩,⟨⟨XsD,(zp true [47,59] [32] 0 1 (by decide)),XsD,XsD⟩,⟨XsE,(zp true [21,55,62] [] 0 0 (by decide)),XsE,XsE⟩,⟨Xfm,(R (R (R XwB u30 30) u64 64) u128 128),Xfm,Xfm⟩,(zb 5 3 (by decide))⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
