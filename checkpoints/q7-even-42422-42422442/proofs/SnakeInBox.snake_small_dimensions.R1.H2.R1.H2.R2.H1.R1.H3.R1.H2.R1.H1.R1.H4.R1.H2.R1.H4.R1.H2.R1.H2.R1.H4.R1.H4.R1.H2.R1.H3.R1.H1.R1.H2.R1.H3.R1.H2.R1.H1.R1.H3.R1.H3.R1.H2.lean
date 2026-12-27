import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s31000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557896908835) (lf 57349) (lf 57349)) (node (lf 7583703087) (lf 7822347312344609701912) (lf 7583703087) (lf 7583703087)) (node (lf 114912724066449) (lf 116009885728810) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727597867123) (lf 8781397866791225835556) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 900803497552822404) (lf 954870335600754742) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8120705081) (lf 1135023662652096542) (lf 8120705081) (lf 8120705081)) (node (lf 14564368537) (lf 140746615259144) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 8707718977986822127654) (lf 2072701) (lf 2072701))) (node (node (lf 1220741) (lf 109960827043870) (lf 1220741) (lf 1220741)) (node (lf 1663171) (lf 1135020364117164078) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 7674674271766769500168) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 8560145030894435418160) (lf 3522841) (lf 3522841))) (node (node (lf 3691372583) (lf 1008922874427998292) (lf 3691372583) (lf 3691372583)) (node (lf 13758980235) (lf 9298167929425630068808) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 104457765879820) (lf 7181262891) (lf 7181262891)) (node (lf 3473761) (lf 140750239547452) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597579) (lf 864780748853870616) (lf 1597579) (lf 1597579)) (node (lf 12416606357) (lf 105564659515422) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 1098994319367241776) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 7010564478907416199204) (lf 16712114405) (lf 16712114405))) (node (node (lf 147339658502154) (lf 1116999922857476160) (lf 147339658502154) (lf 147339658502154)) (node (lf 4093992987) (lf 900819992575541302) (lf 4093992987) (lf 4093992987)) (node (lf 1810635) (lf 6493992579054663139336) (lf 1810635) (lf 1810635)) (node (lf 17249034479) (lf 1153018273038991402) (lf 17249034479) (lf 17249034479))) (node (node (lf 31337759285257) (lf 11543904368) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670170696942895236) (lf 8265042165009354391606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 8560145008904202862600) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 9003056039848619868208) (lf 3309867) (lf 3309867))) (node (node (lf 7046897703) (lf 927825091356770328) (lf 7046897703) (lf 7046897703)) (node (lf 100344827885064449117683724) (lf 1117005965339525198) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429734148749317144652) (lf 140753058463756) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3482023) (lf 1099008059235991612) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 10939121694) (lf 11074183301) (lf 11074183301)) (node (lf 34638307680295) (lf 900819985864507422) (lf 34638307680295) (lf 34638307680295)) (node (lf 680007) (lf 129756532932668) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 8707908128071660404772) (lf 16577880247) (lf 16577880247))) (node (node (lf 113259295359110) (lf 1008922877850550356) (lf 113259295359110) (lf 113259295359110)) (node (lf 4228309023) (lf 1117004869317623884) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045)) (node (lf 17248821441) (lf 1153025969620500522) (lf 17248821441) (lf 17248821441))) (node (node (lf 253979) (lf 927841588460765238) (lf 253979) (lf 253979)) (node (lf 57729796874249) (lf 8265042170506912530496) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1153051256106614792) (lf 7449944167) (lf 7449944167)) (node (lf 3440961) (lf 1153049059901898802) (lf 3440961) (lf 3440961))) (node (node (lf 128654404575394) (lf 864774695634190360) (lf 128654404575394) (lf 128654404575394)) (node (lf 61028197556239) (lf 828737104602660872) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 7674638246268285353998) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 112163273670732) (lf 13356032135) (lf 13356032135)) (node (lf 105015642742935) (lf 954873077803057182) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 140753058463827) (lf 2023575) (lf 2023575)) (node (lf 136905641238713) (lf 8781442903887011250214) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013723795) (lf 94568201715736) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389105) (lf 900825483422728238) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 7231916385199915925512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195149) (lf 828759092486406192) (lf 3195149) (lf 3195149))) (node (node (lf 1843393) (lf 954873081829687368) (lf 1843393) (lf 1843393)) (node (lf 128107668971721) (lf 9298113881832055013440) (lf 128107668971721) (lf 128107668971721)) (node (lf 7584161865) (lf 96761050169356) (lf 7584161865) (lf 7584161865)) (node (lf 3359055) (lf 8781532985775163473976) (lf 3359055) (lf 3359055))) (node (node (lf 26941189316623) (lf 7822284261949826400280) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 140751649488910) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695729) (lf 6789194534027151147028) (lf 62129722695729) (lf 62129722695729)) (node (lf 9664225310) (lf 1153052362060709992) (lf 9664225310) (lf 9664225310))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939924592) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751766673) (lf 9298086838244058185752) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 1062965521945559082) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13724918087124272316500) (lf 8560054952304818077732) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1006739467) (lf 107214598438966) (lf 1006739467) (lf 1006739467)) (node (lf 12416639129) (lf 136347495825438) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 7674485120582419595272) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675216444) (lf 1153035864956862502) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1237015) (lf 123154966773790) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 1117015860944044078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 9002839845076273135624) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 7674728336952530599984) (lf 3473695) (lf 3473695))) (node (node (lf 126456052375714) (lf 123154966904928) (lf 126456052375714) (lf 126456052375714)) (node (lf 1679437) (lf 8265096220299510841420) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 130849266171916) (lf 15906726059) (lf 15906726059)) (node (lf 3162467) (lf 1071964470836232252) (lf 3162467) (lf 3162467)))) (node (node (node (lf 872488965) (lf 918841536568459288) (lf 872488965) (lf 872488965)) (node (lf 16443138197) (lf 123156845821982) (lf 16443138197) (lf 16443138197)) (node (lf 102762974726248130400632852) (lf 1044951123972915250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549845) (lf 8560118002699601379364) (lf 16980549845) (lf 16980549845))) (node (node (lf 43432789794827) (lf 1008916280780783688) (lf 43432789794827) (lf 43432789794827)) (node (lf 11585104751533024952346) (lf 1135007173199233078) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 2056403) (lf 7674584199774221926408) (lf 2056403) (lf 2056403)) (node (lf 16846282943) (lf 1153019372550635562) (lf 16846282943) (lf 16846282943))) (node (node (lf 10330573028832560988168) (lf 105562780467246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13893181639) (lf 8265069186607118663734) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 7674728314962298044424) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 1153052358302613552) (lf 3162419) (lf 3162419))) (node (node (lf 7046832165) (lf 1116976278524903448) (lf 7046832165) (lf 7046832165)) (node (lf 130305886871749) (lf 9298276022413756923988) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 140753461166092) (lf 139104127639725) (lf 139104127639725)) (node (lf 3228021) (lf 7674728344649111994430) (lf 3228021) (lf 3228021)))) (node (node (node (lf 1105927) (lf 107215269134366) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 1116992771199516702) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 17180647484) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 1153055656032239652) (lf 2039929) (lf 2039929))) (node (node (lf 11879456911) (lf 123158389456992) (lf 11879456911) (lf 11879456911)) (node (lf 12886466742) (lf 1135023665873649748) (lf 12886466742) (lf 12886466742)) (node (lf 14832804045) (lf 6789167505832317108232) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 8707800044979138199594) (lf 3187075) (lf 3187075))) (node (node (lf 1810581) (lf 1116992772810670134) (lf 1810581) (lf 1810581)) (node (lf 99135754527527676485877768) (lf 7822338327135587500096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 792714901499052044) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 1044936275599523896) (lf 3547567) (lf 3547567))) (node (node (lf 97318390292645) (lf 83570400280600) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 1062965519663857672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666995246) (lf 1062927584633257998) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3441021) (lf 9003074065242245660740) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1677795333) (lf 136350985904248) (lf 1677795333) (lf 1677795333)) (node (lf 9076653869361651925142) (lf 1135017065582231582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 140753864646772) (lf 5973385289) (lf 5973385289)) (node (lf 141303956054201) (lf 828753594928267302) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46730922074131) (lf 900803498022076440) (lf 46730922074131) (lf 46730922074131)) (node (lf 17248559295) (lf 1008911876090232878) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 8781442887394336833544) (lf 17248821457) (lf 17248821457)) (node (lf 3162383) (lf 8560118009296671146032) (lf 3162383) (lf 3162383))) (node (node (lf 352291) (lf 1135017066924834888) (lf 352291) (lf 352291)) (node (lf 7969930299079227113608) (lf 1116998268758130752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129425608) (lf 1044931877552914444) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391829) (lf 8781587028970692018232) (lf 3391829) (lf 3391829))) (node (node (lf 61026184060943) (lf 9298023787849274884120) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192783) (lf 950356289404665892) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 1062930883168141332) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 100065222352950)))) (node (node (node (node (lf 1335429) (lf 136349106503747) (lf 1335429) (lf 1335429)) (node (lf 12886352016) (lf 9298113859841822457880) (lf 12886352016) (lf 12886352016)) (node (lf 696403) (lf 950360688256548912) (lf 696403) (lf 696403)) (node (lf 136905641320661) (lf 7010555471708161441828) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403045515) (lf 918841539252813888) (lf 10403045515) (lf 10403045515)) (node (lf 12953526425) (lf 105564659515438) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 6493920521460625080328) (lf 761931) (lf 761931)) (node (lf 141304224719085) (lf 8781713119864653971494) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691241495) (lf 11543904302) (lf 3691241495) (lf 3691241495)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 936823494652952584) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 1153029268558086192) (lf 3227941) (lf 3227941))) (node (node (lf 3288653861) (lf 138548129792112) (lf 3288653861) (lf 3288653861)) (node (lf 42336231399437) (lf 1008918474234003532) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 1044939574134423564) (lf 16846250155) (lf 16846250155)) (node (lf 3244397) (lf 1062963868517138492) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483134469) (lf 954870333587488792) (lf 2483134469) (lf 2483134469)) (node (lf 16443023509) (lf 100059182383134) (lf 16443023509) (lf 16443023509)) (node (lf 8117540287063797563540) (lf 1044951124375568440) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147507) (lf 1062939679261163556) (lf 8121147507) (lf 8121147507))) (node (node (lf 9961593105863866925062) (lf 954875284275494988) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564735) (lf 954868685662224448) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1153011673687425032) (lf 2056347) (lf 2056347)) (node (lf 140754267521214) (lf 1044928579018129450) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 10268876937) (lf 116557896908846) (lf 10268876937) (lf 10268876937)) (node (lf 13893165191) (lf 1008906379606097974) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 8707800026287440527368) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 1062947375842558002) (lf 3359035) (lf 3359035))) (node (node (lf 3825606665) (lf 864785696656195608) (lf 3825606665) (lf 3825606665)) (node (lf 8707854109071898132676) (lf 1135043453861691504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 6494001589552452780046) (lf 130307497500845) (lf 130307497500845)) (node (lf 3375481) (lf 8560226103384309628990) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9597689991) (lf 116561319460894) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091735) (lf 927847081589604382) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777863) (lf 950373883738456132) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466033208) (lf 1153014974235623462) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14026940553) (lf 1135030264486920288) (lf 14026940553) (lf 14026940553)) (node (lf 35738356228145) (lf 136350985551984) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810637) (lf 7674611221371986198536) (lf 1810637) (lf 1810637)) (node (lf 3285391) (lf 1153055656434892842) (lf 3285391) (lf 3285391))) (node (node (lf 10551960982613777399822) (lf 927847086018904128) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035271) (lf 9298077853035035983936) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1062939679260966924) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 7674701319752812838968) (lf 3293509) (lf 3293509))) (node (node (lf 96768634470564) (lf 7822239225953552613400) (lf 96768634470564) (lf 96768634470564)) (node (lf 113813078204559) (lf 116010422517772) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407344877774) (lf 8560226076996030562318) (lf 131407344877774) (lf 131407344877774)) (node (lf 3383707) (lf 8781695128555888640080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110510650499207) (lf 109964249595950) (lf 110510650499207) (lf 110510650499207)) (node (lf 1515577) (lf 1117004865827602462) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 828737101985054728) (lf 8120967257) (lf 8120967257)) (node (lf 9187586568371679461560) (lf 1153022670817132582) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1243039678052057092) (lf 1008889889079164952) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 17248559281) (lf 918844280247222318) (lf 17248559281) (lf 17248559281)) (node (lf 942187) (lf 801715504489578504) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 882802288551755824) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 112159850627148) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443753096) (lf 9150503904843137646664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355080093896) (lf 140749299908620) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424599) (lf 1153049060304551992) (lf 3424599) (lf 3424599))) (node (node (lf 34637770743823) (lf 8265042148516679974936) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192777) (lf 950357389050527782) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312604388730732592) (lf 6272640672762163413028) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 107215269789760)))) (node (node (node (node (lf 1335431) (lf 138551552508028) (lf 1335431) (lf 1335431)) (node (lf 16308953267) (lf 1116976278525575192) (lf 16308953267) (lf 16308953267)) (node (lf 1745107) (lf 936845485086998576) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 8781442902787499622436) (lf 16443662549) (lf 16443662549))) (node (node (lf 909820593553129611) (lf 1008911880586788928) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4228358195) (lf 123156845821998) (lf 4228358195) (lf 4228358195)) (node (lf 614427) (lf 7674512142180183867400) (lf 614427) (lf 614427)) (node (lf 1153060609606910172) (lf 792726996932493354) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282159251) (lf 112161729937484) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289221) (lf 8265006136212335362102) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 1098953083654209544) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 9002947953457562779696) (lf 3211559) (lf 3211559))) (node (node (lf 3825606695) (lf 819738698689265688) (lf 3825606695) (lf 3825606695)) (node (lf 51132458639373) (lf 9298276018015710412876) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930667) (lf 140750642249740) (lf 68727060930667) (lf 68727060930667)) (node (lf 3285391) (lf 1071984262045827132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 1134996726496591896) (lf 4630814725) (lf 4630814725)) (node (lf 134152365310100) (lf 123151745138718) (lf 134152365310100) (lf 134152365310100)) (node (lf 729171) (lf 140751649833016) (lf 729171) (lf 729171)) (node (lf 2040055) (lf 8560226089090658467876) (lf 2040055) (lf 2040055))) (node (node (lf 113809185431687) (lf 1135019269370642508) (lf 113809185431687) (lf 113809185431687)) (node (lf 35738356211759) (lf 1135012670757371968) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389402717) (lf 6789149491433807593480) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 7231979454286396899370) (lf 17249050849) (lf 17249050849))) (node (node (lf 7969822186296669536392) (lf 138548129792046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 40136939708425) (lf 9298276005921082507318) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (node (lf 3309885) (lf 8707718984583891894322) (lf 3309885) (lf 3309885))) (node (node (lf 1400875) (lf 94568201453592) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 950356287525617672) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 765690006005432334) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3473785) (lf 8781695118660283990078) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10134610055) (lf 136350381572126) (lf 10134610055) (lf 10134610055)) (node (lf 105015642841255) (lf 1116998268757737502) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 140751649931332) (lf 2023635) (lf 2023635)) (node (lf 136905775456441) (lf 7231916401692590342182) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 138546787516483) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702584) (lf 954863182198259758) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 6567833598545164107784) (lf 778271) (lf 778271)) (node (lf 3514795) (lf 7674647272159237783600) (lf 3514795) (lf 3514795))) (node (node (lf 1581209) (lf 1116998270368809024) (lf 1581209) (lf 1581209)) (node (lf 114912455598217) (lf 9298086860234290741312) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 792726996127137804) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 1153025970560024632) (lf 3457353) (lf 3457353))) (node (node (lf 129754184655012) (lf 9297978751853001097240) (lf 129754184655012) (lf 129754184655012)) (node (lf 1071971074416623758) (lf 116012436029452) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856913489) (lf 8781713106670514438158) (lf 62129856913489) (lf 62129856913489)) (node (lf 89620399390744) (lf 1153052360450097232) (lf 89620399390744) (lf 89620399390744)))) (node (node (node (lf 110511187435657) (lf 13087146030) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825655833) (lf 1135020364117164062) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 936823494652559368) (lf 8120901657) (lf 8120901657)) (node (lf 2072827) (lf 1062940778772791334) (lf 2072827) (lf 2072827))) (node (node (lf 1253525) (lf 11543904286) (lf 1253525) (lf 1253525)) (node (lf 581699) (lf 1008918473160097838) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 8781451894593591590920) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 1071953475719888944) (lf 3375385) (lf 3375385))) (node (node (lf 11611185285) (lf 1008919575893114958) (lf 11611185285) (lf 11611185285)) (node (lf 7181295691) (lf 9298086864632337252424) (lf 7181295691) (lf 7181295691)) (node (lf 7315742795) (lf 936849882931986444) (lf 7315742795) (lf 7315742795)) (node (lf 3318163) (lf 882809985133166652) (lf 3318163) (lf 3318163))) (node (node (lf 61026049777679) (lf 8265060162915189489688) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573321) (lf 1098994318696153126) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 7010510435711887654948) (lf 16443662515) (lf 16443662515)) (lf 112159850332227))))) (node (node (node (node (node (lf 90117) (lf 123156242235488) (lf 90117) (lf 90117)) (node (lf 62126769446959) (lf 8265069170114444247064) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556881) (lf 950363986388828202) (lf 123709085556881) (lf 123709085556881)) (node (lf 68727597867109) (lf 1153012775078117412) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 900803498022609030) (lf 1008906378532012067) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 66524816023577) (lf 123152819290142) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272265) (lf 6272532570977943535624) (lf 15101272265) (lf 15101272265)) (node (lf 68727329366077) (lf 8781505954281794551846) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14295408773) (lf 112159850332190) (lf 14295408773) (lf 14295408773)) (node (lf 1613893) (lf 1008922871206674478) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 8707718983484380266544) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120685952352403462) (lf 116557897138260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772278987) (lf 1117002666804641864) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 114354578489356) (lf 16040960235) (lf 16040960235)) (node (lf 3490145) (lf 936856480001851452) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597587) (lf 878307490654584856) (lf 1597587) (lf 1597587)) (node (lf 16443187379) (lf 109962706092062) (lf 16443187379) (lf 16443187379)) (node (lf 64327135043605) (lf 140751649767472) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114389) (lf 828752495416639524) (lf 16712114389) (lf 16712114389))) (node (node (lf 1207006482449645572) (lf 1135014321366990912) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8254890027) (lf 954863188104085558) (lf 8254890027) (lf 8254890027)) (node (lf 2056413) (lf 6789140484234552836104) (lf 2056413) (lf 2056413)) (node (lf 17249034431) (lf 7010564482205951082538) (lf 17249034431) (lf 17249034431))) (node (node (lf 10330428896601853558792) (lf 136350985748600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670172895966150788) (lf 9298059833138968330294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 8781505937789120135176) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 1153049059767681072) (lf 3326251) (lf 3326251))) (node (node (lf 7046750217) (lf 954846689523646488) (lf 7046750217) (lf 7046750217)) (node (lf 100344827939109294114947084) (lf 9150593983432754987092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845590604) (lf 1071986461069115404) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3506545) (lf 140753326932028) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221666949) (lf 13086605342) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855638) (lf 954863182198259742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974931) (lf 134154579509308) (lf 974931) (lf 974931)) (node (lf 2023655) (lf 8781695104366632828964) (lf 2023655) (lf 2023655))) (node (node (lf 9731956873) (lf 116561319690324) (lf 9731956873) (lf 9731956873)) (node (lf 4228243487) (lf 1117005968829251662) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 8781397851398063046664) (lf 15101305037) (lf 15101305037)) (node (lf 141304224751841) (lf 7674728333653995716650) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1269907) (lf 954863186225037366) (lf 1269907) (lf 1269907)) (node (lf 99135754527527676485877828) (lf 900825486107148352) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 9003083039456151584776) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 1153051258925187122) (lf 3473729) (lf 3473729))) (node (node (lf 1053936882281627786) (lf 900803493190025240) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 116007604027400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929871) (lf 8560081961807954444302) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375485) (lf 1153035866970128452) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7305658333200028598407) (lf 123158389948512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802505322663) (lf 1008916274136809502) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004269683425430) (lf 140753059340392) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 136905641107641) (lf 1153018272770555942) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013756563) (lf 83572547764248) (lf 12013756563) (lf 12013756563)) (node (lf 12953575609) (lf 918839882200645678) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 7674638242969750470664) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244301) (lf 7010591507102250238000) (lf 3244301) (lf 3244301))) (node (node (lf 123158188458128) (lf 1008916277358231624) (lf 123158188458128) (lf 123158188458128)) (node (lf 119311039013001) (lf 1008911877164236864) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121032777) (lf 855780690384781324) (lf 8121032777) (lf 8121032777)) (node (lf 3457359) (lf 1153029269094957112) (lf 3457359) (lf 3457359))) (node (node (lf 61026184060967) (lf 8265006119719660945432) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434573) (lf 950356288330924052) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722499121) (lf 7674638249566820237332) (lf 62129722499121) (lf 62129722499121)) (node (lf 13087408158) (lf 1153055660595642472) (lf 13087408158) (lf 13087408158))))) (node (node (node (node (lf 1106053) (lf 9664593987) (lf 1106053) (lf 1106053)) (node (lf 12886352044) (lf 8265096191712208519192) (lf 12886352044) (lf 12886352044)) (node (lf 1008921229322190992) (lf 1098994318964588586) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13724936101522781798484) (lf 6567833613938326896676) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2885787659) (lf 1116999922186387510) (lf 2885787659) (lf 2885787659)) (node (lf 16711622839) (lf 138546787516446) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 8707502788712033533960) (lf 14564270233) (lf 14564270233)) (node (lf 14020088513050138345532) (lf 8707908129171172032550) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2080579607) (lf 9664593950) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115941660810297348) (lf 1135030259721961518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1153022668803866632) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 8560172052492199690288) (lf 3490079) (lf 3490079))) (node (node (lf 126455045701766) (lf 1117015862554853472) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 954875278705459276) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846282987) (lf 17180360716) (lf 16846282987) (lf 16846282987)) (node (lf 3309923) (lf 1098986069003108412) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409359877) (lf 927831143637172248) (lf 1409359877) (lf 1409359877)) (node (lf 12416491669) (lf 11543642142) (lf 12416491669) (lf 12416491669)) (node (lf 134704738771141) (lf 1062965522482430002) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 1153022670682914852) (lf 16443547861) (lf 16443547861))) (node (node (lf 43432789794823) (lf 109964249923656) (lf 43432789794823) (lf 43432789794823)) (node (lf 11585104750432842235930) (lf 900825490133680192) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 1728667) (lf 8560027915313891016712) (lf 1728667) (lf 1728667)) (node (lf 16577847487) (lf 7010591503803715354666) (lf 16577847487) (lf 16577847487))) (node (node (lf 10330573028832560971784) (lf 109960827043886) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15503794375) (lf 8265096208204882935862) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 8781532959386884407304) (lf 15906709733) (lf 15906709733)) (node (lf 3227955) (lf 1153055656837546032) (lf 3227955) (lf 3227955))) (node (node (lf 3825508361) (lf 1134990677302820888) (lf 3825508361) (lf 3825508361)) (node (lf 130306155323589) (lf 1117015860944175200) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 6493992582353198022670) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277173) (lf 8560172060188781084734) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1006706695) (lf 109964249595934) (lf 1006706695) (lf 1006706695)) (node (lf 101717107957911) (lf 1135007169977434142) (lf 101717107957911) (lf 101717107957911)) (node (lf 974871) (lf 950373883335802942) (lf 974871) (lf 974871)) (node (lf 66528306077753) (lf 765703200144965670) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14026940559) (lf 1117015863829921888) (lf 14026940559) (lf 14026940559)) (node (lf 1581121) (lf 123156845953120) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 765686707470549000) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 1153035865225297962) (lf 3219847) (lf 3219847))) (node (node (lf 14765211796) (lf 1135007171320184886) (lf 14765211796) (lf 14765211796)) (node (lf 99135754527527676485861384) (lf 8265060184905422045248) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 882786895388639244) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 1062950674377441336) (lf 3178821) (lf 3178821))) (node (node (lf 130304007577771) (lf 1116976278525034520) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858300615) (lf 1098994316682887176) (lf 114912858300615) (lf 114912858300615)) (node (lf 110620845065368920025317422) (lf 1071934784022216718) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473789) (lf 1153051260133146692) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4899020805) (lf 136350985551939) (lf 4899020805) (lf 4899020805)) (node (lf 9076626847213796245654) (lf 954875276826345502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 639585914816921608) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360920) (lf 7010591501604692099110) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46730922074117) (lf 918817896531591192) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953526449) (lf 105560632983598) (lf 12953526449) (lf 12953526449)) (node (lf 1153045214430691536) (lf 9002803816279254106120) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211535) (lf 9002839867066505691184) (lf 3211535) (lf 3211535))) (node (node (lf 417827) (lf 927853683088670796) (lf 417827) (lf 417827)) (node (lf 8560226109437932765320) (lf 1135012667536048192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136355080093924) (lf 1062946276330831884) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 1153035866164822072) (lf 3424597) (lf 3424597))) (node (node (lf 34637770743847) (lf 7527172385566955733016) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750395977) (lf 140751649669156) (lf 53331750395977) (lf 53331750395977)) (node (lf 111225344864161882050265136) (lf 140747420958740) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 107214598701110)))) (node (node (node (node (lf 1597573) (lf 136352529252472) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 1008889886931681304) (lf 1466419) (lf 1466419)) (node (lf 680003) (lf 116010288382000) (lf 680003) (lf 680003)) (node (lf 16712114419) (lf 7231916400593078714404) (lf 16712114419) (lf 16712114419))) (node (node (lf 11476787339) (lf 927848738507571264) (lf 11476787339) (lf 11476787339)) (node (lf 16711688377) (lf 109962706092078) (lf 16711688377) (lf 16711688377)) (node (lf 1007709) (lf 666607515668217864) (lf 1007709) (lf 1007709)) (node (lf 9445872513900345131228) (lf 1153051258119880742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893331) (lf 100067102031926) (lf 10268893331) (lf 10268893331)) (node (lf 112713432342661) (lf 7527136373262611120182) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1044909887320457224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 8560226095687728234544) (lf 3260709) (lf 3260709))) (node (node (lf 3825524773) (lf 1135043455203901560) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162629) (lf 9150593979034708475980) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 140750239547404) (lf 15772246187) (lf 15772246187)) (node (lf 3260781) (lf 1071971067906097212) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4630618117) (lf 1008913529116033048) (lf 4630618117) (lf 4630618117)) (node (lf 101167016476820) (lf 105557411610654) (lf 101167016476820) (lf 101167016476820)) (node (lf 9003002018649834406036) (lf 1062965522885083192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 140748494700580) (lf 8121147495) (lf 8121147495))) (node (node (lf 9961593105864873598986) (lf 1008918479804039244) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362592311) (lf 1008911881190768704) (lf 4362592311) (lf 4362592311)) (node (lf 1126020867216195738) (lf 6272640657369000624136) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 140753999085758) (lf 1062942977796046890) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 101715094446217) (lf 123154966773806) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503777927) (lf 9150593966940080570422) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 8781587002582412951560) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 140749434224690) (lf 3391803) (lf 3391803))) (node (node (lf 7046897713) (lf 900814493675225112) (lf 7046897713) (lf 7046897713)) (node (lf 990906280989769924) (lf 116007603634184) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139104127393965) (lf 6789149494732342476814) (lf 139104127393965) (lf 139104127393965)) (node (lf 3408249) (lf 8707800055974254477374) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10134560903) (lf 123156241842206) (lf 10134560903) (lf 10134560903)) (node (lf 135802505339063) (lf 954868679756480542) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 1044951125180874820) (lf 2023641) (lf 2023641)) (node (lf 13872496543862660726840) (lf 6789194543922755797030) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 114910844559497) (lf 136350381572208) (lf 114910844559497) (lf 114910844559497)) (node (lf 35738222010417) (lf 138550008840304) (lf 35738222010417) (lf 35738222010417)) (node (lf 2072797) (lf 8560054936911655288840) (lf 2072797) (lf 2072797)) (node (lf 3293443) (lf 6789203556619568693296) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777367054) (lf 954868683783176256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455614601) (lf 7822347334334842257472) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 792724797103849484) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 8560145035292481929272) (lf 3342661) (lf 3342661))) (node (node (lf 1062946280693907620) (lf 8264961083723387158552) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071971074416656582) (lf 116010825220108) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856946281) (lf 8707800029585975410702) (lf 62129856946281) (lf 62129856946281)) (node (lf 10939924547) (lf 1153049061915164752) (lf 10939924547) (lf 10939924547)))) (node (node (node (lf 110511187370119) (lf 112163272884270) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362543159) (lf 1135019264605519902) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 74770817318920) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302006923448) (lf 855775192826740774) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1243039678253408260) (lf 83572548304920) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1153027620231119024) (lf 1117002666804314158) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 876611) (lf 7010564463514253410312) (lf 876611) (lf 876611)) (node (lf 3227925) (lf 936845484885508144) (lf 3227925) (lf 3227925))) (node (node (lf 1466531) (lf 1117004867438575692) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 8265069196502723313736) (lf 1663051) (lf 1663051)) (node (lf 136355080077512) (lf 855781789896425484) (lf 136355080077512) (lf 136355080077512)) (node (lf 3490135) (lf 1153051259327840312) (lf 3490135) (lf 3490135))) (node (node (lf 61027123585067) (lf 900803495874592792) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858317001) (lf 950360687585460262) (lf 114912858317001) (lf 114912858317001)) (node (lf 1990771) (lf 6494001601647080685604) (lf 1990771) (lf 1990771)) (lf 109960827043907)))) (node (node (node (node (lf 1597575) (lf 89620398456856) (lf 1597575) (lf 1597575)) (node (lf 133602945163411) (lf 1134990677303492632) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728707) (lf 950373882396278832) (lf 1728707) (lf 1728707)) (node (lf 139104933028069) (lf 9002803831672416895012) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 147335430619140) (lf 1008913531800387648) (lf 147335430619140) (lf 147335430619140)) (node (lf 4228358187) (lf 11543642158) (lf 4228358187) (lf 4228358187)) (node (lf 1007643) (lf 8781316786604770230280) (lf 1007643) (lf 1007643)) (node (lf 1139548161054703836) (lf 7231916403891613597738) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282159239) (lf 113261241565262) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172896167502018) (lf 864791191529979958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 140746615652360) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 1153035865627951152) (lf 3162411) (lf 3162411))) (node (node (lf 3288653833) (lf 864774695634059288) (lf 3288653833) (lf 3288653833)) (node (lf 59928551661581) (lf 9298113889528636407886) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 1044949469739221004) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342703) (lf 1099005860212703292) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 1135014318682636312) (lf 10000343173) (lf 10000343173)) (node (lf 134152767963284) (lf 7516569630) (lf 134152767963284) (lf 134152767963284)) (node (lf 729159) (lf 116011630624828) (lf 729159) (lf 729159)) (node (lf 16712130791) (lf 8707800041680603316260) (lf 16712130791) (lf 16712130791))) (node (node (lf 79174434898054) (lf 1008919579315667022) (lf 79174434898054) (lf 79174434898054)) (node (lf 35738356211743) (lf 1117002670294368328) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 747672308961034248) (lf 6241820749) (lf 6241820749)) (node (lf 17249050817) (lf 7674701312056231444522) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269787) (lf 864791193677463606) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 7527172407557188288576) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 8781695088973470040072) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 8781505960878864318514) (lf 3350935) (lf 3350935))) (node (node (lf 10994736874783047434250) (lf 1116987275789402136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062970472298815684) (lf 950357387037261832) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1135037413930401964) (lf 8560054940210190172174) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3506553) (lf 1153049060707205182) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208351879) (lf 136352529055774) (lf 11208351879) (lf 11208351879)) (node (lf 105015642841239) (lf 1135012667535654942) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 1062965524495695952) (lf 1728663) (lf 1728663)) (node (lf 141303956283625) (lf 7674638259462424887334) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 138551552344176) (lf 3422724115) (lf 3422724115)) (node (lf 1441187619047702576) (lf 1008906378532012078) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 6789194527430081380360) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 8560090987698906873904) (lf 3547567) (lf 3547567))) (node (node (lf 1843353) (lf 1135012668878323776) (lf 1843353) (lf 1843353)) (node (lf 128107668906181) (lf 8265096213702441074752) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642341) (lf 936842186350477324) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293515) (lf 7674728341350577111096) (lf 3293515) (lf 3293515))) (node (node (lf 26941189349415) (lf 7379562404179991855128) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071970524325265550) (lf 127557509644300) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856913457) (lf 6493992585651732906004) (lf 62129856913457) (lf 62129856913457)) (node (lf 83572547936280) (lf 1153055658985029712) (lf 83572547936280) (lf 83572547936280)))) (node (node (node (lf 684626317392527492) (lf 136352529055790) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8120639543) (lf 1008922871206674462) (lf 8120639543) (lf 8120639543)) (node (lf 15101272277) (lf 1044909887320064008) (lf 15101272277) (lf 15101272277)) (node (lf 16980599027) (lf 140748628918310) (lf 16980599027) (lf 16980599027))) (node (node (lf 14295441557) (lf 9664053278) (lf 14295441557) (lf 14295441557)) (node (lf 614467) (lf 112157702848558) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 828737102253850632) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 140749300006960) (lf 3424537) (lf 3424537))) (node (node (lf 15369347237) (lf 113259362254926) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 8265096218100487585864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 1062950674377408524) (lf 7315742763) (lf 7315742763)) (node (lf 3375457) (lf 936853181466918972) (lf 3375457) (lf 3375457))) (node (node (lf 91277957943850287122169870) (lf 918817894384107544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858284177) (lf 950356289807319082) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846348531) (lf 7674593222366639472676) (lf 16846348531) (lf 16846348531)) (lf 112163273441356))))) (node (node (node (node (node (lf 90119) (lf 123154966773827) (lf 90119) (lf 90119)) (node (lf 7583834161) (lf 927825093638864920) (lf 7583834161) (lf 7583834161)) (node (lf 123709085524113) (lf 950367284923760682) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727597867093) (lf 6567806592340562624548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 900803498022609028) (lf 1008906378532118582) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8120639513) (lf 1117015860944044062) (lf 8120639513) (lf 8120639513)) (node (lf 16711950553) (lf 6493893499862860808200) (lf 16711950553) (lf 16711950553)) (node (lf 14020088513050675347548) (lf 1153025969352065062) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1745045) (lf 113259361976350) (lf 1745045) (lf 1745045)) (node (lf 46734412161093) (lf 1135023662652096558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 8707691939896383438856) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 8781505959779352690736) (lf 3408159) (lf 3408159))) (node (node (lf 127005875298439) (lf 1117009265485086804) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893197963) (lf 1135017065582559304) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 127550328635404) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 1044942872669356092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 900809545872900120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838485) (lf 112161729380382) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632900) (lf 950360688390766642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 7010591500505180471332) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 147339658502148) (lf 918844288233209928) (lf 147339658502148) (lf 147339658502148)) (node (lf 4228276267) (lf 100067101769782) (lf 4228276267) (lf 4228276267)) (node (lf 1810587) (lf 738665109706276872) (lf 1810587) (lf 1810587)) (node (lf 17249001711) (lf 8560090984400371990570) (lf 17249001711) (lf 17249001711))) (node (node (lf 10330573011789929414664) (lf 138550009004156) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 9002866866674037407752) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 8781713125362212110384) (lf 3522863) (lf 3522863))) (node (node (lf 3825606693) (lf 1008889885857398808) (lf 3825606693) (lf 3825606693)) (node (lf 100344827939109294114897932) (lf 9298167936022699835476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788193594314358860) (lf 1099008059235991564) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3539313) (lf 140753461166140) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221798021) (lf 100066497314846) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407757334) (lf 1008906378532012062) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679959) (lf 17180549180) (lf 679959) (lf 679959)) (node (lf 2023607) (lf 1153049058962374692) (lf 2023607) (lf 2023607))) (node (node (lf 97316511015049) (lf 1117009268907638868) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307647519) (lf 1008922876307046484) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980386013) (lf 1153012773199069192) (lf 16980386013) (lf 16980386013)) (node (lf 1157563659344150720) (lf 8560172049193664806954) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1269899) (lf 1008906381753581622) (lf 1269899) (lf 1269899)) (node (lf 99135164195684672269221896) (lf 9150485886046581620800) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1153052355618258952) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 882806686598266936) (lf 3506497) (lf 3506497))) (node (node (lf 1053936882281627786) (lf 954846689523777560) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100948774286038799349235726) (lf 950367282642059272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856897103) (lf 8707655914397899292686) (lf 62129856897103) (lf 62129856897103)) (node (lf 3391869) (lf 9003056050843736145988) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1122313) (lf 13087637616) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 109958679560222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1099008059235991635) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 6789203551122010554406) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7748434236364146507923) (lf 819738704729260056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575601) (lf 927847081589604398) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 8560081958509419560968) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 7231952435987167510576) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 109960827371592) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 9150593972437638709312) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 882802288551657484) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490127) (lf 8560226100085774745656) (lf 3490127) (lf 3490127))) (node (node (lf 34637904994319) (lf 864774698855563288) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 116008409333780) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 8560081965106489327636) (lf 62129454063665) (lf 62129454063665)) (node (lf 9664225326) (lf 1153052362329145452) (lf 9664225326) (lf 9664225326))))) (node (node (node (node (lf 1138821) (lf 13087408240) (lf 1138821) (lf 1138821)) (node (lf 11879678096) (lf 954846691403137048) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229322158224) (lf 950357389721616432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724936103172250566740) (lf 6789194542823244169252) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 2885804043) (lf 900825489529700416) (lf 2885804043) (lf 2885804043)) (node (lf 136902151184567) (lf 1135043453861691422) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711884953) (lf 8781289765007005958152) (lf 16711884953) (lf 16711884953)) (node (lf 14020088509751603462204) (lf 8781695105466144456742) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3691192343) (lf 136349106503710) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115943859833552900) (lf 136347495825454) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 855758700152324104) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 8707746005082144538672) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981061849222) (lf 1135030261064368224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 882809985133166604) (lf 16040943819) (lf 16040943819)) (node (lf 3342691) (lf 140750642249788) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630585349) (lf 927848735823216664) (lf 4630585349) (lf 4630585349)) (node (lf 16443187365) (lf 136350985551902) (lf 16443187365) (lf 16443187365)) (node (lf 134704470204565) (lf 116010825252920) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 936838887815741476) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 43433863667727) (lf 1117002671837872200) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389140541) (lf 918839888643194944) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 8707601867903835865096) (lf 2056395) (lf 2056395)) (node (lf 140754267586798) (lf 882798990016872490) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 84122774184073) (lf 112159850332206) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490512007) (lf 954863184077553718) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1153029265873731592) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 7010591508201761865778) (lf 3359031) (lf 3359031))) (node (node (lf 7046897701) (lf 94568200912920) (lf 7046897701) (lf 7046897701)) (node (lf 130306960662733) (lf 1135030259722092640) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590605) (lf 8707601871202370748430) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309941) (lf 8781532989073698357310) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2617319431) (lf 112163272884254) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669491) (lf 900825483422728222) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038938879508502) (lf 1044951124778221630) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164312) (lf 7010528451209908797478) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 114910844559503) (lf 1117015865977405536) (lf 114910844559503) (lf 114910844559503)) (node (lf 35738356260921) (lf 1117015864433901664) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810645) (lf 7010528434717234380808) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 9003056036550084984874) (lf 3227907) (lf 3227907))) (node (node (lf 10551960965571011592206) (lf 900825488254632000) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147973) (lf 918839884616663104) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1044916484389896204) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 140749836877880) (lf 3227973) (lf 3227973))) (node (node (lf 130303739125925) (lf 1134990677302951960) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967751) (lf 116009885581324) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 140747018305550) (lf 16040943823) (lf 16040943823)) (node (lf 3506557) (lf 1153052359644790852) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4899151881) (lf 136352529481848) (lf 4899151881) (lf 4899151881)) (node (lf 9076653869361651826838) (lf 1008918473160097822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 765686706262343688) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812360888) (lf 7674674288259443916838) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1243006692703223812) (lf 927825095786348568) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 141300197695665) (lf 1116998268757737518) (lf 141300197695665) (lf 141300197695665)) (node (lf 876645) (lf 1153018270757289992) (lf 876645) (lf 876645)) (node (lf 3293455) (lf 1153022671488221232) (lf 3293455) (lf 3293455))) (node (node (lf 1351843) (lf 954875280852942924) (lf 1351843) (lf 1351843)) (node (lf 8560262138234951729288) (lf 7600977402648716738632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 1071953475719790604) (lf 128108541542600) (lf 128108541542600)) (node (lf 3473749) (lf 8707908139066776682552) (lf 3473749) (lf 3473749))) (node (node (lf 25841409253391) (lf 7600959361861928157208) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 950352991003951142) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 1153025968144105492) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 105564056191040)))) (node (node (node (node (lf 1138823) (lf 138549405024380) (lf 1138823) (lf 1138823)) (node (lf 11289920813158002606098) (lf 9150593950447406153752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942163) (lf 950363986791481392) (lf 942163) (lf 942163)) (node (lf 139104664576213) (lf 7674638258362913259556) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476885643) (lf 954868685058244672) (lf 11476885643) (lf 11476885643)) (node (lf 16711622809) (lf 112161729380398) (lf 16711622809) (lf 16711622809)) (node (lf 761883) (lf 7010429355525432049672) (lf 761883) (lf 761883)) (node (lf 1153060609606975724) (lf 1153052357631524902) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268893319) (lf 105564660170816) (lf 10268893319) (lf 10268893319)) (node (lf 117111478853765) (lf 7600923349557583544374) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1062924286098374664) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 8707800048277673082928) (lf 3309861) (lf 3309861))) (node (node (lf 2617548809) (lf 94568200781848) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 9298167931624653324364) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 936856480001851404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309933) (lf 140751447654460) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2483200005) (lf 107212585173016) (lf 2483200005) (lf 2483200005)) (node (lf 134152768077988) (lf 109955994992670) (lf 134152768077988) (lf 134152768077988)) (node (lf 9002984002601856041108) (lf 1071972722139840568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 8560145024297365651492) (lf 8121147447) (lf 8121147447))) (node (node (lf 9961593105864873598982) (lf 112163273179212) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362592303) (lf 105564659908672) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 6494001586253917896712) (lf 6510321749) (lf 6510321749)) (node (lf 137455464202430) (lf 1071950177185005610) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 12416393353) (lf 9664593966) (lf 12416393353) (lf 12416393353)) (node (lf 8486430125394151096454) (lf 9298167919530025418806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 9002947931467330224136) (lf 15906676933) (lf 15906676933)) (node (lf 3244349) (lf 7674701316454277955634) (lf 3244349) (lf 3244349))) (node (node (lf 7046832137) (lf 954857689203769368) (lf 7046832137) (lf 7046832137)) (node (lf 1062963875027697860) (lf 950350789967396872) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1135037413930598604) (lf 8707610878401625505806) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3424633) (lf 8781587032269226901566) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208302727) (lf 123158389325854) (lf 11208302727) (lf 11208302727)) (node (lf 101717107859607) (lf 1008911876090232862) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 1062957271447396420) (lf 1777815) (lf 1777815)) (node (lf 13872496542763149099064) (lf 792724797909237798) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14027202705) (lf 136352529055856) (lf 14027202705) (lf 14027202705)) (node (lf 11806208975238779568176) (lf 1135043457082949752) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 9002776794681489833992) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 801737494722134064) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572064459407374) (lf 1008911879311720512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595147913) (lf 8265069192104676802624) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 855775192826560524) (lf 15503777959) (lf 15503777959)) (node (lf 3408201) (lf 8707718987882426777656) (lf 3408201) (lf 3408201))) (node (node (lf 129754184655018) (lf 819738702581776408) (lf 129754184655018) (lf 129754184655018)) (node (lf 936862535504150670) (lf 14160461836) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856946257) (lf 8781587005880947834894) (lf 62129856946257) (lf 62129856946257)) (node (lf 107215269134371) (lf 8781713142954398154832) (lf 107215269134371) (lf 107215269134371)))) (node (node (node (lf 110510650499205) (lf 116561319460910) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737953558553) (lf 1008919572671741982) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901705) (lf 855758700151930888) (lf 8120901705) (lf 8120901705)) (node (lf 9445854496202495295672) (lf 936839987327369254) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1220755) (lf 1116976280136253464) (lf 1220755) (lf 1220755)) (node (lf 1597507) (lf 927853678659469358) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 7674647250169005228040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 1044931877553012784) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 1135019265948090444) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 927851481917931592) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 855785088431357964) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 1153052358839484472) (lf 3359067) (lf 3359067))) (node (node (lf 61026049810447) (lf 9150485864056349065240) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085573325) (lf 116009617293350) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679219) (lf 6789149506826970382372) (lf 7852679219) (lf 7852679219)) (lf 109964250185800)))) (node (node (node (node (lf 1204363) (lf 107212584501272) (lf 1204363) (lf 1204363)) (node (lf 1089971177395601554) (lf 11543101470) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 1044951123838697520) (lf 1990867) (lf 1990867)) (node (lf 139104933028053) (lf 1153018272636338212) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1207006482449645572) (lf 105564055928896) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8254906429) (lf 136350985551918) (lf 8254906429) (lf 8254906429)) (node (lf 104576584825608356753915930) (lf 6125057697579801018376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153060609204256988) (lf 7674638261661448142890) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 819738705199775878) (lf 116559776448596) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7822338331541218279556) (lf 9150449851752004452406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 7231979435594699227144) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 8707908134668730171440) (lf 3195179) (lf 3195179))) (node (node (lf 7046832167) (lf 900803493189894168) (lf 7046832167) (lf 7046832167)) (node (lf 59929625468941) (lf 9150593980134220103758) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 140751447654412) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375473) (lf 140753058463804) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074084997) (lf 11544059934) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 136347495284766) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 116012436029500) (lf 974937) (lf 974937)) (node (lf 16712130743) (lf 8781587017975575740452) (lf 16712130743) (lf 16712130743))) (node (node (lf 113259362508938) (lf 1117005970372755534) (lf 113259362508938) (lf 113259362508938)) (node (lf 35738356146207) (lf 954875282731991116) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 7010510420318724866056) (lf 8389369941) (lf 8389369941)) (node (lf 17249018081) (lf 8560145027595900534826) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595987) (lf 900819990696493110) (lf 2080595987) (lf 2080595987)) (node (lf 44535120437257) (lf 7600959383852160712768) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1153049057083326472) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 1153025970157371442) (lf 3375425) (lf 3375425))) (node (node (lf 129204227498123) (lf 1135001674298916888) (lf 129204227498123) (lf 129204227498123)) (node (lf 1695823) (lf 828737103797354504) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 792711603769704462) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3539321) (lf 1153051259730493502) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355835527) (lf 138551552344094) (lf 13355835527) (lf 13355835527)) (node (lf 135802505322675) (lf 918844280247222302) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 1062977069569114216) (lf 2023623) (lf 2023623)) (node (lf 141303956283609) (lf 8560081975002093977638) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10134659219) (lf 1135043458626453624) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047669808) (lf 100063074762798) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 792708305234821128) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 8781451916583824146480) (lf 3227913) (lf 3227913))) (node (node (lf 1581201) (lf 918844284810657864) (lf 1581201) (lf 1581201)) (node (lf 119310502109321) (lf 954868681635692608) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 1044928579017981964) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 8560172056890246201400) (lf 3391821) (lf 3391821))) (node (node (lf 26941189349391) (lf 7527136356769936703512) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 17181597708) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 6494019607249497178132) (lf 62129856716849) (lf 62129856716849)) (node (lf 107212585435160) (lf 8781713156148537688168) (lf 107212585435160) (lf 107212585435160)))) (node (node (node (lf 7379382255801213173892) (lf 138551552344110) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 66524279136281) (lf 116555749425182) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368585) (lf 1062924286097981448) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 7674701309857208188966) (lf 2056435) (lf 2056435))) (node (node (lf 10268876933) (lf 100065222246430) (lf 10268876933) (lf 10268876933)) (node (lf 1614019) (lf 1135019264605519918) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 7010591485112017682440) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 7231979457584931782704) (lf 3473689) (lf 3473689))) (node (node (lf 1026915284114751620) (lf 1117005966950203470) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 9298113886230101524552) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 1071957873766367244) (lf 7449960491) (lf 7449960491)) (node (lf 3408225) (lf 1044939574134423612) (lf 3408225) (lf 3408225))) (node (node (lf 1450033) (lf 9150503878454858579992) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 950357389318963242) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 8560036937906308562980) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 113259361976387))))) (node (node (node (node (node (lf 155659) (lf 123158389719136) (lf 155659) (lf 155659)) (node (lf 1369155863667154990) (lf 9150512885654113337368) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1008921229322191048) (lf 1044951123436044330) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13724936103172250681444) (lf 765702100633337892) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1138699) (lf 1008913531129298998) (lf 1138699) (lf 1138699)) (node (lf 12953526455) (lf 1135030259721961502) (lf 12953526455) (lf 12953526455)) (node (lf 15101272217) (lf 6789041405042750504968) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347516) (lf 8560226090190170095654) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14295408773) (lf 116557896908830) (lf 14295408773) (lf 14295408773)) (node (lf 97926090784102505085681668) (lf 123152819290158) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 8781478916191355863048) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 1153025970023153712) (lf 3440927) (lf 3440927))) (node (node (lf 100066766635142) (lf 1135023663994601556) (lf 100066766635142) (lf 100066766635142)) (node (lf 8634004080183119200394) (lf 9298276015816687157320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 129749620326412) (lf 15906726091) (lf 15906726091)) (node (lf 3539297) (lf 1062957271447273532) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 900827138058944536) (lf 1089541) (lf 1089541)) (node (lf 16443138213) (lf 116559775957022) (lf 16443138213) (lf 16443138213)) (node (lf 102762089264516544363790356) (lf 950367285460631602) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549861) (lf 7674674287159932289060) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 954873085252239432) (lf 1171471) (lf 1171471)) (node (lf 11585104751533025017882) (lf 1116992774689718326) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1728715) (lf 7010501413119470108680) (lf 1728715) (lf 1728715)) (node (lf 17248936127) (lf 8707664936990316838954) (lf 17248936127) (lf 17248936127))) (node (node (lf 10330573028832560988180) (lf 100065222246446) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 5302198343) (lf 9298077847537477845046) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 1153025967338799112) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 1153051258790969392) (lf 3211569) (lf 3211569))) (node (node (lf 3288637449) (lf 83570400149528) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323595) (lf 1135023662652325972) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 140753326931980) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178869) (lf 140753863868476) (lf 3178869) (lf 3178869)))) (node (node (node (lf 882795696851320965) (lf 107214597963806) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 105015777091763) (lf 100063074762782) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 17181597756) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 8781713118765142343716) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059465) (lf 1135023667417153620) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953575607) (lf 1117009267364134996) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 6494019600652427411464) (lf 1843421) (lf 1843421)) (node (lf 3162371) (lf 8560226092389193351210) (lf 3162371) (lf 3162371))) (node (node (lf 1269909) (lf 100065222721590) (lf 1269909) (lf 1269909)) (node (lf 99135754527523827993837576) (lf 9298059838636526469184) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 792711602964119564) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 936849882932019256) (lf 3522881) (lf 3522881))) (node (node (lf 128654337392778) (lf 1008889885857529880) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929465358) (lf 950373879711924232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 1153018271159943182) (lf 62129856700463) (lf 62129856700463)) (node (lf 3416479) (lf 1153049061109858372) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1677795335) (lf 136350985551907) (lf 1677795335) (lf 1677795335)) (node (lf 9076653869361651925158) (lf 1117002666804314142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 140753327775852) (lf 6510288981) (lf 6510288981)) (node (lf 141303956185273) (lf 8560090982201348735014) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 864774701003046936) (lf 1220629) (lf 1220629)) (node (lf 141300197744817) (lf 954868679756480558) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821465) (lf 8707655911099364409352) (lf 17248821465) (lf 17248821465)) (node (lf 3326221) (lf 7674674293757002055728) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 1117002668415320136) (lf 319523) (lf 319523)) (node (lf 8560262142083443769540) (lf 9298167925027583557696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 936845484885409804) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539279) (lf 8707800052675719594040) (lf 3539279) (lf 3539279))) (node (node (lf 61027123601455) (lf 9150449835259330035736) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434569) (lf 950352990869733412) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 1044916484390223892) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 13087408174) (lf 1153055660864077932) (lf 13087408174) (lf 13087408174))))) (node (node (node (node (lf 1204357) (lf 136350381768824) (lf 1204357) (lf 1204357)) (node (lf 105564995944592) (lf 9150539907251877609496) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 828759094029910064) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104933028083) (lf 792723698397610020) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033287691) (lf 900827140743299136) (lf 5033287691) (lf 5033287691)) (node (lf 136901614297241) (lf 100067101294638) (lf 136901614297241) (lf 136901614297241)) (node (lf 9150593986187708924056) (lf 6272559592575707807752) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 141304224768237) (lf 1153049059096592422) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2080563219) (lf 138548129792030) (lf 2080563219) (lf 2080563219)) (node (lf 117111747322053) (lf 138546787516462) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 882780298319200264) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 8781532981377116962864) (lf 3178789) (lf 3178789))) (node (node (lf 1035927981061849222) (lf 136349106503792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 9298113888429124780108) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 936853181466918924) (lf 16040943787) (lf 16040943787)) (node (lf 3178861) (lf 1044949469739221052) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1409392645) (lf 954852741401444376) (lf 1409392645) (lf 1409392645)) (node (lf 16443187349) (lf 138550008840222) (lf 16443187349) (lf 16443187349)) (node (lf 9003002018649834406084) (lf 950367285863284792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 1044925280483246116) (lf 2023543) (lf 2023543))) (node (node (lf 9961448981879698046982) (lf 1135017070347386952) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 173731159212093) (lf 927847087897952320) (lf 173731159212093) (lf 173731159212093)) (node (lf 1663131) (lf 8781388844198808289288) (lf 1663131) (lf 1663131)) (node (lf 140754267586750) (lf 936842186350624810) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 10268893321) (lf 113259361976366) (lf 10268893321) (lf 10268893321)) (node (lf 15503843527) (lf 9298113876334496874550) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 8560226073697495678984) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 1044932977064640562) (lf 3424567) (lf 3424567))) (node (node (lf 7046733833) (lf 819749700382408728) (lf 7046733833) (lf 7046733833)) (node (lf 130306960629957) (lf 9298276029010826690656) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 8781388847497343172622) (lf 139104127590573) (lf 139104127590573)) (node (lf 3252619) (lf 1153029269497610302) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617368583) (lf 113262784528414) (lf 2617368583) (lf 2617368583)) (node (lf 105015777091751) (lf 918839882200645662) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 140751649882174) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164280) (lf 8560054953404329705510) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879456905) (lf 1135030259721961507) (lf 11879456905) (lf 11879456905)) (node (lf 35738356260913) (lf 1135030262943416416) (lf 35738356260913) (lf 35738356260913)) (node (lf 16980353229) (lf 7231889363602151653384) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 1153049059365027882) (lf 3252619) (lf 3252619))) (node (node (lf 10551960982613777399830) (lf 918839886764146752) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 110514274869385) (lf 9150503900445091135552) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 792723697592205324) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 7231979461982978293816) (lf 3260741) (lf 3260741))) (node (node (lf 130304007577765) (lf 7084369463003828371480) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 116010288283660) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 1153025967741452302) (lf 16040911055) (lf 16040911055)) (node (lf 3539325) (lf 8707908152260916215888) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205143286557491204) (lf 107215269134382) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653868811560468630) (lf 112157702848542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 792708304429219848) (lf 6510288969) (lf 6510288969)) (node (lf 9445854497302812229816) (lf 8560118003799113007142) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10182981044251920580612) (lf 954846693550620696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 17248559289) (lf 1135012667535654958) (lf 17248559289) (lf 17248559289)) (node (lf 827427) (lf 6789203534629336137736) (lf 827427) (lf 827427)) (node (lf 3326223) (lf 855780690384879664) (lf 3326223) (lf 3326223))) (node (node (lf 1368227) (lf 1008918476381487180) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769480) (lf 918844282663174216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425608) (lf 1098975073886666764) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490133) (lf 8781695115361749106744) (lf 3490133) (lf 3490133))) (node (node (lf 61026049810471) (lf 7822320290746845429784) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 950356289538883622) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 1153049057888632852) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 105562780491840)))) (node (node (node (node (lf 1204359) (lf 138548129792067) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 9298167903037351002136) (lf 12282388627) (lf 12282388627)) (node (lf 679955) (lf 950367285326413872) (lf 679955) (lf 679955)) (node (lf 16980549875) (lf 8560081973902582349860) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624500363) (lf 954870336271843392) (lf 13624500363) (lf 13624500363)) (node (lf 1116998273120780440) (lf 116559775957038) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1007691) (lf 7231790284410349322248) (lf 1007691) (lf 1007691)) (node (lf 1153060609606975708) (lf 6789194546121779052586) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282175639) (lf 109962706681928) (lf 12282175639) (lf 12282175639)) (node (lf 125908377247941) (lf 7822284278442500816950) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 1071931485487333384) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 8781587024572645507120) (lf 3326245) (lf 3326245))) (node (node (lf 7046750245) (lf 83565970964504) (lf 7046750245) (lf 7046750245)) (node (lf 59928820162573) (lf 1117004865827897420) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1044942872669356044) (lf 1941613) (lf 1941613)) (node (lf 3342701) (lf 1062977062656868412) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4630683653) (lf 1116999920173121560) (lf 4630683653) (lf 4630683653)) (node (lf 134152768077972) (lf 112155286683678) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002017000365523092) (lf 1098994319904112696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130803) (lf 1153025969217847332) (lf 16712130803) (lf 16712130803))) (node (node (lf 113809185431691) (lf 1117004870861127756) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362592287) (lf 1116998272247857216) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 6567788562548890320904) (lf 6510321741) (lf 6510321741)) (node (lf 17249050873) (lf 140748897353770) (lf 17249050873) (lf 17249050873))) (node (node (lf 14563877001) (lf 136349106503726) (lf 14563877001) (lf 14563877001)) (node (lf 1646665) (lf 1135007169977909302) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1153035862943596552) (lf 15906676901) (lf 15906676901)) (node (lf 3277117) (lf 8560145031993947045938) (lf 3277117) (lf 3277117))) (node (node (lf 7046897673) (lf 1008900884732313624) (lf 7046897673) (lf 7046897673)) (node (lf 1062970472298815690) (lf 950352988990685192) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135037413930598572) (lf 6494019603950962294798) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3449251) (lf 1153035866567475262) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 13087146014) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669479) (lf 105560632983582) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 1062965523690389572) (lf 1728711) (lf 1728711)) (node (lf 141303956300009) (lf 7010555472807673069606) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 936845489248256136) (lf 138546787516451) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11806208975238779568176) (lf 864791188308672558) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778319) (lf 1153014972222357512) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 7010564485504485965872) (lf 3350935) (lf 3350935))) (node (node (lf 1253521) (lf 105562780860480) (lf 1253521) (lf 1253521)) (node (lf 128107132035269) (lf 927847083871420480) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 140748628738060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424585) (lf 8781505964177399201848) (lf 3424585) (lf 3424585))) (node (node (lf 129753983303844) (lf 9150404799263056248856) (lf 129753983303844) (lf 129753983303844)) (node (lf 1071971074416656526) (lf 116011630624780) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856946225) (lf 1153035863346249742) (lf 62129856946225) (lf 62129856946225)) (node (lf 83572547674136) (lf 1153051260938453072) (lf 83572547674136) (lf 83572547674136)))) (node (node (node (lf 110511187370117) (lf 123158389325870) (lf 110511187370117) (lf 110511187370117)) (node (lf 66524816023607) (lf 1117005965339246622) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973286937) (lf 882780298318807048) (lf 5973286937) (lf 5973286937)) (node (lf 1024123) (lf 1044926379994873894) (lf 1024123) (lf 1024123))) (node (node (lf 14295408787) (lf 1134990678645768216) (lf 14295408787) (lf 14295408787)) (node (lf 565315) (lf 954875276826345518) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 8560090965708674318344) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 1062946276330930224) (lf 3293461) (lf 3293461))) (node (node (lf 1315106069256880132) (lf 954876380364570702) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5167996939) (lf 9150512912042392404040) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 882806686598234124) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 1153055657374416952) (lf 3391835) (lf 3391835))) (node (node (lf 34637770711055) (lf 9298059816646293913624) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 1062965521677123622) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577896691) (lf 747687702123823140) (lf 16577896691) (lf 16577896691)) (lf 112161125957708)))) (node (node (node (node (lf 1335435) (lf 107212584632344) (lf 1335435) (lf 1335435)) (node (lf 12416606373) (lf 100067101294622) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 1062965522348212272) (lf 1728659) (lf 1728659)) (node (lf 16980582645) (lf 801730897652367396) (lf 16980582645) (lf 16980582645))) (node (node (lf 1207006482449645572) (lf 107215269527616) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4094058539) (lf 138550008840238) (lf 4094058539) (lf 4094058539)) (node (lf 1810643) (lf 6272631650169745866760) (lf 1810643) (lf 1810643)) (node (lf 17249034487) (lf 8560081977201117233194) (lf 17249034487) (lf 17249034487))) (node (node (lf 1253401) (lf 123156846215264) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 9298023804341949300790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 7674701293364533772296) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 8781695110963702595632) (lf 3244331) (lf 3244331))) (node (node (lf 3825524745) (lf 918817891967811608) (lf 3825524745) (lf 3825524745)) (node (lf 100344827939109294114947140) (lf 9298167932724164952142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788193594314408036) (lf 1099005860212703244) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457393) (lf 1071986461069115452) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 13087637534) (lf 13221568645) (lf 13221568645)) (node (lf 31339772796967) (lf 864791188308672542) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 127557509644348) (lf 729111) (lf 729111)) (node (lf 2023667) (lf 1153035864822644772) (lf 2023667) (lf 2023667))) (node (node (lf 113259362508934) (lf 1135020368882270286) (lf 113259362508934) (lf 113259362508934)) (node (lf 4228309039) (lf 112161729675340) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 7674593206973476683784) (lf 8389369933) (lf 8389369933)) (node (lf 17249018049) (lf 8707718980185845383210) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595979) (lf 918834389206007862) (lf 2080595979) (lf 2080595979)) (node (lf 57729259970569) (lf 7822320312737077985344) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 8781713103371979554824) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 1153035865762168882) (lf 3408193) (lf 3408193))) (node (node (lf 94569476931722) (lf 819738698689396760) (lf 94569476931722) (lf 94569476931722)) (node (lf 61028331806735) (lf 950360685572194312) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413527748780) (lf 7231916388498450808846) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3187075) (lf 1153055657777070142) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 112161730093132) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418983) (lf 927851479636181022) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630359) (lf 1099005866588143720) (lf 1630359) (lf 1630359)) (node (lf 141303956283577) (lf 8707655927592038826022) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013707411) (lf 83572547633176) (lf 12013707411) (lf 12013707411)) (node (lf 1441187618913452080) (lf 1135007169977434158) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 7010555456314998652936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 1153019372953288752) (lf 3178765) (lf 3178765))) (node (node (lf 1843345) (lf 927851484065415240) (lf 1843345) (lf 1843345)) (node (lf 128106595131529) (lf 9150539929242110165056) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121098345) (lf 828759092217905164) (lf 8121098345) (lf 8121098345)) (node (lf 3490125) (lf 8707746009480191049784) (lf 3490125) (lf 3490125))) (node (node (lf 61026184060971) (lf 7600923333064909127704) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523156041) (lf 950352989393338382) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695761) (lf 8560054943508725055508) (lf 62129722695761) (lf 62129722695761)) (node (lf 10939924510) (lf 1153051262549065832) (lf 10939924510) (lf 10939924510)))) (node (node (node (lf 900799099506311300) (lf 918841538581725238) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362543129) (lf 1117009263874179102) (lf 4362543129) (lf 4362543129)) (node (lf 16711885013) (lf 1071931485486940168) (lf 16711885013) (lf 16711885013)) (node (lf 2056427) (lf 8560145025396877279270) (lf 2056427) (lf 2056427))) (node (node (lf 14295441557) (lf 105562780467230) (lf 14295441557) (lf 14295441557)) (node (lf 1630403) (lf 1008919572671741998) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 7231952413996934955016) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 7674701315354766327856) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 1135020365459718222) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 9150593976835685220424) (lf 15772262603) (lf 15772262603)) (node (lf 8255266859) (lf 140749836845068) (lf 8255266859) (lf 8255266859)) (node (lf 3440993) (lf 1062953972912341052) (lf 3440993) (lf 3440993))) (node (node (lf 4362477615) (lf 9298077831044803428376) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 950360687853895722) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 8707610890496253411364) (lf 2007157) (lf 2007157)) (lf 113262785069134))))))
set_option maxRecDepth 524288 in
private def p31000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81c69a8d310d062af40bd851f09e20e24191905b084211f4367822519ea17d4393860a8d9f2f1c82344f18306338c68882d3040e34d46988683157a05ec28f82af0e6a1cdc36786d10f521e4c2d185a509e2417a644c67d0bf91d360c18ce31a220b4c1038d351a621a0c55e817b0a3e31e469482f700660e6c6448c99044a33d42fa874d06120cdc83086d10f2616942f08fe91a5e15142b650619a520bdc63c80331a620e6c1038d350a3e060c6718d1105a61a0c55e817b191232641128cf50bea1d3418483370f56181c324864b1a5e15bc2a58199197d1d361038d351a2234c4341851f0306338c3a6874f0d9e1b443c887ab0b4a417e30385e11fd21924697903f8a8a15aa81bc74f0f321eaa644c39b00660bdc341851f08460abc186903b0e692af61038d35152a0b9c69480411932108c55e47278f521b3c39a82ae85cf060c671816d02fa14c40d98d2e81df036c2fa816b0e961d3c36486d10e521bd43d582150c1209f407742079a22417c0c1853b05ce40fc0e6903719c605b41038093038e14048198cbf045a0664680420798f2060c6718c89011208c41168c991a0200bc169809b040e1b843e08726a0bf0b9c0c18ce302da418465f905f0316005402d8ffb191207a469950618306338c0b681e303c234cc64480931ff5417e0c18ce302da14042a881c71a66024c0f48c88a0ab061c0c480150a02071a821c1890a9634ba81fc2e70a7605b40be800d0e310b9e1738d10a03733440c18ce32036077481f805b191140fe668818319c605b480d81df0316154469947978dbe026a36bc6d70f2d40de6988ce30bc23fa46978d3710bf151432d856a8f1b13d436b878c8a2b16d41ddc5850b0e12ca0dfc513004a061428980250c8e046c1364183a08605b40c1871d19a206fc68f83bb02fa002c0c3825919ea0a7c68843bb8776326429d8d352086060c54a853106d640fc81b8d011a5e192c28a84f70e3a334482f8d29006e0bdc0b681890316012402d8c89011a415468f825919ea036c2fa80090c12217c363471d82da1c7282fd04302da05a4668871d8e3a05f427c81c08e3b002c006818b0a02070a0dfd04302da415466881c1037e13e438e50558536344242fc7bf0f4d16fe2a5856a83073444821818319a21c6482185bf1a6a14ec0b6871d801a05f238cc16d037d060e0c186cb8536347a0c1c5bf1a6a34440c182e799a2089c82041838b7e34d40c1853b197e410c0b6817d1a6205b40068045038631e469483b50b1e0e6c42f8d32830732fc2df8d351a6e14ec0b39043206e340417386910b6e15d42c185891a6633442a181ef20aa3224046804f03761c743658719030608fc1138cf4a0bb416436f505b85fa011429e831ea0af1a9c699503f8842108c69486f785fa011429e83208b7f32fc82190371a0216fc0d08d2e8dab1b5437b45bf877632648218a951a52108c292905719ea17fc0b6853102fa003463c8abd038a416c6688681011616fc1c4903e957b31e46948bc71a620ed41cd8abd099a10da82dd043152a34a41dd8c99084614c482b8cf502da05f463c800d0a4a059c0e28cd1011640fc1c485b90a0215d42c1856b1a6619240f7860d03761e9c82cc7bf0e3507162c481c4a0af059c1dd8c99208640dc68080db0bea08fc10a87290d921d2c3d38a951a520bdc29280370846182418586490c960cdc2b88d2ea0ab03241075053847a06221ddc3bb19a20104821816d02fa410c81b8d0102da13dc27c85311a5e068465f818b002a070a1ddd0451a210ed61dd84a10769412e807814aa087410c694853d039e34c46888c79039233440bc9045053e33d41138d350a3e34d43418c99005e022c2bd8bc7209641462d1904f814641363ca86e58ef21b92825c2fd07120c7c191904988fa411e2668432a08b0894820504398f20724668808b039e34c46888521073640fc820c29f19e940be817871aa07f00cc17b8225044e326469a842301460c3481ec6e320771ebc3a6502f8d9240ba81bc16d206e003410f8cf51a220a7c0df8cd0a073022c051503782da05f410f84f919ea344414f81c119a12a560b680450a7a05f242fca9510be07bc0fc8cd11912024c0df50358f5e1c42819c05b031540c6291803502ed40be36f80a2a053163c0e145bb8b7613e42df47718fa21c0a05fc44d0e0e1edc3b840bd817a005405f43dfa05e40a41f683df12f540be814896507c6257a816c27b050a273a815cfe10c963dd2814c96b12e20f9c4ae502782f2040411d50258bf214b43165023812616240e3502185ba407e3da87b70e8115ce2b98a670abe299280ec7a10eb1406e65f8ce303b633422b9c5610ac62a222b8c57309ee15c280cc19d032232aa80bc3f506fa0f521a6c35b069a118a80ac58f0ba10dc610e8509038d0dae1b8845106d5404e17e842d0a720c8a2c5c58d0b1612ca808c48b0271403e0a18145004940363be900b8f8e1da2804c7c70ef91d961c283da8d3f118c34f84b28db31b643b2500786520df41f983d4a00b0ca41ec500386520fe41ea500187fe130c2754fff8bde16827feccb519b606846724ffb8b1e071a7fcc7030fa21be27fbc5410afa172a7fac52d0ad116b62d385ad0a253fce2d485af0a253fc623c827d0ca13fbe15d8fea9fdb135423384b509c13fae088814e9fd334cc69885d719c5) (ReplayFast.packedGroup 6 0x41f6268814aa0f710642195079861e10ba83bc4d107ee0df41d95075822232fa839c4b909aa1cf43bd87c305b6138c2f1868aa0e30dcc1dc506f883210ba836c7850f0541ae2698692a0d303ec2195067851619ba832cff9024d02160858cbe8107020c0058084a0c71514830c52b0ad9417e21f84e0a0af184c3108512a0a7080c16e50458cee0ab4344504389a61a62820c7d10ef5406e381814ea0271e0c804c7850e893fa623984e09a6b1f4439e82d89a670ca41b74cf58f8e1f1265fc4d9056e05040a747698efa3fb23aac7690f8e1d523b5c7b70ed53266208846708522f1e8068fec95a715143564abd8d12138446cd0090f89235e307861b0a251f063c187850f751eb616c87ab8e061f4439e47a988fa1334218479389920c3c2184751850611e40944737870a400a2a9c5550aa6118a39ac6450d5d06360b7855503191c463dd86cb8f0a1bfa2f9c52b0ad5003e296856a800f001c68080ef1952003c0d28ce2812b0254259400f801e001c68080ef1952064c0d68cbf0be634ba29fc53f0e21182e2448462801f347c00780071a023444166860b15220b0c510469d8b120702305c2f11a6d16fe29585be8be705cc12c854b031110ae2be81f5011a06ea0bbc54b2065003e0038d0101de32a468887a9197e003c66881ad1a5e152c0bb86ca86e3016423143238f321cda12fc6790d2d06f604681ed037505de0b982590311036612c871a801f001c0b980ef195205940e58d111a6231e4291803102ee1c4438987af0f321e4437a83711932097c0de821d003a003c01180d90476071c7fd80f109f215d469984210646168c2d086810ba618b469b865b1a5d0c8e1c4839b0f25097e0778ca902ca148c01881770e261e643d587110f5e1b8c0b984fb0a12143c2f985f9038e34d400680870d06182c34e80a2837b31e40778ca902ca072c69885230062001c68081770e221ebc371817304be00340108087037a028c11d8389073634a429c8323063e144c215832b06de152c3a8425f82e6071c7fd85910e6a1ea465f825f0d691ea60038d0101de064c654473581de32a40038d0104b21d421b8c0071a0203bc65481cb1a6231e468880df045234d439a8d1f06e21d460c98cbe86e305cc12c821d06e2140c00a818e8e6b1a0c0778ca902ca148c01880071a0205dc38887af0e6a0b34157474d8126070a394c4d30d2d181e82c870e849b1de43a8424b82ca05da070c197197d001e00380ef195205941118d350a4e088464c803502ee1c543bc87510e261e6437a87110f5e1b8c3c88d1102e62f1c63c8729197e065c697824b043a003c01180d901c203c421084231a5209342978321069a151c289424d89f2181c1c48322849703bc65482231a6a149c1108c99006a2f1c145824b049a15c419b834d0e991ca60b98249043a005c0c3469585c20842303c57501de32a429380a3011633442c48694800f1ca41108c991a22088c69a86070c9208640778ca902ca149c01a81770e221ebc38987991a6e0bb414b811f0dea1b8c0038c788f4f0cb4012400781da001c04d46078be6142427d80ef19520594293803502ee1c4c3cc87ab0e221ebc37186070d021a0c69885b50b6e0e240e58c79207233423a6cd290e570bdc211830a8e53338c0778ca9032232fc12481730352410a38dc1730a0214240c7801704391c660b98015003a063c281821c8e03022404d46e188fa118a36dc52d0ad91b5601886d182ca14740bb418d80c2063233ac043202519b633684530ce91b1e3e086e08d2b34c434185a28b3f1b1c004453f8f5e1cd2278c59109650ebe3d487af0f210c3617b852508460c320c1c3af075212ca077c1831a2200340778d0102f2087c67a829f0e323342103c1290db61c020c1cd37040e34d40778d01030617d4278418381de34040c184f1843e33d20c1c6950a7e081c69a8d111a621a0c28f818319c605ac14c8d1f09e214c429e8d2f1a52178417b859f20ad13c668884f11932036c1038d350d2a34c4341851f18f200bc3648421084634a417e8323099e1a6c25683b68d93182c07886d50f591a560778d011a2205b429b817d039a087c8208cd08b4b1cac3d7871e8a7f13c464c80ef1a0234441038d350306338c698851f0d0614fc69785e111b22b4c46b88db043e05ec0ce8cf5197e17d406d859f1a661a5439486c90f1e1e9c2d2860b0d3b0e2455e46958aa205b434a459f8aee15042cf453f840e34d46888d310d06147c0778d01030614c4333856b043e14fc2a28cf51a663fa40b585f50aee23642cfc59f09ea1e3c3df87888d2b414c10a44f181de08ac68044ef8d2a128c34e40ef9a22081c69a8c7909e203bc27684ef0a4a34a454a81cd19a2406c04581bb0e361b2436f86d1208a3262368cc7901160b9e017809a81df2f1c0c18ce3040e34d41738041193201146948423036634bc68882f7004e004c69b84f10a6e05b40cc8cbf20be152c2b6856b066e1924185874f01de1b4467a87ab04b2182468f85f30536144c2c48cd085cf344427882e7039a3344822874ca0bf152c0c6856b00be0184332865708c51d3663c84f105ce0734668808b02d2406c6888c99005e0a6c3a681bb0f2f1c6c3648796957b10842118793864634a23a6cd1f1a6e15f482b472785fa0c8a367c06108c513c63a6804505fa060c6718d1105a6)) (q (ReplayFast.packedGroup 6 0x10d620c8434870f0c041c3431d85fa0c7218fc2fd063d0cd617f8334838f05c40e341c182e207020e1c17103852a460778ca8843b05cc10e4a218cf243524d8c2c721911e0e31f8c8882ef05bc0bb471d83921c723acc4832001048e091815f12291c0e01f83b28247048c4d88ab30eb23fb43bd87d114421c0c0a0910f05862a423accab1086711fc2668419020a10ca37ec32b08c51bee1f7859d1fad10ce3118432840f11cc1038fec89c30df41db4207840e1e1a26ec10b2109097e269861f0cf21adc34b4123956626c455b812304be2ae425c86fd09720a1423984d509c213743028ab10832445a270c4b9050a11cc26a847d1562181426ecab50abe42a212fc297156e2acc4d884d304be2aac2b1842f096a12dc5588aad083204143148437152a08e412386790d360eac55a857107e2288454882c31f61097e4d88ab309ba430c5588fed0efe1edc37d87830f0a1e8c3dd877b0fa21c0c2698297156e0a1423984d5156a157c33c864504bd1376559847d1562114c4d884d3156e0a1423984d51fda1dec3c1877f0fa21e143db87030f761e8c37d8ab50abe19e412fc6530caa112c2ff81270d36039c2cb8a21029604ec887814d05621d62091cab30246097c4d88aab00da2adc2b18285156a15c41f88d031eca0344041425f956e097c4d88285156a082c86c8eec84bf11f45588ab30d8a134c22989b1156e0a142398fed0ef61e0c3bf87d10f0a1edc38187bb0df619e455a855f0caa194c2ff844b024e039c211869b047614dc54a8f5d144215ac0a08545221e0ac435a412393622acc12f86c515a626c455981230cf22adc55a855f096a134c142847309aa13843c1877f0f0a1edc3dd86fb0caa194c2ff844b024e04a4073842300ca1a6c11d89150a6e2a547ae856b0a020cac2dc840106d1097e55b828508e6135412f8ab9097230e455a855f1ee2447488b8f770caa14b43da856b0f6e14042a2877f0b6e3dd426e85d51ee5447655b8ab50abe3dc455c8ab10c0a3ddc88dc52d0c5a4466281856aa22f13342ff81050865097e55b825f15a7430c55843478c862b4a12fc4d3050a11cc55a855f1fda1e0c3c287bb0caa17fc12f412393622adc5598aab0ac60d1c55884cd024544562b18122a187133420c8105218542a68548654868f2aac55b89b1068e3fb27f4c32908c50d561aa8462955f108c6104759814e1ad455787588f431f343afc7850ebd1dbe3b787cc8eb317042f347558a6215b237fc75506851bf6555842f89aa3fa41a3c7830efe1e143db87bb0df64402091c41900da11e414281230896111c09486fd0dfe1e843c287590f760d1c32a83030bfe10ba880c479050a01b42b19100a22713542704123883211e414285632226194c22487b90f761e843c287590dfe0d1c091830301ce10c2889c479050a01b42b181290e22194a1d8c4c307ea0ec2888c66b0d2615642cb85eaa21f1364085814ea21b407c16b510b87e217ba884c0e720f543ce21f90f2a20f12c434d47578f6e1d5a882d0930245440e23b8128a20343c409450ff8f82194a833c63d0c3e419a87ec63d051e19ca87dc5e7078641c62cb9070a1f3191416450f784f643d631a86528f8b12043e244278822109a854d0a90f6942fe26c90bea1e7136416e873d0e821f443db87030f6a053c878c44b0ca543be2c19074a1db0a0416e50eb864e0d22834c47f20d143a6139820505b9439e0b68234a1cb1adc871c6390cdd43861828342955f0fbc1f883e9155a2aac8038aae8da700243bc86d2a12b136484a47c58c521f12814c1712051437e2958512a1bb042c09350db857a2a3a86cc20115213fae26c82c51fd51dbe3c2876e998734ec657819719851d863e88760838b01b4693412b82e20712091c12b087e048a834c41920d141e620c90788f2710643c950d78f0e1d1c16f479f8f421e7a86ac6b7212f18e435750698c3a425a7feccdf1cae06547084a9b840a07fc54d47c58832132c83447499cba06dc7fe47258e921c923d6c4d90f59099e13387c4a1a70adc08582d90f5632fa868ccf50e7d422e083908aa19f132c34d50cd86fa12ca865c303064e15741a150af8832133485742678f8e1eca132c26508c2099a864c645218f1aec85350c58822181421450c38c5210ca860c2ad05b142fe0a787ab05b942f61e780bca177402c3d94abd89aa11c425c8abca093106482447338f8e1cca85cc411060a1092396c7d10e5941d631f86430a2534d615d8d3520e942de1098242a16b404c16e50b389a6097a823c419208d42c620c90af81f6120421950ad8bfe1942854c7b7215142ae24184eaa1531dfc2704d358e060ab469a47478e921d1a804c783055a40223b1c7a10ec5429e33c86aea14b18a42658696a14715742ce8f96a14311d484fc55d0ca5427623783f109b9426e2a5856ca13311240925097899610ca82fc73d0e8a1f443c287030f06417c0a750959fd2042c3c3814f0e1b1d24386472f8f6e1cba849c77f21231edc37d508f8b3a3f9a846c63b0c6e144a845c0f700491eb63d6814ea013402416c50898e7a1d143e887850e061e0c0a7849509c1421e08682c12109406e26a814109be1dec3e8810b0586406a820d0410e05421623984d5028241940a750838cfe19f42894c89883a3222385c70b20120b6a840c1f51df141fe20c84c90865) (ReplayFast.packedGroup 6 0x484e27c85d0a2131334837509f8ee64244884503188e20fc4818909ea4231e7c2f651dfa3be1df2907c4b909bd483637a80f0a41711e4093510988f22ae48848126a15b18d423c914d02821c1c832877301ce42b2904c40d0f26102a903c38500491e4e23e8792a40b19dc344520388e6444a900c45508be0db28ffd1b5191147f619880b907a947ee26791f98b661a628fbc3cf081547d61ba83c6a3a304348e8444d889a194a8f9c59d0cee1a2a8f8c06506d146fe8df8154a0cb04448328c88a3df19fc35a51ed83a22ac40ec51e788e2479a8f5c10b20ca443a8f4c0430e4d479e235847914150d8625d842886a30d841a88462a3cb15242a38462a3c712d421451e1941e11cc5d151df8eba0e8a8e0c52d238147761f983b28a7f14fc15751db821a049a8ecc305084d475e32887c18f82137a8eac4790ee64244329844b024d474e00681c2a3a3042c52447a98802035a081c31502061ea28ddd1bb06cd473e82c81baa39b41048db51cb86ea02b48a051c9a1221dfc7f651c78c0a19428e2ccf50e09470e0498024a10b149484251c18a5613ba3a5c4f50e950aae0dd82aaa37f44fc1e451bd8bfe1dcc55c51bb807e1c9a8dcc3010965415682a87c11fd946de25a84dea36b41047f65191824605848c851b38ce61abc35986212363151484151af851a1abc35991a30ce619fc33e91ad8a8a14b428951999fda464e16081410ef61dc464451918246464c0919191233146760a082c302a146460919191024605747f6877b0ee2048c8ca8141233a443a8d5c9af1fda1dec4ca89ad0ee205047f550efa35219e435d84d30d3214cc86390ef0d6146a635d90b2a34f14cc8d2c5830a25468e35f90e2a343003488e519fa07a0c228cbc285232d46761618910a33713441dc519982ba23828cbc55f0ca946560ae88f8a327057448f471784961d4c38b519182ba24728c7c5cf0b9a144a8c6c535063d1c3635686af0b820ac438683c8866b0cd4231518b860a3f2a8c4c5c70bd9461e3e48684a30b1f0c34251838cee1272386c7670e1a0542226c44d0f75460618183b8a2ff1af4871517d87020ee23dec70d0f7945ee8369112a2f311741b7517786520f4a8bac4c920fe10c42ff8303205945ce3b98757205945c61ed80cb07a545be3e6906d09c545b61ba849c8c6f18dc2fe516b895e0eda8b4c5390641459e25a846707d60c1488b5165817200928b1c4d120ee0df48b0c3210a6a0eda8afc56321ed45768a1869aa2b718e43395159a082137a8abc6b70cf2455631c86aca2a7114422f8138a2a314f4393514f8ec61e0248ac3e11ff5048e09181571229453616081411911452e194840aa293160c2dc50998a8a17423b7c76f0d090d2e1a58349084642628a3c4d3228b04140a55143895a0ee2856d0ad20f5450635786ad056217040a983c7227f1d8c384513d88fa04143c9513b8896194289cc37f0a2544de32082190bf9430e23d90c28f6f11ec3db4711a2561c4487a41198a0618b2072c11901c940a60499028a26b44ac3888ab8a2670c0c1da51098bfe442287ac27d21e944c619483d4a25f11f486151298bfe44a2896c381076544ae086827d02510c7601f831ca2530c0c21247b582361ed2893c4850d8613aa892c5ff0d35448e25a86051fda40368068424a24319e4259511f884e402c3be9112a23b13448255117884e402c3be84de8dff12ec18286ff084d1b6636c87a2a1fb041431650fb88e6139210bc5590ce1039610b80e4a1b314e418f50bba176109286ac37d07a543262e383c8a1530dd41e2509d89be4034214458b8b1617427aecf5d086d422633c86b0a10b1b4c3ad50338d7240ca83cc52f063d40b6816864ca0bf15741a550198ee6406481183030bfe10da82ac605157140ce32290a6a0631f04272502d888e0d0a811c55d0ca9406e3b8877b09c940663ab87730aba0d0c2238652a00319e43564ffb86ea0f0a7f8c043063d3fbe1d384b29eef1c5437280a49ebb416c11d4c998bfe1a123e8c03b007e10c23e3c11b0f7f015c23147b7898213aa3dac11900491ebe26b90fa8f371354844479989aa417a3c5c47320351e2625a8c988d3b05bc34e478582e241523bcc1710d3906f60b381bc8eef0a048164775833640620b2c1652061054626c815089cb1354272421582d608520ddc16903750c2617b830886170bdc185430785ee0c1a1e2c4d7078910a62088428884b104421244e389aa138a0aac4d902a9053626c814c82a713640a943c989ae0f221e1c4d707850f1e26b83c6889b1e1422640098f5e0022379c7af0de51b763d786dc8ee71edc3da46cd8f8e1b323aec7c70eb912763e8849c8e631f44398473b8e761e6a3a9c73b0ea50dee3bc837a8ddb1de437646f58f321bd227ac7bf09e9167e3df859e8dd31efc37444f58f1213d23adc78b09e912763ba849c8d9b1ddc24e444d8ee611321bdc75b06f5002636680089953135484e4c898222053e26c814e89bf135426f4ad388fa132483c4ab98c6a3fc255bc4d91fdd2ad624690fc8f5310643d4430d806e0c32215c16908551d360b8874c956705bc8194ab182e2408a556c55120292aae0b88ffa86370bf418d432185fa0c822fec41d0bf9039620f80e482fb05b40be418f82de063a0c5c16f031506260b78188830f05bc0c34437883210da218c4190861))) (q (q (ReplayFast.packedGroup 6 0x43d623c90f48a7311e4895437b85f60dea216c53908594b3e2a285f2a457130c915512d89a244b28bfc48522fd1a760e5869ca22f119c25a91168d1b11ec3465127898a449a966c70b02a1481e1ec83d70662481a965cca907e21e04964c79f0be11b8620c86e087870f9419383c2a58f1dc426c8677197e0504222849ca58b08ec11985f90c594b0e17e84cd0863041421852c188360bfc246863908c54afe15691f2a2130f6c2034e4385fa0bfc28284fd08fa390a432c47f22112186430859d10c94af626892b0a577466c45952b999ea1a1201ac4cd00690ec617e83010761130623d84c120dd101617e82ff0a0a13f424184051c8715ac1b34e018c0a3f8a661ce431986068c0d78e00a56f100495452b585fa00d2959c6050edd4ac617e830107714abe7e78f130bae3f42956c40107654a9e25886989d1b20dc2ae88269c8734ec74681951c853b0625b8ec09c0f381c464477599ee4a9c3ba8dfd034e3302955c41b05fe4a76322929c806b120401a52a985fa0bfc03c848b06d14a9e67b8ce51c2e065472e52a588fe4a8e2668430a54311fc218529f891a106c17f863d253b045c23151cda39a053a94dc1cb0b71439630f848d052a439294cc28324154a5e05b838507a946ce71085b50b0a1ab23b7c4bd0ede10a2346c4c1086110b621683208d0f121435e8639236645fa249c68709261a3294ac91b015a2442856c2c104fa42b2060c00b001a0302949c5950a251b2606d802b0bea1b22948c05500f54a3e3cd82dca1af435c7f6528d8a960622945c527251300c492c52878a96093c0c452858282443a941c53124fd4a06363809ea4ff00f40be527d8a0216e293dc551031d49e6018808924b34964125527780661c0293ac54b031d181e303824aa4e7152c02a818ea4e315ec0dd47398aa20622157c2af01361b9439c51cf8afa07bc8e7526f80b6061a936c5770b413fde1df8ff6a4d707a44e0526980aa062a933c055030d499602a92638a96062a930c65b0c59497e19b8406a4b3496438a525d81f2058a92dc18b0036144a92cc6e50135495e113826aa4ab0154929c551031507c60f8808d037549462be81baa49f0154012524d8b56144a925c09315554926115814aa48f08c40a551b788ce46da8acc4b722b149162a88ab2a487016c0605241835206bc66d523f80660c2481e809ca47b018402d83d4a47716240e5874ca473022c0ed81ba9c43160c2da412d80a604b4710523788fe132c30e906ea4630d7c297803f0641489629585330cd5488e23783e509bd4886237920ea42311bc27251738876112426f9041029d43be23a855d22e507060ec81c0a18f00fc297835f063d410e2c48537039a16e2104c0d10765004635d86792086134c0ac8010806b03ec2184011806a19e435d8697002243bc863864308ba114c51081610d620bf400983010a16008427e801b0b7248dc2f99211041201ec2e880bb06da103c1ea52118a1600848ebc1c703a1399e33c86bb214939967328e291bfa067c6554e659cca064c0d58cc09ccb340c0ca8e6e806b0044877850b004216cc0e18034996f11c465b84e49c3f1e7c3c04035802243bc86380230c7e26c410e8034996f48443c04035806a1aec7548f3305363cf2008c15d218e190c35d8a2124520042120c17102da0742008c03502e205cc0b680110482387a008ce67002205bc0b98019032e32dc0d6807b05223992733c17102e63cbc79b829b1d49392e29a853909dd33de67b81a9033a06d464e4cf799ee06bc0cb8cb499ef488c6504cb799ee06bc0cb8cb699ef399c0ca8cf69c4300ec0404e058476037c10e42419c420a6c70240358d7619e43588241006a431c32189b1244a06247254ec188e20fbc8eb4e4ba476392a120c0350d7619e43588241244a48c2120c2411d821aec33c86b1006a48948638643144217cc9174ec18d760c8e33c904284831aec33c9043048200d486386bb0cf21ac42c183230342065c1758e249c0f23342ae88a8911304c403d487f828e12ca120d0c7006a1aec17982cb0cf20a4412086b10b062204191c537244205f2120c6990996464201ad0c70c8618fc31786bb0cf228844d884d30d321a5c2d98629246e17cc703817103963fcc1798271006a0c8c120887f1103065c0ce8e1090ff3c040c88e348647220443f84bb1112058444340359362431c31f86430d7619e42698699247228842f980351cfe0a6473b40358cf21aec26986970d32381c0e582f3045e431c321863f136248e491b86810596380c01a871306460abc73d40358a3a092c01a803103523522703c9b1218e18fc32186bb0cf2134c34c9239144217cc34b9237247a381c725ce4d0532392a703d22f1d820a640cb8e06a47b1aec14f82a51f0148ee14f82a51ce548e60b7818f00363fca91bc1cf045a0bca91ac29f1d8148ce919923511560fbc452523587e20fac45a5233919222a41f388ba9113222487f888aa13b119c84e5231854a0a6475b522fa45e0a9414c8eb0a45f3df414f8ebca39b119c8e6522d84f643fa915c3f509d548a68e0856aa44f3cf411f8e848f831f0432952258b1e0702911c1a31be543fe238855f21fe444a910c011002641d290fc3c70922137a90ec6b10d66190c841521b896e137a90cc4b707de137a900c5592401485e020804508614856282850b0ba1) (ReplayFast.packedGroup 6 0x5e0b08016a2a301148a85135868e48a283cc2e30021005e98f815d002e26c48d485ff1eaa2512815c143043938167028234802f005c9984fc9899a052a7b4c5db1ed13ef626681051eb93dd60c3818900be154a7b9c097038d3db619686e0874b1aec34c43a1874212441d24f5595721ef63de914c9da31aec992401782c2005a632d2c90f95005e76880170c0a05744c047bb86ae41e2365c55f0ca61b2c3dd401782c2005a505c46b2189005e768801718ca167407384bf0cee4acc3428a0b0f923d0e3b991969e5714d42c385b49da3041400b4e498b1216d26d2c5010b693196165933a960716240e3401782c2005a1efc05100f509ee0b68238803b0b1c39a401784f61a041658389237a16740ae8f43002e0bbc17182eb265a3f9c7d38f2b1f7e16ec143801d039a0a6c768401d9c92069c7aa88f0802f3d0c16591bd0b3a09ec25f86810712005c00e823b05d23f9c7b98605050a282a174c1cf0b7500760ae82f3047600749968fe6803b1a0432485bb039a14dc2da8e210a0217cc7ba91850c0a192c8158b031e46077c767401784f6057499682cb04f646f42ce815d1e860e241748017047612fc6329191204e05ec39386b11f920e446d240178d024cf42dd8649047608dc81381cd0a6e1c9c2da8e210a02161c2c285f30d6a114c22e8645043a005c00e807b0176452c1ed840f0abe0f7c7638f8f05363ec27a1c2cb237a167413d86810712192489a8f6d05de0b8c7d18f431f793db613d82cb237a3db432483890d0244d42ff93409edb0b2c13d91bd0c921a0417482f123220e2489a85ff0b3a12fc88d8f6d268619dc34287c30ee245349a38645258a089c29d826904ca18b408d850303153db62af8f6ca58b4b1427c81c0a65b18144c05135a67a4cb213dc16104f5096e12e825b08c53d5689a894484f70b2c8de859d1eaa0e2413d933f1f4619241718fbd1e8641242af85711fbd3d0e11182991e854cfe34084cd267e16d42c485bb268a0bac0e85345899a08b4984427b9eaa0b2c8de84cd07123d742ff862b04f64d062ce8f73097e46147de82c3050a271a8c2c2b1058e19dc34287c30ee24a148a689d28d6319dc8c1918484f71a0471085b50a02161413d82e50d6109ee32482f30be63dd4163827a9eeb3bb47ba85db1ee13d56177815d059646f417482f1071212fc266859d1eba17fc31593411eaa247c9a186770d0a1f0c3b8914d029612c40a29345268f0a144e953458c8a2aac35a534383a6089c7534f558b3a3d541618932a6831a0471085b50cfe1ad43178645268209ee142827b13a54d0647884790cee099a99fc5330a6a10da99ec4fb0a1216d299dc1612379460e26c918296f711ac23a8b7aa6730f8490d426784ce194299bc0b722c94cd614290dca667165c0ea46cb8d964372998c15d13194cbe2669309a0924c22996c5330c594cae13e86350ee61cbc55c82430bfe084c11b532986620f6a993c1a304894c9633c8698a64705744845321899a12ca98fc15d11e14c7619880b9095e0f5298dc4cd086d42de39790b6a63312c40a55313896e444a320c2c3250914463208511262503960a180e4a2970db48a5836aa37b4c648de815712ad4c668de8b6314ae279497e877b0ee24c5e94282c315d546f60ac91bca62b14d48f4530586524a5a1c7ccf5201612fc2358605084a0e3c327500d87d60c1480684dea37b46f4982531386523fa494b87b4a37b46f4985531187ae0f6c194840ea61f14cc8f7ce2123de16d2985c15d131146f68de930b261b0574479530b82ba12fc23891130ef61dc483dd285058624d27aecf5d20f50e3e1c786849ebb11f47ae51bda37a2a2c985815914354c2e5d692fd0ef61dc494282c3161d4c2682d8436a37b05648de530782da08ca980c3eb12c946f69808a83096e269c8de89b1148d46f623c9113237a1dfa980c9b12602284c25b8a1308e227548c99112a60326c4980530582ba242a980d30116624c0e8a68707237b46f48d45301a5fa004415892faa5ff134c08286291eb94bf625b9202a5f71dec3b89284a127424c90152f98b2e449297bc20312714bd63cf8742a5e702b497652f1840626b2977c2ad21a54bb62e391f50db217b28fac5c723e94bae86882daa5d3002c00680ba9a67120c1fc8d32a1e7050415b90f325cf050415b90bea5cb3e8c2748f909ff30adc08592851ff21d42218c4c708f610c2971c39b1e11429e35c90a684cf099c3424f3987da253275fc49d0f393a9e7538ebf1e720a7c7bf4ea7a5c63acc14c8ea6a5c70a9414d8f30a5ab0bfc20d8462a4fb17cc295927ca1b300d424090d925a94b867b18f73073635fa96fcd5f072a3b9a900c46b0e0a1c1c805877324014b767b18d7f072a3daa96dc17302de09aa96cc32d00c54b5e29787269e7f3b2c79f829f1f2919561f783e312f1193e20884bb0d9910f6327843d0ca942ee25d846b0aba0c1485d8654a30705048c15201884a19541819200a56711ac9594847847608cc2fc821c908b21144238024a5ab03ec823513187f644c2969c5ff0e514b462ff929b898e11ec082907aa4b705bc92d522d8c6a48b28f9c4bf23e544d623c9134a32f11e48cb471188f21c4237fc4690dfd408e2379022a483162494d485f8a5a217a444c03b111147860d69240a13b12d484e512ba3ce4782891c4672245)) (q (ReplayFast.packedGroup 6 0x157c2b18b6ea6bf0a0c8f553598506434a69ac2771a691a26156867725d61a22260c31709814cfe081933f21154d5e25c9112a5f31d043b9843c95bf0af415d8ade8db317bc36c83c8a3b30af410190bea27710fc89d47ada3b21eb2979c3cd08c54b762d281baa5a718d413b82bb02220914329819d05b9125e25f868b092e0e7a8ecc741087e476295cc20505bd48061f686b0a1e70a0487f50a987c242a2093c2031261005e093815b002d1ac625d83050aba1ac207dc4cd01f6052a86cc44b08711bf632386fc869f03e41a78034a1a31b146345021899a120486c87d10271005e810801712aa42ee4c486e1840a157c14090f2869f045c32282890dc20d3c808431b8a6a0c6a358c4750d6140b686882d69f170c147c5502182ae049a3e5c4bf20891dae08b828902711d7e31386170a250e8e23a84bb060a1094325834284cf4be43264127802e049c1d18267098e1d7c3b5815f11da19e435c88f307c61a6447185970f953fee05688e28f97080c979476b8746099c0af88f3098e19e435c90c311de1f2c3b586d311d11f2e33c87dd0fb209dc47287290c8a1a64299861708611dae96990ba8ebf005c7fd81268747099c1d1815f11ed1b4e24183f909d51ac6212876d201640743d9902c8ca3157c21e4439a04219421c3c593070d0e8e0af8ffb04ce1f6c3eb843911de181435888ed074623ca358c2670f96057c21c88ef1ff623cc2ce8605082212fc0a082b7071e1ac4382837326ae054221cc15f1ff6099c3b588ed25a2057c47987d70fb60e8e1f1859d06ea12fc26c81410cee411435887c30f9a1f2421c84410886105420b876126961d7c3b9864d078a17142e1839f0746156c05480ab0eb600cc369476b8f96040c20c826702be1f743ec8483097e3fec479859d26b2239413b81112536238c2ff876aa3b31dcc89d47cba3b23fec133815f0b3a12fc47483ed257e23a42ae87cb0f3e17c410188e2a3b3099c8ddc15f11e53fee133815f11cd3ce615e893497c30f7496e492f8aba43d2404c48306520fe41b447a785fe1e9a37fc4bb0aba476437f900b088e1ecc85042679e720a0c133810b08f2131c65f92e70e0e1c243b987631012080c5f0815f09061ae433c869709d617fc1ee83f90ca210f422385db1ff624ba8a0c5ff1ea92f86085828325ce080c65f87070ee6131c0af86b90cf21a5c2ff843d0aba24aa404c10b1e7232fc7fc80650506099c8a090c30906057c2638809101a260c49086b90cf212ec27587290d3224d41fc85ff0c4e185c2d4897b017a48047f99075015a2f8437e51419e72042c65f87052016099c23c815f21861ae433c87290bfe260c4b284bb217134ce1fc8329090646ec6994f3984ce042c26392b904fa1ae433c86970c4e185c0af895726be09f40858f39228219e435c87ed0fe224ec3228430a573099c08584c70d7219e486187290bfe057c4ab8f5525724d7e24184eb07ba0fe48a0c6790d7224ec4a8864506ea450295cc953217625328a0d141015a24a2133c26725720a0c08592e702be4bde97b8990a5734cec13351878e820b723b5c2bd04060b7485f873f09364ae2133c26702be256a133c26702be1dac0858141097e254c4ab84110c0a0e3c2ce87050d6205341b98375014e400c4a8476b88f21daa3d0d35525091dae33b84bf12a61e84302876b0f921a142ce89568f4312fc4a9894d0c0a42e2218d18f0d59099e94d843104ce09f40af85ff0cee1e82877c59d0d091e8618182fd08f6106425f90ef0206255c2ce86850f424d7a877c303097e25344ab859d1e7243bc8c3535f8fda24ec4ab935912a20dd41f1839e84cf057c133535d8c8a1ab2133d29b04ce10c288ac6cd0e09099e2ff8f550cee0bf423d8419097e11e426387ed12764454081935912ae25442ce837504ce110c358511588f644544a6535b8b8e2b9a9acc645098e3fa419483f902361ed4275900f070a12cc35083d2a6af029c801535585862b9a9a4c63504ee19429a3c52b0ad14c9e1029326824f049c00b89e3138e0a040938a13002e278c10193278abe43ca98cc3750c9d1d46141877321221cbc87a93270ea12b2e1418aca824f049c8b8c28302164b9c583c1ff040a2c1a565c10b25ce2a641018acaa0cb128c98c4127850a049a7b6c4d30295226632186b4824f11e49a480170282042c324812716324534832870701ce0a5c9954127802e2ba423c8f6d2692050408592850e0e1dcc8488127237a039c0aa8b550246255444c889b237a19e4269814b095e465c2ff869b226e16bc7f9918f065e45c2997c4af029542de05c833108c644c42474f6d802e2d9c7b690b7163145162669144a16f0b0431a810b002e0e248a68f550e0e42dc2ff860516b6041499782389edb005c5b38017113622649a392850e0a1c1c1c78773212219145ad84cd020a44045a081032096046c7b65353857a0aec56d46258c4a16bc34d500587f640128fac3e3015a47d20aac3e3015a055489f91f4a6a32aac7b9934f828a12ca9a6c5ff20914d2e1ba8761093a11047fd5349802e4d1e15b934385862ba29a0c06d02514cfe3da8f6ca6770a0c977401782b2005a998c4a707b54cb627e85050ad54c7e25584629b4b13dc6d252c989fa14142b452c5a3ca15a2959c4ff0a0e15aa914c69103b10e3e26c81410cee0e3a8c2c0510175) (ReplayFast.packedGroup 6 0x273c0a5813b1e871dec3b893c9221d2aa609189af26762aa2733c67709724d5c46c868a888316cc2688441213a12b4892494189ea41f2493c4db0426058c07c8941124e244c5d3c4d108e216cc2cc907d0bfe04ec25783b707ba13943bd877f0ee21dcc15b814f0e9f0a0489d46f58dea1d3a59bc4b508492b4e20f841d0439250e1be936707b52506109893b0af2252a49fc579166d249e109893a90031c1c3b9872f0ca6067412247d78ef61dc43add14d127518ce30293d88c633fec476460385860b044934601895a128c1db459b88e215749d883f10efe4b7480c44f589a213d22ccc4d10b66441c83e44f5895e0ee2221c4d1088612c483e44438d3616cc54a44418b6641f426880e72302445a1e0c45d00c50e96238933486f73fb45d3431781ce41f2109c15902ba11c410988f3074a23dc25c93570cee1dec3be877119ea4534472831711d60e3c2ce93e311dd0c5e23883a511ee4d5c3bd8771229a239425c877d19ea0a1c3c0879f0efe1d5c3b98677028223cc3eb87db09b613641c484d1062e1a142cb85990b36157c326843d0896110c3198631029a1b343ad84f506e6023c372837b0f1e0edc1dc80a1077a0fa41e08fff081a06c41ac835718f50c5e26884b90fb21f7423884d90bfe18144778ad3020a23a483f8437046e15741f8845106060c5c10c834308921104193814d0d9a23b40538373231e0f6a1d2c9b111ca45343b88e670ef63fb4477421382ba084c30083a50c0611c44a091a9002217fc1588f55250a200449f4941929625d48a6880187de4562301c21302ba18041d289b112ea12dc1f7878b127118064c889b1235245044a343a589a2057430086030cf246a41d285ff0b663d54489460388e2180c8c9894a8c03057423889b10c02180e7f684e52762261c1ee83e912d225fc1be93da8c0326c40a0877b0ee2443c155c2c31271084e0ae82cb09b6084c1558379a37a25c2155c21308e24d5c3be8cf50ef61dc43bf84b902ba19dc8a682ab127e0e3c2ce89430d0a133408285ff1eba4124138937b12790aae23893570ef61dc494282c30efe1dcc0ae91970bfe18147de8930842711c49ab877b0ee2057494282c3126a11c49ab877b0ee2042c0a0814d014e4a14161877f0426401c848877302ba4404495421388e24d5c3bd8771229a13443bf87570ee60574109894107d2465c2ff860512862b4c0828437219624f2109c15d1e86180c30086050bfe11c49ab877b0ee24a14161810b0282053425c86770f021e7c3bf90910ee61cc43248287050a157c88090dd0ca6039c2218633046e460c10982fb011e48244bb880107d20de41e0878d0bce1c8c34182aaa413136c569920912be15c41f48f649e8711c49ab8f430efd4f96848877322014f8e34285ff1f79039607a80e49f7b0a1c7de47038e06052a9f0c2c3212913be1be83f322ed10b61be84d30b661a6427783b707e612c4256842d02950f1e35686af0b820ac490f8151092a126426f914f078d4f7e24a84dea7bb191416386b2a7b7134418783b2a43f1c243b887630ef6487a9ecc4d1084a10a418180e727af4cbc1d94fc9820a42942588fc88d9711c414286caa78f0fc49e353d59a5e38e40ca8e86a6b7157496547af88ea133c5ae8b530aba0c9c1a1830326b61eba9e9c3e916794f462af90f6a79f453458d53cd889618d49e4814ea797277c05689c0a7930b0c56b4ae185862b829e3c3e516ad4f163c58ae6a78714d439353c1a37a2d32916c9cf245a27829dfc2c313814ef600b8b4aa7770d1c9a38ff50d252b7615e8adca2cb0df494b916507a910b61dc804308594ee697e8016a76f0fc423a84cb20314bc697889b8a76b1d148369210a7671e6416d53b187e213929d7c6b90e51424e8f590dd092a424a885c55d22150e8e1f583a2922b1d8448a50f18ef61dfc3b8877321e2053a8bdd17b0e894eb60ff8adca757133c2d9937e8b5b44dc2d6869aa2c70fdc8b14f778a4e3ddc12553a980da3fe29d3c1110576054a916c4b524594e8e9d18780a74b387c2f753a38f3e4e7a9d0c17903a14436102855f22194e7e2af82050bdd4e7625a877b0ec2245422390fe9c97392c39350cf8c52433a9cdc2bd20a5407680e8780a73314bc2b546d987ce0c9c05685c70db146fe1f38327015a46fa226c47904fa18d42265397a50a4e561618aeea7270b0484a470389a212bc381900ea37f0b0c2e391bea1930c9c864539189a212bc807831907650dc602e8370a71f186489b50958972425296cc07125b14e368a68b10a7170b0c57146ff87da1bfa8e3c46b238d4e263029200a2bf11d48af5161a2c20eca587c20503fe2c3a9c3c2b702822adc94289d8a70b472486e5383a36a4a12969c4bd0c0a41123d6c7ad05b134d63bf87730ef61cb496945799a6a15e29c0c62b062e10da2bcc47126ae1e1c3a3877d19ea1dec39887710972050415b82ad0af14dfe1be937d87ee0eda9bdc3f120314b7607391d48af319dc82292c7197e0aa40a882db054e1a2c3008579021e02340ee92dd04294de600b88eaa6ef14a4125537580b602ea385c70b029d4dce15e89bea6e30af4056820325994dbe16d936d91c6080c479536b88e24d5a505c4bd14154da61878034a6cf115c2595365861e11f43d3807106d14436886843ca67f0c3c3c9912d267d4d8e25e9044a6c3)))) (q (q (q (ReplayFast.packedGroup 6 0x17fc3a7488d8a26189c2d64839a5e20adc88742678aba099c9ad47a9883646e2213c27b058a109c0ab87a90af21ebc3c38747056e4bdc87644278426136c13d847102c6050415b85791072039c082935f142212d47f6877b0efa1dc48058151084e0c0c83b8894907315e42688471029612bc56c8fed09ca0f741d982fd161e2cb441c8a1115462232596c10b05064b9a56cc2b70ef61e1c3b88747250a2a8650d89cd113b0a049cd4895941202b44e6488d942228243c983e513ed1f1e25c868a8f53045c322828925b603e42688419090200d495a87a88ca30a0432847af9fda261a221c4431299192e2ae85e68bd30ee41da837d0819110e1f88956888313d40a5427b842611c413d81570c96110c162827b051203e40ab84d1042611c43bd877f0ee21dcc3ab844102821ebc2ae83f10fe21fb44ad85e90cf212d40a584af12520b0c0a8814f22e6029c056844b0692254432680650bfe454c2d685cf07b51ebe13d81570426255a220c27b02ae0b1410984d108820a2408b80f90c8a4b6c3f889530832120401a87a982720c643e3911c8e6b05cc983464ba6ae3fb42f4c95b0f8a254a221c2c504f60a2408b80f902ae1344109814b028a17a4221821304f6055c4a645e98512045c32292db01f203944a6848b0f4e4c7c0a5444380ee4042220c67709721df467a877b0822181489191830d0a0c0c83843a580e6404213dc2c501ca084c23884db02c62274221827b1fda13949d88895112e2cfc1ee83e916a641dc1be832923fa4a5c189802484f7084c16284db02c62274221877b0efa1dfc3c0900b0eae42443cf873504f60fc41d289e113d217a407381470882048a2f4c2130ef60b1426d8163113a110c3be900b0efe1dcc3ab90910f021e7c39a827b074a27a42ae81410ee211c49df814f089619342ff859902450e963b08771250a0ac416183a507e2157426884710c8a2bbc33c814b0d6a12bc2e085e70b2e0edc1dc869b07ee0c0c2ff8b370f5d09ee39a877d2016084c26d8163113a110c268847104f6276c4f089e90cf2100425a93d90bfe1a6c2d9812284f71cd43bd81410f021e7c3bf90910efa402c3b88213058a136c0b1889d08861344238810b250a053415882c3014e2bbc13d80e721ba049403286450cf21ad42e08ae10f5207f457384b5085217fc325869b0b2e17a213dc4db042613441628163113a1dec39a8771250a0b0c577877d2016110c238814b095e2b9c25a8ae108024f641d985ff05fa2b640b9827a8e6b1dec3be900b0ee2084c26d8163113a110c23884b9111a0fc439a80e7218a4f144f0473584260b1426d8163113a1df43bd8771097233d409186490d021b1433b844309a2052c25881450e6a278432286ad1542181455580d526661a1239ad28505621cd2446c443111a2cb4942488d93b622344f04b2d85862b842008aa115cd0e9607383a495b31df480584b508024f642ff810b0ef61dc4268814b027612bc2588145221e05341d985ad0562029c18986430d6a412c3da855125b122362008aa0888711c4082879308864d5c27293b1168e0f741f4888f111a451c9c8931d1679110e268810508e21dec3bf87810ee21dcc3ab879f15b215741f8937b22ea09c42298b2d088627a4588812288870414268928505862bbc3148437088608ea596c64915b20fc42ae810509b61a04362812320fa12c40a286ad155617042f785e7164707f49994ad9820a1e4c40049af86fa0f5a44ec4db0426058c44e89af1fda2d724d7c213135d2a963d089e0954312d480584710c65227644f8471135e4d5c27283dd154222745b593c7228e0df4551d1fd27212a860828793168526be3bd8771262e2792493d39713d120064ed8ae125091cbe2d9869a858b249c162855b88e209dc15d81110f360b7431a8d35222612544008ab6858b249c10982c502ae255c2ad91931fda254a2adc0f908e21f143c9919326ae4ec45a342c5924e084c26d81630ab6039c082872f245a11c413e90dd21264244162877f1fda2b9a397c47113ca2d7413e93848ab713444d7855b0e5e46644f0472f89a218d4238827d20621cbc7f684e5112e225459f83dd07d22d4c0a5907706fa0ca494b8143062647f4012472f88e21dfc364c77327a1156e23887930ab6276c8a690412761156e2108635022209f42cd938d02823d5416090870e0e42543b990910e5e43d429c82430ab61b224d7c635022211c49e789e50e0e1dc413e81411eaa0b043b990910e5e1dec84386530a32425429c8243127f3fb43644927924e055c1098471135e24fc0738147020a2a8c2bc8aa515b21df43bf900b21222aa44ec89d10b66110425a83dd2266109a49fc9af124e055c5508b23174e24fc5968ad8964711c43c98b11127e2cb49ab93b116452cb63bd87710af24e1a588c6290b312a8683e813b124e055c10989cf15422c5c7a18fec9543273c58d84d10f262c443bb859a935f249c0ab82131542039c0828aa3154a26bc56cc47122263fb424a89d102160a0c8ec8ad8935f2a8c3bf9091135e2aa60859298954b2754596810b23924a62551c9cf162e3fb43bf909107492a864938157042611c45548aa51ff63fb49d88aa1225e2a8a7fdc92702ae3fec3bd8771056e4a144d74ffb8426249c0ab8aa908e22c6c7fd8fed27622c5c8978b109ff7084c49384d102ae) (ReplayFast.packedGroup 6 0x1ac60ae81228af315e49e38b428af30fc49e9444b897212d45d443a3a406125488743a188fe41fa11ac63d046a19b4337853108aa122484d826a86ef4d5c3d743618036008417f80bb07a9099e0858152847311cc9ab42138632099c23882390426055c1b0912f02820adc1bb84b722261e643bd8771250a1b842d389c886ef0adc3708376873f04040a5437797164e0c4fd436188e2050415b8361096e444c1cf847106c212dc889877b0ee20adc942814113e60a042af90f086c30adc0a0847106c24d8414090f127624ea44fd436193d62dbc596820315e10d3e7b1833f1ee1084e18c82390426134c13384db02c603e41a7848b06c2045c14492ab0e6a0ddc80843618ab61b844a3434f88e20d3c25b911302820adc1b0839f8502158c87843618dc225921a7c7c508e20adc0a0896d12ba3fb44b8855d050243c211cc2130632134c133823902ae03e43e2894f06c2191408b828925b60d3c245901125560dde039807720950d3e26d840f27820fbc23884b722261dfc3ab877d0eba19e4269868107461a6c2cb831b12a625341a7830522ce00ac1d0839f1f060ddc15743a38bfe254c358894c871f122c9554361842611c4133823902ae253c25b87d7222508e618c86790426134c133847109b6058c2bc84b722261df4805838f074608e407383610bfe1a6c9e080e70b2e112c32283ef08e212dc88987810f3e1dec3b881410abe179c2f885c10d6a0ac4887926b02a119361fd9304889711c425b91130ef61dc40a0914d279a1b2c4e74239871e0e8c23884b722261dfc3b984db0eb64f04412844b02e605b441082390bfe465a225c4d30296051409d912f08e212dc889877f0ee61dec3b886790f4220e40a7844b0abe193487f85ff04e2409c091483987de191423884b722261e043cf867905621ad42e08aab0abe179c2f78b2302451e86322814b028a12bc255813b0ef61dc432484db0f6a412c85b87a1221e4f2c0a847a18c8a0ac435a85c105862704572828527391d6e269814b027611c425b91130ef61dc43ad910f1912273a1d1d12f08e212dc493438f88e212dc889877b0ee220e41d180e7071e459c400438f88e2444c3bd87710f420e3a412c77b0ee2208c320886e8747134c0a5813b09b611c441c93c107de12dc88987810f3e1dfc3ab867912c20e8c32288250aba0c1480683430bfe45cc34d82b10b2e227435a482582761dec3b8882487470fbc23884b722261dfc3ab877d20161dec3b893cd271a40c41a79167074604848b982c1139d25862388927a2261dec3b88aa4907311c425b91130ef61dc43bf84db020a451c97f813b04e24f049db882593b62b84887457984260c6413389dd0af244bc412457989b64f042388b3b0af24ec2412cb491fda15e63bd877127164a121a7c30520bd0c6618c8579069e039c133847101f20414412877f0f0e42443a38aa915410c66109857908e2099c18c877b0ee20d3c07c8926904b444c7f684b7171d15e62bc834f097211c407393570efa402c862877b0ee2099c1098105071e2d2441c9284871f03e408289e0869f0d3c1c7882502ae099c4b089ff139a12dc0a082b70f32169a4b0c10b12c24ee44bbc77b0ee232fa4b0cafd03fe2cb2417c2bd02a520962bc838e888b06d416e438f869e055c133821308e20c643bd8771124e12e4238821304ce0c643c0879f0efa1dec3b8834f02ae192426d88250c8a20bc97d89dd138205041c78151029e278405380ad088a13344ef918302960dcc258913113b61b149e083eb0d5a167444ec5c10c9520be1098267069e055c23883190ef61dc441286450c920ac4832882e90730e3c9aa482f89b61b1435748258eb64a148a689ce8eb745349e4474f8c0a1a121a7c2670426136c0b1834f0e9e24e415e847112ea12dc2d691128e9f15e41a745ad8f0e1d1c2d3c1ff21d90d3e4ad847106321dec3b8877d129e1d6c1a7838f12a50d3e1448117069e4082213c27705760b7218cd357222612dc5a842c58506166a13dc3810131099e13d82c508e203942138141056e099c0ab874f1fda13941ee831901ce0414080935f105e20c450693b107d227bc500832922c90c6623884e507ba3fb433c84d1029612bc1db83b30b4e16cc17e883927620fa444e8203165a0c6441789ef140216b42e784ee863313440a584af07660bf48978319104a27b48fe904a913b2a5c8978a9290730f7426884af076e16cc4dc83dd09a212bc1db85b315362cb23a7c27b084e099c0ab82b70cf21344238877b0efa1e1c3b8900b0e8e4a1441c80e7020a1d3c44e89ad138a16cc89291e28e9f050415b877b0ee2054494289c90e9e02b41be8a04911b16cc0eb483984f61e1c3a382b709a2109c1338157029612bc3a781410ef61dc4942877d201611c444684b5154620e4876488d913a26b458889c48e9f050415b877b0ee2054494289c9015a26e450285b326f916b62d686171119099e21382c50c8a084c23884db02c6045c07c87c504ce3fb4272907d0956260c9d883e912c225dc2458fe884cf136c109816301f241f43a784b5028209ec15b877b0ee205440538cbf08961dfc3b9877d2016136c213821302c603e433c84d108e22a8c4888921252a080c8038267122d2a8e2d98599225213d23a7c27b0ef61dc465f877f0ee6136c213821302c61f1407c891d0b32)) (q (ReplayFast.packedGroup 6 0x248a434d18102511b3e0af88f88d8719e49dd420f82be249435c867926ba26c43618123041e24840ad86b909b6261c26282030d9e21a424184eb217a0fe48dc8dc690d3288c59689b28d9f19e432483370aba3c8c1a393471fea41aa361c4db130e13144d886b90cf2056c091935d0b821b0c4dd886d10d228b432087090f3e19ec39486cf15a21a6431387590406165c8c78abb0bda0f9c5614a2f83263ba233dc6170cf526f60af815b11c12496492920d159d24965178925137a2b5454f8433159246d43204ad595aa084c517428d858e191414686bf23c61aba492c157124910d607f8434a43f10fc65f520d82be249248cc919002e248a8c6ca2b145a157451146cf8e52189c8c643358d9e0cd2904c91907d6245a8fcc63d08c547c666d8cb90322328a386c15507c611243864aa1805a2a828f5c01b0046047496a51e38c7212244fd8672a3bf39bc0d48e52a3b7254c65d473581f21cd28e4c401076d46c631c907f23621aba881c06d220546e694a88f8a35f1ce47ba84a922a946660d48df8a32705048f5518da2921a627fcc24f0e711bbe0328ff8812302445a180bc8b9717542a183bf0162172c39d86ee8e5700dc39546f5861a00dc21186f4a30f00fc8c6516d80520e54550501f872a257237ac6f501e50c663408318953711ac3028a9b203e4d22493c10d124d456e35b915a8db718f42468ab50db619ba3b3c141055a1c2a392c7250ecd411e9da82dc984309dc54d4b3198261a0c610467b8cf644da58dc47f0c460a4c8d143a18c460e8256ec48d052a04e2523d1e50ad91eae15882da85ab0b543d5808493ab04148234947928e291c0ab89d4948f291c8b68b1b15ba042c8b68b1b04fe251c0af8b3108e61e6c9d682dca30342448c3517b82824252218c293091218e48d186730c42184c4fd8430a2eb12243394fe989123fa28b6c15d128d457626785b322b9459e244836ea2cb389473581911dc545660b9816f04c92a8628d8aa0a2a7454c6fd81a327a9454e0ba81af27a93346761833f19a122660c487391131453e1098016a29714ac2da51479f4a3adc0f78e7a928713444a15141855a260a89dc201050a3b82882d105222544d635184b2a26741740dd5129840624da892c8ff002e253a518c2b705660ad451848819102395a891c1150f7d44761cd923ea20f148c92c50ed94660b0456b4a99822e0b224c3ca9902be24424c2c54723ca0d34190847f0ae1182e2b6856b0c7a182a4c0cf4d1c66064c73d49538356067c6fb493180721c5c18449078cf244d2477c133007603141ef424587de138a0edc1db04890dde1bb8981024e05844a943779262241c0a082b1130a23bc887904108e64bf487683769263049c4a98011130e12e4483815911de480c3bd87710c8224c2880c8d9243542760a093e0930b049c0ac8952923b313c7ba8e84824f049c4c2891d213943c68bd82daa0cf0ab44b6c2b505b1049e48e82cb024e058a48ed067130e1ae433c890709b624744b68017130a187c3945067a1e20ab448382b70282042c833870a8ea309fc869442782160aec31a84270ea21d02878c15b11dd43b648e896ca1970fd44d750c580c2062a808c4b908e645ec808498384060ad416d412782b626048728983130e241c25c8141056e0ab43cc812705b5430615d914d0cee0ab43b89072a0cf049c4c146c3890a1b0c83350b788de0fc42f887a320da4ec248ec4d30cf242dc4c286b723f2247285bc91d0cf2134c2d986990d72427684e8980a13f30543538c22a13b084c4835093823e058a843c6210a5619b283fc6390d6541c620d841d094e12a4949460d8a4a183282fc52f064141262bd81f0a06f0e4c19e83088c1b108c39590370c19063622a825503191bf608b848b0df906360c6818f00be118a818c35f020540860e69282a037175c93650198baa49b2389d20d0e2508562fa82148ddb023421580b10dda1c82808c275153515be13a91da820714bc2b740f78802040c3c9830f225a03dc9b2908a81db036c0764fff832a069c7314ffb9ee6452c2074fb59a360cfc7c64f7389121214207438387060f6a7b1c935040a24a27a1c5db0bc23f923e0c4710f813cae1ba83e10b3a477c2714d359a6a3c8c2ec8f1a9a6b17742ed8fd2991304d403d4ba78126071a5bdc43f08920d225aec47109c92d4e16386450d7e11fc8d74b47890a131c2754b4387a60f5c19880ba966f00540c54b23891a19ba040c05501012bf67068e29033a37d219ac55306692b8633c93ae95b3135c25b916c95530ae48294aa58c8a1ad2551c24f030d2a8619f830895370acc860474d8b121d32134c11b04d12a5e0a082b702a1281608b863d14091cbe268872e95270b245104a05851e4b6a500c077081927ee2b38565210527ce0a98151087e4f7a4f7c709243e1d8c21d83c893d712e427149db85862bb24e2c019003e02ea4dcd01b250926b62338b3692c311c45bd471b87523caa2c9c5931ee51c6612c87190e36071a493c27d213d0d2e23b834a88eb11d480c489d897e4afa41cc30f02061e4c23e912d01ce03dc3d391f1024920be7da8fb30ba63ec21e3c0ad078d20962a885d09043158496547d78aca19ca3d7c531213508d614582348f4302b441743a38df242443b8877f07450f168a783c48eb70df499446cb87d202b42e3921f02a5) (ReplayFast.packedGroup 6 0xbfc00b8445090610143fd83ff02b60da437787dc888b201c45888b2871f105c3ff8471071e111441a84e50ef61f8c3b8914d0fd511161c7841708e20ebc09387ff042622c40ab844516ba4ce41f488b4888b004c01180210036207442282830f0e1d1c3bf90910ee60acc87a84450a710e3e093838f104e1f7420b8471075e1ffc41a84e50ef61dc41418085104520d61f4880c9047215c20b8471075e1ffc1f4882309c9209e20b8471075e049c109881d050622c442b884d2432208e3c3874710860ad4829443589164a7220bc0a9075e10d44668127104620dc20b88c51fda1dec3b8808510b5208e20b88c509162334955888b10b61f5615988bc886b02a40af8812824f10d430481268e27215400b88b28c13041426582fd0c5210da093c1270e2648cc20383af0c1202a496482fd0faa22ac46188b5060a158c7e047d5824e1c4c9198407075e182405492c90ffe1f542e3887105fa15747e08873060a21d23eac0a92466101c96487d50aba48547e847d5a46622a445388a5236e1dec3b087ff10e247d44254713875e049c21a86090e26084c95e85b3107d1c4e21a8127257a16cc431460981521ffc46688d5118a0fa48db877b0ee2216c54b80ad10f510d609380a925920ebc3ff86c5086a18243ea88ad11ba158438947d58a1e13f409380a9075e1b1421a862d25921f5470388d11c0223023eac50f09fa049c3ff80a9075e1b1421a86090c5a4b2417e83e90faa22bc463855d236e3f1c7f1877f084637bc07c883b050647523eac7ff01520ebc09386c5086a18241f48961055a12e426f877d0f0e33d43a390450c0a224a304c8ab11aa232446d88c307ca46dc3028ac90ef910d605487ff05fa182445588d51192236c1f284b924421df43c38cf50e8e41142ff8435106a0a0c83388788c1302a43ff8609119a22b446e83e9244219dc15684b90efa33d444e868b116e165c26492b08c13133430480a925924ad4746883b0e270ab47ce4609884202a496482fd050613343898677055a041421b85ff0faa18247b847d5957a381a389c28311a2166c45746098c120bf47e3850f09fa43f4111822d1bde3d04722803701b61c4c125460985fa3f1c29285291fc608b47224127875e02a40ad8127115a22ac4138283264e212a093c3af02be056c26380a90ffe1824180841b0cf212cc09d87dd064e0bf423b87e3056e021438387730eae204c406828326be15741f380e7068610f43468423024d18263ee881310324cec3f145c5820a4c6a2e1c4c925690ebe3f883af02be226a1d7c0a9075d105e23e92c2882b181444b43af875e22821e3c141237d0ebe109884885eb11ec96140ab88ce4032054c0a9078e18243ee87ff0fc6201c239880d07d213943bd87710c821f9a054c15d0c120f1c1d787ff1136208c3f880a9111e0f9444388a3097221bc3c58848815318e430483af10460f1c44d84730faa1ffc17e82f50a1613f424492d5113e04241f48887114619dc25c84df0ef61df467a88b1112216d42ce8685109216743b884b90cee0fa426b8141029a02a40558ad926963cac20a841718aa170c2e28033210922c617e830109a24ab2443d21522ad21760ae87e690673be414f8edc90633a0c11f8f568c1305643044733a3fe0dda304c157075e1fc2271c6bf20fd0f1e1d7816102be1fc21d7c3af110e0f1c0af87dc878f056c1d7c3af110e20cc0ab8806875f1ffc1e383af09c6439442e44e38ffe0f1c1d782fd2582042465f87090ee21d8c3bd8fed0c1226cc27192371175182617e8491096e00d446383771162455c95b85c10786229a1d7d2c102120bfc20d848d253a0ab432480130046008400d83af108a0acc30487870e8e09cc16c46098972488c271884b07ba4aa43f143af89720ab433b82b7028232fc38287710e6633d43bd9073054e0aa434590451fda138c2fa857b0a3e0f8430483af0b410f1e44387ff103a0f1c25c8831117e138a418c141056e1dec3b88151015a207a1e3c887103a1ffc17e883b130648dc41884670c721adc33c83c7103d26ce3ff9223115e138c1ee83e9255226424c1c7ff117f0fa441a48bb87d2230a443c7ff09ae0bf418088bb0cee0ab444382b7010a05048698705212a09c467a88bf0866230420884bd0d9a1a2c1ba8597257522fe0af917f0bfe4d8c2198126910f18e445d888713062154219828b10a245fc2ff9363117e1f3a4c1c47326ae1e1c45fc7471086450442b4887823e004c01180210036047454f8887108a404442a4887855a0adc0a090d3212a09d444348bd828247fa45dc25f10ba042c65f87710ef610cc4638fed11a2057c40c4893930621d2427c27f257120b62ff93628fff20b40af87fe905b20b445e8ac3117520b645d884f155220b44d9889302820adc84a825f117d2b2667a93629587084c4274aa982ae1ffa21ac48108692a7e24292d4936705743ff49218952118a48cc4a5254d245e26284ea90db1cec39145cb8aee172a3c6c519067e1caa335c4850d7a19aa394c1c924fd1c46116866a8d87059c2a1878c867309d4554420f82c21b3c10783391249113630e86968673056c0af892110da244c26d86490246136426281110c6a09dc35c8679123223843ac84790d86245c2ae90a10e2231843d887b3089a1dc480590c30e520ce455b83770bfe1254212486d84be))) (q (q (ReplayFast.packedGroup 6 0x35e67c08f33054a3ada65dc3ef220247ca604cc09197531962ce8b6298c326142b6420780da081a62fc1412725236646c868498b714bc296906e98a34bac34546db940a4a7c36d4c09981239da625c2b51479302e15a8996956b48bc79746db8952045c147848d156a478c8f286da981306bc6fb487d8b3a319444e43d190fa0f4462d4c07883a10649304c058bae15dc1cd85a0957b022455e4bff82e2107420d8bfe98071a0c62f4c01894e106424f91510dee0d5c1db4bff8b12437a5fec41d083646b25fdc5170b4121f61ca887c97db149c1254be78bca312a39dc41d0836469a2e4c4f3037515062be8bcd0bb61504391873b0b912f7e3418bc28f2f1e5c5e6c1df24a12ede0ef857d205e06ea157c7530dce02920bac17517ce12ac24f9249176e0abc5fd8bff179a06649328bec979b2ffc1578bfb0366301a5dbcbb7055e2fec63081b117fd2c9e06183de8ed3193c3b442af98c205d45f38bfd1802073c6048c0518161a0c5ff8b27176e2f34014816d08b2113c0cf81b717da301c0bb854b0a622f7c83880890ad619bc3538c03059a0aba602c17517ce12ac24f924697fb2c9c644817517ce01045db822b02fa2ffc29881b7180d2c9e6448b2700a203144444b2798c22ffc0ba8be7164e49fc94184f71af2301a593c17517ce32241188c0b18c200f40b684ab0952129c20d8419083e127c0e7809918021a6c60480250d0601546288bed18122f345ff817517ce129c22c845b093e30141dc839b044a09ac5fe823f164d35e60d0926917d931860ba8be704563222628d1510dee0d641db417582ea31840678c5117fe082e175821082eb082c0ba81d09aef00fc9e14cc1813e40f41864c619aee33046288bff176e12a422c819518c22fb494386ae998333045fd8c5117fe0bac6608bfb0422330406a8bfa9aef301c0d78bb69983069c5db4c578a8a315a630cbb718a22ffc22b844f035e06546038bed0cce15c42a5939906d1082e660820b18c1354e33386c49983318462882eb17fd3226255849f029531865fd8c610352301a630cc6103222fb2630cc0118a22ffc0d38bb724e6093c60182cf050e048a62bc41d083614ac8d24c558b061742628c19317da06b4603854b24d206ac5db4ad98a5a43f256ac44f09650f461cd8c5081230f4c04883d090fb0e5c62b487b82f6075a43cc419264121de00d8021017511a623490b890eb13448b0486f90de36647e183971f9521ce19e901e87a3115c1e884b290e3129c1e9486f90de3f5c1ca8da690df0e4c1cd8d9c903f35e440f8d7a90bb4d74164484389a20eda40fc3931aed0b9617280c90421202626184c51c41172e02781f90112172a3f3d18f22ad1a36054881f0d1a21cc1c7c3f505fa0c041c7468d8d1a2b5443d468d903e02a435e880910e21a3443a87e70f6d202605482fd06020084801880901864612346c81f0d7a21e4346887d0b3a13f428583890b6a0bf48c5468d903e21e405482fd098a19e435c87a902761a3431c9157224e121491b8a21153e17041ee83fd07f2210c43a82b1021221c425d8469029e0c14382870920161e7c21285ff22fe444483c8ace8d1b207c35c88790a0a13f443d868d10ea21bc48b848310b921be43d868d10ea207c43c80a90a0a13f41fc885d90e215a42ae830510b91a3640f84c50cf21ea417e81470d19217640f86b905fa3f1a3f3c3fd0fcd207e43b87e710ba21bc05482fd18aa029c4218c61103e41dc4398ad925f931860ab87e698ab1f9c62a8157103d315643c87e710ba21bc43b884301520c04898887111921dec3b88084962333d444e4afd8b8215842f34ad98ef61dc454b4ad5a29e210a567c7f1101a080c3f34ac981520c0417f80d507a9183619f830a8a7f14fc1254037806e18320c6c46103191bb60fa86ec958728c48764abd8062441a4c3c213130d2aa60499184945f148481b48b1819e322207bc8b101ed1cae89792fe815712dc055401f8042007a335c6390cd50e1e292872a810300f4040436186020d8204bc097070d0ec61d880a89367043499541bfa2b206fa4c1c58f26a1144620e851088eb0fc423a46ff85024432235c46b0dfd25861f192ec803f007c8d0436186c202a2468c1051621232623793b0918304149a248bf8bde387c8db48bda44e3d6245dc14109720ab49d948b389a2133439348a99c52068c6fa48a7833606648f8489b9136229c70a819d1c71229e0cb81911e25226e7438e5b035237ea3a4c89b114e1d240d981b11981229e44d8cb91ca606d4737489b9136229c0cd819d1a05229e44d8cdb03463ba244dc1990342067c67248939136224c57e81990342385a44dc89b23be06940d68e5c913737d46f981b31bf9224e0c88197145d222e68581951c55221e1f0897a83c7078c74881e91b69078e0f181e11bb1218e6a98d6d03f2351a426ce5f1e4a07e46e2484594f62a1c3028a84907f296c529860514b113ee27d911882a302b415e81509077181421e48358c0a0dda413c225044e10da20bc417114d208e2398339202648623ffc1b3035a3282377c4c925410e3e26183b2824f108c6f440a9871e049c054815d10250ebe33b90ee871f0e3c10983af024e057440344459186181446d44178c0a22ba1d7c161024d0e3e093815d0fc5049e1c78417024e0ebc054844510aa10143f1444585fa) (ReplayFast.packedGroup 6 0x76a16dd2f505b50b660a091a483b70e2c24381db0dfe0b643e5810b10aa057c15b93590282449c38548558716121c0ed86ff05b2057c4ac914f129d1f2e37f82d902be1ec69bc88f485b31ec40af88ff0cf22814819935d0b82242c15884c50cf21a642cb8ae10bfe0b643a087430ee61e7c48691d9050610f42f687c307ba120c48b47c3920224342ae890a8f63057c46f46ff84be1bfc3d8810b02821f0c5b28bab056e1c2c1018b088f874d649de47b1a3c627e237fc4d30cf21a5c2ff8a5515062a1450286450d5e0ac437f4767a4aa39ea0edc16103b50b862c48593012b02540e341db8716121c0ed825f235217fc00882b113620b844fc8b931eaa2c92170c017119a1f0c56641dba352134c76885330bfe26c433c8011188e269442a8853148a28e4514911913063adc0ed825f1509076e08682b104fa2ae431a8f4d0f620b8439681db1df5121e0ac838b0cf21f2c24384c5122e1a646238a0526ba4a742a78766940b2b0c8df47cb82b20e2c3e584d3091a455c51086390cf2311c34c8697244a183c8a48a9905924b042318a050a9e3fca3e5c7cb02ae262c465d14f12dd1f0e33c84d30d3216a429980171756232c5998b09028244640888155173a173c3af438b87161f0c0ad87cb82ae24223e1c38b02b6055c4b7801723e23e8c4c5848d21851d9e2c191d287170e2c3b3816126450e2e3b3816102ba26340ae898902ba31144b78017097e16748f98fa30f86460c4c586392366489429a8f731f1a0e2c7ca476796221f2c3b3815f150e2a0c90a87cf0e8e450451c4b118f961d9c0af8b110ea2285c50982b70cee12fc62889c6962327e40a082b702162e4438549db913a471404247cb8ece1f2c0af8a548f971d9c0af8c4516962d8c5b3801718ca12fc8f98b651f461f0c31c9183236614d46c583911f191d9e0b189db0ece1f2c4854975856a28ea3e5c7cb056a23ea3e5c90302c6243c2ce8fa321720b64588873e85b30b64486828311bd1d9e4ba8017245a264415b88f30216434c042876704e21c1467a87cb235a17fc24290e2a45b25d491682b7028223dc08592f70e1548b615b889d0f861f3c3b88747250a4dba4bac971056e25d4475810b0ece080c49649db91fe058c4a7801712ae48b49ca82b10b3a3e8c4ed84850c7248948f7522da45a256a85cc639090a42e2916d1f30f861dc494288e6a44f293c2ce8a5aa44725cc1828966a42b2a1c8f98a6ca41b050488a44f18b2613c2903cf4d1c6626040d592551a3547c64c6896f0b3a26223cbd0430a6e3adc710808b0f2e3e92632cc651695479e4fc89a523c7005c50a51df8336380a8ecc8fb0406242a5c8cb9104062be28ebc3250685474e1e685d0a37f0b247c050d9857a080c86c91d884ef18d413b8438a3734be416f51b583fe3d8a45dc2b7117546b689389588a23143c28851a7a01a481a737c5171cdd0bb61768d528c1b146c3065153819a47da7fbc5d91fed063622d818c9cbf0e6c72f4c078a5a301a866c0c3155128be0168a2e9547016c551401f802a007a4c2c4f7130910c635f84308a230fec2884ff783ea3fda315c06522a5130631584c0971b0bfc1808b8c8b1743342c551a5856e1c2a867cff3219d46861288a4690131af431c8485244a2022630c34d18c1462e2379112a30b18f4145867092db09fc4b650ef8b3a43ba8c0c5ab23ad438607e817904650fae1f590e0a2eb44ac13649bf83fe26fa8b7d12b04d51eae39f87aaa27344a41da83b7062244e2898c3f521a944ae23190c58aa6431210bc2170be11c3635782b10e1944a62d8924ca24f44a44c7506787ce419a876c4c307ea1382359c6b321da1ad288cd0010b5241d2840cdbd21023a62284c5030a111b6e36d9154a223420c8aa510da31e02f2883c34709524792882c0d3076944061598a4a8a1314242e850f78ac217ba1e1c5c707851c36056870c8d2713148ab86b70cf2187c33590630d2543be1f785ec98a3080c2ce8c50a1db19e436250df836a43da864c5070a1a1742861c639217348948d950a1a622102a842c5450ce541ce2ec8ef4a0e30a3c31e8b22a0df128c25683b2a0d7133c2d98ed0a0cf02b48644b8f8a6214ec3384b8d87b602a25c5c0831a152d2631c86b494d72bdc5358b4897133c4419f8cec95ef05741bb4a6b94d62bdc5c790671712084c12f8b8c95ef419c5c48b8b15ee0af410188baa0cf057c1bb4263832e32e2130c26104c60cd2829c25704aa0cd281ec3eb242140de68d8e33205f06bc7ce501f872e207a809d2df1dc93ad623991048f8318d43e04db99d6a07a46dc500d85fe0c041e980a8a007474c0be4469897611a226bc4d72631086e10d85fc9feb11c426f4437899610da7e8c63d04d9046627b81189eaf18e48ba426984ca15441344f2f8aa649a2134c1890316191413443a5822a0e92714ce29035606c470b4e299dd2069c7144f2b897222741f7916e9d2319e435b86989d1b0adc1598a489d073d2477482cf1ea52b0e5188ac3057e0b0c51f4273850209fc13989d69cdf174c9364e5f8a4200cc1844e5d839e2a52729c09f0dc640d43684e2b8afa07bc0dd4e07899e0eda700c47f064116362c683b69bfb1e7c2f54df788fe118a6f9c25108c537be02c80ba9b6b14c42b54d9989120da26bdd12b23ce119c2368a1499e3343466582a519e1)) (q (ReplayFast.packedGroup 6 0x3e7401f81db03523bea0edc1ad032e3d3473d8055116106364608f4c81e7346c6c581871f1a06348a88029009a03cc04d80870116281475b418d9a36061c7c6804d1c66076c68d853505fa362c1838e330052026c36f9059035e3e740c68dcd02ee121a0c6d2411d6e38cc215819503563e9473d8f4d207e05bc7fc91b0809b061c7c682fd009a362c7d1818d06b200fc86390b91f2a3e742ef81e502da14f48a888b312e201c41a6424d811615ec6f585a1005e413a0f2cf9d1f463e546c58e330062145c54c8197189106367d181871f1a362c026818d0a7a0114459915102da346c17e81e51f2a0d5c7ce824d1b9a068c73d805b069b0414825424d830e3e348a88d8b005203cc38041e5830e3e346c5804d031a454468d8029072e0294079c6e30de6108446081051e9a03cc6f541db834e3bea0c6c18d1f2a0d5c81b418d9c66148c68d8029188e0e5c54c8fa5206e0654903852f207e151473d818d0cb20d320c3c04d03ca0cdc0c3824d1b163bec3bc8fa3180a0d947ce81db09b6311475b808b18ca373406391f71f4a15060ef854098cb022c01987010dbe41640ce8bcd189339ec92a8fa4988b14dc5b7c03d16dd301677d8d8b1f2a1e5e1ca803306c60294276851b0dbe3e7482c902103c23ada3bcc337055d09360c381e5049a3e8c38bc5370c0f073c93f424d830e079402683371b1642e43038f9506ca3e7472f824d0f2a14840ed84db247e39bc0448fa522a63732303ce5f049a1e54290923f2032022c0448fa51d6e37340e49028830f07946c5804d066e38cc29481871df60d8c7ca836515e10d8e019830b872a467c05241879b1601340f2830b1f460c1c7198529066e48fc1ca8f9506ca0d8c7ce831b1d6e15fc3038c4700a206b40cb8f4d1cf62acc0c382550aa5181e7d285291b1600cc6e68607085515fe92a8351832e39ea18dc1cb0ef10c2e719852900660cdc38b8e5e83cb0c6c77d8d1b164a362c026831b1df60cdc68d81e506a20f741578fa30066076c6238c451892410c3cb8eb709a6022c04d86e30dbe40ec82c81e109da15fc2c08309061612dc23391b70ef61df424e900b0276052c07384290bfe1a5c256912086a30cdc1578fa300660c0c7ca836b072a029437186df2076416418484ed03c2410c75b41e1811648e40dd8e7b03ba0782157c033055d0c6e68d8d8b009a076c26d8c4706360d440e785372292301417485b909a616142c380d507761a5c2058145045a4c449ba8f4d033e39ea602c1cf060e0c0c19b8f9506d6301429282e924fa187c7d343519b1600cc02683371f460abe1cd82af1cbd0c6e68d8d8b009a0cdc719852906363e8c1838c051f2a40bc6238195035639ec7a685bf0a96063432c8350980b0e5491f431b9c66346c0198e5f0ea640dc0ca86e71cf61c040f0c1771b9901360268efb03c20c6c7c6905b218e2bc47194b919d6e2dbe0e6817c96770144063807e960f3adc0458bcc95e306a47ce4a2f9c6614a4019824a86370c6c6c581e1009a3bec0ed84db15e2410c75b8a2f1f2a03442074a2f811600cc5838a2f0dbe3e7482c8407179a3e92578cefb15e238ca583d0d301492bc60d4819118ca3e7218dcd8b1f460e6c290804d1df600cc0f080a50dc61b9c81a86d7180a3e9418d8407157f3e743b3c19d0ecd101e2a287548637092c71941e1809a3bec68d91271b16013477d8d1b063607847d18f950052076c26d8407077a21cc8218eb70116026c36f90590dd22f347d283cf1b9a012c0ee80b090e7346c0f2cb911df507867ca802903b6136c290839b014a1b8c36f86e720761ba436b8aa1180a3e747d28407077a0f3c6e6804b011202c40f081e51cf63e0494385bb83623d3218dc8731a3601340ae8efb1b16311c55f8af11f1a416c18d8535099a3fc483282e103a242942dd4af1867a0e5459d8af104062dba55fcefb1b163e8c2f18397157e2c1c5b74873809a346c0ed84db21c621cc2078f9490e7362c62388731f1a416c18d8535099a3fc4904906505c207424aec95d07de4c02871cd8b21c63e8a893cf8d20b62e42871d0e303b52c1e0ec833d160d28be19d8a2e953302948269018809b01346c581db09b6449c7ca90d31531449e069840e9533033c4ae4a2f872a1b1e28d923e809b076c26d804d1f2a0354207404d9b1628bc183804d1f3a346c8938029013a1b8c81d916d1f1a416c0d78e32860f022c0448a991d6d013668d802903b6136c295924121363adc73d808b009a0c1c7ca840f080e03341de8dcd03da02c437586c70e010c1e1839127872a449a183cd1b0a56426c73d804d24823adc04581690052027437186df20761b7418391279f1a416c76843079a360bdc19e83070b3e0c2403780e90a4a3b446f582311f4d28be68d8d8b03b63e8c8718a2f01aa3e52517cfa3072e28bc7ce85df06822dba517cfa3072e00a405286e3207628bc7c6905b0a5e38cc84d8486a1c7136c2078f95072e25764b883f112b9434e1cb83951f46461c7c650b9872e0e6c7ca903386b23e32768cd1b1c6640dc0ca8c658a56426c73d40f3824203ca5c8c1a71c652c960da8f9c96230b2c8da4b07a0b63e3255ccb1903022ba254cd23b1b9928160e6812a90ab0f3c80a47cb960e2d8c1008ae88b2316445d346ff87da25ba243c1951cf50e2e47f8929015a25420edc38b04be) (q (ReplayFast.packedGroup 6 0x4840268103010e3e8c0518f9d1b160e2401481a3036e39ec7a692450e3a3fe46e68eb71f0240e482e904882cb0724106413381a642f2090c0a31f3a021c719857f206d028e7d18087009a15140908e7b1b16028c3aa81330206021c298812d1d6e022c2a28db5009a0e24014819f20723d3436f905924e207ac7c0812b85260a2c16440a3809a040c0908e7b1b163e8c1c48e33032a346c0518eb703ae15ec0b386df20b206f46e680c50419028e0908e7b1c66065468d804d0206021c6c58031240e15141c4901502ca373480380890ada028c29786e302563e320b2c0c5041504ce68d85bb06be0ed2096c1c90b1e400a095c03904910486043854502060134623873903160054030805f0c1613e429885d106fa48f455583f703ae0832043c1211f3a040c09680870e2e073c0268389152a362c7c68fb5060e1b1a090c103025a021c38b8d1b0a6e073c7d2804d071205f454a80411f1a37ac17b812b1d6e05a42be81211cf6150c0cf8f4d045a087c7d38f330a4a0592090c087025a040c0e7853702fa01046f5800b0e2e346c6c58029060e01341c481770b7e426c93a8dcd05160cdc0258f4d013a04840f286e28257021c0968103039e14dc0be800d0255021e71981cb1f3a021c75b8351025a3e942be8103009a0e240d68f4d1b160c1c0b386df20b210ac0dd8dcd03e6063493740879c66072c099812d1c663e7402683890256362c04380311ca5072e719812d1f4a040c026838903963adc2be8577228e362c183913302cd15de7d2804d071205dc6e6842b0e421b940f041cb820604b47198fa5009a0e2491d8dcd0396499473d804f03f2362c183803101461b8c36f86e904923e341d58f95077e02c2124d03526ed072e0968e330206346c0ca869d1cf504ce0968fa5020601341c481cb1b163adc183857d02ce1b7c82c81bb0856451c0f98dcd1f0205dc7ce81af1a3606b406286951e9904b67d28fa3020601341c4812d1f3a39bc3c7879120b240ec09982491a3615dc73d85cb1d6e38ac0458d8a8b971ca429d853d1f4e3e340d0830d1e9a08ac6f54577807a311c38e80551d6e10ac6e680c515660f7c03f9267022e122c2a9424982663e9402683891cde1e543728249034639ea124c103009a0e2438e8eb71b16022c01480a2826704cc7d241e19b16059e0189038826701341c48e6f0f2240d471986d51b1504b67d18fa5020601341c4812d0a62362c0998d1b0e523adc04592651cf61b5c71541338206362c7d2804d071200a409985310aee1c740e48e7b02fa2a540b385430082067c7c68deb1e9a0bdc290822d043e3e9c7998165861a17d43a5412d9f463e9402683891c66362c018812d02673adc04580a30dbe416421592711b9a05dc8a3412d9c6601340818fa51f4604b468d8d8b00620e249328e7b03c2373404485cb01463e5437180d306ca40d40418981026605946f541e1818a2aa2096ce331b16065473d8e3302ee2af46e641039df618447ce81e10e9a04b40818c45033a06cc73d8f4d00aa49ec7fc82491af118460f0874d0c223e5409681031df6418c6c5833706be1e5c7c6474d9df63e9402683890e9a3adc6c5808b0dae2f323a6c1e1025a14dc5b781028daf1b5c39046118c22040c77d874d1f4a16ec55f474d825a184429b8103007a01346c583ab1f1a00cc77d8389172219660458bb68c2304b40268d8b07563e340198103071228bc38a86e50e02028c6e6808b219a3ada096c1031df601341c48fa3025a3e743088f951b16196428b8e6f15321e5400186d78dca0282308c12d1f3a3bec08186110cb31d9c7d246119f46013408181e1025a362c3088f9d071239bc3ca86e5007a01341c48b3b1b9a0224050461182061de4819412d83c205b4081804d0a624a0c0ea812d0a8a16ec2c783b505fa48c481885130c220e8423f908d045619ba096c1e1020614c401e804d188e3e9432c83b524620d7c2b68571130a04b41d046599f463bec6c5810303c214c401e804d07120d9432c8e7b1676373404480a103321b9c7a686d7045a406c28f8fa68cb30d9484d45bb86ca101a0f0cefb1c6616ec73d81e115e116ee0c88efa83c34994081cd1b1df62c94026887302063bec68d81e11b1600a41c480a50dbe41642dd86590a8a160c92290630c0f401c2e845bb9b163bec7d28b071f4a3e540e6874d1b9a035c4d783bf12350786026838907563e346c5802d014a1b8c36f903b20b22a847ce86591b160eac7c6816d0712152c83085f3066e0fcc18480a909da14940f08fa71d6e162482b410390e6346c77d804d07123e8c6c58029014a1b7c37390590dae181c75b81030b762c946c58029009a0e2405286e70dae1b7c82c86071d6e19642c78545110f2cdc0e345bb9f2a3e8c77d8fa52032147c7d3822d0b75181e2bd81e11f3a17845fd41038712040c7d28b250a8a21543038659833639ea303c5450a622ab4803856c8207406c0cd8e6f0a42147c73d8f9d1f1a3e9c2a5804506ae040c31191688b431a043aa8db502fa2a5419b86490c3e01047c68fa7006e37aa12bc08300fe015473d81a104ad121e290911c869b0d5c82d4257826a3d320f2c6dd00dd076e70f9218831b093c7c0418784ae118a079c88712e101360c38f8d009a14d40798d77218e3e740ed86071df606cc0c641db9c66061c7c680f3218e) (ReplayFast.packedGroup 6 0x241205ec9331006201c35f8489086246bc05e897904f206040568db2840f081c4a5820711fa0564472860322f5081e103857308663082103c573164a10cc1438377166e23ec45f820712012e2e8329154840f0434103490584f201b45c548bf8fc61f7c35f8f570862156448588bf12092cde62f8b2582b210cc39988de936739c466281ab1c0515ce2b9898b0ae6264c2b989b3129211cc9ab877b0ee2310a4d9c15911ea15ce2b989450ae624240ac8b370ae62c941438105058245344d98706964b26948f381050f2627c48a687070ee6457a2b9c573042623f22b9cb37164a084c4878471099a4d5c3bf8773124e43d423e857298a3084c5254b37966e262c59b8945166e263459b8c5106ee24243028f5498a32dbc59bcb3713262cdc4868b371292056459b8c5f11e92cde109890f04262cdc592c15916492cde59b88fc91b3167446c921889e313c40e34c4989b2483494247d78c7612243eb4193832632c2604c26d182a44aa5fdc355148d232e76f829f1d411f0625b84b514d51b268de8a6e8897005c4b84287a0f20a1a177c8f512e6263c4868c09126d0bae46589088527084c4c6428785260a1a148c3ef0f810a1e143815d05d625240b082eb121a0bac4c9829105d623d462f898a85d705740b082eb12960a4417588e505de09c44a28105128e13342cd936b0efe1dcc49e934d232d0bae0b086c912120bac22546c98896084c48586c90efe4dac48746c988f21b22225c29111be0a4410988f085df0574177844b107705844c542ef82ba0bbc225853982c22512177c44b05220bbc0b0890885df20ec175c47905820bbc175914d17f61c1c3b990910a7120ee0b088f088970a4441d815d0896136c6bd91130ef61dc4622c94918874534486483b852209c40ae84db1af6310c4a3894b26ae1dfc3b9883b06ed310e31a8c2104264d5c3bf8773238e194c2af8a7c9843243c399c14105821cca604c4b718112c1e31a8b0698130fbc3c54c05a46a3cf25fdc2e31e0d2f9678082991db52e465c88932976f2f945db8fff23bd2f965db8cb1032233125dbcced1ffe38725d7c3ab03b110a62368428972308044c44b6f82b223c259dca87172a005c5d74b37a0aa0dda592c21311bd2c46481859d12152c1e25a90fe95e34e94889492192421ad241dc55f10752afe01e803b04752aa6310823a95333edc14d8eca8caf05cc87343558cae0d5254acca907e215849d24a2f8ba63c5a502c52f18c114e686f85388eb709fc3ad48a780521c02392c1fd0e491e3e25f8c50812302441eb472582fe229a1e4c0ad0f1d01de245807683f707ec39283c8927f482c49f8538917f080445f49819cd637e40d58cbc869701b41f885610695081e13c8206917f0fa42e388be92a7184c89b491b82820fc48e6458b89a2162a458c6f301e1132626493808f2b35c43ca8f2685ab0adc16a48759e3621ce78883951ae103f613493dc80ef0a2408b80fd00ee04e2436c70504e233d4416917e8f7f09e49a047b198b2319c1cd8bdc8f2f34b4640839b1a811e561cd8f108f23065c66240bf89b2044431a80bf22991e3e833913f23391de680b92e910e91d9e96d924f01411d761ff933e8eb7047c3bb827916391d5689289588e17249c3a08c208937042c10184bf057a314424d870a8ea7181453544978eba33d424b474d84a637ca3a5c10b05b11ca63d888de8e23117c8624703839a2a5236bc583079e42621c3c3870dad09561cf8874830f09540c340f381e62622306c02d0c191bf684391108dcf1aa44c146d79f1e344419f8f828dab13449eb46c789a21c0a34ec199033a3d22326c5af223118fe29885bb8b764a32081c103210104860908ef51dc206dc66e40a38146383c66e81af1de916ee2a5926300c216ea308c03d00aa029437e807e8c1721b47fb43c188c20f02303c67923f5172e02987be88ff11fc24486f68b7f128c8a144a5894a45aa2ddc05f0c151036206875b081d1686268937e802b15440c58015155515fe0c98f4a8aef39d475781ef1f25150e2a191db1cd1150e2a1819512a6388a2a1cca5032633ea28bc63f0bf90e1e1c38f850682343a1c3c33b067a344a1a8cc0906a2065c0d18ca486a338bc68981951ced0c1e20c8df684af163c84c4137826e04bc231424d8b1e405432681c6812b025c04a42499622255a106c7110ce507ce298903e831b14f40c641e5803e071a0f0c43322a1077e81d8386814b00f494840a18f6a09aa001c0a1000602920e5c45909521ab20c6c04508660c820b3c0931bdd059603f8083091a448a099cc431876108c5f241218242344c0d88f48824306d40d98cfa820736e40ef81dd1b95028e0518ca5036a38ba051c1a9034e344a043c337063d013608180870146160c0268717039e14dc68d85b702423e740d1817d1cf6002c92941218a8a1682026c087014601341c48e330266346c92a8e7b032e3e74831833706be3e3409080390a520c2475b87530dce0782099ce330b0601940ca90371da239ec2a281770c0d0486051831b0205028e0438103009a0e247d180a31f3a145c6c5812102ce346c92a8e7b03423d340998f95076a177c29e87290456093475b4133810e040c0b38d1b24aa39ec090803d009a3e8c0518f9d1b160e24069813302ca373475b808903da49c439086e5207200cc819825682cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13f40be84d10b6e4ac20bec50b09fa16f40be850b0042070c078417d89fa004c0be423d83aa023a10ac38f0151083e1bb91b7100d075e14a80f90c3e08da091cacf021f007404740f183ae023e047892501e2083c08788e111f2084c8728922821f055c047892501e2043c107821304be26ea087c0f102ae2652047c10f011e055c47c408f811e1b24087820f063210cc0ab8922821f03c410789950d9e1ecc047c0f1089a23841078fed0efa33d43bd87310ee212e424a823d02ba26540918141117632fc15b8677055a41149638a9705520a9c087868b011e077493885a504291256078844d2356083a226c20f1fda1df467a815702b223e409182131246200c3ea8912859718845c7823a81ef133416540f181e203dc091844d01ee4654091444d841e11cc4d8892526ae1dec3b8864102ba2442165c6790d6e113207bc20f08e60b2c13f83a3124a097c07b43a3a0124d5a07bc2cb074623e4165820f08e620f45168a1d0b4e1d043a293e520da288c7f691130d9212dc07b8a24874709fc107810b25de4b9c26e8cbf124a07fc07387710ef63fb436490690d7d0ce62cb85a085970adc15a8a1c8253039c75a40f181e2083c26d82cb212503c6078820f143e084c55387b301e20b2c094812321b6287a094c20f1fda1e1c3a380f10596048c3a781ff151d03c61658123041e404410782cb024603c47f687870e8e04a45158339143904a6492820f02463fb43c387470576084c874825f15a103c607886c9092a13341658123041e11cc51284b722261dfc3b990910ade039c094892520d228b487a892708fa4632094c20f0596404409140f18d920b2c0918275021a083c23982bb04260e8c26e812900561e4c4929357212a1dec09f813d0ee203c49d386f1009610cc433886b0b3d1e4e10782cb024609d415d84dd01ce084c24a906915822b444118a9c892b13341658123041e11cc24a856f01ce1e4c0a5813b104e084c55b82bb0ee242543bd892520d22aec4648ad0904f1e4c26682cb024609d41078a23202224948348a2d0b3628aa24ac20f0df242443b8877f2226125455b820f107a28ac07b88c914450b2e0ae88271076244c08f82cb23220574107892318be249430e91a89077057408f82cb2322209c58d8a2c904f083c10988f88d9f084c4dd46b188ce12d446c420f841e1b3c358420f904e048c41d86b10f7e083a41dc9bd0d61209e0b086b1904e1ac448f482782ae247a401c28f091a045c07c843315ba1b2440185ff0c3e4d8c492480384764a0c8c246b194521ac44db8803124a097c5658acc900726dc3dfc27f25dd1ece21986c88f370ab43a5474f84fe0b7237fc79b21d1085e2ff8683042d1b261bb86c902be2b12364ca270d922bdc09146c986ee084c563825f124a0adc8bd81571369138e0fe84e30a711afe4c38a9c8c4b4d0c52a44cb8996189233ecd3d032a3a3a31dc5d90baa390474581951a71180e69a8f291fc217947ec45738ae63c4c78e85d51e3d15ce2b985df0bb23c922b9ca2f1e2914e695785dd0bc63f72271c5db0bca3f52070c62b27aa038454844c9949e084c5a7447786fe0eda220cc99230910c623b87be885311cc90743af840243da1bcd18103b10bce3328a46803b057400e42ef85fa41dc05442c78cfa4e3a155c3fb1c850a364ae89630dfe2622143c63b2109071643b8b8c803b007412f81c484f30f7441c4269a04e05e491441c5803a26c40e24207801e36d411d41c5840e071447e420782c2007483581c502b246a42ff88df121a242448589030c6a09f476041c5840e071429c4207840e071441d4207838a056400e906b02c24c0c8f341c582b2084c00e906b05dd03f64e28877221902f62b08b86803b058407e890f01fa242410384730972007407e80bd050e0b1c35f84e3038a0bcc2e081fd22261e043cf890b21de240a103c0fd04f1007607e801d1219071626880bd050e0b1c35f84e3212e09a4258842881fb081c08f80fd100e200c00e898b017a0b1c35f828d1266258c16180830389081e5b780fd803a03f44c982070216206440a80bd051a2d4c4c882ab12d2246c1bb40fd897202f414382c722b20de435f84e3212e0bcc2e084a3096205640fe80fd08520ebc901877b0f021dc43cf843121de41ea218c64112590ebe25c83ae88530e7c21986bf050e41f411491a30cda122482f90630bd10ebe16384e30b8223cc3ee8a95051a23a21bcc4b906f2480c3bd8771003a190449b4379803a056447a401d803a263400e8213121d007600e82eb017a007416584710972084c9ab877d19ea1b241bc8fbd0bfe0ebc48143798596007410984b908e24d5c3be8cf506f2240c1bb859d0cee1d3a00ec0bd08521064163864509a20a1c0728105003e4194264801d0d6a4e3c178898303a207549d085ab04d206fc17e8826885310a40ac86491af610c454189a5108a29ec33b84250f66465a218c42902b219246bd88f106ee19dc21287050c8224ca212c605097a13448058cf5084910a61098159085212e4480842f11bd10a60ac8428884b109450544298426237c33b8429227a0dda214c47126ae1df467a900b097213443028429084b109434280e70606165c22040bd82c202f2075c0eb01d2002213cc15911bd081e0ac88f6817b081c4a28573040e24245b782870d7e056405e8963050e) (ReplayFast.packedGroup 6 0x16c69d0808e8b5f4eac04745ab90f6023a2d4d15d011d169e468808e8b331664047421d843a023a2d2c5ab011d16862d4808e839f073c047417982f2023a0e6c1cd011d07260e4808e83b3076404745798b62023a2b6c5af011d05ee0bd808e83a3074404745698e5e023a2a9c5b3011d144e0b9816d01f20a54119450fa6162a0c28985530a1e45c45b1455384be2eaa289c50f175a144c5b192ef1505144e13f8b628a1f284c0ab89888a172234047450582ae242a27ec4150ce113a6228845f08ba45ba071c0e3108d137e2c7821484db0d841364013802644e226ec0130ecd1256009875c889b004c37e444580261b1a221c0132439028600980a0886b004c888442d8026433a20dc0132251105e009864c882b004c846440580261f9a1fec01323610fe600993368763004c3af438f802627ea1b0c0130f690c06009868685ff004c8c742fd8026415a17ac01311ad0bbe009908a858b004c83a42ab8026420a0dfc013037d09f6009904a8483004c807421d80263fca10ac0130a2500960098024817b02f45d88563170902f62af80bc841f29ec00b8ba283ab251c58f859d1625074e19b856c838b15e45a08b5507ce2d8a0e1c55304d5064e221895482fb1234338413b982e2abc5f1412f8aa2315207ec9b31116067c0c940f381e6195407e83e912dd03f632a896a81530904047407d83a6023a01ac4f72425008600981712385007608882bb08ce1bfa00dc10d04fa24fa009c0fd0276043c09780210152142c28284fd0b6a004c00d8569003a223c4518891113e0fb42ae859d1f9e01f47ef401d8026006c09d812f003a0bf401a84cd05ea0754109881d10960b1442b407d87fa1b1200dc01d00420aac0544013803a0bf401a801d05ea04ec087801d00421b14961801d00420bf4009850509fa006c23e807d051a15a42078fd31f8634dc19f87f48277007417e80a920ee043c2e182f502c504be01080fd11ba007417e92c305ea119446684b90b8a17fc08788a102474d5c3be8cf5208903f6304801d803a04ec27e80fd0a1608542da401d82760084054801d259210141fc8360803b007407e802102760ec428784fd0c5a02a4699817d024622ac45688af0b3a105c1568fa0824704ec1d880fd004205f417e812f11ba231c46d855d060a0fb40918fc0825f007401082fd055a04bc2ce90a31f0e0c14462412f8a1e008427e80fd0c5a0bf4461812f1f1505f627e813b015234cc00e850f004203f431688b9038622dc45a88a50aba0ab47cd401d81fa007408788a2803b043c00e8021082a228200ec1c502fa04ec287802109fa03f4316850b112216d400e86c110c23f9a0e2c215027505f627e838902760084054810f02fa4cb4699417d8042228444b888f2712227a09dc0fd021e05f445180211142225c302813b1122143c27e862d0a1616d4362908f113d05f60be868c838700843a988b682fb07140e1817d0632083c42b41db83b643ba107c47126ae1e1c3a39140838b07142e081c302fa11c409d80fd11b622e490c83ef274507165c6900d019607120bec13b0386008407e810f01520bf428584fd118a237445b84670b6a1b1446a86fb2432167410187811f961e7c18290ef115a17041fd81c482774af42cb838901520bf4009830120ee13440be916107ba04ec107850f004213f407e862d0a0a15a408786c51fc6070c10e847109be1df467a82ef113e236c96988c285df15743fa413b87ba13f428280210ad2043c07e86c50386087417e850b025e083c238813b082e3f1c6d0803309be4b2c3c0879f0c96170432c8b8d174e3b3a10ec0fd096a12e446341c3900e0bbc0ea413b81fa157420b412f81fa008422288d4824713a47e340fd81fa070c09182ef0d1a075417787c1004204bc42d884910a20ad47f687870e8e0872097c2ef0042084c46a88b707de1e2c0ab8836824719e420d830109a612cc09d80fd011e048c09781d4824702a418082ff0fc61a34091836110ee0f741ed838f0b821dec3c087710f3e3fac3f5802108360bfc3208813101a1f7488584350fe90e3e0108b5d236e2312153c42d011d087610985a71091083e010881283af0ac43578645158507560108713119903f60e184db02b6057c07e81d7024607520ebc021105220dc00b881c83ab00843aa8813165a1f8a07ec0a90a1e0bfc27e913101fa405a0e1c161002226c435d801d004202a417e83010a160bfc27e83230b7241dc1b0887707e60f6c0ac86ab091e47aa011c4c50da500860118021159200840648022829f134c748402189fa008c177850b0042097c2da40218a1600840a781c703a9053e2858021038608f205dcce7067e3c32011c02301761f72097c5b32579008e05d80a90602008c17f801b025e1214263880d0c721af454f8b47021204741ee812310ee0f6c2e081d71d22288433c8597056209443d4915b027615642f5879d0ee2053c3f141d7825e02a435e84852456203408787f10fc620644ed87fa831f0cec690417d81520bf418084d123b904be087816301774a7c2878023017608740eb40bb86c2056c0be818f05fa00d4054830105fe008400d83dd258204bc7fd85590176048c1ed85c1101a17bc3d1906d041d063e07c829505fa02a494f80130602008c28284fd0036134495883b3108e0fcc0e7818f00fe15b43a4417d8a16)) (q (ReplayFast.packedGroup 6 0xdbc2a5907d044a1faa1c9c2590e71031e052810f018e1a0420c91510a7a129c22c849f089e30041db83ff09ba08c433886c50a4a0e4c02644dd89ba0292157c0a5021e10648a884a7093e39741574525883a106431690d087271a0c63340c7818e029420c82310725137620c8392818f029406383d188324544255822b20f9031e05280c7083208941c9d151095641f2063c393039a05d43918393018e07f41e884dd021e116422786710eb603e411b44dd839a05d420c80a522a205b420e841b2462152c3f543d1883202948a88393039a05b420e841b075612a42b4810f018e0114255841f08ae116422d844f04d606142a5802506de09ec06192f712b50e4e1e88419014a45442548569021e10640529151094e116424f844f18020edc33883ff07250f4620c80a522a212a42b4810f018e129c22c849f089e30048e483b70ce20ffc362804d05a6256a063c0a5018e13746098c0d183e07341e844dd9cba07246208c2b07a30a7c0ba43938d8a30e2063c10f093e165c052841922a2129c06382afa3920842063c10f0952127c34d8419014a45442538459089e308c60083b70ce20ffc36240a5866e0294644822b0462043c3ee80c709ba14941578c1716620e4c1cd8bce87272d4413f80f913fd0abe19b8c89045608c426e85250b2e12ac24f82af036606c40cc86fb0e5e152c9348bdf17950abe19b80a5191208ac06384dd0a4a043c19b839305a630ec1578bd48727165c5a881b303620e4c5eb8c53178a0d941e8439387260e6c5ec8bdb06ca2eca292cc2f055e2f4a063cc89044a08c411584a9093e1a6c0e681750e4612a464482250462127c34d816d083a087411580c708b2116c135810f0a4a15942fa4525821e116422786710be9031e2548c890462127c34d81cd02da107410e804108ae113c2a580c689bb1f7464482250456116422d852504d613740ba81cd183e30cc0d981b118ba49945e444dd991208ac11287dd0d861374391cc2d053e3092361c7ff1825137664482250372116422d822b0a4a09ac020816d08ae113c39180c70372116422d826b0956129c20f854b1566026426e86c28e47010414f8723036630a2391c1b908b2116c13584ab094e107c2a58ab30132137439145258fe214940ba47f18fba322411581cd183e30cc3f8819917ed1fc622b844f251a499c1b6452582da3224020822b046208943ee85250372115c227928d018d1c8e0d88bba8d8706c45e140c786da0d9c06387f08a4b043c22c844f0a4a19c42be85f581f21d6a2becc11186206745f94525837208f462b87f517a630446178c37184a2fcc61a808b05ee14942fa857d0d861c8c5e647f58fea1fec3ffc29f18191fee0cc829f17e11fd66098c2d03322fd23f5c7eb18262fd40cd8bc28fd70a7c6068bbb03362fc23eecc89044a0cdc0e481cf02ea1f74620829f18551f763f58c3b0fba2f523f5c7eb053e309a3f8c05511111fae3ee829f17a1031e25584a7083e01c406387e7813200923eec08b090d02963ee83ff080205b425584a7083a115c22c845b093e113c08783b90aa6106c83e80f9045608c411287eb06da19c405287e68fd7116422d854b0aca1f9e13586c50eb630e23f1c08b0d751f76253849f07651f560db87fe8e63250c988472d81be0092329cf4b034239e228cc45b08ae107c398427788a2115403142439f2e34540db8f4a821b0b3477f401b821a0b7413b873d0e821d143968773212241b4121865326ae146400d47cf84fe440a21dc27521690f862e08597196d0dd61ba83e1057a02b421d815313e611241e247c98d6e16e23dac6bd22a9091625b824487d711bc1f547b3856e440227ec65709f907060e0807c8863043421847a980724dda249c17109251e4e0b985f904291dde12084b28ecf4a6c1bb475b8eee09cc3ad475f85360a7c76b475d832e32f23adc75b13cd1d4e23d861913a91d3e08789588e63018c012472f97ee2fe43418bf48df712a425386fb180630fa389c10101ea009237fcffd130206648b246fd8aa60ed237dcc5d0965137e5dc84b28927151426f42df85be124c2ef85e323710b7e3e487cf0ee61d1c21e85e505bd1bc608b828f0c7a12348ba417d8c7a05f221dc7710ef61c243b19339087642a2367c6cf0bba178c7f246cf9fae175c7ec46c99d92356c1cd8ec28d8f1b1c0d981ad1c211b1e71281a91dc51b060ce91988d7f0aac35a468b9e220cec78d41a5834a3392128ce290d1606bc7064247848e09443c1910708351aee0198cc0875b0eb47f746af8bee0cd2346c0cb02c51a2e0da8e288d0f25541f789568cab255c4aa83e912a1193650186d9138d083e1078a6a8c9711cc4dc46218aca004a2d1c43b122a1e722b9d04d0b4514e62f88e1f09c9138e2b984e30bc214e2183c415060d18262ab82148c0f0c0c5e389ac8bd7269c2f58a1b261a279415686090c0e2832304d30d2376143c2f58a1b13ca12e423389c9057a07fc8784607a376143c2f58a1b063210cc50c42a99fda1df467a877b0e6212e40a082b70cee22ec154868b03fa06e42cb823c8bd7097c50c88f30797057c109850e84d3129c1e58f7308c5023e134808e8997132c04740138026023a1bcc379011d170e8f6808e8b7b2ebc04745b98c0e023a2dbd0e1011d10b6216808e8837106c0474417882e023a2d9d1fb011d) (ReplayFast.packedGroup 6 0x361c03e8f87072a0ed40ae80c91dee1c3457d820515c51c366c3807d076a05740648ef704023e447c3839503fe2d3203ec0c31a2a032411e81d91dee01f4022819b1cf2016c010853d008a22cc07a827c8df72bac15b8a3a8df33e5c0ce8ef6824f3e44181839503323d2c11681270b8a29aa093c22d0456049c7d046e7833606d473c81771f2d17d63e2837688b311642fa46cf980a0132366d0531ee91b0e08a85cb027114ee694839b1a61098e0d387251be9059e0b3826284a3094429d41979c4a39ac0cb8f5284c73994361826319451b0e0d788a88d7b1b7c453469983064f0a305c60b08551a5634a8fe11fbe175c79146959e863c9c2e985e11e51143677990731df113fe27f850d0b6a01f2349c6e5114d19fe22991788ce73f2c2f08fc68c47188c71a418f94a2277c3c58ae4816b02d40c78d1e8cd702d4077818f9f520cfc7d840b5816a34741a08faa816b0cf40c740b39e020cec77e40058166001405a41e383c62132318cef71f2e176c7cf46239cfe0644780460f9816266a304c81f072a407c7af45f588ae107430441679cca06b40b34269928609a439845b38942134485043fd82ae0ff22beccf90d4e33ca29dcd0323c2328a0bec28f02f9149629285df0bb2391a292ce3b0ba638f2290c0290cb114668f389fd0426267a275c0890d75139616286b4805700ac0168d4a89bb191413544c9806614841cd90508947199c2b844938faa0942242c65f0d8911363678f271e52175478d426f86c209ba21ac5b30aa616fa12dc33304b5107e1588aa515850b860e882e103b1104e29385291f891026030805f23f23dd2123ceb9199a0cfc75e407d82da05c403e41cb848e072a202c58305890bd626993250b060bd21fec95902b6255410988fe87a319ec10e43478d724c92180c28b1fa10bee269869a85f313245a542e587ae1284257925d02950b8e6288b3885ab068c6f842c1858a1ab2157c2af1c9e065466942af835e065c6594247848e39fc0ca8d20848f06bc3ae41cb9c6a37e40d18ca68383391470181a31961059e0d081b7193902566ff8e41034632b2049ce8d14b20b0458e408382c2020c0af82108107131c04181d90d7a12140498639012a08b43394095812614ec35e82af0cc2025424284eb0106057c3118613038208541a385450a9247943eb84ad0dee072c0b383db077210220e5c083047907062808435092608f204ac093055e1af40e5809517fa07040528406812b024c35e8639090a19cc11681d90107020c35e84850c72489404982af2456430c307840481071af4242809305ca0b5417181d1012a020c2c48246812b162486186790129020e17181d105aa1af424282e50c72057c157867306020be4373844d0a96056c04180fc85f30abc24286390d7a19cc1c789830f690b8e04982e304624192171c2e3090a18e435e86730f6a0d1c62a42e5894620243da42e3845a024a16ac6bd090a024c15781cb0e760a1c11686bd0396121404982af0e760a1c2c182d50c3e430a16ac1d1048f08bc0f2409382be024a0e0c58f0b0601f2049c2d5012619ac0e087b520c6101c0ec41c185aa024c33586bd0cfe0b9435e84850cfe12a416a809322fe19ac57082af05c6070417190c3048e0b220e0c1c1059214c48d042e5a0fe418c20381c085ab082c8bf4093a2fe19ac15786bd0ace0ff434a866b0ace159415786bd086a024c2428ae10eb2430c11e4093a02a2aac0498736855f1af4242816d02e20abc3ac82d5218603c216ac61f15c10ae615682d4855f057c0b086930fda2054219815f02b604c41bb87df010a21b497742798bfe18143b34175820a41f2098c8e3026223dc3ec88df021e239c15e815909b605d447a87290bd64db40a08677055a450416c92cd0e7e10fc0538631084a432c2e790ed06ee1d4c20d417582b2043c47386bd168e121431c88df11c60af409888f70bd64db40a08677055a0b649b88efb1f02311c3c7810911da0b9447592f3219505660878162826317ac08781630cf2134c3ec84db15c21ae446f86990b6616842b688eb058a005c47a860f11c6101447681410e1902fe25585cb048100463f081310022084c408401180221f8405f87ef0262104c17d815921ca205a0acc14109aa12e48c186770ef61b349ab8705243d02fe0ac801182621f843ed847308260be413c87e9055e205c0ba87ef00220ac405f8141102247fc07b8376855f09e43f481310fc2317c3ed4279855e1fbc0bac7db0fc204c404282b70c961dc40ba8278855f04c43f087db08e6104c17d89b1102e12e49ab91830ef509e63f983f1101505d63f0810b026211cc3e986f90ef64bf47f684e50ff209e41bb401b850611c415c801a82631f840ba88110262097c40b4131901605d4408880502b61af43ed8b47021604c41fa87590ffa1fcc1e387e48263201409887ef02b61f6c40589db0ff105d615787db02621fbc0ba881726761f82157c15b100905d609887ef100a056c57087e50fc21f6c2ff814108f20a0c86c880a8263058440240c784fe01ba04cc4ab094e026428c40a5818e0f4405240c7814a011420c915102da116422d844f021e0abc063870302ea0d7c26e8231044a19c4098857d04d617d2098c4ab083e0154012827b02622c9a0bac0a5018e1c0c0ba841922a205b420e841b07560abc2558457089e))) (q (q (ReplayFast.packedGroup 6 0x1a9c2e685cf05fa2c8a105c11108e609d4947413f88ae13a209ec2032311024e17e866c80d328440428a8080cf043c049815700ce09c414b843300d204fc085813d163e2cbc2368947040a057c0878b1f166a2b7c947413d821e024c0ab8067052e01a409f815f027a09c408792ef163104fe09f815f13a504fe087843313a227644e7827108ce4d5c3c38747027e26fc16e406980d2057c5224069821e055c0338297012610cc087894704e2292c51f8a43040a0ab486b4067821e055c049815f00ce292c51f8a45133208e43c38747055a213c4a34067821e055c03389cf02be274c04989d9041601a44e8413f821e4dcc4e74069855a0aa2033c10f0126019c0348b1f027b043c561917a80d328c413f847302164a3c102894680cf057c1058b2b08da043c58c827f110622140858adb26a607fc43490bf05ba01b40338069027a04fc39e8741164200243b890910dc6099c3d090dd05ce029c5948d751afe1a9c802420b821e057c1218a3f1632084c105424382be055c126827313a6084c1214273849a057c04984330f7e0b8c59a424d82be055c0498a4b148a266411c84b90efa33d40828433149210bc1569205269a2902121c43313ad082e2198b1c83ef01c4389409382ae043c0fb80930416266412f829702be291452484d30cf2251c1218a430b3644bc52042438abe08147f690d70efe1e1c3b991d50e8e465c07382dd0bfe08ec14d82fb039e073474b420b83ee024c13f899883ef043c51f8093821e024c0fb815f163107de049815f03d22ccc37089468127024c0f4c10f1525024e0878213163a024c0a08947040a055c0878b1d13ae09cc8e890be83bf3c0466f833f1df906460b681710a1505de39a867909a61a5c8ab848d050e0bd20b5c16b033606d4743416b9e26068c72d4161821e0b220aecf5b1ece0e6c40f41379bfa1db209ad01501e1049e261922b07ea0df423d916082270e049a7401b8c6a006a079c21316ed03b60a2827a81a7330c31d80e081630ccc231805f0aad02761af9231218e0e842b8407f8e1623f203ec62d21fa4a8a03dc4c5068d004603d801102ba3e7a03dc07b098e01f47bf8347013a01fc0588939057a243a03fc09d1efe01fc03e8937057a2432058c09d00fa01ec0ad81311efe0a0c972827905be3ce4485409d80fa01ec0b08f7f12520b0c47f407f810601ee087807d02c601ec7d180111f3e01f462086a70d421a9404e8f91051a03cc245832900fd02760088f9f1f461a9435086a700f601f4620840f0816122c1e6807fa53a04dc10888991a2a3bdc0cd8e7880f701ec03e816300fe06d40d981911a2901fe1088ef680f700447cf8fa31f2e151403d8c410d42162c252835709e901ee7d1807d09a217a4028821103b1014637b818d0b4e1b12008c0b10021000621587210dca02241df809b00021bb2024c15b00e61032010c07b0482056c44485b30295004677b80511a2a00447a581b303323e5c9328e788023034c0288d15007a00846e48d8700fa08ac10f8de91e62036c0b5802f0022022438086e30de600240768049023e01ea028cef701a606c40da819b1e963e5c73c928704563dfc2e0810f20ca107a010c0211a2a01443738ef680a3008468a807d00a205dc73c819f04163d2a028c0211a2a034c7cb8243034639e438e8aa3043e3a9a010c0d300fa31040f48d8701a6077c010807d03923acc0458f91007a0f7c028807f1cf238ac39086e5026a194c7cb835f1f0e00cc04e40219b0e01f401e83df00a201fc2458c411dee08f401081131e5e39e40ce8f9706be3e1c1da812683bf361c03e80d3007a0f7c028807f091631041b283531f2e077c77b81b3033a3d2c73c818724dd077e069807d18820724759808b03be07a6559861124dd077e069807d03923acc028803d00fe0d647c383651f2e0cdc73c86531c5608b4477871f1f42077c6f44191826a3d2a069c1d9016301f410882f11f4502761ca809c80fb01f47cb81e91c6206440d7824c80fb07a407884f309ee13e403e88871cf101f60f48e3100fa065468a407d83d238c49328e7900fa3e7c251857e80fb01f46e4819124ca39e402780d31f2213cc2978f871b0e07a47188031006a0ef405881f702ba3dfa058c395011202c494086ea894713cc2978f871b0e06440698f91072a499473c910500fa37242e081f9077e2bd480284a31f4513ce0c8824d188216ec73c81e9032a38c2210c42b0d261c820f4c19103d209360678d1483d306440f481c91d6507a60f48f971b0e00a403e8dc9009602241268e79033e07b47a5822b1bd213cc210822d1f42108c7c39151043e0e2479880db013f05a404f44f383d23e5c1268e79033e3d2c1158de900fa37246c38029043e3cc406d859f09e606f4458871e8b3f036c0b48029009602242cf86bc849b14c462085ba83d301942ac81a3048639e40c8871d043e07a204fc09f0dc61b7c00490590b9107a60c8807d1b9207a406a8f9083d33acc3058f9f1ff23a9a0c8c07d1b923bdc1268f9f03d206447cb8631033a06d40d98e791a2a3d2c933824f021e1bec7bf41919dee1be473c8191033238c47a5822d021e08ac0af906505f6354c7d146f9988218fc0ec424d9882093473c81d90c7e093473c8ef71f2e49540da8d14849b1be42a281d9047a0934203415d8d4e3e8a03ec0cb1f22) (ReplayFast.packedGroup 6 0x6dc0ad81310e9e09d4407872f02c20ae4202899286870f741f68346836f263c0ac898b06861dec3b881b718890d0e4648fed0d0d06de486872f0e5219e44c581b70aa615a42ff80f90b4e25043038376836f05043a782b7131625cc1f78245096e45cc3bd877f0f321dc43ab8cbf087e17d4269874f05ba09c433d807701e6488c1a181b7068901de07c807702951ca64c5898f0e9e264c1ac890c8d0f0ddc079824526d225ca304c6870df10926394820104910c1e1838320880b01ec57085330d72429c202908882bb020c4c7410f8c120572028c10f00a1183e087860e87fb043c1fe418f821e063a20fc10f083d0b9608782e485f3043c17c4485821e12123adc10f0eb51a36087868c8d0f043c3434655821e19520c9c10f0325075608781d483af043c0eb41c5821e0712312c10f0c491d5608787548ea7043c913473f821e1f2a1c5c10f0715092608782488e77043c55c4739821e20fa359c10f0d651cde0878ac28e6b043c42e4731821e43e2397c10f23591ca60878f628e47043c3f64211821e084238ec10f149d1c360878b4a8e17043c49d46fb821e255237cc10f129d1bce08788fe8ddb043c4ad46eb821e255a373c10f16ad1b860878ae48d97043c4a846c5821e2c5235ec10f16a91a4e08789e08ca7043c58b463b821e2d6a31ac10f16bd18ce08786c48c63043c5ac462d821e2daa308c10f16cd182e0878b608bd3043c5a845cd821e27722e4c10f13cd16de08789e88b5f043c4f145a3821e2bba2cfc10f15c515fe0878ae68a17043c57444f9821e2baa279c10f15ad131608789288987043c4e044a3821e296224cc10f14a912460878a568893043c529443b821e28ca217c10f14b5109e087899a852f043c14b440f821e2da2206c10f16c9102e1b0916e87cb122470043e182de3dd41b0912a87bf19fc244916708be44aa1e2c419014a1bda1e1c2010b8e076c2d190ee80f301e407943bd845a495a1d1c36b01e5054e54d88fc80ef03e439a83a5048201dc81585b682a30af405683e90b8e27bc0a9815113e6112424c83c486a70df41a3d17701e5024635386a301210ce69178f3685eb3484689829b19a50bc6767829f1e810b9e0878aec851b08f40e885370b690a1e77786a71df509ce2e383e5075e2a543ce84910ec20f0a0bbc10f04223022079c17701e629920bbc0f3077a0a1c1398b85056e0b9c8bd8176850f03cc1398b85077a020c0ad8b83267617aa139c0f304e60b9c079825f04262e0a139c15f12c905de2f5815712c9058e21d90fa81e703cc0bb890081e7058c0bb80f3050e29a40f48a67077a09cc51a8203068d0a1e0bb8273077a404417a427381e629040bbc0f306a60ef40bb855b04e60bc4143825f02ae09cc0bb83bd218227da143c28704be25a2143c3bd218205da00ec01d06ed09ce0bb83bd049b0aec102820a82ef0b9c041815b077a09340bb820302be109c4b3424d881e0b9a0bbc40b05cd058e0af82e681e70ef4079816302ee0c64173815b02be4cec4744177850e267407983bd02c60a0c23c827305ce09341d1416382ee1034087817701e60f7c173811f08e6058c1de828d055a3cac733833914b90f7e0418a6682ef0ef407983df02b6020c4fa81770f350f7e07983bd05ce0d6610288ba82ef080c57940f3894603cc0bb825f12cd0a9e15b864a82ef03cc480817701e6130a0bbc0f307be0d6421740f389460f7c1de82e701e6084c12683e081e7128c0798a2107be0ef41738a6715e60af415340f389460f7c17382b107c205dc2e0915714ce2bcc2e380f30b5e2dc41f7864b09890f861de82e7042628d40ab8203133a0a0c16e874520da091487d8a5d07d216bc079417789460ac40bb86b707be0b9c5338af3054f055c4fa810b0c9611cc36583ef01e616bc5b8417789460f7c1de82e707c20a9c2798203146a2bcc0bb864b138513ce25183230b2e0f7c17385ed0f4641b487d825f098b055c4fa42a787de0fa4079825f054e2dc21f0c4a307be0ef41738213146a080c1f083ef07d2297415380f287bf057c480808312ce0f7c261c92b077a080c59644a38946057c4b444a3894629a41de82e704262e1c04287710ef610cc7f68b7c894727dc0ad815706b325a40bb835912cd0f8633c832307c24d72217c2e7133a084c4fb825f13e905de14786b702ed103e0af8130881b0a1c4ce440b82be24aa1efc15b02610bc617889f4877b043c4a6810f149a043c1de82e704262d142198b3f1fda1dec3b8815710010b1e1be8105058e007c17f8b42879b12f431943bf86fa0fd40af86b924561edc2288778877b043c0af894c87431ae42dc43658aa6381a1acc2e7042624021a9c06712790d1e00d82f582ae2672178c15712cd0b9e1738b8105e2097c5bf42f1821e143c53186e116810b9e4b1810f1682298c0ab87bf13e10b8e156889d040640b216fc4ad05f50b267ca8d8b072a3e32146c28d04e6298a146c0f314ca0fa41468a67086629848db82ad0f0e1d1c4808157109e2672146c273049a298c2388287133a0a0c1d1428782ae240213cc10f0d8a0132139c15f1201093615a8a3481e7257c079815f16e503ce52f80f316f20c641268b7681e7097c079424d84e609344af4273821e2db459e825f16f23cac5ba424d849a1f245bc424d821e050459e82b7212a055c4f642438c72)) (q (ReplayFast.packedGroup 6 0x64e0ec853302a506460b087370eb63d620bbc3f9001505960b087310141057614b8e0482b3057c00541318c6619e417d412382461a7409881591ced056e2e6859d0b6d05660d981a11ca904ee19f8ef082633d147a3833b1e91048e7798ef506763bc2088ccb5067e396207ccd171f120cfc7cc408f844a08ac132873680f70dac1c380f280ef3e241ca8d8880470cfc079400b801604440ae8023024604c403d87c506ee0ff417587c104263fb4481890b0efe01dc3e1875701e60fac22390f280ef04440ae802300f6002c091813105d6084c3e287c107fa134c14082670cf60a2403b407b8276048c09880f9003e04441fe800b03220574140807b051203941088249004a023c776413b824604c407c811107fa057403d8289074a03cc1088571050209242b18ee880f7048c098800b0f8a0ddc07c811107fa008c0ae828100f606da099c22705f5048e08f802302b1045e82092fc804704440ae800b09b6008c3ef8191002e1fda011c0230809044612f800a812344bc079407f8aa6076203dc5ff0b31002e048807f11fa044403d800b267602140ae87710ef608e408b407f80fe044403d827525de002a03fc11100f6002c8088909010601fa088c131022204cc0ae411182460442099c0f9022210cc1bb8133028641f409d4133822210cc1bb848d0c720a542898091026604ea0a9c1d91c92074209dc46700f6002c15682a9162204de1568e66826703e483e801f108e12ac0bc86c3004904460ad890901222514005807b02220ab45c882d8822f020c4a240918122020c0488159051e045c246863d086603e456e8377059604cc09b817d20e248c41088bfb049204ea09bc07b0016024421983771fda1df467a882c8267002c048843306ee12f40ac80f900f6242415682b7026617fc5c886888267045c56e828f091a18f40be9071157e48c4099835502c90246048813102b604dc0ae807b001624240a982ad056e050414087ac826f057404881310247056c0a9807b001612e423881228123047c0ac807f80f601fc005407b826e05740bb815b02621bcc375800b012201ec38540918c8a1bcc0a0800b0cee04dc0ae817702b604c423c810b0dd6024439184c50586443c382842506ee125407983c70d960fd426082c682ef04dc0ae86f304261bea09bc083026e195437d863901221bcc391800b02b227ac24680f90ef641f43b884ab229a1c2c08b828f02721b0c1208a01088904de04186fb0de604dc38584330e6504de041800b0c72024426886f30e4604dc08b848d051e05dc7f484ef07e610742e7801282ef045c0a086eb0df612e4079819308de48843bf8757098a0b0c07c813900ca45cc2b08348826f1bcc041800b0df604c48bd82c3098902463798091026e1d3c0418608826f1be400b84db0c11024637c86f30122057400b815d04261bca048c00b0df212fc31c80830df60244385843305160ddc2338677026e123437589eb19761ac43c0879f0492085a09bc6f301061bec098878b0989024604186fb08660ddc8db877b0ee24534379401d85164b6a005c2b9026204dc4c8800b12961bb4048898d08660074487413785220572024d0b521f5002e3768091121e263449c82bd03fe002c0988021821611cc13f928e801704dc0ae89390dda07fc48782bd012219144c68815022e1234147899102ee05444bf828f091a045c32280e501f210cc3b5824306ee1b6c7f686a30ef61dc454b80a70042002c02491a68043084417285b304d20084255817905c10ae608f81590123020c0484293865203ca09bc649012204da148c15b026d099e47e890b1206157c14841b7836e23f44858b07121106de85d8fed0ab61dfc4a387730ca1054e2ff8159215e0ddc30281378526243a093cfe901e501fe09387df055a01fc47d91d9056a0844777412782ba056c99d81308123056c098815d024e1bb203fc15d02b604c4011809100fe049e4878b0f165901fe048815d0046049c0ad813105060ac403f8645026e0ddc99d91d9055a40b4969413782ba056c0988283267623ec8ec82ad05c60b5c4818741092a1dcc3e192d1087901fe0ad81312676131c0ad8131026e0ddc23d807e826f0a0c99d8152824f056c098890b26762642048c0230dda0ac40ae815b026211e426d86f30eaa042c048875907fe1a9c277838b04ce1c14383900b212220e41e683768123056c09886f30216131437584c701e60f1c36583f506fa02449158451202e4ba4093407b80f603cc3de892e80f7056c09884c709063d5485688348047008c26d83a10ea9008e01191d90046057426d807b0742112a03dc4db0406005c1d0892c80472b8403d85330b2e17fc35c82b102b604c40ae82b90b8206dc37586f3098a042c1a286cb00460bfc1df80f30c2a1be42ae837707da04dc234434582821bac1e3815501e61d6437c42b98cf21cd20dbc15b02620ac40db890b021624d433c86b9098e1aac15c84830da61d6448b897b12e20f748e542b9856206dc485815b026205749d480f2836f056c098815d050611e4263807b0b2e2b842ff86b908720b7431787410e8640043b9879f0b8210f42f6855d07ba42ac079415d8e9e203c0db815d02b604c415c890d126e042c65f87090ee21d8c39e914113262b8435c86790cf6189c9ae82ff12fa0f1c8fa80f30eb225ca15cc949121a) (q (ReplayFast.packedGroup 6 0x32c0ab805707ee10041ee800102be0e240c6813719c232d46378cc7190a32440448003006607b4027809f0dc6036c81d8cd9061a089c67541378e7e03cc23792110efe1d5c84881bf0bd604dc373849121d6042c0d99102826f11bc2cb87cf0216154c09b8a8a837f03cc908877f0eae11bc2b08205040243ac370418d8026055c0af840101e60fdc1ee817b031a01b4102820109850636079817b0b2e048c03685610c9a26920bdc06d0bd5048e23785610a7103d603681b50bce17aa033c15f0002004c2008053019602ec1d5853700ae03cc268838902960eb41dd8041046208ac0e6822501ea03b43c186a10d4606fc033873701921ebc091818d106205ec7558ee30a4235d20c6cea31dae35cc2908f3a82f708fc4188e571aaa1484726412399e633f411f8cbc8193091c0ef80c919fa06cc69040c98192364419f8d8c8193000c01486e30cb240ec7dc8aa11f5902ee29b816d09a2113c255814b008208ac11885530b4a073431980990f5e13f2040c10b25cd01f605d8f1c80bb0cfc691405781aa004a029c01301aa00040af8013080203cc0b684d102ae05e40bd80cb00ae0174029917d077225042df8093094e0dfc1188225045601f4247857101020d8489b82150c8e070a03ec4150c6e19bc33682150a9609da029c0010026032c200805702f205b426881cd01da014c03e80938e2609f203ec1790b4a0734076816d02f6105403e8093041a09dc0c48551024608c483287370e6a349c0648f06824719b41158b8a819306d47dd409382f216940e680ed02da05ec20a807d071241842a5840704ee024c337822b20ca1cdc39a8dcf1bda364c7d784eb1f7d024e0bc816d045a089c0b28737123a3c1c0cc8f5880fb05b40728361004a01f4830854b0a92018a03ec28b02da19b404981850779014e00980cb039a03b42d283a70002057c0ab840100ae0174029817b02f203cc1fb816d09a2123c2b8808101ca0d8401280bd0192026443f807c8193061492d841d0d5e44da05ec4a920ca089411584e922de018c2fd864724b502063ad8297069e342a03ec17b02f205b403e80810d9a087c14b83c104de44dc1b084630e6a153c20d40818b4a08dc0c89137037e096c20d407d82da08b4113807d032217dc205405d82f205b426881050dde1714951827d128208b430c8277083606140c8405782f605b426883ab078a1bdc11e810520ca260c39a844280a710d42d386f68027015c268801307660ed429b837f094e41dc000816d02be0e242a981cd039e017406b845308c2117420a836901e64b14029804d0246020202ec0130daa44b402b800101ae01040b6822b044a1c4c02c805b02ca09ac04788bd00cd015e268801307660ed429b837f094e1b54020912d000205b40af8553039e18cc06b82c5044a08ac389805d00b60dc40b28d990cca023c33580f28027057c02b860109a212940a583b700260e04022800102da08c4028822501ea04c43d386370c42459a009c057094a05d437b816d09a2052c1db83810e2608ac112823102ae1804022853d078a000405e80c9031a16ec1ef867f032217f40c28012831b0f0413b816504de19bc0c840c98192016c6768eed033e398a05ec4d100ae0edc0fe809d8b2608f202bc3a9008a14f41e2800102da057c26887030aa616940e780d700ae027431982c509120dc413e8241046208ac0c1838f0ce102761d487030aa6073c02b800101ae16942688389009a02746b88ced1d42000c04586df20b202f479492451cc6068c791835b031902f67508e2b0536398c78388cb04b249ba04ec3a90e06154c0e780570002035c2d284d1071202741ad80bd031a05ac2a581c50336355a0e2c0290336394432c8e9482d7011429e83c502da05ac6da418d808a14f41e2816d03e615140b5c41505fa0dc4337822b04f902f61d480450e06154c0e780570712134400080d702da02741ad804d1902335c001808b0dbe41645e6829b1a8a349c2a2801318aa14440b0409d813a34f46408cd70006022c36f9059179a3514922819d19890276022816d0336027402d827d045606c40da8f70813b06d4747408181de3b2c6ce8fd3005219647ec81a3248a3a2202bc00101ae057c022816d09a203cc8b0818d00a2041413c857104fa016c8fe8053024605ac07740539e3633b41a08f22800305b40af84d1007a0004257824100e2015c02a8053010214dc38b81cd0aa61694068814704120c1c8fe809d00a202cc0fb8f1b1e46071415680bc83ef048c7e9819d1d11048e0e282d3055a02f47678f71053e087c7a040b39cf63bec0ce8f9c8103000406884a48003000426880d1029600f40b680f5010201c4012912d07021c0c421408189a2052c082800101a21bdc0e683b4800313440a580c301a2033c01e816d02ae057c11e827b0a6e07dc0798081020a08ac38982550642458c02984a70dfa02cc00082350c660bcc09142359e9a066473d40b38456089411880b30ae20bcc11a873702c23c1c7ac81991d0902ce0798269038a0ab426e81610f662c3c059426989ba058439b8eff1cfa06647a841f782da07da000c1cd039e36f46b08ef31d32000477c8287054a089476a42678a8a0852132c36d01e50926065800a8487134c3bb4211a0b644bc8a841ff8cf21a6a09dccdd02763bd20dbceb1067e3ab20d0c0c90015) (ReplayFast.packedGroup 6 0xcf60828286866f3b6414c8efe866b14347c785db1f250cb65a4863285a318cc0af869e83cf079c16884c286530ca4602432b8bb60002190c17302e235e4190832985360a64754432182e605c4367431f8ac23dc218ecdd51ba2174c6e94317816a120414343158a96074a189c66700990c4669f85df1a750c3e37082ad16010c360fb80f2860f15140e942f39d7e179a175c1ff0b9603ca172c4e300010ace159800085c70a4c12c826e85b3091c08f42d789424cba165c27b031a03ca163c2ff07a50ace03688c907e215843bf875721222dec3e7426d86fa096a083cee90bba3d92023c1070fa2485c136804684eb45445548726849b0a4c12c83d882ef0ae40bb80d684170fc42b081d31e25058e149827a823f07dc13d406985260f6200dc06900020acc12684d308e609d412f820502c60b741ee83ef0e8242442b780e7029612bc1b28a37003629c2034d01100d22c3c1054069800240445879011056609d408f816305ba0f741f883e907de1cf43a28a7914e61dc4836837d09a20ecc7f6826900d107b60af829301e506de07992d704dd055e18b8788800306940f6850f0002055c31684b9036e17ac901877b0ee2190427c425b85260f520f6c1570106103c0f681b68017096c005425984b2002a03ac075001501c6038800a80f301e400542bb8806002a15cc3f70015035606a800a819b033400540cf819e002a068c0d1001502e605c800a816f02dc00540c38186002a062c0c50015023e158808e81f303e43154053894e014a034c0690c150aa615a82e2818f00a406340bb817616ba105c2bb041509ce100827284c706c413142a58ab2124a14ac8cb1df50a4662584a28027119c009411389a2044a015c02900550a3e28e8412803b18f400e4289866e123a143c33706410a0619b857081e70dbc079427b86ce03ca137c36901e509b618a80f284d70d5c0794269861e03ca130c31301e5096e20080f284b30fec079425586b603ca03ac07501e5094618880f2848f1594079423f8ace03ca11bc35f01e508d61ae80f280e301c4079407380e603ca104c47d01e507fe19680f283ef0cac079415f891203ca0abc00b02be07dc28781b700160adc0ab917b0bd507de0db81ed001600045d880830a1e055c2f580850ee21dec219837a83db0f2c00541b78016057c2878001151612440db85050bd608e43c3874712da28ea0dbc00115160ab424840018016057c00081ed0a1e084c12f840e800307dc0f686b70d72143c0d28001036e17ac0858213172e25dc97e400183ee1ae40d285eb0a1e07b4005821303fe000403f82b703fa00820ffc5eb021625dc0ff41f783ee42ca0ffd20325fa1f0430e8b9683ef185c313861f03ee056428741f78b7207b410988d3172e134c0e282ff161a0dd45d041ed82b2143c0fb8a6f096e07b453e80f7151211c433c841909a612440d285eb22260a0c3c3874703fe082416e81fd020a4c24170420992ea12420ffc1ed0c5229f20fbc1ed0b4e29f20f6ca3b04be2a24248897502b2143c2d68fec838b105c992411d823a34da0e0c1c10cfa06bc3c841c388ae4cc20dfc409031504d662a8134836f133c2a981fe834b055c005419f823609f206bc0d7001506563218462831b00fc0c6831f063a132c0829064831b134c0c6803f225e1c9c31381fe831b35dc897918682f7334419d8341199d050e7638ec5067a334a09bc13719d104ee1d593c2823b3f4c19f8fc281f303e46fd8e3f033e199c71340f98356065474486671cd9008e6ca8c791b360dac01140f58c8a09b206dcd691e3a0e6c78540cb8a1e1af42e3850a81770ab450b40b5891603ca052c4a30f16172204fc6230d822202035c4ab093e2fbc5f4819509bd019e12887d51c52069465540578a9215141ec405388ae02948844051816a0e8a027c16d0e25004e25a911e8003057c26880130802014c02b8001047a0144017c4f522fa0ee425384f0805b1dec3bf87870ee242443a384310bd643a48a684268003004c1d585370196055c02b805307ee10041ee800102da057c1c480670286051c0e6804f0f5e027c016806b0aa602ec6678c77192e00bc32c8d2b0d4e0a6c68e40bb8176334c6418c6d191e022435d8cd5090a06cc66440bb85360a7c05d8c7518f631ac353808d0a8231fa05dc0330cb2022c2be822701761aec64d86a7192902ee6a186a71a4901ae079838918e6332c6878c930b4a00cc32c808b01f2154435386bb042a34642fc8cf0805b027c3d780f3071201ac0db80bb067e00b46f38d850cb2022c07c86bb0d4e3e6c1138ab4817706d47c2406b81e605ec04f87af0b2e0e2405d806b00da08142d7406b81e648443c0879f00d606d407a8ec50cb2365a05dc0f302f61ebc05d85370b2e05b41c4833f0aa6169431982c501b619741138485066a017c08e8261027606c414d8f5282773a9414c824681b70cfc06d8ecd1aba377c2758dba81b700b419f80db1a9a367c03686f481b719642f387a320da232439f409f8f5e03cc09d809f02f61ebc079813b013e02ec29b816d09a20e242a985a5058a036c0c685611e15063619f8f211d3e35a43f18de4826f3c7c19f8f0e81b718cc0b6865d066a017c0bc827c813f0e246708c6f198e321464880030dc61b7c81d9059061a10ac6758ce9044e1a9c3af404f80ce07340a380130756))))) (q (q (q (ReplayFast.packedGroup 6 0x762a286a10d520c8415540038b2e094404381830712011422d841d095232240ab8bdd17d6075c0018031189e1b8c39a8161206a2fb43688c6918c643f400e8c5682af09a40d2845704a200041818633023203cc06780710152055c145926702c21cdc22c8c4d17ce427a0abc63301ce13f42ff815724a6224a0abc4ab0952000420f80fb02ae00040ae8013142e1cfc308827f182105765828ba51502182c50882030041055e15681570c761a4c8bd844882af19dc0ab876f08da16ba08cc41d180e199c1238657042903f619081610e9a03f200cc269028e06940218087108614d41b2815909a20114227845108aa057c12a8ad505a203940d0831b01da0064049816f0381006600c82770556140c08c818502b90666021833c83230a7c79a418389a2169423b40bf85ca00fc0bd80e5058a02fc3518182830f0b1435f417b8a6a14bc17240ff8a6a03fa0bbc583070505d61578c9f05aa382209dc1871ee903fe20c91e91911021e043800b008a03fc12c80d503a2025c0ec8b03001a051409d867910f1021e06a80450b7a07640e885350b12021c00681c682d738dc7dd81af1a4d0456258873481ff03540ec853502a503ee19a850d0bca17747cc40e58c06000202cc16100b101ce12087e680b30cb41a0404581ca01648a8853d008a021c039805922a2039407f853d008a05b4459811504f901ce0b68073048203ea072c05903c20392096c12d1d55039602c9151020a056429e8045116605b413e88c10a7a011404381ff22a2082410883c50c66064402dc6450236118a02cc159034a011429e83c502da22cc0ba81cf039a16942a983a9075606640bb80d700b218cc16283e506e209f4120822b046212cc0ee867080b305d41d581cf02da01140d2853d116607340cc817701ae00042d2804d01ca016c115821f052e09f41a08f3f052a094c02c85e504d60bc2072c53d008a22cc0b683e5082a0834123816a80b705d40b68045034a14f445981cd033205dc02683ab0aa6073c0d8805b01ca0a520bbcb2700e203b404940e582da00040c8873f01ca0fa40bb8201061d016e0d28175039e066429e804511660f140b6822504fa052c038817b0322016c02c8219083626143a441b18a7a0114459816d1e363cfc7b58f95036208943ad8a9901de052c12e8235017d06660ba80010756154c0e681cf034a011429e816d050e10cc31982810c060a1410f8191063e086420d855105fe099c78d81991d11099e1f883e704ce280c5ce913b15fd0a160008f3f052a0fc439f426787e20f9c05d8285173905d629e804511660f14133823d0542002c000828702ea169c21984b10c660a044c18694854308f42c9884284cf14f402288b302da07240d080d5019e03b430084a51086024c0ba907d06fe0a1c1158231044a07fc2b482a104ee0f040b280f30bfa0d04133832c854314f41e285bb01e6114c23f85fd0262496c1a085510e6909ae02283c51409092e39a834083bb091c155417b8016035c0e784a4827339cc777819b1a190456022853d062e045485880ff045a04e20a1c071012504b614f829b1e59033632d9024804f03346648143025a34140e6806718e20334664812d1a0a0734651814319b600040138d070bba3404685817b1a12149c93c8249190d05ee29586910cb6054c15d8632825b050c66d812d0001050e12580cd19920c6c68281c9000217542ef8d0702f6340a096c5d70bc2341c0138d02819b03340968cfb05360a7c67e839319dd04b609680cd004e1d22096c0cd0542340c0a182a11a06077468280cd037203c467d8d090d0615142bd853118e2074c04584c919fe09ac09642a183ba341400085df0497035468041dd819a073c6388ca3011600c404d86e3206a2fb468481430da2340a0a1c85f1a15033668380cd1a02050c00085d50bb2341468181cf0495050e0668d0103ba341a066cd07019a336c0dc8c7103a2022c5e687210dca026c0018033071233fc1a6832b1a05033668381b9019a0004643814318e2023439086e50136000c01880330712328c67f81cf069a34142e98d028497092c0dc8bbf18e203c4045852b013616ec36f91cf1971092e651803118e1077666d81bb8bba00020bdcca31a0a148c2a2901518e200c412587150dca05ec64383cf1a020e5c001417b98e22af4682402799b631c40138d05047a07640dd817b1a0106ee298854510aa321c04481bb069a33fc0e984868377074c0054027804e0d546434027869e160c2a2802705721742013ccdb18e2009c00186df20b21b8c81d903501120d3c2958545054233240e881dd069a06ec67f84ed0066074c18442a18a560bcc7104027869e0004295859718e217041c48e2106aa321c01386e3206a0a84179d043194600c45f68d090d22342a150ccdb18e20e2401386df20b202241ee8cfb0ab22ef45e08cc903a207741a681bb05420a8c67f858107320bca1aac6d7069d009e93b870119fe009c3dd434f81ae342c35385c319fa33ec0e6829b199105ee2f18000825b3424680817b1a0a147c67d8683069e328c298812d18e233241cb857b0ae6000a1a7cd011a1205ec6828c71072e00c47bb417b863633240e78c711946022c9454143990e33242158d0680a30e8c0a1807b053601420a1c17b02850d2674e8ef3053e3b621a2cd0d067e3de21a0c3291af1) (ReplayFast.packedGroup 6 0x354068801d05720aec0ec81d10b4a15e43ba80a9155a0ac4162844309ca061c35984a90aaa019c334813a803b000c043800b003a16a430f8280803b0074016823d09a2000c043802e805b000c12480d1034a00fc00e84d10572002c15d81cd0b4a03b4026814b045601040e685970a6205b400083dd044a047c18a808f02ca028409c8081025a1cfc1699211040200b4279404d800600fc0e6824901a20074298816d09a20aec00584ab0962051c31f830703a6140c2a485b10166018c0cf902b00b100fe00180d509a200fc25584b105c100fe00180d1007e0764295800b062a2eda01fc003057618cc333803f03b2000c0e88bff0a9603441d385970ab2000415d800b009a42dc131872517690136254873f00d500fe00182bb0c66199433380d1034a07440ec858903ca039c15c852b0b2e02a42ac800100160f741d682ab0d46152c2a481950212150c01f873f010100fe23790b724221dfc3c090910f3e179c13186ff004e04940f3401d81aa000a00cc0b500f209ba001c4d100060062003c0f9000d000e01f80bf039e15e42a985970006007400081fd03a6152486a8159034a02042a580cf009a0bb42a1408181020f9c1f880510d7902fe001801d007e00040fe81a502b206844d785530b2e02fc1f383f114061af453a80510e9502fe04085611f1d020604082ad01761af424c83c90a1502ee25c88208103020409180508103168c30882730c61000e01f800304a20ed42958035819e0e8a001c4d1000600661db81dd0769000e0ac801d007e13442a98003076641bc1bf80cf07460064319832d0cb60bb408381610cae254c20d40198e6a0c842724003875209842a9801d007e033c00183e50c66095426880450032052c8328115083e05aa00fd285112a2a5a001c03f003a0d4c0d281a1019e000c0738553003a4194644801f04d209840c18045006a05bc16283e0806b00d422e8731058a0cb407e40358d5a1ad4319816100270a2c11d8233019a059a001c26904c20c0c2a981fd008a0c6c00180ed002609e431c83e106a20c4c2a14013800200d4156805100262c145cd81511501014615680bb150e09fc0404035806a014435e863b0176189424c850b019602b42369193191a06ac6d74051802611242bf909d0d2500d630880130c15007600e803f09a200d4270837d076614d4183805b24a60c6c02280cf03821a9c060403589a2432401a850900a2151462a858d0429014601a84d100a202fc0cc814a817f00fc05f80cf0d4e05142528aab039e04bc060c35103960a6c0ba40bf807e033c0288183008a17442a881c080a300fc1da81cf063604bc06780510d4e070201fc0e50daa13441d9837d018200fc253814720de162c2a2801d017e0564000815701ea1a9c0a1811907ce0fc435e820315fd03d615086d50456073426883b3094e41bc2c585510a8a000405480f5044a1cdc2b0833882af02fc1bc41438d163c8a060c0c10076035a08cc5611fa5039601f82a10b0601140e881e5007e0a842bc8147008600748a28286817f00fc1508579001a44b400f833d003900fe01f8119000202fc226800d225a15e419e80e4817f00fc08c8001089a0de402281cd017d047e20a85470ad5046600f86d5008a0de201fc1590152134401f823d03a2154c02286d5076644b4837804106fa0cb408c80d7044a490c11581648233056411e8553065a0744054805584560104389822500aa059201fc18309a2079401f85930765041e0af82d8807f051c0c1815902f6010c02281d900fe0ea4319833d0152134401f8247023244d40c340e5807e000422680e5020e08dc089cab101ad041e01f8001089a14ac0c180a920de0b0207dc205000103960e880450daa02fe8378225049500fe0ac80e5017e0b9401f855302b2113c22b800304f50396172855301ca01c40ff80f302be18ca05fc07504c20e8a01fc0a909a20904172855302b203941dd80b320de094431982c50556057c01f81f70276155a059c0a909a2044c049403f803a0b942a981590c72000407d843302be02a426886710bfe184c0c1841b061a047c01f807104fa039c1148003017e02cc0838be500021cfc1698789040215fa083c00103660cdc2ec8edd05323c12059c0fb0166041c77182991da5041e2f28f688167041c7b7405b866202e41ea401d801613440ab801d0daa0ecc896906f028e129c2c58545074600ec0a1401d82b208342a9801d089e000a00ec20d04d2098402d86990d42094400e907d02ba01140ab800100160aac0d88551061a033c05982991136224c1108f410bca3b7a02dc15d04c2055c12081b10e6e07fc02d415d841a154c0ac815f0c66057425881d70361057611a820d0aa605640af82790c660954022826904c2055c005907d0d3208640d0831b02ba09b407682b1025e0ca413b872c84331a6402281d10b22035a106c26102ae002c26883b70c02129425383810b1615342a28551012601c417582770342078602281d883bb01142c980f08363055c005826109a206c412084b1094a01c402282e1034209b462a812f0a8a09dc18641b182ae002c13084d103620edc30083810b26162c11e81f70a8a15440d080cf01e609dc04941b184a209a41308699003a1a84022800b02ba170c0e8826d155a1aa404f415d819e1aa40b54157801602a486481a104d9)) (q (ReplayFast.packedGroup 6 0x13340828209020e01347fa81750efd05ae33b84bf02861a143e6906d0a1603b498991b71fea11944ea863482a309c4154814584c609c40d28a3925de271a021c143092d00ee021803b074504760a3814904a503f618680e101e6115c0df402d80e200b207cc259068d011e07e852d01f20a0488d92b30ad613ec1048419099a151c2a48ad9008e118c0d2819f052d03f60ac80f9034a0a5c07e8633045a08bc83281d702d6093c0e040f9845a0a2c32f86610cc603e407e8f75038103f611680cf032503e61178c8881eb14cc09f4095847a0764022879510de02541508fcb0a62051407a8fcc812b0764022886f0f2a08f404a8da702a205146d08da90a6203d612b830704b102560ec80450f6221bc3ca839b01a21e5c04a81b51fbd0256298819b0b763a4a01cc11d0745001601881a900720334038803101a20cac0e680051c7a494c0ce8dfa80730334018832b039a0c6c002803901ae492c71e40398062073418d825900722ab467b4039865606d46574031839a0c6c00280311c2a021c709803919420cfc12c80970492021c7098ca11c3a005470d8d4f17d236ac45386e320761e346ed82a5012a03160a4887e812b387470786a30442384414c8e0a80730c6c01881cd000a034470a403180620c6c0028d67035e03446374031863600140188039035e338a01cc0390062022418d81af0492321201cc51d251100c628e9279000a0c6c55880d11b8100563488192800b03f40028015063616240e6803105d23594709851d24f2030c6df4031802a073418d80fd01ea0f7406b924b1c3206bc674401581fa001407c801503c23c3200ac1c901f200546a880cf035e31f200ac039002a147493c4015819e072401880f90ab2005404a4039839203e401c81a11b5900e607c81af0342033c645403181ea03e41ee85591b460abc28e92791bb203140d782ca800b156418183dd06760e8c067800501f203f428d833b06c635aa002c33b0a3603f407a831b06c635b407e81cd0636146c19d83631a9e00e46b0803105d61a043538d630f5224c429f870f022a1ba492582b5056e00146a340319ae23874018830a85d7080c19d83dd249631542c9825a85d3063429a813e85cb14d438d8195068d04362e08373068d03fe773810d1de502ee2698323038a165c2e080e4800302ec0004003800603fa16cc00324bd09d6001827481a7034c000420b8416000216ac31d00010b46417800085970c4400042c580060b2a0dbc003036d08460018210831b000c0c641938006064a160c3430001054e001815282b7000c0ad8000851b000c14640538006014a15dc3c300010ae61ac8000827b04f400042a985520002157c52500010a863398000853f000c28c4295800613fa147c0031c950a1e00182f8841f000c1074245848a0002142c6b10001075600181d483b7076c000427b80062cea13cc3af0001085e10b800084ef2a54000427395e20002137c00323cd09b61a5800084d72084000426989360002133c0030ea60002131cf2b00010986001930e84bb21f4000425380061452128c0032629092e8a080008483000c8a540978006025a11bc651000108d646480008463166c000421f8db2000210cd35b000108369cf8000840b4e6c000420380063692100d201000105560aa800083cf11ac00041e5800647ba0eec0030e55072e00182e88367000c99e41b180063d720d5c9610001069e9658000833322740004195800638820c3ccb7000106168f980008307000c8f4417ba32e00020bac475000105be811800082cb000c33a415d8abe00020abc5d3000105462f08000828b175c00041438b3a000209fc0030b6904ee00189f88273000c5c9412f80062e62096c003172904960018a6a8247000c38e411f800629c208cc00314d9045e001870c822b0f8c000410787da000207ec5e5000103e62ef800081eb176400040ed87de0002072c5ed000103362b0800081970fc400040c9800617a2060c0030b9902fe00189fe817b000c4cf40b58b8e0002059c5ef000102c610080008143080c000409d8be2000204cc00315f10206001859e80ff000c539406b800628da02cc0590b45019e269839e809b017424c4027809a077c16980271d060cfc7a74063851e49e2030c0b90e250176001805d0e19017e11381d880bb005c20640598b6e10bc08b864080830114020826508ae1c42020c04524d20344083403f89ce1994319402d83fe099200ed1e503a5002e09f81608007000c06a800b007e01fa005c05900060354020802d010e034400e80010016017c0ef806100ba34840d38e3480bb176c02e40619f56176c7d6405f8006035402081d101a200740338775049e1e1202cc00301aa01040e880d1003a0ae455687748083000c04380d5008202748cd404d868a3df2020c5370006035405485a5058a09240e680ed0b2e00b404384d101a2007415c800b05760f741c485b1012601040b08361009a061462a821505560b044a98632809b09dc1de8063017a0ccc89b8214808302a416281df0e7e010404c8277009a02c40c3404da4221e043cf8afd00010106030805f104a02a416284430d66248433480c8807f000c04385a90aa608c44a0402d8562069400180d1003a0004005802d0ac20bd4036802f8c1e0b0c15b84c2805b00b40018087039a164c8cd402d8006) (ReplayFast.packedGroup 6 0x2bfa021c06b0002050c02680110d0200bc12085870b1214ac0ca809f008603b408a82c10179010e61e85bb0aed00be0358059013e1a040a1804d0022080c01780791f2a3bcc18d804300f649a475785771cea1a9c0f58f7a808701ac000804d00f2050c008805902a20c0c29a80430f56045a03cc06b000200bc04f8143009a0044340810701da045403c82e5017b29d413481a5140501e6035800102a2041c0af811501da00bc04f804d00f6058c03c8a7504d2280a017c06b013e050c026801102a21a0405e810701da04540af802f15fd02f6000806b028a016404f8143009a00447a38ef31f1e073c0d68e2c81473bc41ca8d60813f01ac00083dd014615640a88143009a004404f8117056203ec0358001009a050c16d809c814700040358143009a0044340809f027e16240ca80d501a2092408181450241027e0358143009a0044295853701aa03440514091947202d453a405981f60002026c2ad000100be17281628003056404881a5017e01ac0268433005e03b425b84d503fa01640a1867704d600042618693084e0aec2088467236e05040c781db0ef6127412c810c800301ac01781fd096e01640a1826b000219dc076804d08e610a40ed877d0f02170467a879f0d0a02742ff8559230a058439b864b08762d2415d84ad01f2063a02cc05900d502460358499005e07f4026843304be18ec30884110976050c33b86250a16069406085af0d7a01ac01780d503421904624870906e61e7c1eb825b0b82041c13c408380d6360c1cd8f82805f01ac01782b1010603b404881a50162130c325843a8123013412f806b010603b401782b1012210bc32581a50b6d0246041804d017a18f433b809f0002024404c400180d6050c026800102bd027e145804c81330914035409180d6050c07684b70efa1e0467a879f0d0a085c3e3408380d601340178083056202f431e850b0e7e126426c8141034a16bc08581550d7a097c3088143097e19dc32087050e1233d43cf8685030a10cc145863b0c9e0dcc048838d05821a9c6b8409180d6050c04e8217019a057a017c04d14420564035804d0192135425b80ed005e0694122877b0efa1dfc058877119ea1d5c84885a3098610ec0a186770d0a042c0a0814d0866029c2bf809909ae09b41b9818f04b2096a017c06b019203b404f802f0ab2024404e402f8192027c02680bd0c7a032c0178011023200140e8402f819200bc04fc06b01da12dc05e804d0286099c2d182c30f163054378815a805f01ac06484b7009a02f431e826b02be00bc60a8f03040604640df809e805f032402680bd0c7a00bc0be86f104c2307a017c06b053a03b425b802f08e6486c02c877d19ea110402640cb80d603b405e804d013a307478087a30de200bc83692fc819301ac02680bd0c7a1894308873f02863c0c08c8117051614ac3638f00817b013406480bd02c2076408b852b02fe1cdc04f40c982c202f4064878503a1032605e804d144207440a981d90e6e00142958e7e817b01ac02680c9017a0584510811f03aa050c06585a2823f032405e804d0c72058451081190e6e3a0208cc53703c9045e31c8116817b013431c80bd0a6e058408bca2103c903de0f781f91b6d02f6035804d01061cec07680f7023246dc3c0879f0ef61dc425d814f022e02f4279914d087502f603580ed009a02c40c080e5013a09ac2e080b50ab202f436241198afe0604329411780d6050c0ea81810b4503de219804c819702c415f8e5681931e140c48501009a097c14640c180d602b40d540bf84be013201ac0d50069024604887a2817b096412680c303d9029603580ed096e057c149824d01e601fe2e0807e80bb01ac9718f14809b01ac02e914f00990176035804d02b2017407681a501490136251806b02b20694213804d01da12dc7fa87810f3e1dfc3b98151085e02f42ff817a817b10ec26986790d36165c0b540a580d612dc05240a1894e0b1a04cc76900d502468368244810315b430d82fa80ff1564139406b80d6056404080c904be0a1a035c07f00d6056408c407f80d601fc0ac81a5027501fe035808102b204b412f8139165a028404c406b817a01ac03f8081010a1dc43bd8fed161e04945968433025d01fe03580bd054e0214065877101221dec7f6812480d702f4040807f017e04947f687870e8e097c08f806b0506028415a82dc817f020403f84d3017a03dc08f82830462024205ec0bd09b6069414f40bd8102069412f80be8103045c04081a5017a056408c82390f0e1d1c06040bd817a045e0d28081055a1d4404082b902b204ea060c24b00d5020604081a5018102060ac81170972048c901877b0ee2190404040679f922464033828f25c10546340863302a2064c0ba82ad1e9905d60c98175034a09fc1374193809a05d613180ed097e05d40d280a5814a0b9a0bac319097e03b40ba8ff50efa33d40a881430d0219dc0cc86850bfe1ce42668105036105d651e8175094609143c38747049505d60a180ed097e3fd43c0879f02d702c40ae809c82a31a0402384bf02a205ac02680ed032605d431a90af014905d6340815102d6064c02680ed008e12fc0ba84490f1606943494193809a19dc0c986050509064e25f840d01da0694052416b8d020544023816b0326181417341938d02011c0a882e70afe05d625f827113aa))) (q (q (ReplayFast.packedGroup 6 0x80403540a382aa01aa050c1e700d5005e00b806a812702ac035408ba5ce0002040d299000101fe1cd806a80f30c140354077872201aa03ac39900d501c625b806a80d300bc467406584fe0002030c2830001017615b800080b704540354057820e01aa02ac0ed00d5013e0178b9e809b00bc5d24043805e282201fc02f135500f601789cc807700bc50b4039856a0002012c2bd0001007616e8000803300bc5854015805e2a1a002c6170b9e0872001c003034201ac000802f003a056400a8005150e03b400181fd049a17040d280cf048a26ac3c084730f3e02941068a8c800b0014001801d0526006416282090342096c16b816504a20b7a00cc00303420062002c00303420014001801d006a006600e824d04be241c967808a800b00bc035801d0526006400181fd02b2005454389ab096e03b423981a1006a01fc126400380d600bc0008159002a00e40018a8701da07640e88153000a14ac07d8f128007000401c80a9003a05642698003007601c403a80c304fa093412d84a7070a009406e80df00b603ec026403b8072076408981d0807302a400e8039042200ec06b83a305c602dc05c853102be1c4c16b903f01f100ee269801d007a01c4061805d04b500e6035802f000200740ac8293002a2a1c25b8045003226ac01c80650186096c13f812905ad00e6035802f0002007400a8159150e03b41d182e3007e2c3c78d401d803a01dc00e80390152074c0308307065e02dc05c83d30e260b5a01cc52b0a62076200ec06b005e041c00a81fd003a170401c8559060e14ac0ac80b30f4641b481e8a870116470201cc01d002a170401c806b03fa041c0668fcf1b3605640d280cf073a010c13b89a4807301ac0fe81070b2e05640d280cf01ca1e8c836903d0086269200ec06b020e03240d083d906620cbc01c81cf0316007406780e0807306841eb838507b20cbc198803903160b5c067804f01a500e60d083d7095a12841ec832508a200bc0358559002a01841408c5b02b202045438a81207a40741f5401d88be1144295801c802b005401c80570a5600ec01c805500ae0054034852b0d4e045c81f4057802a05640d0802f000201ac00a803900aa015c04580790ab207f408385c101661e8c836903d0d4e2c2c15e807b0a5e0182045c6790125015e01c80150342015c1eb84ad01160bec0a7800e811700540d083d705ae00e41ec83850662056402a863305da196c32b871280f3005403c8069834201a203cc015034200e403c805504b6128425684af0126022c0a5409390be0bea045c1590c6600fc11f865b01260b8a02ac06b0072005402a81070342093412d82d7011621bc297825502ca024e4ea8182811714ac0ca825f120d015603580151b3a01547e1886f039e0c6c71f8ecb0a52022c944405580aa00e429780150342096c16b81050305015601c852f002a00ee0d08060807301ac00a80550076041c0678d3700723f4c02281af1c7d00ee017806b00f20e8c181829301e608240f6815900aa00548a781a104b60b5c073803b051e09ec5d480ed222d015600a805502b20a4c03c81ed01e60e8c10481a104b60b5c0b28251026101e6067801480ab056403580150342453c0d2810703fa0154049825f00f22852049c02f00d6041c50b8079896e08d423780cd04ee09ac3bf8d9b0b820e6c3ab91d707b1015600a80cf008701ac08380cd00da34ba00ac04300aa0054035802f0002041c0ec81d10b1200141208b0f1e25005602181d903a2015400a8ab100d607642b6810703a2001406b818d00c238e46cd80631ba100560358001020e076400a80fb1e350156054805501ae096c0388075094201761c2809280b70764054801500b618cc352812680b715b43c182fe80ab010c2e1404d90ea01aa001c1d903a21624054800305d20b9406b80b70172013417782508087011402a82d7008603e412d80c305c60e8c0af81f280870004035815900aa0b5c02d9065191202a4083805d048600f407780d7014e2a5c38487710f3e1dec122873f1e12359c19f804280bb01ac000810700f20c1407d806b005e041c78d8d670c66017495285370406082c5d24079805e00045878f0880ef01ac000810701f60334789406180ae074a02ac00100d6015403c822b00c206ec03b82cf05a602841ca8f4f0d4e3d82050cd750d4e35f203bc00100d601dc35382b71ef20e546c0406180d6015411580a100c2028a050d01300d50186000806b00aa01e408380a9059a02840308efc8143000403582cd00aa01e408380a9072a358c030c6a7058201a41c2806080f3000403582c9045601e4169887280f32f84035405580d6000402a8f1b05920b4c1158f6a80ab02f429b8149028e02a403c80bf01421a3c06484b3070a018402a80d68193115c43840a1823a06cc22b80a0817f00040e682b71ef63aec112819080f3000405e80790d4e02fc15b8f7a817f000416782d304563d4203cc06b000207347848ef31832359c74e803307320e44045809b0dbe416403c8f1704561a9c07f4079885601e205ec09f000201ac04182d30456043a041c0830021027e02e8d6680f701ac7d48fb30736363a03cc00109b2050454b82a322290136269906505c1010e1cd809c805f0564000806b02861a04026801100b200bc2ac852b048206542c3804304ba01ac07681150582) (ReplayFast.packedGroup 6 0x5cc33c825f0012002c1e885f30e6e05843ad82970312065a005c0010cf2001c004825f02e60bec07882290762088c0078f6d0b1e038c0678aa50e32059a004c001039e04ca003c00102e619e400383d100be0bea003c00103d2001c56984d30cf20b840d280010eb60a5c0e68227026200ba003c1a50002001411e81d10ada1684108875b052e08943c98437040e01647758c0f1dca357c74b8de11dd2108c03a807702ba3b8414d82a3189229fa002c001000a1ae40d28007132e02c4004800b00ce2682005c0b5001500260008007034a269402a8009135201c47fa877f0ee608642cb81310bfe05bc049827103ba268a005c001000e069400286b9134a015400489a900e23fd43c0879f015500160028007034a268400581591349002e00081a5000e0c8c2cb805b001226a40388ff50f021e7c0708996800b000400381a51036134c33c8323038a001434b400984be0002003c1a5000202e4003825f1395001e00080090006096400381a501321e1c3a380a704e200943bf875700e201540a091730172077412f8a0f019a0322004c001000e069404c80cb01621e043cf8055105602ec35b8213140d001e0d2800102b2097c137400182b2002400080ef000d000600080188013069401e80018002165c004802502b202c40038057034a002c043804501e206e40068327016a02b40fd400d8006013c0108042801706940008597001200940ac80b1000e015c0058003005a01ec05f81a1019e1a9c006855905da087c06f806500850036001800700ae0b5401180ad01f201b4021400b834a00042cb8009004a0564058800705b2035434680d1003e003401d801101b6002c0ef40118c66001c32d8865009a01e40368ce0801b165c0ec80b1000e015c038846f016e09c4006855904e617040e1863f10c601fc6df81f91cb100362cb800701b6009c005c1570d4e04da000c0b1000e0004038826a8003000400480b102b203040278003010e002401281590162001c06a81a50d1a034460f801f1e06076403e86a70c7e078a000c0090162056406080070002000c043800b018603540d2868d00a2074414685370b06070c08e92a5009a01e46df8e9b03ea3c3a005c0b1000e015c0ac807123161e043cf80e5034e002406080010b8202c40188003010e080c0ac800701aa069434680d1051a2e240e180f702ee18cc0888451037d00060128007009e01c48c5877b0ee20694000400982b2001c00a81a501de00fa003c1590012019c03580d50342033c0038d9d1bae34dc014804b114e1b8c81a86dd018e3dac0238fdb17da38fc0e58045017d001e00480cf01aa18cc0af800b001a001c0808251036e00d422b823f0239001e033800901aa18cc0af800b039e080c067806b191206fc008800704650046004800b00ce18cc0af81cf019e035403582ed01f900362198632801718cc006843300150036319815f0012033c06a806700d61a9c00681c9008a035c041829b00f50036078813504ae0c32005c63302be0024067800b001a05e408080f120ca32241968633038e058428081bf0025002e319863902be002406780d500ce01ac0db845f08ae07dc8958011028e05240058171012e12cc35182ab060208fc07982d0801703c40478045044a08ac005807a8023002406a863302be033c0db81ff03ee18e40d0906505ae0cb400880f10b2a16ac0b682fd042a01cc10d816080230724095823b04ea196c01a400981ba0694008859700ce01ac0048559013a1e743d1877120da026400a804f0076042c05e80188013004401b80870492034402881d1051a160c029853700c600cc6a38d6518de356408e808d05ee00ac0258169012a352438f903b0dba002430680e900dd00ce01b824901a200440438051051a160c03181d10066371c64286330346057c0208db08067004401b80870492034402881d1051a160c02985850a6e019c035808900661b8c36f903b0dba416404a8ea1198e3a6c196811d0056012c03782f70c1a0ac46ee80c7009201a407540958aea06f421581f11cc220cc06c8f0480670224453809b00663382031ce9f1b8635a467284211e3d01462c481cd0062090407a8dc31ad2018c70b40378022019c0358f1b0c6600dc2c4803104823c4a01bc6491836074402285371e1204741a48de3044e00dc78c402d83b2011404f401180220a54033806b003e18cc06e815f0c9208f404b81d9008a027c12480d1005a2f3c6b280510cb614c41238d6f055600dc0628d4880a335a4132815703ee40546b6402d82be01fc6708dbf0096229c37186dd018e3b943338f0b005a09940d181f703163962008c0dd03b201140d2801100ce01ac78a8d6b1e1a092406880331b8a339c044804b114e1b8c36f86dd0dd2031c0378051009203b401c80ae80d7015402d804e80cf0964001402f80ce01aa00fc09500d50006000802f003d03e629d806a804f009c000405180a20002079c02f0f660002077c2b30001006e00d80008043008400040498092000206dc0db00d503b6153800081c304f400040df821e01aa06ec001005e2c3a063c0c70001035e364806a81a71f3c00040cb80d60dd400040c987d601aa061c02f04f502fe437806a817b1e8400040b9a29e01aa05bd047000102160428000806f00bc01b40b3846e0002055c20d0001029e1028000814b)) (q (ReplayFast.packedGroup 3 0x69400385070a0613dc030800b0006019c17f832f0d1a0f6c25782d7228a039c050820e8017005c00580b11471002e00086790016165c00b8009000a29d40308a39007203843d287470039002e000801700120bec2ff800a800f000412f800700130f7402a805b000629d400b8b9c800f000400280070012097c33c800d01da003c10e80a910b207f4030804900722102007c0010cf20bec2ff800501321dfc3b9817b00020014076825f00b201941488048801b0014006810b00b20194045400d8002214c542842d043a083c17d85ff014a019c005c0b30f721e7c04880aa8013000433c86170a2d001e00081a5000e) (q (ReplayFast.packedGroup 2 0x1d9414482d70e26118c073810902360204524400d800a02643c0879f0f0e1d1c2cb800901da0044002800d00c2016400e4011800a165c07682b100721acc51e85c100b2061a006ca7701c228f2005c00500162a14085805d028200345ce80a316110036002800b150a021438390910216034c033400b800a) (ReplayFast.packedGroup 1 0x564000825f000206940028009000e190c283850309ee134c00580ed0132006c007877f21220034001806705fe0cbc04381c50d221a342e283db0386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31000 : (runProg 6 (evenMask 217) (s31000,get4 s31000 0) p31000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  intro h8 h16 h20 h22 h29 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4025 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1208 20),Z5036,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2088,(R Z6414 u94 94),Z2088,Z2088⟩,⟨Z2947,Z7408,Z2947,Z2947⟩⟩,⟨⟨(R Z191 u84 84),Z4492,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1431 20),(R Z5301 u79 79),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u107 Z2272 107),(R (R Z6730 u64 64) u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3158,Z7542,Z3158,Z3158⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4775 u8 8) u79 79),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5570 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6842,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3439,Z7662,Z3439,Z3439⟩⟩,⟨⟨(R u20 Z941 20),(R Z4889 u8 8),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u109 Z1925 109),Z5809,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2700 49),(R (R Z7001 u70 70) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3761,(R (R Z7775 u64 64) u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1336 90),(R (R Z5212 u22 22) u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,Z6486,Z2155,Z2155⟩,⟨(R u90 Z2987 90),Z7436,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4580,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u29 Z1474 29),(R Z5445 u22 22),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6781,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3239 127),(R Z7577 u64 64),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z579,(R (R (R Z4809 u8 8) u22 22) u120 120),Z579,Z579⟩,⟨Z1781,Z5675,Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z6858,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3524,Z7680,Z3524,Z3524⟩⟩,⟨⟨(R u20 Z998 20),(R Z4930 u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1966,(R Z5847 u120 120),Z1966,Z1966⟩,⟨(R Z2757 u22 22),(R (R Z7030 u64 64) u70 70),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3830,(R Z7792 u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4198 u79 79) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1371,(R Z5249 u79 79),Z1371,Z1371⟩,⟨(R u43 Z2216 43),(R Z6586 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),Z7479,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4676,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u29 Z1584 29),(R Z5485 u22 22),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2356 109),Z6801,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 Z3300 127),(R Z7611 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4842 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1856,Z5756,Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6880 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3616,(R Z7726 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z4969 u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2012,Z5991,Z2012,Z2012⟩,⟨Z2787,Z7112,Z2787,Z2787⟩,⟨Z3868,Z7818,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4340 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,(R Z5279 u79 79),Z1403,Z1403⟩,⟨(R u107 Z2240 107),(R Z6685 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3093,Z7509,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4736 u8 8) u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1656,(R Z5542 u87 87),Z1656,Z1656⟩,⟨(R (R Z2458 u16 16) u64 64),Z6822,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3373,(R Z7643 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4870 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1880,Z5777,Z1880,Z1880⟩,⟨(R u20 Z2647 20),(R (R Z6973 u70 70) u94 94),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3680,Z7751,Z3680,Z3680⟩⟩,⟨⟨Z1154,Z5015,Z1154,Z1154⟩,⟨Z2051,(R Z6166 u64 64),Z2051,Z2051⟩,⟨Z2853,Z7228,Z2853,Z2853⟩,⟨(R (R Z3983 u8 8) u79 79),(R Z7847 u64 64),(R (R Z3983 u8 8) u79 79),(R (R Z3983 u8 8) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4034 u8 8) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1241,Z5040,Z1241,Z1241⟩,⟨(R Z2098 u120 120),Z6434,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2970 u26 26),Z7418,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4500 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1442 90),(R (R Z5307 u79 79) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2276 107),Z6742,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3181 u64 64),(R Z7556 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z512,(R (R Z4779 u8 8) u79 79),Z512,Z512⟩,⟨Z1754,(R Z5578 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2515 113),Z6846,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7667,Z3464,Z3464⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z4894 u8 8) u120 120),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1943,Z5823,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R (R Z7006 u70 70) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3765,(R Z7779 u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1343 90),(R (R Z5217 u22 22) u79 79),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2178,Z6514,Z2178,Z2178⟩,⟨(R u90 Z2991 90),Z7448,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z315,Z4604,Z315,Z315⟩,⟨(R u29 Z1490 29),(R Z5452 u22 22),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u109 Z2323 109),Z6787,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u127 Z3252 127),(R Z7587 u64 64),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4816 u8 8) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1815 107),Z5688,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z6863,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3553,(R Z7686 u64 64),Z3553,Z3553⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4934 u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1975,Z5860,Z1975,Z1975⟩,⟨Z2769,(R (R Z7035 u64 64) u70 70),Z2769,Z2769⟩,⟨Z3845,Z7797,Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z88,(R Z4216 u79 79),Z88,Z88⟩,⟨Z1388,(R Z5255 u79 79),Z1388,Z1388⟩,⟨(R u43 Z2223 43),(R (R Z6599 u64 64) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3052,(R Z7488 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z387 80),(R Z4696 u120 120),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z5497 u22 22),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u109 Z2360 109),Z6808,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z7619,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4846 u8 8),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1862,Z5762,Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z6905 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R Z7736 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z1122,(R (R Z4975 u87 87) u120 120),Z1122,Z1122⟩,⟨Z2021,Z6014,Z2021,Z2021⟩,⟨(R Z2809 u63 63),(R Z7141 u94 94),(R Z2809 u63 63),(R Z2809 u63 63)⟩,⟨Z3876,Z7828,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4358 u22 22),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1409,(R Z5283 u79 79),Z1409,Z1409⟩,⟨(R u43 Z2244 43),(R Z6710 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3097,(R Z7522 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z463,(R Z4742 u8 8),Z463,Z463⟩,⟨(R u80 Z1661 80),(R Z5546 u87 87),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u80 Z2481 80),Z6826,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3382,Z7647,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4874 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1885,(R Z5783 u120 120),Z1885,Z1885⟩,⟨(R Z2675 u120 120),(R Z6977 u70 70),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3708,Z7756,Z3708,Z3708⟩⟩,⟨⟨Z1158,Z5019,Z1158,Z1158⟩,⟨Z2057,Z6302,Z2057,Z2057⟩,⟨(R Z2862 u64 64),(R Z7261 u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R Z4003 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4039 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5045,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6454,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2975,Z7426,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z231 65),Z4560,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1451 90),(R (R Z5421 u22 22) u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2299 45),Z6752,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3195,Z7561,Z3195,Z3195⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4799 u8 8) u22 22) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1769,Z5663,Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R Z6850 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,(R Z7672 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4899 u8 8) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1950,(R Z5828 u120 120),Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R Z7011 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3813,(R Z7783 u94 94),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1353 90),(R (R Z5223 u79 79) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2203,Z6550,Z2203,Z2203⟩,⟨(R u43 Z3002 43),(R Z7457 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z323 u8 8),Z4628,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1572,(R Z5467 u22 22),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z6792 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7600 u94 94),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4820 u8 8) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u107 Z1828 107),(R Z5698 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z6870,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3589,(R Z7701 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u20 Z1006 20),(R Z4956 u22 22),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1990,(R Z5869 u120 120),Z1990,Z1990⟩,⟨Z2779,Z7083,Z2779,Z2779⟩,⟨Z3858,Z7803,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4232 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1392,(R Z5270 u79 79),Z1392,Z1392⟩,⟨(R u107 Z2228 107),Z6630,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3075 u64 64),(R Z7500 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z397 80),Z4704,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1630,(R (R Z5503 u22 22) u120 120),Z1630,Z1630⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6812,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3324,(R Z7632 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R Z748 u16 16),(R Z4861 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1869,Z5766,Z1869,Z1869⟩,⟨(R u113 Z2614 113),(R Z6942 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3639,Z7742,Z3639,Z3639⟩⟩,⟨⟨(R (R Z1142 u70 70) u94 94),Z4996,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2035,(R Z6058 u70 70),Z2035,Z2035⟩,⟨(R (R Z2836 u87 87) u120 120),Z7158,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,⟨Z3881,Z7834,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z174,(R Z4388 u87 87),Z174,Z174⟩,⟨Z1413,(R Z5289 u79 79),Z1413,Z1413⟩,⟨(R u43 Z2248 43),(R Z6721 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3102,(R Z7530 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4746 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u80 Z1671 80),(R Z5551 u87 87),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2499 49),(R Z6830 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3412,(R Z7653 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4879 u8 8) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1889,Z5793,Z1889,Z1889⟩,⟨(R (R Z2679 u84 84) u120 120),(R (R Z6981 u64 64) u70 70),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3719,(R Z7762 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z1162,Z5024,Z1162,Z1162⟩,⟨Z2066,Z6358,Z2066,Z2066⟩,⟨(R Z2866 u64 64),Z7398,(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1284 90),(R Z5051 u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6469,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2982 90),Z7431,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z244 u70 70),Z4570,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u29 Z1467 29),(R (R Z5426 u22 22) u87 87),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2310 45),Z6758,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3208 u94 94),(R Z7569 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4805 u8 8) u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1775,Z5667,Z1775,Z1775⟩,⟨(R u49 Z2524 49),(R Z6854 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z7676,Z3500,Z3500⟩⟩,⟨⟨(R u20 Z994 20),(R Z4925 u79 79),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1961,Z5835,Z1961,Z1961⟩,⟨Z2736,(R (R Z7021 u64 64) u70 70),Z2736,Z2736⟩,⟨Z3823,(R Z7788 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5230 u79 79) u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2210 43),(R Z6566 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7474,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨Z333,Z4644,Z333,Z333⟩,⟨Z1577,(R Z5471 u22 22),Z1577,Z1577⟩,⟨(R u45 Z2332 45),Z6796,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 Z3293 127),Z7605,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z615,(R (R Z4824 u8 8) u87 87),Z615,Z615⟩,⟨Z1841,Z5705,Z1841,Z1841⟩,⟨(R u113 Z2556 113),Z6874,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3603,Z7708,Z3603,Z3603⟩⟩,⟨⟨Z1042,(R (R Z4962 u22 22) u120 120),Z1042,Z1042⟩,⟨(R Z1994 u70 70),Z5982,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2783 u120 120),(R Z7098 u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3862,Z7809,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4242 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1397,(R Z5274 u79 79),Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R Z6650 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3087,Z7505,Z3087,Z3087⟩⟩,⟨⟨Z406,(R Z4715 u120 120),Z406,Z406⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5526 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6818,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3337,Z7637,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4865 u8 8),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1876,Z5772,Z1876,Z1876⟩,⟨Z2628,(R Z6959 u70 70),Z2628,Z2628⟩,⟨Z3656,(R Z7747 u64 64),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z5000,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2047 u111 111),(R Z6078 u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2846,Z7167,Z2846,Z2846⟩,⟨(R Z3974 u8 8),(R Z7841 u64 64),(R Z3974 u8 8),(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4408 u87 87) u120 120),Z185,Z185⟩,⟨(R u20 Z1421 20),(R Z5296 u79 79),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u43 Z2252 43),(R Z6725 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R Z7535 u94 94),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (R Z4769 u8 8) u22 22) u79 79),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5561 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z6836,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,(R Z7657 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u90 Z926 90),(R Z4884 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u45 Z1904 45),Z5800,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2687 49),(R Z6995 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3756,(R Z7769 u94 94),Z3756,Z3756⟩⟩,⟨⟨Z1167,Z5031,Z1167,Z1167⟩,⟨Z2080,Z6394,Z2080,Z2080⟩,⟨(R u113 Z2928 113),Z7403,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4019 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4030 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1210,Z5037,Z1210,Z1210⟩,⟨Z2090,Z6418,Z2090,Z2090⟩,⟨Z2957,(R Z7410 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R Z192 u84 84),Z4493,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1432,(R (R Z5303 u79 79) u120 120),Z1432,Z1432⟩,⟨(R u107 Z2273 107),Z6735,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3176,Z7543,Z3176,Z3176⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4776 u8 8) u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1731,(R Z5572 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6843,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z7663,Z3460,Z3460⟩⟩,⟨⟨Z962,(R (R Z4890 u8 8) u120 120),Z962,Z962⟩,⟨(R u109 Z1930 109),(R Z5811 u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R (R Z7003 u70 70) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3762,(R Z7776 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1337 90),(R (R Z5213 u22 22) u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2175,(R Z6490 u64 64),Z2175,Z2175⟩,⟨(R u90 Z2988 90),(R Z7444 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4584,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u29 Z1475 29),(R Z5448 u22 22),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6783,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u127 Z3241 127),Z7580,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4810 u8 8) u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1782,Z5678,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z6860,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3525,(R Z7681 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z999 20),(R Z4931 u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1967,Z5854,Z1967,Z1967⟩,⟨(R Z2759 u22 22),(R Z7031 u70 70),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3831,(R (R Z7793 u64 64) u94 94),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4200 u79 79) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1383,(R Z5252 u79 79),Z1383,Z1383⟩,⟨(R u43 Z2217 43),(R Z6594 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7480,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4680 u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1586 29),(R Z5491 u22 22),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u109 Z2357 109),Z6803,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3302,Z7612,Z3302,Z3302⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4843 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1858,(R Z5757 u120 120),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6881,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3617,(R Z7729 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4970 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,(R Z5994 u94 94),Z2017,Z2017⟩,⟨Z2790,Z7113,Z2790,Z2790⟩,⟨Z3873,(R Z7822 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z139,(R Z4352 u22 22),Z139,Z139⟩,⟨Z1404,(R Z5280 u79 79),Z1404,Z1404⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6686 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3094,(R Z7511 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4737 u8 8) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u80 Z1657 80),(R Z5543 u87 87),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6823,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3375,Z7644,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),(R Z4871 u8 8),(R u80 (R Z828 u79 79) 80),(R u80 (R Z828 u79 79) 80)⟩,⟨Z1881,(R Z5779 u120 120),Z1881,Z1881⟩,⟨(R u20 Z2648 20),(R Z6974 u70 70),(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3684,(R Z7753 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z1155,Z5016,Z1155,Z1155⟩,⟨Z2052,Z6186,Z2052,Z2052⟩,⟨Z2856,Z7232,Z2856,Z2856⟩,⟨(R (R Z3984 u8 8) u79 79),(R Z7848 u64 64),(R (R Z3984 u8 8) u79 79),(R (R Z3984 u8 8) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4035 u8 8) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5042,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R Z2099 u120 120),Z6442,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2971 u26 26),Z7423,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),Z4504,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1443 90),(R (R Z5308 u79 79) u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2277 107),Z6744,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3182 u64 64),Z7557,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4780 u8 8) u79 79) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1755,(R Z5579 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z6847 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z7668,Z3465,Z3465⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4895 u8 8),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1944,(R Z5824 u120 120),Z1944,Z1944⟩,⟨(R u113 Z2718 113),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3773,(R Z7780 u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1347 90),(R (R (R Z5218 u22 22) u79 79) u120 120),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2195,Z6518,Z2195,Z2195⟩,⟨(R u90 Z2992 90),(R Z7452 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z318,(R Z4608 u120 120),Z318,Z318⟩,⟨(R u29 Z1491 29),(R Z5464 u22 22),(R u29 Z1491 29),(R u29 Z1491 29)⟩,⟨(R u109 Z2324 109),Z6788,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3255 127),Z7589,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4817 u8 8) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1818 107),Z5693,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),Z6866,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3557,(R Z7687 u64 64),Z3557,Z3557⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4935 u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1981,(R Z5863 u120 120),Z1981,Z1981⟩,⟨Z2770,Z7070,Z2770,Z2770⟩,⟨Z3847,Z7798,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4220 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1389,(R Z5256 u79 79),Z1389,Z1389⟩,⟨(R u43 Z2224 43),Z6606,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3067,(R Z7492 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u80 Z388 80),Z4698,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1625,(R (R Z5499 u22 22) u120 120),Z1625,Z1625⟩,⟨(R u109 Z2361 109),(R Z6809 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3320,(R Z7622 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4847 u8 8),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1863,Z5763,Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R Z6910 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,(R Z7737 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z1125,(R Z4976 u87 87),Z1125,Z1125⟩,⟨Z2023,Z6022,Z2023,Z2023⟩,⟨Z2810,(R Z7142 u94 94),Z2810,Z2810⟩,⟨Z3877,(R Z7829 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4359 u22 22),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1410,(R Z5286 u79 79),Z1410,Z1410⟩,⟨(R u43 Z2245 43),(R Z6713 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3099,Z7523,Z3099,Z3099⟩⟩,⟨⟨Z474,(R Z4743 u8 8),Z474,Z474⟩,⟨(R u80 Z1668 80),(R (R Z5547 u87 87) u120 120),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R Z2482 u111 111),Z6827,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3384,Z7650,Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4876 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1886,(R Z5784 u120 120),Z1886,Z1886⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6978 u70 70),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3710,(R Z7758 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z1159,Z5021,Z1159,Z1159⟩,⟨Z2060,(R Z6346 u64 64),Z2060,Z2060⟩,⟨Z2863,(R (R Z7264 u64 64) u94 94),Z2863,Z2863⟩,(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4040 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,(R Z5047 u120 120),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6458 u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u90 Z2976 90),Z7427,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u65 Z232 65),Z4564,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1452 90),(R (R Z5422 u22 22) u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2300 45),(R Z6755 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3205,(R Z7563 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4801 u8 8) u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1770,Z5664,Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R Z6851 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3493,Z7673,Z3493,Z3493⟩⟩,⟨⟨(R u20 Z991 20),(R Z4901 u8 8),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1955,Z5829,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3814,(R Z7784 u94 94),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5225 u79 79) u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2204,Z6554,Z2204,Z2204⟩,⟨(R u43 Z3007 43),(R (R Z7460 u64 64) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z324 u8 8),Z4632,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u29 Z1573 29),(R Z5468 u22 22),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6793,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7601 u94 94),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨Z605,(R (R Z4821 u8 8) u87 87),Z605,Z605⟩,⟨(R u107 Z1830 107),Z5699,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),Z6871,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3591,(R (R Z7704 u64 64) u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4957 u22 22),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1991 u70 70),(R Z5954 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2780,Z7085,Z2780,Z2780⟩,⟨Z3859,Z7804,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4234 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1393,(R Z5271 u79 79),Z1393,Z1393⟩,⟨(R u107 Z2229 107),Z6634,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3077 u64 64),Z7502,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z398,(R Z4710 u120 120),Z398,Z398⟩,⟨Z1636,(R (R Z5504 u22 22) u120 120),Z1636,Z1636⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6813,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3325,Z7633,Z3325,Z3325⟩⟩,⟨⟨(R Z749 u16 16),(R Z4862 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1870,Z5768,Z1870,Z1870⟩,⟨(R u113 Z2616 113),(R Z6947 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,Z7743,Z3641,Z3641⟩⟩,⟨⟨(R Z1143 u94 94),Z4997,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2043 u111 111),(R Z6062 u70 70),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2841,Z7159,Z2841,Z2841⟩,⟨(R Z3895 u8 8),(R Z7836 u64 64),(R Z3895 u8 8),(R Z3895 u8 8)⟩⟩⟩,⟨⟨⟨Z176,(R Z4392 u87 87),Z176,Z176⟩,⟨(R u20 Z1418 20),(R Z5290 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u43 Z2249 43),(R (R Z6722 u70 70) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3103,(R Z7531 u94 94),Z3103,Z3103⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4747 u8 8) u120 120),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1673 u94 94),(R Z5556 u87 87),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2500 49),Z6831,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3415,(R Z7654 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4880 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1890,Z5797,Z1890,Z1890⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z6984 u70 70),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3722,(R Z7765 u64 64),Z3722,Z3722⟩⟩,⟨⟨Z1163,(R Z5025 u120 120),Z1163,Z1163⟩,⟨Z2076,Z6362,Z2076,Z2076⟩,⟨Z2893,Z7399,Z2893,Z2893⟩,(R Z4015 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4054 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1296,(R Z5052 u120 120),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6470,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2983,Z7432,Z2983,Z2983⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4572,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u29 Z1468 29),(R (R (R Z5427 u22 22) u87 87) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2311 45),Z6761,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3209 u94 94),Z7571,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4806 u8 8) u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1778,(R Z5668 u120 120),Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3517,(R Z7677 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R u20 Z995 20),(R Z4927 u79 79),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1962,Z5841,Z1962,Z1962⟩,⟨Z2745,(R Z7022 u70 70),Z2745,Z2745⟩,⟨Z3825,(R Z7789 u94 94),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R Z5231 u79 79) u87 87) u120 120),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2212 43),(R Z6574 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3033 107),Z7475,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4656,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1578,(R Z5478 u22 22),Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R Z6797 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 Z3294 127),Z7606,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z618,(R Z4839 u8 8),Z618,Z618⟩,⟨Z1849,Z5753,Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6875,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,Z7709,Z3613,Z3613⟩⟩,⟨⟨(R Z1065 u22 22),(R Z4963 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R Z1995 u70 70),Z5986,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2784 u120 120),Z7102,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3863,(R Z7811 u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4244 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1398,(R Z5275 u79 79),Z1398,Z1398⟩,⟨(R u107 Z2234 107),Z6658,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3089,Z7506,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z414 1),(R Z4716 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5527 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2435,Z6819,Z2435,Z2435⟩,⟨Z3339,Z7638,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4866 u8 8),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1877,Z5774,Z1877,Z1877⟩,⟨Z2639,(R Z6965 u70 70),Z2639,Z2639⟩,⟨Z3668,Z7748,Z3668,Z3668⟩⟩,⟨⟨Z1149,Z5012,Z1149,Z1149⟩,⟨(R Z2048 u111 111),(R Z6082 u70 70),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2847,Z7190,Z2847,Z2847⟩,⟨(R Z3975 u8 8),(R Z7842 u64 64),(R Z3975 u8 8),(R Z3975 u8 8)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4412 u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1422 20),(R Z5298 u79 79),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u107 Z2269 107),(R Z6726 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3137 109),(R (R Z7538 u64 64) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4770 u8 8) u79 79) u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5562 u87 87) u120 120),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6839 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R (R Z7659 u64 64) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4885 u8 8) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1913,Z5802,Z1913,Z1913⟩,⟨(R u49 Z2688 49),(R Z6997 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3758,(R Z7770 u94 94),Z3758,Z3758⟩⟩,⟨⟨Z1172,(R Z5032 u120 120),Z1172,Z1172⟩,⟨Z2082,Z6402,Z2082,Z2082⟩,⟨(R u113 Z2930 113),Z7405,(R u113 Z2930 113),(R u113 Z2930 113)⟩,(R Z4020 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4031 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1219 20),(R Z5038 u120 120),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2093,Z6422,Z2093,Z2093⟩,⟨Z2958,Z7412,Z2958,Z2958⟩⟩,⟨⟨(R Z193 u84 84),Z4495,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z1433 20),(R Z5304 u79 79),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u107 Z2274 107),Z6736,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3179 u64 64),(R Z7545 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4777 u8 8) u79 79),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1742,(R Z5575 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6844,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z7664,Z3462,Z3462⟩⟩,⟨⟨Z982,(R Z4891 u8 8),Z982,Z982⟩,⟨(R u109 Z1931 109),(R Z5812 u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),(R (R Z7004 u70 70) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3763,(R Z7777 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4086,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1341 90),(R (R Z5214 u22 22) u79 79),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2176,Z6494,Z2176,Z2176⟩,⟨Z2989,Z7445,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z4592,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u29 Z1477 29),(R (R Z5450 u22 22) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z6784 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3242 127),Z7583,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4811 u8 8) u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1784,Z5682,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z6861,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3543,Z7682,Z3543,Z3543⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4932 u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1969,Z5855,Z1969,Z1969⟩,⟨(R Z2760 u22 22),(R Z7032 u70 70),(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3832,(R (R Z7795 u64 64) u94 94),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4206 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1385,(R Z5253 u79 79),Z1385,Z1385⟩,⟨(R u43 Z2218 43),(R (R Z6597 u64 64) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7482 u64 64),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z385,Z4684,Z385,Z385⟩,⟨Z1589,(R Z5494 u22 22),Z1589,Z1589⟩,⟨(R u109 Z2358 109),(R Z6805 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3316 u120 120),Z7613,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4844 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1859,Z5758,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z6882 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,(R Z7734 u94 94),Z3618,Z3618⟩⟩,⟨⟨(R Z1093 u93 93),(R Z4973 u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2018,Z6002,Z2018,Z2018⟩,⟨Z2793,Z7114,Z2793,Z2793⟩,⟨Z3874,Z7825,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4356 u22 22) u120 120),Z141,Z141⟩,⟨Z1407,(R (R Z5281 u79 79) u120 120),Z1407,Z1407⟩,⟨Z2242,Z6693,Z2242,Z2242⟩,⟨Z3095,Z7512,Z3095,Z3095⟩⟩,⟨⟨Z455,(R Z4739 u8 8),Z455,Z455⟩,⟨(R u80 Z1659 80),(R Z5544 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6824,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3378,Z7645,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4872 u8 8) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1882,Z5780,Z1882,Z1882⟩,⟨Z2662,(R Z6975 u70 70),Z2662,Z2662⟩,⟨Z3686,Z7754,Z3686,Z3686⟩⟩,⟨⟨Z1156,(R Z5017 u120 120),Z1156,Z1156⟩,⟨Z2054,(R Z6198 u94 94),Z2054,Z2054⟩,⟨Z2859,Z7233,Z2859,Z2859⟩,⟨(R (R Z3995 u8 8) u87 87),(R Z7850 u64 64),(R (R Z3995 u8 8) u87 87),(R (R Z3995 u8 8) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4036 u8 8) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5043 u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R Z2100 u120 120),Z6450,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2972 u26 26),Z7424,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u1 Z206 1),Z4554,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1446,(R Z5310 u79 79),Z1446,Z1446⟩,⟨(R u107 Z2278 107),Z6745,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3184 u64 64),Z7558,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4781 u8 8) u79 79),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1756,(R (R Z5581 u87 87) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z6848 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,Z7669,Z3467,Z3467⟩⟩,⟨⟨(R Z986 u84 84),(R Z4896 u8 8),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1947,Z5825,Z1947,Z1947⟩,⟨(R u113 Z2719 113),(R Z7009 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3774,(R (R Z7781 u64 64) u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1348 90),(R (R Z5219 u22 22) u79 79),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2201,(R Z6534 u94 94),Z2201,Z2201⟩,⟨Z2993,(R Z7455 u94 94),Z2993,Z2993⟩⟩,⟨⟨Z320,Z4612,Z320,Z320⟩,⟨(R u29 Z1523 29),(R Z5465 u22 22),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 Z2325 109),Z6789,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z7598 u94 94),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨Z593,(R (R Z4818 u8 8) u87 87),Z593,Z593⟩,⟨(R u107 Z1819 107),(R Z5694 u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z6868 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,Z7689,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4952 u22 22) u87 87),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1983,(R Z5864 u120 120),Z1983,Z1983⟩,⟨Z2777,Z7078,Z2777,Z2777⟩,⟨Z3848,Z7800,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4224 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1390,(R Z5268 u79 79),Z1390,Z1390⟩,⟨(R u43 Z2225 43),Z6610,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3073 u64 64),Z7493,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z389,Z4700,Z389,Z389⟩,⟨Z1626,(R Z5500 u22 22),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6810,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3321,Z7625,Z3321,Z3321⟩⟩,⟨⟨(R Z746 u16 16),(R Z4859 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1866,(R Z5764 u120 120),Z1866,Z1866⟩,⟨(R u113 Z2612 113),(R Z6912 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,(R (R Z7740 u64 64) u94 94),Z3635,Z3635⟩⟩,⟨⟨Z1128,(R Z4977 u87 87),Z1128,Z1128⟩,⟨Z2028,(R Z6050 u70 70),Z2028,Z2028⟩,⟨(R u127 Z2827 127),(R (R Z7144 u64 64) u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩,⟨Z3878,(R Z7831 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4360 u22 22),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1411,(R Z5287 u79 79),Z1411,Z1411⟩,⟨(R u43 Z2246 43),(R Z6718 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3100,Z7525,Z3100,Z3100⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4744 u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1669,(R Z5548 u87 87),Z1669,Z1669⟩,⟨(R u49 Z2491 49),(R Z6828 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3388,(R Z7651 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4877 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1887,Z5789,Z1887,Z1887⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6979 u70 70),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3712,Z7759,Z3712,Z3712⟩⟩,⟨⟨Z1160,Z5022,Z1160,Z1160⟩,⟨Z2061,Z6350,Z2061,Z2061⟩,⟨(R Z2864 u64 64),(R Z7271 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4010 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4042 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1278 u26 26),Z5048,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6462,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2978,Z7428,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z237 65),Z4566,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1455 90),(R (R Z5423 u22 22) u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2301 45),Z6756,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3206 u94 94),(R Z7565 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4803 u8 8) u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1772,Z5665,Z1772,Z1772⟩,⟨Z2522,(R Z6852 u94 94),Z2522,Z2522⟩,⟨Z3495,Z7674,Z3495,Z3495⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z4922 u22 22) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1956,Z5830,Z1956,Z1956⟩,⟨Z2731,(R Z7016 u70 70),Z2731,Z2731⟩,⟨Z3816,(R (R Z7786 u64 64) u94 94),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4108 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5226 u79 79) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2205,Z6558,Z2205,Z2205⟩,⟨(R u43 Z3009 43),Z7463,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4636 u120 120),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1574 29),(R (R Z5469 u22 22) u120 120),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 Z2330 45),Z6794,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7602 u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u80 Z608 80),(R (R (R Z4822 u8 8) u87 87) u120 120),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1833,Z5700,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z6872,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3601,Z7706,Z3601,Z3601⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4960 u22 22),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1992 u70 70),Z5974,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2781 u120 120),Z7091,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3860,Z7805,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4236 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1394,(R Z5272 u79 79),Z1394,Z1394⟩,⟨(R u107 Z2230 107),Z6637,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3078 u64 64),(R Z7503 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 Z399 80),(R Z4712 u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1646 u16 16),(R Z5506 u22 22),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6816,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3326,(R Z7634 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z750,(R Z4863 u8 8),Z750,Z750⟩,⟨Z1873,Z5769,Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R Z6951 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3653,Z7744,Z3653,Z3653⟩⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R Z4998 u120 120),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z2044 u111 111),(R (R Z6066 u70 70) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2843,Z7160,Z2843,Z2843⟩,⟨Z3934,Z7837,Z3934,Z3934⟩⟩⟩,⟨⟨⟨Z180,(R Z4400 u87 87),Z180,Z180⟩,⟨Z1419,(R Z5293 u79 79),Z1419,Z1419⟩,⟨(R u43 Z2250 43),(R Z6723 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3104,(R Z7533 u94 94),Z3104,Z3104⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4748 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1678,(R Z5559 u87 87),Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z6833,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,(R Z7655 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z883,(R Z4881 u8 8),Z883,Z883⟩,⟨(R u45 Z1892 45),(R Z5798 u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z6993 u70 70),Z2681,Z2681⟩,⟨Z3733,(R Z7767 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z1164,Z5026,Z1164,Z1164⟩,⟨Z2077,(R Z6366 u94 94),Z2077,Z2077⟩,⟨(R u49 Z2902 49),Z7401,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4016 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4056 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1306 u93 93),(R (R (R Z5208 u22 22) u79 79) u87 87),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6474,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2984,(R Z7433 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4574 u120 120),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1470 29),(R (R Z5428 u22 22) u87 87),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z6779,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3210 u94 94),Z7572,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4807 u8 8) u22 22),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1779,Z5669,Z1779,Z1779⟩,⟨(R u49 Z2526 49),Z6856,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3519,Z7678,Z3519,Z3519⟩⟩,⟨⟨(R u20 Z996 20),(R Z4928 u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1963,Z5844,Z1963,Z1963⟩,⟨Z2748,(R (R Z7026 u64 64) u70 70),Z2748,Z2748⟩,⟨Z3826,(R (R Z7790 u64 64) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4194 u22 22) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1360,(R (R Z5232 u79 79) u87 87),Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R Z6578 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3035 107),Z7476,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4664,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1580,(R Z5482 u22 22),Z1580,Z1580⟩,⟨(R u45 Z2335 45),Z6798,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u127 Z3296 127),Z7607,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4840 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1850,Z5754,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z6877 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3614,(R Z7711 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z1078,(R Z4964 u22 22),Z1078,Z1078⟩,⟨Z1996,Z5989,Z1996,Z1996⟩,⟨Z2785,(R Z7109 u94 94),Z2785,Z2785⟩,⟨Z3864,(R Z7814 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4248 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1399,(R Z5277 u79 79),Z1399,Z1399⟩,⟨(R u107 Z2238 107),Z6674,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3090,Z7507,Z3090,Z3090⟩⟩,⟨⟨(R u65 Z434 65),Z4724,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5528 u87 87) u120 120),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6820 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3353,Z7640,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4868 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1878,(R Z5775 u120 120),Z1878,Z1878⟩,⟨Z2645,(R Z6966 u70 70),Z2645,Z2645⟩,⟨Z3672,Z7749,Z3672,Z3672⟩⟩,⟨⟨Z1151,Z5013,Z1151,Z1151⟩,⟨Z2049,(R (R Z6098 u64 64) u70 70),Z2049,Z2049⟩,⟨Z2850,Z7215,Z2850,Z2850⟩,⟨(R Z3976 u8 8),Z7843,(R Z3976 u8 8),(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨Z189,(R Z4416 u87 87),Z189,Z189⟩,⟨Z1423,(R (R Z5299 u79 79) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2270 107),(R Z6727 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7540,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4772 u8 8) u79 79),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5564 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6840,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3436,Z7660,Z3436,Z3436⟩⟩,⟨⟨(R Z932 u84 84),(R Z4886 u8 8),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1918 109),Z5805,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),(R Z6998 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3759,(R Z7771 u94 94),Z3759,Z3759⟩⟩,⟨⟨Z1201,Z5033,Z1201,Z1201⟩,⟨Z2084,Z6406,Z2084,Z2084⟩,⟨Z2942,Z7406,Z2942,Z2942⟩,(R Z4023 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4032 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5039,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2096 u120 120),Z6430,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2968 u26 26),(R Z7414 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z194,Z4496,Z194,Z194⟩,⟨(R u90 Z1440 90),(R Z5305 u79 79),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2275 107),Z6738,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3180 u64 64),Z7552,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4778 u8 8) u79 79),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1753,(R (R Z5577 u87 87) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2514 113),Z6845,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,(R Z7666 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4892 u8 8),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1939,Z5814,Z1939,Z1939⟩,⟨(R u113 Z2713 113),(R (R Z7005 u70 70) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3764,(R Z7778 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,Z4088,Z35,Z35⟩,⟨(R u90 Z1342 90),(R (R Z5216 u22 22) u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2177,Z6506,Z2177,Z2177⟩,⟨(R u90 Z2990 90),Z7447,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z300,Z4600,Z300,Z300⟩,⟨(R u29 Z1489 29),(R Z5451 u22 22),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2322 109),Z6785,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3246 127),Z7584,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4814 u8 8) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1789 43),Z5685,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R Z6862 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,(R Z7684 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z4933 u79 79) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1972,(R Z5858 u120 120),Z1972,Z1972⟩,⟨Z2768,(R (R Z7033 u64 64) u70 70),Z2768,Z2768⟩,⟨Z3842,(R (R Z7796 u64 64) u94 94),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4208 u79 79),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1387,(R (R Z5254 u79 79) u120 120),Z1387,Z1387⟩,⟨(R u43 Z2222 43),(R (R Z6598 u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),Z7483,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z386,Z4688,Z386,Z386⟩,⟨(R u127 Z1605 127),(R Z5496 u22 22),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6806,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3317,Z7618,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4845 u8 8) u120 120),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1861,Z5759,Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R Z6889 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R Z7735 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z4974 u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2020,Z6006,Z2020,Z2020⟩,⟨Z2797,(R Z7117 u64 64),Z2797,Z2797⟩,⟨Z3875,(R Z7826 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4357 u22 22),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1408,(R Z5282 u79 79),Z1408,Z1408⟩,⟨(R u43 Z2243 43),(R Z6698 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3096,Z7517,Z3096,Z3096⟩⟩,⟨⟨Z459,(R Z4741 u8 8),Z459,Z459⟩,⟨Z1660,(R Z5545 u87 87),Z1660,Z1660⟩,⟨(R u80 Z2480 80),Z6825,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3380,Z7646,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4873 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1884,Z5781,Z1884,Z1884⟩,⟨Z2668,(R Z6976 u70 70),Z2668,Z2668⟩,⟨Z3688,Z7755,Z3688,Z3688⟩⟩,⟨⟨Z1157,Z5018,Z1157,Z1157⟩,⟨Z2055,Z6298,Z2055,Z2055⟩,⟨(R Z2861 u64 64),(R Z7260 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨(R (R Z3996 u8 8) u87 87),(R Z7851 u64 64),(R (R Z3996 u8 8) u87 87),(R (R Z3996 u8 8) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4038 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5044,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2101 u120 120),Z6453,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2973,(R Z7425 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u1 Z207 1),Z4556,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1449,(R (R Z5419 u22 22) u87 87),Z1449,Z1449⟩,⟨Z2294,Z6751,Z2294,Z2294⟩,⟨Z3186,(R Z7560 u64 64),Z3186,Z3186⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4782 u8 8) u79 79),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1768,(R (R Z5582 u87 87) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R Z6849 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z7670,Z3488,Z3488⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4898 u8 8) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1949,Z5826,Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R Z7010 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3810,(R Z7782 u94 94),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4098,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1349 90),(R (R Z5220 u22 22) u79 79),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2202,Z6542,Z2202,Z2202⟩,⟨Z2999,(R Z7456 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z321 u8 8),Z4616,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5466 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2326 109),Z6790,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7599 u94 94),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4819 u8 8) u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u107 Z1827 107),Z5696,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),Z6869,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,(R Z7700 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4954 u22 22),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1986,Z5866,Z1986,Z1986⟩,⟨Z2778,Z7079,Z2778,Z2778⟩,⟨Z3854,(R Z7802 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4228 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1391,(R Z5269 u79 79),Z1391,Z1391⟩,⟨(R u107 Z2226 107),(R Z6626 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3074 u64 64),Z7496,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z396 80),Z4701,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1627,(R Z5501 u22 22),Z1627,Z1627⟩,⟨(R u109 Z2363 109),Z6811,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3322,(R Z7626 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R Z747 u16 16),(R Z4860 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1867,Z5765,Z1867,Z1867⟩,⟨(R u113 Z2613 113),(R Z6934 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3637,Z7741,Z3637,Z3637⟩⟩,⟨⟨Z1134,Z4992,Z1134,Z1134⟩,⟨Z2032,(R Z6054 u70 70),Z2032,Z2032⟩,⟨(R u127 Z2830 127),(R Z7151 u64 64),(R u127 Z2830 127),(R u127 Z2830 127)⟩,⟨Z3879,Z7833,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4384 u87 87),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1412,(R (R Z5288 u79 79) u120 120),Z1412,Z1412⟩,⟨(R u43 Z2247 43),(R Z6719 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3101,Z7526,Z3101,Z3101⟩⟩,⟨⟨(R Z483 u26 26),(R Z4745 u8 8),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u80 Z1670 80),(R Z5549 u87 87),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2494 49),Z6829,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3390,(R Z7652 u94 94),Z3390,Z3390⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4878 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1888,(R Z5792 u120 120),Z1888,Z1888⟩,⟨(R Z2678 u84 84),(R Z6980 u70 70),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3713,Z7760,Z3713,Z3713⟩⟩,⟨⟨Z1161,Z5023,Z1161,Z1161⟩,⟨Z2063,Z6354,Z2063,Z2063⟩,⟨(R Z2865 u64 64),(R Z7286 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4011 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4043 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1283 90),Z5049,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6466,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u90 Z2979 90),Z7429,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4568,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1464 u84 84),(R (R Z5425 u22 22) u87 87),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2309 45),Z6757,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3207 u94 94),Z7568,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4804 u8 8) u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1774,Z5666,Z1774,Z1774⟩,⟨(R u49 Z2523 49),(R Z6853 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3496,Z7675,Z3496,Z3496⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4923 u79 79) u87 87),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1959,(R Z5832 u120 120),Z1959,Z1959⟩,⟨Z2734,(R Z7017 u70 70),Z2734,Z2734⟩,⟨Z3817,(R Z7787 u94 94),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z5227 u79 79) u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2206,Z6562,Z2206,Z2206⟩,⟨(R u107 Z3028 107),(R Z7467 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z330,Z4640,Z330,Z330⟩,⟨(R u29 Z1575 29),(R Z5470 u22 22),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2331 45),Z6795,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 Z3291 127),(R (R Z7604 u64 64) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4823 u8 8) u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1837,(R Z5703 u120 120),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z6873 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3602,Z7707,Z3602,Z3602⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4961 u22 22),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1993 u70 70),Z5978,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2782 u120 120),Z7095,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3861,(R Z7807 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4240 u79 79) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1395,(R (R Z5273 u79 79) u120 120),Z1395,Z1395⟩,⟨(R u107 Z2232 107),Z6638,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3083,Z7504,Z3083,Z3083⟩⟩,⟨⟨(R Z402 u70 70),(R Z4713 u120 120),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R Z1647 u64 64),(R Z5522 u87 87),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6817 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3328,Z7635,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z4864 u8 8) u120 120),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1875,(R Z5770 u120 120),Z1875,Z1875⟩,⟨Z2626,(R (R Z6958 u64 64) u70 70),Z2626,Z2626⟩,⟨Z3654,Z7745,Z3654,Z3654⟩⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z4999,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R Z2046 u111 111),(R Z6074 u70 70),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2844,(R Z7162 u64 64),Z2844,Z2844⟩,⟨(R Z3973 u8 8),(R Z7839 u64 64),(R Z3973 u8 8),(R Z3973 u8 8)⟩⟩⟩,⟨⟨⟨Z182,(R Z4404 u87 87),Z182,Z182⟩,⟨Z1420,(R Z5295 u79 79),Z1420,Z1420⟩,⟨(R u43 Z2251 43),(R Z6724 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7534 u94 94),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4749 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5560 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6834,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3418,(R Z7656 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4883 u8 8),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u45 Z1899 45),Z5799,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),(R Z6994 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,(R Z7768 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z1165,Z5027,Z1165,Z1165⟩,⟨Z2079,Z6386,Z2079,Z2079⟩,⟨(R u113 Z2921 113),(R Z7402 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4018 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4068 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1335 90),(R (R Z5210 u22 22) u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6478,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2985 90),(R Z7435 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z4576 u120 120),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u29 Z1471 29),(R (R Z5429 u22 22) u87 87),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),Z6780,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3238 127),Z7573,(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨Z565,(R (R Z4808 u8 8) u22 22),Z565,Z565⟩,⟨Z1780,Z5670,Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z6857,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3521,Z7679,Z3521,Z3521⟩⟩,⟨⟨(R u20 Z997 20),(R Z4929 u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1964,Z5845,Z1964,Z1964⟩,⟨(R Z2756 u22 22),(R Z7029 u70 70),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3829,(R Z7791 u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4196 u22 22) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1362,(R Z5248 u79 79),Z1362,Z1362⟩,⟨(R u43 Z2214 43),(R Z6582 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7478 u64 64),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4668,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u29 Z1583 29),(R (R Z5484 u22 22) u120 120),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u45 Z2337 45),Z6800,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u127 Z3297 127),Z7608,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4841 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1853,Z5755,Z1853,Z1853⟩,⟨Z2575,Z6878,Z2575,Z2575⟩,⟨Z3615,(R Z7722 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z4967 u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2006,Z5990,Z2006,Z2006⟩,⟨(R Z2786 u120 120),Z7111,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3866,(R Z7817 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4338 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,(R Z5278 u79 79),Z1401,Z1401⟩,⟨(R u107 Z2239 107),Z6682,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3091,Z7508,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4734 u8 8) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5530 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6821,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3372,(R Z7642 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4869 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1879,Z5776,Z1879,Z1879⟩,⟨(R u20 Z2646 20),(R Z6972 u70 70),(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3677,Z7750,Z3677,Z3677⟩⟩,⟨⟨Z1152,Z5014,Z1152,Z1152⟩,⟨Z2050,Z6118,Z2050,Z2050⟩,⟨Z2852,Z7222,Z2852,Z2852⟩,⟨(R (R Z3982 u8 8) u79 79),(R Z7845 u64 64),(R (R Z3982 u8 8) u79 79),(R (R Z3982 u8 8) u79 79)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4484,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1430 20),(R Z5300 u79 79),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u107 Z2271 107),(R Z6728 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7541,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4774 u8 8) u79 79),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5567 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z6841,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3437,Z7661,Z3437,Z3437⟩⟩,⟨⟨Z936,(R Z4887 u8 8),Z936,Z936⟩,⟨(R u109 Z1924 109),Z5808,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2699 49),(R (R Z7000 u64 64) u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3760,(R Z7772 u94 94),Z3760,Z3760⟩⟩,⟨⟨(R u20 Z1206 20),Z5034,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2086,Z6410,Z2086,Z2086⟩,⟨Z2946,Z7407,Z2946,Z2946⟩,(R Z4024 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31000 ok31000)
