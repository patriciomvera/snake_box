import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
set_option maxRecDepth 524288 in
private def s27937 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218455) (lf 16383181627452) (lf 3589)) (node (lf 8175441434724488) (lf 13215362726936) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 31329723081) (lf 16521157978158) (lf 31329723081) (lf 31329723081)) (node (lf 65918635) (lf 14316489167884) (lf 65918635) (lf 65918635))) (node (node (lf 27015844487) (lf 26213891096) (lf 27015844487) (lf 27015844487)) (node (lf 5516420955310679586) (lf 13769684058136) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 15187877393) (lf 7191381591232576) (lf 15187877393) (lf 15187877393)) (node (lf 9023792654438608) (lf 8177087061991438) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 40708755) (lf 25812566074) (lf 40708755) (lf 40708755)) (node (lf 8739122713) (lf 8949358694788126) (lf 8739122713) (lf 8739122713)) (node (lf 102039) (lf 34415151172) (lf 102039) (lf 102039)) (node (lf 6849877879488034876) (lf 14315683870756) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 18979) (lf 7259544870211600) (lf 18979) (lf 18979)) (node (lf 17480567057566) (lf 23100677164) (lf 17480567057566) (lf 17480567057566)) (node (lf 124611) (lf 8175436989231112) (lf 124611) (lf 124611)) (node (lf 207141) (lf 15965762910250) (lf 207141) (lf 207141)))) (node (node (node (lf 99979) (lf 207209) (lf 8319480261300286) (lf 99979)) (node (lf 6051088909) (lf 22581104664) (lf 6051088909) (lf 6051088909)) (node (lf 54367883) (lf 13769684058164) (lf 54367883) (lf 54367883)) (node (lf 32408705709) (lf 14319173532684) (lf 32408705709) (lf 32408705709))) (node (node (lf 53302923) (lf 32263430168) (lf 53302923) (lf 53302923)) (node (lf 15717393941) (lf 27412961304) (lf 15717393941) (lf 15717393941)) (node (lf 28105872017) (lf 8458845508642894) (lf 28105872017) (lf 28105872017)) (node (lf 13097123361892404) (lf 6485626654315540) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 14430743) (lf 16518897262656) (lf 14430743) (lf 14430743)) (node (lf 8202774059) (lf 16513913380894) (lf 8202774059) (lf 8202774059)) (node (lf 38427) (lf 16785836349448) (lf 38427) (lf 38427)) (node (lf 9024756340341950) (lf 8601226628356132) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 11842341913732) (lf 19359882256) (lf 11842341913732) (lf 11842341913732)) (node (lf 100933) (lf 6767929488075820) (lf 100933) (lf 100933)) (node (lf 61196965) (lf 17617723096072) (lf 61196965) (lf 61196965)) (node (lf 216367) (lf 17623906048042) (lf 216367) (lf 216367)))) (node (node (node (lf 43324037) (lf 205173) (lf 17624997095532) (lf 43324037)) (node (lf 6319525391) (lf 15227928) (lf 6319525391) (lf 6319525391)) (node (lf 16245767640260) (lf 17486992433204) (lf 16245767640260) (lf 16245767640260)) (node (lf 34288819943) (lf 34422184972) (lf 34288819943) (lf 34288819943))) (node (node (lf 21378702987) (lf 22591334440) (lf 21378702987) (lf 21378702987)) (node (lf 8470687271) (lf 8455815409192990) (lf 8470687271) (lf 8470687271)) (node (lf 108227) (lf 28362950668) (lf 108227) (lf 108227)) (node (lf 67497717) (lf 17624974026772) (lf 67497717) (lf 67497717))) (node (node (lf 15480339) (lf 19340996624) (lf 15480339) (lf 15480339)) (node (lf 11122667829094444) (lf 14178781256744) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 8811378329097370) (lf 5851894024521736) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 207763) (lf 17616925650982) (lf 207763) (lf 207763))) (node (node (lf 15829951401634) (lf 8949356815739920) (lf 15829951401634) (lf 15829951401634)) (node (lf 8036082504795268) (lf 13217257521196) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770887) (lf 11426502024204) (lf 62770887) (lf 62770887)) (node (lf 210235) (lf 17624981891122) (lf 210235) (lf 210235)))) (node (node (node (lf 43855495) (lf 217471) (lf 43855495) (lf 43855495)) (node (lf 50682513) (lf 34124359704) (lf 50682513) (lf 50682513)) (node (lf 32132404879) (lf 8458842287417398) (lf 32132404879) (lf 32132404879)) (node (lf 25303962406992) (lf 8385581955961870) (lf 25303962406992) (lf 25303962406992))) (node (node (lf 4464137) (lf 17593390) (lf 4464137) (lf 4464137)) (node (lf 25683650199) (lf 21221628958) (lf 25683650199) (lf 25683650199)) (node (lf 8600133718083732) (lf 15972892200996) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17625267687640) (lf 17615046071332) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 25677346447) (lf 10877019896848) (lf 25677346447) (lf 25677346447)) (node (lf 8471207455) (lf 22581113896) (lf 8471207455) (lf 8471207455)) (node (lf 54885) (lf 7329775102217224) (lf 54885) (lf 54885)) (node (lf 203023) (lf 17624173435942) (lf 203023) (lf 203023))) (node (node (lf 24874667685) (lf 8458012553416720) (lf 24874667685) (lf 24874667685)) (node (lf 14112033289) (lf 14592978742318) (lf 14112033289) (lf 14112033289)) (node (lf 61197001) (lf 13491046991884) (lf 61197001) (lf 61197001)) (node (lf 209221) (lf 17623372845112) (lf 209221) (lf 209221))))) (node (node (node (node (lf 4650039322884967428) (lf 213345) (lf 16386402865212) (lf 4650039322884967428)) (node (lf 5370334616419582986) (lf 16513910193176) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177645701663940) (lf 17486992433198) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16806894187) (lf 34404324364) (lf 16806894187) (lf 16806894187))) (node (node (lf 13763258682500) (lf 51141656) (lf 13763258682500) (lf 13763258682500)) (node (lf 16654588003474) (lf 16518473613336) (lf 16654588003474) (lf 16654588003474)) (node (lf 29663821) (lf 13769697693760) (lf 29663821) (lf 29663821)) (node (lf 65923827) (lf 8319473818849294) (lf 65923827) (lf 65923827))) (node (node (lf 7400970914441363) (lf 32263430202) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664325145) (lf 17475986551838) (lf 7664325145) (lf 7664325145)) (node (lf 45653) (lf 11288257239048) (lf 45653) (lf 45653)) (node (lf 26267917806702) (lf 16789594470436) (lf 26267917806702) (lf 26267917806702))) (node (node (lf 84643) (lf 11839089432592) (lf 84643) (lf 84643)) (node (lf 17071673) (lf 23117978668) (lf 17071673) (lf 17071673)) (node (lf 28627557) (lf 13487288907784) (lf 28627557) (lf 28627557)) (node (lf 202023) (lf 34404333610) (lf 202023) (lf 202023)))) (node (node (node (lf 68101) (lf 207213) (lf 17624985036862) (lf 68101)) (node (lf 14641550861) (lf 12530044393496) (lf 14641550861) (lf 14641550861)) (node (lf 10891856397) (lf 16518473613364) (lf 10891856397) (lf 10891856397)) (node (lf 8460567284127916) (lf 34409577484) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 9434636550935556) (lf 13423424854046) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 7664323093) (lf 17483234322456) (lf 7664323093) (lf 7664323093)) (node (lf 32401365649) (lf 8953351672225876) (lf 32401365649) (lf 32401365649)) (node (lf 126583) (lf 12251946837012) (lf 126583) (lf 126583))) (node (node (lf 41758343) (lf 17480969944128) (lf 41758343) (lf 41758343)) (node (lf 5660817894048293914) (lf 11842313803816) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113363) (lf 5991119685426184) (lf 113363) (lf 113363)) (node (lf 67501809) (lf 6907841538446374) (lf 67501809) (lf 67501809))) (node (node (lf 15691169481860) (lf 13213483690000) (lf 15691169481860) (lf 15691169481860)) (node (lf 5840189336398889988) (lf 13766999700524) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64342725) (lf 8177086256685064) (lf 64342725) (lf 64342725)) (node (lf 212277) (lf 17616928796722) (lf 212277) (lf 212277)))) (node (node (node (lf 51726981) (lf 201607) (lf 51726981) (lf 51726981)) (node (lf 14910510607) (lf 28476202008) (lf 14910510607) (lf 14910510607)) (node (lf 106063) (lf 24460162102) (lf 106063) (lf 106063)) (node (lf 16524813913294) (lf 6696319766251534) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 27824824975) (lf 12530072972332) (lf 27824824975) (lf 27824824975)) (node (lf 5588619561984091158) (lf 11840970053662) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 15725791765) (lf 58488844) (lf 15725791765) (lf 15725791765)) (node (lf 67497657) (lf 6696460157996068) (lf 67497657) (lf 67497657))) (node (node (lf 41760403) (lf 13763241586704) (lf 41760403) (lf 41760403)) (node (lf 8740697647) (lf 12529507526696) (lf 8740697647) (lf 8740697647)) (node (lf 64093) (lf 11288263542792) (lf 64093) (lf 64093)) (node (lf 200969) (lf 15965226039334) (lf 200969) (lf 200969))) (node (node (lf 86569) (lf 16512031159312) (lf 86569) (lf 86569)) (node (lf 20746823) (lf 8458428628376620) (lf 20746823) (lf 20746823)) (node (lf 8671741968485542) (lf 13075775757324) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 203069) (lf 15967641958456) (lf 203069) (lf 203069)))) (node (node (node (lf 5507387911) (lf 21915250704) (lf 5507387911) (lf 5507387911)) (node (lf 63275689) (lf 14180660309016) (lf 63275689) (lf 63275689)) (node (lf 8389164252630158) (lf 13769684058170) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34557255401) (lf 14312731080718) (lf 34557255401) (lf 34557255401))) (node (node (lf 10876099081) (lf 32263430190) (lf 10876099081) (lf 10876099081)) (node (lf 25683644055) (lf 12528165349406) (lf 25683644055) (lf 25683644055)) (node (lf 60999) (lf 34418280484) (lf 60999) (lf 60999)) (node (lf 17625264533688) (lf 8597240898675748) (lf 17625264533688) (lf 17625264533688))) (node (node (lf 15281266963598) (lf 7469963909544976) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062194735) (lf 7472303592996904) (lf 17062194735) (lf 17062194735)) (node (lf 118501) (lf 6485625043702792) (lf 118501) (lf 118501)) (node (lf 198933) (lf 8175029235770410) (lf 198933) (lf 198933))) (node (node (lf 44387977) (lf 8950868644239376) (lf 44387977) (lf 44387977)) (node (lf 5912387943877871624) (lf 25786610734) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8460291869348008) (lf 16377276024844) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 210255) (lf 14319173532732) (lf 210255) (lf 210255))))) (node (node (node (node (lf 83589) (lf 220075) (lf 34421659708) (lf 83589)) (node (lf 5372024291182003210) (lf 22560657432) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8177645701663880) (lf 14043220831284) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16805829165) (lf 25517651980) (lf 16805829165) (lf 16805829165))) (node (node (lf 13766481744516) (lf 51147800) (lf 13766481744516) (lf 13766481744516)) (node (lf 7664330277) (lf 14183076237336) (lf 7664330277) (lf 7664330277)) (node (lf 21271057) (lf 14044575602752) (lf 21271057) (lf 21271057)) (node (lf 8813030826419378) (lf 17623898707982) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 11422413333) (lf 13769707917376) (lf 11422413333) (lf 11422413333)) (node (lf 10981448363298840) (lf 7472302250819614) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 45593) (lf 12662652016648) (lf 45593) (lf 45593)) (node (lf 13449173917031486) (lf 8386959298296868) (lf 13449173917031486) (lf 13449173917031486))) (node (node (lf 84517) (lf 6767238535206928) (lf 84517) (lf 84517)) (node (lf 34544647865) (lf 13766999697452) (lf 34544647865) (lf 34544647865)) (node (lf 28625477) (lf 16373517940744) (lf 28625477) (lf 28625477)) (node (lf 197931) (lf 8386960103603242) (lf 197931) (lf 197931)))) (node (node (node (lf 18092549) (lf 213361) (lf 8601232533936208) (lf 18092549)) (node (lf 14645746189) (lf 14041878648856) (lf 14645746189) (lf 14645746189)) (node (lf 28105348805) (lf 14183613110324) (lf 28105348805) (lf 28105348805)) (node (lf 122479) (lf 15970863194124) (lf 122479) (lf 122479))) (node (node (lf 9434640309819908) (lf 13216058474526) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 15719492133) (lf 6063278089326622) (lf 15719492133) (lf 15719492133)) (node (lf 8458639374389392) (lf 28355622920) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 130807) (lf 8316176089247764) (lf 130807) (lf 130807))) (node (node (lf 6564361) (lf 14183643782220) (lf 6564361) (lf 6564361)) (node (lf 16794286651) (lf 7259822969346088) (lf 16794286651) (lf 16794286651)) (node (lf 128735) (lf 8172550771186696) (lf 128735) (lf 128735)) (node (lf 34560663744) (lf 6697285060158502) (lf 34560663744) (lf 34560663744))) (node (node (lf 5299825684777029154) (lf 19359885328) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 27567426181) (lf 16515789255724) (lf 27567426181) (lf 27567426181)) (node (lf 118375) (lf 17620139024392) (lf 118375) (lf 118375)) (node (lf 210231) (lf 16379155085362) (lf 210231) (lf 210231)))) (node (node (node (lf 10231303) (lf 215421) (lf 10231303) (lf 10231303)) (node (lf 14914706959) (lf 24441808920) (lf 14914706959) (lf 14914706959)) (node (lf 11757088458443790) (lf 7261199237939254) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 123505) (lf 17614234994702) (lf 123505) (lf 123505))) (node (node (lf 14175577117830) (lf 14044990838828) (lf 14175577117830) (lf 14175577117830)) (node (lf 24878343831) (lf 7048715393062942) (lf 24878343831) (lf 24878343831)) (node (lf 29181184661) (lf 34415123470) (lf 29181184661) (lf 29181184661)) (node (lf 67496633) (lf 6274522567693348) (lf 67496633) (lf 67496633))) (node (node (lf 57750676) (lf 16512031141904) (lf 57750676) (lf 57750676)) (node (lf 8740695583) (lf 14178781259816) (lf 8740695583) (lf 8740695583)) (node (lf 58043085) (lf 8174062599686152) (lf 58043085) (lf 58043085)) (node (lf 208137) (lf 34403285030) (lf 208137) (lf 208137))) (node (node (lf 7661178377) (lf 7190825392963600) (lf 7661178377) (lf 7661178377)) (node (lf 60661447) (lf 15231022) (lf 60661447) (lf 60661447)) (node (lf 12674084653025352) (lf 34396969996) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 213313) (lf 34408003640) (lf 213313) (lf 213313)))) (node (node (node (lf 9808654857) (lf 26210229264) (lf 9808654857) (lf 9808654857)) (node (lf 32262674600) (lf 17479207775256) (lf 32262674600) (lf 32262674600)) (node (lf 21274189) (lf 16519547359290) (lf 21274189) (lf 21274189)) (node (lf 67494639) (lf 34396993550) (lf 67494639) (lf 67494639))) (node (node (lf 28089589385) (lf 42793012) (lf 28089589385) (lf 28089589385)) (node (lf 8668436978558102) (lf 14039999604766) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111315) (lf 28374507580) (lf 111315) (lf 111315)) (node (lf 33355323) (lf 7331015810904100) (lf 33355323) (lf 33355323))) (node (node (lf 15897) (lf 6063276210278416) (lf 15897) (lf 15897)) (node (lf 5733016363415923758) (lf 7191378370007080) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 117411) (lf 8174474916549640) (lf 117411) (lf 117411)) (node (lf 211225) (lf 12667216490538) (lf 211225) (lf 211225))) (node (node (lf 44386953) (lf 8953342545420304) (lf 44386953) (lf 44386953)) (node (lf 31327621831) (lf 34124362798) (lf 31327621831) (lf 31327621831)) (node (lf 29152811) (lf 22295890956) (lf 29152811) (lf 29152811)) (node (lf 218447) (lf 34409577532) (lf 218447) (lf 218447))))) (node (node (node (node (lf 83591) (lf 199017) (lf 8176268870715454) (lf 83591)) (node (lf 16103487915146) (lf 13216704909336) (lf 16103487915146) (lf 16103487915146)) (node (lf 54368971) (lf 26862449716) (lf 54368971) (lf 54368971)) (node (lf 32408721101) (lf 31703726092) (lf 32408721101) (lf 32408721101))) (node (node (lf 11279883) (lf 27431573528) (lf 11279883) (lf 11279883)) (node (lf 8201201173) (lf 17481623703576) (lf 8201201173) (lf 8201201173)) (node (lf 28105874121) (lf 8458432386473032) (lf 28105874121) (lf 28105874121)) (node (lf 16807930421) (lf 11289874155540) (lf 16807930421) (lf 16807930421))) (node (node (lf 55913107) (lf 14182024780864) (lf 55913107) (lf 55913107)) (node (lf 50688681) (lf 7473126884546590) (lf 50688681) (lf 50688681)) (node (lf 63069) (lf 14311925749768) (lf 63069) (lf 63069)) (node (lf 34560925375) (lf 17620146364452) (lf 34560925375) (lf 34560925375))) (node (node (lf 5263726381306497570) (lf 12526286298128) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 35395) (lf 16515789252652) (lf 35395) (lf 35395)) (node (lf 26511909) (lf 7331424369671176) (lf 26511909) (lf 26511909)) (node (lf 208171) (lf 8177090820087850) (lf 208171) (lf 208171)))) (node (node (node (lf 9710085) (lf 212339) (lf 17623922301032) (lf 9710085)) (node (lf 31855040165) (lf 23117977624) (lf 31855040165) (lf 31855040165)) (node (lf 31867642573) (lf 16520352668724) (lf 31867642573) (lf 31867642573)) (node (lf 17074789935) (lf 16248963387404) (lf 17074789935) (lf 17074789935))) (node (node (lf 4865508142411944966) (lf 26213939230) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 5552520258781471764) (lf 11566093717534) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 43603) (lf 15972884860936) (lf 43603) (lf 43603)) (node (lf 64874167) (lf 16237689075732) (lf 64874167) (lf 64874167))) (node (node (lf 23360025) (lf 10877012553744) (lf 23360025) (lf 23360025)) (node (lf 8740170285) (lf 8948672842192936) (lf 8740170285) (lf 8740170285)) (node (lf 108187) (lf 10188751906824) (lf 108187) (lf 108187)) (node (lf 201987) (lf 7331016079339558) (lf 201987) (lf 201987))) (node (node (lf 24606232199) (lf 7190138198191120) (lf 24606232199) (lf 24606232199)) (node (lf 30791801541) (lf 7190829151060012) (lf 30791801541) (lf 30791801541)) (node (lf 62771943) (lf 8601222870259720) (lf 62771943) (lf 62771943)) (node (lf 198969) (lf 8316592432643122) (lf 198969) (lf 198969)))) (node (node (node (lf 52236935) (lf 210303) (lf 52236935) (lf 52236935)) (node (lf 5444222897720151054) (lf 27669325848) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 28105873039) (lf 8458017653690422) (lf 28105873039) (lf 28105873039)) (node (lf 15195230801) (lf 8174200843947022) (lf 15195230801) (lf 15195230801))) (node (node (lf 74257) (lf 42756142) (lf 74257) (lf 74257)) (node (lf 33201943223) (lf 11840988928030) (lf 33201943223) (lf 33201943223)) (node (lf 32939281045) (lf 15346766466084) (lf 32939281045) (lf 32939281045)) (node (lf 67490521) (lf 7330053738222628) (lf 67490521) (lf 67490521))) (node (node (lf 81439) (lf 6062589015505936) (lf 81439) (lf 81439)) (node (lf 17062723103) (lf 12529508576296) (lf 17062723103) (lf 17062723103)) (node (lf 130783) (lf 5992768952880136) (lf 130783) (lf 130783)) (node (lf 206093) (lf 8177090283216934) (lf 206093) (lf 206093))) (node (node (lf 14107824677) (lf 13213499424784) (lf 14107824677) (lf 14107824677)) (node (lf 14112034373) (lf 32532526) (lf 14112034373) (lf 14112034373)) (node (lf 63296231) (lf 12254091692044) (lf 63296231) (lf 63296231)) (node (lf 198981) (lf 17618540988472) (lf 198981) (lf 198981)))) (node (node (node (lf 4758337233296296964) (lf 13216054804496) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 7933291059) (lf 28476208152) (lf 7933291059) (lf 7933291059)) (node (lf 15187877449) (lf 27412961338) (lf 15187877449) (lf 15187877449)) (node (lf 63298257) (lf 8386956345506830) (lf 63298257) (lf 63298257))) (node (node (lf 75283) (lf 26220196918) (lf 75283) (lf 75283)) (node (lf 94777) (lf 17475986548766) (lf 94777) (lf 94777)) (node (lf 108231) (lf 67216956) (lf 108231) (lf 108231)) (node (lf 16807942717) (lf 8597653215539236) (lf 16807942717) (lf 16807942717))) (node (node (lf 33305) (lf 11564214669328) (lf 33305) (lf 33305)) (node (lf 34275683999) (lf 8458428091505704) (lf 34275683999) (lf 34275683999)) (node (lf 118435) (lf 7330599735944200) (lf 118435) (lf 118435)) (node (lf 198949) (lf 17616926699562) (lf 198949) (lf 198949))) (node (node (lf 31317117577) (lf 21218475032) (lf 31317117577) (lf 31317117577)) (node (lf 28104297097) (lf 14595931543598) (lf 28104297097) (lf 28104297097)) (node (lf 62248619) (lf 12254897001484) (lf 62248619) (lf 62248619)) (node (lf 214357) (lf 16381571008572) (lf 214357) (lf 214357)))))) (node (node (node (node (node (lf 5637) (lf 212315) (lf 16795500060732) (lf 5637)) (node (lf 87595) (lf 13765120637976) (lf 87595) (lf 87595)) (node (lf 29180138121) (lf 28486707246) (lf 29180138121) (lf 29180138121)) (node (lf 61707947) (lf 15965762901004) (lf 61707947) (lf 61707947))) (node (node (lf 27022135943) (lf 26216517656) (lf 27022135943) (lf 27022135943)) (node (lf 5516420680164066322) (lf 14044563013656) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 21273161) (lf 7261750335934528) (lf 21273161) (lf 21273161)) (node (lf 124531) (lf 8317824551395342) (lf 124531) (lf 124531))) (node (node (lf 47000211) (lf 26222821434) (lf 47000211) (lf 47000211)) (node (lf 7664849433) (lf 13215362741278) (lf 7664849433) (lf 7664849433)) (node (lf 126615) (lf 34420663912) (lf 126615) (lf 126615)) (node (lf 130687) (lf 15964957603876) (lf 130687) (lf 130687))) (node (node (lf 20003) (lf 8455813530144784) (lf 20003) (lf 20003)) (node (lf 34141465758) (lf 13217241783340) (lf 34141465758) (lf 34141465758)) (node (lf 124579) (lf 8316174478635016) (lf 124579) (lf 124579)) (node (lf 208165) (lf 16240641865770) (lf 208165) (lf 208165)))) (node (node (node (lf 83603) (lf 209257) (lf 17623374417982) (lf 83603)) (node (lf 14641550885) (lf 17477328719896) (lf 14641550885) (lf 14641550885)) (node (lf 8247326714725514) (lf 14044563013684) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 31869737645) (lf 15968447265804) (lf 31869737645) (lf 31869737645))) (node (node (lf 13904191757451) (lf 51181592) (lf 13904191757451) (lf 13904191757451)) (node (lf 8202250789) (lf 17482160576536) (lf 8202250789) (lf 8202250789)) (node (lf 32401366673) (lf 8951426721556558) (lf 32401366673) (lf 32401366673)) (node (lf 64349909) (lf 11702191019028) (lf 64349909) (lf 64349909))) (node (node (lf 14433815) (lf 25812596800) (lf 14433815) (lf 14433815)) (node (lf 8471209515) (lf 11842310658088) (lf 8471209515) (lf 8471209515)) (node (lf 63003) (lf 34395396104) (lf 63003) (lf 63003)) (node (lf 9024756338244798) (lf 17623904475172) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 15691170269858) (lf 17474107497488) (lf 15691170269858) (lf 15691170269858)) (node (lf 11428729413) (lf 7471616935095340) (lf 11428729413) (lf 11428729413)) (node (lf 64346853) (lf 7331836686534664) (lf 64346853) (lf 64346853)) (node (lf 197939) (lf 12668290232370) (lf 197939) (lf 197939)))) (node (node (node (lf 51712645) (lf 203659) (lf 17624997619822) (lf 51712645)) (node (lf 14910510631) (lf 25786604568) (lf 14910510631) (lf 14910510631)) (node (lf 16247379040970) (lf 13218583966774) (lf 16247379040970) (lf 16247379040970)) (node (lf 34288819919) (lf 34423760908) (lf 34288819919) (lf 34288819919))) (node (node (lf 27821153931) (lf 14044989790248) (lf 27821153931) (lf 27821153931)) (node (lf 8470160935) (lf 11566111019038) (lf 8470160935) (lf 8470160935)) (node (lf 124627) (lf 29973563404) (lf 124627) (lf 124627)) (node (lf 64875241) (lf 5992772710976548) (lf 64875241) (lf 64875241))) (node (node (lf 81563) (lf 12526286286864) (lf 81563) (lf 81563)) (node (lf 11126791401138220) (lf 16515252378664) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 113245) (lf 5992631513925640) (lf 113245) (lf 113245)) (node (lf 209815) (lf 13078997006374) (lf 209815) (lf 209815))) (node (node (lf 15828072088710) (lf 13213483693072) (lf 15828072088710) (lf 15828072088710)) (node (lf 8036632260609156) (lf 8950047768608812) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770855) (lf 11701380979724) (lf 62770855) (lf 62770855)) (node (lf 212283) (lf 13081412925496) (lf 212283) (lf 212283)))) (node (node (node (lf 52252295) (lf 219519) (lf 52252295) (lf 52252295)) (node (lf 63275693) (lf 24442858520) (lf 63275693) (lf 63275693)) (node (lf 8389164252632262) (lf 14592989243446) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409246441) (lf 6486175604827150) (lf 32409246441) (lf 32409246441))) (node (node (lf 10876100105) (lf 51147822) (lf 10876100105) (lf 10876100105)) (node (lf 33201942195) (lf 13215362735134) (lf 33201942195) (lf 33201942195)) (node (lf 45639) (lf 16246159497252) (lf 45639) (lf 45639)) (node (lf 17625267687608) (lf 6486178557617188) (lf 17625267687608) (lf 17625267687608))) (node (node (lf 25677344399) (lf 6766276462525456) (lf 25677344399) (lf 25677344399)) (node (lf 17062196783) (lf 17477328729128) (lf 17062196783) (lf 17062196783)) (node (lf 58981) (lf 8174200038640648) (lf 58981) (lf 58981)) (node (lf 206095) (lf 6486179362923562) (lf 206095) (lf 206095))) (node (node (lf 22726658697) (lf 7262018771392528) (lf 22726658697) (lf 22726658697)) (node (lf 14114132489) (lf 16517131430958) (lf 14114132489) (lf 14114132489)) (node (lf 63296201) (lf 14315683858444) (lf 63296201) (lf 63296201)) (node (lf 214345) (lf 8601229312710712) (lf 214345) (lf 214345))))) (node (node (node (node (lf 69253) (lf 215393) (lf 34420609084) (lf 69253)) (node (lf 5372024291182269986) (lf 21238922264) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 7614145052117128) (lf 34124396590) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16806894157) (lf 23906509836) (lf 16806894157) (lf 16806894157))) (node (node (lf 7048438653193348) (lf 42756120) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 32527697042) (lf 25802342424) (lf 32527697042) (lf 32527697042)) (node (lf 21273105) (lf 8950600208781376) (lf 21273105) (lf 21273105)) (node (lf 64349875) (lf 8389842563551246) (lf 64349875) (lf 64349875))) (node (node (lf 76309) (lf 42793018) (lf 76309) (lf 76309)) (node (lf 8739115545) (lf 7050089782607902) (lf 8739115545) (lf 8739115545)) (node (lf 23374409) (lf 11425696716808) (lf 23374409) (lf 23374409)) (node (lf 26267917806654) (lf 34402760740) (lf 26267917806654) (lf 26267917806654))) (node (node (lf 85667) (lf 11839091005456) (lf 85667) (lf 85667)) (node (lf 17070649) (lf 17477865593900) (lf 17070649) (lf 17070649)) (node (lf 30724709) (lf 14311925774344) (lf 30724709) (lf 30724709)) (node (lf 204071) (lf 7331428933073962) (lf 204071) (lf 204071)))) (node (node (node (lf 3412485) (lf 205711) (lf 17620154753092) (lf 3412485)) (node (lf 8199096845) (lf 23100676120) (lf 8199096845) (lf 8199096845)) (node (lf 14651005453) (lf 25802342452) (lf 14651005453) (lf 14651005453)) (node (lf 16524545464492) (lf 14319978842124) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 4830535838627795972) (lf 26213899294) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 15718443557) (lf 32244817944) (lf 15718443557) (lf 15718443557)) (node (lf 32401363601) (lf 17486992439408) (lf 32401363601) (lf 32401363601)) (node (lf 33353271) (lf 8597238751192084) (lf 33353271) (lf 33353271))) (node (node (lf 48053911) (lf 14045667956808) (lf 48053911) (lf 48053911)) (node (lf 5660817894048289818) (lf 6767241756432424) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113355) (lf 9776435043336) (lf 113355) (lf 113355)) (node (lf 67501761) (lf 8315216432485414) (lf 67501761) (lf 67501761))) (node (node (lf 85543) (lf 14038120556560) (lf 85543) (lf 85543)) (node (lf 5840189336935760900) (lf 14041878656044) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64342693) (lf 8317823746088968) (lf 64342693) (lf 64342693)) (node (lf 214325) (lf 13080607619122) (lf 214325) (lf 214325)))) (node (node (node (lf 69127) (lf 211325) (lf 69127) (lf 69127)) (node (lf 8468057615) (lf 32241638424) (lf 8468057615) (lf 8468057615)) (node (lf 10892381711) (lf 17479207777334) (lf 10892381711) (lf 10892381711)) (node (lf 17487022118094) (lf 8174063404992526) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 27824823947) (lf 23128208428) (lf 27824823947) (lf 27824823947)) (node (lf 5588619561984085014) (lf 6415396690745374) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523140) (lf 31730751500) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64869049) (lf 8174203796737060) (lf 64869049) (lf 64869049))) (node (node (lf 41760395) (lf 14038120542224) (lf 41760395) (lf 41760395)) (node (lf 8740697631) (lf 22563809320) (lf 8740697631) (lf 8740697631)) (node (lf 24422989) (lf 6696318960945160) (lf 24422989) (lf 24422989)) (node (lf 201993) (lf 16240104994854) (lf 201993) (lf 201993))) (node (node (lf 7661178405) (lf 19359888400) (lf 7661178405) (lf 7661178405)) (node (lf 54366919) (lf 8951422158153772) (lf 54366919) (lf 54366919)) (node (lf 119401) (lf 15962004790284) (lf 119401) (lf 119401)) (node (lf 205119) (lf 16242520913976) (lf 205119) (lf 205119)))) (node (node (node (lf 5509489161) (lf 26210218000) (lf 5509489161) (lf 5509489161)) (node (lf 63263377) (lf 14592978742296) (lf 63263377) (lf 63263377)) (node (lf 8389164117101710) (lf 25802342458) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409244369) (lf 15962004813838) (lf 32409244369) (lf 32409244369))) (node (node (lf 21242381) (lf 42759220) (lf 21242381) (lf 21242381)) (node (lf 33201942183) (lf 21221632030) (lf 33201942183) (lf 33201942183)) (node (lf 36375) (lf 15972892725286) (lf 36375) (lf 36375)) (node (lf 17624996098232) (lf 17616119817252) (lf 17624996098232) (lf 17624996098232))) (node (node (lf 15281266961550) (lf 8455126335372304) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062194719) (lf 8457466018824232) (lf 17062194719) (lf 17062194719)) (node (lf 120549) (lf 11700580406280) (lf 120549) (lf 120549)) (node (lf 199957) (lf 8315766725174314) (lf 199957) (lf 199957))) (node (node (lf 61166247) (lf 8458424870280208) (lf 61166247) (lf 61166247)) (node (lf 28104298181) (lf 28476208174) (lf 28104298181) (lf 28104298181)) (node (lf 120427) (lf 34402748428) (lf 120427) (lf 120427)) (node (lf 213327) (lf 15968447265852) (lf 213327) (lf 213327))))) (node (node (node (node (lf 99973) (lf 197987) (lf 34422185020) (lf 99973)) (node (lf 23130358922) (lf 22562230296) (lf 23130358922) (lf 23130358922)) (node (lf 8177645701662856) (lf 16517131430964) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6561611630829422636) (lf 26324531212) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 71179) (lf 25812566040) (lf 71179) (lf 71179)) (node (lf 7664330261) (lf 14595394670616) (lf 7664330261) (lf 7664330261)) (node (lf 15187874321) (lf 16518476783680) (lf 15187874321) (lf 15187874321)) (node (lf 125557) (lf 5992633124538388) (lf 125557) (lf 125557))) (node (node (lf 9714463336047620) (lf 13770118172736) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 10981929802813464) (lf 8457464676646942) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 56994505) (lf 18269345800) (lf 56994505) (lf 56994505)) (node (lf 34560931567) (lf 17617730436132) (lf 34560931567) (lf 34560931567))) (node (node (lf 7125357093) (lf 7189451003418640) (lf 7125357093) (lf 7125357093)) (node (lf 67470015) (lf 14041878652972) (lf 67470015) (lf 67470015)) (node (lf 28625445) (lf 16785836374024) (lf 28625445) (lf 28625445)) (node (lf 199979) (lf 17617732009002) (lf 199979) (lf 199979)))) (node (node (node (lf 5511685) (lf 216433) (lf 17623916009552) (lf 5511685)) (node (lf 10562741395015692) (lf 14179318126616) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 31863445189) (lf 14595931543604) (lf 31863445189) (lf 31863445189)) (node (lf 17075330639) (lf 16245742149644) (lf 17075330639) (lf 17075330639))) (node (node (lf 73231) (lf 13426109218846) (lf 73231) (lf 73231)) (node (lf 15719492117) (lf 11566090571806) (lf 15719492117) (lf 15719492117)) (node (lf 16520780028048) (lf 29966235656) (lf 16520780028048) (lf 16520780028048)) (node (lf 126695) (lf 8597651068055572) (lf 126695) (lf 126695))) (node (node (lf 14955029) (lf 16520106008652) (lf 14955029) (lf 14955029)) (node (lf 8202775085) (lf 7470929203451944) (lf 8202775085) (lf 8202775085)) (node (lf 114331) (lf 8313288260590600) (lf 114331) (lf 114331)) (node (lf 197891) (lf 17616120341542) (lf 197891) (lf 197891))) (node (node (lf 5299825134215644166) (lf 17474107500560) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 30791799493) (lf 23117984812) (lf 30791799493) (lf 30791799493)) (node (lf 29151847) (lf 8319473013542920) (lf 29151847) (lf 29151847)) (node (lf 213303) (lf 16791473518642) (lf 213303) (lf 213303)))) (node (node (node (lf 37556871) (lf 217469) (lf 37556871) (lf 37556871)) (node (lf 10629947297647630) (lf 15231000) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 11759150178276366) (lf 7472305472045110) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 15195757161) (lf 11426507803662) (lf 15195757161) (lf 15195757161))) (node (node (lf 14177456430730) (lf 16518892019756) (lf 14177456430730) (lf 14177456430730)) (node (lf 33200369331) (lf 7189452882466846) (lf 33200369331) (lf 33200369331)) (node (lf 32941386437) (lf 14521860114452) (lf 32941386437) (lf 32941386437)) (node (lf 64344793) (lf 6485628801799204) (lf 64344793) (lf 64344793))) (node (node (lf 112794) (lf 19359870992) (lf 112794) (lf 112794)) (node (lf 17062723127) (lf 16515252381736) (lf 17062723127) (lf 17062723127)) (node (lf 113365) (lf 8314800089090056) (lf 113365) (lf 113365)) (node (lf 198925) (lf 8175853332626470) (lf 198925) (lf 198925))) (node (node (lf 14107824679) (lf 7261194137665552) (lf 14107824679) (lf 14107824679)) (node (lf 54365831) (lf 25786607662) (lf 54365831) (lf 54365831)) (node (lf 12674084653025320) (lf 19879962636) (lf 12674084653025320) (lf 12674084653025320)) (node (lf 217409) (lf 8316593237949496) (lf 217409) (lf 217409)))) (node (node (node (lf 4757210232804084740) (lf 26210232336) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 32257429648) (lf 25786610712) (lf 32257429648) (lf 32257429648)) (node (lf 15187877453) (lf 26876088378) (lf 15187877453) (lf 15187877453)) (node (lf 63299281) (lf 7331425174977550) (lf 63299281) (lf 63299281))) (node (node (lf 54862479) (lf 32540212) (lf 54862479) (lf 54862479)) (node (lf 8668024526163094) (lf 14177439082526) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 111303) (lf 29985120316) (lf 111303) (lf 111303)) (node (lf 66975475) (lf 8175440747327524) (lf 66975475) (lf 66975475))) (node (node (lf 15889) (lf 11564211523600) (lf 15889) (lf 15889)) (node (lf 25954184863) (lf 7261747114709032) (lf 25954184863) (lf 25954184863)) (node (lf 120551) (lf 8315212405953544) (lf 120551) (lf 120551)) (node (lf 214297) (lf 6697697913892906) (lf 214297) (lf 214297))) (node (node (lf 61166245) (lf 17474107537424) (lf 61166245) (lf 61166245)) (node (lf 31325523593) (lf 13769684058158) (lf 31325523593) (lf 31325523593)) (node (lf 62773995) (lf 13078996995084) (lf 62773995) (lf 62773995)) (node (lf 201041) (lf 14319978842172) (lf 201041) (lf 201041))))) (node (node (node (node (lf 99975) (lf 201065) (lf 8317006360119358) (lf 99975)) (node (lf 31451858058) (lf 14041341775896) (lf 31451858058) (lf 31451858058)) (node (lf 61709003) (lf 27669328948) (lf 61709003) (lf 61709003)) (node (lf 32408721069) (lf 31972685836) (lf 32408721069) (lf 32408721069))) (node (node (lf 44899979) (lf 27700010008) (lf 44899979) (lf 44899979)) (node (lf 15719492147) (lf 14183613110296) (lf 15719492147) (lf 15719492147)) (node (lf 32401366733) (lf 8458432923343948) (lf 32401366733) (lf 32401366733)) (node (lf 13097123365570612) (lf 8596276678510612) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 55913093) (lf 14594341644352) (lf 55913093) (lf 55913093)) (node (lf 25818393768) (lf 8458289310373918) (lf 25818393768) (lf 25818393768)) (node (lf 47643) (lf 15961199482888) (lf 47643) (lf 47643)) (node (lf 34291441343) (lf 8319476771639332) (lf 34291441343) (lf 34291441343))) (node (node (lf 5263725831013024772) (lf 19342580752) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 101059) (lf 23117981740) (lf 101059) (lf 101059)) (node (lf 62247653) (lf 8175849306094600) (lf 62247653) (lf 62247653)) (node (lf 212269) (lf 8317828309491754) (lf 212269) (lf 212269)))) (node (node (node (lf 18098693) (lf 199029) (lf 17624190737512) (lf 18098693)) (node (lf 62216869) (lf 17477865592856) (lf 62216869) (lf 62216869)) (node (lf 31867640517) (lf 27681397812) (lf 31867640517) (lf 31867640517)) (node (lf 6597218146260130862) (lf 34420609036) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 4866634042318787590) (lf 17480961031198) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 93751) (lf 6766965536346142) (lf 93751) (lf 93751)) (node (lf 58963) (lf 16236078474760) (lf 58963) (lf 58963)) (node (lf 66973415) (lf 16787446986772) (lf 66973415) (lf 66973415))) (node (node (lf 5047131659050690568) (lf 11564209942544) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16794286645) (lf 12529507523624) (lf 16794286645) (lf 16794286645)) (node (lf 128715) (lf 6695219449309192) (lf 128715) (lf 128715)) (node (lf 203659) (lf 8175441015762982) (lf 203659) (lf 203659))) (node (node (lf 31052354215) (lf 7471613176998928) (lf 31052354215) (lf 31052354215)) (node (lf 28642216581) (lf 7261197895761964) (lf 28642216581) (lf 28642216581)) (node (lf 64869095) (lf 17623897135112) (lf 64869095) (lf 64869095)) (node (lf 201017) (lf 17617734106162) (lf 201017) (lf 201017)))) (node (node (node (lf 39657095) (lf 211867) (lf 39657095) (lf 39657095)) (node (lf 50682537) (lf 28476205080) (lf 50682537) (lf 50682537)) (node (lf 32132931271) (lf 7473130105772086) (lf 32132931271) (lf 32132931271)) (node (lf 12955629021876304) (lf 11701385712654) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 2285640201) (lf 24470383662) (lf 2285640201) (lf 2285640201)) (node (lf 24878337687) (lf 8948671500015646) (lf 24878337687) (lf 24878337687)) (node (lf 8600134121530564) (lf 14523743364132) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 67490489) (lf 8174478674646052) (lf 67490489) (lf 67490489))) (node (node (lf 16530967) (lf 10877016751120) (lf 16530967) (lf 16530967)) (node (lf 8471211567) (lf 6767928951204904) (lf 8471211567) (lf 8471211567)) (node (lf 114335) (lf 6485350165793800) (lf 114335) (lf 114335)) (node (lf 208141) (lf 17620146888742) (lf 208141) (lf 208141))) (node (node (lf 14103628297) (lf 8950044010512400) (lf 14103628297) (lf 14103628297)) (node (lf 14114132549) (lf 34124359726) (lf 14114132549) (lf 14114132549)) (node (lf 61198025) (lf 12666410125324) (lf 61198025) (lf 61198025)) (node (lf 200005) (lf 8177092699136056) (lf 200005) (lf 200005)))) (node (node (node (lf 4758337233298133510) (lf 13426105548816) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 7932765715) (lf 32241644568) (lf 7932765715) (lf 7932765715)) (node (lf 10892382737) (lf 16520352668730) (lf 10892382737) (lf 10892382737)) (node (lf 67494633) (lf 17617724668942) (lf 67494633) (lf 67494633))) (node (node (lf 13380115) (lf 13218609922102) (lf 13380115) (lf 13380115)) (node (lf 8739122741) (lf 12528166399006) (lf 8739122741) (lf 8739122741)) (node (lf 108183) (lf 67223100) (lf 108183) (lf 108183)) (node (lf 13378667733375068) (lf 17616925126692) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 33297) (lf 6766963657297936) (lf 33297) (lf 33297)) (node (lf 25819966622) (lf 17477328762920) (lf 25819966622) (lf 25819966622)) (node (lf 124651) (lf 8597237140579336) (lf 124651) (lf 124651)) (node (lf 199973) (lf 13079533877290) (lf 199973) (lf 199973))) (node (node (lf 48583305) (lf 21220047896) (lf 48583305) (lf 48583305)) (node (lf 31329718981) (lf 16520084232238) (lf 31329718981) (lf 31329718981)) (node (lf 65920747) (lf 12667215434764) (lf 65920747) (lf 65920747)) (node (lf 217429) (lf 34411153468) (lf 217429) (lf 217429)))))) (node (node (node (node (node (lf 5639) (lf 207763) (lf 34414305340) (lf 5639)) (node (lf 7931189803) (lf 14039999593496) (lf 7931189803) (lf 7931189803)) (node (lf 31327621769) (lf 17483234322478) (lf 31327621769) (lf 31327621769)) (node (lf 8812479994762410) (lf 16240641856524) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 27022140041) (lf 23128201240) (lf 27022140041) (lf 27022140041)) (node (lf 24474633362) (lf 14182002491416) (lf 24474633362) (lf 24474633362)) (node (lf 15187876425) (lf 7472856570040384) (lf 15187876425) (lf 15187876425)) (node (lf 30729779) (lf 8388193296097294) (lf 30729779) (lf 30729779))) (node (node (lf 47001235) (lf 26894700602) (lf 47001235) (lf 47001235)) (node (lf 8739121705) (lf 16513910207518) (lf 8739121705) (lf 8739121705)) (node (lf 8670640303869078) (lf 34420670056) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17077952063) (lf 16239836559396) (lf 17077952063) (lf 17077952063))) (node (node (lf 22051) (lf 11564231970832) (lf 22051) (lf 22051)) (node (lf 98881) (lf 14179318127660) (lf 98881) (lf 98881)) (node (lf 8530729332999330) (lf 17616917786632) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 197927) (lf 16378081343530) (lf 197927) (lf 197927)))) (node (node (node (lf 99987) (lf 199021) (lf 17623911290942) (lf 99987)) (node (lf 8199099917) (lf 23097530392) (lf 8199099917) (lf 8199099917)) (node (lf 105037) (lf 14182002491444) (lf 105037) (lf 105037)) (node (lf 16524545476812) (lf 16243326221324) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 10346570253) (lf 34142485528) (lf 10346570253) (lf 10346570253)) (node (lf 8202250773) (lf 16520352668696) (lf 8202250773) (lf 8202250773)) (node (lf 32401365705) (lf 16520355831886) (lf 32401365705) (lf 32401365705)) (node (lf 64342741) (lf 6907839122527252) (lf 64342741) (lf 64342741))) (node (node (lf 41758355) (lf 26222852160) (lf 41758355) (lf 41758355)) (node (lf 5658706694147429402) (lf 11842312230952) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 12182188888462362) (lf 5780013451320328) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 9024755801373886) (lf 17624978221092) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 8033879178167428) (lf 12526286301200) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5839625836689654788) (lf 12530062748716) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 62245573) (lf 8316999112361992) (lf 62245573) (lf 62245573)) (node (lf 202035) (lf 8386548860481586) (lf 202035) (lf 202035)))) (node (node (node (lf 43330181) (lf 215971) (lf 43330181) (lf 43330181)) (node (lf 8468059663) (lf 26862443544) (lf 8468059663) (lf 8468059663)) (node (lf 16247378252996) (lf 14592978744374) (lf 16247378252996) (lf 16247378252996)) (node (lf 34288293583) (lf 8384070127462414) (lf 34288293583) (lf 34288293583))) (node (node (lf 21378702983) (lf 23128202284) (lf 21378702983) (lf 21378702983)) (node (lf 5586648824694721558) (lf 8948396622106654) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108179) (lf 28366627852) (lf 108179) (lf 108179)) (node (lf 64875193) (lf 6485353923890212) (lf 64875193) (lf 64875193))) (node (node (lf 79507) (lf 19342569488) (lf 79507) (lf 79507)) (node (lf 97855) (lf 22581107752) (lf 97855) (lf 97855)) (node (lf 47701) (lf 6274106492733448) (lf 47701) (lf 47701)) (node (lf 220075) (lf 13491315439654) (lf 220075) (lf 220075))) (node (node (lf 8104935117636742) (lf 14038120559632) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8036632797480068) (lf 7191378906877996) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64868007) (lf 12663457324044) (lf 64868007) (lf 64868007)) (node (lf 219451) (lf 13493731358776) (lf 219451) (lf 219451)))) (node (node (node (lf 6977933276680327) (lf 221567) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 63265425) (lf 13218583964696) (lf 63265425) (lf 63265425)) (node (lf 7825252091006094) (lf 16517134606390) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32409246417) (lf 8386544028643342) (lf 32409246417) (lf 32409246417))) (node (node (lf 21242383) (lf 25812566062) (lf 21242383) (lf 21242383)) (node (lf 24608853655) (lf 14177439079454) (lf 24608853655) (lf 24608853655)) (node (lf 61017) (lf 16247770109988) (lf 61017) (lf 61017)) (node (lf 17625267679416) (lf 12254094320676) (lf 17625267679416) (lf 17625267679416))) (node (node (lf 15277104901262) (lf 7047751441333264) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062196767) (lf 7050091124785192) (lf 17062196767) (lf 17062196767)) (node (lf 54887) (lf 8314937528044552) (lf 54887) (lf 54887)) (node (lf 208143) (lf 12254899627050) (lf 208143) (lf 208143))) (node (node (lf 31317118629) (lf 8458287431325712) (lf 31317118629) (lf 31317118629)) (node (lf 5911824443228325896) (lf 24460160046) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 63296169) (lf 15964957591564) (lf 63296169) (lf 63296169)) (node (lf 212301) (lf 17623909718072) (lf 212301) (lf 212301))))) (node (node (node (node (lf 71301) (lf 217441) (lf 16386939738172) (lf 71301)) (node (lf 5372023466279846922) (lf 17475986537496) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8177095005538440) (lf 24442858548) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16806894125) (lf 24711819276) (lf 16806894125) (lf 16806894125))) (node (node (lf 13766479907972) (lf 51144728) (lf 13766479907972) (lf 13766479907972)) (node (lf 16654588003474) (lf 17480549957656) (lf 16654588003474) (lf 16654588003474)) (node (lf 15187876369) (lf 7473131447949376) (lf 15187876369) (lf 15187876369)) (node (lf 64874163) (lf 17623361835022) (lf 64874163) (lf 64874163))) (node (node (lf 11415071251) (lf 51181626) (lf 11415071251) (lf 11415071251)) (node (lf 5622748059043647512) (lf 7190827272011806) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 23374361) (lf 11700575672328) (lf 23374361) (lf 23374361)) (node (lf 26267917802558) (lf 8175853064191012) (lf 26267917802558) (lf 26267917802558))) (node (node (lf 87715) (lf 6415394811697168) (lf 87715) (lf 87715)) (node (lf 21998972991544) (lf 12530044397612) (lf 21998972991544) (lf 21998972991544)) (node (lf 27576901) (lf 15961199507464) (lf 27576901) (lf 27576901)) (node (lf 207143) (lf 8175853869497386) (lf 207143) (lf 207143)))) (node (node (node (lf 5509637) (lf 209263) (lf 17623912863812) (lf 5509637)) (node (lf 14645746213) (lf 13217241782296) (lf 14645746213) (lf 14645746213)) (node (lf 14649952781) (lf 17480549957684) (lf 14649952781) (lf 14649952781)) (node (lf 16317982808236) (lf 16244131530764) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 9434640309819914) (lf 26213902366) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 15718443541) (lf 17486992433176) (lf 15718443541) (lf 15718443541)) (node (lf 16520780028104) (lf 15346490689544) (lf 16520780028104) (lf 16520780028104)) (node (lf 31247927) (lf 17616115622932) (lf 31247927) (lf 31247927))) (node (node (lf 48049799) (lf 14183106911304) (lf 48049799) (lf 48049799)) (node (lf 8740173365) (lf 7048716735240232) (lf 8740173365) (lf 8740173365)) (node (lf 128733) (lf 6694807132445704) (lf 128733) (lf 128733)) (node (lf 34560926401) (lf 17615046595622) (lf 34560926401) (lf 34560926401))) (node (node (lf 7394316839) (lf 14587878467600) (lf 7394316839) (lf 7394316839)) (node (lf 28642218693) (lf 14179318133804) (lf 28642218693) (lf 28642218693)) (node (lf 60132005) (lf 8388192490790920) (lf 60132005) (lf 60132005)) (node (lf 219445) (lf 15966836652082) (lf 219445) (lf 219445)))) (node (node (node (lf 3936775) (lf 212349) (lf 3936775) (lf 3936775)) (node (lf 14914706983) (lf 32529432) (lf 14914706983) (lf 14914706983)) (node (lf 14919441935) (lf 7050093003833398) (lf 14919441935) (lf 14919441935)) (node (lf 17487022116046) (lf 8314800894396430) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 27824823943) (lf 13217267744812) (lf 27824823943) (lf 27824823943)) (node (lf 25684176563) (lf 11840971626526) (lf 25684176563) (lf 25684176563)) (node (lf 6128138514200037396) (lf 31733897228) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 67496681) (lf 8314941286140964) (lf 67496681) (lf 67496681))) (node (node (lf 78996) (lf 14175560019984) (lf 78996) (lf 78996)) (node (lf 17062723131) (lf 13216704915496) (lf 17062723131) (lf 17062723131)) (node (lf 32815701) (lf 6907425195051016) (lf 32815701) (lf 32815701)) (node (lf 204041) (lf 16377544472614) (lf 204041) (lf 204041))) (node (node (lf 5513169417) (lf 17474107503632) (lf 5513169417) (lf 5513169417)) (node (lf 60658375) (lf 17477865633836) (lf 60658375) (lf 60658375)) (node (lf 15194180169) (lf 16236883745804) (lf 15194180169) (lf 15194180169)) (node (lf 209815) (lf 16379960391736) (lf 209815) (lf 209815)))) (node (node (node (lf 9804456457) (lf 11222518873104) (lf 9804456457) (lf 9804456457)) (node (lf 63275665) (lf 16517131430936) (lf 63275665) (lf 63275665)) (node (lf 107089) (lf 17480549957690) (lf 107089) (lf 107089)) (node (lf 63299305) (lf 16236883769358) (lf 63299305) (lf 63299305))) (node (node (lf 21242377) (lf 25812566068) (lf 21242377) (lf 21242377)) (node (lf 6697699689188502) (lf 13215362738206) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 60951) (lf 29975148586) (lf 60951) (lf 60951)) (node (lf 33356411) (lf 12666411184164) (lf 33356411) (lf 33356411))) (node (node (lf 7824008685366414) (lf 10877037198352) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062190623) (lf 13216720650280) (lf 17062190623) (lf 17062190623)) (node (lf 124645) (lf 6907837511914504) (lf 124645) (lf 124645)) (node (lf 205077) (lf 8386135469876266) (lf 205077) (lf 205077))) (node (node (lf 31317118601) (lf 8951418400057360) (lf 31317118601) (lf 31317118601)) (node (lf 31325523653) (lf 32241644590) (lf 31325523653) (lf 31325523653)) (node (lf 29153899) (lf 11704602217484) (lf 29153899) (lf 29153899)) (node (lf 215375) (lf 16243326221372) (lf 215375) (lf 215375))))) (node (node (node (node (lf 71303) (lf 207203) (lf 34423760956) (lf 71303)) (node (lf 31452124834) (lf 12529507520536) (lf 31452124834) (lf 31452124834)) (node (lf 104011) (lf 24460160052) (lf 104011) (lf 104011)) (node (lf 6561189211801688108) (lf 27938289676) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 3938827) (lf 26222821400) (lf 3938827) (lf 3938827)) (node (lf 15718443571) (lf 16519547359256) (lf 15718443571) (lf 15718443571)) (node (lf 29663761) (lf 7262026287585352) (lf 29663761) (lf 29663761)) (node (lf 16807945781) (lf 6274108103346196) (lf 16807945781) (lf 16807945781))) (node (node (lf 4974933052512019460) (lf 14044585826368) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 50688695) (lf 13215378472990) (lf 50688695) (lf 50688695)) (node (lf 111317) (lf 13074970449928) (lf 111317) (lf 111317)) (node (lf 34560931519) (lf 8317827504185380) (lf 34560931519) (lf 34560931519))) (node (node (lf 13569907237) (lf 8948669620967440) (lf 13569907237) (lf 13569907237)) (node (lf 67470009) (lf 14179318130732) (lf 67470009) (lf 67470009)) (node (lf 30722629) (lf 34395420680) (lf 30722629) (lf 30722629)) (node (lf 203051) (lf 7331841249937450) (lf 203051) (lf 203051)))) (node (node (node (lf 9705989) (lf 218023) (lf 17624184446032) (lf 9705989)) (node (lf 45438629) (lf 14591636559896) (lf 45438629) (lf 45438629)) (node (lf 29717011141) (lf 16520084232244) (lf 29717011141) (lf 29717011141)) (node (lf 17075330607) (lf 16383181627404) (lf 17075330607) (lf 17075330607))) (node (node (lf 10615529999) (lf 14182426123294) (lf 10615529999) (lf 10615529999)) (node (lf 15717386773) (lf 11566092144670) (lf 15717386773) (lf 15717386773)) (node (lf 16520780026000) (lf 14527762571272) (lf 16520780026000) (lf 16520780026000)) (node (lf 126647) (lf 13076581087252) (lf 126647) (lf 126647))) (node (node (lf 7656974857) (lf 27431598156) (lf 7656974857) (lf 7656974857)) (node (lf 16793237045) (lf 8456091629279272) (lf 16793237045) (lf 16793237045)) (node (lf 108235) (lf 8383657005292552) (lf 108235) (lf 108235)) (node (lf 199555) (lf 12666679619622) (lf 199555) (lf 199555))) (node (node (lf 5299825683971458054) (lf 12526287350800) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28641168005) (lf 17477865600044) (lf 28641168005) (lf 28641168005)) (node (lf 27577895) (lf 17623360262152) (lf 27577895) (lf 27577895)) (node (lf 214327) (lf 34406430770) (lf 214327) (lf 214327)))) (node (node (node (lf 39654023) (lf 219517) (lf 39654023) (lf 39654023)) (node (lf 10633247847109646) (lf 25786607640) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 11759150178274318) (lf 8457467897872438) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 15195757137) (lf 6696457205206030) (lf 15195757137) (lf 15195757137))) (node (node (lf 14177456430726) (lf 26217609260) (lf 14177456430726) (lf 14177456430726)) (node (lf 25684176551) (lf 7470927861274654) (lf 25684176551) (lf 25684176551)) (node (lf 29718055573) (lf 14523739169812) (lf 29718055573) (lf 29718055573)) (node (lf 64344761) (lf 11704338502692) (lf 64344761) (lf 64344761))) (node (node (lf 57750676) (lf 17474107486224) (lf 57750676) (lf 57750676)) (node (lf 8740691487) (lf 22581110824) (lf 8740691487) (lf 8740691487)) (node (lf 113357) (lf 8596275067897864) (lf 113357) (lf 113357)) (node (lf 199949) (lf 8386959566732326) (lf 199949) (lf 199949))) (node (node (lf 14103629321) (lf 7472300371771408) (lf 14103629321) (lf 14103629321)) (node (lf 60657287) (lf 27400366126) (lf 60657287) (lf 60657287)) (node (lf 6489131342348980264) (lf 11429454825484) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 219457) (lf 8386961982651448) (lf 219457) (lf 219457)))) (node (node (node (lf 4758336132710927364) (lf 13424763366416) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 32262674576) (lf 26862449688) (lf 32262674576) (lf 32262674576)) (node (lf 10892384785) (lf 14595931543610) (lf 10892384785) (lf 10892384785)) (node (lf 63298281) (lf 8175850111400974) (lf 63298281) (lf 63298281))) (node (node (lf 54862473) (lf 51181620) (lf 54862473) (lf 54862473)) (node (lf 8668436978551958) (lf 16513910204446) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126681) (lf 31730751548) (lf 126681) (lf 126681)) (node (lf 66975467) (lf 8316178236731428) (lf 66975467) (lf 66975467))) (node (node (lf 33311) (lf 11564213096464) (lf 33311) (lf 33311)) (node (lf 34276212407) (lf 8458015774642216) (lf 34276212407) (lf 34276212407)) (node (lf 124647) (lf 12250336224264) (lf 124647) (lf 124647)) (node (lf 218399) (lf 8316179042037802) (lf 218399) (lf 218399))) (node (node (lf 24874666633) (lf 11566088993816) (lf 24874666633) (lf 24874666633)) (node (lf 29180138181) (lf 17480549957678) (lf 29180138181) (lf 29180138181)) (node (lf 65919723) (lf 16240104983564) (lf 65919723) (lf 65919723)) (node (lf 211285) (lf 15969252575292) (lf 211285) (lf 211285))))) (node (node (node (node (lf 75403) (lf 202089) (lf 8177093504442430) (lf 75403)) (node (lf 88621) (lf 14591099686936) (lf 88621) (lf 88621)) (node (lf 53843595) (lf 32241644596) (lf 53843595) (lf 53843595)) (node (lf 31871310509) (lf 32779565068) (lf 31871310509) (lf 31871310509))) (node (node (lf 53288587) (lf 28505319448) (lf 53288587) (lf 53288587)) (node (lf 7126927893) (lf 14595931543576) (lf 7126927893) (lf 7126927893)) (node (lf 28105874065) (lf 14595942033484) (lf 28105874065) (lf 28105874065)) (node (lf 13096641922902068) (lf 17614236567572) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 28493292676) (lf 14594751899712) (lf 28493292676) (lf 28493292676)) (node (lf 8471737907) (lf 14040012199966) (lf 8471737907) (lf 8471737907)) (node (lf 42571) (lf 16236078438408) (lf 42571) (lf 42571)) (node (lf 34290392767) (lf 17623367602212) (lf 34290392767) (lf 34290392767))) (node (node (lf 5263726380768838660) (lf 13213483686928) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 102083) (lf 17477865596972) (lf 102083) (lf 102083)) (node (lf 64344805) (lf 8316586795498504) (lf 64344805) (lf 64344805)) (node (lf 216365) (lf 17620147937322) (lf 216365) (lf 216365)))) (node (node (node (lf 18106885) (lf 200053) (lf 17624996046952) (lf 18106885)) (node (lf 31720821924) (lf 13655064) (lf 31720821924) (lf 31720821924)) (node (lf 8318658068976836) (lf 17482429013044) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288819947) (lf 16386939738124) (lf 34288819947) (lf 34288819947))) (node (node (lf 4866635141830415366) (lf 11842341328936) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8470687283) (lf 7189178004557854) (lf 8470687283) (lf 8470687283)) (node (lf 42515) (lf 34415120392) (lf 42515) (lf 42515)) (node (lf 66973367) (lf 34398566420) (lf 66973367) (lf 66973367))) (node (node (lf 79387) (lf 11839088898064) (lf 79387) (lf 79387)) (node (lf 16794286637) (lf 22563806248) (lf 16794286637) (lf 16794286637)) (node (lf 104091) (lf 7328538151626760) (lf 104091) (lf 104091)) (node (lf 205711) (lf 8316178505166886) (lf 205711) (lf 205711))) (node (node (lf 31052353159) (lf 8456775602826256) (lf 31052353159) (lf 31052353159)) (node (lf 8036632798268098) (lf 7472304129867820) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61198023) (lf 17624970881032) (lf 61198023) (lf 61198023)) (node (lf 205113) (lf 8317829383233586) (lf 205113) (lf 205113)))) (node (node (node (lf 43851399) (lf 213375) (lf 43851399) (lf 43851399)) (node (lf 45437585) (lf 32241641496) (lf 45437585) (lf 45437585)) (node (lf 28105870991) (lf 8458292531599414) (lf 28105870991) (lf 28105870991)) (node (lf 25303962933328) (lf 7330050785432590) (lf 25303962933328) (lf 25303962933328))) (node (node (lf 4464141) (lf 26220194862) (lf 4464141) (lf 4464141)) (node (lf 33200369319) (lf 21220056094) (lf 33200369319) (lf 33200369319)) (node (lf 7755433910044820) (lf 28362962980) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 67482297) (lf 8315216164049956) (lf 67482297) (lf 67482297))) (node (node (lf 16530959) (lf 10877018323984) (lf 16530959) (lf 16530959)) (node (lf 8471211551) (lf 8949360036965416) (lf 8471211551) (lf 8471211551)) (node (lf 47268802640) (lf 11425702497288) (lf 47268802640) (lf 47268802640)) (node (lf 197903) (lf 17623368126502) (lf 197903) (lf 197903))) (node (node (lf 14107824649) (lf 7191375148781584) (lf 14107824649) (lf 14107824649)) (node (lf 10890807817) (lf 24442858542) (lf 10890807817) (lf 10890807817)) (node (lf 61197993) (lf 22027454476) (lf 61197993) (lf 61197993)) (node (lf 202053) (lf 8599305167347768) (lf 202053) (lf 202053)))) (node (node (node (lf 4758337233298133508) (lf 17480957361168) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 7933290003) (lf 32535576) (lf 7933290003) (lf 7933290003)) (node (lf 29663823) (lf 32244817978) (lf 29663823) (lf 29663823)) (node (lf 63296209) (lf 7331837491841038) (lf 63296209) (lf 63296209))) (node (node (lf 4938833749578622995) (lf 13426115510326) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 7664855593) (lf 6767927609027614) (lf 7664855593) (lf 7664855593)) (node (lf 114375) (lf 34415148094) (lf 114375) (lf 114375)) (node (lf 13378667733366844) (lf 13078728570916) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 19799807111184) (lf 7048438636105744) (lf 19799807111184) (lf 19799807111184)) (node (lf 34141732534) (lf 23099104300) (lf 34141732534) (lf 34141732534)) (node (lf 120515) (lf 12662653087752) (lf 120515) (lf 120515)) (node (lf 202021) (lf 13491852310570) (lf 202021) (lf 202021))) (node (node (lf 61174441) (lf 12528165338136) (lf 61174441) (lf 61174441)) (node (lf 29178038921) (lf 14596199980078) (lf 29178038921) (lf 29178038921)) (node (lf 62772939) (lf 22832763916) (lf 62772939) (lf 62772939)) (node (lf 218453) (lf 15970863194172) (lf 218453) (lf 218453)))))) (node (node (node (node (node (lf 9735) (lf 211297) (lf 16248963387452) (lf 9735)) (node (lf 7931188747) (lf 14589757504536) (lf 7931188747) (lf 7931188747)) (node (lf 31329718921) (lf 32244817966) (lf 31329718921) (lf 31329718921)) (node (lf 121453) (lf 16378081334284) (lf 121453) (lf 121453))) (node (node (lf 11564235426948) (lf 26217568280) (lf 11564235426948) (lf 11564235426948)) (node (lf 32528492194) (lf 14594320924696) (lf 32528492194) (lf 32528492194)) (node (lf 10891858449) (lf 8458018995867712) (lf 10891858449) (lf 10891858449)) (node (lf 6669628066400871474) (lf 17620140597262) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 47003283) (lf 27431573562) (lf 47003283) (lf 47003283)) (node (lf 8739121689) (lf 21238936606) (lf 8739121689) (lf 8739121689)) (node (lf 111193) (lf 9776422983688) (lf 111193) (lf 111193)) (node (lf 17076903487) (lf 16377276037156) (lf 17076903487) (lf 17076903487))) (node (node (lf 26147) (lf 8948394743058448) (lf 26147) (lf 26147)) (node (lf 8740698681) (lf 16515789249580) (lf 8740698681) (lf 8740698681)) (node (lf 117349) (lf 13074970474504) (lf 117349) (lf 117349)) (node (lf 200999) (lf 16790399776810) (lf 200999) (lf 200999)))) (node (node (node (lf 6836920372497540) (lf 203117) (lf 17624179727422) (lf 6836920372497540)) (node (lf 14645746219) (lf 23099103256) (lf 14645746219) (lf 14645746219)) (node (lf 14651005509) (lf 14594320924724) (lf 14651005509) (lf 14651005509)) (node (lf 16524545476780) (lf 16380765699084) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 9432437527680004) (lf 11841668929566) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 15719494197) (lf 16521157978136) (lf 15719494197) (lf 15719494197)) (node (lf 28105347729) (lf 17482429036622) (lf 28105347729) (lf 28105347729)) (node (lf 32946899156) (lf 8385582761268244) (lf 32946899156) (lf 32946899156))) (node (node (lf 48049811) (lf 17480559688768) (lf 48049811) (lf 48049811)) (node (lf 5660817894048293930) (lf 6415398032922664) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 114397) (lf 5850382196022280) (lf 114397) (lf 114397)) (node (lf 8989227831901374) (lf 11704606938150) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 15690632610948) (lf 19342583824) (lf 15690632610948) (lf 15690632610948)) (node (lf 5840188786643076100) (lf 13217241789484) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245541) (lf 8387367857063944) (lf 62245541) (lf 62245541)) (node (lf 211253) (lf 8597655094587442) (lf 211253) (lf 211253)))) (node (node (node (lf 51718789) (lf 199555) (lf 51718789) (lf 51718789)) (node (lf 14914706987) (lf 27400363032) (lf 14914706987) (lf 14914706987)) (node (lf 16247379040964) (lf 16517131433014) (lf 16247379040964) (lf 16247379040964)) (node (lf 17487022118118) (lf 11289068849166) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 27821153927) (lf 23128205356) (lf 27821153927) (lf 27821153927)) (node (lf 5588619561984091174) (lf 11840968480798) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 109141) (lf 55343116) (lf 109141) (lf 109141)) (node (lf 67497705) (lf 11429460593700) (lf 67497705) (lf 67497705))) (node (node (lf 79499) (lf 13213483675664) (lf 79499) (lf 79499)) (node (lf 8740697655) (lf 17477328722984) (lf 8740697655) (lf 8740697655)) (node (lf 47693) (lf 6485212726839304) (lf 47693) (lf 47693)) (node (lf 198921) (lf 14315952306214) (lf 198921) (lf 198921))) (node (node (lf 15829951136902) (lf 14587878470672) (lf 15829951136902) (lf 15829951136902)) (node (lf 101959) (lf 8458016311513132) (lf 101959) (lf 101959)) (node (lf 60657319) (lf 19074653196) (lf 60657319) (lf 60657319)) (node (lf 220475) (lf 14318368225336) (lf 220475) (lf 220475)))) (node (node (node (lf 70153) (lf 25812567616) (lf 70153) (lf 70153)) (node (lf 50680465) (lf 14043220831256) (lf 50680465) (lf 50680465)) (node (lf 8389164252632206) (lf 8953347645694006) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 63299309) (lf 13488094214158) (lf 63299309) (lf 63299309))) (node (node (lf 4463113) (lf 26222821422) (lf 4463113) (lf 4463113)) (node (lf 33199842983) (lf 17475986545694) (lf 33199842983) (lf 33199842983)) (node (lf 45591) (lf 34415134756) (lf 45591) (lf 45591)) (node (lf 16937801330872) (lf 8386134664569892) (lf 16937801330872) (lf 16937801330872))) (node (node (lf 15281266963606) (lf 7188488930737168) (lf 15281266963606) (lf 15281266963606)) (node (lf 8470158879) (lf 7261197358891048) (lf 8470158879) (lf 8470158879)) (node (lf 6381115388755739682) (lf 17614501858312) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 214291) (lf 6697285597029418) (lf 214291) (lf 214291))) (node (node (lf 48583335) (lf 14038133151760) (lf 48583335) (lf 48583335)) (node (lf 5912387943877872648) (lf 17479207775278) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61182633) (lf 16239836547084) (lf 61182633) (lf 61182633)) (node (lf 216397) (lf 13494536666172) (lf 216397) (lf 216397))))) (node (node (node (node (lf 75397) (lf 218465) (lf 16799258171452) (lf 75397)) (node (lf 5372024290913567754) (lf 11842310131736) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8177644761352328) (lf 13218583964724) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 15195216429) (lf 16242520911884) (lf 15195216429) (lf 15195216429))) (node (node (lf 13766481744518) (lf 26220194840) (lf 13766481744518) (lf 13766481744518)) (node (lf 8202250803) (lf 14045636759576) (lf 8202250803) (lf 8202250803)) (node (lf 29663817) (lf 8458293873776704) (lf 29663817) (lf 29663817)) (node (lf 65922739) (lf 8390117441460238) (lf 65922739) (lf 65922739))) (node (node (lf 11422411283) (lf 34142485562) (lf 11422411283) (lf 11422411283)) (node (lf 10981929802819624) (lf 7261196016713758) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 45641) (lf 12250333583368) (lf 45641) (lf 45641)) (node (lf 26267916753982) (lf 8316590553594916) (lf 26267916753982) (lf 26267916753982))) (node (node (lf 91811) (lf 11839092578320) (lf 91811) (lf 91811)) (node (lf 50691769) (lf 13217241786412) (lf 50691769) (lf 50691769)) (node (lf 27576869) (lf 16236078462984) (lf 27576869) (lf 27576869)) (node (lf 208167) (lf 8316591358901290) (lf 208167) (lf 208167)))) (node (node (node (lf 9703941) (lf 211313) (lf 17623379136592) (lf 9703941)) (node (lf 14641547789) (lf 13766999693336) (lf 14641547789) (lf 14641547789)) (node (lf 5984586550283113540) (lf 14183076237364) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16524543891628) (lf 34411153420) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 9434640309031940) (lf 26213905438) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8201194005) (lf 34124396568) (lf 8201194005) (lf 8201194005)) (node (lf 14390073069712) (lf 15346759126024) (lf 14390073069712) (lf 14390073069712)) (node (lf 126707) (lf 12664263700500) (lf 126707) (lf 126707))) (node (node (lf 12528190825606) (lf 16519569137736) (lf 12528190825606) (lf 12528190825606)) (node (lf 8740173357) (lf 7189454224644136) (lf 8740173357) (lf 8740173357)) (node (lf 113307) (lf 7328125834763272) (lf 113307) (lf 113307)) (node (lf 67494593) (lf 12254362756134) (lf 67494593) (lf 67494593))) (node (node (lf 5298136284355380230) (lf 16512031156240) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 30789702341) (lf 14591636567084) (lf 30789702341) (lf 30789702341)) (node (lf 8601235784829092) (lf 8599298724896776) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 220469) (lf 16241715607602) (lf 220469) (lf 220469)))) (node (node (node (lf 10228231) (lf 213919) (lf 10228231) (lf 10228231)) (node (lf 14910508559) (lf 34124356632) (lf 14910508559) (lf 14910508559)) (node (lf 11759150178276422) (lf 7190830493237302) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 17486886587598) (lf 8385169639098382) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10877042234502) (lf 13426112888876) (lf 10877042234502) (lf 10877042234502)) (node (lf 24878343847) (lf 6767240414255134) (lf 24878343847) (lf 24878343847)) (node (lf 6128983214411523092) (lf 67216908) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 67496665) (lf 17614509198372) (lf 67496665) (lf 67496665))) (node (node (lf 57750676) (lf 14587878453264) (lf 57750676) (lf 57750676)) (node (lf 8740695599) (lf 14041341782056) (lf 8740695599) (lf 8740695599)) (node (lf 32815693) (lf 7329637663262728) (lf 32815693) (lf 32815693)) (node (lf 206089) (lf 16789862905894) (lf 206089) (lf 206089))) (node (node (lf 14103629349) (lf 7050087903559696) (lf 14103629349) (lf 14103629349)) (node (lf 52792967) (lf 24441808942) (lf 52792967) (lf 52792967)) (node (lf 15194165801) (lf 16374323223564) (lf 15194165801) (lf 15194165801)) (node (lf 211265) (lf 16792278825016) (lf 211265) (lf 211265)))) (node (node (node (lf 9808650761) (lf 13421542128656) (lf 9808650761) (lf 9808650761)) (node (lf 25814978704) (lf 24460160024) (lf 25814978704) (lf 25814978704)) (node (lf 10892384841) (lf 14183076237370) (lf 10892384841) (lf 10892384841)) (node (lf 34557255377) (lf 16374323247118) (lf 34557255377) (lf 34557255377))) (node (node (lf 38084233) (lf 26222821428) (lf 38084233) (lf 38084233)) (node (lf 8668436978558118) (lf 13765120649246) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 12041175985327126) (lf 28366633010) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 32831035) (lf 6697697108586532) (lf 32831035) (lf 32831035))) (node (node (lf 17055257) (lf 8947707548285968) (lf 17055257) (lf 17055257)) (node (lf 5730834862954798110) (lf 8950047231737896) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 117443) (lf 7330049980126216) (lf 117443) (lf 117443)) (node (lf 206101) (lf 17616121390122) (lf 206101) (lf 206101))) (node (node (lf 48583333) (lf 16512034332688) (lf 48583333) (lf 48583333)) (node (lf 27030030985) (lf 32535598) (lf 27030030985) (lf 27030030985)) (node (lf 28628523) (lf 12666678561804) (lf 28628523) (lf 28628523)) (node (lf 216399) (lf 16793084132412) (lf 216399) (lf 216399))))) (node (node (node (node (lf 75399) (lf 209251) (lf 7331843934292030) (lf 75399)) (node (lf 16103487915146) (lf 22563803160) (lf 16103487915146) (lf 16103487915146)) (node (lf 20748875) (lf 25786610740) (lf 20748875) (lf 20748875)) (node (lf 6561611424266754092) (lf 31165806604) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 11278859) (lf 26894700568) (lf 11278859) (lf 11278859)) (node (lf 8201201189) (lf 26876088344) (lf 8201201189) (lf 8201201189)) (node (lf 6056784125626454032) (lf 8458294947518536) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 16807938613) (lf 6485214337452052) (lf 16807938613) (lf 16807938613))) (node (node (lf 9716666117399556) (lf 14044996081728) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 48590505) (lf 8950045889560606) (lf 48590505) (lf 48590505)) (node (lf 111305) (lf 13487288883208) (lf 111305) (lf 111305)) (node (lf 34560929519) (lf 8599302482993188) (lf 34560929519) (lf 34560929519))) (node (node (lf 5262036981152760836) (lf 19341007888) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 34410429624) (lf 14591636564012) (lf 34410429624) (lf 34410429624)) (node (lf 30722597) (lf 6909211901459464) (lf 30722597) (lf 30722597)) (node (lf 207147) (lf 8598478654572586) (lf 207147) (lf 207147)))) (node (node (node (lf 18094597) (lf 219505) (lf 17624989755472) (lf 18094597)) (node (lf 62216875) (lf 16515789248536) (lf 62216875) (lf 62216875)) (node (lf 31864494789) (lf 27412961332) (lf 31864494789) (lf 31864494789)) (node (lf 15195741743) (lf 34414305292) (lf 15195741743) (lf 15195741743))) (node (node (lf 10615537167) (lf 21918971934) (lf 10615537167) (lf 10615537167)) (node (lf 5550549658663143444) (lf 6415121812836382) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 16520779501712) (lf 15352396292104) (lf 16520779501712) (lf 16520779501712)) (node (lf 66973427) (lf 13488899520532) (lf 66973427) (lf 66973427))) (node (node (lf 14955017) (lf 32263436400) (lf 14955017) (lf 14955017)) (node (lf 16793237037) (lf 11842331105320) (lf 16793237037) (lf 16793237037)) (node (lf 128723) (lf 5991532002289672) (lf 128723) (lf 128723)) (node (lf 201607) (lf 6697697377021990) (lf 201607) (lf 201607))) (node (node (lf 5299825684776764422) (lf 6767925729979408) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 30788651653) (lf 7050091661656108) (lf 30788651653) (lf 30788651653)) (node (lf 29150759) (lf 8390116636153864) (lf 29150759) (lf 29150759)) (node (lf 220471) (lf 7331430006815794) (lf 220471) (lf 220471)))) (node (node (node (lf 43848327) (lf 221565) (lf 43848327) (lf 43848327)) (node (lf 10633247847107598) (lf 27400366104) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 11759150042745870) (lf 13218599698486) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 15195755089) (lf 7329775907523598) (lf 15195755089) (lf 15195755089))) (node (node (lf 14177456166022) (lf 17477875334188) (lf 14177456166022) (lf 14177456166022)) (node (lf 25684176535) (lf 8456090287101982) (lf 25684176535) (lf 25684176535)) (node (lf 32941386389) (lf 28358768660) (lf 32941386389) (lf 32941386389)) (node (lf 64336569) (lf 6696735035905060) (lf 64336569) (lf 64336569))) (node (node (lf 112788) (lf 5921851526102032) (lf 112788) (lf 112788)) (node (lf 17062723119) (lf 17477328726056) (lf 17062723119) (lf 17062723119)) (node (lf 114383) (lf 17614233421832) (lf 114383) (lf 114383)) (node (lf 203021) (lf 17617730960422) (lf 203021) (lf 203021))) (node (node (lf 7661177353) (lf 8457462797598736) (lf 7661177353) (lf 7661177353)) (node (lf 102985) (lf 32241641518) (lf 102985) (lf 102985)) (node (lf 12673603213496360) (lf 11704333781004) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 222127) (lf 7331843128985656) (lf 222127) (lf 222127)))) (node (node (node (lf 4758337232222555140) (lf 26210235408) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 32262672528) (lf 27400369176) (lf 32262672528) (lf 32262672528)) (node (lf 21274185) (lf 16520084232250) (lf 21274185) (lf 21274185)) (node (lf 67494637) (lf 8316587600804878) (lf 67494637) (lf 67494637))) (node (node (lf 27955371144) (lf 24470385718) (lf 27955371144) (lf 27955371144)) (node (lf 8668436843023510) (lf 21238933534) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111255) (lf 31733897276) (lf 111255) (lf 111255)) (node (lf 34157225194) (lf 8386546981433380) (lf 34157225194) (lf 34157225194))) (node (node (lf 12817) (lf 6415119933788176) (lf 12817) (lf 12817)) (node (lf 34276212383) (lf 8458290652551208) (lf 34276212383) (lf 34276212383)) (node (lf 118467) (lf 6697281033626632) (lf 118467) (lf 118467)) (node (lf 205089) (lf 8386547786739754) (lf 205089) (lf 205089))) (node (node (lf 31321313957) (lf 11840967949336) (lf 31321313957) (lf 31321313957)) (node (lf 31327621829) (lf 14183076237358) (lf 31327621829) (lf 31327621829)) (node (lf 62248651) (lf 34403273740) (lf 62248651) (lf 62248651)) (node (lf 212309) (lf 16244131530812) (lf 212309) (lf 212309))))) (node (node (node (node (lf 83595) (lf 204137) (lf 17620153180222) (lf 83595)) (node (lf 8199099941) (lf 16515252375576) (lf 8199099941) (lf 8199099941)) (node (lf 61710027) (lf 32535604) (lf 61710027) (lf 61710027)) (node (lf 32408717997) (lf 67139596) (lf 32408717997) (lf 32408717997))) (node (node (lf 44906123) (lf 32255041560) (lf 44906123) (lf 44906123)) (node (lf 15717393957) (lf 16520084232216) (lf 15717393957) (lf 15717393957)) (node (lf 32401366729) (lf 8951426453121100) (lf 32401366729) (lf 32401366729)) (node (lf 6705727163172169780) (lf 11427313110036) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 77335) (lf 16518487007296) (lf 77335) (lf 77335)) (node (lf 8471737899) (lf 8458426749328414) (lf 8471737899) (lf 8471737899)) (node (lf 63051) (lf 16373517916168) (lf 63051) (lf 63051)) (node (lf 9024756340350174) (lf 8390120394250276) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 5263726381305709572) (lf 16512031153168) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 104131) (lf 12530045447212) (lf 104131) (lf 104131)) (node (lf 61196997) (lf 8598061774306312) (lf 61196997) (lf 61196997)) (node (lf 210223) (lf 8319477576945706) (lf 210223) (lf 210223)))) (node (node (node (lf 39129733) (lf 202101) (lf 17624191786092) (lf 39129733)) (node (lf 8468059687) (lf 24441805848) (lf 8468059687) (lf 8468059687)) (node (lf 15146256012484) (lf 32244817972) (lf 15146256012484) (lf 15146256012484)) (node (lf 32409245391) (lf 34421659660) (lf 32409245391) (lf 32409245391))) (node (node (lf 4866635143709463558) (lf 13423427475496) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 7664854567) (lf 7470652983365662) (lf 7664854567) (lf 7664854567)) (node (lf 109267) (lf 34418266120) (lf 109267) (lf 109267)) (node (lf 64868023) (lf 17620142170132) (lf 64868023) (lf 64868023))) (node (node (lf 15482395) (lf 19339423760) (lf 15482395) (lf 15482395)) (node (lf 16793233965) (lf 13216704912424) (lf 16793233965) (lf 16793233965)) (node (lf 128667) (lf 8313700577454088) (lf 128667) (lf 128667)) (node (lf 206083) (lf 8386547249868838) (lf 206083) (lf 206083))) (node (node (lf 12529537205382) (lf 12526304652304) (lf 12529537205382) (lf 12529537205382)) (node (lf 7473132551373956) (lf 8457466555695148) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 61197991) (lf 11289062546444) (lf 61197991) (lf 61197991)) (node (lf 207161) (lf 17620150034482) (lf 207161) (lf 207161)))) (node (node (node (lf 52240007) (lf 215423) (lf 52240007) (lf 52240007)) (node (lf 63265449) (lf 32532504) (lf 63265449) (lf 63265449)) (node (lf 32132931215) (lf 8458429970553910) (lf 32132931215) (lf 32132931215)) (node (lf 25303962931280) (lf 8174475721856014) (lf 25303962931280) (lf 25303962931280))) (node (node (lf 10876100109) (lf 42759214) (lf 10876100109) (lf 10876100109)) (node (lf 25683650215) (lf 12528165346334) (lf 25683650215) (lf 25683650215)) (node (lf 8600134121530516) (lf 29973575716) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 61190841) (lf 8385584908751908) (lf 61190841) (lf 61190841))) (node (node (lf 10066995192540174) (lf 6414432739015696) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 17062196791) (lf 13216704918568) (lf 17062196791) (lf 17062196791)) (node (lf 52837) (lf 6696456399899656) (lf 52837) (lf 52837)) (node (lf 200975) (lf 17623904999462) (lf 200975) (lf 200975))) (node (node (lf 44388005) (lf 7261743893483536) (lf 44388005) (lf 44388005)) (node (lf 14116229701) (lf 13218583964718) (lf 14116229701) (lf 14116229701)) (node (lf 63296229) (lf 13078728558604) (lf 63296229) (lf 63296229)) (node (lf 206149) (lf 17620151607352) (lf 206149) (lf 206149)))) (node (node (node (lf 22720877191) (lf 21918923800) (lf 22720877191) (lf 22720877191)) (node (lf 5514450355327091730) (lf 34124362776) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 21274129) (lf 34124396602) (lf 21274129) (lf 21274129)) (node (lf 67494609) (lf 8387368662370318) (lf 67494609) (lf 67494609))) (node (node (lf 39660179) (lf 14044993460278) (lf 39660179) (lf 39660179)) (node (lf 7664855577) (lf 8456777481874462) (lf 7664855577) (lf 7664855577)) (node (lf 126663) (lf 34418293822) (lf 126663) (lf 126663)) (node (lf 13378667731269692) (lf 13491047004196) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 83491) (lf 7189176125509648) (lf 83491) (lf 83491)) (node (lf 34141732510) (lf 12530044394540) (lf 34141732510) (lf 34141732510)) (node (lf 120483) (lf 7331012052807688) (lf 120483) (lf 120483)) (node (lf 204069) (lf 14316489177130) (lf 204069) (lf 204069))) (node (node (lf 61166217) (lf 21221620760) (lf 61166217) (lf 61166217)) (node (lf 31325522569) (lf 27681397806) (lf 31325522569) (lf 31325522569)) (node (lf 62772907) (lf 13079533868044) (lf 62772907) (lf 62772907)) (node (lf 213335) (lf 16245742149692) (lf 213335) (lf 213335)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1a13a0d04c5711f8c566b74e7b33b8c4d0d4c3120068351315c49a1258c55223c3120d4422b08a9b5e2239b562d5820e0c48352006809268c9b46107885a5c984521099add223c88e6c542278268225223c88e083831239e9ade3a0cbf210a4e7b1129a31223c4fe083a132826944d08adac222382292c5cc5e3a9488f083888e6bc8576243c31224349c31cd80922d68781209c82e22846231cd80922d6878508adac213f9a7a083a13208a83920f99b522c58b6a209898e2649b461cd80922d687861eb8bae40f8e7a3de8621209dac208383122099b46024a0dd209c22a0f99b522da8b160e4830613f9a7a01d89c23288ba640c903639a8e6e3c28ed6209800e08b49c313f9a7a01d87421cc822a0f99b522da820e84c8b160e483063a08e6a3c283621888f763de8e6e39e8fb641e903e1d48d422708ba5188c6226bf49c30838d2613f996a3ac9b5630689c25cb4eb32d38c4e2f98bf26d34e831cc8b163ec903241d87562e98d422128e8108ac4fe69e820e84c9afe84a9b461cc8b2a01d89923ac9b522da83a63b48d4208a8f0a39a8fb240c87562e9884a3288e8330589026d5422b6bf83a62da830669e88260038e823288ba640d8e6e3b5a09a08a4e8369e9afe138870a187a09a3df822a3a08edd3b4c3a62da907a39b8f7640d861e2e9870a32884e13acc20e34ec3122d08345270caa62704c5f4238f21223c30613f9a7a083a1326bf81f6342857e1418f4639a9076223a12a6d18b2a2648d39223c20e84c9afe15f830634284fe69e81f61418f4639a8f720e48623826862113fc20e0c4808a13f9b562d3835113fda32303808a083a1320c484fe6b783520d0a11a2b68b422d68b560ef9b46107885a8429afe6b09af215f982235a85e627b8dcd220c38600a842d13fc452303808a083a1326bf83120d48ada2d68b566d19b5e216841e8459725107c88e2958881083c31210e847611a9b566c59a326b78bde04ba13e3179b462d6834e0e483be0f783e612d9ac26bf9b522da820e69e841e3ac89a613f4eb32c4873626389b26d78df21538d4241e907e39b8e7640d904e2eb8c2e1eb884a1e044ff1cd8eb21e2441f0c281f20819af2190857e1078f2a421851e3d284fd3acc04e2aa883a22149a700b8239083db522c49afe1cd8bde68c9b1610e8216019854a3b4a1466bc820e21287821e28a2626988221e7a0da0aa420f345812e2f7830a0578ea63ac8e6a3a08f22414841e30b86621458d4e611820e2a882a9851db5e37c9a7a019812e2f7843a65aa146855cc2e854c15e853d052852d00a3ac61471cd884a1e0878a28989bf2a989bd3b4c0661cd812e0c2864207d841e3c88e6a3a98ed2057822e212898e1e250273ab8fbb4218fb9317da3201b84766d5885a2c887326c5846a6b7a13e04b8bde0c2843a0c48c5e0d38ada2d59b5e37c8c2e412904e39a8e763c88fba107875619089926bca10a69e4c5f68c806e11d9b56216846a6b7812e10e83120ef83e66b09b522da902639a8c5d409db5668c8b221cc812e2f7830a6c58f22409841e2b386423419af2145a143081820e0a6613f04b8bde0c2843a0c4801e01480920229b4669e87322c8885a0578ea63ab8e6a39d8f223ee841e1d586422649af28479b5d84cc3de0c4a12a6d1a1320d1a13b0229a7a68c805200687320c48ad62c38b4e2d59b566d7885a26487563ee8e763ab842e6b7a13704b845205761330f7a12f0c4834184ac3120248b5a0d26127413a1234218ef910ccc060508431847cd16145611b8469a7a1499afe0f783460d08ad60068431149c5261569af26d78b5634585160078351846c08a0d083520f78ada2d59afe6d7a11714a9af2842c20614553bf2fc8c59317cea60574c576979b5a04d8bfe10b490f142850e0078ada0d449033158ad631741ab0c280a21208365069c1a600a81a923ada9e6c5855e69e48e7239890e842890a23793d5239c8ea84293c223993bd23ac90264b88ea64c4903246890264a61130c7a10f0a28515243c92624388f664d6083820a079842d3c64f288f24ee60870278b6a0d960838208ca682161070508a81840c1362fc843583fc18a8305b4f83f84866d687b66d360ff6b787b66b660fb33f84ed83dc23a0a760c30a182c91fdcaae83047db1fd87da28260f32ff8c9183bc51a2bd843582ce0b20b6a0eb0a5804d209cb6a0da481b20989e620660e71cd89b22d48789838c312837cb5a0d44bf72fe8bf62a060db0a2828e01360d7404a0d34278fed833c29605160cb42790113f8c8422354e8b3a28fe1831caae1e5883224c88c9830c7962344c9b2ff8435325cc9a2b98c9582fceea40890c582ec13e10c4fe73ed90923f960b72d98be231d60b309282920b660af17d868e13c859182ac4f21968571829c73224789121d360a332b8caa803609f0a182cd826da7a0999afd825cafe2b5a0930228351823c30a123863e105608b08185116f0c3020cd5a9b6a6806a0179a2d6a6dbc20159a99) (ReplayFast.packedGroup 6 0x1bd4e6f02d8a09350c206142c31e1424d3f0b086f534dd07a6bf820e6a7839612d84c26c58546509907a6bf820e6a79b161518396341c2ee4ba4c2f2dc8c8d08ac22a68c4ac704c8482106468341e9afe1c5820e6a785461a0478b1218789089c1f208182251e2cb6e85f42270839a9e69e80726bf854608945c3338872613b422f0c785be0e0422b2f5800e6b7843a41e9afe0839a9e0c0806a04b822a6d58be66c59b5a151822e3bc908e3c8841a82384866cc9ac216fa19d08bc43a41e9afe0839a9e0c0833e0cb8b1e0e59b522b19ac108ac20e6a78b2601a8af610e907a6bf831e0c0822a263851607c820669e85523b7822d08ac00e6b7812e2be8af62b5843a41e9afe0c7822a170801e145422b0839a9e2c9806a2bd8ad60c0815e3ab90863be833e155a169003c43a0c7846e6c59b5668c8d3669e822a003850d170c84a216878908ac20e6a783022c9806a41e9afe151833e3bf90564208efa4218eae0c78ada2bd8b023418d1610d9b5e006812637c8d3e84c815d003c31e08a857668c9b1641e9afe0839a9e0c0843a11b9b562c9806a151833e3bc908e3c28efe4158eda3bd90923dd831e10d8c9a2b58afa2f59b5a1708df26d79b620039b321c38c2e0ec8d9a6d44c2f41ea1766bf45c70318385003c57669e820e6a7806a41e9afe0c085be6b083962db836a0038225170c20e6a783022c9806a41e9afe6c585460cf8efe41590823be90863e4904e65a996e1a18c2e39b870e6d8884a2169b526cc9b4617085c61f6877a2638d9a3509b5d83bc31e16f851a83b8aea00a838d847c3020e5849a0d84d37081843a6c5846e6d59a320839a9e0c08b2601a907a6bf85460cf8efe41590820c785168478d066d78df234d61e308ea1df2a982a5140d08e1409a31876c13610b436f3c28f220db61cb87284e9875cc5e3bc4fbf4028fbd874cbf210b61cf3238e326d861cb06c814d871cb3631261c341d8ef186ec14629582a5144c31e2b68511850cada2bd8c596d3c44268c4edf3b7833e4028f0141ed07a18a831e850850941ee1ba0c7820e6a783028708576166859e6cc9ac240f907a6d48b1e2da839e0cd8ef24238f0a0da8362028847e1269a5e6b79b4e6d64f4b3d2833d870e1ba0c7820e6a78302143850a2b68b02345801e07c82066d79a7a2cb807215a833e3bd8efe424905640d8eda08b898e2649b4618d87860e483fa0f387ae6d49ac286fcb6a2eb61bb6c5a1b70839a9e1159a310dbc47e18f84161048aca002836d86cc71e13b4e6f3298e6d869c20e6a78b2e3288ce233ba1a586bc79e01361ab04b815d869db5a6d58df239b61a31cc89921d4619b0c7a199867c31e2b98af60e3a19b00b8519865db5a6cca08f2f8a08d864c02a00e838e2ba8519863c206862c31e145503f0839a9e3d2c06a68c4e770c08b2e158833139bcbda30948eb3288c49140c12e0839a9e6cc8302140841218f9b15140cef20839a9e01a83023ca8e763d285026b088ea0cf832e2cb8b1e0e5903e6d748eb3ca8e763d285026b08f2639b8f0e3bc820e6a7806a23a9b3141ecdb66d848eb0839a9e0c088ea6d7907a6f08abe2c783626d48582863507b0839a9e0e5839e40fd03e6bf4c372898a0923ac20e8629a9d140cef20839a9e01a9b3223a9b521409af22b18c366f083920c5820e6a7a1926d78daa6bf855241e9a79864cb7e0c5820e6a785566bf859e0e0618b1589b15361ccc62f44c370839a9e2c38b2e2cc9b5e6d18d163538daa26c9afe1549a792b1cb7e0c5820e6a7830265a996e0cf832e2c38b262cb8b320e49b566d79b4634587362c28c362f48d861f685ca0308389140c8ea6d48ef20839a9e01a8302191a18a0cf8ac62cb85026d7857a863cdaa6bf618b23a9b520839a9e148853e6bf8daa6d748eb3bc820e6a7806a0c08b1e6f0833e0ec88ea6bf61870318389839cb8e2824dd7023a0e523ac3160839a9e6c588ea14b85626bc9b5e1678d168224dc737189ea375503b4219039860cbe63134e6b39a8f0985fc30a3c28f220d9800a1064f733c38e6e3c98f713aad0923aa4f73106812e68c4e6b39a8f72187617b3ca8f1206a61778268619399ce66004611739b8eaa0534cd32dc8cd284561732d38c4d85bd0863e4616b3539b5d859c2c606761633008a81857c7322ca89921d560930c4a091856c8762198a813d1d08e3d1614718f868184fca762216133212a1310d3c3122d0834d84ec3120d3613326389921e2c78a6d1611b1cd8789845ce32323610b2dc8bd1837c0ba0e15b4f04d8c99608cb7e6d4507f2d583470c4834541ec20684750774238f0940fcdaa6d4502f0c480922d6834d3c4ce763c44e872b38e8640b4eef4158eed3dfcc4a3b5cbea2fb8a81149cbe632344ff2c2804e0de8b0a0138d7e09685e908ac03a145420f0c4820e84c9afe13f9a7a14982293b4cf0e0d0d0923c9422b08a83be0d048830ef83123ac834a2b48ad62204eb3005801a0e18ae610b4343083a12a6d18312)) (q (ReplayFast.packedGroup 6 0x42f908a3da859213c965185fc5627755a7b16496574228f69467d08a3b9517f3598d5e2c2509b427909a37f41233448d6269e9656395812237289ee507a17e45ecab245e412369e96563958d622ac8d12507812237089ee0b8956245ec6ee3908a7e0b34123592941e36fa17e69e96565948e563588d1245e917e1bb8122599966e19a8d3246761932ac86ee827618759a8bc6596617f0b8956185dcdea3798b0985bc9863798d2185acb362f4614706488c926dc75a26d61332aa893a20c887d847cb36313501f25f89b52efd022407412325f8ab23908e4a2968dea3798b7226d8b3e2c2411f04780160484bb32ef8bb1361cb722cd8d8582cc2222674d13344868a82c967269e9656395872e594862a59386b65914d135c395623449ac1843cdde1988df9344e0b259c8d622ac917a39586ee5948e421cb8d1218a966e593964a143866a320c4f27d54c7b31e8c822c260b382c966d83fcc6a38660cb17f859182ccd26594a0b25998de22a6a0ca37e866a59260ef2ad86e6839c2560b360cb349a0b25998a122a6897242690aa42790224048ffa2ae899e265821660888da2ad82860a88a562aa965e245874623892e25969662064879623260b35078aa60b89562826c2860a9608f094a0fd6d7c29606082c93dbcfae3db5b5b28b8bc63745b574039b5342d90b16d3cd561b58e156d1c636374503f1ad9f751a9cd561a9903d6b0d65669ec2f2507596f4279099608d5625c3c2e2507519f5078a123778a9a25c822226790833fe902242a8df941ec4f215c4ff34228ff140fcdda3d28e163e4d09a3ddd09e42e4f7383290992eccd622ac8bb22c28dea31e8e3d3bad0223ba4f4b3768df93c8ca2a372433701e83353c2ca262a989b93bfcaa21d689b93bec0ee3c2908e3a34d3f2ff8c8d315cd7a390478b0c58b8e86145c70c5878a16e8a0a2e385c51e2c3160e0870f359a0e5180caf62bfa10d146cafe2b980ae0e145032cd8c510dbc43a313422b1608b6e847400f1409b1686d822a1808ef24238f0a0039ade1c39b61003c22a0db800e0c7820e6a78302109842a00e81362bd8bfe146a0ee6979b5a15d9ac212780a20d7470f0db872608a9b1686d86023be90864138ef24238f220839a9e0c0870e8698ce26d79b5a34d8be21e2817e6b09a5e16f8d3e0a6470f68c812e0db872608a9b1686d86023be90863ab820e6a7806a003a1c91a0c13e2a045cb0c7a19108ac36e41e9afe0839a9e0e583b26b0822a6d445c385b8ef9145ca2e282436f6cc800e41e9afe0c7820e65b85160db84026c5870e86d85c25d3919e18f9ade10a84265c1a19e00a801a04d86c2172a0b256745c314083920c7a1b61808efa4218f9241e9afe1c3800e1709b563a0a1466b745c3140839286d86023be90863e485c26b7863e1a045c3134836e6d4800e0c7842a1098bfe04d9b5a6978ca6128970d0bec7120ae82f90dbc3920f59ac26c5831e0038c5641e9afe16085020839a9e0c0a1b61808ef24238f0a0db83626b78b6e6d68bfe10a45176cc851641e9afe0839a9e0ec9b52003996a65b85c26d58cea2cd8efd3c9caaa21f4eff31389022bd8bee2fa8aaa8448a813b7caf631345170839a9e1459ade6d38edd145c31e003850241e942682682061458af610a4edf140800e5924edb3588dcd170c20e6a78b26140800e41e9afe0c783020e483966b08b7e08b9a5e1708eda6b78bde04c848a1068f2a4218efa3d24edb109802a0e145c30839a9e1179a31140d07a6bf820e3b79a9d08ac31e16f8b7e0f58381089cbe611e417f2f8849204c8419003c31e1709ac205f80ba08a800e6b7843a41e9afe0839a9e6c585461808efa4218f92089838e16f9b321c3a145089c0ba140822a41e9afe0839a9e15186023bf90563b68aea0dd8226334c31e146450308a907a6bf820e6a785461808ef24238f220c783860df8b8616fa19508bcb7e0f5a0dd08ad07a6bf831e0839a9e0e483b2608838505fc5c26b0822a0039ade697817e12284926cc9b5a2e1822e12fa1cd05fc00e6b781321709ac208a843a41e9afe0c7820e6a783026c58546334850216f86023bc908e3c88eba1068bde2f89b566d68cce2e18c9208b838e22484b6025817e0ac86f5180c20e6a78302180450310e820e6a783021404cd341e9afe0839a9e6c585c26b0800e6b7843a0c083920ec9b522df822e140db3218f84121408f21170c00e6b7843a41e9afe0839a9e0e58cd21709a5e2af8edf154855669e9b5e34dcd168634abf02884820c08d360d98abe2b283328758ac534dc3023c28f0e42390923bc8f260cc8ac22b14cd30839a9e0e5843a0c09b321609b16151836e4238ef2180d03e0cb45c30039ade34d85c21809b5a6d887173388e32398460341e9afe0839a9e0e5843a0c08be21218b6e3dc8361170cd360d5822a41e820e15d9b623b786026d68cd23388e321008c9606485c1180d07a6bf800e6b7848618094861c59b15180d07a6bf85fe18097a53b7cd36) (ReplayFast.packedGroup 6 0x1e0609f3fb852242c608f05981ed5e0c832231577b2c79bc1567d45a0b8959e0a197828779779822c27646790162ae60870a19fb32a9829d6bcc24a08457835169af25e08a922888aba404a0d2874899d6bce1fa5164e7f2fd8c912b3ce7e2b3582335e8e4142dcb3e1e0509f024a0e1424c82e227508f0238781422cc6a1b48e1d421cbce2065073376941d41ac0123ab505b35a8dcd415c796204504702c8a091dcc772407502b093804d408cd566084bb33948bb1402c5f682a5007159a1ed400caae86943372cc83353a0c3163a04fff0c68e812b1c3062b14faf0eaa0853acc31a3ac435f0c1835d141c30e14143670c183650d8c3060d8441b0c28419104c30a10444170c28415108c30a108474f1cc874d1d4c7321d4474b1cc87491d5c7321d543330c083310cfc3020cf499f25c899d265c972265433b0c083390cbc3020cb4f8f3eb8f8d3d7cfae3d749df40889dd004d0860044e974218e953edd0923ed4ef74248ef53f3d06a3f34f3b41a8f3907ed08a07e4f574228f55343d09e3434a4b4278a493f2d09e3f24f534278f513cdd09e3cd4f8342d8f813cfd0b63cf4f9b3e690593f0cf9a4114f973e68fc13b1d00a3b14e9f4028e9d3ded0563e54ecf4158f79399d08e3994ebb4238eb9343d0723434acf40a8acd292d00629249df40089dd39ccffe27741fb3b381f9004ce720045a9f2da836b0c183695e1c42a2bd842600ea18926dca262a889b53c2c97e3c2577701da15d05fc30a05f57730c6a1d95dbc316837574f2ada08d5d0cab683057070c6a1013f8caae3f84c9b0c68c991dec7361de47871cd8785348c986348519b0c6a0b9084c98a084434b0c483490e2c3160e2438f0c5838d109c31a10943870c583850e0c3160e0437f0c5837d26ec97e26e48471cf88451dfc7361df47831cd8781232caae23244370c6843510ac31a10a442f0c6842d233caae23348c72ab88c5234caae23448d72ab88d5393cab23934e3f2ac8e3d391cab239150b30839a9d3fbc00e6bc450f0c7850d3f1c31e82242d72ad82d50b2cab60b242cf2ad82cd390cab23904e4b2ac8e493d8cd6e85b422f0c5822d10cc31a10c488311a88813b8c76221f47cf1f384e251682e256782ee4c881223fb8ab6823828651681223b88f626d6976e0388fc53d8cab682381224668d6a35997420e29e820d697053b8c2862ad8a2239497825e18a923768ee25d08256827a0c21a281925c1977631c8e1a42c90b64038aba23b974e5db4ee339497865e08a920a18a220908f6242d8ee24038aba82c976e0388906886574f88082a55c7c2160a74fef184971d3f1db0a046807e021a1f6884a1867ec42db2ad82d93b9cab682747cf51682e20bb959e4c8a2165de8fee5db87ce24197721f4caaa82647cf048945a17c97822a48286885977a1f3977e0388a222ae90164228fc65d3894625497765dc87921d187c91f3c0e2288891e2e78d12405908a3f18ee61f487ce1d189d6886d77209d821688462172a9a0993fbd45a0bb93220b8959e3fb89565d3a0b3880a0995d3d78282c971e5d3866a80260b35e08da25c7974e34c866a8014f633d8824235598225c14fef25c945a0b8959e0bb93225e08a92288977e8398aba404909e3fb971e34ca0b1884caaa0a761cb2448c1681960e723ea1ca839620f20c8885882c2e256762072f18dc10b4cab60b461ff2aca1fd880ca562aaa1465dc88e25dd61ff09586f282761fb088971d87dcaa608d829d87ccaae1e58a0987bc55a15a9dd96d7cab66d761eb1f98a09879cffa42a61d72d08bd1874cd325c7418b060818a01361cf4228fc53e1cde21af8d563854f773dd8f85851cab61e5894285161cb0649775315cab61bc8c55266c9722664f4341a8f4212b61b73588dc9861d7721d19779839c91224788fa5dc976e831977539fc0124028e7d6d3c3ba6ab4ffb4088ff93f4d0b63f45ac30c6a1d1608c6d259c570f6d4905d26dc97e26d4eff25f8efd419d06a41956730d6859559bc93e1fd566b41a8f41177d96e3e845db1768a06177566719a8df9598c8be069565f2978a4e839565b4278f85594cdda6d3564f42d8f61591cd6e35d8b0926fc97e26f55634308fdf41a8fdd507c6da83f41236b0812259398224b8c28683b41235c381225584d13287891e2ae41233449ac259b8a9204896723768e5e59a964642c90b6403941e28882ee2ae92e223e891e2449662596965e064a0c53dacb7e2f44d5383682a5344d8225078d120bb92e1344dac25078a2204896720a1a0ee5938d562ad8f6a3448d5237289ee28a8a2e830a09e599965a59481921a28a8a378966238588ee5924d535078a222ad8d123da8dc62818d5283090b206490b6598900e59b8a922ae88fa23ba185869c946234564735596463854d5304896723548d6a593965237886be385619723e9b57385964b6d58ab93dadac218a964e04896723da96471b496453dac12259c9ac218a941e59b8dda5938242355964a17c8e16))) (q (q (ReplayFast.packedGroup 6 0x11899c991acab233f8e61919cab233b8e61918cb1605f645f909833d916cbde10664570b996295ffcc665ff594b31c9949914cb860e0644f02e837d912c6da63664472f68c29902cab22ada2aa573a40a5f360b7226a0b5910c0ae0e1643f02b837d90ecb7e0e1643706d809a039556f55b958a1b396b955bc6da1b4956d90cc7ae256642f870a40d90aca1e64264278b0814d908e14a053641f027a3fd906cb860e164171228132106436b0278369904cb662ea640f028849e8ff640b1ae97e1901d67a5a386ca559640309b80e58ffcb6e0d962ab2ac8ab68aa63fb328a3998fdcc3a2c263f30288b6a0d963ef04d8c998facbaa3f08f1d8f9e3e64fa82ee4ab63e70b882e649d63e355c82e250b63df2e1976d8f6c06a0cb458f1528552784458b16389da16263d728b81198f4c06e1d3902605463cf0179bc18f2c0c602e88c98f1cb268eea12630a63c32d98b1e8c4a3b98efcbe62e18cca22f8c918eec06a6f063b71fc89c18ecc0ee8ebcf963a863ab31c8e198e9c2e20ba950d8e8ca0638f8e422e185d20e3593364c992e23b99358e7c91223e891e64a5933238890664c639b2f98c498e5c0aa6fc60cf065a0cd8e4c7fe2cf80861e1638f2cd8b46370638b28788ee2ae6387287a3832a48ab983fcde283f637f09586e60b5637b23e8c663f78e1227289d22aea2022274fdf43090c63f78bbe22789c62ae5e77287891e6d55d970218b3e1ff87816c0c2e64fe5ac70d686d279b5aa36b19de676583a26a85ac76c083960eb9ac56c0db020e69e758d9d0664065da31ed992d6fcc07e0465bb36ec9da27b284566fc5da310f84427055bb37689dca1129bb176eddba780844270a5dbb112843e6f15db37bf9c021159db1702dc0a76e9bfa1119bb976ec4528d95c0b70c9e0a1109f056f3dbce112845676e5bcf702843e6f363771149ffd8dce3728dd9f1e1129c498ddc44e1189bfd8dcdfda7bd8452708558350f82e2560525f8dc925e24492558dcc91e24192658dbd18e46484f2465636b70f84427c462ff8bf82ee0b892c18d9c45e76a63631ae86b656e635f2ff84298d6c3e284b63572d383458d4e352245892a54f63534a889124a5634f3918e4a35da1758d2ca8e2ae63472a389122ae63430668196013633f34989b58cec08a02489b98cdcaee2be8c918cccad6324632f2a9901d61bd86e3068c165c9586f61b8c1e5cd632b1438d1e3468e418c9ca0209488ca8c8c8420134eff2898efd0abcaa608d82ad062c2ce062631f836a1dd062c18a83ac2ce0b582d2094a0e98c6d646392429b0a68a5e0ab4dfb3778df98c5c2ee4d263132eaa30f3f08f058c2c28688463073789b558c0c9ee280881d8bfd3fe0b992890b3c29209282cd891e2461d35af30a49af141ec2860a84f5b2678f5a41e62fb53784f253e62f72eaa2f303ba2ef3a790418bac8be25960df094a0dd651d94631b980945ec9ea27b9179869ca5e29686ee869a2e71bb8e418b8cdde3058dfd8b7c4f21ae866a7d562db0a282a18b5d4164b6c2ee4b662d31ad840a7c962cf37a8e4d8b2c2ee4d862c72678f5a15c5ecf13c9ecd8b0e1223ab62bf3088dfd8aecf5a3c25ecf1ad840a7b362b707f825d269c01626962b3022a2af2d5888d8aae2a28a9e2a61b686c657d62a756f86ca5ee62a38a686be1b595c18a7cc6a813629b1b386b61b496118a5d7ae60e840a5cc6293006803a08e564b023a1192ded65642f8f85200d64a38747e320087e22824b772de8b76282628f2a2899d41ec66641e617f0b986870b89281170c33217086857e0df828a3a17e7da628f14d853e7855f837929f8280a628b0bb93e18a1c2e252e62830818239266c74626661e78798f4989fc2e257b5f8314b9f81432caaa0a94f6f3db90c93d6cffa3d64f0b19a90791dac76a08d8f0989ec62a35a9b5989dca2e2f188113f3ca163f3627331a8e1d89bc136013626b2ff842d85ccbf285c4e1737886c638562671cf8a81898c74221f5b5b3979b59897cc86231625b34c9665895cb7285d624f18a8e42392a24e3748dea3798b722ce8b0983fc6c683f625385d8e3d893ce5686d56673779665892cbce37462473e58f05890cbca371623f2d2878188ec29606582c988dc6523e3cf8e42b62331e588c588bc9522214d233578d2188aca7a22162271e49091838ca8a28489068386223063804d887cd6238f621b355a0c1882cb5a84662033f7901987ec8e2424545b2f98c514c8c6f20b347cf1f393220bb945909dc24217f827587be1e637d61db0908d5627790c638461d34198cb9869ca060b361872a6822234c899d85bcd6a374615f35e86f239361033768e112fdca3e38448c33038cb9211cbf62308845839c796232577f20e887d40ac0861df4ff709690291f3c7ce1358ff5567e0d62654ff7516959e5dfa0e68824fcf1d1899a2178fce3fd556322a956238660e31d1899a83490122ae4e8b3a2906d837c24a01360c33768e1582ecc1632e60b32e58dcd82acb52) (ReplayFast.packedGroup 6 0x1819021983c832942660b2f1881995ec8e295e660706d9b41980c9ee17b58871b09885899c98289965ff2a48dfd97ed39e23f990597dc92223b93a5635c6666354f4b2a48f4997cc83223365ef528867653765b33dc8dfd7f2cdde306a5b17bcdfa27f2844e7bc65eb8028df281965e727f80c98ece3b21d365e33ed9035230c83224ca5d62218c6223065d720c893288c656729d88862528a7e29da5d60aa625f35e86ea39261cf251a25d82fe56621f4fdb82f82bd387ca8e38747cb3f6a1ce1f24cb72e58cb535bcd6e39065df2d2a119976c2e2540519b466a105975c88a193c08e193659b0dc80c91a8c6a296665d33e68f1d87ecfd287e65cf022a12d972c31e0c585ed971e36632f65c3022a5111f2c79223787c959cc2461b396713a2cb4a2d1901d23cc8f21e4816e31b8e89898cb4a31357eb1b097e963dc2e254158e32b98c4d637d8de24788ee63d58df63788fa6384ffb2ef8ffa2ae8996236a26196fca7a0a965bb2bf8c4d96dd02e22265b319b8dfd95aca9a95a65af253875a21f4e6f02f8e6d933e1ae93365ab0178339969c95210765a38538c29967cade013659b1aa97b9965c83224e8885964cb1e0cf658f2cc833d962c0ba0676227237a225961c75a289a1ae0408815956c76a956a4c9960cc422214e8b32f8e8a22a48b722d8a09217ca9e37f8a3e21748272388825292cb4a1de45df177871920ac82a2924fa73c48ead3cecf3a3e945a31688a0995fcad2324657b274909186bc73a86b65773aa8e9195ccd7a38f656f023a23d95ac22242058db3768dde636610784184258afca9e8af4efb3eb809e3be656729e82a93e3cdde2a78f8d958cc9a050a55f0a38a81956cff675865577e7855e77c623788d966594dcad294d64bf2c08afa1cfa4bd92acaee1ce8afa1cfa4a9954c46e2404d7317a85da35ca189882c092882654f1df808e0a6654b2fc8435951c08a84e6223022a221950c37e0e080c21c341430508435758c79e30d5a7f69f9d6135dcd7642950b71fb90b594fded68bf653b2d28bee31265372b98c4994cc08a08e652f37ca07194ac79e041881d949c0a60435a7f099826e69f652311d8901093c5da17a824e862651f2b68af63125d6375882626c14e1f20b88e231c8fde387651b0bb92bd945c8e28d262232d3888d061c18688865132d5a139943e18a7e0650b1e988d5941caa62a065030bb92b93e3e2be19b840a3e362bf377a2bd93fc2ee4b74f8f3e3865593ec2ee4ad62bf19ba2bd93de4f64af82e24a164f70b982ee4fe64f306497414dec2ee4de64ef3769b5593acb4a59264e70f4a4e302b8115567c9061d1959e2ae64df23388d61e5896d936e39a8b38c49935c9064f064d31028655933c10220864cb08c823601364c73078c2263e5f730a382a57b5ded67c79f721909fd97b5e4c67c1863a7b564c7191863e7d764c31ce8982282640b4eaa1864d463c71e98959210db4281183b678941470a3884205151737ce9f7e190a00903ed0ba596865103dc0f600080f945bd16e45c804d8e7c942839499b2a589998b8c2ea0bd92718a9c45e8f162a32a7a2e188bc1361095def2fc9ded64ce39e64c508b3559089163c24a0b2455b156858d343e2a6381a2a125ecaaa88b41fb25e81f925dc97634363a32a2a409193cb52193635b030a3a18adc0aa8ad60cf210a0cd8cbc0828d6577f2aa977d4c8c2564c86187286a1850cdc3020cd4e8311b8e818c8c46e3ff5fc723488ce1e9a321790cd12247901a35dd0663304d6f35d8d6e85d8c7a3914c3725f8c35227c8ee1e4889d211ca8204e884549bcd62282526b198a2e146ade4246a854e1589de946adf96807855678251a346891aa49a8c1e49b5e437f19e42151a01d499c7361cf8aaa254887d420cd32420899d469ca2a8cb51a34688c1630891a5468d26630691a192ccaaa92c64bf37b8a81874e1d243064bb76e8afa2b784c231364b73788dda48664b31cd873e22264af253887d92acc8e23564a70f8834976ec2e20b990d576cddba76c52630c89c0a1169bcd496d2622388906496526349888ee49564a3251a49f1cf873a89762771cd873a89d5f9b0b8916577bc46e3145dcf773a49e77b852e7e6649f148851e7835dcf7739f4a1519f61926ce52887648f8e68c4a2fa8e3d902ca122ae61ef2a6a1ee26760bb246a0b9291c93e415464f26c8785192c64e29186498aac13689a59d70b882e649e59cb0bb92b1670c2e251c58970b9928d542c2e254256032ac8ab68aaa40a580a29a1b0989566ccb7e0ef8b420d280160e156032ac8ab6902a29a8aa9601666d62a0b89515661c42610a801a923597355d82e250c595f6729992661845a6664faf0c18fad656d95e66c99c20ea9959657d9d6657839e65c59d70e683b6675649702b810d2e9e30e2e964930bc93e9923cad60d2648b0bc93ed921cb7e0e064832d083f291fc0820d259cb672845e11599ed91ecf023a780e591dc0ee91cce9e3c0646f2b98c51672d9be)) (q (ReplayFast.packedGroup 6 0x9ceca5a0a9673716aa4519ccc2e2564672f01f82399cac2f21f362e70b582d22818a7e8b967270e0a44e0df8aee005a0e9798c6b67986723215a2a5320c68e320671f0b895b156dd4760b895b5768cb363318c4d14ac852768450714a8505978c1723b18f192e8e5e22e84c532f98cce314671b2d98baa40c90761218fad3b2ccaa2db889a05e8c763e68ec99c5c30a04c809a39963eb0ea8b6a1f080622c89f4e3eb8c1e8fa67133f08ba9868c07686864a702a810d3dac3d63da61f33e58ea203c450333a8501844c08292958cf863a1120a758cb021a23d630c056214a64162fc85207493b962ec7ae0445827609858d62ae0de282556331c9561229c8a68e84bf72fd889d609cfea3f4a2255f1cbce9c155ff1ab8e1d420ca9a2859081536d5fe62a82f253655ff536937a0b895fd4ded4da4de97c699794da2888286432819287798ba62f98c22a388e26098aba6329012834a18562cc22298a57c753697c64de588f28ba1f15f1c2861bb98ce1f4a1de63098ba6238de25f1868a9ad98be826829a2958216851a0e262c66b72a388e29ad670f1c99f113b8ca7a297894e3b8670b1b18c723788e219c1ca2e208670322f8c959bfcaaa96f8889562e6fe1b086c656266ff55c86da5b154234b982ee50866fb9be86c61b686d255c92e25ac66fb5a3930e5b182e61ad958a4b896b9176c31e0c585d9990cb1a99062e3073814d2ddcb6e2f884868b849fb41d8c5e06a8aca2b147e727e89e628089f22dd83fe1f98bd19bdc3fa2f45cff23d9cfe3399cfb73e9d0173fdd1673f87c269a5cfb69787c273e5f2b7ca87c26b75a9b0189a999aae6aa34066f38099f121219ea19bbe6ee57b866257566ef196867658362378b0815d57dcb1610645df177926956fc6ba88d46a31a8a6ee57d869256f66ef1a3869e5705027409815d9bac7c28f466e70a19166458a0d91a8c6961a866e304a81ba91766df216a3d1917c45e2c9a45d638cad263865ab2cba5a99b6d7d257186ba5ef66d733f84e99b4e65a8d78e3d9b3ca2a1e145172f48d6a14566cb9b2a0a27fe8ca67ff66cb800a01232ca019955dfa278583967a861ef285a1ed94bccda9aa607b94ba07974bc3ae0e89d8d401dd2e401a555771c56277166c714d9df19b0e6c214a855677266c3776853e7d166bf0f98d3931fcc7e88c66a7335a6a9870c05e0daa1c26f0567301f83f64f6c1de94945c795085b617153ab2c9845e8ee538f3f49b5242489d2384537717e96714d6c3d690e4f773e4a2a1385c6c69348f7638552d342e965a934529f28789068af8b7b3dca349164c5929a993aa2de92e24b4459316492d22dec2e24a745934dd929e090935a17f938e13ca6be4f686be3558b7a16466bf0a1a6a64ea8e569aee1a60a940fb13c80fa3e159fb67ea5427ab64d3377866e93466b731c882e3f7a3a99accc5629f93219abc0c60e166ab2ec8de692666a70bc929d88dcdde13c866a88d48a7229900d9a8c67617d871990bc2563b9617b85e8ac5905cd623925f6738c8c95784cb7e5db5dd32f7a415755c84e1ee874d754c43a314438b27b85b60e2478b2b98bd10e2c78a0e280c22825d2b90b8339150c5427d99d52158852e755454374a9dd278485427725dd314c85667745d2b74a9d3214d9d35754df66754853e75d5f6715a855e14e9f656f3c02a006810d6ebdc0a6f384621139bad342ccaa911450734285059a0c0629a080ed9a7c13205f817a3b18f2d9a6cb1e0ce65870e583398b8c36600284195dfca7e0b6476b253876a3bf875a5df8232961a4c95c7e0d25c75dd74a082f652a58978b898965005d5b9a69d5a74e85327755d5b157852e756669b7859d7a14e9f699a5db2a1f09ff59a4ca2e25b668f20f88d59a2c85a8a9668719aa6299a0e4720cd667f04d843599ee3ae1d36677010803e00aa31d99cc35a7ab666f42a8bbe8e8659f0c4a59e84e666b020834d3d0d0c20d68f41960cd16143571f5c7858d24dcaaa20c89369605f9f026805606d80ed7d3cb1a3eb874e3ed8f0d77cddf27749f661519f4d77cddf278485227e75df3147852e77c62672ad828689948a73f49b52229624f1ba8d7a3958a2a89366670d684ad95edb523f48c7295e8e11998c02a0e1665f0a182d1996cc0210a498725f8986353665735e8e4d229c8aa22989d22fd665335e84363008e3d993ca020b2664b1b4835a7aa663f16aa63d991c0562c4885a990c7c21d3663f0f0837d98eca2a2695d67142850e00b8aea0e35d2f7579d661589d2d94ec2ea1f3628f02b83d20e1570b0b993112f0c1925c24bb72f08bb685d619f2a49fc91dccd4a28a8771301ca128a3499b219a539163ca1626642930a4858d050cc0605045cb16f85ca86784358c7c2ae8c76327092a32549aca9e49a6263898887d98dc83630266330f584ed827e09e6bf662f2d58d4d790cb9e790662b2a48a124206627012802608e6533081a531988cb46353661f3768dfd986c98a2618cd1985c7a22326613) (ReplayFast.packedGroup 6 0x2ad89823f550e31be8ee5327cde2095949a28b92261e488ee3b997421a2816655891cd12cca1a05b82e244a416f05b8c9e12c91564b891b912cc16e12c90e21af8d562888de244d84da474a1965c48a9247a50af92c926692e4c9f0b884b3444816f38191362be8aee31c8c9e43990ae05b915205984b218a949d12ccc721b18b020128cd24478d569c290c259a90ea2be804210d84b27b6835a15f910618c9eed454cafa01084362c0804a8df8cd244790ea7b684f2446416f2bb8afa327804210d913600d910206b816e73090eb10284c244350af3818aee2be8c9e010913631c86c600d90ea06b90ae2be804210d8aee00d838e1c19cf27aa84827c850af31c8afa010843618a90ae0999cca7bb848245a9e7d42bcc7243a8afa010843642b9d4e722840a05b84c245450af43aa6261b18de21cd82e242b8a92469a3aa4568d265d290b943ad2e2461824243a51871b18de243a8d569c290be43196562efa0ca9848a222ad8e06260828647aa4be2a48aaa1cd873a9ada38a6d5925646188da28b8bce20450eb1b18de29ad87d247f50e776e90de4b890d61b1913643a8d569c290be595a0ca43952634989bad45bddf245b9dc69b0516f77c854e9b05143395a41542bc026012804200d916d3f5caaa92f46a734c86a5286ca1a0bc8f5f0ba9101286c2f244d91462ad8a1a447825652697ca28b913a44b88ee5239119286ca92286913a3d7901265ba25a4464f5f8e2a3a244b88da23ea2764504a1b1cd8a2a4698aa634989ba4468216843900a228cf5e42b47cb20b879223787461f28c629268a5a5c78fd622884921279e511f2c746286982688982621f257d7255a2755f2ca2a35aa4c145acaee00d916944dd1365eee6260a657b70fca669527caee00d8d6a09586e617a916b133838544dd1362a982e28269169526cd6a2ad82569304f9b29b8a622824c272f68b26309a1268f34f333e68f313b2cbda3b254933b5a11d46dc55696a40f707687c603d4f5b11aa1110fac3ea9444f4b2408be63138ad22d2a132324422308886e61bb868a3d297a25ed979e3d694793d2cf4a1b986ee1a291b653697da604971252551b708886e646d97ba4cc548f2a4a66e89651b752682221bb868a46d8a92527948249f8de28868d5619a892a42e9e766d5996e28496668a89492349948d46dc2225f282221bb868a5c491b55f3cd5693b57cb0bb9335523d48e26d9489526c2224d082ee52657c311da6bd4d1e5123704f4b3d2949a0888f4a0bb93413d2c2221b986ee1a28f4a4cc93464cd8f5a49f4f4b3d282ee520576734c8c053d2d76639786e61a297ba88682ee42e996e5f08f4a349947a13c8d327da949235089bd5f0c66a51e57bb0bb947d5e6e48295557671bb82ee527574b65b966546dc2ee4d14f5b5c48e870bb932d088ce8613384c20884e871b9947e28886ee5f397ba37891ba46d979e3a1866a95a97c23d4d74e8c74e871b997c90c1c3062db8e85088c2861a285963d6974a355976687d97de52697b25a2980619984f217fa0ca0c982223d4856d5d9cf5a5f7a12e3d68286165a1de5d9949a5ec968a60186660c9822274c57670a1a1de84b8f5a15d85968a48d4210997b213c9bb15d2c6ee6054f5b0a186ee1a28596432a1de5d28f5a5f8574b355a0c242ea0d25d294825f5a1865e8574b355a0c242e996e8af948e5c497a93d6d80a52797b62a68a1a0888d3217f8f595ceca126d5518b4629d5e09b9a71462c2660989af9165c5964629717395890d462d18a9d49715462d44a5c597025c496f9165d18a0488576165a7265d297660d6973a1ca9e6d5d9d74a1ad86d239597695d2c1221658576462a7260d69eae1ad86d25da890f869a099165c1221a286ee24385965cec60617e944d243d4565da8242984965642fa21a51c45971bb859651c81220d685765d2857624397395d2d74e0df45971a281220d68d563e190be595858a16584f2090944d46bc35a7999e5a1909ea1462c12215d91ae462835a5d251af39591ae44282424658f8642f965698491895d2c3160c7a36e79948a723e8c6622957371af971335597363e14e1f1b48e1d56ccd6a2f2862e3744bb71ba8d7a18a8e562ed8e4151cd7125d2947267095b20bc92e21f3571351c97129c757373dba0c95c4d4720bc87ce5c4a7625e686ee0b397365d985761ad850a13c8e567dd67635c4947235586d25d98f8642f96565cda0cb09084f283250b702390b541ad06a05349bf28a89bd95fcbe695f94598cee33a8ab675f35a8a0912bc35a1b48c7205a84ad9d6c2429844f6708582993d4cf523d96757593a0ad9d4c6d21af97019d3c12a8b84d7f2ba8d7e862e18a17859d70b89469672d9d667293ed9d2c2e251b6643018a6419d1c6ee1cb674300d804a097a4c18aecd32088a18617fa2b99ccca2a3744bb73588a2e2ed8dd1895dd2e6ae5e9f358a4168958e4174fe732513490f13c866a797850e350890e3459d3e763856a7a75e630d69e619cfca7e)))) (q (q (q (ReplayFast.packedGroup 6 0x3798d7a093a25e2e1838600b825a8625d37156a18e45b5cf37c4847e7a84deb7f89cf27da4c7b3798dea31ea31973fc6ba1b0979d73cc6467c45baf3059f5d2dec9122dea2a1670d9c26ae4d4b28a9bae3528dc1732e5b22ae5caf1ad9f55722c5fe3c2503f13c903d3dccf7237d5baf2cf8b3a4075a9b007811569cc6921a79819670d9c27a4434f022834d697e26224059c30ed9d8d35dcc1635d926962fc5f619884f27d158275a386d655958139688161602c3c29cd58073b38f15278c97e27c89e29778a4a02188215f6ccca8e657cb2cb833d5dfe14a8b8574b9088f2d5c7c3ee0d357130f783e6373559f021a5dd527cb1e0e78b6a2ea549b1eb811d456c7c245653d7333938f2f98c914dec26e455526729c8a520a7525f0bc944d496ca7229482a53f9c39a017855209aa47a961492f1d38fe624b52572aa8885494ceaa0544ecb06f8ec9492cb6e9038c779748c75490c89a48ee40e3c68ec605e522f2d9805e0ed87c6487e3126f0521b33f896d484cad22b58c8d483c92224a992d482c97e941520700d804206751ff27f8e3a231484f2139c5e815885681651fb1ee98bd47cdfbe802854e81b484f213a0662149c7d213c84e2169c6d47ac13606750071bda5721bf455b40191ea1569d321559d7545bd16e9b09df145be6c645b42273238d3e08951eb401855a151854e74d51df1eba23d3b4cbe21218ed1474cd6a3588701473cbe2121812e3b4e41e3b48419471c05607480ed3b2c0a23b24e4b0f48e493b2c49e04a8ec946ec5be75951b71f08751461cce68ba438b281838945dc4929a7516b1a8a6d9459c06a917515f01aa6e1456c0627d34fd701e8fd5455c05690d51531bba2e5452cd7a9b4476b2c89d5512cc4b21da49bb2a389b943bcb3243b513b11ca17144dc3ae46d51332f99da131fc0ce6a6483f20f8c7d44bcb2a868512392a816d0fac0820fa47732a88771447e49e05b511b928816d444d76e2b997713feca123fe44ff17684fd3f3cbfe9584a972a58fcd441ca9a89650fb2a8a5ad43bc07a1d550eb4d782ee52e50af32fa3668e843db2df83da91050939cc8d4d3f7caaa2a9a1193f5cb328918335392c0ae9064e13384a2c24ea4e1301a885606f815535cdde60ea9d89341c8e24f54c572bd8ad6353429788b84260a582d12fdcb268f34983341942520bc25635c47cb27fa7051e4e05e8198ca681a46a7260a4bd15cca9a19d86a505bc7ca2fd879205b921e20b92061bb8e5615ca41520bc2f2448479344d87921f28c5605b882e3848c724714e1338095fe471482f44d816e2389206384a4b620b4e1331984da4844e032388a8e27289d22aea2024244c5705b920d2fdc16e45782e2448482f2a3882e3f7938e384900e2728ab928eca2e20748ab2a3882e376a379227cd562fd47931e487cb05b90ee0bb91211e4d26605b879212c92091e4d13605b921223e8c5644887ca48787923f4900e8e192191e4c79238088fa28888aa227816628f8a3a87691f28df90ae4574e0331b91c5315c16e44882f24814bf73198bf52f2c2f64354a1b4999131228c2560b5425f1bc8c56095977d05bca1a05b8e0244d816e23f81b21cd80262be80422bb80363f5811243a912e097910603784360688386444816a6979a52693896a1218cfa73f425f43a825e05b81b200d8fd644d88fe2288afa0108aee10d9112392816a0e38bc943ac2ee05b4e4b18c8d622c0804a1baa1892f2c04200d81a22be8aee134896a3249cba72b8486742425f2288fd63588e56392825e27b8dd22be8aee43a8bca32450eb2bb8ade3368bd1097c16e00d88a23588ab22c089820128aee18a86320e28cd209786ee0bb9106447911a13c9e624444fd72288e563588ab228ba4c23f58e4b01280368978e4a1bb825d3f5c8a23588ab228ba4c205b81b23f5a335439ca2e18ca2493f5ca2e1cd80261ce9b5a2f18632929881d380c2ee44a4c9f4b8937926eca1256748a344d816e2be8b022288dee06c88fe76e82ee4469102523a2662a99139228c16e0bb914515ccafa2bb84da324416f15c816e22890fa435804200d82e243786ee068a65d228c57205b88a24528026012829a87882e20a19175228c4c21f284da2be8ade3168d623958ab22bb8c92468a25e39286ee9d08a2e497895a81947cb499a336395a21e29f90c915cc16e286802600d912a43d925215c82e29b990c915cca1a44a9f9a286924a48b8a8e44d8c9e489912a2be80422bb803687f828647e8fd647384360e3857230884ca1f3457348b873615c87ca48e4573377873628a91a62a989ba4778d26085866a13c85fe15c88a23804fd728691fa0128b02334924a48b913648988ee2be8ade4908c4a2568c167de84f24774c9f286912a28891365f5924223e924a2a48aba404996e12c922e8a8866a47744b31cd873e2aaa4ad05bca1a44d8de205b912a43d8a2212c916632791fa35586be4598e0644d802600da6e63f5922e2a3a19649097d64968a8e6d54fd7) (ReplayFast.packedGroup 6 0x2a7a61d7f1c1428585fab7e89e1695583ae3929b293b7cada3b75f7b7069dda1109ee17c2dc1a776845e7e559273e4a219648c6d2886591f6479556308953d647cc1a30795415b2de0a1489f5d4ddd3763068c1e64853776498c2264752f7643874664740e37839c361109f09036cd564228f6e4dd40d703592f6038939d035c0da03596c9408d0be595902161ccc6a31c9871653c9ca65390957d3d7b66ca48472ad88454c2c16e064930a44848270598825758c97e758a3c62824fe33f88f017d2c85a8085f471ab869a5705ec78d68401731dcc67d284927b15d7f3949d7d75acc4275a5eef0e6a1c103ecde203e5edb50d9fc579fcb1279f51b72c691b5384c12a38451870799185732ccae732438b27d8389796c05e7965e772169e751dac0621da59ff02ea63d20fc93e20f5663079966167ed9fe67e4ffb2a28ff978dc3aa9c65d7f50da6a975aca5a95940fb1af80f9750c3169c95ccb124a0b5492c89a127924972bc8ba28257f31ce873e5fc5bcf22fa03d652d94a6035b47339a00957fcc8692645e335a8a2a25f9b461784e0331c8e0257f4e8b25f8e8a3df5b4717b862e171586323e98616adc8ca05b5803305980169bd81a5e8835a5a559533b58c4d653db528304bc729c82d9291cbc628b8a45651ca0a1c3a6ad650e0b2330593f2cd8f69194ca3e194593b311a3f5646c42e0068349625d6ae04850d70bc90d5402caea62545877d19e6a1619f853d3c4f2402a2c63d389ce272a75563ac1ea10758b723b9529625caf632458671f1943d600c91232e509b3e88c0e42657fb3e4a0fd319d802319994231a97f9600d9466544c6731c8c666004af32bc8afe3245827358a38e9234e1f3558e1d3f6e4de2594d6f09f8de21b28fd931ecc7a35b58232a48dde19a9cc9093c62a39586ea133824d605ca5a29d887d5fcc8d605b57cf3588e4d58cc2e6503553b5f3953a5fc993e63a982258c92e260598b55ffc6ca09f8de25ff57cf5f3991947cd1f28029fbe151854a78ca5c275f58230b895395fcd53a5fc82e258c57f35f3991a4b898b65f3991a1bb8e5664e98ea619a32a19a84f272b97f1605d73661957ff19a80f95f3c2f254e579f5e797ce78184626f257cf116845e70b579f71c9e36115a00d5bdc39e6ad56c75b1994e31b98155b1cc6a5ff56bb0c7831215056b30e79e695abdb2a78583b6805569f70fa0221149f115a4c07e07b56771149b0555cd57218385f650a55735ad85fe50c5447136819251184d63368ce25d089ee28182566d154470648946233900229ea64d50fc09e2daa2f54c2c73e4c24abf1518abd50dc73a1cf88c605b542f56788114c2c73a4c2816d508d4260b895694c2c94623242674c282620999ad14c2da6e09b9d41407c42688b813e0b2435310a84262b58351331e33a4074c2f2f98cc630b52ff4bc97a21af979d4bcc6c61b498194bbc08284b52af143850a2bd803a10b52771b981213f8ce9e4554e230299bce0684d7f1c3a4411b9c4b613086e68f9482f0658fe11b9d2fe20b82221bb86e613084c612d87d249d92ae4bc94464c28d7e1a28c6a3788d5638890c2419a0ba4bb52f30bb942d4bbd73651052774bc930e4bb973649d52ff12d84c65a9882e1bb96ae1b9822213092ea31a9696378868a5a48d5638890c241996aa82e87d25a752af0bb943d35fc2ee50d498329e8a5e96d490f561968a1b696f520bc4c212da3e612d84c2260882e0b382860a6808a878482f35f890e12d92ae395958a20b92fd4c2c2ee50a52af35f890e13084c612d96b24c194225ae92ae0b9957219a95854c1df8677e967615585527f78d3675a52af4c192ae4bc930a09f9072378866a42e9f8677e965a14886515aec2ce20b850a59d96ba4bc866a4c256bb0bb944219a942d5acce564c394470bb94455a3c66a7e156777e19dfa1489f5535fc90e1cb424f093982120bc2ce09582d620b8d7e5db4e433588e41562d58a90152ff4bf967659e86be5a352ff4bf86c61ad96b94bfd6b21b496c5243d2fe1ca84c212d94228f9890e9be52ff18a98261c7872a13084c612d87d29979eda50898964bf94468d48c6a80fa2ea81352ff0bb92ee4c292fe4c38a222a489125f3570f5c3a0b97b6d8261ca890d609c4c212da3e555bd56e6099675625d43e0bb9305621ca7638d88d53f6c8c62328c620598fda38852c7062828687d516b62582ee4b14e131178e111a8c6a245a98861ad86ce581588762195f9211c8460b65eab28b8d62394a2054b1d8960bc82e24b141e302988be0789e6d79fcca69115e772c8806e1d35e6f04d81a1798cb4e11da11221b9e61799d2523a45e6311d862284a83e62085e5b2c783b66f05e53027839a03b5df32f884861065de72b4a46d771c12e0e684423b45da32ac8aae3254efb0158ef9261c9863705d8b2cf87da9b38a092fecbfa2215d772aaa20d759ca2a2825d5f2a8a20d16bc5ae2825d572d083e62f45cff02da165574e36273f95d1753e4527ea424f)) (q (ReplayFast.packedGroup 6 0x8918d0a802880a8058fbe10ea32d3efde763ef90522c8902679f812a80991867384d0b342843a114a1129209f122b5a0165dc9ce25b8c12a5b84d0b79d8fbe4148b224098d0a04b812a8099f12738932711aa2a91c3dc3e08687564c9a0227858a4a1c3843a1109f122fc97061409ce280596e28028cf295456e306f8ba11c3dc3e08687564c9a0222929e162cc806e1eb9026214a00a33c880a201a0169549f125b8a0261c39ce2862974a05f470f67c99f602996ea0e483b20e79fa27a8976e0df85b61c356eb2f899f267d83363bc90763178b761069ea212383d25dba44e7f885d21c356e34618e4a7389ea20e789fa3bc8335409c06e409874d4c9de1601b87ae8919e761178fbe3e590523ad8162057812e04a9f127389326075a0094c9c80a078a01679fa0251d5c21a1d593265b88cf294856e311d87429af88194c9c7566ca9c3e01b821a1eba0222c8885a79d8fbe3e590423ad8ea2423843a1149f122209ea29afa0160ea8b6a7e78baa7388ca68aaa0254bdc08a0a6508f07381611d5db2a70f806e08687ae7858b321d5a02229287e68028cf24f087e329287e28059e5a5df8f011f8ccf229299f267d8b3677b9f12423814e3aba1228f383920e683ae7a89fa22df838a36587e1423c1b206d896673888be08ba2051f9c1d2214a3d11d5de166ca806e2169e761178fd63e596ae0e68eb67a8a74e08b9ce10fccb720fca1d5002c00a471452b8978912935421b70f821a14a875633a8cf2292a01680298ca7fd8ba206c821a70f852a1d58cf2802a25a33aa0162928cce01b8ba21ed8b1a06f88fe1d39ce264a8f965c1908e3ad9f127858442057475714a8ca20869c3e808875680281ea339895e8098bda4239e161f99ff6021a0aa04783f6890508f0f8808204580b202988d640aca5696f47e770fa68a0e4811d1d5e022236a25a1d581b213281de738812a1f9a0163408e4a7a88ba27fd89c2785839e3844ba31ed96e91f9ccda765a4828099ff6785806e2c8845e1d24757896a0221d5a01607593ba1ed9ff62709e16047845e12f93251d5e25a3369d968099ff601b8b22075874a10e845e9209e151d2c1628538d0914ac21a70f874a8029932896852a483a0228978a4a077829a948807e785a23e7fd8b328f487b680583fe2cd8d861f988d11d2c1ea25b452b0869c3e215920e89781de0a69ce204a874a8058cb214a9ff6270902a4238dd678582322b6a50e459474b215920e89781de738812a0ff9d967fd806e2c8a3965d081528f48eae2478fba5bb96361d582ea0ae92f67f884c21c783da5e6421b70f9b2a086874a8088cea33c8a4a805a00a1f181d25b884ca13596ea7fd89c288f9e16625801a2e856eb2148b1a8f456e36ca8cf280281d233aa0161f18cce8098ca24ee88527fd89c288f9e165ab801a8f0843a2e8c4421099f111d2cca26ca874a8028cfa3398ba280950b72c4885a9ba4ba38058b662c49b2a2e89ff62709e165ab845e2e98bf52e8cb662c487c22e8a6451d2c1d2215874a4ee84ca135978a5b8845e1149e167c488827a883aa9afa0151d2c8560748ca201587c61eea0167fd8cda270a0267858bda1178b26604421b6ca9c3e42d821a805874a802896e07981b20a69ce202696ea95b9ff55bae5226ca87c26ca9e16880a6824f0c43a240474b70f90b6292821a8059b2a4f0885282c874a7fd53c31f181d2015992e0548cae3aba0268488fba6309ff62708b4a785945a10e9e59292c12e04aa1a27c4421b6ca80562cd9dee3da9f127a8812e027821a802896e25681e606c8892738848205e8ebe3aaa74e10e84427799d56785421b2cd9dee7c49b2a074821a244890621493c27fd89c2785a20211096ea12e978d086db2a0748b363da9ea20279dee7c4812e0c280560548eae3a98fba3a5821a7fd8a4a1d2c2ae88f421b6ca87321ee874a399874e03b80ea0868b2a8809d7a80a84768ac50b76ca9c3e808a26206ca162802895a07988920a69ce242d99b22169ff6270a54e375908e78582322b6a50e45759b3805812a6ca809a01581523ab8ea63ee8e963aea64205d9ff60b889c25ab915542ddb2a89881e6738895a22499b221690b67fd59b304a9b2a02681b201581523ab8ea63a58eba05d82ea0ae82e27f8915654184c21c79fa20eb83a278599b27a861638088856858a01632c87c664b616364c88da808a16210e845e1149e167c49d5688b84329856163215a26206c80560588eae8488fba1da9ff62708b3e7858f6a2c9a1628ee626325ba00a0748856897d3ca24793b9896c856214a0226329ff5892c1ba7386247215885a802a2271fc9ff5881e0267719ea1880db2a78596ae0e68b363da9ea187dc5826a761db1679f8182cc856214a0b1870e5ce0a661a35c19ce1865c8be83c618b73881ba70f61739a5a0157d2dff67d29c3d859cc0299f61630e69ea1037d28e54080de50c61271109c3d843ce4a7a860c334ca02982dd40a503874650160b38088a4a7fd603f) (ReplayFast.packedGroup 6 0x70f806a808845e0e48b72336884a83c908e738a0c6028812a2f4815e2cf8eae0879ff5423e0f220c8d3e07780a6865813613b819e8698885412c21a0c0874a7a89c3e2dc8cda808904a7858b420f99d5643b9f1242383f36ca83f21ff841d423c21a212809e015908e3aba13543bc46a2ff9919423c7ae3ee8e9679d91c67fd87ee802504b086830270f8b72336a022212845e01a93aa3c0a14a2ce81620579f1204aa0f273888be757a00a10781d28e49b29087c07a0874fa7017a3ce3c08e9e3424d530fe927613b4d0b02787e7076a4011d2c3022dc8cda08699f267d83d6914838600a80c603085162b58b4232488328f28c9a24e847a1394303086884a809874a0c090266ca8d0a80587e67a883aa70f8a4a0158d5273897069bc915a9079ff63c3886e3aaa00a0748151354c05606d8fa51f9cd0a805874a0c090266ca8476086884a0efa12a70f9ff69a58a4a2c6a3d21f981b28028cf21394d0b1d297c20c0de160c0a36a7858d0a1d2821a6b08d3b04f90c91c3e016086884a6ca96ae06d8d521f1a69621ba0090c0de16086884a0c0a0162c78d3a7c4870e7a8839e70f8ecb2cea2c28ee470f1d2833e6caa0262f88d0a086884a0f481220ec9fa270f8a4a2ce8ea6317817e1069ce2123870e913433f086884a796833e3c04d3b78583028058b1e1d2a0265c19ce23a09ea20e7a40e3c38ef68ee9c3d0c0de161d2a026086884a0c09f122f88d3a9bc9c3e29295f62ce4d3b809821a212822e738817e3cb833f8528d390c0c74a33a9e163428bf2847421f3eea1220c087322cc90ee004833e26381f2087a72e75e4d0b1d2a026086884a10e846e3109c3e7c48a4a2f88b3a3ab8ea68488c5e106817e9bc848e7389fe208ba0162c79e5a8ee9b2a0e483b2077a1b27e8474b1d28d0a10ea32e3b24d0b1d2843a809a0224128d0a7c4845270f50531f19e35342db2a086884a2209ea29afa0160ea9c3e0158d0a73881b604a8fa5412c74a3b2e0227858b271179c3d1d2e026808821a212874a8059e7e412904e3178fba2c98eca6ca90527a8908e7c49df204b9c3d423c3e23d6846a2d58b5a80a9ff65dda5ce75e505302083e22209f1205f93da7384ecb2c9a026086884a79f9052852904a41d8eca7a883aa3eba40e9bc8d0a7384ecb086884a2209f1270f812e015815d2c9cb268094d3b70f8b3b01aa1a92c9c21a2129e7e413a12278590528528ca62f68b267a8839e4ea9c3d2c9de167969b2a086884a0f4a43e70f806a8a9a59205783b204a9fa2738859e59c9d591d2e0221d29f4e70fa026086884a0158b260f9846a34e474b808a026086884a7859c3e01a874a2c9df1204b815e3a98c5e05fa45a738822e9bc474b086a026808874a6ca9c3e0ff83da7a88b267388eca80281ea202811d2c9c3fe07780a679ba5d6047474b7858b268099c3e2ce874a7a84b3b017821a212839a8f38f02852908d1d2de160178b26086884a67c99f608b83d62df9ce20e1a4869d3812a06d80c60308eae459874a848a00a4ea8cfa0eb85167e88b3a8764fa79038fa6054520f40b9ff53efc43a84b43f320283f1354c05604a9e667e74d07017a4267964cd704580a68924ccb2c8a6dd0fcccd60fc4c532c78b6a527903240d90763bd83660009bc11f8ccca516470f16a9fe116ec5ba282452b14a8916483438b34193c9089cca6904421b1c39ff60e28b4a0898fbe1c39ff60e28b4a70f9e16086843a11093be7c4421b1c39ff60899d96805821a1fca00a0e2959e2a980861cd8b1e70f806a29285023aba1226f0839e7a8831602b8d51140c14e245815d089c70e7fd82260e2847642742271c39ff60e28226086400b015a14a3a7800a05342277859c3e6ca80562d287361eb850208981d280287e21fb8b1e80545037859b2a10e84423149f128098bf25c19dee1409ce2328a0165ab8b1e2d987577e7a2ee2ea422770f8a4a78580560538eae3a9a1223a58c5e796a0160899ce208b9e527a8422733a9dee7c49e1670f9f9e05f83920e683ae8099ea27e88b7231483169cd9e9e089438b1c39ff608687ae70fa0220e287f20219d9689187560f8902d384c12e2f79d7a30a80668544757805a0228028cb270f9e163659ea21d59ce207783d29494d970e7949e8c393a91d5c45e01a8b1206f8e121d2839e843a0250e2e022086870e7fd9c3e0e287561f6c43a42747571c39ff670f821a0e29b2a1eb875680287ee8058b121f69ce2461a0263298d0a7c49e367a883be40b4d0b11aa22d1f6c70e7fd8b5a0249c3e015821a1eba74e3ab8e967e7839284e47571c39ff670f821a0e28b5a0249b2a01587ae07488560588eae3a5a13a0e483be471809e7a8438b785845e6ca80561eb838a80287ee80596ae7968f02852a74e73891868098ca68f0438b785845e2c99b2a01599f267d81d2215874a058a0263aba1226f083925ab839a7ea8b727a8838a36587d91c3c70e1d58d0a80890272d38fbf11da111342c70e1d5821a1eb9c3e))) (q (q (ReplayFast.packedGroup 6 0x962813a2315d5f4ef9d5d16ec5b616e41532128151794de0e723849276a5e0772d84427235d5b7569a2546dc06246d5de728e895927fc9e627fa38d759c12a341586775981d66195dd38458e914cbc5924cd933249f93428ae932d082c20a1425d6770a81ce6c55d5f7fe9b161f09fe5756dad61109a9174bdf021109e056adcaaa82f473b1ce873e6ad40b301f9bf28e589a600b80b24238a6687853470209345738c4768d551ff23191fe1e8a251732c02201182396d1de0670b84427c059f377e9ef61109c212ddc07e2dd53e70bb93e52dfcb42145e4862dfa43a0318515670cb86998a269335cad22b58cd60e153478f593453cccf3273259b3281a5e564bdefe8dd9c2964ac7ae25b591b9038f1a4dece9e4de58cb0769ffd411c0aa41158ab00083652cec09e2ce51c74719b8e0709a25625c3a27e5559f10c8c9634fa2aa56758670769a25604ca5a84f580b297a229145c0c2145579b2aaa5955e2cb42842577f6b597776c7974b1149a255bbcaaa5badf7232656af4a895f70b99411567cb8223255777a39efe121a001155c5568015493524a25679a5493524839a74b9dd9524da920e59af9342cad2342545b2d6809284e84be22353db2aa920f96f8885413d04e4839f920e59e054f2c0162b483854efd3be7fa87c66c453bf1ed87ba6c653ab282932707f8239483d20e413527749d9e066a483ba776527749d83ae0ec9b1949ddf920ed9af9492e0127c08492735520f0e9839e77651c706e81ce695516713484c6870509342499c144cdcda6e3845e723512f1179c2143be65a38f4e479968e45424d0920e783aa6a450b72c783b62e99e59424de066c6839a7a4508f25f9d65413de9276383b279a504b7ff9e021179c29004c1f6004503b2709d5e1884eb73518f213a5cd32164442b10e84293a0d09e9bf4e372ad98a9388e0de5d04e13347850d0b6e0de0b64d870b99575342c9a60e14cd700a842d324cfba44b4c7718ba16d292c08292541633fd85e5056c15a00181610fbc3ee2924c2b269a3d52ddc9a60434b3b01580ed2b1c13673f4a4b95182990fcc28a08e433f371a21e3588de642443372f692490c0cc5e2dd421f1eb8781067c1b2067421b2db8c7690741330c08132087902611d8b4e6caa6be805821a0e483aa0d29ea2005a419086c30204c821e11da6be80590266ca821a2129c3e29280560fc9ea2027833621ba00a07487c6054a57603b4337086884a04c821e11d90266caa6be8059c3e2929ff69a58b1a073a3d1087c30204c821a2129e1608783920cd9b2a3929ea20e7a01636187ae1ff9ff60cf807a2cc874e7c48f963ad9c3e1c3c4422ce43377858be633380ce0e696ae8809ea22dc822e8318c91087de1604c8302086884a0879b2a0cf9f1270f806a1108b3a3aba1226f083362c79ff680583fe1ff8d850cfe32204c421f785830204c8cce086884a033805e0879ea20278ac6802870e7c49c3e1108b3a0cf8eae8058e962cd8b7247187ae342a6f67e8470f04c830211b97067389c3e44c870d2b1c0ce7858132086884a21b9ff670f8b322b19f121108b3a2c5e2c28f34ac704c821a70f88720c08cce67c99f611b97066b09ce204f94921c3421f78580ce0c081320868b864f58832087a3ca0e183d68058e827c4a1260cf421f04c83022e193d6333821a8ef893270f9ce264f870d04cc21a212a022087a0162c49c3e2b181320e48b166ca8c2a802841e32c8b5a84a8f5a951843a3849f1130ac3022c59b2a3929ea22b1808204c8392086a02270f884a07a8ce60b08e227389f1204a8482114a45a3cba14a84d815a01ba2263354b1704c83922b1821a0c0a022087a01670f884a01583aa0ee9ea27e8a3de220980a7389f127f8845284d8b1677441332b1821a0c0a022087a01670f8b1221281326ca8e4a0f880827a88b6a38da00a1078cb22d6a12a3d6843a7c48bde85e8c2a738904e07780a640e81161eb8ba938dce4a7a883e207a8ce60b09ce23889f122f7845285e4e2311a84e50b0c1ea22f8e2104ce022087a01670f8b1201581327a882c28028cb207498650b0c21e80581327a88b6a086830270f80562b1884a0b09ce204a81b60548eae3c481aa7c4886311aa35d0b0c302339821a808821e8059c3e0158ac621299f267d96629c093267c4a1363ab8f123ee8fae990847e7fd9fe2218886a0b08e362a041330c0a022087a01670f8ac60efa3de2209ce27c4813206d90b64834ac7087a0160c09e162b196ae0e7a10d2b1c21a0c0a02270f806a117884a4ea8f028528b3a0579f121d2c12632643f30338b860efa3de0e1a12a73880967fda69699080623e58ea203b81b20719b46139421f80883020868cda2dc9c3e412821e75583f20c083922d090ee7c48b723369d561eb821a212805684d8eae3ee9e76483421f412839208683021d29ea270f8cda808884a785845e0e69b2a0879f1211e8bde2ce8ea63178ac673881de139421f1d29ea24129e160e69b2a0868302) (ReplayFast.packedGroup 6 0x12dc7d28d4a2163768a9212d866a3e1948e42e953a65ba2a255344b7355948253ca10e5ce44af4a08a924a292964a8927e19a8c163e440fb26080da14380fa2a4835634386e688684b6430966a419870656e95ea55a8c6a3d084ae82e8166579a0c657847071c185fa5a391ad03ed2c24ae92d619a8f8603e90ba09e996e432a2a24b3498313180da143941a2ad87d20a194c22608aa628a8e8a86594fe556954619a84f26eb498353094fe8d4948e554460731a970e89c40db0b882e61b982b2143835603687061cb40db1438e5e4aa928249f80da4cf450f0d58e569d1a4f60d58e569d1850e4b68356395a746181450f0d58e56260a746357850e84b8e568bf898687649830d58e569d1a4f60d58e569d189824b686070d586e61819fa28bf82e20bb866a4ae49832608356395a74613184b684ba35287691f29a4a2fe3728985260caaa395835686584b6432829a1b989822698b760df813253b835a55082ee4cb5543395835a51e85fa77d852e7d454ef7a09ace0eb9d9d537de727ed83aa6bf4f733058f728d154d77f18435372c50e9608d1a372536b45b8d42156535f248948d4d5c3966ab52f378e9fc20eb9b693d0c6d231a8f414afe51e98851af58295c2584a16e31a9d4e6b151734af97364ae50534d793564d989122a3a305323c2ee537435713186e60d584c232387d218a85f241489ce85385f218a83561f484c2323905227386328b297364f986ee395a32a45c903e60351731bb8e56454a32a45091728fba3de24a91ae4d049cf53794be550a3528be8a8e45c955e3558f861af89cd414d05253e5207395a1a5323c3560a187d22ad862a32394da48192f24da866a8c5536b2888b7a0bb93714bcc62a53694a253394d619a8c162a98a2a3a2872a80852074da82ee5314c8f0d587d248192f232397168a2973643a4c8f2888a920bb97164f493664d58d561af8c8d4f4ca225cd866a2de93d14bcc7d28d492062a4863218a85f245c92f255694ba3558f861af84f2273e30642f89ce69e52f31c782ce997850a1ca9d42261947a61c94c24bc9bce84551731bb8e56454a32a450a3ee4619171481c7d24818a2284782ee8629012834a1868858591481c7d253da35253b8c165c594fe5208c6a8749089408ca92288a0890d5c4c2868871e0d5498713c866a7da435718c862a6c0872a58c92062a98a2a86590220d5898658099f958cc72a9cf8e41481d63248194d558cd6320bb85928bf82e28ae92b958ce3528bfa1da523963216461db4fd82e64a054d78d494d6528948e5315b0318c862a2aa90ca865829a2998a7e1ca8e42408898698e837d408c5f240882e2481a1da93e50234089b02876948251ea2de4fc61db8a6a671510c2e2510617b377a179875c2ee4b561ab0bba3464b361a38b582e6866d2da4a96197350a2da142618b4e4a3464e2617b19a98b1722c2167225f777dd86427c9616f8a68d0e5f860c319aa0c1858deb60eaa05d359c8ca23387a234f49870e0a4869508ad23598985408d2aa4a990224a1533f53692a24cf93de3db93e1854c3820df8aea866614f0bb937d721dc7e37c9c854b6c2e24b6612f4a982e650552070b8a519408d27e40892713dbe75a1b48f6e88650230919022594512348191216a6ccd245b55f300b9a99577d3fe4fc941a83f941132dcd2637c8cb6373556b57a95de57c95ba55a8c6a84b613f1c99fa1323c9128c14aef2bb8afa32394353d0cf42422613797da5f9363cd8e87a612f344891e2e7a5c5847c2ee4d358b784788fa62d611f552891e548594b8478912652611f54f88fa54d61171b4a29d61ecc6e61e610f1b486b653f5873325942651e94c261ca6495d4d01a41998013e4cf9242250530bb9395314d75a5d5a5d65d44b7f32b90510f2c3ca2df473b0e78c510a0c73a8c941fb0a081f9798c0569d342272c48225096c25a9664eb70f18a49357cd5e3ad4f4f1968f4d50fc3aa50f4efb0ea8ef9655de62882498311d8981320c65a3204fe70278fe5652c8e2552459713084ce16556c75b1994a65560bf241939d82ccc62059a5f1800c2ea80059271b499257eac2ea9225f1f0bc82e258b4fcb3089f1d13ec69a3f241fb13e81f97a7d7427a7a65d6b4dad20bc9fa96b4dad254560ab0bc94dd800c2f24ff5fe7284a42942bc8fa31b90ad1b0c27e1b05fab0bb93b17d1c2f25055ad30bd92a543be35e4078a0643b48a31bc88a14b2cd124b246c31b0a4d1391e1465194a9f8d78e45265ca9e2654a170e79acd265c7462858d32879899558dca9a6b44ff33068c2258d4a971ac9f4528fca9e1638a963fc8a3e4288dfd610e1866104fcb1b28fc9070c1c268a81ba69641c307381c26e44f933e4a61d3f2c6c6571485f3f2996e2175f4f86185917a7c2561be5e7f305a03d16bc5b216b5ad32a7953959dda2259d9ad179bde6e6e781d27425e6f07181b671a58076019c020719b85601c1b60749cb959bce9e1f952fb4be966e4c0461b601861904ec1a6)) (q (ReplayFast.packedGroup 6 0x5238a562388e4525cc6d617d82f23d39455227c5961f382f25178cb651c86d634c85961f382f20ba89ba4fb87d2518482b0489475165d4721b58cb634c8a9220a824e22794525158dca16593ed227ccb61b582e285e8986165973d20ac6d6048947685e97691b5d25e1f39d3e51392e20bb971a165931518ad10a443812251d824e8938bb649e8cb64d7945d091d20a8a44123048862a0bb82e209187ce4ac93160a1a0ee2749319048d47218a82e220a959a18a82e20488cb620a95924538a9228882461f3973619a9596136958e56b8b7a1b595a643184b22ef8d12568482b0488cb609187ce99d862a2a98e060a1a0ee5d382a24c2a4ca46391965cd919118ad47220a812232d82461f38aa628a87360ac9d3e51586ca5ff866a514862a4c1872604c482b0488cb688593ed091c2f20bd82ea0488cb6443910a4fb8f5249e42231f382f20bd9279048c1221f382f251581221f3869a37882f60bc82224fb927a513947215c9106514944a42582566d4a4f28ea9465088e53a048c122088824651741230488d6a18a9b5a091944e51b882a08594723768d3222594622aa945644190aa8848a7a3fe48972848a8a3dc482b51c8dda9a19455091c2e204892e24fb824642ea0d251ca186564424704892e208895a209186d689e95ad1b5d2e22f0424704892e256341231b581222278a122a28972355882a13697623e186be431a3060918a4120aca122a2882a2ae900e6d48f86136976120ac2222a2897223684da5e397625e48f861e590ba20a859656b482b3788d5620a4123048931e0bb9455048cc5235586d62848a8a1afa30604888fe3a242473ba824609f82be22589dd048c1223a2482b091827e20a8d6d048c2ee5198a8a2848d561afa30624582ee0889462517946e2a28a1235586be8c181ca0bb8f86430966a9758c62512a6661348121314d31a0bb94511b5c6d6227d73e51c945285e97191b5cca20888a122a28d5622794723768efe4c7859656686d66d5891223e97563148c8e5d64eff3558a1224aa752331489f3558ca20888a122a28f861af90ba8c1996e24a891223e889e51c4e8b49e97364c5489f44193165c9972a5c88c8e97542230888a8a3a28d124039b52227908a3e19701227d73e83f96fd088c89e2a28e8a3448222403970a6d4907251c489f2a28e8a344901283492e2564947286193ed088ca8a3a28d124039b52247947208892e222790722f0e0fe566489f5c0948e5be422351c8a8a3a28d124039b523f482222278bc2594958d2f0ca8a344900e6d496fe227d0724229595088c22283f908a5cf42235bf82222278bc29974e8b3a299ca0a1a0ee3bf82ee4c689d24c54eff3a299ca0a1a0ee2848a8a49e94522488aba4039b523e194553a2c4da9d28a4356b946e32794725d8a2ba5cc49d35cd931d261d59a85e959122be196261465313c85fe5938f823f4a0ca162864a274848622b8a421944dcb09f95bd357cd2637c9941331ca9293b4cb767595aa5d78cb61648cc687f974635785961f34d5f0bc9469331d46a9ca979651a99d656a92e25d197365cb4cb70bb9469323cf4a5e64b776da839a7ae49cf6749a0a0ed997d260c9826df8462726498311684566e6483720d8885099c26669f844e4624803427a5a51cdd09e33144c36528efe62d40db13080d91baca228e046e752e94f69a1954d143cad610d44c71cda13205b43571cd816e22f8879036c6ea03692e28b584c61b9850e1ba88020bb8a222a480da35a92e20d592d64ad92ce4b7a1aa2448c163768c6a404901a834996e4199e7e37d8cb628a9f4e4ae48031b9850e1ba82ee03692e244892d64b780da4b892b635a92ba4368aaa2a490ca0a69f724b08a6683fa17a43185922efa55a4b2450f1ba86e620080da4b89412506940a4fc8c6a143905e41b9b522efa102272a345200c80203692e2504892a35a93f643f91025048aaa2a490ca0a69f7257793fe29990c65238bbe5038d129569405200c0da4b892711c1ce5e04c46eb1ba82e603692e286646eb0b986e60b890d213186ea4aa92824a592a249f928a376866a3dd941d1baca920a682164328a662aa9f7203692e2131912235a92aa4a092a249f928a376941e19a90c698a8bbe1648d1295692911b9c0da0d586ea395872d181d6ae0b8a1d503ecf6616340db03680fa323937d143cc6a60040fb03e80da13194da14387d218182ee13194da24a87d253894ce305947e5318c6a874a0fd181d3824cc937231a928628884b75d4a34512bde7e6538b7903ee4f6036c4ae13187d20368a2203e850e4f982ee35593424f793ce1b48c6a2a3891220044af03680fa4b640db03e80da1f484c652f94fa27385fa1b940db03e80da50540fb2a480da14380fa12b84c612d87d20bb8d5628886065cd86be4144607355938a4e493362448c6a1b4880112dc2ee45c92c112bc0fa036850e93f87d213182ee4d9939a4f493e103ec4c62608d5614380fa1f484ae12d947a4bf94ae18194b9) (ReplayFast.packedGroup 5 0x44945878e8a0d65d9457b0bb90f113fc68a8ea412313f82ea15e8286877812115ec2f243f44ff0bc9115131cd7a0c5831e1bc825617b444733c8479048cb062b88d4e73296b9011c0da04884c60c6831e1ab86b22bf83122b880461a5864637a9dca1118e7a7b54047009831e2c18afe0c48046008803e0c58ae21aa91be1b5872a4c184fe47b857a16146d70c6831673c9fe11abc4c603681221c986ae1acc67e19992151abc3120c79e167da85221c7a13d1aac31a0c783167d59eca797847e46f46471a584c60368122199831219193061ca9fe11a5c4c60368122199831a0c4831e7b29daa1489ee21ca8de9131c4c60368afe0c683122b88c4e11e44c747884da47580da04891b20c68312008831600c866e1029e4e76a84d2460839a0439ad5091c432996824610943572b4a33105bc35605b98510d5e28657a97ae327828661f80da048983a8a586b60d582960a98aaa61a89023f243578a195ea43a97ae327987e52e86ee6208f6e13396a505bc2f252e404b0bc93f5010c0260c6a26d00dc45676d40275ee8ade0d584c605b8afa31280262a986965ba8479009c356009804a0108ade00d888e12ea59d1a5c35650d81e65fc416f05b86960d5911a4c29f9a136835505bc35613186aa1a5816e2518afa2b78a1a44a890603681223978c5a4518c2281946ab1a583565f584da48946970bc8356446930a3d743571a583562f291291a9c7b66cd46970d582ee43590f50d5c0da2be8b021aa835637b869633e84e64488bce8998aaa25b469750d8cda2bb43571aa80da1cf8afa2b78d6239586ae31384e643986a645486ee48191421a58356468852a81946af33e911d1aac0da1a986aa3588e56481917a1a58dd2447863213946ab1a9828605b8aae1cf8afa2c08dee48297b91a9ddba43782ee440469705b8aae0a186a645486ee22f914118adf86777843e7b9447b11e9262088459716595c25f886b25f4459716586aa912459758486ae581450b1a5869257342231658222048c12214285964ca82ee51d450b18a92e21b5a1921bb824a14287ce0bb94525158e5640f94491f3c62a1b592e2864824a14286ee165931a4c78e5640f931118ad9ca165c82a1659faa1f3459720a859622789725158aa651c86d618a8e5622b945125cc2e220a959a22785962a994721b58e5609388ae565489f04895b520ae216165d4722a486d632d8d3216587ce0bc82ea20a889e4fb828687f945225c82168849462515907a))))) (q (ReplayFast.packedGroup 3 0xbb90f207e944648c8242403a5164329229090d64e3e09b5209d91f617f8242480866a13c91ca194858a120864909dcd6a1318256493a5ca47298da13f41fb49182ee43c923e0bf900e4059b5207e91f635a84c6095924e972a4f247298da1a2a3aa48c41fb4678a2207e82750bfd23e28892462a486ea344a34623e922248a923220c90f907ecf5609085fe2888a9207e90aa2ef9202344a3463c292228cf9229090d1ca1ad920107ecf825958f5609085fe43382fe4808dde19a966613c81fa83291ca37f8d2a34b858a192856e3568c12027840e0178acd191c12201182e2) (ReplayFast.packedGroup 2 0x7ec38a2459935048cd6235a86f9011c0265d39b5e93240230118122449857a01181224769126191916200c80229b981fa09d8a22491a21248a920219a8b7a48f9446090923109dd2463faa1867ec923507ec12200c802201186469b991624498a2249191da0859cca)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,3736927377509272525321),(3,14317711826952),(4,3662869445675231742980),(8,163),(9,195),(13,2142890537688967173133),(16,11770663865476),(17,7505425190169233),(18,21223467038),(44,16931878939273),(53,3609646665553687049),(54,98989),(55,3609646665553686537),(56,8385584908761133),(61,9295900658642953),(62,45656349257),(71,26887659657),(72,64848063),(76,131132),(78,4294758823563436175),(80,104107),(81,27827707019),(84,9443501363434500),(86,18427031855117),(88,1163494810061402775557252),(91,62971956),(95,20493313791503),(97,3735817411837107844),(98,6838846670840452),(103,10876906703889),(105,27690344591),(106,10351220562611727),(112,13075795180561),(120,16452051345033),(126,4330717661055984206),(130,47802007),(131,14315832778760),(132,12252775786643),(134,1035021001272032513545),(135,15695472822345),(136,88108),(137,12674016471191592),(138,10351841726713381),(139,61165199),(145,15278854190229),(147,34276208273),(150,6979104057921671),(151,17626459618958),(153,4257883674913036825),(160,3754289208930147460),(164,41756302),(165,25546544799),(166,148),(171,109189),(176,16452050558601),(178,21381065870),(179,49888915),(180,25543128206),(181,25543126158),(182,1792762621682010100868),(190,10137436145328143),(192,7017952859361398823),(193,7335878853892539431),(203,10277415978813956),(204,10280715588489253),(205,2021525599668948495),(206,10280715587439108),(207,9024754726062264),(208,201515),(209,30646816933),(210,15691170269828),(211,31316855445),(212,45176485),(213,32275024590),(215,10347922430381574),(216,10351222040580135),(217,10351220965264902),(218,10351222039006729),(219,16524545476653),(223,24471752326),(224,30917873831),(225,30914203270),(226,4330717661055984144),(227,30917873286),(242,8460290790870693),(246,61165193),(250,32931924617),(251,31332594341),(252,28494867076),(260,10488934797694474),(261,10492234943715371),(262,10492233332577802),(263,31730014916),(264,10492234943714826),(265,45176458),(266,61429293),(267,31452124810),(268,53303467),(269,61429386),(273,32401347748),(286,61953188),(299,2292234432867235899),(300,14664815953041),(301,8605130076237),(304,8458914237555224),(318,13215379258939),(320,9434983906415620),(321,10774465702553106),(322,8947705116393019),(323,60118666),(324,30783661714),(325,4331669298864541863),(326,31585291913),(329,17487022119654),(330,16520107335761),(336,16791486146613),(341,4402837091334253093),(342,16792291452981),(348,4477016615448117),(353,8601364097556),(355,23376050819604),(356,28491950096),(357,17480558345786),(360,2272956331817464852147),(363,4006810751191577271),(366,4006810751190003367),(368,1145501828419633041445),(369,7825802245001383),(370,25682597543),(374,25549696675),(375,1154959845310172526136),(376,7825593401697430),(384,61695643),(385,32253747312),(390,5316503284382453784),(392,28506688165),(394,3429221345604956205),(402,11052161512006698),(403,32935873173),(416,4511425704497862283),(417,19341000208),(424,25817594943),(425,2143249838917807275016),(432,11056490701675039),(441,4330923335497035796),(442,47277449241),(449,63275580),(451,18427031603725),(453,34556707007),(461,15147331836069),(462,2021311946119204389),(466,62739979),(467,11406618723912196),(468,11406619797654020),(469,529875341137308366412297),(474,22279761463817),(476,60140237),(478,15696548434117),(479,14595962014340),(480,15695473642116),(481,15696547383940),(482,8460429710954664),(484,4620076147974136400),(498,17004903895688),(500,105119),(502,51726893),(504,8425382101751980),(505,4758655063023684612),(509,16383207117454),(512,8495679029725841),(518,15970888681608),(521,22971519113798),(523,16383070518923),(525,16249395454157),(527,32408182473),(528,4619861871499967529),(529,1182799977204654135915670),(531,17623916054605),(535,7516409657426217020),(536,62740133),(544,44912293),(547,30646815364),(549,4406445886188109),(552,34273574542),(553,8742562471438),(554,8744180424269),(555,4619439104024407605),(557,2273262788112292355734),(560,6637053465847980624),(561,16383207118022),(562,14321487285390),(563,16383207117966),(564,16383207115918),(565,16383071587470),(569,8458432946446417),(570,16317982808177),(572,3982991493979679),(579,8948396621594152),(587,529828845200978394488836),(589,32400841389),(605,14680282805364274),(606,16593123120273),(608,8314800882080270),(613,2292232508724770869),(614,32274486981),(615,11970670340647444),(617,55650951),(621,32805067465),(622,15591578185),(623,64072340),(624,27432946341),(627,9023172146958377),(632,8354667478227141),(638,13689750181400079),(639,34421983943),(645,4617535984146598408),(654,15969948371080),(655,1154870055825410652180),(657,32400839364),(658,11567329779849),(677,21239726655),(679,17626461460651),(687,563654066035870157327),(689,13148410945679),(700,32275012771),(709,9471473955654153),(713,17606831528485),(718,4758337235311401481),(733,4619860218466030117),(734,4405823643351099),(735,2003299476452429321),(744,3699934612167178),(745,10316731723073576),(748,8988677403673762),(751,220001),(753,14525352717454),(765,10281332988987913),(766,8425314324685005),(769,45664479764),(777,1145719658164695091721),(778,7649599860052612),(779,34154076905),(781,8670639898856598),(789,64345812),(791,199467),(793,8953351693196884),(797,17623381274281),(798,4620674625356528802),(799,26349670917),(800,6697271503384117),(804,27297354648085),(805,34154340046),(806,62740106),(807,16518620176438),(817,4477021050675262),(818,3840053625231882),(820,32528492178),(821,15759890534567),(833,1893062500639052809),(834,15765258456725),(835,24469110335),(836,47274309705),(840,33618519730),(845,64317077),(846,53827211),(847,17487022116011),(848,47802005),(850,17625263749333),(852,8460285807450152),(855,1740103712809703893671997),(857,4584115792197015182),(860,2143142813759340562441),(861,2255782805314503227),(863,4006810747158736009),(865,6766965536346129),(867,2374611794126635871369),(869,2021454954838641165),(881,34423820472),(882,2255887530972703263),(885,32936921749),(890,9020279890671675),(894,13378666921752635),(896,8737996964399),(900,65891507),(901,2292234774044760602),(903,8737996959279),(904,6836922118378628),(909,1163698193149439382459524),(911,17626477227246),(912,34426713278),(914,62738057),(915,17557085609150),(921,7009925527627107332),(922,10383795477309480),(923,8670640303840903),(924,14644819519900694),(925,10281885027553317),(927,2217922837779799710874),(928,31729211557),(929,19341007897),(933,7468999295396368),(935,207625),(938,201485),(940,11842745355909),(941,22457688201),(942,199439),(945,207631),(946,1804116892665793037),(947,204601),(948,2001149307240846345),(949,8354875116201114),(950,17556276621496),(951,32677943980),(952,14114511200901),(953,49888918),(954,219935),(955,204577),(957,201509),(958,1894048284620626441),(964,203559),(968,17625267677880),(969,27971130564),(972,10527769230595599),(973,213805),(974,164653),(975,211759),(977,199475),(978,16524814669969),(980,14663329332881),(981,215861),(982,30646553225),(984,34289608370),(985,21),(986,16524007018663),(987,4477012584190489),(990,204607),(991,2217886738614036568218),(992,211771),(993,51304494647),(995,2254513278874835482),(997,208709),(998,17281662946454),(1001,923798378502990613001),(1003,20217631100425),(1005,201541),(1006,203589),(1007,22591899693),(1008,208745),(1009,32528492181),(1011,8812546831262891),(1012,211791),(1013,2678969353654309),(1014,4331843912636899470),(1015,30659676804),(1016,10311773026261513),(1017,1803448045188423689),(1019,14311925769224),(1020,4330644128664934942),(1021,6838365632402564),(1023,62216363),(1024,8495816743920270),(1025,9024411118173854),(1026,32677945038),(1031,23130357398),(1032,2254618415104272392),(1033,62212745),(1034,203),(1035,51728549),(1038,8317833299724965),(1041,8670640303837831),(1042,8317827496835117),(1043,8175441031493673),(1045,8177645703238340),(1046,16798747553975),(1049,217969),(1050,312082629362987473308676),(1053,199463),(1055,32928518309),(1056,2256098158049258004),(1057,14320680391304),(1059,16934843550870),(1060,8174203805136937),(1062,11310486765746236),(1067,7779281837615),(1068,14311925762056),(1069,3947878920768009),(1074,105114),(1080,17480564686486),(1083,17626456741535),(1092,11842745355919),(1099,6692529457093157),(1100,8314800881818126),(1101,20081805642249),(1102,32274470565),(1106,17626459625643),(1109,9291426235685385),(1110,3699591022661129),(1111,7497411993101),(1113,63275685),(1114,50412688),(1115,16792295131189),(1117,2002345645007969798),(1119,17005177570466),(1121,32132929679),(1126,4511848055746156715),(1129,64072388),(1130,8601229325293621),(1133,22279225379337),(1134,50161319),(1137,19094599697),(1139,2001149307240847881),(1140,33202208414),(1143,16313948112969),(1146,11772274744966),(1150,3681984076846471689),(1151,620176422372982130066685602),(1154,17209721459866),(1155,31733162189),(1156,34154340069),(1158,17689010606224),(1159,529875341137308909849092),(1163,1035020967604187580937),(1166,524902932689793821971462),(1168,524930602805904386298886),(1170,4295601320978577455),(1172,13832683062039556),(1173,31730014922),(1174,211),(1177,108180),(1178,13378666515169851),(1179,8987299652668566),(1181,8175440755718185),(1191,8600288523821),(1195,24474638507),(1199,16868546291916),(1201,7507628377325201),(1204,6903916944181451290),(1208,50687647),(1211,23129574025),(1212,4619861459183128617),(1213,84613),(1214,1140288516411623760482320),(1224,34273574554),(1225,28493818500),(1233,4620357339471745670),(1237,4617465608959970824),(1238,61165190),(1242,16792296179765),(1245,8458293872984109),(1246,14253593078798857),(1251,16524814699726),(1258,2272956331956517808772),(1263,8176261616931388),(1264,32274487341),(1266,30779985541),(1269,32140283086),(1270,61972685),(1288,22590023720),(1291,1121344577336142238944393),(1295,1034912703361480397316),(1296,22581104671),(1297,32400817809),(1302,63277733),(1315,8601364100661),(1316,6485353944873001),(1318,22586397257),(1319,12674084645129765),(1333,7826077119231114),(1334,32260022326),(1335,2143575792790452334633),(1339,4618171372372251174),(1346,14182002491423),(1368,1173568825486730616334),(1371,8949360045358632),(1372,6767928949369384),(1373,4294756899263379503),(1376,16515264471080),(1378,17477337120296),(1383,8953355317631147),(1388,17624589233833),(1396,12528167712308),(1404,13766482534537),(1405,16513910190097),(1407,34291180239),(1421,28507699805),(1425,8989020060222626),(1426,15696548432533),(1429,215863),(1430,213819),(1431,29712019103),(1432,32132906127),(1435,7298685252860644356),(1436,24869412489),(1437,4257883673281452552),(1444,14313687686277),(1447,17623906023469),(1452,3320497155124253221),(1457,17487013410927),(1458,4257672150975017525),(1464,7226434788877),(1466,62765227),(1467,62757547),(1469,1700095637231528856072),(1473,62215823),(1476,16937797112485),(1479,31321311876),(1488,41757838),(1490,4792573091927560),(1491,41755271),(1497,23381421615636),(1499,30914203279),(1500,31452124815),(1501,8312865726682632),(1502,10281058111080964),(1503,8315212393372168),(1504,16383207119558),(1505,47012011),(1506,8460704581505189),(1511,16248978067501),(1517,61164169),(1520,62247589),(1521,14320680915592),(1522,10281883819592196),(1523,34291178686),(1526,16455824417484),(1530,4582421288110028319),(1534,26199195940399),(1536,25305574333517),(1537,7330050775458313),(1538,31730014875),(1540,33750622413),(1541,33743280836),(1544,4405480046753333),(1545,9024754995802316),(1552,3139556136233323233305),(1560,7262014611429428),(1561,27952969745),(1563,14041888381492),(1566,4582913875908519983),(1569,8989291306385038),(1571,16933231366806),(1573,4257879402469412361),(1578,10351220965264901),(1580,4406441711528473),(1581,16520375738904),(1582,9914027673673),(1583,3320920742650736181),(1584,11406962991569417),(1586,8317819975377417),(1587,63551667),(1589,6763929262123565),(1590,17480549725760),(1591,16520375738938),(1592,32274501292),(1594,16245362598537),(1597,14044563013663),(1606,2001606497779063305),(1607,16520083429912),(1608,26267918560815),(1609,26199199084079),(1610,16520779472969),(1611,8317828302141485),(1612,16520376848465),(1614,4367838968524921506),(1615,16524545200295),(1617,4439367835573112470),(1618,16520376787480),(1620,2217886738614036551834),(1621,8353568098192037),(1622,8178121091125289),(1623,31733925933),(1627,213885),(1628,13216729563176),(1633,23130362021),(1638,25811286080),(1644,16996028190855),(1648,16447085301927),(1660,6696735035914285),(1663,13150294198927),(1687,4331810448400815276),(1691,12529508575271),(1692,12515685460015),(1702,4404040523213513781),(1703,10351428197436934),(1704,4185825808144715817),(1709,27971127444),(1712,31854777994),(1716,50405500),(1724,23932512403),(1745,8174478674655277),(1747,4617465615406617124),(1772,12254926890029),(1776,10280714513697284),(1788,13766483055238),(1794,16240656545837),(1825,9023998515247628),(1826,2843487138755087460889),(1835,2272956331818946997391),(1841,2198483468616797807663),(1848,62214309),(1854,2143576213353649967630),(1855,13145724755594),(1866,1025597568283200200196),(1867,4185333081423501837),(1869,16800081332277),(1876,8460567284127789),(1877,16524007542949),(1878,5992631518648840),(1879,8177094318133820),(1880,1163919770885736698555527),(1881,1893062500639578633),(1882,17281535285933),(1885,31730015949),(1887,8988608282337442),(1890,2273154701307304815748),(1893,31326309001),(1896,63037151),(1900,14316511207469),(1905,3908425483557385),(1907,8386548874665013),(1908,9326884411413508),(1909,25807579160),(1913,2217795997016757209224),(1915,16524543891627),(1916,10492576661261834),(1921,3068227749865069581),(1924,31316856463),(1933,1035020967602979360265),(1936,7779820540457),(1940,4293419477580668452),(1942,20080191621641),(1944,18422729284105),(1945,9329083434669060),(1947,8388193296065033),(1949,22279759104525),(1959,34141716110),(1962,34289607369),(1969,1211282291259095947226760),(1971,1755653235342195318317),(1973,8316592448919611),(1974,4294759441364491396),(1979,1840990801943611913),(1980,9023441791905837),(1986,8316178224148525),(1991,17480558378009),(1994,1921998196476869644842),(2001,21238940190),(2002,17623912847932),(2009,17693180533951),(2012,112779),(2013,4618383304024422971),(2014,6485628802854957),(2016,17624981915701),(2023,9293627406424585),(2034,13378666519098925),(2041,14595422990912),(2048,41452090),(2063,13378805572868668),(2078,4620287254184906813),(2080,4620287392188786801),(2081,55918228),(2083,27955367951),(2084,30646815381),(2085,31586339477),(2086,112799),(2087,7331012052806152),(2088,8319469927309884),(2089,11407515300694532),(2090,24460165686),(2091,5588619768545176086),(2092,14321488027151),(2093,3826243861036153880),(2094,12956454058760721),(2095,3609645007833956368),(2096,9023983606593077),(2099,27827715723),(2100,213845),(2102,13353362459780),(2103,6836922120737924),(2104,11428729364),(2105,14321487286926),(2106,6838846670838916),(2108,16524812852395),(2109,15146779485316),(2110,17689007444112),(2111,26267915417135),(2113,4511425704489997978),(2114,8460704588861608),(2116,30646815369),(2118,15696548432516),(2119,19342583833),(2120,203557),(2121,17600250926629),(2122,26486067365),(2125,7261750353240640),(2126,30645766788),(2128,32677140652),(2129,14252096437905),(2130,207629),(2132,24474636455),(2133,586580704477760980259844),(2134,4511953607518947994),(2135,17557083483807),(2136,4619863108704293385),(2137,65885839),(2138,8460567150432424),(2140,9023168515707452),(2141,8989294401258658),(2143,37775391),(2144,16524814698668),(2145,23381421615641),(2147,63530645),(2151,26130208028205),(2152,41492604),(2155,7085755747341444),(2156,16518358585488),(2157,17626475638968),(2158,22857456779),(2159,12673602937704487),(2160,45174949),(2161,16524545479372),(2162,9023445001364045),(2163,8988604112669841),(2167,109210),(2168,20708664452),(2171,2256100293057221140),(2172,5857215542374697988),(2173,5299931857844981254),(2174,28395928590918),(2175,66940575),(2178,28507736741),(2179,16247379041997),(2180,53818516),(2181,109215),(2184,31854774933),(2187,45176463),(2188,16383207118025),(2189,10314249611252740),(2190,27824827531),(2207,21238933529),(2208,28501158532),(2211,60378761),(2212,55650955),(2218,32123213455),(2219,32928516740),(2220,32928516757),(2221,12528190827145),(2222,4403895599917593),(2223,26130198591021),(2227,17556546639550),(2228,4618382739368599085),(2236,6505733887642307588),(2239,41492538),(2240,15969947823752),(2242,53821076),(2243,185125),(2245,12526286301209),(2247,28639315078),(2250,17626461465779),(2256,3735817413582200452),(2257,47274307661),(2258,47267749965),(2259,4620674419198098594),(2260,16520092623384),(2261,31854776485),(2263,62740651),(2268,16243342474285),(2272,47277453392),(2278,16524814698700),(2279,14252096430734),(2280,92318288),(2281,28504533023),(2283,166665),(2284,472938924028930770078724),(2285,14389802781321),(2286,10280714513697293),(2288,1035020965675075127821),(2292,1804118820294498826),(2294,10277415978813965),(2296,22590026792),(2298,1967268544432590345),(2299,62740111),(2300,10351427123695119),(2302,16455824414833),(2303,10351839440555526),(2304,4757809466641222660),(2306,3139772310326473667088),(2307,20218434833935),(2309,34426707134),(2310,32122162822),(2311,10351839440555529),(2313,10312046829900804),(2315,49901215),(2316,16520780027977),(2319,24471752329),(2320,30914203273),(2323,24471752335),(2325,13215378472977),(2328,18500448966159),(2329,34556198592),(2330,34552521408),(2332,150281),(2333,5280754788997532676),(2335,15691170269833),(2336,31317904009),(2340,11566095552542),(2342,34291180270),(2345,11565176787588),(2353,16507324363821),(2354,7507624615810182),(2355,561963533549475467448880772),(2358,4602343499995650238),(2360,7048441742037636),(2361,13766347526788),(2362,16315023723157),(2364,27824827537),(2368,10877018323993),(2370,16383071558791),(2373,47267749453),(2375,32677944012),(2376,32274487461),(2377,11564237001348),(2378,8177644760814215),(2379,17555874219170),(2380,28501166741),(2381,32274501324),(2383,4258095333859991660),(2384,7825802244214951),(2385,30645766805),(2386,62215818),(2387,28507738309),(2391,8811378329097355),(2398,14539889441544751),(2399,8460705119967404),(2400,64318643),(2402,11497396838026),(2403,10278585284708868),(2405,16247378778769),(2409,16593123117201),(2410,10281883818543625),(2414,16524543875235),(2416,32927468181),(2419,23129574037),(2422,13769684058143),(2423,16315023723140),(2424,5315868105148994566),(2426,9023445001366096),(2427,12515684936728),(2428,16383207119502),(2431,26130210412604),(2432,8670293209736358),(2433,4618380403299065357),(2434,16589363972232),(2435,16383072345223),(2437,15902170780814),(2438,55405747),(2440,32946903764),(2442,4406441711528468),(2443,32946890917),(2444,16523997564560),(2445,8812479994763946),(2448,22279223282185),(2452,9024754713187978),(2453,17557083487415),(2454,65886379),(2455,49888910),(2462,9330740770671108),(2463,61429391),(2464,665327331016819347974),(2467,16386830994574),(2470,10281059184822788),(2472,11267597743451701),(2473,8988607604163746),(2476,34426678943),(2477,4476809654860847),(2478,17626462240410),(2479,61167781),(2482,8390129546748476),(2483,15697218472580),(2485,17689007446160),(2491,21223471646),(2493,8460291869348025),(2495,61971140),(2496,17487022105231),(2499,13288539191338),(2500,7335808072294633512),(2501,7009926146103710212),(2504,2021455024766339597),(2507,28493292681),(2509,16449639108775),(2510,128666),(2511,251),(2519,7825802248416918)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27937,get4 s27937 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27937 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b946bf3db84d24ba46bb378a57a5e9468f0bb9351192ca1228894b517dc2f252f44c3271a1fa417443b0b894a90afd4aa0b895d909fc2f2009424f2ec82c9088cbc2423410b3d3841d011cb1a1f0943d009c10a036951213094f60098aaa54f8aa65538a56555824e504816e34c948e26e84b2652a39e54a402704280da544955609394120a1827e556913e08892a287f9496536829e53d8216377816e35086e617d84f2011802610e9f51088c10a0368221042d5560af827e556824e504868e53d949610295120a1864a2ac813238a82f64a890ca54f93c2647929e67a9f0654a84e2407842a1098ff20428bce2b5801a3f7a3011a3c2be544864a093941209f955a87f87d253694f64f0991e1a39fd90afc64a093941209f955a1f482bd192c64a555866e53d464b55580da544867605b424f09382ea544424f5558a92093816d0afd3c26478e56808424f53d82be09394da555827e5568dca3498d323958d623c8954d0afc24e53680da555866e1ae82be4f0991e7f6872280842bf2aa824e536955609f955a39588ae05b424f0b992a209f824e556427f09f95120af82ea50442bf53d827e54482860af82ca08f82565368d563e190be595a0ae05b42bf0af953e09f95121a68de2192954a9ad9495192c27e544819213044b38d4819265242bf05b828612c94da0af827e5448de2196a212085a62a55544b309f951238185763558f8642f965612c816d130c2f64a844b382b823e438427f555816e03694f619b827e5368f8642e965a1af84f2192840a525427f53d827e4b894121b280da19b90ca0a39496109840a9c39ef509fc0da54f84b2327941252586da53d827e3e344b3036991e54f949653d866e39142bf553955644f8dda37b92a20af951235a82ea5048ab6095a4f23b99742423954a52580461a281661e384c255842bf5558dee4a892e250480da376913e52586da53d827e1b08e163e38f8a59689da272953e2ef8eea42e84b28e082be38688da82c98b537bc2224b895f5088c2f65444027009822110ecdee088424710e824543fc43a86050fb10ea141261c43a26149df10e89dd200c43a200473710e8735036c0da0884a9f10e8a9d43bc43a43b50f710e98e143ac43a56750e710e99c1335c43a33550df10ea47d436c43a8704edf10e8edd1f8c43a1f84bcb2f28221435c43a65450cf10e92ed0d4c43a0d450c710e9199407c43a40750c310e92ad0a5c43a0a550af10e9a5d427c43a444509710e9ac13d2c43a3d2508b10ea5cd41fc43a95f507b10ea11141cdd6a088505310ea6bd412c43a41f503f10e9149405c43a9b54fff10ea65924dc9360884ffb10ea22d3fdc43a8ab4ff310ea1053fac43a8884fcb10e8ffd3e4c43a9204f7710e99853dcc43a8d74f5f10ea2a93d4c43a61b4f4f10ea3553d0c43a8ac4f0b10e97853bfc43a8244eb310e97713a2c43a84a443310e84313a0c43a3ac4c3b30e822139ec43a825447711d8221223c43a223447311c822111ac46a088446f11b82210d1c43a0d1434b10e8349137c43a13744e310e84e1139c43a13944cb132822112fc4be0884c43310822110bc43a10b4c47311822130fcc3e088442710e842512ec4ba0884e47649a03d38dc26275c4e231998131009c2860828ab20098e3238a82c648281427318def12e863513ac43a13a4d6f199867e63e4d5b2f08dcd34bde866c39fce7f5a3ea7f64d2b53783a20ee9eb132de0427c6844e7f5430341d8301194c6525294c8f91d833931ecbfe28645eb35a8b0217a4a3731e86c683f8a364b44c7b5fe9fc9009c0264b14c5b0098f51314c0268d04c4f00991fd307c0268d341630098161304c02638d4bd30098e210b6c0260b64bcb00999392f0c02645f4bb70098c79061c0260614bb3009a0dd2c9c02694b4b0b009a6a52c1c0269324b030098ff52bec0268c7418b00981892bbc02683a4adf0098bb12b3c0265914a8b009a175290c0268364a1b0098b09013c02601349df0a6a2223a045ff17f9f12704845677040fb83480f9274c67e19b9695261cae296e497325c845a2619b060e59ac9261c3ae0e69e7925cc98625c83a21829de925cc97276649876a989731189a126ea83a26ed4903036a1c123fc3a66ea489f0ec839e6f7482b20a83b25ac482b76383a6776457b412857a11684626f147cf4bc87ce0ec83b66c247cf6d39df51cfce32484461362890ae5ef460b11684626ed45571828556780460b151854e78b45fb55c85fa182861253246d71eb8bd113ec4fa5fa962d1acc2e252946af53b86ae0e893551abdb0a0e69df51aae2fe199869785fa5024fd465319b94bd191ddbe1159c0d17fc5fe10fa12517fde161129bd5162c58a7859bd61189e45162c58a2c9a021162c45a1159c7d15ede2a1159c65090cff2090456f036835113fd27e4a19ece4a244c71f08ef9103e27e52f438b0f585150bfc2e2647427793198ee30698f1090d642307963907ec24207e88fe0e2824323e891224a93c5) (ReplayFast.packedGroup 6 0x1159fd90c1c0da001847a2ff894507ec0da001847a10c8e5e15e83063d7911a14aa0e607e43070018e5e036857a11e911a29291150adc60a5e783b20ee9a1249d84626a940074598005099c0ce118885607493be4ee40071ca80da15b89020f88e5a12c9676036856e24083e21ca87260998e5a12c80066b99ad61189a19001c35e03683e20ef83e613383925dd80da1528b6a1c2844e6ce858211f863e0d88f163de86de0ac82ba69981a62aa88321f6858218f847e2da83623c58f7a1b782ba69982b61b88e063c78ece3c38fb60d099762129b4a21e87322c6a7026db8be20c18e0a3838422001874e1ef87b2189861e39c87361478975152daca6ae844e6ac44b31ca872615b89020998e5a0d783be0f8839203684b2152844e1129bea036844a113884a0278906258847e4569c59258d102258a035152c4b21ca8e5a036854a283df961149c19152ce5a036856e12c872a1c98902099835e0ef83921529e961149be1152c26e21280da02789621f6870a7f3858239a8d1512cc72a1c9856e24082662128e5a0d783be03684b27b89e4e7bd809e3458f0e1f68fb69909ef912cc0da396856e1ca84b27ba84626fd44b30368e5a15b872a1c98902099884a0d7839209b854a12ca371258c7c2990806287c454b0368e5a15b89020ef9e561189bd912cc0da1c28b6a02785820da84b23c3854a1538fb61f6a6427528f427cb435f0ef83e20f983920368cb6258835e1af9f010d7c70a2839f927a4826e160809e11f835e39acf163b38625283c6be03649636d99b1a1139ae1241c7da036461b1f189067eb44b3160861a34542032628202856426739689020ef83e20f9839215b87261ca80da12c82663d08962283844e1189bf609b9a19283ca0e7e1826e6c34a0f2839e6a7e49afa7b8847e8fa87da7e24a0f09b974a6b549634408a0e2589f95283c0da2838e6a09b9b71440dfa609b9b3939ac0da1c28a0e09b87366b9847e6b24a0f7ba844a707473709b854e6d99aca1608b6a39a44b324084ce15b83121c980da4bd87360b3a65e31484b2647896671991027ff473724084ce036911e2a9a352647a1a28bf86961cd8a0e608511f036829a1c9856e4bd8902133a282647a53d446d0ca0a38425445c8da07e87f614a511324788fa61748ff2fc836d227d0f685a482b20a889e115844a26083a6761489f1ae889e23f510f7e583a67a54f8b27d89f22628f89032c9e627b80c9442e00e6c783ba7e5510771991031129f353ffc29a432807e29046cb78186c93b2caaa31346bf1af9c061189f3d1afc44e1129c71182c60a7c240376d1803611286bd260dda66fd84567b8497371ea01a1159e3d258c26e6c7494710a84791b3c9621b348e767a999611599c51b3c8e615e46cb6e19b7e10f9b8d1afc43e6f2460b1829c1e1159de91aedbf610f9bb51a0c4323ff8682109465325c949100dc03670145132609131102cfbe0d1801e14442bf27f95d257586ce606404b1ae82be0368ab60a186be0af80da01289fe25181b239786ca0bb94a6194a2d2102a70d396c0da274cfea0a649470af92e21aec04a06c86951a1c9d25aa42bf01281b217d404b396804a60b82be3968686012802231687d2511984e19298466128946945985a1ae900d396c4da1a146bf09182991a1c04a4d486864ae89fe4b8934a39693664a086be4d84e5b0a18e5a9ae4e870ed99cd321d8761989835012c70a01285f51a3c67a197983d17dc68e775404b17d82f20124a771989819012c04a0088c5a321864a51194a652ca516404996e29d4c8701287d20bc94ad012c2ea012494713698562848022251984a945901265b982e29de2be13249ff51e89fe0bc97a527fc0da27f95ba5ec87d251e97aa2888a7605ba346404996e86797a129dd47a1368e8527fc2e251e48df57f8a763948c8675f88de231494757f8a763948c86251a1ce75f88df27f88dd276c4422764d2b0338d2917ac4423b245db17685e9356c02235650e30f78901011c0620114d170e9a1f501ec07a9634c7b0c68c79313ca420a9431f0c78d162864a4b3fe80d90ddc37629248df3138c1d002c1d200247471d188dd340cb4e2d08d0142fc0228a48bd1417c39e6af4f8f33b847939ace6a0d84f8b032804d042cc4210740df3a28109035c0d60374f876ca9b7a37c9b753dbc7f657c9ed93c8c3fe07784ed27ac9ea98045734a192aa15c92a531ecb7231e48df237a0553baceaa79841570758155391cc9a9944e1b18d8dc5046c7ae046492f1ed806e2c6885224b4e172a28e4d37bc53e68749071f087b66bf48ef0bc890654788ee54d490724188e254846c74e193b61b19339257d8862574dcb9099bc1327c59e8544ac30369169276c06a27648b72ab88b5276c12e1c38eae3a9a1223179bc22b08419272cd7a17b49c7245a0bd26ec91624493ad22bd5021e3c2f64a447230b880251b9c2f250346db0bc93f91b2e31652846c308d897e2c18bd202f8c111a3c2f21a341232818122)) (q (ReplayFast.packedGroup 6 0x3ce871917bc3f6137459f1b99621164c28686e8bd10a7ca420a7440b01b8b22216a15505bc04a05b43c316783c2102454b00987220bc962514fcb0227245372c085ed147d8f658642ff3b59d510b3c68a99586a10b1c0c6030a75e95042830bf99f1092c24a6a49aaa14d9a89092c24a6bd85626ba424b14b853e6c942131b886dd066cb320278c8d044d352007d16a4e1936e13c93b22a4a2ba164801e4db93b213ca2ba1648aa61ca8a2a0038d6243c89be1b0802a313401f19a8d2637e90a28218f56722400f45a800e1ca824a4ed936e08484f22888d5643c801e0a082c6314819a4ec898a4ed872a08484f22888d5643c811233190ba83482ce4e889ba271883e291988e2f0876690242cf43c8ec90a0d0f25d082822368cc64ec424b43c854a00742131b49339044c51e4ed401f4ce93a64db93b638787d24e8400f00393860a190f287f82564ed86c64ce82ca378801e31493a69ad90ca4e8401f87f872613c400f1d3803a4db93860a193b21ec829e0a4802e06893b22aa93a22a985924e1936e296828609287b208482ce1cd86fa4e789c6007802e57f84f2044896e003826283847b308c84f24d4a2ba164474f4e1a1fe4ed935237893b219a84f262c859208c82991cdc24a262872f048988d1cac4f245a872615b936e4ec829a08d9352164a2ba4e147270a18a224ed90ca4e8829a4ec821608d807e0238dda4d485928618d32838a0d2225939e40493ae8d288da982470b394a4151c1ccfe33b857907ec1fa6a680491bac67214c46e31b89ea60e69b351b8c3b641746df7869d920ea9a951aede0233f9e151aac34611e46976f89c360cd9c310d7c35e1a584621169bbd1a5d12e77e43630d89f79191de3a76783aa6ab462b0bc84f10e9c3a60ee9a81189c3be0d193ca3ef461f187862611484627b846276fd844e283461f7ba9c1e1129f95052c7c240d90423ed8e9e990814a2ce453319f98d5103c3de10344ff13f853266a855e66d453314c852e6694607663998214b9989160c66260c453b19d8539156c55a644866a634455b19d865a639453b19694f913fd9de66e853a66b44f34a984f24aa84fe156928d13fd2a603684f24aa927e4a2866e28d870600944f3160a1fe181928a4a0928613c84fe4a392a619d858218798be18d86263949f69189d2824a984fe4a398be13c8dde49f869219d80269a89f6a3e883fa38c996e7d69f62329a5fd187d2a64a292829608d4226f8592830948e394a30a8d446074a1927e13f928e4a286924a092a619d8c829608d427f789be3a544ff4a0858203686ee3958a9e4b8a32a13f45832b092a6160867e4a0458316082964a345831c2916915cc0061cb456f87f9169156c70a156867617d455b1c285f615682ea49c828638185728778591156c2ea49c828615690ca4a5455b49692820ba927249f82565d08d6a0a190d2380929a88e819a623929226585922a98b060a8452b29c9046290451f648933901dc73201d91b69c58fb1115c97e294809229c898a83d440f0f98dd10d8c36211289810bfc40e76b84560bf44e71398fca03644e703684e62d3834613493c1139c0da00185fd103d9f211282fd0c1c306110844a74c4307751845674942ff67c9bfe10f9bbd07ec1fa08182bf45b8049038c0e2191844a10f9bd10a5c00604c4273150804907ec55a0124007001827211e872a1c9800607e8e5609c829613384da03693c2432828e2998a723d2829a43d8ede26184e60af830616082fe51095850c1d0f63b78fc614a9bb20c1862a147840d0c1cd0e18e98fd0afd0ca0a3829a40a81de07aa44201f88ce17696c63f1830677382bd139d0ca0a3856e1608036139958a8f8866e67c45832998a7285a8b363b88516176456f432828a2998a720a6852a19b856e8f882fe85a8d9a26d8ee208e456f40a81de07a8ffe2339db204098dd14ac38267c956e413949285a8db28ad8d8d139c2fe91088290a5c4da036847a1f493c109cc72603682960368fca39581fa13384da00187261ca80da182911a09088e60d7852a15b81e614482ba139958224393ea559957a09c84a212d44e765784e515bd11a090835e14a8ffa07b452b10c81de07a8d6614490ea15e82ba25c889a12895c9139c2b61948cd614542ff00d92760bf83b210f89810bfc2fe11283620ee9a110bfc9820ee9a85090c2fe09044b37309cbe32b9cb90c1df22713844278841fb03683062aaa09a14a81fa39784e6868a2fe18186aa86790aa4298bbe41980da2618aaa432828e0a6911a0018bce3958a2e00d856e2368cae12c80e115bcaaa3039db2230a3a232e886e319a52a2c1452b0c181fa30380da397852a1f48e56868a2fe1818a9286790aa4298bbe41986ea3448cba54c8c6a522454b0b38c522bb452b2368006036830607e8e5e1ca8ede0a6902a1f48aaa21f864e74d869512cd0f62f993d620c90ad0d8c6ba706430707e80da39793c107ec0da397800611e843207e83064468ffa3f6435f7879c4a) (ReplayFast.packedGroup 6 0x13dc05604a87c27749f9d05dc48a13d800a73683426c7809a01d9c3204a80ae06c8b5a4849fee1f09f9e3a38eba05da0220ae8e327f644f7224845a122e01a0d09b1e70c800a73681b21229e960ee849e2d68b427fb84c6803448b80683426c79c320029cda02b83be2209f06808800613886e5116cf6675c808a02b83560ee9e960efa1390eec3426c7807670c800a73683ba11a89627c143bb3d98efe75c43430ee834201d81ea7ff83e202b88fa5a143bb06c800a7369c3204a807607a9ffe0ee9e960f0a01a12088627c143430029cda0ee9e96028807670c812a06c817a3b08ebe3c483420d98aca2daa00e2d08f923d6841a7c143c3028849e49043bb07a9ffe0f89c320029cda06c88820ee8e4a7c1a00e806a6ca251889a3a2892e7fb40b327a9fed01dc29a01d9b1e5ed83c2036845a7c180766c781ea7ff83920029cda02ba00e251a01a392910e9518b5a0d5921218d8d7a21e905602c43c301d9b1e07a9ffe0e49c3200283c2736445b01d9b1e07a9ffe0e49c320029cda11a83c33e48e8a80396e27fb407701da00e0e483ba7a583a27e58b420fb43bb2d080ae67a99ee145407770c805603383920029cda04a8b960ea910a7a588827c183ba01d8c9e7d7902e27f9fee1cc8b1a1f083c21d48fb2317a71613d84110f0d02e7fb87320029cda2209f063279f5e0c29c32015809a04a81b226383c275c8d0a95143c307d906901dce8a412908a7fba01e75c899201d81f60f09f5d0eec492120848a8069e969cd9fd903acdb6808400b80883ba03a9e0a70c81e67ff81de6c780ae116800680384e21f183b6796800a3c0445b0ee80ea78281de6c79c3201581e67ff9e127a5809e0e68db63669f9680787e691c91350eec3ba3fe84b903ac3ba70c81e67ff81de6c7888211a9e963ac809e2b5897a1aa805606c87ba03a8e923ed98c280383e60d143bb70c9f0604b847a0799ffe0779b1e02b99ea67b83ba1eb87ba1f19fee80380922d683ca0f9978a0d2a0227a5a01a3b48db662543bb70c9f0604b847a0779b1e01581e67ff80ae06c99ea67b83ba1169fee20688520f28b427a586aa0279e6603a445b07983ba11e83120248b5a40a829a3f788868828a2611683e684e46ab09b82627e59d720f7a5450eec47a06c83ba7fb93da27043bb70c9f0604b847a7ff88522e8a3d2803829a2ca83e6970a01d02bc4d627180ae13283862b483ba42786a90eec9c613580ae906a01a20089fa4d6a00e7fb9ffe32881b2736889a24b9c3102bc9fa02b9b1e2009fee7ff87ba27180ba73680c61358ca206c84da132a02233d8ce2803881a8069002226892e5b997ee64183b60ee84a21b049eb270a20a1f28c35200c9fa27a89c6135880273684ca3a2909e11e480302b9b1e7ff87c670c805627184d632881b202684ca3a29e0a11e83b62c790e603ba01a3a88b669c440af2718316135880232881b202b84ca0778e4a4d681ea0e19c32736a01a8039ffe2b4889a41e847a3a0892e7fb8afa84649c72009e962719b1e2839fee765a00e13584ca07781ea3a29cda7ff9e0a11e839e10ca022338a01a233889a1279681283de962719b1e26ea00e07781ea70c9cda5b89ffd271c9c60ea89eb26ea00d271c4d627189ea26ea00e1f19ffe27eccfe80849c7018805e27149eb02784d632881b203b8ea23f089ba803804652789c77fb902e78249bb33da02126de00e011897b1f69fed1e0c7ae1f087827fb480320084ca11e843225e480320084c9265ccce33b8e3d260c67634ca005239c022286443f78ca00a10f9f39183c0621daa3ae1f946079769615116cafa08c802a9334273239845a1189981099c976657847a1628e523978cf6137804a26085ee18b90c209c842e9ce826510bca5e29c8681099d79e15e824a1f184de11e8432657920a8a4842e2b5860e3fc888627c8606239964a5f18265183c4de15e8aaa592860e42188ae0bc800d260c04a11e8f0a45b49772368706162444f33d8589112c44a7d08462704444b112844e71f487b01f88790e9c3a66a889765bd9a8d25dc3b635c496327e8ea679849473cc817d180c06a372413f04f8601243c4ba036967e99782ea55942833f282811cdc73606843f30a683f20a9490739e842d240d92e44184621139c01230cd2a08348973dd9ce2187487b28a8c29215dbd60739aad0aace422968d622ed8d4a90582aa3368ce67aa8b5e11e9812326801a1df42ab3588e423798a7e296a4160c48bb62b78d4a12f8b563708e1a0aaa18e269a41a27a483f0bb802514cc53260b866e61547bf35b816d1a9c6a61ef9b3120ac6a608387bf80b87c280e46a71a99b2e1f1a0311a9c7ba1a947b3444816d1d9d50a587474f0ba9f451cdcaae72b472b10d8c9a8b347272938a52171472336e85c51b9e46279846e36b6845268b460f18381d60768dee68446df0bb82f650c43a76a883b20e9460f07581da690401f007860e13c46d37199c623299c69180c60210d46c712084c51b0c466))) (q (q (ReplayFast.packedGroup 6 0x1eb880a8038b1e2d9921d086c3f60d240af01d9e0a318800a7ff80ae6c780a608683da0be96720fd83c217b9d72803a6ca01c8b1e2d9977a3c18fc22ea87ae1ed81160219fed0f6c39278283c2803839e7a5851a99f84790f0c2fa00289ba13b43bb803822e7a5421b086a00e02b9b1e01d9f9603d804a0be8f21086c07602b9b1e7e580f67ff8cae05b40f70299e0a5b2855275c807e081804211e40af7ff807678280ce01780ae086822e03d9e967e594923e98b2e80783ba0cb96ca1548d3675c43bb0279e0a017966e3c0421b7ff8c62803a6ca2c7922d03dc0ae01d9e0a08b9e960e6800a26e8d5102bdffe01d80ae3fe9e0a01d822e7a5839a017800a7c180f209b9f960fe82d503cc4869078f1a3a78be202780f203988f6249821902bde0a7ff8076318800a803a6ca2c78b660ed87c62ea90423a782fa1378ffa7c18b7e7a583ce7e5826e03d40777369e0a70c847a01d80ae0ee9b1e0be8cfa00284ea13ba6320e49e969038eea3c343bb02b8cfa00283fe0be84ed0d2c00a04740af00280ae0e482fa0d0e0fa80840af02b9fee8038b667828b1e70c800a0d09b1e06d809a1f09f9e9a08ea23f082fa2ea8ca213a43438038b667829c3201a83420f482fa2c7800a13784ee5de8ca22e94343782a00e70c806a0029e969038f0e3bd977a0be8153405a02102be00e00280ae0549b1e1fc83f60474153782800a0ed81523a38e9241d8ef69039e5a7a583ce0b5c2fa137415370c9e0a0ed915638d9e0a0ed9c3206d809a01a80ee1eb800a04a864e0b59e9690381763c388923bd8eaa796826605486cd0b5de0a0ed9c3206d812a00283ce4b984a27f6a1b20998d0502bde0a8038b1e70c806a7e583b202b9b1e06d809a0d09d720d280ee1eb82d6193a01d0d2de0a7e583b270c806a3a48ef69a691aa34d96c90d0c3b201a855209a8fe29a642d78039f960ec91364de8f01031c7ae19340af7e59e0a00280861fca4e67a59d2a15491aa1939d7101dc31a7369c3204a8c620029ffe06f889a01d9b1e02ba00e9b2892e7fb80860319f960ec83c27a583d203acf6e4c040c7021800a67a99ee0fda4a63db93020e79e9635f87fa93840af01d9b1e7369c327ff81be04a83da0d29e9501ddcda7ff889a70c81be04a8c6201da00e0318b3e02b87ae26e8f6a7a5839a0f040c77369c327ff81be0029fee10791fa21487f64f140af7ff99ea67b8b3e02b83920e69e9626e851502bdcda2268c6200299ea67b83c27a583d64be851501dcb1e2d98cae0ed87c61d5400b0b59b1e0029cda031a00e70c8076782812a06c8d0603a80ae13882fb001a02103ac00a0b59b1e03a80c68039c3201d9e0a01a847a73681b20d09e960f39f9609b91563a48e9a3bd8eee9a696ca17282fa7f643430d0a02213380ae398434367a84ba0b59b1e01d847a67b81b20029cda70c812a031a00e0ee9fda1a081ee0d0a0210eec09a12582ba9788fad0d0c2d66c780ea031a00e0029cda70c812a02b81b238ca01a12781761318efa2249fee1eb886a25642d703a807611e800a7369c3204a81b207a9ffe0b583d212e9e960f084590b5c1ea7ff80ea01d847a0029cda70c812a02b81b20b59e960f0a01a0d083ba34f434306c800a7369c3204a80ea07a9ffe0b59e960f0a01a02b834232583bb80880ea0029cda02b800638c84e27f6849624343432e0902a23242d707a9ffe03a80c60029cda02b8e4a910a01a9b28b8e22688d25bc40eb031a00e01d9e0a0029cda02b83920ec83b60e79f966c79e9607a8e4a910a43e7ffa6ca8068b8e16a85b622688d27f682d60ae963d031c07678299ea67b83422b483ba6c780ea7a583d60e0838603184f60eb9f9636f85b913dc34203a9e960f5800a01d847a3358b0e70c9e0a736812a06c860103ac3ba6c783422c38ad670c8076782847a0e680ea3bd842a8ee40eb0029cda70c807678283ba6c7839a3a4915609b80e9122c7ba214a67a7e743bb01d9e0a0029cda70c812a06c81ea0f69ffe7a583ba806834b0d283c10eec00a73683da7a580a207a9ffe0d08b3e63a9fee2c39c3201d9e0a01a80ae06c835622483ba1259fda1cfa0210eec85204a97f605e8ec23eea0a50d0c07611e80ae67a99ee0e29e960d0839212e83fe0fe9b1e7e583ba116cf7280643bb0029cda6469c310d0d9ee67a80ae0e29e9601d9e0a0d0834b0e580eb03a9f950d0c3426c781ea7ff99ee67a80ae0e29e9601d847a0029cda70c812a06c83c28068b72842a0f240aa39d0d0c00a73699ee67a80ae0e29e9602880767829c3204a81b20e68342806849e9038f1a3a78ec645581720ae826e0b79fda7e5871e59f434301d9e0a67b99ea02b838a7a5839a70c800a736a10a1eba0227e78d9a36d8e9280791aa3bda5a905dc0a2127923901dc0ae67a99ee01d8b420f283ba7a54077122845a70c83426c780560029cda0268f6675c808a01d81b280381760ee9e960ef834a13d9fee1aa80ee1eb878240e886a96546ab04a9dd1) (ReplayFast.packedGroup 6 0x12f80d6047a09d033c00618d800603381fa0b095f907ec0ce0ba86d9033c02200181fa0a6902a5d39bf2851821631687d2033829662b989e62998a25328a229459012834976608f42970a582f253394d223881ea7e3429700182d5033c0060a580ce17e823e185a5ed08fc00660740cf00181fa40a974e0a69bf285180ce08587d20a182b662b989e62894ca28888e29459022403823e2758fd220982c90adc2f297b41fb001829a0858c5a5d38296826902a2a181fa997974207b89ee2808a0623682fa0ad94da0df83a652486ae2e58e6238c88d60c9833263186626224333284a3a2404901a83490662678d5e82a43270018612629430b00184e10adc4ca33e8cf20ad42fb07e829a4bd8592422846907ec2960a68c5a1f4819291381fa0be902e0d384ca07988c220699310bec3a652486ae3508d9a001916e6078a7660a41fb42286524f090fa98881f90b5c29617e861652842c30b894c90a5c0065ad82f250a42778bc822502bc0ae149a5f108ac00645a421b001a45507cc00666641e383c8479075d08a16241bb2359de505dcad61e24157000a016329a025054dc7e74881b66dd40db7fd846281640070018152036815619b8131055c15203681ba05d81565754177054817603692e204c867e05b8c1a52982ee4d387d25d39a6e139837e7af417705d94a6133a11d06ec1521ac8177036815719f8131054c15253e815200180da38894bd054c2e2036815205d815600192f604c888e3fd8fbe2d086320d4857213384d21bb87be484a0820bb9ef21539361055c0da57b8156583417705480da05d81ba05595ed06ec1520bb81761f4800603681ba388936106ec0064b880da5d384da133837e0a586661ef982a27f86863d4835a7af4177036983e58392e262487d20bb93965d397de13684ce09d96c20df83260d69d99054c4e605487d2583415313980da05481571998295054c7d257b413b34e9095045e3723dd835d03dc46281940eb112969d034df2a7cc40b320ea55d02bc83298540973389f65020cb1e0e7a1bd01ccb6a8488f1262a977901bce5204c40137639e9a7a39be22f6a721002dbe21149e4d000e0220018002806a022004800a1c59fd9002c002806800a1c49f9633884ea13b83920fe83f60f383de8039b1e7a59e0a2da809e017977a2c78ef27bb90761a78365004c012002800e15b8111019c06a5de40130199b1e0049cda000a01a01b81e20b083e211e406f70c81d67ff401306e9c31000c012000807200283be0b540137a5800200282d60008072020806e6c780127ff83e682889b5020c06e6c78012632407709a80f101bc00201c800a0be83e213740030049ffe70c81d601c800a01b9b1e0008eb67a5400301c806e6c78002002846a0f880967c1406f03380767a5807211a806e7c1407701d9c32004800201c8c62002846a0ef822e5db9f064b9a44e2e3848e04e9fda09580821bc8c724c340830049ffe828a00e0008072318800a67b930224b978202c407770c80127ff800201c8c620029cda04a889a06f81767a580766c7809a45d80ad01dc31202083c603a40130be8072004815211a40137c1801201d409712192e501bc0023b4812e70c401301c80126c7800a0f79f9609b84f2019c1ce70c401301c83e270c800a0be84de02080129499cd9004c12e01c817e06e8f2e852806d000c07200283920049cda01982fa1379c3211a812a7c1817e3cba14a0009ffe06e806f053815a01b884a8ed9fed000c17e3cba14a04a889a06f814e0009175019c072019809602bc46a7c1409701c801273680666c786e670c40670e4800a13790e20d18b42442401301c80666c780122d0822e7a583a20fb9f95004c0666c7807270c80560e4800a803910a0ea9e96220976e67f8c9e7c18ad27f69f5e7b5830a2f8812e951848e4cd84224709d7203480123ca40670e4807200280ae70c8072025839200282fa137846a7c1812e7ff808202981167a59df23cba14a019910e80387fe7fb806e2148155019d67275c8066140409770c839201c800a0be84de11a9f0604b809602bd76e0dda44d025c0720e4800a0be84de11a9f06029808204587f27fb880a80387ae7a5910e77c83ea59c8f2a8078c9275c407302b80720e480770be80f501cc0ae01d809601c82fa054c00a05440972db8b660ee407302b800a025a00e33e8d527e59c3201c9b1e00281ce09b84f1025c0da01d847a04d80726c780ae782800a67a99ee2c79e5a3bc8f0641d8fc22eb87ae1f0a0227fb921a21a80960a194d5025c13600291ea96280967a5a3fe6a7849a15d86f67f640f7002834101cc07601c9f9603d816e0be807632881f23c8a00d07ccca20be800a80884ea7828b1e01d80727e580f60be80ae00283323bc90763d184ee0f49e960c0822a7c19fda2b181f23d99d7107cc136029800a67a807e01081f20819f5e15f85068078d9e360873501cc2fa00283f601c8ca213b4073782807659c9d7201c800a0be85ee02b821a)) (q (ReplayFast.packedGroup 6 0xcc89c11a5cb6a6ca8ca2137869642d86b91a5c46a7c491ce70f401303684ca135801233f8cf2255858a0098e8a85c401313584ca06c80da32886723a280128059b2a7a8a00a78587c60cdcb1e017943d004c4d613286723a281b23288ce233b847a1c1979e657842e0048eb20a682a62b5808e3f7401300080122c4833614487c61a5805650f46b307181d26e343376ae9b226c58336695460f73587c273340db33a800233d8cfa8029b2a7a8809e1ac84ca1359c3e1628e8a18380d91acccf633ea00a076800d1aac5ee0baa4910adca660ad45731d381f10fac43a0b883e9058c39e1598161145c57213cc4f60bc9425139d7ce12644db13984da13c88a614546a312882e20f1469f35884991a6c69e1a6451f0bc851d177c2f6177469f0bc874e30885f51a6c51e30881f11a3db227fc87c280446876ae9e8a1f09e9119cc81a757802517dd40a0ba84d114cc53217d868d194c9560094637133866e12b463315897c918ac022290461b1f0802515dc2861bc88a28578c522628845149c106009411311d841d003c22a003857618a8111003c52687f862a003452718a8525185c796009433f306833d12dc316005802a02e82d908fda7208f86b612d46131869fb5181dd5e24086be1ed87c61b89b49001c0061d945fb00186dd14cc00614c45f700186e917bc00665c459f001859d0b3c0060b345df0018d85172c0061cb454b0018549147c006147400f001800d044c0060444123001812113ec00613e4597001859516dc0067c7458f0019e9d160c0064dd457300185f915bc0061a8456b0019005159c006474455f001a469156c0069194553001a3a5137c00613744ef00184ed13ac00613a454f001863514ec0065864527001936d146c006612451700196cd141c0065874503001950d13dc0065a644f300196d5139c0065b444e300196d9136c0065b744d30019505133c00654544c3001951912dc00660b44af00194e5128c00652a449b0018e61116c0061bf444b00186f910ec006521442300196210fbc00658143eb00195c50f6c00658a43c700195d90f0c00650043bb00187010e7c0061bd437797aa06d0d4caaa0d48a7a43243530cc8c4222143330d490ca299980a23687da10b83310d4d0ca30c8cee2778a6629c8a7e29790c617f434b28ba6cd0d1c3169508b02651434328099450ccc44676c432f31b84b61309801012c04a0cc82ea0bc832e1f494ad0cfc67a000433301282f20ba816e0cc82a62a994be192a346404996e49a94a50ccc2860cbe6ee04c404b001804a05b802217d832e57687d23169846613864a8d190128348332612833e0a682163018d26001828605b984661588aa616932228b8d62370a1b62f386350cfc026256a54e1d1433340a829a851821616380250cbc00610e42c33bc832d0adca4e0a942b320680250aac83209fe232009411f6c59b3218e8fed009c026007811e09f82aa0ad811d0aac11e0aa82f21e342ab0aa82b2008811e0bc8c5a1f4811e547952654b8a121988b79009c0260b0811d0c9c0063288e6204c42d730580010acc2d604740270c9800604780261568581009c11e0ac82ea0bc952e0ad9406009869a12b87d254742b30ac80220cc43270c9811d0acc11e32882f254982b205b4333001811e0bc82ea22b8c5a50142b3001811e0bc82ea22b82b654b940651187d223b948d0aac2ea047c2b200780060cc989a04782b2645833e4e787d264094460aa8e1e5f9433f001833d0ccc006047991287f825690b991663697e61a283320cf939d0ccc0061f4a4f2640a6b60aa42b3001991200182b258582860cc82a50cfc2ee54043330018aaa640990e2a99fe68d19012834990a61095010acc2b204743270bc952d0bec66217742d70bc94050b0c2f254c42b70bc94e90aac00664182f2548429721687c270b42676c4885a689424b75e856a80a40df03780d507ec2f214e40df158855e76040d77929e161599d3901bc00659e968a198967d007ce520078d620088b26370806e56c80d64128265035c00601b84ca15b406f0018e520078d620088b26374804a18d84be13580066b4867e01b401f0018e5201280d600784ca12f9ad215b867607e401f00180d6012867228b8a2a394801e45a84d607e824a25480de099d03e17f424b9539ff60bc82ea82d41fb00185fa18d9fa1007c006035804a19c8e529ac90ee07e824a7e882f6007424b00184de3948d620128dae0f782667e08e1226541fb001804a13585fa18d889617f411f0018605035c006035853201b40d70018022132811e2378a2e84d80d5047c0222c28a2e279824a33984be1c2a49a0478de641c81fa257424b00180222c28e5212f856e38641fb0018a2a0128dae353a62e2b484be01b976e0e99ad219a96bd035ce5207e8c3e0358dae3698cce0cf40d70088e5207e8c3e2ed84ca03541fb00184ca394804a00881fa0aa80d70018a2e394804a0088b2612f8dc638680d6047859a083824907ec00628b8dae) (ReplayFast.packedGroup 6 0x4f040e7018817602780121b281b6110805a31f809a08080e67b892523a480ee15f80f336d8131039c1b609b9e66455409f0159706018804605d805a0048c7e0c284ea0e481b2079867276c83d603983fa038836209b80f211086e20279efa1af819903cddaa03c9d8d027c32a11086e27be86be02788528ec4063011805a0189b8e052822e061414b0189b8e0168046052818719c81e613a414b05d80126ee9be20e6809e01580626e397066fe805a0118c7e0399c362db84860d98f1a3a7830a13a83fa06ca40270640e72cd90fd018c18605d805a70980126ee80560118c7e003806205282760e4809a2cc80261f09c2e2cd993e0fe9be2706826e0398e8e3a490763bda40e44d833a70d9c3a1488be62dc831e705414b0169c26015804605d814a1eb87c22279c2d052c00e015804609d8025018e08e00340570118176016801231f8002018814a19c857a1da87ba3e58ea209082621ac8512026805603b426308b830a13a9be20e481b202780ed090c0021da8f963a887ba11781d2090851208b830a76383922ce42432c88056122414b01680120008062011817631f814a090885a13a81b20798512026812a0c283920fe826a182424301184ea05d80126ee814a04c8db618283ae0168c7e06c81e6144809a09b80e63a48ef644d8d9a70e414b01680125e7817600080621f080268c0847a01184ea253901e09040570e48309011c01201189760154063709845e77f40570048046016844e19c40470168055004c05a0048046015ccf233a8671011c01201684ea011826219c404723683220048c0e01584663cd906205d86266f8809e0169c2601881b20799b8e0989c2e01187c20ea80ee3a390769038cb9015c01205d8626015814a098c3e63d3414b016867205286ce079860d052cb4e00984ea06c81e62539cce7359ca677b87e21319cb61219cdd015c17606d805a414814a02680560048b4e1898296009857e1a1848209882667e4826e0e880e63a3907690390fe804426302687c20eaa3f23c68e9e03982623fa9d6d0a5c17606d800e016905219c801209dc94e4f042670f78f4d052d13a004c0120c290520168176189800219c801204c814a09987c270b84ea0799cd604a81b20a580621a1809e0e483de7e4826b09b9e66039426705d86260169052000800a19c801204c814a1a1809e7099fea01583aa13a81b20799cce0c283de7e2826e0398e8e41da40e3dc9ff1052c14a7099e8a7fa84ea0ea809e015802606c81e62508efa09d9cce1259ff20259fcd052c02613a81b207989420529e763e58ea20999cd672983aa2ce426704a8cc9052c0626e39c2e6f8809a0eaa3ea09d849670d80967084013016905219c8ce633f800218981760cd86b67fda01670f9ea2809814a089400b4148626000800a05d82660ea805a09a80129bf826e647426b0da90d9099df021149c2d080c12a04b9cb505dc17675689d25df418705991c505dcfca689805a0009b2a05d867233f84ea68980021179a9206183926ca805a099817619c8cfe6c688826ae81b20799a5604a82026c8826a1259b0e38c834109ac0a2016a3f23c68ec605c817a0ae88920258d2d080cca6127911a5fd41876ca805a689800205d867233f830905dc45e6a48cf60f98309036db161569cd101dd11a11e405b01d805a1f6829a11ea29210940772a9805a0a987da299842e702405b188830609a80da2d293c243d8ede266898643f836e21b875a1dd8bea009805a19389a201d81761ae9d560fe86c276c82020619d361ec418706188cd1aec0761ae83de3b68341016c26a03693c21dd8b4a0c1805a01dc88e756405b09a80da4f0875a009877621d886e2d2899a43d83061b79d5601d805a0179d311b7c88e1ae41770098e8a05d86bb76c87c600d4623036800e4f0886e619434312681310c1c0da1ae426b0368b4a0d086221e1877a014808e21b887621988fe01dc02676c9d5a1f190f642b90fe00da6f605d80e264f83620e480761b886de09a83066e946e379384426f846df03c9bfa75181d23f98b2e7c38d9a04c407774c9daa01d9d8d0d0c3421b6c86e07646cf073800d1b0d992676844266f455b07181b670a43432d280da07688760d08a6e2988a7e435434303681da04c86c215683411b0c7620a3828a261a1ae5f183090d0d25a85641db93a8299036ccf233b833233a89e207680da88285fd076ccf233a8cee076a01670f99f68029b2a1f181d2009800e1f28a26135834220845f72078025147c51e17d46bf7be87ba7bf46bb2d288fd1a5c94a009461f389849915fdf021f09ef9011dc260119c2d076c1da009a0166ca87c680243378059b2a0ea9ea1076c7ae19c8ca207681b213284d63a2a0167859b2a0cd9ea10dac47a0f7861d036e5de0069095004c012036986600341db0039b2a076a009036c01203685f232888da33f8cf2339a0166ca9ea2000a0262da8b121a584be10086b60899e3640c9f1241d836a15f8f0a7da46b71eba172)))) (q (q (q (ReplayFast.packedGroup 6 0xedca6614a435f73e82b10a0c2820d743af32185190eadc8670f40b32aa80b10e8c7ae25a439b1eb87790dbc7ae1e1436b1eb877d009c822009436720580250d8c932009435b24f80250d3c7ee009433b1fc80250cdc75a009432b1d880250c8c94e009431f25080250c1c7de00942ff1f580250b4c75e00942cf1db80250b2c80e00942bf1ff80250aec7ea00942972018025040c1020094293289802509dc79e00942731e6802509bca2e009422b7688e7d01cc01211b801211d9a266b5812e6c680126a4822a6ae90921219df201c8f2908adb1a6a48b1e6899ad62f8812e04c801208a826e1068f2a848a3ba49d9962659872109bdb1a6a48b1e04b8012123849213b9b0e69581b2913860216a927508acc6200484ba08a407b848807908ae73e00391c6619996209b896625b822a06583425f39cfe172426f1f48229060c1826d8426b1918b760ed8a15099cc520b242632f38025092c2c60e141e34e381e1091dc529819cf5090c24268a81be696424307181d26e4421b7399c4206d9b31020c21a06d9cee7249caa73a80822fd421b6ef9be67119e5a020e30e020420316985a107ec04e02c8a420bf41d77ca87b61f19ad906ec5521674193199865e1a8418b0cc84323c9418381787c2815417381c9b761f0a059059c9f62f1413b06d86d103ac1ea0f884dd033dc5668c9c622068619032c0ca66c8dcd007c2ce03c400b04e801e87f82860a98aa60a6974e1f480ea06480ce88281e6077a52200284ba0df854e0d3881a009993208388c21458611002cffa14c8009033c7d200780ea05c8192059a1fe0a182a62a98a8612e80ce0608406153a67e2bd8c5674d816e27f823e06e818a4038f3e12984aa0d68c6e5a841bb075816d060c01e87f974e1f480ea05c84ba0df81de06482860a98aa62a1829a11e8c0e9478fc6153a62245b816e0608b9606e81d72449861060c54e0e984f105cd3c205c40eb0a1829a1f48ab603a93c2060824611e418303a830a5d08a0627b829a3d0971103ac29a03a8312022846a16440eb12e818203a41bb05b8cc241b8bbe062c64a2ae41839cf801e5d08a060608e3e28089ee0a6902a5d387d23668dd606281ee2049bf1062c1ea06e40eb03a8286007974228184ba87f89ee0a98aa62a1829a42f854e5a4936a37388da05b89fe2e5864a2ae901a4198cbe31b851a0bc94b1060c0ea00782860b482a62a9829a1f48e320d581828e6847a8a48c9903ac01e0a182d25d08a0240a88d638c80ea060c01e0a68312022859243b846903ac28600782d240a974228088d638c82a62a987d2322829a27b982611ea29210d401f00787d2126858e03a81aa06084ba06481660a1849a07582a62a984da077818a1ab822e1f3418b153804a597859a7e041831f4828603a858e0a98aa606092be11e418306082860a98aa6315843503ac58e060849a0a687d203a81fa1f482860a98aa6075858e064829a5d38312022818a08099fe5c78322059849a112812218b8dc2136934628b81e664ca16242c42031f4829a0a1849a16381820c480ea0a98aa694c808a2ec818a2948ab611281fa37181220f285e507ec4ba97040eb4f0890603a41d7007834212681fa01241ab4f08589037c2f608640d703580de092410700981062be419b007800d061df82012414b15c866e19e814a05ec2e20fb414b15c867a18d401f13584ca0078cee33d8cfe061817a3e390ce052417b05e84ca1358f7505ec01e3388cfe132843233b8cf6061817a07788ce969813a06684ca0078cee33d8cfe061817a077851215ea5a6338813a15c869a19e8972226800505ed79e15e801220680261f187b605e4187061801e1328cee0cc813a066c69a00041870078cee13284d63a2847a0618ad610a41873a2995e11e82721a08fde006842505dc38216a85be0af41171a982b1007c13a13284d6007845a03c81163338cea33c8282340817505eda2e1189b4905dce8a437882a0ac40f303c84fa165414b2068606009413b13284d60a6908a04e814a13281733fe847904ec4ca1358f4e04e414b05284d60a684ca05c8cfe07541730a4829a0a19692878414b33c81ee33c8cea13581de826974e1f4829a5d08aa66fc89ee280942d04eccf233b84ca04e81de0a482860a6807e878413b07b970617f40f32a5850a16540ef28e8025039c66219696a9027e6ee23c8c85026ca1a2a28d4634840632a28499016c3122aa92f6313405740a887d011ca2a39b8b05004c176004806202780e672381b600381ee00480ee018817602780e672381b676a812a0268056011830a0e4805a0fe83d60d89d8e09b84824558e8e41d8eba06aa40e05e8b6278388924e3405b011830a0e4801203b806205d809e0399c8e06d800e76a812a026805a77f805600d86c61f09d8e0099f9e0f3894e2508e8e0d8907e3ae826e79481720ba843903bc0ee01540e701580e603bc04604e93c1039c062110801205d80e60ed83ae74b80f27b840e70158046039884a) (ReplayFast.packedGroup 6 0x21ba1de29e80c223540e301181d60d6802e10c846e25f833a04c8aae21b834e0bf82ba009918602e8402885a1de0a3820e0a2819e0388e6e346820233440bb02e83162be41d700b886e33c8441058c4e6811a04e329a049030cb4a5f6408b0e4802e10c80c2011834e0bf833a0ae802633f839202240c30e4802e011834e0ce802609a8cfe10c408b1f389ce0589a063a1997900bc0460c8842a0d382fe0ae829a0238dd602283ca075905a0a6837e0e0802e0308b8a08ea1e22999d61075c7260a98a72299816316ea541022c0460d3833a00983ca022813f04c813b09a810705e80e712a81d613d408b00980460ce834e0f2829a02383220bf82ba03983a6656808a2d2a4ea3f7806e7dc802215382022c085ae178408b011833a009834e039995a0e981e60a6808e002842a0bf82ba11e849a358808a2948aa64ea40e70f2800a1aa408b0c69f723e2872a16b839d01bc97e5929265016c45a03c8089011c0260a6808e041847a0169f7210d8ad6011405b21a8aa60da404700980460a6808e041847a101831a031a73e066845207a83ca002821e3f7836e0fb90ca5bb8eca7dc897e268827a299801e10d813e2b986d60398156083813a2109f8201b805a81340e7007817a11484e60b1816217c80e6424821b15c820b19a86621a840e717b80e61c68f9e3ea8f822ef865628c8d11075c6625aa41072d284c9022de267149cf68119d666d04047022804633c81d6009810611e41d70118cf2022802611e81d62a98209022c04621a8ce612f8cfe022420f29f828615a408b24d82a629f828610e8089011c3a2112886e21a87d201140a7667997a06d99a1011c02611e80a601180f211680260a680c61268342215a0521588049029c08606c80a65bba60d011c02611e831a2ab829a023820a0db9f722be96ee011a60d082cad607fdf7210d41d708782ae0e641cb71d9d1a06d9b69051dc4a73b81b66ce413b0c68c9a39184360e78ad630741070da839a006850d024c2420a6405b31a9879013c4ae2be402711d902e0f281060c480922d68fde016a20a07f821e0a4902e115945a11a83e60ef820a0098146185804e09699b230481d5009c4520c48442072802609c820e09d8a4208a8139082c20a82681a5082c1fe0a48aae1858c52009966222c8afa9cf8c0a03241ff00b82320a741d70e7856e0704107016a20a2d68092087902e0c48105016c05a0a640cb2f08e6d016c05a2d6809240b845626989b226881d621b802e8788a669cf87d20c483e211a83de0f983be032966239ba6362f041d7024805a00ba1e211d9809071cbc20ed413b04e81c5061c19a114411f50e82de55f408b0698245018db0e1f09fcd010c0620c6811e3b9825209581fe280a65e010a1668fba67e2be820a0228302315818633f84e5045de167fd9f4a3f5406305e81d60478ee60958a0227b800a008820a8338bb2023808a01f8f8e11e843201885f604587d211240630088b360188be62dc8c2e2398d9a3d840632cd8bba01884e5075cee6095820a05e80e237a41d33e385fd047cee609481fe0a1800a99781a2006a1e1038c1d205e40db04780da086863e6014037038803632b9db1045c2b2045867218f863a0759ed10c0c14212942c313582b1074df7618f863a7b741cb24a8451011c02225f8d6201140d30348671071dd0a7408ca674141bf33788be0e8405f07288da114805e06f891a0719b9e10c842e0f883920ff9c9e7458cb22c79d1e17a846e12c41c7114805e06f8caa32b81c67489d120ff8495071c45232b88da01781be24684320e4845210b83d20f8846e0ff84b27259b961389cb1017c45223686b207481c679b843210b8caa32b83926e69b9611b84760fe83d66019b7e6e29b8201785460c082c106fc45213684de32a8cae13a81be68e9a3610c842e11b84760fe83d60e484ba6849a222af9a1513ac45232b8caa2469a0e6999a6210c842e11b84760f5839212e9a4a69384e312189d9137da3e06f9a69136da2606f9a5512eda1a06f9a510ebc17a0368fee65a86422a081426b7416b27f83ae31b816a79b9a69090c08e0fc421b0908219091c01e15a8245034c2b2045892612e80d109cc27200944d72498181132c86e08744c72dc86d512ec63e05e44af09d9046009448b04f848912ac65a19a84e1129e3ee231411b4118119122c2068784367185831e0d942f335a8e6e096417b12282f212282ee05e444f20c844d125ccf610c448b12284ad05ec00a05e44931f085f5123c532004448b80084830bd8009119c97e011445f09b8616009445320f800a152444f18588c906cc1b262e444b06c99290e8c1b20e8410f06c810d110c1b225941a306c81a110ec1b2526443306c84ed10bc1b213a41a706c81a507bc1b2137400f07b800d0c8c322003431f0c7800d10ac6520034103040800d109c95200343ef24e800d079c1e600341eb07a800d0f2c4ba00340ff03f800d063c18e00341df077800d002c00a00342fb1a482f9)) (q (ReplayFast.packedGroup 6 0x6e406300d802a9bf8c4630e8ace02783ca07a81e6432828e2aaa54a303829a085817a9cf800a007842611483ee0c888da2ba98ce01880be2be80ba1a3857206e8dde42089fe4928c6e2e796a1018c17a3188b8632e906265b8062035868a025807609a80e5035cb8605e853e15c823637781ba2a680ba37f406305e856e0e7806208480e502fc7aa3938b920de839d02ec21a05e407785c8e32018c0627f5401f01d801e027c03600a804711da6fd007c00a00d807600a8b9610984520fb832207a83ca432a73e9bf8a722998b3611b838a13186d60078aea0118db63669d3627f86a202794925084047083804501dc0ba00d84260c283e601d40bb00d81ea00484260c888722cd90f623f86d60f9925a17f855e435828605240a70098111022c3564028b7231e938e02e841d021ca5229a887d00dcaaa48380365f080be022819a11480860f288fe2479db1021c19a0c28aaa0a6902a029887d00dd02a00d8aaa021887d032ca9279085ed021c29a12380a500dc08606684522aa9026432829a40a828e21fa54a00d80a502fcaaa2d28055022caaa02282d2015408b2aa808a48340bb0098479022caaa01588660cd832a021819a0028aaa9cf90ca0a680a60078a72299828a261830a07e826e1498276003995639b85660a040870668aaa02190ca40a980a21f8be62d2832a09b808a003844e0408af23ff408b29c819a76880ba18a40870668aaa0218832883887e2f98b4a42b83ca432808a0a640870668aaa2bc835640280862dc93d62fe8a19021c0ca035819a2bc83563258e2e0219da200290ca0a6800e0a3980a02381ae02f80b62f982220db408702190ca0a6836e26883b5035c0ca06683562bc80d6432829a3ff980a03f8be602240d7032819a0d5845221281320359b628179c6e2e68b9e03890fe03d40e3009815a2c59e31035c19a2478451032caaa01540c31e9818e23240a700a92562d280a243283ca02280a502ec03203240a70cd8aaa090408b2998a72023836e268802229080ca0038bc204640832aaa5f25e0883227c80be1e8819e28681360a380b23478de6022817a03c8081028caaa30e8835024d04606c408b2a08e2a11640837db9fd21909f1501bc3b60a940532b38e15011dc528139b427ab9e267719f2500ec6620b5402f2c785e900ac08a00b85fa00980460ce82fe0d3802e01b802a0cd8aa625f847a12f844200e840202ea1de2ab8a7a29f8fce235403b011802a01b84be0d38aa618ba09a114802611e8aa69cf96ea0e7856e058402b011802a00e8362030403b00a805200b844221a809100ac03a00a802601b8ad607f847900ac0460b4802e110802601b843211e80a600a834e0bf833a0ae8a5603588d6484808202881c1020c02600a802e011834e0bf833a0ae8081035cad699f40a7035829a009806e11e80a600a8c022ff801e00b80460ce8dd60d881a607040d7009806e2d4847a10d801a0a390ca84640a7029802a2d4805200b802610c85662ac80460d382fe0ce82ba0e7925a16b8a0a1748401029cb52014802e10c802a011834e0ae83ba1268c75028c56e416862e10c40832ab85660e78e3262180a622d85ae7b1403b00a808a00b84be177402b01b808a011834e0ce802600a80522d4803a0208ca233fa01681ea0726da8c26339a075020ccfe78e403b011802a0148b522b5806e022802e0ce802600ea67e111403b0a18ad232884be3398cfe00e8152020838605d84b5020c0826fb9c826e8849e1ce4083365a3c27b04053011835a1a58ca201b808a00b834e0ce80268468016006805233984be33f81a2072803a5de8f063f0949e0208b1e2ea8b6681f40832c48baa0898b620e19ec100ac02e00a87d2110402b011836200a80c100edca26ab81b66f5402b0a180462b882ce00a89f6262826500ac02a01182ce2d48b0e2b88ada0ce81320a1806e022802e0d382fe0ae802602080a2484825e035803a3349f8221580e20bd85c1038cf8607383a9035cc1238e82d9028c02601182ba0ce82fe0d3802e00a8b520b380822b8828620b824d020cae22b68c520658c1210c808201280d63f19f81020c0a210085d61738081028c5a616c80830109af100ac0460d8806e022802e0d382fe0ce82ba00980c22b68ae22d482ce07580e2059802a1a78c1100acada2b4802a00e8126065882e0e38cd21cf804227f823e05180826cf9aee68a9a9669d9a5a6c39abe39d8df20c381f601a80a23bc91e639941672b8898a29a8c52059873e23541d72ad8d6a0958a0a3e68a5215d8499038cab603881da4da8d920758a09076c98a986823a13f41d70a193260a840e32ad8a521268d623048a0a00e93263348541030d64a0a6406f011886e075806e07682860d68aae21b8b4a25f8aa63df406f038886e2d2806e0308046075835a2ab802e0d3833a0ae80260a6a4ea26a80ba7dc819e10c8e6e3648401038c046075835a21b8b4a0bf80e1030c0c21b640e33128be69a340c303881d601182fe) (ReplayFast.packedGroup 6 0x78c915e14b848a7df40278199c6e7ce847a2f78026970a0560dd840901ac1ea8029c6e038846e11d81de7ce9e32743812e01a814e3ab8ea68488c5e18c817e81ba06a2d180a5027cb4a02780a609f408b04d802a18580ed007c08a0074143050801d032c0ca007403b00e801d005c016087414b005815a007414700780160544137007801605241270b0801d046c016147410b005810a00741130c9801d03fc32e00740f7055801d03cc2fa00740eb03c801d038c016038801d039cd5e00740df790801d036c01658d40d7007801603740d335d801d033c8aa00740bf00580be00740c79b2801d02ec01e00580b902ac01e00580a9027c09e00740b782e801d02cd26a00740af872801d029c01e005a3f9028c016375409b305801d025c01623a801d024c01614e4087242801d020c9120074077246801d01cc92a007405f00584d1016c016578405701d801d010ccc2007403f005801e038833d00dc11a007c1860bb801d00cc9f265e9a021249a05007c16e061801e88582f6005818613484ce140891600bcf66161401f061801e0b983c1007c2f6061401b00591dd004c67e004401702180e6007811a0058392007801a016805e00b87d200f402f021803200d884a1e49c6e81780a611b9e3200b9f3900fcaaa00d805600f832a0cd8aaa0fc403f00d8086028801600c829a031808e40aa73e4958146311839e0d2862e356401b00d80860288aaa0e480160078aae97c82aa5e0a20e1f489261e98c46067803e020801e249808600c8036212879271ba05e029846e2e69e3217a9f39005c08600d801e035801600680760228e2e029811a39283f602180360078aaa0a6807e01096ee40a90ca7dc847a21f8a721768c460d280928ad830601c401b00d801a00ca05e71b8086007884a029811a78c839201a8b1e01985ea3c09f3a852874a057401b24a801d005c01a0058299006c08600c8036007802606682c202280d1005c03200d801609b845e09c8171005c016007803600680961f48f2620c81a5025c036025401b007892603580360068097023836e2d29d7603a401b2aa8019005c01e24980d6021803625f8aa21dc8a2a008809635180c64f6887e0068c3a2f2883a20c81a60058bc22e08c11025c01e249802228a877225f80d6021803200d801e0288bc2370816602280b205e846632680d9006c03200d801e605887e0d780ce29e81b60eb40170058019022ce3201d4087007813607b803604480860f880360448161021c01e04d80f600c80360ac8606026892206040530b982ee0f040470bb84cd00cc03200d93d900cc09600c801e0fe811900cc0fe00d801e011814204980a200c83fe02280ae0af80861079ab62cd807e014810d02bc3fe10e801d022c01e10e82c900cc036007986603f801e04681260118aaa03f817a00d801e0988926022a20e11b803297c80ae38c80d900ccaaa00d81268838b3620c887e03f801e028804605087d24328a720a3819e005803202d87a62f09d89022c05a00d812603f826202281a200789260628169049c01e07b83fe123404703f801e24a81a203f80360079fbe0629e320499d0e06580460e48119011c0362129c6e01a80468f6412700d81a278c884a08b9eb60e581aa0289c6e01aa3da3c0a14a1c3815e7ce812610d41ab3fe843d050cab201d40ff00d8096068847a0509255039c03603f80e5068c03600783e607b80a5066c0360098472107419704d801d062c036062a00a7e38d9a155418b00d818a7ef9de21588d9a7ee418b00d85461558d9a78c417709d85f505ccca2078408b3288089059cca218741630748451056cca21124153328a431052cca2110414732884e5017cca20174137328842d046cca210c41130628451042cca206a40ff0d4845103dc33211440af32880ad03ccca20e240eb3288355039c10a11440e332893c1037cca216040d73289da102fcca287140bb328a53502acca2936409f3288999026ccee114409733a845101dcca212640732ac926d014c0322f09045006c01a068404704aa23500dc03600a804600d807211e8c3a311829a008805243280760a5807e071407700780520d887d2069817a471820a037407300d802a11ba6fd016c01e1f481a5014c01e01680362aa802a01483a220c888a30e8c462ab829a01f81b200c87a602a8bc242383f1016c05a04c87d2007817a037806319a8049016c0364328a722aa9f729cf87d200a801e01483a220c888a2ab805a06f88ba13984760e78432067837218b82f236c8401016c01e47187d202e405300d802a310a6fd00dc01e10b8cf233f858a007842e0cc869633e8cfe33c80ea00481721189c7669187c2717401f007803607a848d007c036002801e10981e607a809e00880521268059014c09e0f2803607a90ca0a3802a9bfa54a30e8c46303829a085817a002801e0fb84260c880624f58bca014839e02e868e15c8072377857e01d859a46e92761a185ee0ba848655940773d8809a349a1ee))) (q (ReplayFast.packedGroup 5 0x1683ca17b4007004800a05e83922a380820098d6207c809a377800e0138022037804a8e883ea06e902a03f8afa001831e03040270098035016c17a03880d60648001013c01202680ca09b404b004809a0208a8e404901a65b906637d80e697f403b35880a900dc5b613040273818056009817a0188111009c026133403341980b5009c0260bb8009009c02615c80120b880ce141402738182e200483da01580820bb802600c810a0f14033004826e0c7836602780ad004c0320bd801200cc00a046402f3738dc63588055004c2ee017400f00482f60038012002802e17c801200389fe03c817900bc2ea016401b1988179003c04a0048676364801a00c803e469802a003854e0f283f6619400f00c804a364801a26f91a6023801200f802a36e8aa6050802218b803601b897e2be8e6e003401b0128dba012801200f801a00b8db6050925a05281360228616282829a01f932500bc04a004803e0068db636e829a496821600281420f285c605e803e0f288da19d802e01a847600e811900bc586047401b004801a0028676012814200c8db636e805600b804e26081b9013c086046402f00f829a8a4925a03685f203d83ca4c9823a0d1854e08189ca05e868a38c8dde1c6909a031401b0bd8011005c09a217401300c804a36d8dba3648012006814200880720bb805e02680ee00b897e46989be08d802a005804d00bc01200682ee017802e140401b0bb84a1004c00a1a8800a00480920b8805d004c01a002804a3648dba36d8142008803200b801210882e2140401325f91a62be810212b801200a402f020802d03bc0e203b401b002810a046401700680162d68105042c0860268a1e6088179041c002818856278a40f7023807e0ac40ef19f8001012c04a04c866a05e40a3040817501ac1ea42440330a68daa3688dae02882b601a898a25fa72e00c406b36b8da2362806a0288daa042814e3688daa36b8d8a01a810a03b8b4602880f604a85c604f40f7043812503bcdae3688d8a01a80a236a80ee02980f600d85c604a826a041a17204540f736880a236a814d03bc0a236a8da20538da236a80ee02580f636b8d8a01a80a200d85c604e812b00281ea2138119043c07e411810d03bcc5626b8da22b98af636b8d8a0288daa03b812a053c3ca0fd8127022812504ac02208d854e63382a67dc820e14d40ef0f38249022c14a022406b103a5c1009c1ea01aa066035a0668029c6e0f281de0a69d0e01f812a009846a) (ReplayFast.packedGroup 4 0x220028572001801200f809a006800200a801e2e580be2f58bf2009800e00ca00a03480427bf9f8e366847610590621559e023ca807a0054027004809a006800200780be2fc8b36029802a02099e267980ea55d401f001801200a809a006800202e803e00b8032802846e00986728a39efe55d9e8e007847e7f440270048006006802a00c9ffa026800200f84767808b1e11b9efe70a812e802805600b80261d08b4a00580a600e8fa255d868a1c683b218085de0f4986500cc082004402f00480820018012003802a026801a000803e7e39ffa11b84767bf9c2a780812e0ec80662c78ef21808c5e104841a02c8be200c90a500ac022004800600a8b9623680d205e402b0118006004809a006800200d809600f800e2bf802a09b802e0288afa3154047004829a085809a006800200d80962fb8afe02988da009814628f80462be81b9011c18e942403700488da026801a00080262d18b36003802e09b8a2a06e8f6628f401b0068005009c48200140230bd80070018026008800e0bb812200da2161404037004817a377800601da3a2404804a03e826d009c05200140230118007001800a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3226:=zu 62 0 [60,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3405:=zb 8 2 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3610:=zb 30 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3718:=zb 42 1 (by decide)
  intro h16 h48 h64 h70 h76 h78 h87 h88 h90 h93 h94 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27937 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 42 4 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1039,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z1039,Z1039⟩,⟨Z1880,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1880,Z1880⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z174,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),Z174,Z174⟩,⟨Z1276,(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),Z1276,Z1276⟩,⟨Z2059,(zp true [31,35,37] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2887,(zp false [6,39,51] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1419,(zp true [14,26,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3183,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,19,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1623 u87 87),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,27,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3495,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 51 4 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1101,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u126 126),Z1101,Z1101⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2776,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),Z2776,Z2776⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1317,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),Z1317,Z1317⟩,⟨Z2082,(zp true [38,41,55] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R Z2972 u60 60),(zp false [9,20,27] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [31,55] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1471,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1471,Z1471⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3260,(zp false [17,53,57] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R Z930 u90 90),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1731,(zp true [21,26,31] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3540,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 57 3 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.2⟩,⟨Z1160,(R (R (R (zp true [11,22,28] [] 0 0 (by decide)) u76 76) u87 87) u93 93),Z1160,Z1160⟩,⟨(R Z1992 u70 70),(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2818,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),Z2818,Z2818⟩⟩,⟨⟨Z328,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),Z328,Z328⟩,⟨Z1365,(zp true [14,19,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z3079 124),(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u76 76) u90 90),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R Z1540 u14 14),(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2328 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z984 u87 87),(zp true [7,26,62] [] 0 0 (by decide)),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1780,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1780,Z1780⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3589,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u88 Z1241 88),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2038,(zp true [26,41,55] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R (R Z2866 u24 24) u64 64),(zp false [6,20,54] [] 0 0 (by decide)),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [22,28] [32] 0 0 (by decide)) u87 87) u93 93),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1398,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1398,Z1398⟩,⟨Z2206,(zp false [17,51] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨(R u124 Z3099 124),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z764,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z764,Z764⟩,⟨Z1586,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1586,Z1586⟩,⟨bk49.1.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3385,(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z1017,(zp true [7,35,55] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1853,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1853,Z1853⟩,⟨(R u124 Z2668 124),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3641,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 47 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z1063,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z1063,Z1063⟩,⟨Z1884,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),Z1884,Z1884⟩,⟨Z2736,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),Z2736,Z2736⟩⟩,⟨⟨(R Z189 u76 76),(R (R (zp true [11,22] [32] 0 1 (by decide)) u76 76) u87 87),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1304 u90 90),(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u48 Z2063 48),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨bk113.2.2.2.2.1.1,(zp false [6,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z455,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),Z455,Z455⟩,⟨Z1427,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1427,Z1427⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u16 Z1631 16),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3501,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,(zb 53 4 (by decide)),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z35⟩,⟨Z1105,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z1105,Z1105⟩,⟨Z1956,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z1956,Z1956⟩,⟨Z2783,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R Z269 u14 14),(zp true [14,21] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1321,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1321,Z1321⟩,⟨Z2091,(zp true [41,55,62] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z2999,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [31,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1489,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1489,Z1489⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z3295 124),(zp false [18,20,33] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1755,(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),Z1755,Z1755⟩,⟨bk113.2.1.1.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3564,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1164,(R (R (zp true [11,22,41] [] 0 0 (by decide)) u76 76) u87 87),Z1164,Z1164⟩,⟨Z1996,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1996,Z1996⟩,⟨(R Z2836 u87 87),(zp false [6,17,30] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z335,(zp true [21,26] [16] 1 0 (by decide)),Z335,Z335⟩,⟨Z1383,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1383,Z1383⟩,⟨Z2175,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),Z2175,Z2175⟩,⟨(R u124 Z3085 124),(zp false [17,18,30] [] 0 0 (by decide)),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,35] [] 0 0 (by decide)) u76 76),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1574,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1574,Z1574⟩,⟨(R u48 bk45.2.2.1.1.2.2 48),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u48 bk45.2.2.1.1.2.2 48),(R u48 bk45.2.2.1.1.2.2 48)⟩,⟨Z3352,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z989,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z989,Z989⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,38,55] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2626,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩,⟨Z3601,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z147,(R (zp true [7,11] [16] 1 0 (by decide)) u76 76),Z147,Z147⟩,⟨(R u88 Z1245 88),(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2047,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z2047,Z2047⟩,⟨Z2871,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2871,Z2871⟩⟩,⟨⟨Z366,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),Z366,Z366⟩,⟨Z1403,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1403,Z1403⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u124 Z3103 124),(zp false [17,24,57] [] 0 0 (by decide)),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [7,14,41] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1590,(zp true [19,31,41] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.1.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3412,(zp false [20,24,51] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R u88 Z1021 88),(zp true [7,37,62] [] 0 0 (by decide)),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1863,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),Z1863,Z1863⟩,⟨Z2677,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2677,Z2677⟩,⟨Z3680,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 10 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.1.1.1⟩,⟨Z1068,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u87 87),Z1068,Z1068⟩,⟨Z1888,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1888,Z1888⟩,⟨Z2754,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R Z193 u76 76),(R (R (zp true [11,28] [32] 0 1 (by decide)) u76 76) u93 93),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1309,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1309,Z1309⟩,⟨(R u48 Z2067 48),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2942,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z475,(zp true [31,35] [16] 1 0 (by decide)),Z475,Z475⟩,⟨(R Z1437 u60 60),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u48 bk43.2.1.2.2.1.2 48),(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),(R u48 bk43.2.1.2.2.1.2 48),(R u48 bk43.2.1.2.2.1.2 48)⟩,⟨(R Z3237 u47 47),(zp false [17,30,54] [] 0 0 (by decide)),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z883,(zp true [7,21,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1658,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1658,Z1658⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3517,(zp false [20,30,54] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 55 1 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1115,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),Z1115,Z1115⟩,⟨Z1970,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),Z1970,Z1970⟩,⟨Z2787,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨(R Z273 u14 14),(zp true [14,31] [16] 1 0 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1325,(zp true [14,19,21] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2098,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2098,Z2098⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [9,27,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R u16 Z576 16),(zp true [37,38] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1523,(zp true [19,21,38] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,6,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R (R Z3314 u112 112) u126 126),(zp false [18,24,30] [] 0 0 (by decide)),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z958,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z958,Z958⟩,⟨Z1770,(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),Z1770,Z1770⟩,⟨Z2575,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2575,Z2575⟩,⟨Z3572,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 61 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1168,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90),Z1168,Z1168⟩,⟨(R Z2018 u47 47),(zp true [26,31,38] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2840,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z349 u87 87),(zp true [21,37] [32] 0 1 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1389,(zp true [14,21,35] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2196,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),Z2196,Z2196⟩,⟨(R u124 Z3091 124),(zp false [17,20,24] [] 0 0 (by decide)),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1578,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1578,Z1578⟩,⟨bk109.2.1.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3359,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z997,(zp true [7,31,37] [] 0 0 (by decide)),Z997,Z997⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u90 90) u93 93),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2649 u60 60),(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3615,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),Z161,Z161⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u48 Z2051 48),(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R u88 Z2875 88),(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z386,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z386,Z386⟩,⟨Z1409,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1409,Z1409⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,27,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(zp true [7,19,21] [] 0 0 (by decide)),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1594,(zp true [19,35,37] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3432,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u88 Z1027 88),(zp true [7,55,62] [] 0 0 (by decide)),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1869,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z1869,Z1869⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3686,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 51 0 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R Z1093 u93 93),(R (zp true [11,19,31] [] 0 0 (by decide)) u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u90 90) u93 93),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2763,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),Z2763,Z2763⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1313,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1313,Z1313⟩,⟨Z2076,(zp true [35,38,55] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2965,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u78 Z492 78),(zp true [31,38] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u124 Z1457 124),(zp true [14,37,41] [] 0 0 (by decide)),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3246,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z3246,Z3246⟩⟩,⟨⟨Z905,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z905,Z905⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3525,(zp false [20,39,51] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 56 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.2⟩,⟨Z1128,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u76 76) u126 126),Z1128,Z1128⟩,⟨Z1983,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z1983,Z1983⟩,⟨Z2807,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z2807,Z2807⟩⟩,⟨⟨Z321,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z321,Z321⟩,⟨Z1330,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1330,Z1330⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z584 16),(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1530,(zp true [19,21,62] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3321,(zp false [18,27,39] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z970,(zp true [7,26,37] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1774,(zp true [21,31,37] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3581,(zp false [24,30,53] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1174,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u76 76) u90 90),Z1174,Z1174⟩,⟨Z2026,(zp true [26,35,55] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2852,(zp false [6,18,51] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z353,(R (R (zp true [22,25] [16] 1 0 (by decide)) u87 87) u90 90),Z353,Z353⟩,⟨Z1393,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1393,Z1393⟩,⟨Z2201,(zp false [17,18] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R u124 Z3095 124),(zp false [17,20,39] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z724,(zp true [7,14,21] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1582,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,18,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3378,(zp false [18,39,51] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z1004,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z1004,Z1004⟩,⟨Z1840,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z1840,Z1840⟩,⟨(R u124 Z2659 124),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3632,(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z165,(zp true [7,31] [16] 1 0 (by decide)),Z165,Z165⟩,⟨Z1255,(R (R (zp true [11,28,41] [] 0 0 (by decide)) u76 76) u93 93),Z1255,Z1255⟩,⟨Z2055,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u93 93) u126 126),Z2055,Z2055⟩,⟨(R u88 Z2882 88),(zp false [6,30,54] [] 0 0 (by decide)),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z406,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z406,Z406⟩,⟨Z1413,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1413,Z1413⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3176,(zp false [17,27,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1617,(zp true [19,38,55] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3488,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1031,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u76 76) u87 87),Z1031,Z1031⟩,⟨Z1876,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z1876,Z1876⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3710,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 44 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1042,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1881,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),Z1881,Z1881⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z177,(R (zp true [11,19] [32] 0 1 (by decide)) u76 76),Z177,Z177⟩,⟨Z1278,(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),Z1278,Z1278⟩,⟨(R u48 Z2060 48),(zp true [31,35,38] [] 0 0 (by decide)),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2893,(zp false [6,39,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1421,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1421,Z1421⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3211,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,19,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3496,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 5 (by decide)),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.2⟩,⟨Z1102,(R (zp true [11,19,62] [] 0 0 (by decide)) u76 76),Z1102,Z1102⟩,⟨Z1939,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1939,Z1939⟩,⟨Z2779,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z244 u70 70),(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1318,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1318,Z1318⟩,⟨Z2085,(zp true [38,41,62] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨(R u124 Z2975 124),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1477,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1477,Z1477⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3261,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z931 u90 90),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1742,(zp true [21,26,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3553,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 2 (by decide)),(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.1.1⟩,⟨Z1161,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u76 76) u87 87),Z1161,Z1161⟩,⟨(R Z1993 u70 70),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2821,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),Z2821,Z2821⟩⟩,⟨⟨Z330,(zp true [19,37] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1371,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 Z3080 124),(zp false [17,18,20] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,11,26] [] 0 0 (by decide)) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1545 u14 14),(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨Z2329,(zp false [3,17,20] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3328,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z985 u87 87),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1781,(zp true [21,31,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3591,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u88 Z1242 88),(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u93 93),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2043,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨Z2867,(zp false [6,24,27] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z360,(R (R (zp true [22,28] [32] 0 1 (by decide)) u87 87) u93 93),Z360,Z360⟩,⟨Z1399,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1399,Z1399⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 Z3100 124),(zp false [17,24,27] [] 0 0 (by decide)),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z767,(zp true [7,14,31] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1587,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1587,Z1587⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3388,(zp false [20,24,27] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z1018,(zp true [7,37,38] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1856,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z1856,Z1856⟩,⟨(R u124 Z2671 124),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3654,(zp false [27,53,57] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 47 2 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.1.1.2.1⟩,⟨Z1064,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u126 126),Z1064,Z1064⟩,⟨Z1885,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1885,Z1885⟩,⟨Z2748,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z190,(R (R (zp true [11,25] [16] 1 0 (by decide)) u76 76) u90 90),Z190,Z190⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u76 76) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u48 Z2064 48),(zp true [31,35,62] [] 0 0 (by decide)),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,51,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z459,(R (R (zp true [28,61] [16] 1 0 (by decide)) u93 93) u126 126),Z459,Z459⟩,⟨Z1430,(zp true [14,31,35] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u16 Z1637 16),(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3503,(zp false [20,30,39] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 3 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.2⟩,⟨Z1112,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u76 76) u93 93),Z1112,Z1112⟩,⟨Z1959,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z1959,Z1959⟩,⟨(R Z2784 u126 126),(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z270,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),Z270,Z270⟩,⟨Z1322,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u76 76) u126 126),Z1322,Z1322⟩,⟨Z2094,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2094,Z2094⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1490,(zp true [19,21,31] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u124 Z3297 124),(zp false [18,20,53] [] 0 0 (by decide)),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z936,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z936,Z936⟩,⟨Z1756,(R (zp true [21,28,37] [] 0 0 (by decide)) u93 93),Z1756,Z1756⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3566,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,(zb 61 0 (by decide)),Z88,Z88⟩,⟨Z1165,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u76 76) u87 87),Z1165,Z1165⟩,⟨Z2003,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z2003,Z2003⟩,⟨(R Z2837 u87 87),(zp false [6,17,51] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z341,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),Z341,Z341⟩,⟨Z1385,(zp true [14,21,26] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2176,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z2176,Z2176⟩,⟨(R u124 Z3087 124),(zp false [17,18,51] [] 0 0 (by decide)),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1575,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1575,Z1575⟩,⟨bk45.2.1.2.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3353,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z991,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z991,Z991⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,41,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2628,(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩,⟨Z3610,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),Z158,Z158⟩,⟨(R u88 Z1246 88),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2048,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u93 93) u126 126),Z2048,Z2048⟩,⟨Z2872,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [25,28] [16] 1 0 (by decide)) u90 90) u93 93),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1404,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1404,Z1404⟩,⟨bk43.1.2.1.2.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u124 Z3104 124),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [7,14,55] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1591,(zp true [19,31,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3413,(zp false [20,24,53] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨(R u88 Z1022 88),(zp true [7,38,55] [] 0 0 (by decide)),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1864,(R (R (zp true [22,28,41] [] 0 0 (by decide)) u87 87) u93 93),Z1864,Z1864⟩,⟨Z2681,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),Z2681,Z2681⟩,⟨Z3682,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 48 0 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u90 90),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1889,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1889,Z1889⟩,⟨Z2756,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),Z2756,Z2756⟩⟩,⟨⟨Z194,(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),Z194,Z194⟩,⟨Z1310,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1310,Z1310⟩,⟨Z2068,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z2068,Z2068⟩,⟨Z2946,(zp false [9,17,20] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z480 u14 14),(zp true [31,35] [32] 0 1 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1438 u60 60),(zp true [14,31,55] [] 0 0 (by decide)),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3239,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),Z3239,Z3239⟩⟩,⟨⟨Z894,(zp true [7,21,37] [] 0 0 (by decide)),Z894,Z894⟩,⟨(R u88 Z1660 88),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3519,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 55 3 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.2.1⟩,⟨(R Z1121 u24 24),(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1975,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1975,Z1975⟩,⟨Z2795,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z300,(zp true [14,31] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1326,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1326,Z1326⟩,⟨(R Z2099 u112 112),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [9,27,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [37,55] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1524,(zp true [19,21,41] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk109.2.1.1.1.2,(zp false [3,6,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3317,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z959,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z959,Z959⟩,⟨Z1771,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1771,Z1771⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3574,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1169 u24 24),(R (R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90) u93 93),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2020 u47 47),(zp true [26,31,41] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2841,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z350 u87 87),(zp true [21,55] [32] 0 1 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1390,(zp true [14,21,37] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2198,(zp false [9,17] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨(R u124 Z3092 124),(zp false [17,20,27] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u76 76) u126 126),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1579,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,17,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3372,(zp false [18,30,51] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨Z998,(zp true [7,31,38] [] 0 0 (by decide)),Z998,Z998⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2650 u60 60),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3617,(zp false [27,30,53] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z162,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),Z162,Z162⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u76 76) u93 93),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2052,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u93 93) u126 126),Z2052,Z2052⟩,⟨(R u88 Z2876 88),(zp false [6,30,39] [] 0 0 (by decide)),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u88 Z389 88),(R (R (zp true [25,61] [32] 0 0 (by decide)) u90 90) u126 126),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1410,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1410,Z1410⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,27,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1604,(zp true [19,35,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3434,(zp false [20,27,30] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u88 Z1028 88),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1873,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1873,Z1873⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3690,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 1 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R (R Z1094 u87 87) u93 93),(R (zp true [11,19,37] [] 0 0 (by decide)) u76 76),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u90 90) u93 93),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2764,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),Z2764,Z2764⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1314,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1314,Z1314⟩,⟨Z2078,(zp true [37,38,55] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨(R Z2968 u60 60),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [31,41] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1460 u76 76) u90 90),(zp true [14,37,55] [] 0 0 (by decide)),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3252,(zp false [17,51,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z906,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z906,Z906⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3528,(zp false [20,39,53] [] 0 0 (by decide)),Z3528,Z3528⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 57 0 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.2.1.1⟩,⟨(R u88 Z1134 88),(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1986,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z1986,Z1986⟩,⟨Z2810,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),Z2810,Z2810⟩⟩,⟨⟨Z322,(zp true [14,62] [32] 0 1 (by decide)),Z322,Z322⟩,⟨Z1360,(zp true [14,19,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,53] [40] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z589,(R (zp true [7,11,19] [] 0 0 (by decide)) u76 76),Z589,Z589⟩,⟨Z1532,(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),Z1532,Z1532⟩,⟨bk109.1.2.1.2.1,(zp false [3,9,30] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3322,(zp false [18,27,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z971,(zp true [7,26,41] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1775,(zp true [21,31,38] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3582,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 6 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u88 Z1238 88),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u76 76) u90 90),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2028,(zp true [26,37,41] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R Z2861 u64 64),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z354,(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),Z354,Z354⟩,⟨Z1394,(zp true [14,21,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2202,(zp false [17,24] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R u124 Z3096 124),(zp false [17,20,51] [] 0 0 (by decide)),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 Z730 16),(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1583,(zp true [19,26,31] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,18,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3380,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z3380,Z3380⟩⟩,⟨⟨Z1005,(zp true [7,31,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1849,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z1849,Z1849⟩,⟨(R u124 Z2662 124),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3633,(zp false [27,39,51] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z166,(zp true [7,31] [32] 0 1 (by decide)),Z166,Z166⟩,⟨Z1260,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u76 76) u93 93),Z1260,Z1260⟩,⟨Z2056,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z2056,Z2056⟩,⟨(R u88 Z2884 88),(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,31] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1414,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1414,Z1414⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3179 u64 64),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(zp true [7,19,31] [] 0 0 (by decide)),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk113.1.2.1.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3489,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u88 Z1032 88),(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1877,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z1877,Z1877⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3712,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 4 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1044,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1044,Z1044⟩,⟨Z1882,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z1882,Z1882⟩,⟨Z2731,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2731,Z2731⟩⟩,⟨⟨Z186,(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),Z186,Z186⟩,⟨(R (R Z1301 u90 90) u93 93),(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2061,(zp true [31,35,41] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨bk49.2.2.2.1.1,(zp false [6,39,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1424,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1424,Z1424⟩,⟨(R u107 Z2241 107),(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3226,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3226,Z3226⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1625,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2521 113),(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 53 0 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.1⟩,⟨Z1103,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u76 76) u87 87),Z1103,Z1103⟩,⟨Z1943,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1943,Z1943⟩,⟨(R Z2781 u126 126),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z263,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z263,Z263⟩,⟨Z1319,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1319,Z1319⟩,⟨Z2087,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z2087,Z2087⟩,⟨(R u124 Z2986 124),(zp false [9,20,33] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1487,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1487,Z1487⟩,⟨(R (R u45 Z2312 45) u47 47),(zp false [3,6,17] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3262,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z3262,Z3262⟩⟩,⟨⟨Z932,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z932,Z932⟩,⟨Z1753,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1753,Z1753⟩,⟨bk113.1.2.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3557,(zp false [24,27,54] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 8 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1162,(R (R (zp true [11,22,35] [] 0 0 (by decide)) u76 76) u87 87),Z1162,Z1162⟩,⟨(R Z1994 u70 70),(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2827,(zp false [6,9,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z331,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),Z331,Z331⟩,⟨Z1381,(zp true [14,19,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 Z3082 124),(zp false [17,18,27] [] 0 0 (by decide)),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u76 76) u93 93),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1572,Z1572⟩,⟨(R u48 bk45.2.2.1.1.2.1 48),(zp false [3,17,24] [] 0 0 (by decide)),(R u48 bk45.2.2.1.1.2.1 48),(R u48 bk45.2.2.1.1.2.1 48)⟩,⟨Z3337,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩,⟨⟨Z986,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z986,Z986⟩,⟨Z1782,(zp true [21,35,37] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3595,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,(zb 62 5 (by decide)),Z139,Z139⟩,⟨(R u88 Z1243 88),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2044,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z2044,Z2044⟩,⟨Z2869,(zp false [6,27,54] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1400,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z1400,Z1400⟩,⟨bk43.2.1.1.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u124 Z3101 124),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [7,14,35] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1588,(zp true [19,31,35] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3390,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3390,Z3390⟩⟩,⟨⟨Z1019,(zp true [7,37,55] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1859,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),Z1859,Z1859⟩,⟨(R u124 Z2672 124),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3672,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 3 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z1065,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1065,Z1065⟩,⟨Z1886,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),Z1886,Z1886⟩,⟨Z2749,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z2749,Z2749⟩⟩,⟨⟨(R Z191 u76 76),(R (R (zp true [11,25] [32] 0 1 (by decide)) u76 76) u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1306 u93 93),(R (zp true [11,31,62] [] 0 0 (by decide)) u76 76),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2065,(zp true [31,37,41] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z463,(R (R (zp true [28,61] [32] 0 1 (by decide)) u93 93) u126 126),Z463,Z463⟩,⟨Z1434,(zp true [14,31,37] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R (R Z3235 u47 47) u64 64),(zp false [17,30,51] [] 0 0 (by decide)),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,21,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3505,(zp false [20,30,51] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 54 5 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.1⟩,⟨Z1113,(R (zp true [11,21,31] [] 0 0 (by decide)) u76 76),Z1113,Z1113⟩,⟨Z1962,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1323,(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),Z1323,Z1323⟩,⟨(R Z2096 u112 112),(zp false [3,17] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1520,(zp true [19,21,35] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk109.2.1.1.1.1,(zp false [3,6,30] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3299,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),Z3299,Z3299⟩⟩,⟨⟨Z941,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z941,Z941⟩,⟨Z1768,(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),Z1768,Z1768⟩,⟨bk113.1.2.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3569,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 61 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1166,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u87 87) u126 126),Z1166,Z1166⟩,⟨Z2006,(zp true [26,31,35] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2838 u87 87),(zp false [6,17,53] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z344,(zp true [21,31] [16] 1 0 (by decide)),Z344,Z344⟩,⟨Z1387,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Z1387,Z1387⟩,⟨Z2177,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),Z2177,Z2177⟩,⟨(R u124 Z3089 124),(zp false [17,18,53] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (zp true [7,11,38] [] 0 0 (by decide)) u76 76),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1576,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1576,Z1576⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3355,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3355,Z3355⟩⟩,⟨⟨Z992,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z992,Z992⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2640,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z2640,Z2640⟩,⟨Z3613,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,(zp true [7,14] [16] 1 0 (by decide)),Z159,Z159⟩,⟨(R u88 Z1247 88),(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2049,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z2049,Z2049⟩,⟨(R u88 Z2873 88),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z371 16),(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1407,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1407,Z1407⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z776,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z776,Z776⟩,⟨Z1592,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3417,(zp false [20,24,54] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z1025,(zp true [7,41,62] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1866,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u87 87) u93 93),Z1866,Z1866⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3683,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 48 4 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),bk65.1.1.2.1.2.1⟩,⟨(R (R Z1090 u87 87) u93 93),(R (zp true [11,19,26] [] 0 0 (by decide)) u76 76),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1890,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1890,Z1890⟩,⟨Z2757,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),Z2757,Z2757⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1311,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1311,Z1311⟩,⟨(R u48 Z2069 48),(zp true [35,37,38] [] 0 0 (by decide)),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z2953,(zp false [9,17,24] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨Z483,(zp true [31,37] [16] 1 0 (by decide)),Z483,Z483⟩,⟨(R u124 Z1446 124),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3241,(zp false [17,39,53] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z901,(zp true [7,21,62] [] 0 0 (by decide)),Z901,Z901⟩,⟨(R u88 Z1669 88),(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3521,(zp false [20,33,39] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 9 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.2⟩,⟨(R u88 Z1122 88),(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1980,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z1980,Z1980⟩,⟨Z2796,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),Z2796,Z2796⟩⟩,⟨⟨Z310,(zp true [14,38] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1327,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1327,Z1327⟩,⟨(R Z2100 u112 112),(zp false [3,39] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z579,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z579,Z579⟩,⟨Z1526,(zp true [19,21,55] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3318,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z960,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z960,Z960⟩,⟨Z1772,(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),Z1772,Z1772⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3575,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 61 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1172 u24 24),(R (R (zp true [11,25,31] [] 0 0 (by decide)) u76 76) u90 90),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2021 u47 47),(zp true [26,31,55] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2843,(zp false [6,18,30] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1391,(zp true [14,21,41] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2199,(zp false [9,24] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨(R u124 Z3093 124),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1580,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,17,57] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3373,(zp false [18,30,54] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z999,(zp true [7,31,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u87 87) u90 90),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2651,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z2651,Z2651⟩,⟨Z3618,(zp false [27,30,54] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z163,(zp true [7,26] [32] 0 1 (by decide)),Z163,Z163⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R (zp true [11,28,35] [] 0 0 (by decide)) u76 76) u93 93),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2053,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),Z2053,Z2053⟩,⟨(R u88 Z2879 88),(zp false [6,30,51] [] 0 0 (by decide)),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 Z398 88),(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1411,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1411,Z1411⟩,⟨bk107.2.1.1.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1605,(zp true [19,35,55] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3465,(zp false [20,27,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z1029,(R (zp true [11,14,19] [] 0 0 (by decide)) u76 76),Z1029,Z1029⟩,⟨Z1874,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1874,Z1874⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3707,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 51 2 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1095,(R (zp true [11,19,41] [] 0 0 (by decide)) u76 76),Z1095,Z1095⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u90 90) u93 93),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2770,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),Z2770,Z2770⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1315,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1315,Z1315⟩,⟨Z2079,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z2079,Z2079⟩,⟨(R Z2970 u60 60),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1467,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1467,Z1467⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3255,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z3255,Z3255⟩⟩,⟨⟨Z907,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z907,Z907⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3531,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 57 1 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u87 87) u90 90),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1990,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z1990,Z1990⟩,⟨Z2815,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z323,(zp true [19,21] [16] 1 0 (by decide)),Z323,Z323⟩,⟨Z1361,(zp true [14,19,37] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z618,(R (zp true [7,11,21] [] 0 0 (by decide)) u76 76),Z618,Z618⟩,⟨Z1534,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1534,Z1534⟩,⟨bk109.1.2.1.1.2,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3324,(zp false [18,27,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z982,(zp true [7,26,55] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1778,(zp true [21,31,41] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3585,(zp false [24,39,53] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u88 Z1239 88),(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2029,(zp true [26,37,55] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R (R Z2864 u24 24) u64 64),(zp false [6,20,39] [] 0 0 (by decide)),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1395,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1395,Z1395⟩,⟨Z2203,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2203,Z2203⟩,⟨(R u124 Z3097 124),(zp false [17,20,53] [] 0 0 (by decide)),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1584,(zp true [19,26,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,⟨Z3382,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1009,(zp true [7,35,37] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1850,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z1850,Z1850⟩,⟨(R u124 Z2663 124),(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3635,(zp false [27,39,57] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z167,(zp true [7,62] [32] 0 1 (by decide)),Z167,Z167⟩,⟨Z1266,(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u93 93) u126 126),Z1266,Z1266⟩,⟨(R u48 Z2057 48),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u93 93) u126 126),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R u88 Z2885 88),(zp false [6,33,39] [] 0 0 (by decide)),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z429,(zp true [26,31] [32] 0 1 (by decide)),Z429,Z429⟩,⟨Z1415,(zp true [14,26,31] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3181 u64 64),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(zp true [7,19,35] [] 0 0 (by decide)),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3491,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u88 Z1033 88),(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1878,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1878,Z1878⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3713,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 47 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1056,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1056,Z1056⟩,⟨Z1883,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),Z1883,Z1883⟩,⟨Z2734,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z188 u76 76),(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2062,(zp true [31,35,55] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2916,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2916,Z2916⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1425,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1425,Z1425⟩,⟨Z2242,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,⟨Z3229,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3229,Z3229⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,19,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1626,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1626,Z1626⟩,⟨Z2522,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3500,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 53 2 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R u65 Z34 65)⟩,⟨Z1104,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u76 76) u90 90),Z1104,Z1104⟩,⟨Z1955,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1955,Z1955⟩,⟨(R Z2782 u126 126),(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z268 u14 14),(zp true [14,21] [16] 1 0 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1320,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1320,Z1320⟩,⟨Z2088,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2088,Z2088⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [9,20,54] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,62] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1488,(zp true [19,21,26] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,6,18] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3263,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z933 u90 90),(R (R (zp true [7,25,28] [] 0 0 (by decide)) u90 90) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1754,(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,33,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3563,(zp false [24,27,57] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1163,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u76 76) u87 87),Z1163,Z1163⟩,⟨(R Z1995 u70 70),(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2835 u87 87),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z333,(R (zp true [21,25] [16] 1 0 (by decide)) u90 90),Z333,Z333⟩,⟨Z1382,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1382,Z1382⟩,⟨Z2155,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),Z2155,Z2155⟩,⟨(R u124 Z3083 124),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,11,31] [] 0 0 (by decide)) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1573,Z1573⟩,⟨(R u48 bk45.2.2.1.1.1 48),(zp false [3,17,27] [] 0 0 (by decide)),(R u48 bk45.2.2.1.1.1 48),(R u48 bk45.2.2.1.1.1 48)⟩,⟨Z3351,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1784,(zp true [21,35,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3596,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,(zp true [31] [16,32] 1 0 (by decide)),Z141,Z141⟩,⟨(R u88 Z1244 88),(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2046,(zp true [26,55,62] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u88 Z2870 88),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1401,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1401,Z1401⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u124 Z3102 124),(zp false [17,24,54] [] 0 0 (by decide)),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [7,14,37] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1589,(zp true [19,31,38] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u49 Z2505 49),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3405,(zp false [20,24,30] [] 0 0 (by decide)),Z3405,Z3405⟩⟩,⟨⟨(R u88 Z1020 88),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1862,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1862,Z1862⟩,⟨(R u124 Z2674 124),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3675,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 47 4 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z1067,(R (zp true [11,19,21] [] 0 0 (by decide)) u76 76),Z1067,Z1067⟩,⟨Z1887,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1887,Z1887⟩,⟨Z2750,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z192 u76 76),(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1308,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z1308,Z1308⟩,⟨(R u48 Z2066 48),(zp true [31,37,55] [] 0 0 (by decide)),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨bk113.2.2.2.2.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z469,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),Z469,Z469⟩,⟨(R Z1435 u60 60),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,⟨(R (R Z3236 u47 47) u64 64),(zp false [17,30,53] [] 0 0 (by decide)),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u88 Z1656 88),(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3506,(zp false [20,30,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 55 0 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.2⟩,⟨Z1114,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1114,Z1114⟩,⟨Z1964,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1964,Z1964⟩,⟨(R Z2786 u126 126),(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1324,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126),Z1324,Z1324⟩,⟨(R Z2097 u112 112),(zp false [3,18] [46] 0 1 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R Z559 u76 76),(zp true [35,55] [32] 0 1 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1521,(zp true [19,21,37] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.2.1.2,(zp false [3,6,39] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 Z3308 124),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z957,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z957,Z957⟩,⟨Z1769,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Z1769,Z1769⟩,⟨Z2574,(zp false [3,39,57] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3570,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 7 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1167,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u76 76) u87 87),Z1167,Z1167⟩,⟨(R Z2017 u47 47),(zp true [26,31,37] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2839 u87 87),(zp false [6,17,54] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),(zp true [21,31] [32] 0 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1388,(zp true [14,21,31] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2178,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),Z2178,Z2178⟩,⟨(R u124 Z3090 124),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1577,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1577,Z1577⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3357,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z993,(zp true [7,31,35] [] 0 0 (by decide)),Z993,Z993⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2647,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z2647,Z2647⟩,⟨Z3614,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z160,(zp true [7,14] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R u88 (R Z1248 u87 87) 88),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u126 126),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2050,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z2050,Z2050⟩,⟨Z2874,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u88 Z385 88),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1408,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1408,Z1408⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨bk45.2.2.2.1.1,(zp false [17,27,30] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z783 16),(zp true [7,14,62] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1593,(zp true [19,31,62] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3418,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u88 Z1026 88),(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1867,(R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u93 93) u126 126),Z1867,Z1867⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3684,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 48 5 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z1091 u87 87),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2759,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),Z2759,Z2759⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1312,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),Z1312,Z1312⟩,⟨Z2072,(zp true [35,37,55] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z2964,(zp false [9,17,27] [] 0 0 (by decide)),Z2964,Z2964⟩⟩,⟨⟨(R Z484 u14 14),(zp true [31,37] [32] 0 1 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u124 Z1448 124),(zp true [14,31,62] [] 0 0 (by decide)),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3242,(zp false [17,39,57] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨Z904,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z904,Z904⟩,⟨(R (R Z1674 u80 80) u94 94),(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3524,(zp false [20,33,57] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 55 4 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.1⟩,⟨(R u88 Z1125 88),(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1981,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1981,Z1981⟩,⟨Z2797,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z320,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z320,Z320⟩,⟨Z1328,(zp true [14,19,26] [] 0 0 (by decide)),Z1328,Z1328⟩,⟨(R Z2101 u112 112),(zp false [3,39] [46] 0 1 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1528,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1528,Z1528⟩,⟨bk109.1.2.2.1.1,(zp false [3,9,20] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3320,(zp false [18,27,30] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z962,(zp true [7,26,31] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1773,(zp true [21,31,35] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3579,(zp false [24,30,39] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 61 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1173 u24 24),(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2022 u47 47),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2846,(zp false [6,18,39] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R Z352 u87 87),(zp true [21,62] [16] 1 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1392,(zp true [14,21,55] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2200,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z2200,Z2200⟩,⟨(R u124 Z3094 124),(zp false [17,20,30] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(zp true [7,14,19] [] 0 0 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1581,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3375,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1003,(zp true [7,31,55] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1837,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z1837,Z1837⟩,⟨(R Z2652 u60 60),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3620,(zp false [27,33,39] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z164,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),Z164,Z164⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (R (zp true [11,28,37] [] 0 0 (by decide)) u76 76) u93 93),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨(R u48 Z2054 48),(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R u88 Z2881 88),(zp false [6,30,53] [] 0 0 (by decide)),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1412,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3153 u93 93) u126 126),(zp false [17,27,54] [] 0 0 (by decide)),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(zp true [7,19,26] [] 0 0 (by decide)),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1608,(zp true [19,37,55] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,24,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3472,(zp false [20,27,54] [] 0 0 (by decide)),Z3472,Z3472⟩⟩,⟨⟨Z1030,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1030,Z1030⟩,⟨Z1875,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1875,Z1875⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3708,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 51 3 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.1⟩,⟨Z1100,(R (zp true [11,19,55] [] 0 0 (by decide)) u76 76),Z1100,Z1100⟩,⟨bk109.1.1.2.2.2.2,(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u93 93) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2773,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70) u94 94),Z2773,Z2773⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1316,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1316,Z1316⟩,⟨Z2081,(zp true [37,41,62] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2971,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z512,(zp true [31,55] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1468,(zp true [14,38,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3258,(zp false [17,53,54] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨Z908,(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),Z908,Z908⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,30,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3536,(zp false [20,51,53] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 57 2 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.2.1⟩,⟨Z1159,(R (R (zp true [11,22,26] [] 0 0 (by decide)) u76 76) u87 87),Z1159,Z1159⟩,⟨(R Z1991 u70 70),(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2816,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Z2816,Z2816⟩⟩,⟨⟨Z326,(zp true [19,21] [32] 0 1 (by decide)),Z326,Z326⟩,⟨Z1362,(zp true [14,19,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u76 76) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1537,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1537,Z1537⟩,⟨bk109.2.1.2.1.1,(zp false [3,9,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3325,(zp false [18,27,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R Z983 u87 87),(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1779,(zp true [21,31,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3586,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u88 Z1240 88),(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90) u126 126),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2032,(zp true [26,38,55] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R (R Z2865 u24 24) u64 64),(zp false [6,20,51] [] 0 0 (by decide)),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z357,(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),Z357,Z357⟩,⟨Z1397,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1397,Z1397⟩,⟨Z2204,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2204,Z2204⟩,⟨(R u124 Z3098 124),(zp false [17,20,54] [] 0 0 (by decide)),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z750 u47 47),(zp true [7,14,26] [] 0 0 (by decide)),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1585,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1585,Z1585⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,18,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3384,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u88 Z1016 88),(zp true [7,35,38] [] 0 0 (by decide)),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1851,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1851,Z1851⟩,⟨(R u124 Z2665 124),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3639,(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z173,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),Z173,Z173⟩,⟨Z1275,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u76 76) u93 93),Z1275,Z1275⟩,⟨(R u48 Z2058 48),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u93 93) u126 126),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R u88 Z2886 88),(zp false [6,33,54] [] 0 0 (by decide)),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,37] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1416,(zp true [14,26,55] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3182 u64 64),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z830,(zp true [7,19,37] [] 0 0 (by decide)),Z830,Z830⟩,⟨(R (R Z1622 u87 87) u93 93),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3493,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u88 Z1034 88),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u76 76) u93 93),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1879,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),Z1879,Z1879⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3718,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
