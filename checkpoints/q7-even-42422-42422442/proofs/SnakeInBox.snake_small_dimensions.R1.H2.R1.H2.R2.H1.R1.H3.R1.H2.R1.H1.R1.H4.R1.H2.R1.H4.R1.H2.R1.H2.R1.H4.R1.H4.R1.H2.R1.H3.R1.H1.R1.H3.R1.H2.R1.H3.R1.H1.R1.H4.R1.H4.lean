import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s34039 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 756691603112132638) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1044951123972915250) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 7674593222366639472676) (lf 16040943819) (lf 16040943819))) (node (node (lf 40134926016521) (lf 927848736225869854) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 918826688061112360) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 1062937482117349384) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443547829) (lf 104466221613112) (lf 16443547829) (lf 16443547829))) (node (node (lf 113810124972175) (lf 711647907975233552) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288670225) (lf 927843783054721082) (lf 3288670225) (lf 3288670225)) (node (lf 729111) (lf 8560027917512914272268) (lf 729111) (lf 729111)) (lf 3473693)) (node (node (lf 253975) (lf 86865713807388) (lf 253975) (lf 253975)) (node (lf 34638576115755) (lf 950350790772703252) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925351) (lf 1062930883168108564) (lf 1925351) (lf 1925351)) (lf 3490121))) (node (node (node (lf 1204363) (lf 107212047908880) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 810734798640676894) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 116012436914256) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 1062952877159186468) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1006739467) (lf 94562295316515) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 810742499248603180) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929432590) (lf 882780298319101960) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329366109) (lf 1062957276816310340) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44533509398543) (lf 711647910256951312) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308986035) (lf 109959619084352) (lf 16308986035) (lf 16308986035)) (node (lf 761883) (lf 1098955282677432332) (lf 761883) (lf 761883)) (lf 3211559)) (node (node (lf 1269787) (lf 92367432777756) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 14161281072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 91270202916902) (lf 7315693605) (lf 7315693605)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 13086752796) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 954849988058808350) (lf 1384489) (lf 1384489)) (node (lf 936859236700815496) (lf 1062977069569114216) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449944145) (lf 103365501911082) (lf 7449944145) (lf 7449944145))) (node (node (lf 42333143965709) (lf 102259078201402) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125901) (lf 7600977387255553949740) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448841) (lf 7674701293364533772296) (lf 5436448841) (lf 5436448841)) (lf 3219847)) (node (node (lf 114909770817677) (lf 774698309066784784) (lf 114909770817677) (lf 114909770817677)) (node (lf 11363716797751741415444) (lf 954875279510765644) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1126020867216195738) (lf 7674584203072756809742) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3162419)) (node (node (lf 1279072873654468628) (lf 98964368424988) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1564859) (lf 950373881590972452) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 107762877497392) (lf 7449944167) (lf 7449944167)) (lf 3228003))) (node (node (node (lf 10134560903) (lf 8322048028) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 7822194198753371848744) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 639585917098639368) (lf 1679437) (lf 1679437)) (node (lf 16846315699) (lf 107764756545584) (lf 16846315699) (lf 16846315699))) (node (node (lf 774698310208405636) (lf 13087244352) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819161231) (lf 927840484519837748) (lf 12819161231) (lf 12819161231)) (node (lf 1745107) (lf 666609714423037964) (lf 1745107) (lf 1745107)) (lf 3293453)) (node (node (lf 1220629) (lf 954842291477413904) (lf 1220629) (lf 1220629)) (node (lf 1098981675319459988) (lf 950373879711924232) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1712289) (lf 882793497827508244) (lf 1712289) (lf 1712289)) (lf 3408193)) (node (node (lf 105014032031887) (lf 927851479636181020) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 116011094589482) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 127555966599272) (lf 15638257833) (lf 15638257833)) (lf 3178869)))) (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 7822176178857304195102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 14161510456) (lf 5302198343) (lf 5302198343)) (node (lf 9224444023324234301610) (lf 8707628904894762926116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499207) (lf 89620801880094) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736873683535806474) (lf 92367432974376) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886822541) (lf 7231862342004387381256) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800691) (lf 130854501072952) (lf 8523800691) (lf 8523800691))) (node (node (lf 13892706443) (lf 837748699420655632) (lf 13892706443) (lf 13892706443)) (node (lf 32439150206995) (lf 7822320309438543102010) (lf 32439150206995) (lf 32439150206995)) (node (lf 974919) (lf 765688905688498188) (lf 974919) (lf 974919)) (lf 3408159)) (node (node (lf 10671546503) (lf 954849988058529820) (lf 10671546503) (lf 10671546503)) (node (lf 11585104749883086422042) (lf 116008409301012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1925315) (lf 1098981673104474132) (lf 1925315) (lf 1925315)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 107212987154460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1324080283297005574) (lf 810734802667208734) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 99135754527527676485877768) (lf 134154580099188) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 98966985769012) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964965) (lf 837764097012875308) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071971074416656582) (lf 1071931485487235080) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1711436586065690716) (lf 1071971073140834384) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 44533509398537) (lf 6346436645261274316816) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638579237) (lf 112158642372672) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007643) (lf 1062952875548573708) (lf 1007643) (lf 1007643)) (lf 3326247)) (node (node (lf 3959660571) (lf 900814488306286620) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 14161510560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 1044926383753330726) (lf 15906709733) (lf 15906709733)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 112155286593564) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 900806795349000222) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1099009165123027054) (lf 1663051) (lf 1663051)) (node (lf 7315726385) (lf 1098971775351849002) (lf 7315726385) (lf 7315726385))) (node (node (lf 81000833945388945089052676) (lf 109964249595968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884109) (lf 7822347323339725979692) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858317001) (lf 8781587002582412951560) (lf 114912858317001) (lf 114912858317001)) (lf 3293443)) (node (node (lf 936836693155233932) (lf 7600869285471334072336) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 99517816152213) (lf 116556689277012) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820701) (lf 103363622862862) (lf 6241820701) (lf 6241820701)) (lf 3326259)) (node (node (lf 1302559) (lf 918836583665713180) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 1098994318561935396) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040927463) (lf 134151156957232) (lf 16040927463) (lf 16040927463)) (lf 3424615))) (node (node (node (lf 11208351879) (lf 756694358199435294) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 810740296198815784) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 720657313366704136) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727329415221) (lf 130854501072944) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 918828891447050372) (lf 109962102554696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104465014505614) (lf 7822320306140008218676) (lf 104465014505614) (lf 104465014505614)) (node (lf 1744981) (lf 765699906978791436) (lf 1744981) (lf 1744981)) (lf 3375377)) (node (node (lf 5704491029) (lf 900799098767605776) (lf 5704491029) (lf 5704491029)) (node (lf 12819161239) (lf 1098994316682887176) (lf 12819161239) (lf 12819161239)) (node (lf 942181) (lf 846766899831537684) (lf 942181) (lf 942181)) (lf 3522881)) (node (node (lf 855771900802154638) (lf 927853678659469340) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681115941660810297348) (lf 1062965521945559082) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638012073) (lf 1062953976402378814) (lf 15638012073) (lf 15638012073)) (lf 3277175)))) (node (node (node (node (lf 1138821) (lf 107212047613968) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 774706001621647390) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 116012436029496) (lf 15503843527) (lf 15503843527)) (node (lf 8389501005) (lf 1044925280483147812) (lf 8389501005) (lf 8389501005))) (node (node (lf 110512261111941) (lf 89620801896478) (lf 110512261111941) (lf 110512261111941)) (node (lf 15772000427) (lf 7822338313941447966760) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 747672308155727880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1999080) (lf 1044949469739221048) (lf 1999080) (lf 1999080))) (node (node (lf 13892837519) (lf 927820693310242832) (lf 13892837519) (lf 13892837519)) (node (lf 92487031319405306755432466) (lf 7822347331036307374138) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728711) (lf 882782497342357516) (lf 1728711) (lf 1728711)) (lf 3522847)) (node (node (lf 3825377289) (lf 810740295393411100) (lf 3825377289) (lf 3825377289)) (node (lf 103916399648939) (lf 950373880517230612) (lf 103916399648939) (lf 103916399648939)) (node (lf 1597603) (lf 765702107344224292) (lf 1597603) (lf 1597603)) (lf 3539277))) (node (node (node (lf 2483101701) (lf 107213926793244) (lf 2483101701) (lf 2483101701)) (node (lf 1384615) (lf 7527109338470707314718) (lf 1384615) (lf 1384615)) (node (lf 128107132035271) (lf 950373883738456132) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927759) (lf 936839987327270950) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 954862082686738484) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 954857684640202796) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071970524325265550) (lf 936823494652919816) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 14093884496544902529118) (lf 1071986466303623276) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 79724190736521) (lf 7822176171160722800656) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 116556554731584) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 738678309348737038) (lf 2056413) (lf 2056413)) (lf 3244331)) (node (node (lf 10671579283) (lf 94566321848348) (lf 10671579283) (lf 10671579283)) (node (lf 12685099180) (lf 950350791846445092) (lf 12685099180) (lf 12685099180)) (node (lf 16443613413) (lf 93469226237994) (lf 16443613413) (lf 16443613413)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 113254932439068) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 7822347315643144585246) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 630578717843881992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657385143260479536) (lf 1062952877561839658) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 81000834017453136398098436) (lf 112163272884288) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062952877763674252) (lf 954857687458938924) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912858284177) (lf 720654015100207116) (lf 114912858284177) (lf 114912858284177)) (lf 3178761)) (node (node (lf 1543675923) (lf 837748699823554576) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 950350789967396872) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810645) (lf 1062952875682791438) (lf 1810645) (lf 1810645)) (lf 3211577)) (node (node (lf 10551960982613777399822) (lf 102263037575196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 116011094556710) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 104464342564920) (lf 16040911015) (lf 16040911015)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 837759151492251678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 810740300359565352) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 7674512142180183867400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727329169461) (lf 1044949469739221040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43432789794823) (lf 954876383787122766) (lf 43432789794823) (lf 43432789794823)) (node (lf 130854635749518) (lf 7822347327737772490804) (lf 130854635749518) (lf 130854635749518)) (node (lf 102762974726248130400632852) (lf 936836692819181580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3375385)) (node (node (lf 117110136283269) (lf 927820696531877904) (lf 117110136283269) (lf 117110136283269)) (node (lf 12752044182) (lf 950349690858405902) (lf 12752044182) (lf 12752044182)) (node (lf 843843) (lf 9002776801278559600660) (lf 843843) (lf 843843)) (lf 3227973)) (node (node (lf 303139) (lf 113258019799068) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 14161510448) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742763) (lf 1062963872007028816) (lf 7315742763) (lf 7315742763)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 837748699420712976) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 7822194193255813709854) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 134154579509304) (lf 1646665) (lf 1646665)) (node (lf 130307900154029) (lf 1044925280483213348) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7379454313395251101828) (lf 878296496611885096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772115115) (lf 954855488301465640) (lf 15772115115) (lf 15772115115)) (node (lf 1695823) (lf 846770197561163784) (lf 1695823) (lf 1695823)) (node (lf 8523833403) (lf 936853188714823742) (lf 8523833403) (lf 8523833403))) (node (node (lf 26939175854093) (lf 6198817656675055681552) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816485367955) (lf 918844280247222336) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385289) (lf 9002812825677532119052) (lf 5973385289) (lf 5973385289)) (lf 3260709)) (node (node (lf 1261056275651919880) (lf 918826688060915740) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 138001394393259) (lf 1098994317488193556) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 882795697656070180) (lf 7047258181) (lf 7047258181)) (lf 3457359))) (node (node (node (lf 4630618117) (lf 102265520603164) (lf 4630618117) (lf 4630618117)) (node (lf 15503532199) (lf 837756400565698590) (lf 15503532199) (lf 15503532199)) (node (lf 114912455598217) (lf 1044951125986181200) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407344877774) (lf 1044926379994841126) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7453250302387237781643) (lf 98964502765620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 7600959372857044434988) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 936852085713534984) (lf 44535523155985) (lf 44535523155985)) (node (lf 115457101795695841518534718) (lf 8707908152260916215888) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 114908697059465) (lf 774698305040252944) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 954873080487510088) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728667) (lf 1062937482520002574) (lf 1728667) (lf 1728667)) (lf 3457325)) (node (node (lf 12550627467) (lf 900818886352863260) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956091) (lf 116009483042852) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443547813) (lf 97867272699952) (lf 16443547813) (lf 16443547813)) (lf 3539291))) (node (node (node (lf 1006706695) (lf 116559171977244) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 86869875327006) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 8707493781512778776584) (lf 15772278987) (lf 15772278987)) (node (lf 7852679219) (lf 114354578456624) (lf 7852679219) (lf 7852679219))) (node (node (lf 95117487743109) (lf 113262784528448) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040419495) (lf 837768495059386420) (lf 16040419495) (lf 16040419495)) (node (lf 14027432081) (lf 846754804666581004) (lf 14027432081) (lf 14027432081)) (lf 3326217)) (node (node (lf 12013707411) (lf 837748703984304144) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574692) (lf 116007603994632) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1040479) (lf 8781695092272004923406) (lf 1040479) (lf 1040479)) (lf 3506491)) (node (node (lf 88521357615247) (lf 116553870213148) (lf 88521357615247) (lf 88521357615247)) (node (lf 614467) (lf 1098994318696153126) (lf 614467) (lf 614467)) (node (lf 7047258185) (lf 130852622024760) (lf 7047258185) (lf 7047258185)) (lf 3441009))) (node (node (node (lf 2751537157) (lf 86865915412510) (lf 2751537157) (lf 2751537157)) (node (lf 1044928033423917192) (lf 7822257249148155150376) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 87970057486344) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662549) (lf 1071984262045827120) (lf 16443662549) (lf 16443662549))) (node (node (lf 113809185431691) (lf 116556688949315) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477613) (lf 954862085505450036) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364884) (lf 738667307924226060) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3522841)) (node (node (lf 954862087049461892) (lf 756691601501437980) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639465) (lf 116008006647822) (lf 3825639465) (lf 3825639465)) (node (lf 1925349) (lf 846774596413046804) (lf 1925349) (lf 1925349)) (lf 3375433)) (node (node (lf 1351843) (lf 8456732700) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 116010422566962) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846266603) (lf 1099008062188847212) (lf 16846266603) (lf 16846266603)) (lf 3473789))))) (node (node (node (node (node (lf 90119) (lf 3408255) (lf 90119) (lf 90119)) (node (lf 29140078370853) (lf 7379454321087469649950) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 1062965522482430002) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 8560036937906308562980) (lf 16040943787) (lf 16040943787))) (node (node (lf 4899282953) (lf 954852741804097566) (lf 4899282953) (lf 4899282953)) (node (lf 58827831861259) (lf 927833887450071080) (lf 58827831861259) (lf 58827831861259)) (node (lf 130306155323533) (lf 6125057697579801018376) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443416757) (lf 114361826410552) (lf 16443416757) (lf 16443416757))) (node (node (lf 13892722831) (lf 756683904920027152) (lf 13892722831) (lf 13892722831)) (node (lf 4362477585) (lf 954865381221597242) (lf 4362477585) (lf 4362477585)) (node (lf 680007) (lf 8707601870102859120652) (lf 680007) (lf 680007)) (lf 3490077)) (node (node (lf 188423) (lf 900806791724777500) (lf 188423) (lf 188423)) (node (lf 32439015923739) (lf 950352989795991572) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 882808890990297108) (lf 1892547) (lf 1892547)) (lf 3539273))) (node (node (node (lf 1597579) (lf 89619862372368) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 7527082316872943042590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 127557510332520) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833036972) (lf 1098981674178215972) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 2885787659) (lf 94568939257900) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 837764092986343468) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 936823494652854280) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 14020088513050675347548) (lf 1071964476071067716) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26939175837705) (lf 7822131135164449013776) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308920467) (lf 927853678659469376) (lf 16308920467) (lf 16308920467)) (node (lf 1007699) (lf 882808890453426188) (lf 1007699) (lf 1007699)) (lf 3227943)) (node (node (lf 2080612379) (lf 810742494416699420) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029082) (lf 116010423418930) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 91270202982438) (lf 7852564549) (lf 7852564549)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 109955994902556) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 86869740617758) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044945627757707400) (lf 1071984268823871592) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449944113) (lf 1062942977795948586) (lf 7449944113) (lf 7449944113))) (node (node (lf 42334217707533) (lf 927848738104918074) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 7822338316140471222316) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388905489) (lf 7674728314962298044424) (lf 44535388905489) (lf 44535388905489)) (lf 3227907)) (node (node (lf 114909770817673) (lf 774698309201002512) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915996995749) (lf 954875279644983372) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810525) (lf 8781388847497343172622) (lf 1810525) (lf 1810525)) (lf 3195187)) (node (node (lf 1279072873654468620) (lf 98964502642716) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12819325087) (lf 1044951123033391140) (lf 12819325087) (lf 12819325087)) (node (lf 7047274535) (lf 114359947362352) (lf 7047274535) (lf 7047274535)) (lf 3260771))) (node (node (node (lf 11208302727) (lf 13087244316) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 774711503206318120) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710789) (lf 846754804398145544) (lf 59928551710789) (lf 59928551710789)) (node (lf 1126034063570387122) (lf 114361826410544) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 918813498284261508) (lf 10939777088) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583335) (lf 954862082686713908) (lf 16040583335) (lf 16040583335)) (node (lf 1728707) (lf 846758103201513484) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 1946329107) (lf 79173159223312) (lf 1946329107) (lf 1946329107)) (node (lf 12819259559) (lf 1044951121154342920) (lf 12819259559) (lf 12819259559)) (node (lf 14765654176) (lf 936836693356052500) (lf 14765654176) (lf 14765654176)) (lf 3440961)) (node (node (lf 720663361889681550) (lf 954873077803057180) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 46734412161093) (lf 950367284923760682) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 129754989854828) (lf 15638241481) (lf 15638241481)) (lf 3277173)))) (node (node (node (node (lf 548883) (lf 79167186239504) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 756691607138664478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 116011227922488) (lf 13893181639) (lf 13893181639)) (node (lf 1941613) (lf 90163711967268) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111943) (lf 86869740642334) (lf 110512261111943) (lf 110512261111943)) (node (lf 90068884532266470469812234) (lf 7822320299542938452008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960629901) (lf 7674584199774221926408) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523800679) (lf 134153036005432) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671480967) (lf 79169132396560) (lf 10671480967) (lf 10671480967)) (node (lf 11289668610479358230546) (lf 900822188511789114) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 581655) (lf 846770197829599244) (lf 581655) (lf 581655)) (lf 3440927)) (node (node (lf 1302679) (lf 86869740339228) (lf 1302679) (lf 1302679)) (node (lf 94905178124557991190806554) (lf 116011094409236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925283) (lf 8707800032884510294036) (lf 1925283) (lf 1925283)) (lf 3391821))) (node (node (node (lf 1089541) (lf 92369915805724) (lf 1089541) (lf 1089541)) (node (lf 1324114368224616482) (lf 810734802801426462) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 99135754527527676485861384) (lf 950373883335802942) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523735147) (lf 8781587017975575740452) (lf 8523735147) (lf 8523735147))) (node (node (lf 11476770955) (lf 107214463828020) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 900814488306450476) (lf 59926403964941) (lf 59926403964941)) (node (lf 936862535504150670) (lf 7674647250169005228040) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1711436585663037532) (lf 1098992670905106512) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10035389090457605750796) (lf 6641584550441164013584) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638579221) (lf 954876376337989696) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608356753915930) (lf 1071960074803331084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424553)) (node (node (lf 2080595987) (lf 918828887084204060) (lf 2080595987) (lf 2080595987)) (node (lf 103916399665325) (lf 116012436684880) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443580645) (lf 1062940782262845478) (lf 16443580645) (lf 16443580645)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 112161125400604) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061863) (lf 7822338308443889827870) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231115) (lf 5239505895649074839560) (lf 5302231115) (lf 5302231115)) (node (lf 7315529777) (lf 882808892466692138) (lf 7315529777) (lf 7315529777))) (node (node (lf 81000834017446539126980612) (lf 112155286831139) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 927836089560449068) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448525) (lf 9002947931467330224136) (lf 14027448525) (lf 14027448525)) (lf 3350935)) (node (node (lf 936836693155233928) (lf 7822230214356251344912) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702322573477) (lf 950340894362599432) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369933) (lf 936826793187737614) (lf 8389369933) (lf 8389369933)) (lf 3391797)) (node (node (lf 34636696870927) (lf 927843783054671900) (lf 34636696870927) (lf 34636696870927)) (node (lf 1441187619047669808) (lf 950352991003951142) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257863) (lf 103366039699506) (lf 15638257863) (lf 15638257863)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 774708756708950046) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582308) (lf 7600869298665473605672) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 59928820162573) (lf 666607514862911496) (lf 59928820162573) (lf 59928820162573)) (node (lf 64329148440629) (lf 134153036005424) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 918828891648401540) (lf 109964250038344) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130854635782310) (lf 900818889976905780) (lf 130854635782310) (lf 130854635782310)) (node (lf 64327135043605) (lf 87970325856268) (lf 64327135043605) (lf 64327135043605)) (lf 3408145)) (node (node (lf 5704687637) (lf 918813497277120528) (lf 5704687637) (lf 5704687637)) (node (lf 12752142502) (lf 950352989259120652) (lf 12752142502) (lf 12752142502)) (node (lf 827459) (lf 6567806583544469602324) (lf 827459) (lf 827459)) (lf 3547567)) (node (node (lf 855771350710796430) (lf 954875276826345500) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943859833552900) (lf 1071972721200316458) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1049465172316979368) (lf 936856485370658884) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 878288798419763216) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 7379472335485979164702) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 127557509644344) (lf 13893165191) (lf 13893165191)) (node (lf 8389500973) (lf 1062939679261065252) (lf 8389500973) (lf 8389500973))) (node (node (lf 110512261177481) (lf 86869874860062) (lf 110512261177481) (lf 110512261177481)) (node (lf 102815948431499) (lf 918826691282436136) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898132620) (lf 846767998537875464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056315) (lf 1062963868517138488) (lf 2056315) (lf 2056315))) (node (node (lf 7600770206283894702214) (lf 954842291477118992) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550840499) (lf 954865383906115642) (lf 12550840499) (lf 12550840499)) (node (lf 1728663) (lf 936825693676109836) (lf 1728663) (lf 1728663)) (lf 3178789)) (node (node (lf 5973155861) (lf 837761893560287260) (lf 5973155861) (lf 5973155861)) (node (lf 103916399648923) (lf 1044951121959649300) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 90170691289124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 98966985670684) (lf 4630585349) (lf 4630585349)) (node (lf 11342766215) (lf 7600896314765679738910) (lf 11342766215) (lf 11342766215)) (node (lf 114912455614601) (lf 1044951125180874820) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735119) (lf 1044926379994775590) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 98966986260532) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 94566322012204) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1044909887320424456) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902398014) (lf 1099008064067895404) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88520417992845) (lf 756683910557270032) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412501) (lf 116556688949312) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810587) (lf 87970460073998) (lf 1810587) (lf 1810587)) (lf 3260715)) (node (node (lf 10671579275) (lf 94566456066076) (lf 10671579275) (lf 10671579275)) (node (lf 12685050028) (lf 950352990869733412) (lf 12685050028) (lf 12685050028)) (node (lf 15906676933) (lf 103365502828586) (lf 15906676933) (lf 15906676933)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 113260637044764) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 927828392979054622) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 846753704886501384) (lf 13893214411) (lf 13893214411)) (node (lf 1657385143260282928) (lf 103366038798384) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 95117487743115) (lf 113254932676643) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763625100) (lf 94566456721452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448465) (lf 6051171644292049518604) (lf 14027448465) (lf 14027448465)) (lf 3211529)) (node (node (lf 3422724115) (lf 7600896307069098344464) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460757) (lf 950352988990685192) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810637) (lf 8781532962685419290638) (lf 1810637) (lf 1810637)) (lf 3227961)) (node (node (lf 10551960982613777367054) (lf 109955995140124) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 950363986120392742) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15503777959) (lf 114359947362360) (lf 15503777959) (lf 15503777959)) (lf 3285391))) (node (node (node (lf 1122313) (lf 837756396606275614) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 837761893963087912) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939107644646129676) (lf 8559955857719852957704) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13724936101522781798452) (lf 1062963868517138480) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9961593089371192508422) (lf 113262784905294) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 26941055115281) (lf 927840487606960180) (lf 26941055115281) (lf 26941055115281)) (node (lf 134704470204565) (lf 1062937482385784844) (lf 134704470204565) (lf 134704470204565)) (lf 3408153)) (node (node (lf 98966046916740) (lf 954842294161932304) (lf 98966046916740) (lf 98966046916740)) (node (lf 104465551376534) (lf 950350790370050062) (lf 104465551376534) (lf 104465551376534)) (node (lf 942187) (lf 81367618945044) (lf 942187) (lf 942187)) (lf 3260741)) (node (node (lf 319523) (lf 113258154016796) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 116011630624816) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960491) (lf 1071971071261786192) (lf 7449960491) (lf 7449960491)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 837748700024881168) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 774706005648179230) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 116011228954686) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497500845) (lf 882808892064038948) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 900812293645844612) (lf 92369916002344) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15771984011) (lf 954855488435683368) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929465414) (lf 7674611221371986198536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315707) (lf 1062953978281427006) (lf 16846315707) (lf 16846315707))) (node (node (lf 44531361898509) (lf 6346391609265000529936) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213615283) (lf 927851479636181056) (lf 133603213615283) (lf 133603213615283)) (node (lf 729173) (lf 103363488710668) (lf 729173) (lf 729173)) (lf 3309861)) (node (node (lf 1261056277933637652) (lf 927833887449874460) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 102816351084699) (lf 116009483894820) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 1044925284241702948) (lf 7047258149) (lf 7047258149)) (lf 3490127))) (node (node (node (lf 2483200005) (lf 102259078152220) (lf 2483200005) (lf 2483200005)) (node (lf 1368199) (lf 900806791725056030) (lf 1368199) (lf 1368199)) (node (lf 128106595131529) (lf 1062963868517163088) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976937) (lf 936852087726800934) (lf 7449976937) (lf 7449976937))) (node (node (lf 1155085) (lf 107214464335924) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 7822320301741961707564) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465225) (lf 1044938476770623496) (lf 5436465225) (lf 5436465225)) (node (lf 3162371) (lf 8781695128555888640080) (lf 3162371) (lf 3162371))) (node (node (lf 114909770817679) (lf 7379472327789397770256) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987297813) (lf 954873080621727816) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 1071944681774759950) (lf 2056395) (lf 2056395)) (lf 3178801)) (node (node (lf 837756402512576650) (lf 918833285130780700) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956063) (lf 116011094540324) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369543845) (lf 10737877040) (lf 15369543845) (lf 15369543845)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 116561319460892) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128485) (lf 6641602578033813061672) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 720654014831771656) (lf 13893197963) (lf 13893197963)) (node (lf 8255365235) (lf 127550328602672) (lf 8255365235) (lf 8255365235))) (node (node (lf 112709673787525) (lf 116559171977280) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819193999) (lf 837768495193604148) (lf 12819193999) (lf 12819193999)) (node (lf 14027399313) (lf 7674485122781442850828) (lf 14027399313) (lf 14027399313)) (lf 3178765)) (node (node (lf 12013723795) (lf 900799095143661584) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574676) (lf 116011094310920) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778271) (lf 765699907515662356) (lf 778271) (lf 778271)) (lf 3162431)) (node (node (lf 105014166282395) (lf 8322023452) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 116009885630506) (lf 1614019) (lf 1614019)) (node (lf 7047028777) (lf 104466222415934) (lf 7047028777) (lf 7047028777)) (lf 3457393))) (node (node (node (lf 4899020805) (lf 107212987432990) (lf 4899020805) (lf 4899020805)) (node (lf 1044928033423917192) (lf 837761897989619752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871693) (lf 103364831543304) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443662517) (lf 1071986461069115440) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956871) (lf 116561319805012) (lf 9731956871) (lf 9731956871)) (node (lf 3288702993) (lf 98964503232564) (lf 3288702993) (lf 3288702993)) (node (lf 1098995421161226388) (lf 846766899294666764) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3375389)) (node (node (lf 116560313360516) (lf 774706000279355420) (lf 116560313360516) (lf 116560313360516)) (node (lf 4362543145) (lf 116011094360078) (lf 4362543145) (lf 4362543145)) (node (lf 1990885) (lf 103364025581588) (lf 1990885) (lf 1990885)) (lf 3408201)) (node (node (lf 1368227) (lf 6346436652957855711262) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 116011094655026) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726091) (lf 747687701318516772) (lf 15906726091) (lf 15906726091)) (lf 3506557))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 7527028273677414498334) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 1071972721737187378) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846250155) (lf 765702099828031524) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760605864921497911300) (lf 954870333990141982) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520700901422022666) (lf 954855485616947240) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306960629957) (lf 738665108900970504) (lf 130306960629957) (lf 130306960629957)) (node (lf 134705544077493) (lf 127555966140472) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671480971) (lf 774698303697944592) (lf 10671480971) (lf 10671480971)) (node (lf 11215908654132547092496) (lf 102262903406650) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 974931) (lf 8781388846397831544844) (lf 974931) (lf 974931)) (lf 3522845)) (node (node (lf 10671546515) (lf 918821190502694940) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909018) (lf 116008409235476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892515) (lf 936852086518841364) (lf 1892515) (lf 1892515)) (lf 3244363))) (node (node (node (lf 1335443) (lf 107212048416784) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 7600869293167915466782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877828) (lf 129756533588076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1067481769849749676) (lf 7674728330355460833316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2885804043) (lf 94562496806956) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416811) (lf 7379535393577343860780) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717199) (lf 1044909887320358920) (lf 131405532717199) (lf 131405532717199)) (node (lf 1711436586065756268) (lf 1044949475376562256) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 44531361882121) (lf 711647914283483152) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061900174174208146) (lf 954875276826345536) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1007691) (lf 936852085981970444) (lf 1007691) (lf 1007691)) (lf 3260711)) (node (node (lf 1946378259) (lf 837764092583575580) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 14161281080) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 103365234393126) (lf 7852564517) (lf 7852564517)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 109955995164700) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 86869874835486) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249747592) (lf 1099005866588143720) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449747505) (lf 801734195918815274) (lf 7449747505) (lf 7449747505))) (node (node (lf 42334217805837) (lf 102265521160250) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 918828890305691692) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448785) (lf 8560226073697495678984) (lf 5436448785) (lf 5436448785)) (lf 3252619)) (node (node (lf 720655664502898824) (lf 6862999522521609830416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103915996995733) (lf 112158642765900) (lf 103915996995733) (lf 103915996995733)) (node (lf 6241820749) (lf 846767998940528654) (lf 6241820749) (lf 6241820749)) (lf 3227955)) (node (node (lf 10478164980977407000588) (lf 102258876825628) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325087) (lf 1062965521542905892) (lf 12819325087) (lf 12819325087)) (node (lf 7449927719) (lf 127554087092272) (lf 7449927719) (lf 7449927719)) (lf 3309923))) (node (node (node (lf 13355786375) (lf 10939777052) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 774711503340535848) (lf 57728186064937) (lf 57728186064937)) (node (lf 42336231399437) (lf 7674485120582419595272) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 127555966140464) (lf 2007157) (lf 2007157))) (node (node (lf 7527046280383705464964) (lf 13087260736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040386703) (lf 98964368523316) (lf 16040386703) (lf 16040386703)) (node (lf 1990867) (lf 9002677717688710758412) (lf 1990867) (lf 1990867)) (lf 3244303)) (node (node (lf 1946329093) (lf 79173293441040) (lf 1946329093) (lf 1946329093)) (node (lf 12819259543) (lf 1062965519663857672) (lf 12819259543) (lf 12819259543)) (node (lf 843877) (lf 1062937482922655764) (lf 843877) (lf 843877)) (lf 3473729)) (node (node (lf 855771900802187414) (lf 109959484866588) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55530505183301) (lf 950373881993625642) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241449) (lf 130854501482606) (lf 15638241449) (lf 15638241449)) (lf 3342709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89619861569552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 756691607272882206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 116011630624824) (lf 15503794375) (lf 15503794375)) (node (lf 8389501035) (lf 103365099257892) (lf 8389501035) (lf 8389501035))) (node (node (lf 92918464454789) (lf 107212987924510) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550774955) (lf 900812292772921384) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 8560027915313891016712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1684415537856004198) (lf 936853181466918968) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 113810124955783) (lf 900799095143366672) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920815357093109794) (lf 7822338323837052616762) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 974871) (lf 8707628891700623392780) (lf 974871) (lf 974871)) (lf 3473695)) (node (node (lf 1237127) (lf 86869874556956) (lf 1237127) (lf 1237127)) (node (lf 105016045559987) (lf 950363984912433172) (lf 105016045559987) (lf 105016045559987)) (node (lf 1990851) (lf 8781587009179482718228) (lf 1990851) (lf 1990851)) (lf 3457357))) (node (node (node (lf 872488965) (lf 107213658325020) (lf 872488965) (lf 872488965)) (node (lf 10847144904496058220550) (lf 837756396404949022) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 1062965523287736382) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 91263223595046) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624254603) (lf 927848737702264884) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 918828887084367916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656526) (lf 103363220275208) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 69827243728959) (lf 1062977068025610344) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 10035389090457605750792) (lf 6862945479326081286160) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864371) (lf 113258019799104) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 1098981672567603212) (lf 1810643) (lf 1810643)) (lf 3162411)) (node (node (lf 2080595979) (lf 927836086473162780) (lf 2080595979) (lf 2080595979)) (node (lf 103916332548268) (lf 129756533358700) (lf 103916332548268) (lf 103916332548268)) (node (lf 15638241477) (lf 1071947981517602854) (lf 15638241477) (lf 15638241477)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 112155286855708) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 918821193724297246) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181295691) (lf 720652915320127496) (lf 7181295691) (lf 7181295691)) (node (lf 7047094321) (lf 936852087995236394) (lf 7047094321) (lf 7047094321))) (node (node (lf 81000834017453136398098442) (lf 112161125400640) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062952877763674276) (lf 927836089694666796) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912858316945) (lf 8707908112678497615880) (lf 114912858316945) (lf 114912858316945)) (lf 3514795)) (node (node (lf 936836693155217544) (lf 810727106085814288) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702322573461) (lf 116009215262728) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241755165) (lf 1062927584633159694) (lf 6241755165) (lf 6241755165)) (lf 3424565)) (node (node (lf 10551960965571011592206) (lf 954865381221548060) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 950357389050527782) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257831) (lf 1062947379332612146) (lf 15638257831) (lf 15638257831)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 810737553727979550) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 7822230227550390878248) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 846758102933078024) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329300565) (lf 936856480001851440) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1171471) (lf 112163273277516) (lf 1171471) (lf 1171471)) (node (lf 130853293572238) (lf 7822338320538517733428) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762974726248130400632900) (lf 87970325921804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3457297)) (node (node (lf 46732801187861) (lf 7822347307946563190800) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752142486) (lf 116011094343692) (lf 12752142486) (lf 12752142486)) (node (lf 876647) (lf 765693304271880212) (lf 876647) (lf 876647)) (lf 3178821)) (node (node (lf 10805829777) (lf 112158508154908) (lf 10805829777) (lf 10805829777)) (node (lf 117111747322053) (lf 1098994318964588586) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 1062957274937262148) (lf 1925227) (lf 1925227)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 878296495001272336) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 7527046288075924013086) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503777927) (lf 129756532932664) (lf 15503777927) (lf 15503777927)) (node (lf 7315497005) (lf 846774597486788644) (lf 7315497005) (lf 7315497005))) (node (node (lf 756683911430455428) (lf 107212987940894) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204227498123) (lf 918826691416653864) (lf 129204227498123) (lf 129204227498123)) (node (lf 8707854107422429315212) (lf 7674593206973476683784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523849851) (lf 1071971067906097208) (lf 8523849851) (lf 8523849851))) (node (node (lf 1187857) (lf 79173158928400) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 954865384040333370) (lf 12148170899) (lf 12148170899)) (node (lf 1630359) (lf 1062926485121531916) (lf 1630359) (lf 1630359)) (lf 3195173)) (node (node (lf 5973155849) (lf 92363272028188) (lf 5973155849) (lf 5973155849)) (node (lf 138001394393267) (lf 1062965520469164052) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 90170691354660) (lf 1876069) (lf 1876069)) (lf 3408207))) (node (node (node (lf 1409392645) (lf 107214463729692) (lf 1409392645) (lf 1409392645)) (node (lf 15503532199) (lf 7822257243650597011486) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147913) (lf 1062965523690389572) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943823) (lf 1062940778772693030) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 98964502642723) (lf 11476885643) (lf 11476885643)) (node (lf 11068532859376786243596) (lf 94566456229932) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523156041) (lf 855787292420718600) (lf 44535523156041) (lf 44535523156041)) (node (lf 14093884496544365527102) (lf 8707800059272789360708) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 114908697059469) (lf 756683910691487760) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638464533) (lf 8456732736) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728715) (lf 103364831592462) (lf 1728715) (lf 1728715)) (lf 3309867)) (node (node (lf 12550660251) (lf 837768490630152220) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 116009482977316) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1044928582776586282) (lf 15906676901) (lf 15906676901)) (lf 3473755))) (node (node (node (lf 7231862348606289805445) (lf 113254932701212) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 954849990743326750) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 7231754255613330292744) (lf 15772262603) (lf 15772262603)) (node (lf 1657385142991847472) (lf 12616925232) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112709673787531) (lf 113260637044800) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819194023) (lf 837768491032854580) (lf 12819194023) (lf 12819194023)) (node (lf 14027432137) (lf 6124958620587021942796) (lf 14027432137) (lf 14027432137)) (lf 3227913)) (node (node (lf 10134659219) (lf 7822257235954015617040) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 116007603929096) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 8707800029585975410702) (lf 14832804045) (lf 14832804045)) (lf 3359035)) (node (node (lf 86441664369572064459407374) (lf 112155286831132) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926222979120) (lf 1062965521677123622) (lf 175926222979120) (lf 175926222979120)) (node (lf 1071984270166769830) (lf 127554087092280) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3375473))) (node (node (node (lf 2751537159) (lf 86865713848350) (lf 2751537159) (lf 2751537159)) (node (lf 92919873962120) (lf 7379535391378320605224) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306155323595) (lf 765699906710355976) (lf 130306155323595) (lf 130306155323595)) (node (lf 13724904574675183108148) (lf 1071971067906097200) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87420906365067) (lf 113262784921678) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288703017) (lf 927840487741177908) (lf 3288703017) (lf 3288703017)) (node (lf 1098999269653364932) (lf 6125057699778824273932) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3424537)) (node (node (lf 116558232961156) (lf 954842294296150032) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953542185) (lf 950352989393338382) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 103364025516052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293509)) (node (node (lf 352291) (lf 116556554731548) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 116012436029488) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181262891) (lf 1062977066146562152) (lf 7181262891) (lf 7181262891)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 878304191582781456) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 774706005782396958) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 116011631607876) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233612) (lf 936852087592583204) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 900812294115631238) (lf 107213658521640) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8633913990596238000266) (lf 92367433465896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100948774286038799349235726) (lf 74770549178376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250171) (lf 936856487249707076) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175854089) (lf 6641539514444890226704) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602810945683) (lf 954873077803057216) (lf 133602810945683) (lf 133602810945683)) (node (lf 729161) (lf 936825693676175372) (lf 729161) (lf 729161)) (lf 3326245)) (node (node (lf 1261056277933637640) (lf 954855485616750620) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 138001260109995) (lf 116009618112550) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 1062939682751217700) (lf 7852630117) (lf 7852630117)) (lf 3539279))) (node (node (node (lf 4630683653) (lf 107214866432028) (lf 4630683653) (lf 4630683653)) (node (lf 1892519) (lf 918821190502973470) (lf 1892519) (lf 1892519)) (node (lf 128107132035209) (lf 1062965524495695952) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976913) (lf 1062952877293404198) (lf 7449976913) (lf 7449976913))) (node (node (lf 15944059559947) (lf 102258876825635) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460059277) (lf 900814491796176940) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523123217) (lf 1062952875280138248) (lf 44535523123217) (lf 44535523123217)) (node (lf 3187075) (lf 8781713142954398154832) (lf 3187075) (lf 3187075))) (node (node (lf 88520417976457) (lf 7527046280379342618640) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716797751741530132) (lf 109959619510344) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1663131) (lf 6125057700878335901710) (lf 1663131) (lf 1663131)) (lf 3211569)) (node (node (lf 1279038238836817932) (lf 927840484519739420) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705567) (lf 950363985986175012) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041038983332) (lf 12617777200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 8321785884) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 6862963506918730334248) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 6051171642093026263048) (lf 15772246155) (lf 15772246155)) (node (lf 16846332147) (lf 129749620293680) (lf 16846332147) (lf 16846332147))) (node (node (lf 112711552868493) (lf 116561319460928) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583339) (lf 900818886352961588) (lf 16040583339) (lf 16040583339)) (node (lf 941365585509941392) (lf 8781289767206029213708) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195149)) (node (node (lf 12013756563) (lf 918813493921579024) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 950363984107126792) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810641) (lf 87970862727188) (lf 1810641) (lf 1810641)) (lf 3350935)) (node (node (lf 88521357582479) (lf 8456241180) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 950357389318963242) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 107764757299268) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3482023))) (node (node (node (lf 2751602697) (lf 900827138461597726) (lf 2751602697) (lf 2751602697)) (node (lf 127554691580040) (lf 837761898123837480) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306155323589) (lf 882793497022201864) (lf 130306155323589) (lf 130306155323589)) (node (lf 134706483601589) (lf 103366038847538) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113809185431687) (lf 10939777148) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416572945) (lf 900822184887844922) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 7231862344203410636812) (lf 729159) (lf 729159)) (lf 3391773)) (node (node (lf 1237015) (lf 810734797835190300) (lf 1237015) (lf 1237015)) (node (lf 1405158271937314856) (lf 1071972719321268238) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1876163) (lf 936830091722686484) (lf 1876163) (lf 1876163)) (lf 3424585)) (node (node (lf 1400995) (lf 6641584558137745408030) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 950367285460631602) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726059) (lf 747687701855387684) (lf 15906726059) (lf 15906726059)) (lf 3539325))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 88255274414894044227608610) (lf 7600815249972386922526) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 1098994319501459506) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 846770199440212004) (lf 15772246187) (lf 15772246187))) (node (node (lf 92918464454791) (lf 86869740380190) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380184383522) (lf 92367298756648) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 121509793800333) (lf 846766899026231304) (lf 121509793800333) (lf 121509793800333)) (node (lf 1103514964915290292) (lf 129754989428792) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 113810124955787) (lf 810727101253779472) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 102263037624378) (lf 1466419) (lf 1466419)) (node (lf 778263) (lf 846767998806310924) (lf 778263) (lf 778263)) (lf 3359007)) (node (node (lf 1237139) (lf 927828389891653660) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957843482) (lf 950357387842568212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990891) (lf 1062952876085444628) (lf 1990891) (lf 1990891)) (lf 3342667))) (node (node (node (lf 1597587) (lf 89620801110044) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 7822230222052832739358) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 130856045215854) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307430383788) (lf 8781532974780047196196) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9597722763) (lf 107213926957100) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 7527109346167288709164) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 1062924286098276360) (lf 131405532684431) (lf 131405532684431)) (node (lf 1711436586065756252) (lf 1062963873886077008) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 44533509398541) (lf 711647914417700880) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 112158508154944) (lf 1482805) (lf 1482805)) (node (lf 614427) (lf 1044938477039058956) (lf 614427) (lf 614427)) (lf 3309863)) (node (node (lf 1946378251) (lf 94562295316508) (lf 1946378251) (lf 1946378251)) (node (lf 9224218816401005428890) (lf 12617777235) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6778560549) (lf 936839992696242214) (lf 6778560549) (lf 6778560549)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 109964249595932) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 900806795214782494) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249731208) (lf 1071986467847127148) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315726417) (lf 9002812842170206535722) (lf 7315726417) (lf 7315726417))) (node (node (lf 80999653353768227677749252) (lf 109962102112320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 918828890439909420) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416017) (lf 8707800026287440527368) (lf 5436416017) (lf 5436416017)) (lf 3285391)) (node (node (lf 936828446616682632) (lf 810727102059282448) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702859460787) (lf 954876379156611150) (lf 134702859460787) (lf 134702859460787)) (node (lf 8389369941) (lf 7231871352502177021966) (lf 8389369941) (lf 8389369941)) (lf 3277107)) (node (node (lf 1279072873654419468) (lf 900822184887795740) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564831) (lf 1071972720797663268) (lf 1564831) (lf 1564831)) (node (lf 108203214782563847118569510) (lf 129753110380592) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3342691))) (node (node (node (lf 10134610055) (lf 13087260700) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 6862999535715749363752) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 8781289765007005958152) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329415253) (lf 129754989428784) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 918828891648401546) (lf 109964250021960) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583311) (lf 98964502741044) (lf 16040583311) (lf 16040583311)) (node (lf 1728659) (lf 738678309214519308) (lf 1728659) (lf 1728659)) (lf 3293455)) (node (node (lf 3557007381) (lf 7822320286348798918672) (lf 3557007381) (lf 3557007381)) (node (lf 12013854871) (lf 1071972718918615048) (lf 12013854871) (lf 12013854871)) (node (lf 876645) (lf 1071944682177413140) (lf 876645) (lf 876645)) (lf 3506497)) (node (node (lf 855771900802187406) (lf 109959619084316) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 97926681079912863791333380) (lf 1044951123436044330) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474212521) (lf 134153036365940) (lf 128108474212521) (lf 128108474212521)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 79169333723152) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 6862963501421172195358) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 114354779979832) (lf 13490512007) (lf 13490512007)) (node (lf 7315693645) (lf 936838887815643172) (lf 7315693645) (lf 7315693645))) (node (node (lf 110510650499205) (lf 86869874597918) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234443) (lf 900812292907139112) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 8781388844198808289288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007273) (lf 1062953972912341048) (lf 2007273) (lf 2007273))) (node (node (lf 13892706439) (lf 918813493921284112) (lf 13892706439) (lf 13892706439)) (node (lf 11289920812058490978322) (lf 918836587021303866) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 103367511432038938879508502) (lf 103363488645132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3490079)) (node (node (lf 3825393673) (lf 774711497837576220) (lf 3825393673) (lf 3825393673)) (node (lf 105016045559979) (lf 950367283447365652) (lf 105016045559979) (lf 105016045559979)) (node (lf 1990819) (lf 747687708834709540) (lf 1990819) (lf 1990819)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 94568939094044) (lf 1409359877) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 7379535385880762466334) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 110514274869385) (lf 1071972722542493758) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735143) (lf 103365233475622) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 954862082686615587) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416805) (lf 927836086473326636) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071971074416623758) (lf 855758700152291336) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826975227967) (lf 1071984267280367720) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10035389090457605734408) (lf 756683906530738192) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 29140480991253) (lf 113258154016832) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810635) (lf 8707800028486463782924) (lf 1810635) (lf 1810635)) (lf 3195179)) (node (node (lf 3959676955) (lf 954857684640038940) (lf 3959676955) (lf 3959676955)) (node (lf 12685099188) (lf 130856044986478) (lf 12685099188) (lf 12685099188)) (node (lf 15638241445) (lf 93469226172458) (lf 15638241445) (lf 15638241445)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 112163272884252) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 918821193858514974) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214667) (lf 6051162634893771505672) (lf 5302214667) (lf 5302214667)) (node (lf 1657385143260479568) (lf 1044938479052324906) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 81000834017453136196747268) (lf 112155286855744) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062944631225090188) (lf 954857687324721196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448521) (lf 8781695088973470040072) (lf 14027448521) (lf 14027448521)) (lf 3547567)) (node (node (lf 1204243) (lf 810727106220032016) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 950349690455752712) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369885) (lf 936852086116188174) (lf 8389369885) (lf 8389369885)) (lf 3178809)) (node (node (lf 10551960982613777399830) (lf 102262903357468) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 116009617260582) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911047) (lf 12617777208) (lf 16040911047) (lf 16040911047)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 837756396002107422) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 810740300225347624) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 7231790284410349322248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727329300533) (lf 1044942872669356080) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 43432789811215) (lf 112163273293900) (lf 43432789811215) (lf 43432789811215)) (node (lf 130854635782286) (lf 918833288486420532) (lf 130854635782286) (lf 130854635782286)) (node (lf 102762089264516544363790356) (lf 103364831576076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3490065)) (node (node (lf 117110136283283) (lf 927820696397660176) (lf 117110136283283) (lf 117110136283283)) (node (lf 11946737814) (lf 950340894765252622) (lf 11946737814) (lf 11946737814)) (node (lf 942183) (lf 846770198366470164) (lf 942183) (lf 942183)) (lf 3195205)) (node (node (lf 10805821584) (lf 112158642372636) (lf 10805821584) (lf 10805821584)) (node (lf 125907840344261) (lf 14160429104) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 1044949473497514064) (lf 7449976939) (lf 7449976939)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 878300893047848976) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 7600833264370896437278) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 130856044576824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792233005) (lf 103365099323428) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900799099506311300) (lf 774711505823563816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550758539) (lf 927833890537193512) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 8560036922513145774088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389615675) (lf 1062977062656868408) (lf 8389615675) (lf 8389615675))) (node (node (lf 9346855575561) (lf 79173293146128) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 102263038115898) (lf 16308936883) (lf 16308936883)) (node (lf 14094483606) (lf 801717703244398604) (lf 14094483606) (lf 14094483606)) (lf 3227941)) (node (node (lf 1261038683465875464) (lf 900812289282998300) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 103916399583387) (lf 1071972719723921428) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 103365100175396) (lf 7852597349) (lf 7852597349)) (lf 3440975))) (node (node (node (lf 2483134469) (lf 102258473984028) (lf 2483134469) (lf 2483134469)) (node (lf 11342766215) (lf 837756400431480862) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035269) (lf 1071972722945146948) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911055) (lf 103365233541158) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 98966986276916) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059301) (lf 7527172396562072010796) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465229) (lf 882808890184990728) (lf 5436465229) (lf 5436465229)) (node (lf 14093884494345342271550) (lf 8781587035567761784900) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88520417992841) (lf 6641602564839673528336) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325255864357) (lf 918844283602698312) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056403) (lf 936836692953399310) (lf 2056403) (lf 2056403)) (lf 3326251)) (node (node (lf 12550627475) (lf 98960341893148) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 950357388916310052) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443547845) (lf 1062942981286101034) (lf 16443547845) (lf 16443547845)) (lf 3490139))) (node (node (node (lf 1105927) (lf 113262784528412) (lf 1105927) (lf 1105927)) (node (lf 31339370061861) (lf 954849990877544478) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758980235) (lf 7674476113383164837896) (lf 13758980235) (lf 13758980235)) (node (lf 1657384043480219696) (lf 104457765847088) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 112711552835723) (lf 113254932701248) (lf 112711552835723) (lf 112711552835723)) (node (lf 11476983951) (lf 7822257255745224917044) (lf 11476983951) (lf 11476983951)) (node (lf 114912724066449) (lf 639588116121894924) (lf 114912724066449) (lf 114912724066449)) (lf 3293449)) (node (node (lf 10403094675) (lf 837748703850086416) (lf 10403094675) (lf 10403094675)) (node (lf 846776247694688404) (lf 950357387037261832) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778319) (lf 8781587005880947834894) (lf 778319) (lf 778319)) (lf 3391803)) (node (node (lf 88521357615255) (lf 113254932676636) (lf 88521357615255) (lf 88521357615255)) (node (lf 565315) (lf 1071972720931880998) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 129753110380600) (lf 1908841) (lf 1908841)) (lf 3408241))) (node (node (node (lf 4899020807) (lf 89620801388574) (lf 4899020807) (lf 4899020807)) (node (lf 127554691580068) (lf 7527109343968265453608) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871749) (lf 87970057420808) (lf 130305886871749) (lf 130305886871749)) (node (lf 13724936101521842143284) (lf 1062977062656868400) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 9731956875) (lf 116556688949283) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605713) (lf 954862085371232308) (lf 35737416605713) (lf 35737416605713)) (node (lf 990909030104334484) (lf 6272631652368769122316) (lf 990909030104334484) (lf 990909030104334484)) (lf 3490073)) (node (node (lf 116560313360530) (lf 79173293932560) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362543157) (lf 950357387439915022) (lf 4362543157) (lf 4362543157)) (node (lf 1892581) (lf 936830091722620948) (lf 1892581) (lf 1892581)) (lf 3342661)) (node (node (lf 417827) (lf 116556688949276) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 127557509644336) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040960235) (lf 1071986464424575084) (lf 16040960235) (lf 16040960235)) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 89619861864464) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 6862999530218191224862) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 114361826435152) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833233580) (lf 1044938478649671716) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 900812294115631236) (lf 927848736896958504) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1417261) (lf 810742495222071340) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 103363220209672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138004951548090) (lf 1044942878306795588) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 44531361898505) (lf 6862900443329807499280) (lf 44531361898505) (lf 44531361898505)) (node (lf 12550824083) (lf 109959484866624) (lf 12550824083) (lf 12550824083)) (node (lf 1007709) (lf 1062926485121597452) (lf 1007709) (lf 1007709)) (lf 3162407)) (node (node (lf 1261056277933621256) (lf 92367298560028) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 7010609527555859234970) (lf 116009886548010) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 1071946882005975076) (lf 7315693637) (lf 7315693637)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 10939269148) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 927828389891932190) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249747652) (lf 1071972723750453328) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976881) (lf 8560226090190170095654) (lf 7449976881) (lf 7449976881))) (node (node (lf 24740957921293) (lf 102265520652346) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884139) (lf 900814491930394668) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436465169) (lf 1071960074534895624) (lf 5436465169) (lf 5436465169)) (node (lf 3195139) (lf 8781713156148537688168) (lf 3195139) (lf 3195139))) (node (node (lf 114908697043081) (lf 7600833256674315042832) (lf 114908697043081) (lf 114908697043081)) (node (lf 11363716796102272647188) (lf 7822347340931912024140) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2056347) (lf 7231862345302922264590) (lf 2056347) (lf 2056347)) (lf 3309873)) (node (node (lf 10478164980977407000588) (lf 954862082686615580) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1432179870104240158) (lf 950367284521107492) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1892455) (lf 104464342564912) (lf 1892455) (lf 1892455)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 10939760668) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 774711499179786280) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 6124958618387998687240) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662515) (lf 104466221613104) (lf 16443662515) (lf 16443662515))) (node (node (lf 112711552835717) (lf 10939760704) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040419471) (lf 918833285130879028) (lf 16040419471) (lf 16040419471)) (node (lf 696403) (lf 6567707499954620760076) (lf 696403) (lf 696403)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 927820693310537744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 950367282642059272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810593) (lf 103364831641620) (lf 1810593) (lf 1810593)) (lf 3375425)) (node (node (lf 105014166282383) (lf 918844280247222300) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 116009885696042) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 114361827065936) (lf 15638257865) (lf 15638257865)) (lf 3506545))) (node (node (node (lf 4899086345) (lf 918841536971112478) (lf 4899086345) (lf 4899086345)) (node (lf 127554691563656) (lf 900812289283194920) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912724033677) (lf 936836692550746120) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547861) (lf 1098981675117740082) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671497359) (lf 13087260796) (lf 10671497359) (lf 10671497359)) (node (lf 4362477609) (lf 918836583665762362) (lf 4362477609) (lf 4362477609)) (node (lf 974937) (lf 7674584201973245181964) (lf 974937) (lf 974937)) (lf 3440925)) (node (node (lf 188435) (lf 837756396002066460) (lf 188435) (lf 188435)) (node (lf 1531963) (lf 950349691261059092) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 1044916484390191124) (lf 1876131) (lf 1876131)) (lf 3457353)) (node (node (lf 1466531) (lf 6862945487022662680606) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 950373882530496562) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 846768000416923684) (lf 16846282987) (lf 16846282987)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p34039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e45b080ab01d212241cb4f61853e3d8c6388ca303f23d8466382b1054a315c64d804b01560894074834319560d44665846101563be40fc8b611e863d946618397890e11e41cb860301593d8614f8f6318e23be40fc8f6118ae012c11283510686332c655862708c212246618f431ec93d9e1ed8405891210127b2c3d70b4613ac1f54f6383f2013c1a782249ec30a7c65182a31e76326a242c48508ee150279dc5fd0c3d1d1e77c8ca303f21d1c14f8f0719860f5c7b18221043e00ac025804f18ae31c415182b11936331c65c8f3b0bfa0d446558ccb0c4a168c2758f609ec71d1c14f8f0719860f5c77c8ca30b2a16d42dc8cc719960ac41528c57193632e40258f2b01560d3c1a18c71195603a4275803d1ec311847a183ea8e8f1d1c65c4f578fda1d0237cc19d0d9f1b3c37c4f5585ba33227a9c53b09253d3e3a287e70e613cde1ed84049e6717242f54f278ee61f8e3e987e29dfb0b8c66047478e8e332c65181f916c23bf41a78c7119623c9c02582c304423c1c2d78cc3198a13ac13284fb14c13c9e62b8f331e0e330c3a38ccb0b463bf41a78c7109d63be41a18cab0cb23c9c77e834f18e20d0c65581530e8e332c32c81f71df23cda7a1c1530cb207dc3b68f3d8d7a3cde3a0830e9e673bf41a78c71068632ac0a98747199619640fb8ef9056e0b1464d8cc70be2028c14487310d8a1d141874efd99463bf42d785b51e853cae0fc804b0586087277ec74719963d6466185a307ae07e410f8223056e0b0c162802b009e326c62b8cc718e207d405185f108da13ac14483eb0e5a1fb43b64efb8fde1cf23a3c5b903f23bec3a34ef99e563be47aa4efb9e6e3d4a77cc3271dfa07e47998223009e31c40258c5700563cac14f8f5919860f5c79e85a319720adc1628c9b198e3be4051846d05123c4c77d4f338b6a3cca7a1ccc51e6319246634f2b9dfa0c9c0fc821f0b6a3d5a77ecf3d1e560dfc19381f91e6232c47a78cab1dfa332c19c8f429dfb07e477e4f4398e2013c0ac82250af60c92798ccb11e623cd679b8cc69e633cd465583271e62332c19c8f4318e13cc67988ca29e6b3cf414f8f3f1e56326c65c82c318ae028c1628cc7070233046518f35193617c41208c9505121cbc3608721045608a42e2805d19923d7e1738c649ebb1fb438f4f3d83ea326c79f81f7195607d479e8c9a9e570c9c65181f91e563d7414f821f043a16d40258cc70562315a7aec3271e5607e47ae85b51e6e087a7aec3271e563d6466183d703f2331c7a98ccb0b3a3be47ab8f3f19363ccc111802b0096013c62b8c71014611b477d8f1305153cce6638f3319453d6e62b82c319713d660fc80530b76088a7abccc7064e328c0fc821f1e6716bc7994ef9998e0c9c65181f90bde17c46648c9b1e7e3c1c10e8cc30096315c24882df08da3be2795cf2b195632c41968f4f1eab32e466582c51ea7331c65186490d1e3312391c6c50e451f1e2ba86cb0f8d3d4602582249e9f0c9c0fc832b065a31c4665804f0b7208927a6c2a51dff3bfc64d4f4b8be20a1a7a4c3c919613d1e30e8f458bf217ec2a04f39853e3ce46514f2b9e5631c41938f4382b2013c0b94f41831a0dc2795cf2b19363cf479fc2b719713cf619381f91e7a15e42bd8cb907220c94010829c9e7b0c9c0fc82250022004c77f83250b0e0a7279dc04b18ae004465181f9056232e46638f1987223c6279bc2c519713cae7958f3719613ce6797828718ae17c41638cc69e6f328c19c8cb919960b146638f319e623cd61378f338c923312798c68f04f93cae65883391e56332a797c0a305460a12795c241064e328c0fc85b90cbe089400b802b0096014c62b8cc301460a8c142872d0e5e1af436087211e563cb61188c949e570f5c11585650b7e171477d8593199211b42fb8cc69e531c843f7872e9e2b0e0478a8caa9e4f1af43f086748e8f087c1a88cb88617054c18546c78d8e1d1a792c37d0e823c8e3f6874e9e433c4c36d4f1f87b6014c2dd84009e3b13a42758cc31e370f6c02985bb08053c662fe829c9e2f07cc1154f15868632e2789c7ed0e593c462fe86209e1f1c843f787429e1b07dc24bc005061d124624b852f09211b863dd86e09e171b7c3b8c7e70ee13c2632f83249e0f07e402985bb04413c163f387169e07168401d820c9e03181c05b829c9dff0e4465c4efd8b72197c192801304493bee36d876d019e05b41f547c18d8a1f042ba4ef998ae31940a3811912793bde2a885628c47188c2bc86269deb07d402e822c9de720043834ee380b63b8a3bfc7dd0efd3bc626d85629ddf138428b4eed8996114c2554eeb885a145a74bceeb0c9a192c74b4eeb9cb6191c72e4ee98bfe18e2773c69d0d36164a772cec503d606cc0144ee38b8608ba770c3db09e616dc20245ff8c0217fc2a04edf8fea1e8276ec54909de06fc76dc7a31db31fac37f479b88b612c2366c6cd0f353b5e28685070d653b562058453099212aa769c4cf1da3102c2574ecf8816133c2554ecd8e0e20043784ecb8d663b2638787bd100d3b1e0d483848743181c2a04397816a0a741cc8540816b0e5c05a829c873f0e8429f839e9d8b06140d881ea8bcf084c2f382769d870c0c26280c102553b060da81e4815b3324663863f194502a605480ad0a8133f60f8820898ab33f401b803118a933f667e802d1911) (ReplayFast.packedGroup 6 0xa0c362c009191607c41028207005600fc01d80370b4216946618c7118ae331c66584891dc103ae3a88c9501d63c243f28f3d0e261fb4396871f196200246458ca304ae07c47b0822b0452326c2b686c48ea31d4466080eb1e121f9479e87130fda1cb40048c8b03e20b5417182e11e72326a3f2cca3126e32e23a8ccb119460f2407581ff0ea2326c16b82d918ca1f9462b8eff9df602b23f2c0eb1e1232c40048c8b1946095c3f24efb8bfa02ac160829c8ea332c465183c901d63c240048c8b04ae0a8479e87150fde1d441be47e5855a046479e873d860a0a1e77d871481d73bfc65c80eb1982328c0048c8b054232c41e4837f04ae07c45b0839507260a1c79e87130e2a1fb43f7872d0e7a3cbc7a5830518ae331c08a8f150592039a143cca30012322c1508cb104ae07c45b08327066a0cdc6388ccb0fca3cfc10487130fda1cb47978f4b050e315c66385ed1e2a0b247a8c5b10c493cfe0048c8b16c23d4279eccb9196200246458ca304ae3cf479f40eb871a32e2073c0e7002203aa7a8c5a70b42330c6638051090a3b8279fc009191607c410382050b4a1f946654f3d8012322c0f88347068a332c63885a50076082a784ccb10012322c19a833718e2332c0ff8f089e733324632872f8be63cd2116c05d03e21cbc11685650ada081c78e8f348e5f07c438f87210fda1fbc389872f040e159c79a406780ce145a784c159069a3c2279ac0a505113cc62a884f89e5b17a43484f2387ae11b41f544798a8202a423c80e89e3b3c4c38947758f761dd278ccf5d0e253c5623d848b0a813c3e0ac804902e53bf620780289df30f5c27583e8926f07fc0048c8b053e0ab415082af18ae326c66380ab1e311f960048c8b005600fc01d8cc318e213cc0ac8178880b16c40048c8b005600fc01d8037198631c462b83db09e610123a7ccc90b8a17cc3a747cb8142046406347478012322c14f82a1053a326a3a1cca30d97095c65846bd80a213cc0bc4283865232c210bc0511dc1002665c874700120a0c1378cc519460b1479840098506085c64d81f9001217c42f98cc7199216d435e822500960b9449b46bd801215b465c83430e8632aa1cbc6cb0fc900263a3828304de331400485c11992328c0fc839705ca24dc02582250b6a3cc21cbc747050609bc66280090b82332477e87471962085c64d81f5072e090477c8ca307923c54143837d1e461cb2004ccb90d7a0d0c0048caa8d7b32c465186bd19820f241cb8ef9153d1d0e10b8c9b03ea3be41a7835118e2332c0a986591e7a1d0a35ec2830e8e09bc6628ca305c6190c66440098e8e0a0c1378cc5042e326c0fa8397069e0d446388ccb0cb2165c3a186bd0e5a1efc14480090ae91d0e3a3828304de33142cb82411df21f2c3f085dd0cea106478e46c18bee187a24bc1b9036e00a2141c217192a326c0fa8747048209f42d78497050632ac11587210d821cbc3a18cb91e1e085c64d81f5072e3be40fc8f6318e2054c18785730cb20a2466580a306a23d4462b4f0f842e326c7968f3e85071d1c1208cb1192a0a0c6608ef919460f2410b8c9b03ea125c11583ad9e1e1c7a141c28307591d3e0fa871f0e5a08b4362c00305110eb665c8343071a0eb2141c497042e325464d81f50e8e0904141822b042e326c66485f303ea0e5c39086c10e5e3cb41444283842e326c0fa874f1e723cd414186c49e6b085c64d81f50e9e3cd236ec7ef0db91d3e3a38497042e325464d82410e5e1b043908ef51ebd1b1610b8c9b03ea0e5c3624497892e085c64d874f1e5b028c7ad474f8e8e32542e28cc90ada085c64d81f5072e0904144872f0d821c84114805d18ca0b9c6608217193607d43a38241072e15b4144872d0d7a1d3c6588ef91e5a328a7aac6350b25125e64a85c5199215b43a38cb1042e326c0fa839704823be465184970096085462b893701460b9c1448cc10e5a0f24787c6bd0e9e0df224bc56f0e8e09f42d78217192a326c0fa82411df207e41128cb906863d8c6558c71092e054c0018f0e8d8b0a240528f5e892f085c64a8c9b03ea0e5c3a382411df215b42b782890e5e1cc436086c50e421d1424b82289e7f085c64d81f51e6b0e5c14485f11e693cb61e4837c9e1f0c3c78782288d771aec00642178e8e090477c8ca319623cfc7b782171e5a0f2465c8cc11ec60d441a18c71199632ac0a9865903ee3dc464a830f0e861b043908f5504553dc66588ca31e5a0f2416a8cc09e5b3cb466082dd1ee602b2796cf710d7a1c7c3a382411ec23cb27bac1f30b8a08aa7b8c73b1ee21d1c7b782171e7e0e5c65181f9114e3dcc66380ad0c92180c662829d0b92164c18d826f076a0daa7b9c7471ede085c79f8f3a9ee30e5c3a38241194602ac0588c5718ca04641824f6f9e7e32c41cb8ef9194607e47b785af044a012c49b82db19820f2454f493798ae0e5c77c8ca318ca051c08c89369edf1d1c7b6c23104f93dae0db83a29ed307cc1864f4d8d7e0032792c5b50c3d0e5e6588ca3072e16d46638cb9054a326c2bc829f03f20ac462b80ab053a0e3c6608f4d19560dfc2dc8ccb0e8e090477c862707923c921cbc39719713d562e28f549ec307cc11582290b8a017466482df18c9189e0fb865906190e5e14f8ca31ec631c47b0802b006a00f462b8cc30c4e331c15283971935189e2448626872f)) (q (ReplayFast.packedGroup 6 0xf8c27647ab90021eac28747698ed61da27d8c8050f331f743cc4faf80fe31e27d6c52703853eae03f819c9d830c0c1ea4cc782d2066a532c0c119e529767738a5c94c70ce40cc4a5f89ca150252ec3c107460e941908cc694b701fc05649fb80fe31da4c7c167038124a62858198912f01fc0cc475b82d23e2a10fc5af043d16560d18695077a07042ca875a8e1f040c76a456b94be263c53285590ad6297434c83b90352225c4fd81810eb6073c4008a630e1e1d7c3f8854f0f7a0f4435488070c7e1ad244bca5f0ad6297453283b9112e07b41d8892906060f1c72f4707860e0db22b5c89714be263c532855914b627ec1dd81a3030215840e78a630e0e1a542a788010c4a1d7c3f883c107a21aa4325856a94b7225c52f818b07860db41898a5b06ee07b41d9892906063952530c3c3036a3b9c1b6837103d60c4c1d982d70749225e52f898f14ca225c53186950a9e3b044fd83bb03461d6c40086fb038205840b48a611e6313847984ec194be29940c58ec114ba0ec41dc83c71bb51c463b587109f530c4c7d3c3c106d93e961c283071e113e8e6e78de7066e365a7d0c55309b2158a7cfc7eb0de91fce3fa87f30d511bde37b81ce8d8b1b143ff43cd8ebe0f32760c3c51d813e7602481731f37008407444fb89c213ea27cc4e10aaa13e27ccce83066a38727cbc4e109f13e561f684f49f2716a430f4f91889212527c7c0ed038602ec0a24f8d89c213d27c5c1a903813e260e08f878e2e1bca312c1a3030218940e74ecd9d9a066a7c2c1811dc13e0e1da83d0813f06242078516813b0274007809e9f030c0c1e84f7f8e0e20047bec75f07a13dee2e48f798b5217aa44bc89714c93dde33d86810b253dce0b4874389be1d0a7b8c313073d3dbe6e783c91b793d8634b86a69ebf06040e7475b8ab21d6a7adc18b03c91d6e38387ff0eb5225e4c78f5b112e297a7adc54f14c5225e531898f112e29741dc81a90cca1afc3f987fb0fea1ef43b08703079e07041bb816914b61a0c53047e58a9e1f927a8c7fb0f7a1c0c0e040f5836603d40f14b618a36137c5b04f4b90021ffa44bc89714c2137c332898f0a3615240b484f10f4e1ef43fd86bf14c53d261e1818b1e7f0c4c1b648998786226244bca630cca225c0d081b513f6263c2a787e514bd331e14c8592912f298c3418a5b0cfe331c332898f112e297a44cc18b1d81225e2a786bf0fee1fac3a687fb0f7a1c0c3f987f50ec2225a3f2c3bb0fc9225e44b889902ce0ddc0e0833d079e068c18383b513f60e8c0c58ee71e7b08f41b94f398a421a9a663ccc714c21a0c1d94f2f8d661ffc400875f079d3c561e083031b7d3c261e3836c9dff102c2224efb8fea1fca770c55b076e06bc0e74ccb8fee30ac2784cc789be19944c7854914ca05a453186950a3613c4662c7a70f7a1fec3534cc38c463306060861119e5326e2158c958f4231963fa877a98571fac3d14b6189e2066c49bc7a10fea1bca3f2c5590d2a1afc3f987f50e12200c3adc1cf0a1a1aca3a8c7a10fea1c223a3c54909be199428d81690e8713c43a0c7a30fd61bfc0e0472d8f7a1c3a38fc3b5039d1c5e3fa86fc8def0f3c365c7070d8b20043af46bf8d2a1a9a312c1c10e0e165640086fa8ad70584615816902ce298452d85510d0613e2104c03f041110162aa83ed09ed0efe22d8ece8733021438f87ed0da108ae2e98516816b161c2c5815d064902b60758cab0012322c0f88b61194602b4115829f05420abc1568c9b198e315c65c81fd0bfa3bec05580b507323c541c78c7100760cbc0a98743077e082c38987ed0e820c4432c8f5119950efe5b08ca30012322c11582af198e0a8464d8cb9053e07f42fe80b5055a315c77d83991e2a1654312438f809203a2184c2910b250a0e3de86f684570a0c1158115015a328c1c78cc10012322c658825707921b1438987ed0eb60efc0e481ef18fd0af605580e08507002464580eb050632aa115cca3071e33047a4822a850f3d5c389422b9962328c0758cab0012322c1948257060a0a1c36240ad8012322c65186cb194603ac65582bd18ae002464582ad0e5a328c1c78cc101d632ac1c08c9b04560b5c63282bd18ae04640508009191600dc15682d9199232e438b87e70dbe032c056864308c217f415f8cc50b52188215ec38f198203ac6558381193608ac16c81fd06fe3bfa115c38f198203ac6558381193607f41bf8ca30012322c0f88c9504860af463282df19921714115871f0fda1c4c1848c571df6331c2d082af08090c260048c8b055a1d4465842bd994600246458c95048603ac655838f198232e41c08c9b06fe07c4076805d05e208a4301871f0e421fb43f787130d7e1d1c3628309057a315c01b80a1041215ac00642bd83fa02ac15e829c8e8f07f40048c8b055a1d1c0558c568ea303ac655800919160ca412286c48e9f14541b6438f871e1d0e004874319150e3e0758cab0012322c0f8838f192a0b5417182e11946326c6648c6505421cbc39887e70e2e1cb2202c0eb1956002464586c50662332c0f88209080a02b21c7c0eb19560024645875105060e3c64d800919161b14116871318ca1fb4173874e8ea30e3c64d800919160a84651438f8012322c0fe82dd194633242e28f170e3e1fb43898751055a0abc62b8cb9198e0e3c77d475181d632ac0048c8b0e5b) (ReplayFast.packedGroup 6 0x269c559854f09de138445188a70aa207b455a8a110fd2178c2ef868f1f2e3e340b083f51dd616540c68187154605cc0148ee7062606e4331854108ba164a3f4c445088e409420383e107da2abc556844b0c661f9e25b861108de126c3c987888fbb155c81d47d386ee401a2cac54f0b2918962ad86248fa315247b947c9865a3d0a3e2c4df1db91f0e2a7898e8413169c10447bf83e63cd23dec59f1e450c2e0fb830a8f77095477147b983e23c0a0e8c55b03a108a60f98228861f07dc187430d83ee0c32188c1f706210a260fa8288850b07d4142428b83ea0a2a1f3c3d707cd0fa61eb83e887d70f5c1f5420783e2081a106c1f1041912762ab849c89e3137c27844ed89be13b2359c5590d6507562ad81d4839b156c0e641d38ab6074a35ac5590d691ac62ac86b08d73156435c44a38aae128a250c5570941126e2ab849a893f155c24f420b83e2082a102c1f104091ebe3de87ae8f0b1ef43c246ef8f7a1bba381c7bd0e051e063de8780801b1f9c00646d58fce1b523a9c7e70ea51eb63f78f4c8edf1fbc3b747158fde1c523c6c7dd0f191ce63ee87388ddb1f7437645c78fd6171a287c7eb0a1d1cae3f5872a8e9b1fac3a647878fea1e1a3c5c7f50f151d2e3fa874a8ebb20043d6475590021d52361c75d0d851ede3ae87d08eef1d743bb46e78f761b9a36bc7bb0dad1a363e9868c8f6b1fb43da46bb8fda1aea346c7e90d19171e3e485c68aeb1f0c2ba47b58f7e15d23d9c7c50ae914ae3dc852a8f631ed429547af8f6e14aa3d6c7b10a551e1e3d9852a8a1f1eb428747858f5e143a228c78508a11b0e3c38450801b1b0c0064ed98d3206bc76c504d8b8608be0f9822e839f156c0e74f958aaa3e5235bc5590d6d3d9601e8f648e5f07d4397422583f20892111c1f904450ff61ed83fc88070f6c201466389ca198a0afc4e702bd08860fc8220843b07e410e44f789c213da22fc3df08bd0ffe1ed83fe88030f6c200441787ba105a14ec1fd0539322e0048c8a995703ac655432583fe0c927e4c3c31f913c060fe8f00a0970fc4247504982063bb2823c04701354116023848ea087062c1e381eaa083188c3088dd6a07f0c5c2c9503d881a145a81dc1cd0a4e1272812c40b09a21112800caad155e1844225846e94c3114c24947a78316145a3d1c40b0a2d1e8619c833b1c2d1bf63ab870889eb1544270868f09ea3bbc2d6900089df2acc2a78ab109be1e8428d8169156a156434a8ccb153e40942b087a71422068c0c0859515460c4c31281c1076a1bf437f874f0fea1fac37987a3033213bc03983e108811e9e3d0856b15662ac455a85590d2a40942af85610f4e199434885e30bbe228c45381ed031624e4530830100fa0ec45f88c9f206f10d428b47a78a36332c54f816909be153c278879f0f4e1e8c40087bd0fd61ec43fd86ff0d4637b4305861115462ab418990370346284481cc3c303160db281bc52b037e112405d8492999719c466550258f422acc81a8aad0c46408c3088ef109b614bc8128df0a047408c2b550358aa613542b150219bda2a8a7fbcded15463f861e18f3e9bdb153c7c547a195622aac28c84df1566153c2b581690106176c6f68fe10fea1bf43d087b309de0f841f18aad0aa6158455a85590d2a3fdc0d18a1103da24e404e8301098e328a7fbc52b037e112405d848e9fc31dec37981990a1606042148a11098e3f826f6c56b1556176c0418ab11566229c6f68aad1f4224e404e830118ed1d0e33887429bdb118430883e30c4637d48108dec8efb19547fb877ca0671fec3c7c7bd0f1d332e26f854f199540c67f287fa98cb31943c5502f83460702816c5af0bd540ae34a854f0d4d40a62eb869099971a9c0b68cca992b325421250278aa215ac77b8ef109aa408e49c8301204540967f384b7155d408e49c8ab3155a188c073861101823452810c5ad07f91d0e2a78742a03f3e240cb501d88a6154c265848c9ebf156c7af475b8a921d6a10fc1f9043d10ce28b84330139406e7cf819ca03305847cb50178fd61df23b5c4df02d23e2c76d84ee87970f2c7ed819c8e0b1dac38250158a9205a40cb8f871f151ffe40085590ffe1aca3a2c7e70e89404e27f8ecaa0230304678500f8f261de2806c0db0051402e0888ed0a013137c277500782ce40167ee83d4a007145c800c5cb0bd53ef62ad8fbc9fff1d7c1ea4ffd8e2e1d827fdc5491fa53fe620484289fef1fac3ec4ff585fe0f4a7f9c5cb0a2d3fc60b681c08e8705b43a146c9801a1eec3644fef8b52164a7f6c18103351c7e2ad871e9fd706e47f4c4570a811c7e286871f06d91bae38b86ea9fcf040c7674fe58f7a1e9a3c9c8010f253f8e2e48638833f01040704197833e14040cb4fe183da24e27efc5290a3e07027eec19b1fb73e7c3b14f9589c23e527ecc0c1097204aa202c4e108091f6e3ee87da9faf0bfc1ea4fd583420702663c51b198d3f4e0b481c08def156c37b46cb876e06041e786cb1dc13f4677d87609f9f153c0b3898f1f0e066a76cc3bd1d97156476546f58dea3b640df4f2f8ab23cba7e6c16103313f2e0b8816f00513f260c58fc7836a07aa7e2c1a9131d3f0e22985409f831c0c3de87fa9d973b2c0e74fbf8a6214cc1d14fbd839e3eee36583d29f731b141e84fb782c207027adc5331eb53ed634b8cc48eaf1fd43ab4fb389be))) (q (q (ReplayFast.packedGroup 6 0x269c07a8c65156a2a7c55888a789c2229a54fcab30d2a2aac28e89a719962a7c0c58fe101ea0ec46108d85199e1fae02180968c5b24e455684c5134e2acc49c8aad01ce188c06086111a5d11764d38ab301ea11746328ab51fee2ac431687eb080a3e54070868320e700840b94ff78d2a153c22e851b19962a7c0c58f2d0cca13c43d487051fed229e66788a68c5b02441fa862ca0e30104247506f8e161e5c3ee506d8a16109a835c019012d41a63058652a033199480c44a58bfe129422f5067822e127282ec1110955229e7818096914716c434847f58b62187a38fc4550a8103d638f8aad01ea117426084b715563254557477f831a1fd238fcfa10efe2abc22981ed1422269c07a84b31146229c559905d017604cc06a80db1dda12b428a84130c5200a42a781a318ca06fc55a86fb0d2a16547798f4b0d622a8c18f871ea0bb114c2a98493091e16cc30f85f72083040c256477f83da28444d381a3030203d425d8aab0efe417407681cd0e123b7c820477f88ba024c0f68a11134e068c07a84b3017611743bf8c650c5a2ac41f0851b0f89417607a84bb1556117404984b3028d410622e809301ea12cc3bf8c650c5a2ac41f08ab30a36151c80450258302068c0e64f4d836a2a8a64ac0930bd24092632c1691562155432d47a587c64024237878d0f49263e2a283e3192a4022366c49b0c9e1b343ef441b884a319423740f5931e134c55784d9155a136c20d845d1146229c55986230c22419c6b28f4d02fa060450880f52082063c82e8087011a04e4014815703c53d3655986110a962aac204851d089641a455a81990c663d3437850698812112c55a863309361e543c9878b0faa11bc210864ea0cf269c0b48ab10aa2196a832c1850051418e34a86b2a0c33f7c353505f8c22194a6b0c3e31ac141765568ab30c4618446405041955a4104559505b8fee1a9a4c7c41b1f42263c5595059a052109282bc5b7080132ae655832919154156314905388a612a20afc18502bd13d62a68169198e0f8c27a50518d921eca827c0eb00120d62823c5ad080140ee31d849aa04f153c7b04937926e0662811c62904620bc2803c23106e108de11b8f40a003014c2dd82248fdf112c24d47e9869209bc1b7441b8ac2106a3d8c7170f85106e3d8841b134e11743f7855103da196c50881a303022acc55a859515461fa4555851d03321bc43798ef30e2e073c3e183b5153e08c47b9c31306d51fa604985e90fd11ec62b087b09e9b1e4c24d4edd9f1a3e5c0b88400914b11bc29286a88f631ec455689a708361fbc22e85510cb62acc3118ab50c22362c45285e90d1e17944508f8c914b2ab430880731d721fa43488aab042e108475a48a180a210023d8c9a70f621fbe2a78ab28f63117420d8073134e155432d81ed1422068c0c08ab3156a165455187b10df607023d8cef3039e07341da80ed0462051c13a827d06d6036c2d783130449003600680ca8f5703fc7e4477f87da18b232dc16102ce3d347cb44f5926e402220dc41b134e2ac40b4851b08ba07b450881a303022acc55a81990e8616543788a9f15463bcc18981cf076a13be118836a8837269c55881690a92146c26f88a5114201cc20d8aad09de07b426d84d314222aac557855b034606041f18409089640243cf87a50f261d743d5877f0936196c21285d909e913be4d381690a92146c22e84ef20121e7c3d48ef30e0a07b450881a3030207340df868d81da02ec0a344ef87c20f8c3168aaa8837136403989a7156205a42a4851b09be11742a981ed1422156c0d1818115662ad434a84ef07c218b4555841b08421a34247848d0176182c0df86fb0e023bcc3d587db039e1abc327468d8892114c3d88aaf0f3218c6319849a89df068c2a490090f8a1e7c05d8ef309de0732316c5e9088d15d62d683fc89eb18c4319862d0d1a15d2006c00d0dbd13be076814688bb13d42b5845d127201f44d384ef060231dc813809c89eb117449c89a709de13d42599023098e12fc5558aaf07da3e54205868f087d13d62b089a709de15442b5845d127201f481180ad013a1fbc1f68405087e010c032809488bb269c27a856b09de2acc2a7845d1556020c76e851d0bb63dcc1f084d90c462ab43088df519021384667868f0136010c27d4edd9dba13d62b084f49ee712cc215877b0f16136426990009e9b1a0c54f4f438cca1a8a666c629095d13d62b5845d1556020c4d384ef199a04dc09e84f5097613045578aad1dda155422980651e47411c24744f5934e11742b58aab010633342778f230d1e13d479ac09b0086011c27d44f580c213d2791c56b08ba2aac2ed89a7156613bc7918555155a188c3088eb89e4715ac22e8aab134e020c66684ef09c2333c04d8f038086011c27b4ccf831a019428b4ccd8ad62aac2ed84ef015a12ec2608aaf155a33342aa88a3114e1a3c27a8f8d0a2a06340c383fb1dda03e40144ccd8aaa3294322864b199e33342fb861f0b623b8e1fc8f8c88bb136c22e8edd934e3bdc277498f955a188c3088df088bb136c22e4801809e13ea3f6c60b0d5111764d384ef09c22acc2b588a3114e117409b813d0112023c3f58aad0c4618442a887ef0fda12dc55783bf0f461fd60c380288fdb39cc3f68eb88fdf1a3c21d8f8c8fdb099474947eb8aaa0fb47ca8491091e16c422a861e88bb) (ReplayFast.packedGroup 6 0x46b6347835ca35716bc13991a9808a08828d3c6d70e3546961a2836ca307460c17451a3851e00a28d0c43d013108fe2c1823f0051467e031805f05d9433e14790cea33b3c143a2820d0ad20c3a7a7cf4f061d466e32c8153061d46662f88288a32f0164042519580be02528c9c23104e9464611a8276a21b4434063430d8e263d5c186518f851e02e28c6c3bd1511462e3918f16a31319643a2830ea2e7016c8b9518787020c328c2c0a50511460e2e88638a30317cc144517f822a038a8bec063005145ee188800b0f8d45e61dd8a7ca2ef017411751758bee18e28b9c5c5045d45c630c8592a2df017482647b78c661ad2394c7b70e5145b602f8112a2d700dc10251699e3a0a228b3c3351c4545961ac84f306ad032601c83e71e1603228b1c4391e3d45860518288a2bf04447e45145808204c48a2515d8b56172430186790b25456e2fb861ca2ab01848aa5159887616b40238402a2af343c70682b31ccd45262f286909ed319647b44e91808e16b421d840099673a4c72c86491d2118862fe85b50576188264bc2b9009603a2648c13d0286123a646cc911c32380c1288c8c99233244122825d192d324665982471c713216642825b049e099c6414c85990a09841248c90990b45246424e4f9c9e387c1508e649a4f387c69382ad1cc94556021809a840f09241035153801e006c0ba51518b6a08828a7c0c1025d453670e8d25055a398a8a5c0a920e9452612a8dfa838f00840bc41bd837a14840e35147809a451605380e2a287013c02984f68cb7196c38451418a4a126a89fc55122773e3489d8f969bcb37843218de4a27b3e5c7c68159227701440b951398a6214cc1d25137851a0b3289ac515031212ac899c45b005144c625784ad0a2a44be29e81eaa25b012402684f6a25703dc07d8028a25302340438028a1f7012c87d50d7898a435a0f3c1b503cd03f620980fd0955449e2cd8cfd1e3208ba37ec6fd070907960d8818503c9449638e83e682bf06c40af5123851a0b42890c04101c5447e225849e9f5b3eb4238510f82d6443a88ec28d073d419631986b6a077062483246318982112c20486308f4b1304225903b0f49446e26d8444a233068c7af51158c22445288bc0c10a9a070a88ac6970d51444e30886a8a2231ebc3fd510f8a8e2d8284dc4092135331666284f0a21b3c1436f4fb58a36151c3388fb52121442e30b86a8a20b4414886910b1c81443615082ad1a15442e1538d0ea20b38348828e06a2130a841578e50a20f0aa47335105854633ea881c04f220316e41124ecd83023b347af50ff80a23cda84dc07f213510c62188516a1fb12ac17384a8a1eb43d46f350fb8b6a0b1c11250f987c6402287bd0310d7d43d66e583311b2d43ce14683a4a1e30a3416550ef8352153c0e150ed99a2316c0918d32a1d70dac1a48274a1d33e7c663417b9f1206620bbc17b002605da873c1111da9439603e901ea04703b481150e39df61c22870c32106261a1a86fc011012d195608c8654a1bb1d7437d50db80960382058c0b1005111463e08450a1b31cdc144460d8c1a414286bc61108e13c962fe8f24a1ab0f7c2a050d387c2123a868c231046e0dac18f8028a19f08ec01450cd80960892865c23104ed08ce1198274a19316c4863c5f70b25269e07789a7093d431614c83a4a18703bc0e650c18ee20f9a853c1af214d42fe30889aa8e3b1ddc38e50bd8f021fea85dc6330d2a3d2c22e86b501da0ed40f450b98346073a85bc4170a2d42d630583e1092942ce209810f1dd93f667ec863f08e142c628686b0a15f029c070427b846209ea856c40b0951418638b8efb20c142ae2928470a14301341ff50218a7a124a7eac0ef03a13d3620185b30925330e0f5810b820a042c0144ab5846601c2559c1111faa07aa558c3210cc52abe08881ea955b17942c94aab87c63ad2551c5bb1e6d284631984a1093e142c4d3c527039924e62eb865688bb3d2c3c986950c661ac428484a0885717dc31040f588ba03d449c842b098e131455590351559196e38b81be885711745598cc30aa640d4555842b15623bdc2658aaf0812117428e80f5127201fc4d3865b21362ad450886950c662a8c0cc86f10de61e4c7a58717214237b47a64aa38d2a269c22e850d0d62200c44c8717204110ae4d3816908ba40d4555851d01ea24e403f85530a9e158c2658aaf0812426c5088899154606a46f687d10dfe199480b8f9f185610aa661cab301ea24e44d3845d155a039c66150a98f32201435b4c9b87c6151464d9008a14f0ef47af442b89e240a421550a5809a100220ac4151ddd428e81886a2a143102431984a10d6a03b41da81e6a13f126c7d886b0a13b3c0c13f509b830203bc0cc906f9f3e41ba84cc6cf0ff9425e05380e4a12b199479650938316424a49bc93709e124a60b58937212110ae215842909d624a2849c3c703c942462a3816b0ce213c2847c50b033942360238096a11719fc1f98f8ca11302ec24a508788e21e3438050858bd21794200508380be025a3eec18101de1f7222ec56108b9420604b801b02e541fe24180e4a0fb1a54358507b830a145a83cc0470082124283bc3f1088141d602480e09fef11542c94fe1878e401a697c3170cc5319629286b0953f14a4359462d873a150222ec0f5127207bc316845d155601fc26380ad0aa6)) (q (ReplayFast.packedGroup 6 0x4c1601885a104154bde97b83cea607013c0bc530180e609f297fc2f907a145e61db9178a4670f0491952fd876e0eec4e852fb851a0ba27dbcfb71f2d4be60ff81fb06e54bde3b087171fbd4bd61db83bb16154bce0d186f6a5630c4c95852f18cca3cc2977c6451ba54bb610c82ca9f13152466381691f1149660c69258a3e702240c691f2a5d707fc0fe839ea5d305846f652e7881212d421352e58b6616c47c652e399e64b860248174a5bf024c8fd52dd8f3a1c440e652db9bda064421452d9851e3f2a96bcf871fd94b562d9861ea5a7153c30b86fd25a33f0435452cf936e4a2c4ca52cda3ea0b2a965c5810c3d4b262c5861ea58f0fec2474cc58a8e3312035c4d707da123a033c06b00cd4b1602f8028a58718a432852c185020bb27fec3d11ffa070a826c03104153d364fa89e507c627b278ccf4d091d081e1038f1920994afe02181748fc3136477b47b58f6a1f8237ec54d018a070a33ec67d0cc505460a881530df94af622984cd09254aee2cd820c8ad30c442b4820c9fab06bc7ea52b985ee0f4295bc0bf03854ac61e092b0a56b0be41ea52b38fe61d82958c3ab22394abe237927d0d454ab61fa8f03225a450c02a4f7f9efe073a955c6110a9e030426281c321571c04382878d0ffa42aa37ec6fd1dc14aa606e84909dfb0fb477e80890881487634b921d0d4d478e18180ef23c54a9e2658562a54b136c77b43f987f24772452c54b11494a8e3ed87f8a5430a3416750878182421c88b529f857203921fec5b307f94a762a5910a8dbf1c8c36f52919e3e4a4420046078c0e117a94dc281070d4a663eb865688e740cc2395297a4fa11ca94ac6110c2a2502949c40b099e110277ec3dd1df94a462d982cca51f1ba40964d579aae158469d528d8dd204aa945c23124014a268969056a50f16cc2d4843ea50b1b7436945759bd615d46f752838bae4892940c7870e11315e03f84c318ae1584626527f89a603f293ec3e10cca4772662c16b198949ee34a8697160d49e61078232a4ef112c42c43998f76016c1cc51fb846247ea93ac3cf0dee49ce3b085290fe549c636487269da31344768526f809648d2197ce171cfa0cbc6bd526d8a6a12c2926c5772499475e2c6858907be475a935c07d18ed2a8e0298aa2a4d3013c111438b83ea07dc1c55267809e48ea932c1590649415e79890572391498e30a82fb01863452930c5fd0539497e0fc81fd0595497610782caa3c347843fc525ba4a616cc2a0869d0c39411e21b9046a4b308ec1b9525795360c044ba525582b20db2929c5b30bf61872928c5b50445493e2fe861ca49b160430e524b81de12726facd65235637d2924c2c70c4535966b281911901491e1b58371030e0c92922c23b06e1490e0268f3686cb0d9428b524184620ba291fc57b0b0e187291ec4c51be148ee2da8224a473040c76840e581560392149c293074948de11c827ca46b16e41115233851a0bba918c5c10f8148be2058eeea45b0a34175522b821e00a2914c53d0955489e10c82d2a19f0bc486782eea44b083c86552238816263a910c98f0efd487e17f830312653b660c08ed8a43b3f441e84eff899e3bfa90dcddb0ac23a6290cc2ff05ee15aa90bd2051b75485617f82f90ad547fe8ff8dcea4273f441ea521187761bdc2948f2ea15742ac3545203a406375a907d2071bc542ae28f90aaa41b1844352520b9b7a48262b08e62a40f158475352058ac23962901c5611d2548061e08f72a3ff158474151fd84621dfc14782e8a3f7083c13a51f9853a15e411251f787ba138c28b51f581a6036401451f381f608ec8f54ab5881e2ad28f8c1ff03f60dba8f7c4e5064a0dba8f6ce611cd613ac6ba51eb881e01c242dc5ad1e6d216626f85450f0d183e42c885b00510f96260860f07ca11ba3cdc1090f3547a6444888d0051479e3198a3283cf0f140f351e5899e158a0f4c18b078e07a28b3c633096e194a87cc4d30ac53a5e2a290f88b0b16140fd81fd0b1618e41754cb39d2e32ca887c671221d44562a591149253146c49444a58a5e129264dc519193508fe0fd823ea2c30a8c8b04f69865a3da2103c59b040d441e19c9166a1230a8488346c387b21b0a3f2c1a30fc9325e0558c968413146c84841f183e208223dec0390f79440e1aa9102a28318cc8a086b4a3ab0e143ac87570e5a200c8ea51e39efe0742899c4af095a104c89951e18fb6195a252c0b30949332e032842f082d1f9e225854b0fcd1d0e3a185291995477e7438eb3066e3882662c671198947762a88f8ca3b70f7c1ee84d3020612aa8ecc3db07be154c26c848ca3af1a7c2a04ebb9d7239c431f8eba991b321464651d5835e474e1de86b323a314340e74fd5877a3f528e7c18b06e1473646883e311b9472e1d5820f06b1263e07c845b09551e96204854d0a3a0f8c0b49009131e1e7c3c987a4a147151c85184f0a0bf131482f51c98aa213da8e3c23107820dc28e2c3ab051a086c1654aad8bc22ab23e8c51b0fa11aae17d91c48d4b1a9428f86aaa38b184c32951c3a3561a428e0c711237f202435a4f67809a16cc7b34233810e08ca8dec23106dd46ee0ff81fd074d182630485928f7707cc3dd4287850e0c428dcc1fd053a16240145151809645428dbc5af009608828c5d18b0e6146d632c8310a3671b5439851b186a21a428d7c1af1ebd) (q (ReplayFast.packedGroup 6 0x4ed634184f8a76715240b481bea7631bac0de53afa2a61faa86ec5590a92137c0d4875b0d3243729d6cfcb1f2d4eae7e0902a9dfb182c6a547678c6a1372377c6ef0ecd135e0618cf280d74ea429e853309ae1014035815721f2035477e8fcaa75314f429984d707e2036c24752698b7249a29d3c1ff03f60daa9a6c599269908be2e285f3045d1efe7ae8f131dea15b43df4d599ab2354c2108c6698ab00cc62a53a58b5218729d1c55507da12320f2c10b05b607929d0c1611e614e7e180895ca73b485407a82f505f624ba965cceb022e31da884c5f122d24e02702c2ab1c0942462bb92caa09b16948264e8b83f607f41764e7d8776068c34a8f2f0a1a1bda703ce07221242447204e079c1a38841528e0683c706cc0f14dff84ba09446ff47a18f4235ea198c331065a0cdc70a43319c2e0cc473e47a18f423a2a149c029092e0a4a7f8c5491fe14a9e2c98ee70cf6475618d8662a0d300bc2cb842109d60fa483485dc9f5b153c0608d4b0ff61c0c3c78fac9d8f18cc25f869520be1f544bac7931e961fbc4b9c5090d6125b62a992a692c3153c98c4955872e2582498c699035e0ef48ea49238a9e4b72489c6971d8d128e28484a28e9308c41764397872e25ca2ced02702c20c1c332835c872f25d4498896d1246244c0a8c697076e06bc3f285950a9e47548e9815106664de432c87f10e92352c1cb859d0ce9252e1078aad04ed24c64aa897312ea25b449183bb1226068c3ff894b05fe24c24a5d1c7251605f44a5939b86ee1bda38fc71f0b254e66265931c9f4b0b441a782ce92db25d47d2895512e6244c0c583c31e7e252c8af91c712da24c431982ff272e1d7c7a5907d0a1a13fc3e94fa592ea0ee47d2880327313e964ba818b07721a643ab891303523e929ccc6990d6a18a4319896d078e0444898856103d14e5e1ba8fd6953f13fc54f53958a26139c29a81eb091a124c026810aa7271b2439a539187761adc7be538f8aa23c0c82b538d81ae3dbe06f80288acf3dbc6ed42878ace15cc143820c8c13138c27285350a6e1822793cd5f1bce0ce46e74a8b8b463c9a4b3ca8b010601f44b3538b8b5a100a8c2c5f123094e26233841f07cd3c9e2758ef91e4e19da9c3c4eb1df23c9c33a53859bb60e046d945698e623c143a28568a70716042f552438b5a490a9c0c2a90f714dfe15d91aaa6fb365c6de82431b494dee08d8ceaa6f3196418751a78066469c04246e7814a1cbc07986e70e694dde008828f04414dd6122820a845f08bc0018288a28f451c8a28440a6e704448985371877618927d5c51d1f554dbe0d881e2a51b03bc4d3928ca6db18442a786950c621fcc3ca410189a60402854c4b721514dae0ab81baa6d318cc9ab53679416184450251a7a34e07c2928c1ed1de1087692882d104394d9602282238b5e088a9b1c4e709c205e2934c35524d14d8602c802d022e02129afc5990f760f9c3b78720a2af3f2c7984cfba2ae33ea280c5010a1610a29aec51d0a16063c214535b84963c5a9acc605053939fe73f8e2306523a2a3ffc6950776068c7bf83d10a1a1ffa9abc7931e961ae2764c3bb0d2a1ad47648f5ea6ab151c9a2535386ee443a978c54f0e2e3bec6f692f11ec14d4637d87f11bda409c978c16125e14d3e27b8686a3f30d0c15b8391269e0c9401091f89c33018c136809a9c17382c70c824f1bf9455e9a89157055a34a29a8c2b3055e343a67dce2119f6455a85bc22b216d4b760b3862489933b540768303099143e60ab81729fb3037c07a4c6589c2139434346b98942127c2848c648203040487c81ed0a5e14cc255851503c507460e981d10a161434293852909463ec435c41cd889612e4077854d0182068c0e692dd0e121c343c586ed1fb14d3e009801107220adc14e858706494d3621083e6a697068c7bf534987760ddc1e7534781ce33ca9a2c1690c49436676a931105ca0b9c1b846c38d864362771c633160d269e3c98ef3134d2ad633f8ee28117022c55a525386ee1b2a87cc1ed21f1129629e84a4a2f711dc9294e978a323a5a868c3c121a107de0fb917aa2bb07f48ae5135830a44d227ac51b09e924de28d89368f4b12dc3d252d5a5aa123a9a1c5f709194d062f48442a67f0d2c32f8686a67b1a3c7b651d3835e3d2c779869923a54cee1dd86330d6d132609580bb09914ce61ba8e54a5bb03bc96e849e8b6f456402384030b6e1a4299bc40d087d1ffe3ff875e8d6f3bcc7a586b50d6e14a48e853358c524c7a999c5b90d0d4cc61689251059533ee1588cfa951724c403f8a8aa65f013c1124d4b8d2a1aa2531ca630339336e66d81231a951ed63da8672a65b1adc2849140a6571a5435a5329852e02e2993d12b028d1ece333866d0f654c960c081d2a4471344911529f80964a7a991c4570171435627190d4a64308ec900531f8206133498ec45309594c6e34b93198c261aa298bd28b15214c561fd84f6942303bc508522b809e09d2084c10924553d5617482ef047a3d52834c76f0f99269e07789a68993114c2649311092618a483449a7934e142c2505313842209d2988c453099242b252fc5931dce297a987c4110a2d42a631990a90fdd4c3631989d69e7b0f0479e530b82d213c23cbc015004a05ca291c46510b1143e26086310c66112c2048797213e148c28753099f3e3fb2983c5b31e6d) (ReplayFast.packedGroup 6 0x1a546a5863312ea1fc2509d1112229074631986b901de074249dc611098a3eb21cbc39701ea285c55b855314ca24ec5528a13157e158c25984cb127e2ae2552c0f5072e299449d8303142e2adc2a98abf0ac62af42658ab90c662a9434a83b912792aee9ab875e94cb0e5c50b8fa1156d285e1cb8a6514264f7450b4a65942e0e5c55e80f5157e0eec53284d3157218cc76481a3135129961cb8ef715764d544d44a17872e2af4308893b098a2afc7d689a883cf04440f3493f830203bc1dd86b903a524f67dc86b4872f40d407a839723ca158c77884b301ce188c5328a17127a0c0c6608ac1158e1ffc50a818b113242ec553875f07720f4249ec54f01ea188c49e9295127e250c9078d4b0c660ec41d987f127aa3d2448d4a6581ea26ac4d68905060626c476389b2942f039c07a8ac5136225040608ecd19da0ddc550928b1e5a372434187cc872f40d477a839701ea157450b8551159e05a45628a6515922b2c25b8d6300923e6c0ba4ac98816263c64a80e9242a01246ae4a659dea0e5c81a855d142e2b142a8852f0a5a299425b8fe7159529965678169158a188c6f88cf11ac611b46f590ff00a215dc2bc85e302ea37bc0aa87a30c71285e56280e71282131480843979dea03d481a86230aa2150c2ae8a1701ce2b243088a651be233cc1cb84690a36402461587f71a96250a564c0f50aa2150c5618169158e4dc47ad8a14942f3bd407a85510a8640d450b8ac302d22b1c9b893dd1429285e2ae8ef5206a188c2a8852f0c22378c6f883b1096e03d47f38acd11322b241dd8a169deb40d4311852f136226ac308855d247a24146f884b71fce26b2766d21519d538e644c8aa89c5b3d241d84aa591322a920e6c181039937260c58fe09b8b0ddc0b58fec912f147444b4dc181de12f4204818120de3eaa6dcd14322012b2650b877315910e861d083a89b5336a412f8d8e9b6b3e1c0cc4db185320ea26d7c043210136861de92dc9b273e1c6634d919c72096c7164c939bfe324a3e6c7cd1435356e03e901499d301f49474a8b8046009c0dd90d4934f020c0b48c9a8f9f03bc4d3928e8f9b2aa44d893cb159d1dce2a493448edf068c0c08fce8e53068c76643e9865a4de21c7d1b507d20a941c78d9288f3013423c47218b5a42921c7c38f07d20a946e08d5b07d20aac152829f0b763c1c7b18ceb1b7635743908dc30c8e371413986768e4311fc8b18677832231da1c7c3e9054a46d41c78d928ce7004c19245dd83ea029402c86ba871f0e3c1f482a51b8a17746ad83e9054a0a7c2d78f631b7606446ae45dd871e0fa415285dd18ee0a7c8d58dc48bbb46d41f482a51b250e3e1f482ab054a46d414f838f0832108420e85dd1b26013c6758c771b8604fc83580e08bbb0fa41528d5d07d20a948da8d93071e1074210859f07d20aac152860b0bba33a46e484eb19d631dc6e18dbb027e0ce49f184611eca1dcc3f186130ced17766ad83e9054a0d446e483e9054a36ec6ad834309d600f41c7841d0842167c1f482ab054a182c6758c771b8636e409f87c927c611841f5438f9ab60fa415582a5236a0a7c1c78d9319d6012c79593e1064e0d3c6e48a8b1ab90e3e1f491b5071e00cc120859f05560a946c98c7704da36446d085c30e523bd21c7cd5b07d20aac15291b5053e0e3c2b785c31b2633ac6d0804b04da4f846dd8c771b9219cc1938339065a35746dc815902e50e3e1208d5b0b3e0fa415582a5236a0a7c3908d9319d636440258c7727c2372483485dd1aba1f341a7838e8e430904390859f07d23bd46d787cd0f9e1dbc36b83e708c209041f482a5236a364c6d093eb04da04548cb8c769b5f09042cf85dc8e43167c9fb87209b230a7c6c98ceb1a6601149fc4d5b87d20a946de4a8b807a184c54546738b3e00cc9fa87730fc6184c3394c75807a3be21c7c76f071d0fa614f91b51b2236bc6d98c751ec616bc3248db4871f00cc21083e9269a13a4230817900420e3a63ad3fb18ea356c0c88db0a7f746d46c8829f235636d43248daea7f304c485751b5855e0aa46d74db782a646d2674c29f0b7243346db8ce8a7ef1dbc9fac61507cd4fbe9f78ceea7e713ac3e487bca7e336cc1538d968e531ca42ee53ef9bc60aac6d953ed99de0a8c6d953eba7c64fa614f8622a7cf0a7c07353e58832025a9f1c29f1b6e039c67453e186a244026dbcdb705620aac6d74db79b6e0a8c6e34ce999d633cc1528ce8a7bf013494950b7847642da9eec1ed279d14063b190171f3e14047d553db82163b929eccf0709f53d6e1e38f5aa7af4bc43b053d587761ada6f7cdf11bde18ec6f946b98e222024386879901de18cc35c4ed790061c2434c8ed71dc11c762d383e90e3a07c21e6c3bb0d6e0f329e9c50d27a313fc0ce53cf81fe07a29e6c3031ab94f2e2a48169076e18929e4d03b0a2d3df61dd91d31ef94f1e0d78f7ea78b102425e84a0a7871a6435a53c183463dfc1e8850d0ebe1d847a587171fbe1aca885c54f221540260b49008a53b06040d183bb1d9540ce81986a8a52f1c04382878d0ffa1aa43528525252d18b637e852925390e6e1cd862ca77f083c878530b8a924c2a82dcc2b0a52416a9dec16706ee4ef40de86ff0e2e3e7c3b0819702520f529dec127024a4eee1ea8fdb9fb6065a9dcc3e1084d4ab60b892aca76f02f435d876d07d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c726b3c51b2011355e2cf938891ff139c47f43eb8b4e0faa6aac2a5230934e615d8f24959709745654ce5866636da670c5f71f2531560398c5499bf146c9854c758b4631d255ac0451c312ac68ed8150894b14d42524607858e454205bc0b70c0d2a2e2aa8ab494233a2c867450f8ab2143a4a0c4bf142123fe28991ee91e7154494443eb807e0faa477c6b11f624f123c6c54d0f1a149c29292d1222d1e362a680c108e2421c3c685290ff21aa2476c3b7278d23ae0d192b691cf08f41b848d1808242ba45dc1691385225634d8ab0911b169c89281f090ff155498a487d90fa21fc707824f1c5121fe12482431ce121f671f8e3104b6380242bc5a3270d20f642b883d1c16092c1298e1090af215c6c8825704be38ca42bcdfd1bf60994701483d848609244a0483599c233941968cde904b1c8c114456599fa15948bb481d8832105a40bd11511e503c605080f10019205637d8ff090271a54969470d897a426a27bcf8d06aa13da0a8ccc102a2215c44a88290e1a22344098017004e007c49d887f03de220481a8175012e21f2386c5890afa22342a78a17102a21fa0a8c15111ca1c342a9815110ae234425b81510e1a154446e88410346215c2ab88e10d2a154c468844b10b2200c3ca86330fde142483e470d82a2330442b85890046160c00f86390c661c34089882101de12fc6ab470d8e1a0f6c1ef83dd096612dc25d856311a24054464470d8c662a2c42084e9002e009c0b481751acd05460a88cc110ae1624011857d003e1c34089882501de12fc47f881711de18743088d550ac234e240bc825002e007c40b84d511d6025c03f856118b5205e0f78d368e1b16242be870d11de20568ec8f9b1fad1c3625b870d09b62204766470d88c2005c2c480270afa23fc30e8867110205d430888bb1b1505461dd815110ae24fc386881d26761d7c9a492ff102e4ac440a470d90ae0eec8fb817d02a21c341dd90b9107a4cec3af92ff269220c495888348e1b18cc1ed83df07ba1c3438887991012419435a85090d2a450425984b7097623b44738fa10aa64056648844083a312fc0e846b9897e1ae2808cfff07a9403e2a58a169fff43a43b14c6983461f0a43ec87d1052221403f816918d13f862ed8ff891f70eac9df48bb82ce23ec45d4fd787b60f7c26c8fd58aa6123a7dcc1610cca3d826b3cd671f5b15846c64f9b81ba187a7b0c54f1bda1c143fe8f609eb71a641dc86331279284e34b85570896284a3f0c1ed0fc13cae8e4910323b93be61ed83dd00e601fc9a088c89deb39fc7ea48fb87b605840b48e3911f539fe388880911eb0ef43db4331866239fa0a8c8f502a2330443d4ced83da3e8247ac15110ae33b447a4ef18c661f9a766c86711f61e944754ced91c2155c0d7844b19da1c2485388e499db1a5c42c8a8b9102237247ac15111a207241bf84e3004e008c2a981bb23ad23ce34b854f21de37b43548035014623c60658f21233123662a38d4a8b1b0ee43db415190ae16341db8f850e22202446c81510f6e23fa0a8d3cb02a2220447d48d98b1a3e143888809076e219c3dbc6990f6d1636660858d002e009c011801f23d11ed61bb87b48b1b16346608881110916362c68cc11051163634b854709be16341bf85890d3e155c0d4875b0df61d742258cc110fe154c54548c386f63f5a440c3db002e009c8e491dd0d0605ca42bc8f511e6220446c88571cfa33b2456c51b1989220646c83db06ee22b444088f1113f1a0c8ee488191b23304440837b113e0ddc45685471186474c7be81af0fe23b2431f8d4a9c731a0c27d48c3a516230a6f7c27326c933b64408cc1831647da569c14101cd2b3e7a28f9295970cdc82647e788120f8c3f34ac98b724cfa562c5f122c12af608c8c4c957710241f1844b25ce403c24e47c783e617143e34ab78c6625d2554c16727752a966678f0301292a861818633097e4d5c7ff4a1b9b9207ba4d8c63315763b024a0c2451cb51ed698590090b461ed23e6c699127915d62ba89b101ea2a944a081ed1436068c6608ced03020dec1bb856b15424a2c3e68aa90d0647747c283b71efe1894796869107c21c2c388851f15a62af42eb901710124a7435a851d0a121914212493f897e24fa552c575022a26c46f781ee8aeb15d44a08aa501e915d64d880f5072e3e8456284c10c4610645698ab715922b2c08084d314363bdc6f88acf07c615d4324863b27212b2620486330c6242a43ce87990a1a1c4440290b90d6a286c34c8e38954b26c408a8397098e2b241818def14362b4c55b893f15962a9426586e9158a01fc8a74def81ea33b41bd8d639b9215aa55bcab707722aa2676cad31ac6286c67686f11f3e1e4c3b18def1d8225026f7c1ed02023e841cb8acb0c622b126b1c6cb03022aa455b92f299db33040cb807319da07b44a0807f00fa2af42b585e91dfe2b2c6b18ab7079e1d7c55c8ad29ac733040cb807300fe2af403e856b0bd23bfc56583b1097e47fa676c8990762373a660c16102ce05a45508acf159b1a0c7984ac99282158c2a98ac51362039c8084ac1822207a2552c94101ea0c0c8e98aa9154a0f0472b4abf878e4dca55ccf4b0f2618cc25f932c956f2b4c07a83bb14361eac44c915f1e9225042b08acb07660c0c25f8e62954b0dec1bb856b25162a82532c633076a24f250bc4b70c22) (ReplayFast.packedGroup 6 0x1ef42d7888d158623c6110804f11e12b0e1628bf0911b1ef40bc888d11e3340c5f7488d8f7a05e444680bb1f4922362d78221009e1b545c287c7817614b41f08535092a13842758ac3032211b460a46d5817614b41f08535092a13845b2834d169505e63de83e1017616bc003853509c214b415186d5092a1f1c4468b6508da05e41108ac3009e13ac5a5417996ca11b405d800701460b447d28343169605e45ab488d8176001c1518123111a0b447d2834315a623c40c88b9491e30a8c01c80a308da23c2569c0a3182a2e245fc846d02f1223605d852d07c214d424a84e1044215ac027826317120d3460a47c78daa001c15187bd0072028c2d7820f111a048c3e38c1508da2b1479080ca8f8f001c2d787bd0daa083c4468191000e16bc137820f111a09042d183d703f2139427187c70b92164c2f68ad317023d8c5e84ad380b645844128730911b02ec29683e10a6a125415184e116ca11b456184eb16963d8c5ad46d5800e0a8c3de85a307ae028c0fc803b0daa0904137888d0f8e05840c88d0d16ce17148c591808f8f09bc12080070546028c3e3834f172e2d2c6fe8b808f8f09bc12080070546028c61385f323021cdc5698b4b16a20d243e3865916ad2b4e15180a31bfa2f42446cb59182e37f45e746d583f200ec00382a30f7a22345698c090f7a001c15181f90076223456986d506922e2a36ac7bd03f200ec003888d05462b4c5a98b5b024600e40518327184e2fec8c08dfd0cb21cc45e887450daa17347868f79083202125a9c26316b52b4e1a782c517122d2c131856a911b0a8c01c83d7014622341a182c50ad62b4c1bd80f495a707d45ac8bf9182e01d40a99393230122360b087c19c1230223dec00703f246ac139829f111a1ef401d87c115a611842348c21087a49347bc4ad381463d943b68f132302309a3e0c7bd111a168c1eb8ad308d246ac14f8273000e028c0fa8b530be646043988b8b18420d2421e8bfb1ef219642df87c096d70b8405c4b5383f200ec6134ad38f7a46ac44682730072001c05181f900760a7c2d183d70b5e07d45c58c27069217cc5fd82890cb21cc43b887c107ce16fc3e4c4190bd51ef644691ab053e001c28987bd17160d243e447bd984a13ac05187bd0eda23fe7899198911b46ac1a182c50a261f261b785af03f2144c2e6860905870b8c1b641799eca1db43e48f1323323052003c4e1000e2ecc5f08179111a46ac6f7915905860b141a8834f06862f8c5b58be917da2f7c5c193f317b922360038bb317c21a4427284e10b720d44343417997be2d4c5f080071766380c27084e7009e0d3c0bc47e386860dba38cc4e109ce4c0a33ac5b90d210e3620c809c8077172401d4007800e2f7a1a6c4eb08da2b0a105c4211119001e0038be08077139427185a9218d001e5cf8bdb04ae0d341c68bcb09c2001c38c80631f36010409e8b83007619d414f82af01ce2fa423084831ece2f945f185a704161c6c3ba83e70832107404c827117cd19d609e838d17960104031825709c21f8c33a8be704e245642b5809917c60b2421e803f17d2119c5f246758cea19345f247e3871a2f2c0318041027a106404c827117ce2dd45f1841d17ca19d633a8f248e331c64003471d80b2047404247198e3238cc5c1471983222d4a33ac2c909062b4a003cbdb04ae23fc1a6838d179613845b58037055a0814389871b1eae1b5c38e8beb16a6048c7078419000e2f8c9c580511c05001e01b834d040a1c6c37087190fc61c4c7ab88ff0b4e06445c18353068a2fb45ee86590cea0f8c065800726f1383e0918085032200145c18353068a2fb49bc8bdc97d717345ed8b6b055a0804270827122b215ac5f182cf0b5217ac20c843d007e11a45f24b75808e138420185b31e491c765f38bdb11fe1c745a9819117060d4c348471d96d60e345e581fb0a7214d427184e109ce018c5f5871d17c6011c01480b9026e420c4aa8439024e2f9238ecb6b04ae0ab41c68bcb09c21c7420e8be50286255408c8b7497d73e6c5c18037069a095c15682050e361b841c68bcb02d21f2c5bacb7505ca190c5f548ff91fe2e0c5ed8257069a0e345e58e8b16a6383c270827114da05a44c84e0f97b62f9c3488e0f1e4b19245f44e8b91fe380e0c88b8291ff13840bb434d864e0cd419b832917062fb45ee868f17ce097c7018b6b09ce1af41a68be311fe2d4a701c04926c523fe7078be90d1e2f9c21082b31c050e361138f251d160c9c19488ff17c20e345ee4e8b9d161c4c7ae8f25048a3c5c11485c500ba2fac1738b74869b13842738043069a05e27cdc4e109ce4afa766c53509c214b478c83fe9d173b347454f25844e144c1b84ecd8b4a166c5f6868f17cd3a2e9ba802b007638fc5c14e418082138c27380a7258938fe27084e702e938ce27084e725c138265c5819116b534365a881911701340e5c2819116a90aae7338d0f0556390267bccf7055a0ac41518e0899ef33dc68182a11a1933de15282af19ed38a615682b11789386678f92691f19384628d90a29c1f16c46324c3588d630d26c4c5191f651b161e986c50d6926fe57b8a27137e1ffc57c47a18f42441c6b483371b11382e58f83e31661380e236803e9bfb17cc8b98f29051137ee0ac81749b6f152496e488d80664d7a01fc03f111936462a78d4a8e1b1474386471d807e)) (q (ReplayFast.packedGroup 6 0xa1e01b82a301460c9c2d082c5041907de0058179064e07dc1a1834705860c3c1858311050e30443258c14850f0a8c05186270e261c6c78986e123320a8c05184e1172a30f409380cb050e45640c88b6486170c2c620864b18710c2e14080bb059e07fc15180a309ca138c6598265061615ac2de82770ba2164c2f6831122d24aea188cbc50c962f02187c037006a2dfa185c1ff05460a0405d85390a6a138c27382650ad609dc13f8063008e00a417280b88587002c0fb834703fe05e4144c03b0d2107de0fb8c210c963092143c469186907de610800b02f207fc01d864d1845002e0bc800b170e2fec01a82a301460a040fb8bb706161c6c3708287018e0b0c5d14287854600d414080a303ee2edc185871b0dc21384288828705122ffc09380cb08c211ac601930707fa0054023803b08890c2e193862717f10a26143828101460a8c0fb832705120c2c2d9915a86172edc8848c02858b23fc3894289976e00d415180a3050202ec230847d059e300c9c0871b0dc203d418180ca850f2e8c14080a3054607dc5db8035064e2ff42d3820d0e261c6c3708775050e301c14480cb0587049c2b08bfe851311842368c030b62456a143c3d7174600d427084eb1eca0304234895517fe050c09d8b5716ee058c2ee41f786a22fe460381f717fa08b63de869083ef138478d81f703222d5a0fbc4e122b210e4600864d17fd05e600582a3014607dc1168179068630145e6828917f105e60058bfb045a07dc1a582a301460a042708bd1184e30a4604824b050e37f46118b5b02f2456460e422d83ee0a8c0518327045a2f1c5dc8bb10513460412585c5231508b61518037045a1c4c313830b040908b615180a31eba3c4c8c08c1717ae095c8b0856d1e2d07de00582a301460c9c0fb8b8b170e2e5c5c4834323020b0c5bf41f7801608b415180a3064e07dc144830f068e312460c82c517910c3e15180a3184e30245dd82c5a3020b0e78e862685130d2c1a18c2883ef002c11681fb0502139427184e1051607dc1a18c230b9a09bc2d781790c12164c60e8aa30c323c1a0fbc00b051600d411682a301460c9c14491810e623c143a98771058607dc5dc42c386c60a8c14080bb064e189c5e185cd177a0f2407a82cf0b5213841be824104c62d3c8ac8bbf0bd6106463a428983f60a8c05184e509c6305c5e38c430c4e17343898f13051217b42f885930b52311a145c66520510a1e3218c26845b0a8c0518281064e30145fd91810e623c145fc8627176e08b43218c00845b0d4460381fb0b9a09bc2d781790c122ff41628f0683ef1694106400b83ee002c10083070546028c1938b8906ba189c3898f5d1e2646045cb8311170207ec2e882c323322e520fbc00b006e0a8c051832702a607dc8c0919d0e6107de143800b03ee0a2c60b8381045a302c1738b78845b08b4185c243179d08b61518327045a2f3a145c28b050f002c01b820103ee0e0418382a301460c9c27284e30c4e0d74389871b1eba3c4c3709181050e07ec8cc82890bda0c2c1718baf188e16c42c985cd188619342b08c3e861707ec6178c2d0ba20b0e27284e321910a1e05182a323024664144856d26b62f5c5e98bd50b620a1c08c82e716e50a1e15180a3019611848ad400b864e15a40058b7f02a60a1c5d883e90d8e0c3c2b9856f22c23ca49ad428780162dfc2b4830706ba07dc1c08bbd05c62f1c1438191169d0a1e01a82a30146460439a86e1173607ec3328381177a0e0c14080bb0a7214d427184e109ce018c17080b916e200a408c87cb008e032c5df84691782050c3e88954801707dc1c0800b050e0c2c005828703ee0c1c193851306a20b0c1bf82a301462e5c62481530b2e0a248c487308b2f17c462382c507610fa6392873306234d6c2b69160801715a415180a3064e460439887450e46002c1888b8123361702188c24b1ee9002e05182a323021cd431481f70702002c10d8219062217348d883e8862307e4051828103ea02ec29c853509ca138c27084e70b26182430c82c5260e2e2c60d8c1d006a054c1eb86c900ae2dac014400b8016028c15191810e6a1cc4140856b1e0e0994131831123562d6c5af83510f7a2da2188c0a303ea0c9c5c98c23186600d40a9835106223112005c26f00160d441f4c6431845002e15180a323021cc42f981f50016190c622400b8e8a19641f4800b02a62e4c2cb92308ad30a8c0518327050e2ee414591810e621d145c48c0902a60d449bc8c18862319643a283d71e1a1b22185cc1b05c6309a145c1f70702302c1718c16850f0c1c142c51306dd07de15180a303ee0a145dc8b8918120d443f18c18850b07dc15180a3064e00dc142815317110a161438569051507de15180a3064e07dc39b830a83ef0c9c15180a303ee0a14389862717162dfc1a88737173219641938f69230e2e041718b8c850b3c4c14241f783ee0a8c0518327172e309c0a9888d178e189c3898f131eae0a2c2b98310911b0a8c051835118921f8e67287378d8e1ccc1424627806e095c10245c197a22f641a88bb083ef028c15191810e621d1478287370be60c9c3f18b8b0c4e2e4c13285c122d62dfc1a88b990b2e19640fb46278e8a0c9c347862717311f8e05182a323021cc43a2832706151ef60bc87bd04de144c3f18bf08f7b05e43de85af111a0a7c478488d82f2) (q (ReplayFast.packedGroup 6 0x2d7e5af8b0d1efa292c5a7cb4f13d52d7e5af8b63167f18cc59f4b63a2be292c3ff89ea95db0dec98b8aec96bf1a5449e4b4f969e2d5e9ee8954969f1a545a78b0d077237245488b5385fa0dec03e83d11e5e1d8c28684ff20352d3e5a78b519b923d245488aed06f601f45544b4fa7ba255417e8dc915212b0e1bb8f4915f1140603f850107a913de27b8ac296970b4c16592e5249d13de78f84f695a7450c84e4ac78c661a542a58611089625d43c487f1255d2b1628e80831fc12b0e8a18e19246a3e5a553c5531f85088e025822288d7059c23540e981fa114c0744a158a660e9a501ce231cd60ab469648ff91fe3872074c00f003203a212ac42104a923fe72682a11cc523c66cb8db3054236f2254c3dd07be12a40a848a19caa346c1588e868ee302ac3b8488d81560a722a2c5451b111f8e0d181811b264eca3e3c55724ed1ef672a8d750656394a155c2ab0f7a1f1c1518d288f8f39443dec2b1054a342a3dcc0ab2371071e0e3936a8f5b3d748b94771808203a2154ccf705510cb61968d6d1c920ccc722432d865a35c41958e46865b0ce41968d6a8d8f0ef43b942a98d8e0aa41598e04855333e41548d088ecf008400980e0838f00440e3475389de26823a2c129023a336a129c2531b52368a129c2531baa09146cd42538492094c6ca473780fe280a39aca950c222a72399c0bb0e4b1fec38181bc8d7b14f40db86bd09291c8e18992588dc715547c646e1880213ea36fc4c50c2211c236ac7ad0dc51b1e67b8e131c860a9c68a400d837a07040cb802d034e069403e807500191aee0bb8dfb06b1189e6f28dbc8be7062c1e38cc28be3153c83045eda3ba228479845dd9db63a5a2e2c51d202e3e7c84784268b831704090812918b5170663b811f1a6516fe6e18c7f024633c21ccc59b04c233f212ac255005a0e6218ec31d0cc516f62aa8a6088e3149c294903308e1169e0d492aa8b4b1a147cb45a189a641022cbc16921c915ce3d09265066115c69c28dca8adf059c1bc90e48adb037424945698c7e1fca1a6d269069908e611c837089c74b9430e446d802241ca235c16b13b10fa61188990870716b42d58f8c870302ec998437d8cfe3cc21b1c3771af50d462a786930a621c5c77d81c120321a9a1a6cf590b724d3a1a1c04f04450c4696a8622861f1d841e842bf8eaa1d7a15bc61123c24452144d0b706e108368e8906283ef18fc6c84179878a330a005c00b02f207dc0bc800b0ac2083431f864b187d08366238645187907de5d6863f175d032e289836c801707dc06583430016001c2fe82bf0ad61fd48a4861e83ef0a2411e820d03ee002c00385fd03fa139427185930b620d82144cbd105120c9c065820d061e0d0c15b82050e263d740bc8f751e2e170c62142898016001c10681f7051217342df832701960c3c1a182b7040a1c4c7ae8f1717a10ade1068179056e08341a6817906210d36106800b000e2eec2d485fd057e187a1a1c20d0016001c14f8e29068616a479d4343855a08340bc82b7978e190c5e1424380ba49c2106c20d04850a5e1588c24841b46c4065800b000e13941068243056e47e48d58297056215ac1378284852f2e545b281911829090e10681f782f2309431f8c268197032c121824b1772032c127824d0496002c0038b5918120adc8d58c128197032c0fb8bd502f218fc5eb41f783ee08360058d39000d07de0658bb104ae2f3a065c1790016001c19384e103ee00d4106829705ae17341448e290686095c12c8b5922b230543dc863f0e362df461b86e10142046423680ca868717341448311978e18fc5e2428983fa13942718288852f083414b8bc304ca2ee214bc25704b6304a106c1f70482002c00381fd017614d4270852d041a0a5c1a1831105aa0a3c9bb8f070b7212541a88c2518523074158834c86a3139428991f906d90d0e0058007041a0a5c120834306a22d6c5b28b69056e0ac478386d516bd0d461a1800b000e083414b81f70482098c60482b71e0e306460a8c0d05621f1a1a1c35116b6098c604431189c6139c022917c858b14d4270852d15463c6c21b8492852f07f427284e30bfa16d42c9420d8b9a08341318267182508362e6820d16c609945ac420d8aee0904005800703fa138c273804500c6468c11041f7864e002c003820d048207dc5a58263171107de0fe80bb0a7214d427184e70a2614b4022806300520b5c16a8297051e4ddc0f58b8d1e0e16d45ca81f7092a0ac45538a15077a2b1a106c1fd09ca138c270830f16fe0ab412d825917262d2c16b85cd22b22dbc5c780a10232169c106871b0dc2032c0fb82898bfa3fba143c24f22dd07ce02e81f31eba1aec2b89176845b093c36f916e83ef2e542368b8e82f3002c003851305b20b741b8400b801605e411681f7068e07fc14441f7864e05e40058287045a0d0c0fb82a3050202ec1678311058a0f2407a42c58546028c5de8c2d058a189a188c28101760b3c0ff82a30a7214d427284e309c2139c296836305ce03d405c921504ee09d48ac843d22522ab424a8766845b02ec143817905460a04193822d06c20b2c5dd86270e263c4c5628c25061717dc3fa422d80160d2c0fb828118520c2c1168c1c861713845518f1b08fa10dc161cc250c92308a143c00b050e30241a18bb8850f002c0ff8179050e30241a382891829) (ReplayFast.packedGroup 6 0x3b02592cc7b0ac232e2527c0d701be40ec6614a4d817e1c944b04a0782224c7245dc3d520221d7c2868f4b20f9222e3e8905b19bd21ce1bd807d277505b60b68bc28f6b06d41e290f28ca305b445d45f58ec23e0227ac4f51116194443981a90eb60ee434c90dd0fa21bec37f871707b21d547a58c2b0ec20e1c1c2838b0bea196428d85490d660f3c34587b490e705a427a888b0ca215249ee9371146d21be29d8d2f1781194608a866b0a9205a49b893dd10de184450b8d4b14661fc43fd81031e960a0c7f286511d2e18a47698a2e90df152434a816926e24f74518855309b221bc37f870518561ff46b38d9112c20f8430592a9141d21be2a4816926e228c428d84f10cca1a440de80bb001a1fc43fd8f4b05063f946b383e10922123c305865108a6479a328c1690d2a152435a907d0a1a331c1e48650801b05a40de80bb0a924dc4518869510de21cc4568a1f09d236444b0860b141e12441f091591ace47ec3d489ff0d9e0dec006488b89ea222c58b93cb27ba2962445c4f511150a568fd808d041e08c418b8315175a44ac8948295164a0bb2445c5490a36222c9e586970eb61dac38283e10ffa4c6c88a86a90c164f7450e8a4f09b24aa2445c51b0e862b6c28d81690a924f7451c81a326aa06040e083b50dfe3e7c7f6819906f60f240399179046247ec87583b11ae9221e2d685ea8cd71a542a4875b07721bec38288170b473d2c3fe81f70d6913d650387ab144a13d41dd877289eb1eac5038a2515621eac1e084f51796282c17f81691116221c2a483d50ebe1d843b18f4b0e2e3b7c7cf8fdf038206f46b38cdf198e069c0d280390b4605f428681831e7e1ac4514862b0c5e19ac82844f582d21eac2a4928b238e2f3c514817d149a0ddc27a8b61212a291a512c54914b205a428d8a2315f6068c9458a9d17b20702511c1a30a362efa3a0c7411d2d281e5588a0717a513c687b84f0940f281c1dd9354940f1a543d5854909d205a428d8cc51446281c0bb89fd06f60bfc1ea90110ebe1d842868f4b1df641f46c88d5d0c7a2e32503c16907821a543d5854906264ac479f874f242a05f4808837b0ad6281c30984d3020633343284a078d2a15ac50386130c661942511c3c10f564a2c5e78a230c22285c5ea8a25051a2f76081924097b718440064bd38f562ac45e681a317a63e845ee8bdb07230f0411891c709de159c9d3818707660e4492080f7225644a49894bdd87824a2c9588f3f02fa061c5ebc6230a9213a40b4851b03821bfc7cf8cc703320dec039856b0e6a2a546b280c525c52f4e3d58bcd17a62f5c5edc1a30a9205a428d818126a607045388bd98dfe0dec9844bd78f562f341e083131e7e1d3c391817d17ae068c2a481690a36070437f8f9f1856158466381991ace0dec03983e1152a110474b8a8e97af061c0be83c1274e2ac426c8a4b034615240b4851b03821bec37f8ef31f3e40940cc80ed00e6051a5e9c3c115624a2c11891c7274e05f40c38bcf17a618445ea828d248204dc989912a97ab0ecc3118e671d0e0f2474d4bd3a6a62bba5e7c3c109de0c848e38187274e08dc118928b0aa613640dc8a4b21a244a413e8275155a08448008455091d2f361e0851b0e8628ac94592b11e7e283450e817d06f63ffc95a4b7d96fa25825e5c37b14152f261d58574978f4bec90a4bc581824ec47614bc38ce217c215fc2bf07a1167638b87570b392f0630d9170977f37147c38ff08bb31c5c77d85d8977b154c5dcc4cb14c12ede21890b697670f84844459d9df616725d8cc211846191c6124bad955a2eb25d7cf7720512eb64a58691046a3dda5cbc7170eae3bec5cb426b8bae09aa5d1cce10d21205e34b81a907a21d7c3b087550e2e3bec1c3931b102d1fae3f58d5c973f225c263935c973705dc1d78d5e8ca3146c35490a30ff219943ed90290ca12b1625d8ac497331fc43544b97841e1676489859d1bd92e5603f84bd02592e4e25f8af0971f35745c6c5611aed2e1e088912f1d9d2e163b1850d20352e0e25b911e8bb3153c2ec4b81898e05925bfd3a9092d2df67e892b48df32b1404186f90f052de625d8b2a96ef3b9c6d885928e0f1c1c4894b7581da3bcc81248138346204a5b9c1a3035228d23c6c611098a1e32316cefb0e2e18b25b8c20f04664b325b7d24109de47ec147831522512dae6e4809c96d33a1c1578e1696cf190473246ab92c24a8c35546eb837a1bac0974b658a9e25847e092b6857f0afc1c24b63817e0bdc7fe4b5f8a6214ec2474b51918629b25a7c6990d2e2d220dcc0d508ae06e407b93289687037c9134b418cca17c233ac5af0ce92cfe58e90d916552c962fb82ce896312c40a84b0d81be4bb2576cb3314ae2be45a483770edd2a4630c829105a1298e5a48a5718d22be2525c0d5201927ae28a8fc68bb34adc29489608a0311fc16941659d821d9437687631f3e0c0c03f85011f56065c09785c50bb205fc0c18165276d19a65928b43168219a45488b0c8cd32d3c52583bb13d639f44918aec8bdf06041dd8695269219a433783770ebe1d843b18f2f0dee3bcc9ea8efb1f3e13fc34581ab035a4c946a58a631fda17bc02c802f20a12a461dc8a9112aa0c0c5a84a918d324f7452586cb1dae06bc1bd87571d920e1c5488629050208c41768103167d2d465af83b907762c345258b5113d5)))) (q (q (ReplayFast.packedGroup 6 0x2bec181816706ee0f54554876100fe1c5c59e81bd11f203045a2462d8c5a250c0b38377116e153c1818b610dbe0f5454a876116823cb245bc54f06061b7c9dd807f166d18b60da85511102208c545846109c222dc31684e1151622dc54584e1036a0c0c5b083d527761d8403f85f111d22a3c332818b07862f5c5e648b7836a0ddc45b8be69287153c36f8aee904710143cb88f88c5b059c45c88b517022baa24ecf49129e0ddc0b389771046154427081b517d225ac5c6862d0c22250c0c58fc90a2e03b42038beb12d248bc4b884b708960a3424e822b16821e525f5c3770982480a115c55121160f1444084e1036a3cc489d913d02aa0ea45c38bd91dce3fcc206822b0ba92fa64118551110213840da8a8b11f22f9e0c58ac387862f5c14448f989aa0fb47ca86790d1e4cdc5f048f796922b0c7a48af902ce2554264d3bd0a9e23dc47c86df06062d84760866917022aa454d875f0ec21d942a98b3b00e617a43c987170dda1f6c26484d5088a1f0c0de8b47080e149c8334be58d064eb25f1ce910d212f862708a8b0aaa1c7e773871e97bf1384293844906a215025eccee90b9e145a5ebcfc3261e3b9a36fc0c10dbe4aaa5eac68327412dc60b7820f16e208cc96c4bd38a6606847db4bcd89c23cb41444bc5a5ee2eb25e1c4f903723f2a5dfc37b14db37245364bad9e5e0f3c28684ff1fb92e6e3418edd07061a425c6c4e125ca3d1a316c62d0ec24ad25b1c4ab02a12006800880095af059c56b4abb880a3ee47ca4ab383f607f41744a9783160e2a53bcadb204e2bea53acf950bd526c67a2861e8e8315243a0475b87c21d6a28cc519096a2aea4b7c50d112d254e34a88ac91770544895475b88921232361c0bf1a1d177606085dc8987130c040914e8bbb17740de4693860e0afa335c4c5229d19461bb83d489eb1de47fc44518b9e3ba215fc1a90d320ee415f43d994fa4e5c56d438b878e0db41b8831504764f6a0b6ca2b272e283205ec3bb27810036006869309ea152426f816d06060e2c0d483d90ab20ee434c87cd1ffa0f445b1862b0c66030405e875f0eaa1d74361838687b34f2c52c8dc9153a0dec6ad438b82da152458b816916c24dc453d8dc9146d05b62a4897712ae05a49b8875b0772249438b8dc90ec2487c1e8400d8d2613d4328866b001a24ec18186950ab2152426f81a907721f3490e8ffd07a218ac31786330cce19b405e875f0eaa1d741c583d908a10036274816d02d22e6c49d83030ffe05a434a800d0fd61d847c147eb8606293445d8a0f14622d8481a89ff23f608dc3f548bb83160db46de83451ab9003638b8efb0bb240ac332869102d20c0c3ff893b0a9213a40e081a12126283c518800d16c240d425989ff23f64ebc5c7416d92760c0c34a84e902da1d843bd86f31d8222ec0bb83af02d235d245dc16903de0f1c0c58cc11b9229341b6831706e208f411d92f916c2222c2b58a770cca2f042a986910ac2175c5cf895314e905b60f78dc912761c5c77d816d1b22182c45d89b114cd22ee0f7818b078e4be46608dc90a920dc41b6823d062e157c2b081691175254e51180df152d22ee0e081bd034202ec45d8b6114ed22ee0f581110ed7288c9ca90b68b471a5437d87050b4519ae328869309ea19ac2a4816926e2247c0c583c71b9224b417f837b11760f54319876112a61c5c559465192de1a4c328876a952f0db41b88317062a08f45e0802901ae288a50dcbc114451dae2a4876b143605a4535c3031f161c5c3b083d1076e2d84506476b8a921dac0b48a2586063e2c7b086ff0e2e199480b8f9f0ec23cb43488ec107a2175c1db8b9f14911dae2a48a3902d2222c0d193550302070433286ff1e5a3e7c44b92f48ca31dac3288dc914363d843388b6114e11dae0c583c71b92330497c836d062a286c0b4876a9447124424983ef1fed1dae34b81a916ca169c2a481c11ec21bfc38b87050cca405c7cf87610ffa1a4476086a90bae182c1bd8549152a15ac28d876b0aa60f845cf8a8f09aa1244246853d149d286e53e89b182d22d824b7c4f50d2625649e5875b124e1c5c3b08dc9118624d248dc4cb20a51a4e27a869309d205a448d896f143605dc4a481ef279925265b08fc901da0c0c6e4915f12922a5c1bb93bd1361286e27a8693123625bc0b485491e924dc45b0928b141525be28d8169143625341bb8a23124a37248af921f12de1f4c1ea86330a1a1d7c3b08f4b0e2e3f7c3584a1b82d215247a493711249246e0b484e912ee28947e48f4901da05dc57d8bc5168a0ddc18193bd155201fc59e84d51af91a4e349869509d205a4456891b06062d84526892b02ee25240f78d5c929337248af8a6b097e2e3a495c313256215ac1e084ee92371a54456854902d24dc448d891d1b92457c495894905fe0dec31988ba92373d2418983c1256213bc48d891910e70dec5be45e79e5a13bc11885e721c11a4e27481690a361d0c5c6830310e61a4c4458665256205dc5388f2d15d6131c5c7488b8a92222a349c51b0e862e34181816910e613a43498177076629c450d8d5e8d273d240f783130a361d0c5c6830302d221cc1e08bcd09de3cfc06581a3030215ac0c38bd7017e29346ae855319d61a4c8a54b8d8a3605a42a4894f1e920c4c49381a326aa07041da86ff09de3e7c49a837b1fd92d861bd807d1fb6) (ReplayFast.packedGroup 6 0x59c1bb888f1126153c506816d0ec21d8c38b8efb1f3e3f7c354931917b507de0fb826b03f64e9c1da83d124021d84978887084d709ac0f78ef70d0647743488f3102e2411c265846103ee15441c1816111021c1c39187eb25e20ee418747eb8d2a07bc48f8a3314ca1faa391c54f124e28e45128a6a84d707dc2a886831e6247744408723022a205c3418691070605c42a7870704d62e6c8238a3123e610b450b8fcb131e28ca135c115102e0fb413548178a9e0ee440b426b8d0605c4383869502c228bc40c893d076a1ffc13589fe8fff178427787ff207d20663148633263e28ca3ffc17102de44ac11b924105363f2a391c1f70aa21a0c348838311023cc40b7817102c244ac3ff8a390e0f22541e092010e4608f424b87068fff04542a792f1102e37b43b083b50e0a230c3fe8a0d26362dbc50e41f78d063cc40b082ff05f207dc0ff889110d221ac8e585a310e107de17c830305fe1a0c798816f02e205848ee88810aa207dc2d187ff1256247a3ffc6830d2244ac3ff8b9b210a411c74891f3242a47d40a345a38772168c6f647ff85f20bfc2a7912b103207042d183b507721ffa40cc1a103521ffc1e089ff141e47ec06e912908ae463a3ffc7ff13fe2dbc50747ff8e462f0a0fbc2f906060bfc3418f3102c2220450e8927141a07dc96f823123f62dc451c8a4900e60d14978851d06de1bcc0be81988e57125c5f045e7a166125c553456980d623e2252c3bb0b461ffa14ac55109c22a2c7ca8bd7216e2f64916426b86f6020c9dd41f791220bfc17c8a0d143a0eac5b8400d801a02dc14a81a304d607dc5a481810be63d7c37b8f7f15ee1c2c388837b06060be480b8809153225542ba928b244a47ec96f8b130bae01cc59c8b4f1db2147435a83918a12191421441f78ad212941c882f905fe068c7af87091df6179c0fb8ec88bcf2a6c5688b9716290e461c884a48ad306049a544a58a9e129496e89be894b153c0d185f31ebe2be438483938d2a15a4764439187823cfc958928b02fa48549a5426b83460ed41db83bb162a2d241358af914c62bb41bb87170a3a1d8459d9397256a2a6c2f38ad084d7153c18992b124024a2c5688227242a2a6c309837b11861d843b187171df61cac0e086a502c219941ae8691040209aa14aca5514ae1a5414a8177144e059c1bb8bc516fa0ed41dc8a19146a35cc146888505fe0c0c5048955179e08c42779241072235ec5c4922d072a0e4c252855f0a810a5652b86950a9e206451a83b9052a205c49e8115127618cc0f7866912da294214aca57146a0ee45b986950a9e220c44282ff06060be42d18a0912aa28640e1820f23f602ec2ce808d052a200c8de86b50f6e14543bf86290f36294240cd2b1251628644398a088fe73d7c1bb8fba8edf01f463c4707862648041e081fb16ed17d631493d486eb27fc1ba8a1e8be706049cd45d986f60ddc4fe452589c2333c79a44738c2e0314969910b0a4e11ca1c0c64f0d9a1f5c29287f285130ddc28e876e82cb18543088574816f00349ee80b702ca0a2444083811b920f1c25085d9075e17cc1dc85f48c5b138455245f58606397a2f9ca7b0bea2b622ecca9d0bea2bea1c0c88112ee255c34c83b91b921284499894d06f6059c5d6428982ca00349ee80b70512220405b8dc909420ebc31685f3078e062c2a883030d261d8438b8efb0bb240ac3328f3123ba44ec89e816100a23b141b98b61037a0b5c1c0856a8d27230c1ea837714cd18b631693d70606230c328c3d506ee29c2316ca7d15b617d60b38b608be70ee497885f489930c0c328428991024f740c58dc9078e128414484c907724d443aa870689931a542a7892d1032206c4a2837b1186059c5be87610ec61c5c77d8f9f17b63642250c18b078e4be43418a9702e23cc2144c959126a4f5c4614165801a4f7405b895502ca2c4c181818b078e2d24349836c82cb00349ee80b705120ebc0bb800d27ba25540c58dc9078e12840b28b8712ce027465a85f318d905960bb8955127623a433481650992135474c8d850be70ee456b44c992ce027458483b91969128657c816706ee132224ec3070e9d0a262a7800d27ba25541448111031647dc6e483c703d207ac8f8836d06e22e1c299853d062e08f42b091310c6a3ddc2c986910b5a3dec246845f8dbe19a2144c00d27ba255405b8289031637241e3836d06e20c1c22f893b060619a415f84d5162229e425f837b1cb1117e85b8967013a2d6c5ae8b59068a0f246814289801a4f744aa8dc9168e2a6c92b84bf06f6485a115c881104502de05b849c820b131c52d40b79e92062c1e192f91f9222042a884e1036a457c6e4810509422e34144908b207a3b9c52e8541076602dc22f822b0752161c18f834d0be644b4167428989c20a22250d15f03160f0c97c888109c206d447c828883371a5425093570f2a1bc45ef819b0a1a427a24ec955093a18b4334893b116d18b64aa849d0c5a22de7a4817715ee059c4a4462d92aa127431690e71e9205dc7e488e91b9222da474d3bd172522de07688b702ce2bc45a8845d0ebd22de1818b8e91631da446148af8996114c1e2811113d612aa316c46112aa0c0c7a4816515d237240b3837712ce4eea0b2c4c700fe18b40b388b1115e2efc0b2462d86064eec5b0837714d9127647b8f49093a22040da862d11fa)) (q (ReplayFast.packedGroup 6 0xe1c11892c0894710141a98f9486e7185c1b941b78aa2138489e913b112a0fe40db818705110afe2a8913b036e061c15f449da0023caa1ecc345068e3cc21d0c68507f10dd60b8887e857f154427083f9227a0afa187c231061e43421b9c54f018a4a5c37e436389461ac21a8c4d90aa213842298aa724fe06dc52592c7092d0cf629387c284a70c0c7be41f787ba0f7c258416da27a13ba05ed27d241902de27c86e0806b1a441c18706801b02dc0068035017a1a0c0b681f704a60eec0d1833d05fe06047bf433d8be629ba129c1f702da0eec3418881034608c4129833d0be622cc1dd81a30be6446456c871112621a6440483070d6a1edc1b7862915e614543cd877e867b08c42a8830f9e06450c13a425387824e9c11b41f78d062bec1bb816702da060447e8665061e0f0411b8a9d05fe4e5c5b0900515521d844bb851d00e61d2c59e833d060e1a3c3a7911a80a3225479891dd00a20dcc34840bd801a3cc48ee8161016e00d40b6855103ee44ec89e81551dde46f47ac825306a20ebc05e82ff066229ba1a8c3c10e9d094e7988551227605548ee805121f21e5c89e88810346138412982bf15f62a7458b82ff076e1fca187cafb24a62c5a15fc89507820a2679e82be84a70fcc59e8afb153a14740c082ff0fa507de0068035016e05b434885d703ee47741f08f3102c202f417c8575017a0bfc1dd81a303024dc488c851f0a9a1c2c3888ecb202e3e7c40484ff0a121ad40cc864500e610948fd8a8d1f2a2a4a0fbc5510d220e0c798816f23ba01440b0888102da068c47e833f03022c5c77083b70d961c243128f7f06f61c5c3ab851f0a9a0c0c17c8a9d037a0e1c1c28b4512ee15d411885e101760a0418384d924f244ac10782cf05da46f47e586190c7214544c74035816e00340fb868302da19943f2854f034600d412983b715b60ddc3e18167203e1bfc38b80730e9a1d841a083d90d1e080413d42538fca068c7af89230e123bec53b403587824e9c341816d0cca1f942a788810346138411b8253061e1184202887f05121d7c3b08ef30e2e3bec2f8835103861a942f38613006a059c0b19025116a22e45758a7115ea03c41bd8dc08513230c5388289151d0c3e18783750ec21c5c77d920d06c50dd6461816714e10d8e3e18aee861f153c0e085f10e0a1d843fe86a5241a0c3a129c6830aa219e411b834d02da19943f2854f034605840e085f10e0a1d843fe86a5241a182c187868308da0f0444083750aa2003c8968252861f1cd49cb8aee84a71a3c341846d09e60f0433c88810aa2124435e8561099613645f08113047a2f1c1298650846f0f0433c8683110215441188237061e47241b183730b4636e413b43738bc21cac842436384621544781805304e90c3e8e3818704621a0c2a881731e0648aa0fbc00d016e05b47988161061e05b40d1854f1e6205840e087170ec212948ee8051110215440fb913b227a05548de8fa707b107de0d1854f02c2070438b8761094a1a441c181f7067e230c53e433f87824e9c38341f7a5163cb446281f6861f068c2a781c10df63bcc7c241f7a516068c0b081c10dfe3e7c58581810c4a225c1da87ff12b105b60b6830f03ee28a40b3837711121994440868f14b22f141da83b9146e0cfc50582ff272e2d845548761124a01cc041874b148e0cf424e911a867f154419f91c91af60d8c2d183b2861f3cc40fb85512276055c0aa879702c244f444084e1237a29645148bcb14162f1417f83b507722aa41b98a37010608f444a8a4721160afe77383a10b2507de3418f3102e205842a88691070647744448a5911021c1c51b83b90d322f145e582310bc242140fb893d057e18a4319830714a60dbc14ac515123507de798816f02e2222418182f9124a15d4895927901ba3f2c14784571f4a02e45e0853f1a5d05b60fb816d112221b434a837702ce2eb41da93a682db07dc440855102da0a5433286790d1e40ac3fe8769061e0f441ea83b50bb208c4923833f23920d8c2d18db92195168e11885a304f90d8e781805304f50cfe23690d11e06013c13d430f82da0a54332902b0fee1d343fd87030fe23d2c34786790d2a07dc440855105fe0c3c8e4833f06c608c48658ad304fa36e42d19247075e0ed435a86290c86191431386938ac23a922d1c3c1238e43448fe80f7210607bc21c8ef686c7059c4fe433f8cca153c7b081c1037a068405d833f075e0d8c50f433fa3920c0c17f85510b460cfc7ac921513fa24649508377171a35fc26c864d1af90cfe1e0866509de434486591c7060e08046dc91fd067e03dc48e45a387f6014c5698b8d25424852187c2ff20561fdc3a687fb0e06153c0b08f61038206f40d080bb061e49944ff8a1f09de0ddc1da8bc4861f11b41e0830f06eb1dfc92a8172861f0f040b082ff009e2b4c90a89fd25420ddc19e8b8d060e2f8411e836a852b07dc44085511e62477489d913d02c2014487c8155237a3d6414a8fa7075e0c3c0f7862d21ea31ec4fe807d12390c3e1d78695022a205c50f89ff06ea1a4c5548b7d0ec2020c5078717145e06f47ca80bb16950a56798816123ba153c2a884e105fe48542d189ff051a0f0414a925b059e28149b380bb252e06f20b6c1f714560ddc0b3816d046209ac332868f0be21bcc980819684d71544798913b227a05541b7416d9456) (q (ReplayFast.packedGroup 6 0x2caa261d1d310290fee18084c286a32a2c26c855109c20d44229853f1dce123c5eb841107f6488220ac23d1781043622b810d082a00a225cd1d31605117e8e9935088bb18cc5c1433d89b6052a115c6b90c66430c4a0850d0f32201483e41a7834a24bc041895a834b01fc03e8a7e8337259403e8a8883133b8c580410d87f23fda083d24101ee0c3a03dd06d112d01de0b485dc80d7003407a81071442290c52281670a9e1a544568a4109c21544086892100d628f4308886b0d5228fc3fd870305061e3c7e287c3145a06842938b8d00ee28ec2058c9514020de40cb807322364a4c3478eeb1b02055489d4077801a21ac51f84d30c22153c510816710ee21ec260846f1b160f8423691dd0d1e3ae474985db084232ac500804321a101ae0068a21021a248434a88ad148221dc43d807714762aec035822b145901de0068695115a290408689211516136406e855109c2153c43b887b00ee28fc2298bb9091e182c1fd86a90ff61c0c7e287c3145a06845eb8515244101de28e86950a9e059c006887910ea18cc25d84090f621434344868b067a0664039807b00ee051c076845d0df61fc43e1902b0d5206940d3866f0c190436006854f022a07bc36f8a3d206a25b451d819b147d041e00680f5020e2b94573854f0d2a04344a3810103da3e845708adf096e18cc3088975173104360068ae50a9e043436f8ade821b00345738ae50d2a06240bb8ae302d2222c332810d1e5a29a41808b8f097e117a086c00d15ca1a540c48ae302d205dc0c58553022a22a44558add00fe131c2b783af036a3f2407684b915c2132c0868c711722025c83c861b17ad12e626386950c66117447786f112dd062600688a911562b940c4818b1dde101c006811515ca153c56e851d00fe131c25c816110460ebc2b744b99e62472433283e10d4e42f4213445fa1ce2b820c4cabb10322b52083c00d01ea059c0c4817708be2cc40838963020207b47d08b2d164e12dc3d28b1f09b636143d583ae820f062400680f508be2cc40b38107164e03042ee81bd163e1bfc3808c2b0dda337c3328f2d150e0c0403e866a820f003407a818908be206c0c588df11c205dc0b3855310d2132c22984b90f463b542738107021a00a47ec904a8973132c00685530316045446f88e1163e01fc263856f18e22e441d78ccf097121a6006855303162cb425f863310d213546c28b9110da3632434c00d165a18cc25f8115163e01fc2b783af1f9203b49ab87791b922b14543445f90361a544568b5710361a54456854f08be206c34a88ad02ee059c2a9886909aa40d4873800d03162cac25f86331b0a2e447d6886d875e40f40da8ee890d31a54456800d0aa604540c588db11ba05dc0b38b1d00fe131c2b783af1f92066c59584cb021a31c45c884b9812e222430d9078833710244364189801a03d40cd818927ba258a0c4c18b1dde101c40d8167001a062459380c1037a1bec3c9881f245e2cb425c86330fdd207e0068b270182045458f874b0e6a315a0c4c18b001a237c44084e1151621cc0068a8b022a062c46f88810aa2138440d8167163e01fc263856f075e22240c48633165915be434856118f636bc6af4189836a22642b081888337154440d800d01ea062c0cd881f0ade4944917895d10d6257a2b7c81b0d2a15bc9ee854f001a25744af86110d521fec3818fc522be25422b7d3dd0add207e0c5888109c200343f08a8b103e21c4439d03d09aa3e5433c888490e300343f0881f1516062c440855109c2059c2b7895f111225447b08665227606c41e38aae8adf00340c584e102ce126485b888310e225420cdc18b1dde153c2a88167001a03d443986df111e48bc5918633097e066c57f81a926a23d842b78ab90cca2a041da8bcc8337101c3d884ff001a059c0da8fc9110603b4118819b06f22a02447c54f0dbe04540c58eef080e00343a58b1900fe131c4368b2322be0ebc5924873831622042708a8b10e640f426a8f95080a19e43cb88859782164c22a93a290e72a2c0c5854f11021544270800d10e6231c4428b1b11122bf40d4856f1b9229fa444c1b517ad22160c584e102ce003424c90b7110621c457e488383160f0c1b84873822a062c777840709c2059c006807f098e208c1d7886910da132c58090b710e33d84332826a90db131c0b386330f62143444b833d8de21bcc3c98717067a126a3d8c695213e1ac429387b11005208e0c5888107864be4411486b896e2b1a434cd851b5e32e20c4c55109c221a40568f0317b2062404b48699b1a36bc66448578996415240dc00d166a206c59987438a361d0a40dc00d166a003440d93dd12c9206e0c58eef080e153c00688e511c6059c36f8b2910362c8428e807f098e208c5838fc51ec21bfc332901727724772411ca8b0316154427081b51585206e00688e511c62aec5838819836a23e240bc321207105b61e0816c8fff1dfc91747f7993e045c6a44179836a05e23f9c4f91e3d1fae34a89608fcb4a2c95892188fa7040c3dbc28d0f370f04920474b9b5e4e3a39ac551225a038c23688f28e5700f442b44a9895244ca1ccc03107311a6e34d91d48e4704c446846e18a92359a35ec0331aad1a165598f548ca3152c94b45f18a9642aa2f3c3bd1dad07960fe81e48bb3153c47545a3a06a25b485b44b1a1da4b2c08e8abc894b) (ReplayFast.packedGroup 6 0x9cc81640c9883a11a42cc80c890eb240c03f899690e7028408b80c690e31734816486d8a3637122f7c5ef0d7e3f449a44869879e4f543af48238082465240fd30d13b9206e7be89f28e6f01f439b4819a1323eaa40ad2fd138a0ef44ee4813a22a438c7c247e1877225fa3e1c54b1a951ec69cf8a808f1f28f43088a428eb71d3459a47338e662ca41db8b0e8e9b0ef41dd8b048e670eec1de8afe8e531ca42ba861513d91ca630990be8e4b06bc94046c39e424602353d1dd08fa3bda34fc57b0b0e187a342c6050d3d19be006854d0a9e2c9a328c00d166219a44098a408c1b13bc54045bd820233b45968b270a57112c31984b7054d13ce34c87c7100623d2261c4b712e911b688a91d30fe111963b392e080f701fc28e90171f3e01ea202c5a306dd0e3e26f86e10eb614aa1bec16909be06a42a791150fe21fec3ae87031fca071423286e08683137c2a786fb0dfe1c143ae8c2b0ffa112437090b50d510ace00685a714790a9e2ac87870f2a200c4b9849a840700345168951160a2c040d1822a836f0e3c6f140b59b7a33bc1568d9680d7177403580b5001a2b9c572854f0d2a06dc101817715c605a41a089611f820a9a101c1b7001a02d45738ae50d2a153c14f861312c21fec3818203054e2b7c31183411f3a031469442a7801a33b48178a2084070034572869512c21fec3c087030a9e05848e483e1040611cc56f42038a9e003445488ab19da10145108add0346117c0e18ad501762f3c1a88a69158a2b820dbc00d016a2b9c5728695128e06dc5718169149906de05a800d128e2b9c5728695053e13842a884c31516184c5268b6502c2068420289b115ba131c90740b5816a05dc0b3800d0682154c0db8ab119da136410182a7017606f46ba86fb0e0a1ff43f58a4323a60bd45828bcf150d0a9e1a08b8b053e0a9c80084790b6a1242153cce3053e35a439282a71ade17f43fa87a0840700343a641b7816a05dc0b381b703de357a0dbc167016a05dc6af800d02ce02d40bb881b03160d045c585610e52361405f81bd0e0a1ff43f58869098e1e8c58f40b5853e12740b3800d016a188c1a08f9d19f502d605a82b311020a7c24e855109c2003454584d9036e080c236868f09e60df423c804921f2432c4d88a8706f232ca23cc491091e14f44d8446d8f2e11b45458881053e12742a884e123ba44ec0ab89b119f611e470382bf26b10df60b3866506fa1ccc81542039102059c0068d69040635ec19485bd14862a1c4988bcf160916f60b38d690d2a19446ba41b7801a238c59a8a450a9e184c0d189230f860ed438287fd26361a945838665036d0ace14f849d02ce130c0f78ef70d4e11b483a829f1b2e33bc15993f11bc617f43fa8fa2816b206c9ee8167016a11b414f800d09861a1483a85bd12c60bec36145bd801a1a542de8871157625422dec16714990df6270866509e618342de8490816b0a7c24e855109c200347988d6906fa0d043f0866f1af61a143fa89b1065202d46bc474d96661d0c59a4341853e118c1a04729801a258c3a189548e4b35a46c382b319c51ae65bf88f88d4f472423e866e8d0b06d414f849d0aa213842618a8b136219bc236907519f519be6b48d87055e35d2335d2e5136119462a782af055a1c94354460da7561f0a2eec06b053e0eca144c29f051116f60d089b089870a7c00680e7052a188c69484638c26185459343418c46361a14ac00d017e03144ae428999f644149728f1084d7155427084cd08a603f42de8497136101ae0358237801a03d2035c06b04d600341448ae5001a0a2445488ab0302068c2ad854f0d2a08dc57184df0a3605a42ca81c115aa1bec37f87050eba3e7c61587fd0892066437086a907c2118c3058adf0aa6125424680df01ba035c26a90d1034d08de34a854f001a0a2445488ab0346117c56a83c1046e05840e087050ffa40ac35486650c2206dc56f42378512003422f8ad503920f04146854f115222ac0d18f3106fa472433282370cf23d6481587f10ff63bcc3819025038603b405d92fb24661a14950823d0c7218648ad428985120a540c081a3001a2cc46db8ff109860ed437d86ff160a3bcc7cf828d204a331c076837924822a1a14ac1670302068c00686950e86248c3e18595076a1bec5818ef31e960a3481280ed248248cc542862906f21ac427f8fce8513059c0d181c9001a18341448b051b421a641de90a71262153428f8711060e2c9c1bc8809150e1ad447a91bd0c520a5459642898aa20f0414485dd051a003446f88810aa208dc33c8a87069a0d042a68b2701ba1a3c167841510790d061bc866502ce070480f86ff0e9a0d0412c82610d1e396a28fc18103461894394851f20250a261e0800d11be22042a884e112c619447cb913b227a06dc44a818702ae207c84582888ca307bc006896311be154411b8a870c5a0de43b7460d8aa2068c49187c3076a1c143fe902b0cca177689d913d030e0db2135c06b001a2cd40068ae702ce06040d181c90e86248c3e18b33076a1bec37f8ef31f3e4094076860d12ca17741bc8a89046209ac97d8679248d17763e186ff1f3e00343a18b3302ce3f3c0cb851d00e62c842ee92a48c1b409407681810346003495590c3112e2ca45978ed51641177600681ef0ac2051c05d80dd1652184432844c38346130a2b7cb031dea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc44434107867a00340c78ab10ede0ebc1d987ab0f16270c4c6810713dd02f677d80bd1149041e006818126a627dc14685510c22003443283c10fca27cc25b80bd0ec2230c08389a08fcb003443284d30206051c92082c901a603644d0877f05fe48bc653808313cd1e2e50489eb0fe21ff43b48ef3201e00341e0828d11861e2c1dd934903024f540e9902313211e2e4c38bdd12f11dbe00693dd0ede263400689ef0c22204c4e883ab1366188c17c800d13a21e1694589a106f639723b7c00d0ede26141dd800d0f160eac1e0928b0e52188c3c28e8e8f1700341d889c923f61b2c3c2c37b13311dbe4f587fd0ed21dbc1d5928b242a13223b7c00d076247ec46189791026264a264c00d07a2230c1dd8978831f063c19e800d0ede07bc264898d13de245c308881313a20eac4d984d78c46039c26b44c9801a1324480890f077627ac40987fd12121da41d5928b11864bfc2b544c9801a07bc18186af099227f47be87290c220eac4e444c9801a25e426489588edf063c19e800d0ede27bc48b8753860613140068f4913a2445415b87fd0bae1da43488f8111860d1c1da87528edf063c19e800d1e920ec43b78909121e44543fe87691b92230c481476f9e92003432b89c907720f1c6e4899906f601f465746578606003430889eb098a1fe43fe87db0ed2195c1e888c30bae0ee491289928d5f0dec3b744c9801a0eac3f281958e52188c6e3418f867a0ebc27e800d141618440c788a50ff61fe43fe8fe50fb61da444c856109923b040ca8377201e270a264c9fb120d06560068303098a3b0432b80ad06ee175c03f89bd1dfe26e20c7c33d075e13f450581b5001a15445c6878b0ec21f5c44c818b0ac23bbc203818f1386132448b418f918600340c78dc91205063e4f587fb0ab2184418184c51d823e0482f80ad187606540c786af0f09282e00689ef1376243c1bb8ec10ebe3f248af80ed12e227a2452c00d13d648344e1867113ed1e2e0068efb017a27ac2628916817b184477d80bd0f1513f600681ef1412152c3088a170302282c1bb8a0d13fa13f488789f689fb184450583770a962834760875f0f2627f41818181001a154477b84b3141e47944f988a5089613f49254a17801a26344be890113d60ddc7e88ec0941f18442a5800d0302282c1bb8a0d060627f4452851d13cd28360068917101e202c2f74a0b801a270c4fe8906914b40141ea81610ec222948e44a09801a27bc4268849130a25cc4dd496b88a62ee418885f712d63d12502c1af13ff18cc76449fd8d2a0c0c1dd81811efe3e0429092b2914b0f843c5c78b1df622924fdc20912a925ce1dd897293d718443e149778c2225da4dfc61112ee200a4c7cf810c221d844bbcefb0f8525ce2f785210be51bde006825312290cf600689f90dee262c19e897306ee3d244e04973801a25cc3d5891492e700344fc830307aa1d7c7e480ed12e204444f84971897e4da219ec00d13f21bdc4c589cf067a127e1bd8dc9133d0cf6006896f122a04040f68ced13e227b4319858d096e112c40287990c62127c4f280ed067925be34c83b9001a0c0c7c08f2f127a1d8c28686331f3e062c1e38fab13e22e1c4f246f7801a25bc1f2837706f62704345d28b133d0f961dd8181001a218442e92110dee0f3c27f86890d1614842938529035606b43af87610ec62eb4779933b27aa1e2c7cf932513e218a4315819d01da01640178ed3273241444f283e513d925be00683b1075e273c365837b23f6267a2e2c5c50ec525ae288905292d30f046f44967830223b23f6c1690a9e068c0e086ff0e0a30ac3fe87ed071d25668fd83b092af1bfc3828c2b071d253e4ee8b3507622c1c06e935116ea051a2a2d0310a89253617b89fa9293151c2784945a3f626824a1c121024e312a4a0c12519ad24ce5218ed9160924b60c083bb07a21d8c7cf93d1242123de47b8ea51972108474e48eb925a23ac499493b854634920c2c18526dd0f7e1ee83df16c524b64968cd89267352408d8e62925b343c0908d249257006486f49278876011c2f58ecd22aa3fca475c1270232353a474cbbb17e20ab45b648e5858e029c83f48b991d22fc2459cce31a4613ac69642699172399472a8269193d038645988eb193d003e007801901c11fde47287f6924b02ac15c90da924701fc63d48eb91d6398a462c8c51b79247e14f80e0923b01949e449198a623d4a47ec53320410cde2d78f32848f0cdc7554245848a324c71b4245848a091c6ff8e16848b321c1228cac91ef23dc74f8423196d23de20e841f19750ca61948e15065635a2194c329066a35e2477c8ef1c3e321c1348e1691df23bc12e825f197523be7428261195905960b286688fef1fdc68748eb823e3522459c8b31972048463148c5918a34d2068c77f06dd0336025805309290006066800101a123a60058b6c91cb2394629811918c5239608e812319b123460c88cbc918f30a460e84eb171508be789822e918b047463d48b9917232ec1318e849173099c1328cac916f0abc75644dd88321372200c419080122d620c841f0e423a82459c129023a353a44ac1fd1dce4d62361c1411bc5033e05186c3019d224e022806304da0252448c43d10f1223e0318271110522260ad8516910b00c488683989107010409f91a090f7000c04240c98142046c06448798b92) (ReplayFast.packedGroup 6 0x4340d190250d1a070a086cced147628fc25d87e4800b1e3c55881b30d2a156467684d9022a153c2a98461064e0ec414f80dd07421fb425c860b092624642248457000a03c49da868308be0dd40b78d2f117e1dfc08640f196f22c72002c1a30d2a15642a78cb1181e34743ae87af0f0e00b437d8759100e1c240e08005204a058c45e88c101e22c021d0c553147628fc373863309760e843418e950d2247ec799478f956206cc26c84530f1e0eac18980f50fd61fc43fd8ef31016409488c80ed076a1d3c255480b88a649fc676887714761f944058a410d06455c06a835090173f9414181690dc2107c0cb47e599da13646588083179e28023c7c45324fe33b426c854f0aa60ec406e92bd028e182c07c84b910ee2f9437341b38d2a156467684d90aa6128c3c783ab062603d43f587f10ff63bcc7a582830e1e1f943f6911911b60ed40dc81b28fcb28fc5208633198e143483e478f8d2a156426c855307621c3c37387ed16062cac397ce7f214d1b9e34a8559145a0674520434183aa041c1a081ef206a31e40d391fb25160ec235cc07f164208ac58d434183aa0d042a98563020e12cc4b6903503161ae44b2895b12be42ec3bc8ac51b9224ba35cd03518f237240d243419c5a158404f81d5020e0eac93d854f06822c1c4b281a90c1a2c842518b3302d2222c80f86651e5a066a1a0ccc10756154c2ac834112a21a260ce8415894225521a0c55919820eac2a9860d06822bf40ce84a1163906760d4854f02d206721a0c18b23e233041e3838b234a037c02ac21907e201520cecded070e0b241a0409f83aa154c08389dd013e1364676898103620eac07a8613107e2104193833d13a606746a586a50a8e19944ec83750069067628e81810ff60a0c0ce8083259d0cf6189883f108206e41e081b39e7e1d3c83b877e8363277434a89c5102a429c388880911ea1ad499a89d6813f041c485809f130207bc81a896d13a637044eb409f820e242c7168107013e40d47d789d2813f154c0838561013e2764251860d13a5027e2a384df13ba1a542ac883f108218344e9833d0316027c30582c91a961fc43ae8449091e0fc41c5409f907e210420a8539036606c447e809f1edd0cf62a389dd0342062c20a860b1a961fe43ed833d097e43644eb4415907e21040c5841500260e2a306c4c700fe32c220ac83f10820f1c0c5836d062e0d1c34885df149e288a1c3c9571fa5075620a81070c19001634a81a3077a23d448990630d6a0e1c286868903aa1b9c39780051e9d18363c789d50f860eac18983c101ea188c30686130d711f0e594873315fe1dcc22f86688f1f152c308878f034612e41d580f5018a4b4c1b987e30d2a2cca25cc1a3030249ec35487f10ff61c0c14181c1198e058456684b916651e3e308832713ba27ac3f88ef30ede03d41d886230d724b3a3b7c3ab102a46bc4e24415820e105426193dd148a1e3c2cb8a2d075603d4311928b14021ae617a8e5c8b2f28f44f587fb0e061a542ac837d14824ba456644c3930227544ee81010c221f0c34a89d7103e130c3f84415820e0d342cb83ab082a0ace51682b31241165e07a862301ce184c14a8d1e882b153c7a48cc11b9212841ea895d15fe2a0433481a90b2d0f5693d854f0dbe25944a889550ab20df21a6c98113aa2774485861113d613143fc87db067b062c1e38dc906da26541a3830112721a420c7c985222a25fa083c33d001a041c0c78ab119da0f544c681810d720ebc1d989c326a627dc15fc00d13860ddc43284d90aa62f3c15f89a10d1e19e41a6883d082a32ca35cc00d19da26340c0886509b21ae41d5831313661cdc1da8f731e7e1d3c118823b030e41240dc89a1005227cc4618763202e2b1483b89e68e6f184c17c92ff0e6e3dfa35cc00d0762274447682ff12890f561ea83af0766037426c8ab1001a2f3c1e0814701da040c07d85850d720eec9928ef30ebe4d2446189908d731a54676800d12fa25e44c388ad272e18cc4c4875f26ae1ae425d898287ab2ac4676855307aa0eac1898bcf26420f040dc8f3f274e1d3c5f2817d2092485400684c90ebe1d8477d876b07764cec7bf89ad13361484309837b24e91dae006897b1312184c46c43d589b20ec406e91fb028e03b4081800d07aa1d7c461899312f228144cd43d59de63d2c1ea83bb26490f56006897f0b1a261a0c7c1070ede00340c789c30ed600344c6891703de0ddc81a896d13ce37044f94209836a003443388650aa6062c7e480ed06ee0f543b087651dbe1bb410489f709c22a2c47c8bd713ce2e544f9476f8ed60cf40c783af020e00343b7880f101624044b989068edf07bc81a800d1e2a0eec4be898306ee3eba3b5c18f020e1abe1d788990ac233041d98553115e0f0c0c592f9036a205c81c8371063e08f45278bc10ed5063e08386af031d1cde2909272831f063c7a4800d075626cc48b81ef206a25344f3418f801a245c18189d1031e259c4c6418f8762003443388650316063a357c1070ede1abc1d587370fc3003417c830312091cde00683c1251607bc81a8c771b7e0eec39b89008d5f0cf41d881070ede1a548fd878b001a07bc4b686af0c6624f49c887e08f17003417f830312051abe00689110d5e266a3b7cf49076233040c591f1031f0f1c6e4838b06e20db406f8219047a0d141a380550d22)) (q (ReplayFast.packedGroup 6 0xec406e8ab100d603ac43b8a4502c61b9a075d27b07622ac4035855b0fda03ac4a78b3281d7037407588bf1606058e566837502de4c9a075c54f0b2a429c1de91d303221c2438887f10b3a20246a580090c7a1ad203dc055000a041c0358fa100f60dfc1d580f50c46118c6b2834f068a0d4c7d080f508c6188c03583271b9a36746408df90cb20c34565407b80aa4f747d0866f00d6041c037807b01cf2cd404fcb0506a21b1c0b1862480f7068c7d0866f020e49ec3e186110d521fc43fd8ef30e063e3c812406f80d629145218597145901560028107013e072402a807b13b60d344db837900dd01ee02a8107000a027c41f884113ba276c03d89b7075e0de44a981b5132a27640c583c3102e08e45f0407b80aa041c4ed89dd000a027c485818b01ce158408289d3094627640758dc9132a02b418084bf00f6275a075c51b0a8e064403e84f1212a2652073c18b13b627742a98563206a25b425989d313ae42ec3bc8ac500df37244ca4055813e0014083806b00aa258c41089650ab21a54037895d0c2227ac3fd870301ce0eac4a8837d0829039e07a80e70c460a5462c8191037901be083805500d6027c4b28e2d075625442a989630d2a1564410800500de1584344406f8316154c4b2806b12c6158c81a896d080a12cc4ad895f0d2242ec28e84090bae1de437d92da80ab01ac02a8f49013d015604f818b00d6041c02a8b050a9e1b7c57f806f0ac203ac332868311162c0a075c10515fa3cb4539830100fa02b425f8b0100f72d543d1406f831640d40378afc80ab027c1d8806b020e015459a854f24f61b7c594855301d615840c98b33159a1a0c8ee84a302c20f8403d419383521f440c986650a0e1a340cd807f1e5a2c82075cb350a9e1b7c594818b206a01bc5904055813e0ec4660806b020e01540758b27098a03042508dc916622a1c0b4830100fa1baa075c6990ab206a4660806b020e154c07585610386064e26f854902d20e1c0e082c90df61bfc3ae8c2b0892434c37040eb831640d458f806f80fe2d342d183c706e1015604f83b10316330403581070a9e1b7c02a84a11b920f1c3348a810f6246940b4807d18d501560c5806b000a041c0c985610ade1a640d4818b23e23304348805509c22b341ec93511dde128c1ba8ff302de46941b7875500de00a420b83b503b6077c22d80d7253602e202ac6910bae1a642a98559033a062c660805502c2064407584c7097e2cfa075c00901d60d7202ac18b23e20a7c6f686ff202e3e7c5cf8b1d078e0e2c8d28fd900a9064e2a9818b00d6158c81a896d0966101434885d70eb22f540c944058cca0d1c7b0840503222d320c9c75902d2064c0c88b1d165642ec27a47599bda1bec37f90bb202e3e7c5cf8b1a8adf0d1c784407b964237b4263807b0dfd027e083856f13b6041c04f856f136e00141d789dd02db0de44a9899513b2154499e816c8adf177404fc107013e242c4c081ef13b611941d5890b01ea0bec193926b259d11964ee89c5102a474c0e887f113ae27ac4b689d4813f041c2b789630ade07bc08388e111be290c3a683ab01ea027c274816908c91d360d18b350eb62c140e891d3165a1bec4b6810c8adf153c0f78005020e15bc49081a312ca1a5437c895107564a2c07a939d12c219dc7a846f988be1b1c4aa456f8a9e07bc083856f0dbe28f45228553206a25b434a8563147628fc25986330d5603d48fd8a01060217662ed877d158915be0f78107034606042b783ab01ea176437d8ef321861ae62ec87050ffa1e343f58b2912da2cba2b7c1ef020e080e3c687c3206a25b42b78203160d15be0d186b903021a342b78acd08be0584590870d165d15be2b78b328d1b146c0b4866b9b6a37b22dec1a31459119617d80bf1aba1194675450394024634539435186a22cd21facacf114626c21d0c4e10cd50d463a68a42868329041de8b02800b0d040838005136e20fc42089dd074215841d983af13b61a5445689d90a0607b44c083510ad2275443589d725260fd40ea435193a614741a889d513d621ac3fd89d705063fb4081816111e6051a1a8c83f108203742de835113ad16f628e8181108212ec37c851f979e2652281c9db0abe158441f8841121607bc0da860d13a623e44ea8b8d0c22131474943a1820e0d044ee8005136e0ebc4ed8695115a276477b83a11f42134c4ea886b13ad0e864db89db0d2a22b44ec83a10973242c2a881810972275c4b691e513aa274c40c89ea897320fc4208dc110d608ac4e989d5034223e21d0c89913010d0600285dc83ab488c3ff410da22e2c9a002c107000a276c59a810d0366290c6768101164e2cb4319844b096e1eac582869903aa140c282909e83ab33b433781a90d3216f20d9c8e103662cc4566868323ba05840b8851f0d221d342d6833e836706040d18f88821b00140838b3511c2276c4b1810d148638b41d58b050366070e2508b30836706a42a481690fa2407c332807d00fe2a1c7968b1e821b276c08683ab160a1d34363851f02c72f54598410d91be23844ed80f5076202fc3f1809f96621544566868302e200d2002c09f03aa041c1a08ced09b2154c002854f148a068c0868b33276a128c0b08b210382147496b410d8302156c3f68169198e3e1c7ef400589b22ac42a781b30f1e00141d580f50fd61fc43fd8ef30e06) (q (ReplayFast.packedGroup 6 0x1cc36581af1efa3b648e9837b1d9213fc28487790c661914321899b0852024c4f040b3813e00340028073016603bc4fc86f7122a27b41dd89cf01862f22077c09f001a07240f780ef07561f840ca40ef801a20540778f8106061d844b38efb13a227ac4e440ef801a08cc409890e8167027c0028073039207bc2a9903512da158c259812f001a205407880b313f21bdc4e740b3801a02cc07781af138d03c6006891106060fe2077c51d001a02cc2908529035e0d0448440b3801a478c4ff8916813f001404f80ef069e0ecc035883f108226dc4ee895313b213842a88f03016603c44ea886b13ae134c2b18ccf03aa04dc3db809a81e3210441f85690aa23c0c2708ccf179e026a059c9dd12a627642a880051e061384420883f039207bc25c8379132a333c1e091c721a213bc24b91fd01660e542a040ef813e001403983ab01ea03bc4ed861313ba058c0c989d513d61fe43ed80f0832701cc07a861302c6277434a855309b23e8409e819303421484293896b1a96207c4eb87f10d6e1e4c7a581cb06c5064e7d08553108220fc0c989d909c215a47818683199e014404d41938d2a210441f855b09be151c6a587f11de61d747af8449076a06e46488f3f008e1dfa0b1c0f50392242c0f782fb02c6135c4ea41638aa625b42b1881f13ae12cc3e740ef813e068c1d580f5000a01cc07781630326118c0e18b27166a06cc06286fd0df61c0477987390fb63d7c81283b501da4a2c189874f150e0bd48b382b5165a097c26982388387068c0e18b2903020dcc0e08b328387118c0d181c90385064e55881a3000a01cc2a981930302101459881c18a360702202c8df061b3c0c341803483833fec0b48db4832713642a98ab103460eac00280730a9e0704471818103262ccc2b48acd16420584101c51d02f507062a78fa1027a13642a981a301ea156c34a87eb0fe21fec7798f4b0e0608340e083b502c22b343f688db03720c4c79f877f019601140d8c04720f20d742d8847882c7068c0e481ef12c6259430981c3206a04be945809c81df03d40e48115017e07bc077862308c64d1a077c1c9022a07bc07a80bf206a25b4495916d033e334407786b91659027e1d7812f013e276c4e2890b13ba06c4186409f875e04bc1d781c9000a01cc04f8b35160e153c0c08163222a1a343e18b3309462b3459081610a3a19aa04fc203075e101433781c9013e07243e1816313d510161d883af0392001403980dd080a2c140c089330d8e474c27f8b310de23f34566440589b2154c55881c9000a153c93d816320561aa4332860b0926124429a8457080a117c56688bf199e3f2a202d1590d21080e11989630df22592097c1c9022a07bc097846513b504be0e4811503de04540e482030e99030e17c84c501860f44377812e87f3003440d89ca817b00344f789a113ce184417f84c10bb602f494c43f585fe1b121c3c00d130a403c4c34353898a02f21a7c06b13b50d16006898d12fe3d6c4c3434188120c0c1e8875f0ec21d8c3b287931df6405c37686a9084e3fe4097860b07c218ec05d8f9109350cf67be83d11fa2063a186c46d13a90b26466800d10950a56520800d131109ae006897e84672544006890882db2484083c00d120103ae51d800d1305039e4ad800d121901ee0d784f280ab2c1c57f818912ea2c02002c10700f6015400289dd13b6039c4ea84c30c2227ac3f887f91de61f6c07580f102da26da078c3c113ba0c9c1d5831324024b3c07a874f05ea459c4eb84d3020612bc25582d90a7614f41d440eb875e1dbc1d840e793ba276c4208ced130206c407389b706f2147a073c83f10820eac07a861301ce352c35285470cca03c44ec40e7864e13643fd878106260cf41e092cf0e9e274c562904913ad01ee02a807b03da157c2b08005020e01ac07383ab01ea03ac231823314862cd459381a3018a1bf437d87011de61ce43ed9025223203b41da928b06261d3c54382f522ce0ad4596825f04734b0c2574233820e118c337806b0466291451e869503860314239847107c2130425b8a3b252628fa119c10708c601ac0d181c3165203141b986fd166617c428d81690e821f1425b8b2107c24a4c59741c38cde352c3fd8703038206760b08169159a1942075cab100d603ac52188df033a2cc434180f0833b06040d185490a3605a43b981c1076a1bfc189874f1f3e30ac5e781990dc22a1c1f0808308822c7a075c06b075603d4558854f01d621dc52287eb0ff61c0c3c08fe5033629042708acd0d0615a41fc837502c22f4c51d81bd0d221a6c05d871f04d6178451f8ac51401066e0b486e1038206f41f081a10176123c248853507e903ae2a7806b075603d455881a3030203ac471819316662b342b48161069e2c840e0851d0dfe3e7c0cc808303722a241198be48327238c0d181690ee607041da86ff18561b841f083131e7e032c0c3818d1496123c248853d07e903ae2ad86950fda03aa078c3f906ea1c1a075c1a30a9e1fac3f887fb1de61c0c8129119038203b41da816103222b3446d83131e7e06e4056874f0efe3bb483b80f081cf01ac02a807b03da157c2b08005020e03ac337806f02c6039c083927b22261f0a0b1c1a30fe21fec7798703223207040b08169159a0d0459940eb87622ac403580dd01d6290c46f8b35160a1b1c0b18b3081d7) (ReplayFast.packedGroup 6 0x1407780b307660ebc3d58ab1001a2634413897d12a6262427085511e0603c409b828d078248cc66782e92482174424b8195013503c67d08ef709a60e1a077c00d13f2262c0808ced13e227b407787ab139d03be25b8633001a0ee434c858d12ea20143af87990c622794049899f06f63fd2059d3dd15620144006809f000a263405983ab001a25ec17c8827251613243b08efb0ed6154418640b3813e0144006898d15620ec4028800d013e25fc1dc8695000a01cc059833d031e0bfc3f887fb12f23d2c3c08093244a418c35a89830bae13fc1c840b3813e01440068827000a154c26c80dd1f4204dc05984e107b22b3434184a3199e3f2c3488525051e115c2f080b91f4a14fc33e8bc081670374006882700e6262428d80b306f625e40468093244a16dc78c868f0bc221bc24840b3879e2e14797406f80de0ebc028800d013e001403980b310be218c4c5891513823f24181837701da3b043b187651f3e1bb40cb812d02d613144fa80ef13d902ce002809f00a20ebc00680f1025e245c4e1830306ee082476080b313dd04be028800d0d5e282c80789eb1b92457c3fe88b1133503c6006898d104e25f441481ef09fa254c2a9903513120274495830e81670d4c3b0406f80a2027c00280b30aa22204781806f1e921a0c0068827006901be4408051013e128403740b380a2027c05983ab1e921f84006898b131a1dac3fe876925161322059c051001a027c03780b313f224544e7849f12dd02ce04f805100de0ec4006800501e2219c43289170ea602cc4f740f1825e03c45b5412f831647c4660800d1212195c05989c881e3062c8f88cc1025e195c07880b30cd104be0c591f11982003405983c7121e2e1c807891081e3146c2a383b908321a54193807306063e0490e893d0ebe1d843b186650cce3d2c77d8f9f0d22418c6a5843b087a10d4286863d0a2e06643958c3080df00344c5898d02da07bc4bf830307720d144b6833c80a301444ed806f0bb9030e26c849080df01bc028809f27ba290a037c051013e290c0378f49160901be59a800500de2cc42a883d90d06062c1b7869104e218b2037c699035201cc7fd81c10df605f42868f4b0d661ac41da8633165a401c5c3809c80a3027c0028051107e21044c089dd018601bc4db83af12a6276407789d50e9621ac4eb818b245d03be2a88f0309c206d447c892b123a025a061c98119da130a037c051013e26047a48051013e0d344c08841107e001405983b080a3177404f800500de0eac0618ab101ea153c7a48a450fd61fec3818fe500a228f4062819d037901467a488770aa613640cd8a4109c21a0c2b48ccf00a21492061c06f075603d404f8f491242291434a8a4d02c205a45668a4080df030c04f80ef27ba01ba077c3b10a9e027c00280730aa633b426c8a2d148a1b9c0d483d9159a1a0c251816101d6149428e91bd02fa05ea061c54f013e0014039927b01860acc660818b1b9212841e391f1013a0f545c3837106da0e2c4ae8b2915fe232c46786691646089c1a3802b0352137c445868d0cda18cc25f82a70d223fec333850b0a1a05fc0c1844f089a175c37f85c720a1030e1d880050186027481a81ef1982062c8f880b28187027c0618dc91459030e04f80c31b922912061c3b1013e00146e4855300e624840f7903512da158c0758a3f0966147494186331ff21de43bd901712e21c5c3ec865521dd02f628d8169033102ce0c58553078e0e2c6e4836d06e2010404e8317047a135450d409f813e02cc07880ef0302027c0618ab1016600340e4800500e60ecc097855f026e058c4e1886506ee24a44fb84e11e06064c50486110a9649d414683b505de0ba49208063047a02f424b819583aa3ba20c9cab1057d058e00687b7246618a49ea93910ebe0bfc9a48990825f060400681c900e63e8450486110a9604bc4e1837712520a3493a89f7076a3bdc9528139248202f2097c54b0c22060400683bb201e49d41bd837713221f4c4de40c38166027c06180f1801a27044fc837707c903be05983ae8187027c0e481ef000a13f41d983af206a0274495896d22da1eda059c09f001a0014059812f01de030c1d586230e5203c44d982f90f09030e0c0800d00e620540b18695018604dc0c989c90c22152c4f592750fe21fec3fe837b1e964f543c0876913261acc1e8809309fe142432286430852271a0c9c695001a1b2c0d785e710260dec7648757133218a42524163801a274440989ee8187003440a80c309a6158c297854302c627244f585a10bea1fc20b1c00d03920cf40d783930bcd04be04f800d025e27e41f2837b0d1504be0c0809f001a001403989f90762273c1f28ed91262474c1bd84ff060e1bc44cf8199041e48940b091ac81df13642a98181013e2ac400680050ac604f407783ab01e221944d98737076a3cfc189851300c2061c0dc8029008a010c0d840f183020eec39b928b078248542b5837b1cad03be0c0809f001a001403983b1102a03bc4e886cb0d2e06bc7c2837b0e121c2c4d087571f3e024c1079225070a279c34783070a3a3f341ae40ef813e003440a800509b2154c2b1813701861c3c85984531dda324428a80470b6e026c1ec91bc81871a5400680c3139618cc99d8ec927221ad43f885210a4e0bfc4028d4b13261e643258093093610244e340c3801a)))) (q (q (ReplayFast.packedGroup 6 0xe5a2cec01714350f6600b83d88613005c1844109802e04222cbc01727190e2e00b838a8167005c0594593802e2252068c01701a10cfe00b833e806b005c01a430f802e0c3a2c8c0171781163600b8a4e8943005c2504341802e0d022c4c01711f1160e00b8be48afb005c5eb4179802e05e20f2c01703c915d600b894a8adf005c953456b802e455a2b4c01714bd151600b91f48a87005c3bf4533802e2ab2294c01722b9125e00b84968a4f005c7bb4525802e3f2a25ec0171dcd128e00b8ee48823005c2c94029802e00a21eec57f25910f6e70f88b71cc90b4616982d0851b0a3407a4247848e3872197ca3d001a2612194c2d702890b36006883882eb0034432416783f207fc00281670a4a1e5c19741678a4a00143cb81f903fe0ca20a8c1fd03f2497c88280f482170b3470380f481e31d8c7cf875f1e963bcc7af8a9f1fd902c600b81fd0161009e08881ee802f2ac400b402389fa1c2200fc6952381005e011801f01e216242be8863002e213c30e84c50c220ea200bc151002e009c2c883dd12da3bb408581ee81e305841ed800d02d2059c46e8e391155008e408800d1041007e0a883db002e009c2c1857d003e008c04a8411105a01f4440929302ea211c2f580f08823007c00b8023012a003444e807d0821008e0a88017003e008c04b85e9099e128a011c023001a3be4208c15107b6005c0138881252605d44648c6f098e47342658c708047008c66081ee804705441ed8017004e008c00f888112da4a4c0ba860f109e358442342d199f603d2155c2ab05a203d21abc3c106ad0e5e18983470cea0cfa11bc3bb0d2a08da185ced5262203b431491c1264908de31984090d6a3b2440285270f32126a07ed1c3069903d611b80fd01ea0c2c4bd83bb13650c2e25e81ed279e12f207ec0fd135a12f41cb84db09b226a44d589b30aea21ac319830a872f03f44d6839701ea12f42088ced12f626cc397933b134a1d7c9a48533078215ac1bd8e8c88230e5c00286230e523a9a185c7e70a5103f61cb854301fa10441858ba28823114c2d084bc81fb03d41cb84bd09a604044bd8575136615a42a184530aa63e8428e8831105e2ef424680fd02660f8427393991dda18a420384110d6e3b243af877903424d2421285ff175e268a2a1c6230e520ea21cbc545135a0e5c4d289b301ea150c4bd84b30ad213044d584bd0a8a26b41cb89a5136603d42a1897b20924c7c28a86290d6e1d7c9a48fa9134515a625e89a9192a15ac90a855b86f60f3431492388a8b0e5c4d289b301ea150c4bd84bd106220bc25b84bb267626ac4d4875f0de215a4294886d0a6615ac90a837b07a5150e3d584bc872f12f42a1897b03da04041cb84bb1359150e07a81af0aea259c4d986451d9114fe1ab82d91ee512f607a89b30a7e25ec2ba89050d2a12f44d283b916a6358a25ec53f12f6457c25e453f93661f840e484bd07763df44d281ef12da188c3948968897b24144d680f5097a25ec49f89b2897b03d44d68905097a372490c84bf057d12f607a89ad120a0e5c3f084bd136618cc2ec8d628a674a2c4d1452981ea00344d745098a12142a292c8a9001a20ca291c89b001a20aa290ca01001a25e228fc23d06dd14361e88e711cee18f473c43d187a2191c3208e7a87a30f44739450b9d7619143258ebe8a13190c3268ebc8a0f175c34a8f430d2114065b48e54857b33ec15e8e06880b0d2c20244ff951629d227ecedf0e2e4ecc29186e089f7068c32d911889ef12dc1d786330faa193a27ac4c10bb6269a279c6830dc5004e009802702b20342278c1031175135e23c91188993178491b436b862a0daa261d143225a0b4a0b5c67102d6384225cc55b0e4a46ba252c6471cc9128e1ee83db087d127e1a68159068d0ece1d9902687b32f041ec447983021c2c7cf80bc88e740dc8014471a0be2662232c3bf2241113e0418c9a889b377c3268de0882f14f4299848f058e1232149c47d0a0100660118019002200841494415a27a3dac89d43f9869a0fe41a74293a5d60a4a202c3490fe613ea1fcc34927b10c2616982d104360c221f2c04500860d321efc68106990f660028b4287ab07fc0fc834687a318ec73a43cf862e0db21d9c665060e0d3a1d8c11503350ebe25b8ab6819f0a8c06743ab800a1a4a1d4c005241d0e560029206872700148ff439187be44d21c3c005209d0dce2a884f686c704d44724361805a21ca1afc00524b903a6074800e86bb0014586435b800a45921acc13110450d5e0028f7086a700141af434f800a0d6a1a6c00506c10d1e0028358868b00141ab4341a3e20e2a0fbc1f714210cf6002921a861b001490542bf800a4822085c11102a2042a024c00504320d8402482ca856b1a7486242b3a20a498467d40fd88a6133495e80fd149509c65fb8bb504be2fba11cc98d001a2912104c00d13a1075659a800d13f1072e3418690838719ec69741bd89be151c3c341b98a96284a0d9c3c1075101462a5805083631de4973419d8772263a0cdc07d10e9065e34a8699139d06561bb83bb10d1064e0d789c4831f0034182418393e20034596417f948600344c541638b8a3b02097c3b90f9904b60d18181038103c62ed8c7281df4234838406580ca3bb2059d1f122fa034204fd18305dd01be03080651ddd014633885450d7d00160378051013e) (ReplayFast.packedGroup 6 0xf43bb86d905e610ac0a08ba8885707e42738511088210fc32a86b285e713844aa86c50096001424684190d5e1dac39582f30b6a10ac5bd871d05da224c5ad46af8b72138410786ae8d8b123464b46b381121512357c30106062a1234dc5b90cf7001445c46618a7214d42738089027202e401445b98cc216e463246618cc237bc34846618e3200143e0448d89aa1232151c00716da0a8c5f8448d8a6a1444296848d091e110421f8655058d1906726893b1cc515f624286ee8ab719043268e68890b122c9f4415789ce055c24244138d5e4fba1f4c34924c9043e209810f095501c6289851109ce01c2185c5b5009e088215ac1d3136d08de24193e68047068c011911883d70b6408541d3846e00344e181eb12fa074c49f89bd099e0c0c08a89c10d2a0eec18581ef137613146e141d3801a08dc4e189c10d2a07ac4be83bb000a241c0c083e90e6e26f43978633136a1ad4764880703420f04146872d056a074c076809e87d3136c00689c303d625f464a899105fe156a11bc237001a241c4dc84c7001a270c0f5897d06063df44da83bb0ba108de00689c103d625f44e183bb046e18a431989bd02064c7c4dd818110261cdc33d89b4846f00344dc800d1386270434a81eb12fa0eec35a88070e5a200c77d816703023b2485393250e6e06844da80ed13d626ec06e83e9137a12ec11b43e98aa63bb45de85150a22186c2be43b185f203740a341eb801a270c0f593dd120e0c0c7e480ed22be37244de8991097e25c467441eb801a1d944e1869907724f744838303078e062c33081eb0a720fa436283d30c661d7c3b189bd1e963e7c6e487a30d660ec49e943e9878e00341bd83e9239d19863b2800d13864f74483830302223d6c4de458f8b1e1a6a2eec551114d15ce24f85728a170e8c28540138042004a1ecc01507b1087610e82ca8a7f17848c843d5831a17721cec3c10a7d0d8e330839c80d307ec03440ef83fa03ba167c04b06c50aa615482ce8597441416543a387aa059a190c3c125d612f41d182b50642104232fc1ff0cbe10421c7c549071d00d634180348bb312ec2ec434183160d021fec3fd1546428416845318a6228523c2c0f107a51e0658d800d13c11dc603589dc8ed7001c5f882a51849066e08a81a7001a066a3a2c2ab0dbe042a032c4530aa60192342c32700d517064f2800d163d01c6038802882b300143d0833102ee056489f42078492081a1cec39d0d0902c602f80b0823b1dac08e8cd1024e34ca08ec12126f5046e2e08dc31a6e047463f4117822e00243a2811a8d37149c34d411b82363182169c21105a50e5e08b80ad02360e5c6304117822e1dc22b9c57306460cc23bfccbd193e0abc6434069814e01a401443a7892e0e9a3a2c3970e8a00223becbf70a810e5e3a2894281df17241cb40978b5a249a032c06501de025a032c05f00c9026e20c809a823f389c2108c8e8237048408d8c50822f047c08b477199b604a44a0476fa21a33f23b5cdc319e2046469b4769820619ea106c75f0ec23bcc7a58efb1e7208323b3d2870d81081601882048ecb26d40068ad4822f1d1466d81171a251d6e301829c8eb316d4307475389b2154c3a6474f8b6a1b021e1c3c307491d36248848f0b6a115430745c793ce18cc4f0450d8c721422285c4e50b8d142628685090c92142a3a0c181126d10161288e2e87f31a0c1fc834f069a17a4202433f86260cfa14fc29f111903f614f80fc82cb0a7c0b246c1853e1b021eec29f07b915b614f87b881eb15b407a42b3853e0aca261c4c301e916762ce80f4857b0a7c15e43d987b203d220bc41701e91ce688e80f48b2f165c07a43f9853e0fe2149c29301e9006600c80f48093012407a472b853e425a394c29f2121067e14f819e87430a7c1d04725853e1dc2007c29f001d1c8e14f91a88d3f0a7c34f471f853e4cba383c29f20e9164e14f85928dfb0a7c394449d853e127237cc8fb01e91bde14f880086bf0d7c07a45918b2203d22c6c58d01e91bbe14f89b08dd71ed407a46e7952203d2074c29f01d10d761ae80f48dbf0a7c86d46bf853e1c8a35cc29f0ecd1ade14f8f9286230a7c188421f853e087a215c29f08551ac614f90008d5f0a7c86645758aea03d2349d22d01e91a3614f87f48d17448c07a4689a26e03d233ed0f101e919ee91980f48ce347ec07a466da52203d2335d22501e9199e14f923a8cb70a7c93340e5853e03920fbc1f701e9196614f8df48a8b151407a4657a38a03d232ac29f2355194614f91b68c5b0a7c8dc4625853e42ba311c29f1e0d187e14f8f008c33186407a42c7858e03d2108c21101e9086610c80f4844b0a7c11242b9857203d2160c2c101e9037e06f80f485770aec07a4291852203d2147c28f01e9035e06b80f4841f083c07a4221853e088214ec29f05390b4e16980f4859f0b3c07a461b8c3603d2109c21301e9086e10d80f485970b2c07a460f853e187a069c0d301e9036606c80f4876716548e9893102c21fc41d945ff847a149a144c289169603d22fac69909710cfe1a3834f0cea013c19f40dd81ba03d2184c30901e917c695880f48bbb0f0492245d187820cf20f1c1e30051171e29986908b8b0c4c1a3422f9eba08ba275d1ed11660ac46c38ea109d63aca2dbcea71c3a0abc73145a39bc6365c1578dbc872f180c2084017802e)) (q (ReplayFast.packedGroup 6 0x23c2065c0050b450146110821f009e0d3c1898050816f00141684051800a014410f83f90b5e088400886230caa228415584eb053a02dc066866902ca05744aa84db11a2032a0aed2630cd102de00285af00a2088400882ab27060a72028c0050b5e0aac0288587053a00441128317069d014605b834f00a102de2f480b70bae129400285af093a19ec10a82ab03f214cc302861f0a820a6c0ae862d031a0e2c0dd44a5800a3c6c27588a10aa6157c0b28658893b19cc11240b78b5e02dc1fc86f680bf0104053805e88d700dc3b744138996114c2a98f59203a43ec24742bd8a4e0c5c1a341c383861042158ce6316ce39a2072c57f0b16187417940b588fe0134072405180a202d20d3c9991336267c80789a080a301ac00282d1093a1ac43a981a705860ad47338ead05f219343b889db13b22754753805109b6274a0d3c00505a216bc0d38224816b02d400282c3064a399a05ac00505a2154c358874d0ac202d20d3c04f0d6212740028753058601ac15a8e671b0e0be423540b5800a02d40d386750825069e24e80050cb61a7c999806b1e4e0ad205ac0b51a7202d400282b0816b00140d382d5016a00149f380ab033e154c81a82750ac60a5c167877e834f00142b3848d000a0b4415e93e7008240d43bf9193034d12362fe83e90d6e1a42066c5530199119e2fe860e819b1154066429f853e0b42221c2491c6910ae215864b094910ae75286491cc510967338ead0c863ac2202d3ed1b790ac64928de31b7a0ac467743f1954640d478d43e98bfa1a321ebc647071f19347334385808a199a1c0d27b0d322c120c9c193035216f20c9c19313010dbe02585af04490d567ac85e91e350cae195883485a703641694339830e145a199c6950c2213da195c3331a320cac690433386720ccc68b434b8006469a192c2fb05f20702185c2ff06020702179c1f903fa042a167c48327d10b164ea84b713ad0b0e231800d0df9082e0c184bb0b81071625f84c7163507061058955038224844858685128e068c3a381c48417242c34289470d0607164b289631216070449083b3067e25420e0c1c5038225420e2c90b0d0a3d244a341c183822554485806b12c6259456681610b2a128449041c19216258c2a781a912ca1a642ac84df0a3605a43638949124219940e0837d12ba154c4b690350ac6257c4ad84b30c661024153844903161a4485d85d70ef21bec1c08425038a182c5d941c183de082c4b2890b00d606a434c856103160b0c1e38dc902222e1c2509131034e255431490b103810b0e40187171e96242c0d482c512c5082e4b2869912be242c2af8561035201ac4b1854f0586082a162d3511ff62552161c90b0a9e06a44b286990ab212dc25d895d01ce2aec4aa8ffb0dfe1c1461587fd1dfa0e3a105c18b12ca257c31980051842307c75485170a560a9c2e7895d089237241a0863904160fc49a142978336069c073800d010621d2084c10909510a16040800884870f1489c420b813a069c0564153993e101472a41359cc2327c732820b1c5d041e30185f7021503d642f800d11bd032e6c18d8508d2338a045c00d122a022c0838697035e0edc7c287090eae0e14183833d0d96259c1bd84ef0c8a3b2449a408b801a00146e48903122e0dec1dc8e8080bf017c01440718c5246fa003c00500e21a3c00384e10116032c7b38bb0819701c400385bb09ca138434383550cf5022e03884e1000e16ec272868706aa001c2708aa308fe19ea038c69100e2138400384e509ce032c1f4832501163d9c33d408b89ce01c4065800700a6144c16280f50572188c2b6808b05b6401a07ac0070a5a139c03884e501960c94270843700a62a8c29a876b01ea30945f8864b068207bc5d540cb800e0c4c7968f5880e313840038aa300e2032c0fc84e50b22144c28f40cb89c2001c551807103f2144c065836f026a0b5415541358a260dbc27380b38476165a038c0070d620d3c0298e3e800f00140038bf0807b00344f640078b72001401e834900e2001c604860b043607e427280b304ca092c6118bd10b9a104409a82910c1104d617180ca816702cc00385b900e2083c24681350c222a0209ac0b3091a16e4038820f000e00343088998816716e4002803d00e2083c60480b3150e00344cf40b384c63e6c5ad40078b7200f41a4851301960dbc05982d5000d02ce0028bf1181216e401e8349000a0a04289836f00e2013c20c81f90a22309416380b3088610fc330889281670a04289836f019614e429a84e700760b8405c80b3183a2db45ad8c2716f600e40518263230246cc38e407180e200f400281350616054c5b641358b7200f409a851108860d24136828482a70a5c5f841358b7200f402785130b5e1fa41104071807a013c002848d03f214440a9876b253e02ac2158135027e01c422181f584de19420a9c03d0a22054c7cd844282a700f4185848d03f2144432a803b04de110431082cf05d900f635785b905e60d2c002841903f21acc36280070d3639040a981f5087a2e2c60e8b7b184a308401e859f1aaa119c860873083eb0b0c0a9c1f91c8207d416386070caa09b45c58c1d18462fec5bd8bd1007a0f5c0a980a504860a1a362c5b90d8a19ea359c2f30a221a3c22142f385e6001461442f385e61abe0028bf085e7001460e869b000a10645c588c718ea) (q (ReplayFast.packedGroup 6 0x14841dd8f7d0ba2264a0cec9a1133e067476a84710ede26620cec995120626844cf8997098e1dac4cc8771033a05ca3b8c9951f920f0429083bb06791dbe4cf89770fad1dae2658903132e131c04e8297015911c64ca878b12063b4c76a862908e11d5e2188337083e196a3a6c041008a02da3a3c4bf13ad1d1616c814e8e7f0b6413e458f869a1b8c35d43e985960fa405b444f8bb6113a264c60702b90ac629984c90b1d001600282b088570014215429f800a0a7a202c0050809039600280e48c4f001431342f3800a0bca2adc0050ab519060028640848700141214135800a04d20a9c00502a5041e00281068643001419043fd800a0ff2070c00501c11cee002877e8ae700142b94739800a1d12298c0050a610e9e00283a68b6f00142db46eb800a1baa1edc00507b5091e00282468e6300144914151800a0542159c0050565130e00284c28a0300142804309800a0c22396c0050e711cae002937c882b001420a4293800a0a4a00cc00500311c9e00288ea8e3f00144744269800a09a238cc00511dd1c5600287f68dff001446246fd800a47b2373c0050dcd1bde0028a028513001414446ef800a1ef235dc0050d751b960028fa2843b001410e4331800a0cc236cc00526710aae00282aa8d8b001447f4571800a15c2361c0051e4d1ae600287a08d1700143454689800a1a2233ec0050cf91ace00291ba8cdb0014336469f800a349a34dc0051c9d1a1e002913885970014165467b800a3efa33bc005183d19d60028d068ce700146114667800a348a330c0051c95196e0028e608cb300146ee462d800a3a72310c0051a9d18260028ea28c0b001461345fb800a3aa22e0c0051cd116f60028cbe8b73001475745ab800a34aa2d1c0051d11167e0028e1a8aff00146cb456d800a321a2b3c0051c2d15960028d748a3f001472f4513800a376a281c0051b0913be0028ba6874b00141d244eb800a3992252c0051bcd12760028e2e889b00147064431800a398a212c0051c750f5e0028d248793001462943c3800a33ba1d6c0051c390ea60028d44873f00146d24395800a36f21c7c00518f50d860028e8286b300146874337800a327a182c00519b10b4e002839e85a3001472642a3800a326214ec00518c5093e0028d34849b001472a4245800a32b2114c0051a91089e00287591a7217e42fd82a30a8107ce309801683d70014752405d800a01720c7c0051bbd042e00282cb0906042a0b9ca73001a264a059c371062a02ca090c0051b9d02960028ba880bf00147cc405d836a0f0a028c005048900b62a1836c802f001400b802d0382003448b891500a2017c48181212656200c77d86a50cca27ac4878d4b0a8e25547ca80e70dc63a6c75882e705c60b741558d511c7a394423f805d014a3a9c25d80f3104a1b92090c3bb1b9205b202fc02d002e070400282ff1ccd00fe002804b02e500b601680051cce3a9c0938d29024235440948cbd05e6017c02080170d724514230830107ae131c756908306b210ec1398ea1007e38820b9c2df0215053e002810a80a30014733802d0c8a3a9a016c4b30751005e00280171d62399c01682d10c8a1b0c753402d894a005c01682ed000a399c00b8eb10c8a1094753814f02b61134028415b8ca20ae20a7c0051d4e09cc3618051894a0e540a2402d805a053c0028d29094a354473380171d62045432284251d4e09bc2d788710d1e106421e8cbd00a2063c9b0414f800a005c7588e67048219142128ea710e210f424e8cbc805b001400b8425000a012c00b8eb11cce0bcc612826f0b5e173432885eb01a6150c32284311d4d005e0028e6705e630940168e3d029e056c13782d905c60cdc1558e9b0096194411180d3002e3a1c1318543206e32f200bc0050d1e3a1c1e480170682140a0adc0051d5a00b471e829d05b20aac0a0838f1d4d053e002802d03d638f2016c005005a378a019c15b02aa0d3a016c005005a093c019814105560b442d78143197a399c74381911b0e1c7c2778228805b001401981411a52050c65e802d1cce09342528d5101420aac168824f022a063c38e8419066e083c1698e870322361c11383050e7607cc0a78172844f0014277418f8da61b5c36e873f031e0d82019c005049e0bcc2528c250066051c16882ab008a195443c84350a2e0636147854280670014753824f094a3544733822705e6045409e8cbd049a0eb406e80d901a613ac2898e21057216bc72887bf0da21cec38e8305006600bc7508d870cda3cdc743837703a614940c691ea8a27093402e8031010a1b443698f5d0e2a1592275c00511690eb61d68005021604f465e8107053e399c126824f05f213aa27bc5ab0cbd13ae002822704ea1a3c2e291df14d10eb60028e67027a32f4127836f1d0e0be4114c005064e09342528d5100ba0eb4114424f800a378c0028ead049e32f4733814309d513be1e482dd1d35093e0028e67094a354414387270dae093c08a80731bc613bc694814705a24d8412a84191d42136478f44ef800a0504275c64d1d4d129600284a5000a0a7409982ab1d4e399c16f86451d61129609d8de2893b098c743444d8286378a14ec0051bc50a6e002844c844b0b0c9f393e919e508860028566843f00148a64215800a23da0ddc005184106de6ae86771b7505960028de082bb00140db40cd800a) (ReplayFast.packedGroup 6 0xbcc4388651044647cc18a85448adb18fc2fd45678b12009c09e825884bb181c12cc2590ace0cdc12e844c8acf098c12b856c84b309142b382590499162601383950b12181c2c6426582ca09940904589802e0e542c4838f027e192c0c7458d8afe095c0904589872a009c1f8c26302410f2e2db82af078b107c2cf43a18ce6192435742518c960d841288c8a86db108432d431f831e196420e8164846710c4275841d0cb5078e31f863b09d5074e2de8609084216e20e0c1690e8106160c281e282f33bdc1f84079816e493c16540758d2a146c0c0854705fe0f2c1e98fbd079a01d403c8761035606b4315862f0d923bec3d986a282db102c073408b81160702059c671004d022e0068917016608cc045816d02f2074c4988967060e0be43c5820f0cd61a3c1a3417981661ba4119408b8166022c11940b3801a0f0448b817902da07bc0594179801a05e47a4895503a6254c48a42978436053a0bcc17906da08ca0bcc5e5036a1544006880d078a22bc48889170c660e84396818b1f920c7c0bc858d0b12471c781887f009e1a8414b85bc874315440068915074207ca2f2c00d121e06d42a885e48b1306d42a8800d0b12243c2f2cb8d032a24522c4c1b5001a20342c4436d801a245c375837b004e0ddc0e981cb0bca1a0c79685ed06da24040f7872f12da24421b6c36d0dd71ba40e986cb094205b2374d25302da022e1e3808a8d4f12cc260846c8d430b7c165468b947e00344c34689a55a039a33ec9f3001a2cba232c40b228e1192336c9db00ee2c9a329c3370ada0a841514617991a09e401343a786360e9a2e3c2f3091205422cec543079d165627080071e35148e293869084a309441318e30842b0854290c44701cd147e4e5800d1601144e81a80e689df1c5c0b48fdf0f8d129688c84d70e12107c76f86e0837306e425b867685eb4a2c2f882f5004d12362f8873488e3114c236d0ad01cd104e2a98562876320f4013433d8ac202b213fc219016d066e15582cb0b6a1872095d3e902550656308801681cf039c0cd800d13cd03ae181839481cf066c0ca80e7113203ac1dd83c10a2506560cd800d13ca271c0cd83b9001a210c42280e704fe278c2778513032a0cf41e382b512e603aa19ec5510d0612943508b9b0d4e005a13fc4df0a8e06560cd83b901ce003428983c701d617d400f8253089218a42e385a1121905ce1bd807d1259039e07380eb02e6066c00689e504fe271c1e0833d03021cdc2f882b50a3e19140ca40e782e6066c006827f138e07b41e280e7067a12fc8af878082e7066c006827f138e0eec07581ed22be039c3c084bf02e50db61bd812e84ff066c00683b904fe03ac0f7872f1f0a1e04388880913ca4f0c4098629263e277a13fc19b07721a640f680e7033b2d4c097401fa14e0ef400f419b84fe067451d895b1b92009c0cd809d06160cda13fc19d27ba28ea0cecb1f13a62c843428add04fe0ecc0ce8afc84ff2c844e985f107662bf20d2c20f04fd05ce6e48297013a0ec2097cdc9004d04ae30b801681670eec289403586ee0482013c12b001a2a1c0978173004e133c26a8a83201e2a02013c12f02e604ac0068a870d0a29a434a8035125e148c0138a83097e403c31986ab1502154c81a81ef03160f1c473836d079e02cc2ce402782e600d40d29035004e3b520d2c12b001a2a1c01a892f0f1a2a020b9c12b001a00d40b9809d125e06941d8c0ad06e715841c7417394fe131c4974035825e04ac0068523150e05cc2a984d90ac61a140f68a6914020dcc542837508be00d45394373825e04ac0068a870d0a29a40b4859514e617c40cec3570c26123400b417382560034543812f1502403c5418101140204ac0d1812f001a2a1c34a868525a629a42f883b0825f04ac0068a88825704bc095899513420dcc0b981010a4206747be437386e604ac097819d132a268423683bb133e265c238899903021cdc06e85f1082619f2238c99f08c2184426084710ba34fa400b4471933e18443b786530c521da2236c9790f5604aa1b9c995134204ac09781010a420eec4cf81810e6e0a347f383c10a7614f41d2419d932a2684095812f020214841dd899f0d2a0be4081819d13320dcc7688629137e1ad21b9c995025604bc17c819d0206134c2368373034d11b64cf8995025604bc17c819d1332040429089a1076311b40b94373932a0be409580d9025e06744cc89970982267c30884d3051a19b41b98689076226742a8905723ba2e3434190f8876313041f1862c86e7265c4cc83730c0e2aac4ce41a7851a051c345867d156a16d48ad82ec833b040c26985530e1e037485984531e460ec2097c12b134226544cd812f034e13642a9856303da1484397933b13261d7c9a485f103a504be4d0899b0c6604ac4ca82f9034e13642a9856303da4e44290412b93422654481878b08e22664095812f1336174425f893f057e22644bc412f933e184c00b84cb0862131c4cb840b0ece4c42095c12b025e0672095c471133226543c589031342266c25f893f0c6625e42e88fc901da25c437487d5172a04ac32989970176182c26a89190dd517464ca89a113363d6c0b9412f88e226644ca878b1342132c2e881731efa04bc4bc8629140d17464ca878b134204441e085210776147a238c9950f16240c4d0899f098a3b1c4cd819d0222))))) (q (q (q (ReplayFast.packedGroup 6 0x3c601781a9011600340864049805e03c404581f501ea012403540f583aa00bc006817f06a20742024c0f1011612fc13e823701ea062c1e3838b11ce012410c81cd0a4d08de07a80f10116075425f827d052208dc185812e846f062c1e386331b920dc4013838b11ce0b6403e852707ca32a20fac02f01e2022c25f81d50c6607d417a85f1017e4a347a4817e81e30754017800d01e207b40bf872f160a082e07a81f5033f48040cf835683eb01ac01741e3878219ec189806a81e30754319802f001a4f3c0bf8fa10cde2c9c25b872f160a03c407384db1be606761ce806a81e3060425b844b034618cc318851d0f3a143c388850521721ab4153402f805e067404580f1279e05fa078c0f1030607544ed802f04420f0439789ce833b03c40c189db03aa24fc0bf8303005e22644e783b9078e36fa078c0f1011600bc2698fa11dee158c4f6852f1fce039c7a684c107fa37aa078c1d5005e2b040bf89db033a03c20d6c027035708c410781cd0aea14fc15e419d87760f040f18dd081e7133c07340f184a6273a017c19d03ea05fc0f781d513b604540f1886110ba0eec10593251ebe03b40d581ad046e0f3449683d30c66016407880f3005e1b5211bc3c105f20bfc1469241004d082e4ed83bb03c60f0407a870b1de63e7c3af83d305ea0be417f82b5051a009c4368687248227d407b830e83eb06744ed81ed1f92022c07681e322be060c55081d4833b276c4e781d50772065c2ac819d02fe07bc0d78f850e5e179c929871103060ad440481030d6a18a42d08ed1263e14bc2248b9b13da21644fa419d877207b40ce808a83c70dec1bb802725160ad20e6c291005900860228021064603420cfc33f053217fa0c8cd0119a60a1c67a4157882212f41d34135801a08e40e68b288077131425f89e8805b041c165814f026a055c17682ef04620da4013803b005a04fc219830b04e100b609a8107029e0b2c0ab82ed04620bbc1b4803b004e00b41858004805b053c09a81070596055c1768231005900ee2c082cb0af2223c2f584350a2e162c01d814e82af451435f8618826b464c12c8026825337c46f9863f1b8503a613b83b081b702dc0a780e90e7602ac06d819e81d301cc00740db827a032a061c1e3002d02d673684211ce100fe16580b70c3e17f4188403d8e660cba007c0c3007a003c24493e880771abc0dd803b0c8a1812007c00f007a030c05a80db042a16a4233803f01ce17a401640db807a0b3c06140b5807a030c16780c3042a07d401e85b5001e12142b181331a721b04176403f8eae194c3628157083e0a842cf400f818600fc10a800f007a16a404580e1014e0c943ab86af072a039c949857d03b2044a01fc03d046e030a01ec0e90252030c05a80db03ea049c073803f09aa00f49f380c2825300fc01e80c308fe4f9a074c03d0649036e06180b5007e00f404593e7124a118423f80db0ca217a400b82a3007a022c03f80e681b70bec09a40b5807a022c17d814f01aa0b642e08017016a18ec1ed40b584b200fc061803d27ce1cec0a780ab0e0e15942308017089a02d432d8501066a4c1438d877507d61a3c37e40d580a209d4013403f807a022c00b80c301c2029c06a86df0c4a1ce439d804d007e04a432d85c10d7a0b5c3b680510f5a127206ac0c3007a022c07080a7015a1c1c281819106c100f600b80c3007a0f141a7842b0b920ac406d80d5055e16b49c5848701d20dbc0a78107053e0b742c98529082903a600b842b069e184c179858301d2082c21882a507920b42157c017007a10ac1e282ae85630f14073803d002e030c15883151e3e192c3ab43c98c063f8a1e2c03d018600b400b85e908550c5600b84310b6e0a9464b82d085470cdc15282a28563039c061873b0b6e0ac4211872107b500f600b86130c2a136401e42b18e76005c1e58756855f039c00b8757055e192c05642af802e039c3ab82af05620f142db42b18186039c00b8757054a055c055802d05e60dbc1a7860305621d6a0abc661083e0b4201ec03d08c5030e1e48157002e0c5406182c28793055c00b80b70556188c1fc83c9086e1cfc0f143c982ae0aac00b83c906290fe60ab80b70556005c18a8f1f09b20f260a382df069d055e1e4854505960c540a881470ace4fa42b680530d62162478d86b70bf20fe40ab84f08b1315b42a28567059617a4311456d8a8a4fa418a87530595159e2a282cb042a3db4311454586da0f2410a85b308cd0f261e4831489931c6430b84b18462009a1e4c4d927d10db62fe86b6865312cc2b0830d0247048c1e1431581160494259827d81160bec1864269822a4f9a0f1c1e30b8219242dc4127866e0db42754125824e09a4218812506b109a6094812307ad049e19b80ad024e0f2212ec27d004d0946180830314d1088e05b85b100f104760a4811d011505160a2822284930ca416b82238962022a100c5c30492449a0a0c51109c23d9c21f40cd89920332016c0270b1204f4134802d0d1e0c52025c5bd0b82098c2d1402d804e162409e856704d2088c1a485670b1204f401382690ca2034c025820104ba0bcc00b81410a8a0944171802c8a8b162409e802704ba005c0a0834f869e192c31e85c0869f15b421843158ace162409e80270402097400b8141062a09461288152862b159c2c4813d004e09a4111834f04ba) (ReplayFast.packedGroup 6 0x1fc1d3805500e6003c0bf819700461d0c0d28764832f01f40138073074e0154104800f0046065c45683108773051c77b43a780e60e9c135839d07631544039807f02820b747c6868f0a410e9e0398209004621ac28f839d00fe01f4079816d004e05fc073439d804608240ee820d002606c43b28ef70d0a05644e2897304a50e060ac839c8167003c05943118ce21d9217ecccf0a2e0264166423b95460f7c79b41bd82da0b3c25740758bee0c4202ac9cd001a2c0a009c013041201544e289cd0d06477401183e103623bdc0ac8253037a09ac16e851d00ea147c99d84bb08121de482c41bd802601544e68209004621ac28f807580aa004c4e68209138a07d401181b11dee05641298815032e2b340b8816f00ea0424013862906f60fd20d8c1ed064a147c435826a80ab0824009800d16061a0c8ee8381037a12cc0a381ed064a09ac28f851d07c201d40138055010606c20dec1f5002600345818acd036e008c2a78161001e3bdc08081590176034c12984fb0a4a0ed411d8f40836f03dc07d852480eb003c3384013801e004c0598209138a05a403a8253032606dc0de82fd028e0c9427a826a85fb003c4e281690a92146c26f8101070202ec06e87c504d60f841f1852b05f205b428f41bd938a1564076813302764094384802307023b7c0de84fd0dc2112413583e11fa906de0db80ed0206409428f870909de0bf20dbc00f02d2146c0a2814b017603740a387c507c609aa03ac00f02b203fc0a2814b01ba12cc0a3844f04d5004e00784e9041200340fa81dd041a06ac011802706f60bfc64e8083028e3964009815904a620541e6863d00e9004e11081b70296022c170801325c10e7607f81e885fb09ac192841282e70bf40b9438d84ee0c221c5c16d095d0df60a38562862b0c54081810086e305b4073436f8222410a1abc0e710b60be21a8c17f0d210d1e0b684aa822b04549f24099822a026219fc11509b90cd608a891e812b045404a4113822a044a0f7c1150719053608a81ee8117053404541498292022a0a5c14b01150b3e167808a811f023c04540938126022a044c0890115037606e808a864b13640454315899a022a0f6c4d3011504ee09d808a826704cc04541398272022a0a1c143011504fe09f808a811b023404541038206022a07fc0ff011505660f6808a810f021c04541318262022a07dc0fb0115034e069808a81b30364045413d827a022a07cc0f9011503de07b808a826f04dc045412b864e0562066c0cd08090096230812a80270094009409988320262187c41908050c2e20c83fe81cf11140734309887e039a17cc44101cd0bde21b80e685e710e407342dd87da039a167c4d101cd023e04780e6859b10bc07342bd885a039a049c09301cd024604880e685630fcc07342af87de039a156c3f701cd0a962ef80e6854710d407342a18bc6039a14fc43b01cd0a6621e80e681130224073427d881e039a13bc40d01cd09c60b3841084d72bfc00689c884a709ac5164237965200344f7420984122c1a112c8cb001a2122106c8bd001a20da105c8d3001a21420fac2cd117d079e46a800d10a505d60ba88e283c7233c006884c83bb2304006883a83b7235c006885483b31a5c1be41d7877a17d20eac2f3061107460c5838a81fb1a541dd8181001e4ae40398763041a3e7c332819902c203f20e4c28d03650716199802283870c6429840718aa201c45cd41a78a2249b20cec53b08b2070a038c18b099e1e8c29685350ac642b476782e500e1060e00686690b4e2c0a0bfc5e901cd051e07384db0115050626a80e6822f10ac00b410d822e04060a3808a80bf017c28140f5868e37ec1a640e38282038c07340078caa14440038e410956039c07182f7038a06ea071c5390a6e2fcc5fa841d0ef902d622380e701c603d405a8ca281eb10742118ca081c7111c07180e681e3199c2cf82ad0cb501260eb804881c739c4652841f1cdd019601780b6809307640ed84a2807712fc262803b001a2c8a017c655001d008e02480e30046019426780f101ea3b3c2978449005e19bc0ea800d24a205fc1058b0506a23b6428285f481c7008c03284cf01e203d41df802f001a2c9c04580c1098a0f5c23293df01c503d631a840b02060b7c8a3819a81e3008c267900b1da642b4081852f03de479204ec08b02660aaa038c1df03ba0dc2032c02300ca05fc87380498092060a032c1c90046135420981ef004601243878182804700bc0068049030601940118b0500e2067498f4071805e01240c18065020205fc0068023160a068c269810303c601c45cd806a80e3039c017800d0a3a2c9c5988e0b02d21f1405d80c5034d008e024818300ca04040bf81d5005e01c40068b270cde0ef434c8559004636845988ae50aa22e6a038c04903060194080817f03aa0ef434c84d308a6429c388807120810196024818303aa01940bf809d23a61bec07a80f0813b01940248183013a03d60f7896c813b00bc0068b05011600bc0068b270182019407381ef0cda01fc1128b31051a03d4626874b06be027207ac02f001a039c045866d16622c9c060806503de08942464065805e0034073808b098e01240c1806501ea2c140f3866d00fe2cc42ee833c81eb00bc00680490306039c04584c700ca2c9c07887010dda0fec09740658116039c265806514b5)) (q (ReplayFast.packedGroup 6 0x4b60068a3d025a19a212bc08b00e60524076814b0826060c77b800d04ae19a459584b5031d095e006825708f2409212bca3f0a3228f2129c2c30ba1094616e91dc849f0b748e4424b851e45fa0c5c28d0025060e1c0824b00463d2400981a9001a49ec0c591f116ca12841e3834111ce011402083e50a4e1994148902705521fec30c87031ff6060a125c00f031647c4125802704b208640e8424b801e062c8f881aa8223044402a402582da009211dc5b50e45085e147835e841b0f940e8420380d62cb446a82030413067c0094203965e1a541018a3f070223540d485a716ca2c8c0e883c70316239c1e783d884072cbc46a8b2d033e06ee1d98012836309dc0734189898e06ea0adc0670225048e1ca8123071d052e0818148828b053c24482ca825309f466780e6824302ac19a4069804e00861ca83f1004207d4120838f0242053c15585af00d204fc441830100c22e842394069825204840348dab1b8e092c6eb412980d20e543258da70496374a090c2410242181c0944121872a07d41c78021059637bc0a885a9028a17242fb8411062e04840d8414580d20c040a2814b049636b43228da682974bbc6ec4145871e0084034813905d9048644882e7023900860908021025301a4395402180d200845ce8ba104962e92010c0450042090408c402183ea0114120815b05320474058937f03fa061c0fa8def0caa01a47f9802103a90466667809a80d307d40348121048204646f786550b9a01140fd815b26fe0b54147859d03a9046612081f500d2048405281190b9a16bc1b387c90546145a090c1210729046e2f88012819b01042a1809501a501a61ca81f50b9a04a40a785a903f609040a28069023600b420882cb0082018c066811909ee0c8c18b86e500520944069406983ea04a40a785a90596090406685cd03f60b840d8802d06ce13dc20886e5079e0c8c12880d900d105160fa8129029e16a41658241019a17340fd888f0f920c0416780d301b205142a18bb6828b2d341318ba4825307d42e6824105ae04a40a2811d03120a62094c20305b20b040fa8259111e04a432586451bed046e08d814a840707d41b680ca83eb09941ca41dd8782004a090c3f1071d04660d882e105c60e5411e8121049e09941318257071e15fc2d781dd02320f0a0eec607111e07061a78016836315c40cbc2d30025046608c81490f920a620c4c0b7030b16a43e4417382da0b3c17c412f854a0e3203ac4cb08a601d45de40fd86ee0e4a048c1410ac501562298346804b0dbc08892288027082400980550046024428e8173004a0dec013812f01fa3724129412f80aa00941bd802702e607d40d5402580260094048860d025e09040f74173802602442638055004a1d941bb83608123004c02a8303004a0244013837b03623962048c013004a024413584131b920532048c01300aa0c0c1048025004611842628ec70a3e05b40b9818506f6009c0bf835101ce0c240e58217012208ea0c2c01300aa0c0c1048025032e24b460887a704a505ce011801300aa0c0c104876506ee484c4f54025802601541818209030a09ac01280f30a3e3b1c0114025830a09ac02a81f502e6009c0118025025e0ddc0d58764825f015410480130606065c496812f04a505ce02a82090026061419f817304a6158456041858026015418182090282132c28f893f0c66094c2ec812e80ab008c4e280130d0a1d9402a81dd030a07040a084cb0a3e06243388027060217620eec4b304121a544e286ab0c26062426585d0830b1a143b28013030a07063c6826a830b004c0fa8141035607ba02ac9c50d0a1d942a782090d2a004c0cb81f5036202b40c286650d06015428d81690382428c129860b0c2209ac83c81d083330f942c7418584121a544e2854f032e004c0d880ad030a477402a81990d0a1d941f283408363131426384bf04d6147c0d2c41308a605b482e814c830b004c34880ff808e456414f809780de0452009c1970412004c01180ff00aa15440d8856302b2094c0c08097138a064c342854f0eca1a0c56681cb23ba0584101829e812f0824009802301fe01540d885510ac605641298181027a07d40ee820d12e60eec3b287370d062b348ee81cb0356025a07fc2090026065c153808f0126022401381a501fe0bfc1bd892d0702094a07fc0230622151c104869503ea06640ac80ff08260614135851507220c2428f85d7066506664e281690a36137c0cb82090ab2094c0c9818103321bc4379875d0e2e13f422493b304d602ec7ea41a580260a9c04781a509d207d48ac830b1e6e15dc2bc852286170a9c00982cd09d245641f080230622151c28d81970412104c0ac813704a63bb428f86910cca070427689c526761e7a153c01300460c44274830b04d6154c2098159027a0a9c2478493008e16cc18742a784a6008c2a384df04121a5422484530a3e18cc20484bb09360a9c3cc8193100a0eec995430b8026008c18885470a3613a410484610c220f8c2608ef10a3e0c2c1ce8629020639b425684af0c861124203841a873b004c23084c1004618441f1831109d20c2c75a924d034a07d475b85f70a4e4e94348430b808e0c2a188c209028e0c940f6826b1de2147a0d2c1a50411004e104839d0026069402a4197841201cc1d38055032e004c0d2c76512a6008a0cbc07d004e) (q (ReplayFast.packedGroup 6 0x2c06440c580162052060c00b019d02fe00587ca817b002c41f40bb8016031a000c00b000102ce00589d68137002c4ea408d80162762044c00b13b901de005898080eb00140f586430bf501ce1cb810080d707042e4811680ab0b64074400d89d60cc41a186ee801701ac005800d00aa0bec263830c80ab003400580bf03060154134814d078501560058183007f154c01ec14d01210036005800d007a015403b807311b600fa039c07300ea0152039c055001600f4060854d0346060456681610dea225a02ac00b007a03042a684610306053400680550406112c011813521ae1a541d7878880ab03cc262818e807b002c0c1814d001a00f402a896d040601d40058023001a068c386822b00e501d60c1800d10ee00fa039c16102d22b345994055807a0034466803f801601fc0c1814d035607bc1c7403d83060034005814d0a2628f459480230be206ea005c183001a015401f8073001628f401e8b288017002c02a8075010f21ac0114075830608e401181a300e6015425b844b0a9a002c2a8803f0c222b34341816123ba0f8423787890f223bcc38291191bda06fc1da801301761cb41a48288807b1cbc08d400b8306015401f8023001601cc0a3800d0be2004c0c981b9007901ce01f8252801700fc02a819f03060034005800f0cde01cc09e814300ea28f409681a3030214742a88f0302f605848e485a5080101d606284b507ad00f60068a3d0cd200f43b9400b80ea176c02a803f0976002c3058023158a1dec80b8efb0fb2193c3198237222a046a005c19f0016158434781168017067c2b0855f011200fc01180750482015424c84bb010e020c56280ad0ef604f404d87170556454c1468013199e43bc00586ae8113036413f40878986477420085770af20e0c2864075804e083c01f819f016604f4043808d02a202dc165828f00ea083c01f822301e901d62a892e50a4a10048e4403f80aa01d420484bb007e03742a983250112004c14686f90cae0d7401385db01a602f418740d381ba0a34155860b05960d74373815116be123c20b81d90892115c0e486cd063218a4014823f01f60bb205ec03f09e6171c1ba807501ba02f401f84f30b8e2b3406e832501a5022603a803f01ba0c940a8808906ea2b3405e80d3836e040205ec68300de15ac10b809a811300fc06e805501a6155c03a84bb017a0c94044830f008e0402069c5770af6186c0ea40bd83520dfc2a98325001a123c24880230892182c2a7927b0d5219dc8884089807e060c0cf805500ea12ec192832701da04dc056808901060f84013820f040901d601f80dd064a01540c1807501a6004c08080ed02a2042404483e1017a1242084c1b7049d0226044829502d21b843d487051bda008a044c72f204a1d4404440d380ea154c01f80dd064a034c15785c701ba1b9c2b782a50361034e17c8b5f091e148413b853d08aa0a84359856e80eb00fc06e832500ea124414f8116811300343708b3280eb00fc30c861b01ba067c0a88089011e04dc02a818300ea34e405e849702ae4c8c13b802909ce0ce205ec0230a9e182c006801303261a5c35487fb0e0637b40b0824f1ff62ccc3978a4080eb008c2a7860b007e03740c1800d05960a04146801303261a5c35487f10ff61d5438183891bda0c1c0b08344807f154c1928055033e003c011813d0c26005c03a84bb012608ec1f485c5007d01d610f8d390c8101560cf8183001a02f42a8818503da01d4084887700aa28f40b780d30d06160c01191dd021e45ec0ca416f820607b4080868317c6477202ac10303da154402a80dd216604042c1821704c501d60f6800f04a604dc09e8075263904260f6810900262b340b8816f0d0647742a88103051a05d410d85c701c9086e25486350c6e15ba0bad2e5052d0426011854f159a05c40b781610d06003422f8ded02ea1c1408487fd0c6e072c98d9115035613fc5944185801a080a05ec00d0406060c0f68103046202f4007810101ba036412b8083015a17c412c40bd820607b40cf813d02a202f4047805501120e2c0b682530c6a18dc255853b08b600a40c2830915464c1c05b41858d1e4e9418e81d4817b067c09e815100e6090408181ed0306176c1318253030a026c00d810f095214ec29e86010c5218dc0ec8259017a182c05b821b0f920eaa0ecc1510cae072418d8410817b0034009825903b2193c0c087d50fbe474c14180bc830b094c2ed851d00e6060c00682190e9a0b2c146801304b207640c08185095e101c21487790f06474c36780bd817a2cca0c2c2410c6e0b640c2887c84c7154c8598453208a026a118c10303da067c01380b300e6023409e8093010e05441188553263a114c5308075091e186c18742318306094c37c835f00260a3c01481d904c60ed4118836a83b300345228295147a15640ec802284c7003426b8b330766008a12cc00d098228f4334803d0949095e0b68356840b003c00683ad0eae1cf4102419f8046095c1928259033e19a43418acd23ba05c482381ca833f00345948183147a23340cf86c70025096612b81ed001a080c12b814703da09643d2800d16564db4599425984ae0c94034855104a6083c0e684e30329095e12b800f0ce201a212bc2570046104c77b818300e6010409680e50c22005c92693e9058e073429380f484af022c12b809300d1) (ReplayFast.packedGroup 6 0xc7c049403381ee4c8a015c52d0a6a123a006c06d01ba054403286190b52154c0388009082e123c5af853508ae114c03385631fc605643478095001a08440bf85e10a6600a440e88890cc5003634785a90576008c01380330056013c10c80d3001a173419087c9002605bc17f86d8801b009c34785d708c20bac0068ff30f920f04011801302a605ba006c0d3004e14541b2800d065a0cac060804a8067054410e8029063a16440198ff2812b09cc022854308e501c603680dd02a20b2c147809500df1a3c038812b0086034c04b806f0ad5025e35d8070812b01b406e812901a901b6032802f0b52183c233802c80cb018c032806d001e04f4065406d805e018a032c06500c70374031849080cf333c033810080c3333c08a405180c2025201fc4c7007e00ea026c05300120134028806d008e04d4646406d809a0144004883d047a014c05c804d048202c400481cd03f6025c20884e50a2e029c03640978a2a14442e980968163014402680090e31025e28b82fd059a332c2008103263901b602980b9080200240fd8051009a090428a806d01ce0da40668187059602c40fb4051809a014c0048097008e04d4028409780a6002405c804d0482025c0688401061e0514270828f0f92150c7f940d180a600240e680b9012e0af4152841109ca145c068923f031a053a068c2bd0012073402980b9012e0a9420884e50a2e029e0c68144812f07fc0fe816706b6025a026c04d09621a4c01380a700120bac1788275008e02c4347849f0ae6034a053c053000901361e384b100a602e4004804d012e0b6c01380a7008e45641878f370a12024c244814d0239029e004809705b6014c30b80a701c2490a053c053001202dc0aa82ca809b12c40298009004e0344026814505b60384039404d80120344029804d02aa0702026c2cb05da0134053917f02663bda0aac2c105b601ca068c053017200240aa807900120554165828d051e054405b80530172073423b8555008e13840af936b01a20d8c2a0415f8aaa011c7cb80d10a7e197a0aac053017200240e6815501ae12242e3804709c2014c068815f199e165a0afc32300d610420aac04700a602e420091450126092c1764135809a011c094c2cb05ae01ca05cc5b30b5a142203ac8990025014e02982f305ee002413d8075004d025e0a78f67059501d6004805305e60bdc38c40718d720d340694063801202da029c0230012014c149809b0c22025c00b40538012014c1928075001216cc2d680b7029e030c09f805785b2185a029c4b306060afc00484b300e20f843988e91008e0454029805700c615fc0b28207073d025e2d980758802013403c407180120a4a029c37700fe058a004c3e10b76014c00484b300e21004187847d08fe0c94265807506060c941948097066d01d6059851d00fe102421387791de61e4c3ee80770556025c38a833d03c901c600484b3028203cc0a38aa30046006c024c3030619006e044809b10d602ca004c0711eb201241a8807100ea012489f801b0172014c2dd8401022a131c1d88008809301d405c80530d1e0124263807f012e0022024c07502f202e40a6855f0b76014c2ca81f905ba04a40248f470f4e05b4228850880eb05e405c814d0abe16ec02980711eb216540fc8aa3061e05dc0bf807515924ccc094815f0cba01247f4802880eb014c0388f590b760c3c1a8400580ea001432686450b7102e60bc855f0b76014c0388f5902aa09cc09e809308020c3c05c81350b0e05ea09ac6910cf209c205cc17902aa04dc2dd805300e23d640498401026a3bb4187813d04da09cc0ac81f90b0201ac2ea86911dde182c15d917b0c52199404f83b502fa008c2a1879b0172004c0d086a50fe23bcc7a581cf278608e209ac5bb00a601c47ac815501260c3c2008179027a04dc13682730abe07e43488679026a0aec2c885cf05d905560388f5900a616540ba908502fe0d542f0868f01ba44fc0b4801b02aa145c18a881c82f7186409a417580e23db47ac4171858e045a0b4c0530b76100427c830e82af158412e82e50dfd038607080dc826b01ac249845504e10206121801280e302041078023004e16ec0298401154607e4566816100e20ee40ac813502ae026c11b832f05fe05c20abc1f90b76014c0408aa30802083c013802300e204d41dc8159159a05840ab82ff072612dc0b4868b0cfa05c61dd878482d30204551807103f216ec0298401028e03e20abc081154616ec0298401028e008c0fc808910d6055a09ac147026a05a4435837b02af02cc07cc16d03963bbc1528543033a03e4255407181022a8c1078023004e01c41c9813502ae21ac0b4c37b0135055e551802700e21a0c2dd8053080216541bd80b300fa03cc0ab8386826b0dec0444071954612cc01d817900e20532040c5f10026083c040813502d2009c011816f06f605d20b7c077011205bc0b8417585fe09320b7c01f02da215a09ac0810a26053402981f903a102062dd80530be2083c2ca816f0f9217342e585c912360464013802302ea04d4040837282eb004c0b4817102a70bfc0a9417180ee033c00f808882df16ec02981cb061d05a6192815902f1055e6678094826b131c142412d85be1c9a087c30101020cda005c00b0e8d0426005846a81b3002c16240d380160ad2067c00b103d03260058884818f)))) (q (q (ReplayFast.packedGroup 6 0x26638e86d10da63d7436e80bf032101663218e27191e350c682803904ce1c7494280be80af34e409d861705ca367a007cd39089a0174160800f0002344c02b8c51028633aa02bc05d001e0b040008d1300a634442108261234e016466b813b19d5003e02e85d7001e015c05a800b0099015e007859b1a7201742eb805300ad024609d8027049209e202bc719066e049c32d834b0211003e2cd805d001e0284084825f0499003e0008229027210c2000c64d0002003c2fe802f0cb5002e02e800a80a3175c02b400f8c8e005a000c64d0c8e12cc2eb83e1083a1484048800107a20b7c6a680c700a23452000c00f0122191c3268599083a000468a82b91c2612cc1e885d707c21484049802705b2110a048c05d058219342cc841d06b20006007846900720f9c7858000810305b4184402f8b6600ba03ec87b021101262d9917b007611b200dc00f0091001e003801a80f3001c2714073800e0cfa036c0070ba101ae00381e280cf001c1124065800e01e2031c0070335018600380e480bf001c06c405d800e4fa202ac007059101460038724809f001c7a3404b800e2a8a022c007274900fe003924c807b001c924403b800e456a017c0070c3900ae0038f36803b001c04d4019800e08da00ac007065d004600393e903e5003e00384c70966003c0a680250075003e00384c501d6026a006c1dd014d002e1608014800f003c003800b009a002435080110e4e0032005c019001e00440068727001e002c00886a100090066008800f0056003400c8125008a018200cc00f0022154c24784530a7a00ac005801d08a20012007c00b0022003c2448116801f00fc01780270032002c01e800f04f500f60058011001a14440c48308801f001c160802f004e003c00c8107007a333c025804f094e4902027c019001e002c77682e501d1012e00382c1007a003c06b800d0b0a18e404f85970b9e41ec0ad402f801e154c008800701be002c0068241060202d401f847b01c6333c04c8309025e00ba01fc00b0022045a01ec00f05c6002c0748019800e002c0088170800f004400581170032004400682fb0016122405a804102420064008800d05f6002c2448729000e08cc362869b0ab60074017c16d22e9007600580110611001e00c8011001a0bec0058489016a010423d848b07ba1d6400385f901520cd200cc00b0022045c008800d001e1d3c09682ca801f002c00880048017003c008800d0032009c00e807d048a0de4069868f070e131c0d2800a803b0064007800d004e0dec03e82448033003c00c817e801f003401784c7001e09cc00e80d30d1e03fc0cc402f82fe003e0068027060207bc151868f001e1b6435780d30a2e0f94028400f801a003c0f7868f04a20e8c2a98091029a008c0468fb5041a034a00cc011020a003200ac2df00e5003e008800d002a131c017800f0b920064031805d0222020429b8ee880330064008800d002a131c0b6845321fa00bc034803c8033005401f800c801f00bc00781dd05dd003e007802f0032186c2d7814e8033003400a84c7005e12fc008847103ce154c0258015001a12fc0f3800f098e0a9403381dd01560064089404b80c6017429d806505420a94036402f8316003e017836d001e195406d402f809600bc0a7404b8d6e003c32a802c802b0044006801505f610c2021c11b01a500760088042802b062c008801d0096017c00a83271e1e07740cb404b802a00441638009082e16bc03580b0803b034c05c80110861005600a8055003a034c00882bb0012105c5af804b009d015600a8011001a0c9c00e82bb0012105c6f7802b16be015408685bf03be154c55380b702b5010e347824706c100760c582ca802b0044248800903160aa2008c011003a009a008c0150906005c00881410482037c00680430742030c03081568027070c00940b985ea004a02ec05d002502de7f5801281630c8400940af86fe071a055c3d50025029e396801280330064009409586fe0312038c56f002501be8e3801280db15a400940698d0e004a033c4bd0025019634e801280c706d40094055874a004a027c1b30025012e18980128087004400a801d004e037c02985610d1e1b8c04b820f01a605dc361401d803a00340878140803b090400681ef0281005600880150c3602dc2b080150022084c01385af03e900562b080150246003200ac01d002218640a0800d03de005402184e50b2208d42ba804a808700340a0804303de018402290ca808700440a0800d03de0054139810b051e01ba00ec141001a154c0088053092a14d43a68060802b007400a81148023015423e806309e6003c02a8481009e003400885b5047609b411384670e9e0bb4175919f015e078426581128023018c02a84750902013c08585fd0d1a03d438f801100860acc1cd835280c70154027800d001e0e14069810b0bfa183c34686f705f6113419d8a8b02ee159202ac1f30045013e00784830e9a158400683350156120c0ae404b98ca142a019c1270c86074a006c3250066003408b80050d821d3c2d9804f00961a7c35080f10c9a0d6406382288097003408b8033000a1b042d9800f027a012a027c00d0066003c218821f027a0a6a019c00d01ba018c0278009042a011415d8417006600ac5af800502a2154c553806708a20ce4014404f800a0154165404b80d2) (ReplayFast.packedGroup 5 0xba4920806900c601e489e926f0e89009600c814d004a00640a6807f015a37240f7401d8ac20062005c01500460064262815900ee017c260816d0966007401580111dde061c89f868f0cfe002c1b88009027a0192015c551017a1a2434191dd056203e200ec01500461a54308805f0032023426f816b01a600c40158681003900ae00a805f098202f401582a5005e01c2018c0150d2a152c04a801f097218a422486a6805f005426084c50966161c22c86a7068e00ec077809c8057005402f84c10966002c1b880470055007600a84c109660a84005804b055a03d200cc019002a1314260805f0206007200cc01500621a6400c807700461844036802f01a6063c029889f002a00c4011861100da014c00c80770d3200bc06980bd011a01ec0d580b301e607b403f83e303de31f2017cfb5005d00c600a801900ee02f401186110d2a0824069816b005f00bc77b808c805f00542a58611030200440b58053011a47748e480070cca058407981ed0d46426444b40199582006200ec0f30ac614bc1a3401980ea1a6405980150896156484981e9034203b422e879510b2021c0464015804600740088055005e005400c83b7035e17cc365837b0061006600e80110236034c017801500ce01ac4b98018805f007400d8159005d00c60d680d2805f015400e8011006a034c01081ac801f16cc01d804c80170074260808100bd000e0e6804480030174017859b001e096c001800b0c860b0400085ab07ae014c33381f10e263d7414382d90ce9002e05081088007003c321800b006204e40a18d3b001600c409c800f005e096c2cd805d05820c1401b810900060b6410083a8806301740058053001e00bc12d86430582014402b803100b210841cc87131eba0b643dd8d4680b3002c028829c80630174160800f0c8600bc12d800b00a6014402b859b05b200c46258c5f006e042400182008063166c1cc80310e361b5c03e808500b6335202bc5d718ce354c6ac8cdd06960322028c05d001e00bc12d82c11a72175c048400b80a2175c005800480a3000402c8620805f17f4017800f0c8601741608d390002015c7158cff1c4a0b64700805101363502028c00100ae014402cc137031d015e028800f0c8634e40a18d9f00a2050c2fe802f1a72366416c80510286003c02e82c11a72015c6c7809b19cd015e69c8051028604e46984051801e190c02e8d3900ae01640298051023d016600786431a72000402c4057801e190c69c800100ae01660058e2a80af003c321805d058234e42eb805300ae016416c8c85013231746448c4f1906026e01c822d017d02662eb8c550132334c69e82551a7d)) (q (ReplayFast.packedGroup 4 0x11403285fd004e09bc00f4003802200f400180048003006c007803b0bee16d42d885a923ba07ac10a800d0002018c0208096801f0044007401b803600942b08015000e0044039855d0042014c030802b003a00bc15b82ff004e189c05281ab0b521a3c069804f23ba02bc361402f8bae176c0008033004e04e43a4402180e600c4069802f004e008400382ff06f64812018c0fd000d00be008818b06be083c09f802d805a01142644025804a001a00dc0070036051a015c007007e45d4012c01b03d9007e2fd82d10c5a0f5c21280a3007208bc36d80ba803b001c00d83808033065400a400d8036001a005c2cf02e604c41a3400781120054005800d019e02cc00384070fde1e5477d801500460714308854b0a0d001e00a800d0166112c067800b0032158401181c50c22152c34a80070bae0ebc04687890fce11bc1f08308801b00642b0800d0032007455f814c803b003400c8159020601dc25784ad037a069c28a84070a5e112400a800b0046152c00e806f1db214140eb401d802a152c308851d004e020c2ed80ad083604641f18f030119003600a86290016006431a801d004618442a58695004a05640818077001a200c4028efb0fb61a8c145864e801b00540118629003e1a5430880bd0d6a0ed410480d3002205ac0c5800d011a) (q (ReplayFast.packedGroup 3 0x242d98f6700c9000e00a8007000213142608005044201841be84b70966007400181490116052c07b80fb05b6023c049868b005208744098012800700540008005098a13043088017007e0df429784b3001645d40014005802a065400a8001098213142598005026e003402481bd010216a401d400d802a001c00084c509820014049802705fe1b6406984b7003a004434588130235001600a8007000a000426284c1096e0074008854b001a00240b981db04161a2c409867d0bde010a006c0650b521322002c01500021314008813d003200f4160802c80030064003800f0036004400080030862001418182ff0b52) (ReplayFast.packedGroup 0 0x23002a000425980051dee004430880170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34039 : (runProg 6 (evenMask 217) (s34039,get4 s34039 0) p34039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h16 h30 h56 h64 h76 h78 h87 h88 h91 h92 h112 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 Z3309 112) 124) 128)
  have good : Claims4 f s34039 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,(R Z5198 u96 96),Z883,Z883⟩,⟨Z1780,Z6514,Z1780,Z1780⟩,⟨(R u113 Z2719 113),Z7405,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z160,Z4228,Z160,Z160⟩,⟨Z1042,(R Z5374 u96 96),Z1042,Z1042⟩,⟨Z1983,(R Z6775 u16 16),Z1983,Z1983⟩,⟨(R u124 Z2987 124),(R (R Z7733 u30 30) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z335,(R Z4751 u78 78),Z335,Z335⟩,⟨(R u56 Z1220 56),(R Z5710 u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2214 43),Z6941,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3455⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z5063 u78 78) u96 96),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1477,Z6178,Z1477,Z1477⟩,⟨(R u113 Z2511 113),(R Z7253 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4012 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R Z5237 u96 96),Z932,Z932⟩,⟨Z1853,(R Z6578 u30 30),Z1853,Z1853⟩,⟨(R Z2783 u120 120),(R Z7457 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4329 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R Z5441 u126 126),Z1096,Z1096⟩,⟨Z2021,(R Z6822 u88 88),Z2021,Z2021⟩,⟨Z3175,(R Z7778 u30 30),Z3175,Z3175⟩⟩,⟨⟨Z363,(R Z4774 u96 96),Z363,Z363⟩,⟨(R u91 Z1293 91),(R (R Z5760 u96 96) u127 127),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 Z2301 45),(R Z6999 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3500⟩,⟨⟨Z618,(R (R Z5087 u78 78) u127 127),Z618,Z618⟩,⟨Z1514,(R (R Z6246 u16 16) u88 88),Z1514,Z1514⟩,⟨(R u49 Z2529 49),(R (R Z7308 u16 16) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4152 u78 78) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R Z5271 u96 96),Z989,Z989⟩,⟨(R Z1885 u108 108),Z6674,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u56 Z2846 56),(R (R Z7569 u30 30) u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z262,(R Z4515 u96 96),Z262,Z262⟩,⟨Z1131,Z5481,Z1131,Z1131⟩,⟨(R u56 Z2061 56),Z6857,(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3320⟩,⟨⟨Z394,(R Z4811 u126 126),Z394,Z394⟩,⟨(R Z1333 u30 30),(R Z5826 u126 126),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7076,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3553⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5125 u78 78) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6326,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u49 Z2576 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4183 u78 78) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z5321,Z1005,Z1005⟩,⟨Z1943,(R Z6736 u88 88),Z1943,Z1943⟩,⟨(R u113 Z2937 113),(R (R Z7653 u30 30) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4584 u96 96) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1191 87),(R Z5610 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6907 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3378⟩,⟨⟨Z459,(R Z4862 u96 96),Z459,Z459⟩,⟨(R Z1359 u92 92),Z6006,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u128 (R u112 Z2481 112) 128),(R Z7181 u16 16),(R u128 (R u112 Z2481 112) 128),(R u128 (R u112 Z2481 112) 128)⟩,Z3615⟩,⟨⟨Z764,(R Z5158 u78 78),Z764,Z764⟩,⟨Z1731,(R Z6414 u30 30),Z1731,Z1731⟩,⟨(R u124 Z2663 124),(R (R Z7365 u16 16) u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z906,Z5202,Z906,Z906⟩,⟨(R u43 Z1789 43),(R (R Z6534 u30 30) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2731,Z7419,Z2731,Z2731⟩⟩,⟨⟨Z174,(R Z4246 u126 126),Z174,Z174⟩,⟨(R Z1065 u23 23),(R (R Z5381 u96 96) u127 127),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1988,Z6786,Z1988,Z1988⟩,⟨(R u43 Z3011 43),(R (R Z7738 u30 30) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4757 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1260,Z5719,Z1260,Z1260⟩,⟨(R u43 Z2222 43),(R Z6959 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3462⟩,⟨⟨(R u107 Z556 107),(R Z5067 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1491 u30 30),(R Z6194 u92 92),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2516 113),(R Z7263 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4124 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z5245 u126 126),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1862,(R Z6594 u30 30),Z1862,Z1862⟩,⟨Z2787,Z7474,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z225 65),(R Z4430 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1102,(R Z5462 u126 126),Z1102,Z1102⟩,⟨(R Z2043 u111 111),(R Z6826 u88 88),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7784 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z372,Z4784,Z372,Z372⟩,⟨Z1309,(R (R Z5767 u96 96) u127 127),Z1309,Z1309⟩,⟨(R u45 Z2311 45),(R Z7005 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3506⟩,⟨⟨(R u45 Z628 45),(R Z5093 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,(R (R Z6258 u16 16) u30 30),Z1518,Z1518⟩,⟨(R u113 Z2549 113),(R Z7315 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4157 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z5284 u127 127),Z993,Z993⟩,⟨Z1890,Z6702,Z1890,Z1890⟩,⟨(R u56 Z2853 56),(R Z7595 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z269,(R Z4556 u96 96),Z269,Z269⟩,⟨Z1141,Z5488,Z1141,Z1141⟩,⟨Z2076,Z6871,Z2076,Z2076⟩,Z3325⟩,⟨⟨(R Z403 u88 88),Z4831,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,(R (R Z5862 u126 126) u127 127),Z1341,Z1341⟩,⟨(R u45 Z2336 45),(R (R Z7109 u30 30) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3561⟩,⟨⟨Z724,(R Z5140 u78 78),Z724,Z724⟩,⟨Z1630,Z6342,Z1630,Z1630⟩,⟨(R u113 Z2602 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4190,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,(R Z5342 u96 96),Z1009,Z1009⟩,⟨Z1956,(R Z6748 u16 16),Z1956,Z1956⟩,⟨Z2953,(R (R Z7657 u30 30) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R Z298 u78 78),(R Z4618 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5619,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2155,(R Z6919 u16 16),Z2155,Z2155⟩,Z3392⟩,⟨⟨(R u12 Z472 12),(R Z4875 u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u91 Z1403 91),Z6022,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u49 Z2492 49),(R Z7193 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3619⟩,⟨⟨(R Z775 u111 111),(R Z5165 u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1755,Z6434,Z1755,Z1755⟩,⟨(R u124 Z2674 124),(R Z7373 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3980 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R Z5212 u96 96),Z921,Z921⟩,⟨(R u107 Z1827 107),(R Z6546 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2748 56),(R Z7429 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z183,(R Z4250 u127 127),Z183,Z183⟩,⟨(R u87 Z1072 87),Z5391,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1992,(R Z6794 u88 88),Z1992,Z1992⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R Z7754 u92 92),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4761 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1279,Z5732,Z1279,Z1279⟩,⟨(R u107 Z2232 107),(R Z6975 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3467⟩,⟨⟨(R u12 Z579 12),(R Z5075 u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1497,Z6210,Z1497,Z1497⟩,⟨(R u113 Z2520 113),(R Z7294 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4132 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 (R u87 Z967 87) 91),Z5260,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1869,Z6630,Z1869,Z1869⟩,⟨(R u56 Z2793 56),(R Z7506 u88 88),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4447,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R Z5467 u96 96),Z1111,Z1111⟩,⟨(R Z2048 u111 111),(R Z6842 u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z3232 u64 64),(R Z7791 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z380,Z4793,Z380,Z380⟩,⟨Z1316,(R (R Z5777 u96 96) u126 126),Z1316,Z1316⟩,⟨(R u109 Z2316 109),(R Z7053 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3521⟩,⟨⟨(R u109 Z657 109),(R (R Z5100 u78 78) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6294,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2553 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4161 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,Z5292,Z997,Z997⟩,⟨Z1913,(R Z6719 u88 88),Z1913,Z1913⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7601 u30 30),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z273,(R Z4560 u96 96),Z273,Z273⟩,⟨(R Z1145 u88 88),(R Z5498 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2082,(R Z6885 u16 16),Z2082,Z2082⟩,Z3351⟩,⟨⟨(R u1 Z408 1),(R Z4849 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,Z5974,Z1351,Z1351⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7141 u30 30),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3582⟩,⟨⟨(R Z748 u16 16),(R (R Z5147 u78 78) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6366 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3800⟩⟩,⟨⟨⟨Z139,Z4210,Z139,Z139⟩,⟨Z1025,(R Z5351 u127 127),Z1025,Z1025⟩,⟨Z1967,Z6758,Z1967,Z1967⟩,⟨Z2965,(R Z7673 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z318,Z4652,Z318,Z318⟩,⟨(R (R u87 Z1199 87) u88 88),Z5632,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2178,(R Z6926 u16 16),Z2178,Z2178⟩,Z3432⟩,⟨⟨Z505,(R Z4888 u127 127),Z505,Z505⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z6110,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u49 Z2497 49),Z7225,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5176 u78 78) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R (R Z6458 u30 30) u88 88),Z1770,Z1770⟩,⟨(R u49 Z2688 49),(R Z7384 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4005,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,Z5216,Z926,Z926⟩,⟨Z1837,(R Z6562 u92 92),Z1837,Z1837⟩,⟨Z2770,(R Z7448 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z190,Z4256,Z190,Z190⟩,⟨(R u87 Z1083 87),(R Z5406 u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1996,(R Z6809 u30 30),Z1996,Z1996⟩,⟨(R u45 Z3121 45),(R Z7770 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z356,Z4768,Z356,Z356⟩,⟨Z1286,(R Z5753 u96 96),Z1286,Z1286⟩,⟨(R u43 Z2244 43),Z6990,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3493⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5080 u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1501,Z6226,Z1501,Z1501⟩,⟨(R u49 Z2525 49),(R Z7300 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4146 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),(R Z5267 u127 127),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1876,Z6654,Z1876,Z1876⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7526 u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z244,(R Z4467 u127 127),Z244,Z244⟩,⟨Z1127,Z5474,Z1127,Z1127⟩,⟨Z2053,(R Z6850 u30 30),Z2053,Z2053⟩,⟨Z3237,Z7833,Z3237,Z3237⟩⟩,⟨⟨Z386,(R Z4803 u96 96),Z386,Z386⟩,⟨Z1323,(R Z5805 u126 126),Z1323,Z1323⟩,⟨(R u109 Z2324 109),(R Z7064 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3531⟩,⟨⟨(R u109 Z664 109),(R Z5118 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1576,(R Z6310 u92 92),Z1576,Z1576⟩,⟨(R u113 Z2557 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4166 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,(R (R Z5312 u126 126) u127 127),Z1001,Z1001⟩,⟨(R u109 Z1930 109),Z6727,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2902 49),(R (R Z7646 u88 88) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z285,(R Z4564 u96 96),Z285,Z285⟩,⟨(R u87 Z1187 87),(R Z5606 u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u112 Z2090 112),(R Z6892 u30 30),(R u112 Z2090 112),(R u112 Z2090 112)⟩,Z3359⟩,⟨⟨(R u65 Z440 65),(R Z4858 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u92 92),(R Z5990 u92 92),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7164,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3595⟩,⟨⟨Z752,(R (R Z5151 u78 78) u96 96),Z752,Z752⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6394,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u56 Z2640 56),(R (R Z7359 u16 16) u92 92),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3828⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4215 u96 96),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1038 u88 88),Z5367,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1976,(R (R Z6769 u16 16) u92 92),Z1976,Z1976⟩,⟨(R u124 Z2975 124),(R Z7679 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z330,(R Z4691 u127 127),Z330,Z330⟩,⟨(R u56 Z1216 56),(R Z5642 u127 127),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2204 u108 108),(R Z6934 u88 88),(R Z2204 u108 108),(R Z2204 u108 108)⟩,Z3439⟩,⟨⟨(R Z510 u78 78),(R Z5057 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u12 Z1427 12),(R Z6130 u92 92),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u113 Z2507 113),(R Z7239 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3652⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5192 u78 78) u126 126) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R Z6494 u92 92),Z1774,Z1774⟩,⟨(R u113 Z2712 113),(R Z7393 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,Z5199,Z894,Z894⟩,⟨Z1781,Z6518,Z1781,Z1781⟩,⟨(R u113 Z2720 113),Z7406,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z161 12),Z4230,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1062,(R Z5375 u96 96),Z1062,Z1062⟩,⟨Z1985,Z6779,Z1985,Z1985⟩,⟨(R u124 Z2988 124),(R (R Z7735 u30 30) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4752 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1221 56),(R Z5711 u96 96),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2216 43),Z6942,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3456⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z5064 u78 78),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1483,Z6182,Z1483,Z1483⟩,⟨(R u113 Z2513 113),(R Z7258 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4046 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z933,Z5239,Z933,Z933⟩,⟨Z1856,(R Z6582 u30 30),Z1856,Z1856⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7459 u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4330 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R Z5454 u96 96),Z1098,Z1098⟩,⟨Z2022,(R Z6823 u88 88),Z2022,Z2022⟩,⟨(R Z3179 u64 64),(R Z7779 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z365,Z4778,Z365,Z365⟩,⟨(R u91 Z1296 91),(R Z5761 u96 96),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u45 Z2307 45),(R Z7002 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3501⟩,⟨⟨(R u45 Z622 45),(R Z5089 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1515,(R Z6250 u16 16),Z1515,Z1515⟩,⟨(R u49 Z2530 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4153 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R (R Z5275 u96 96) u126 126),Z990,Z990⟩,⟨(R Z1887 u108 108),Z6678,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u56 Z2847 56),(R Z7574 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z263,Z4528,Z263,Z263⟩,⟨Z1138,Z5482,Z1138,Z1138⟩,⟨Z2062,Z6863,Z2062,Z2062⟩,Z3321⟩,⟨⟨Z397,(R Z4812 u127 127),Z397,Z397⟩,⟨Z1338,(R Z5827 u127 127),Z1338,Z1338⟩,⟨Z2329,Z7079,Z2329,Z2329⟩,Z3555⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5126 u78 78) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 Z1610 91),Z6330,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2579 49),(R (R Z7337 u16 16) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4184 u78 78) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R Z5325 u126 126),Z1006,Z1006⟩,⟨Z1949,(R Z6739 u30 30),Z1949,Z1949⟩,⟨(R Z2942 u123 123),(R (R Z7654 u30 30) u88 88),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4586 u96 96) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1192 87),(R Z5611 u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6908 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3384⟩,⟨⟨(R u12 Z460 12),(R (R Z4866 u96 96) u126 126),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u91 Z1397 91),Z6010,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u112 (R (R Z2483 u108 108) u111 111) 112),(R Z7182 u16 16),(R u112 (R (R Z2483 u108 108) u111 111) 112),(R u112 (R (R Z2483 u108 108) u111 111) 112)⟩,Z3616⟩,⟨⟨(R Z772 u111 111),(R Z5159 u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1742,Z6422,Z1742,Z1742⟩,⟨(R u124 Z2668 124),(R (R Z7366 u16 16) u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3977 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R Z5206 u126 126),Z907,Z907⟩,⟨(R u107 Z1815 107),(R Z6538 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2734,(R (R Z7424 u88 88) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z177,(R Z4247 u126 126),Z177,Z177⟩,⟨Z1067,Z5384,Z1067,Z1067⟩,⟨Z1989,Z6787,Z1989,Z1989⟩,⟨(R u43 Z3016 43),(R (R Z7739 u30 30) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4758 u78 78) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1275 u27 27),(R Z5724 u127 127),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2223 43),(R Z6962 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3463⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z5071 u78 78) u126 126),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1492,(R Z6198 u30 30),Z1492,Z1492⟩,⟨(R u113 Z2517 113),Z7279,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩⟩,⟨⟨⟨Z35,(R Z4126 u78 78),Z35,Z35⟩,⟨(R (R Z958 u23 23) u27 27),(R Z5246 u127 127),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1863,Z6606,Z1863,Z1863⟩,⟨(R u56 Z2789 56),Z7476,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4432 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,(R Z5464 u96 96),Z1105,Z1105⟩,⟨(R Z2044 u111 111),Z6833,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7785 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4786,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1310,(R Z5768 u96 96),Z1310,Z1310⟩,⟨(R u45 Z2312 45),(R Z7006 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3510⟩,⟨⟨(R u45 Z631 45),(R Z5094 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1550,(R Z6270 u16 16),Z1550,Z1550⟩,⟨(R u113 Z2550 113),(R Z7316 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4158 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z994,Z5286,Z994,Z994⟩,⟨(R u45 Z1892 45),Z6713,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2856 56),(R Z7598 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z270,(R Z4557 u96 96),Z270,Z270⟩,⟨(R Z1142 u88 88),(R Z5492 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u112 Z2077 112),Z6872,(R u112 Z2077 112),(R u112 Z2077 112)⟩,Z3328⟩,⟨⟨(R Z404 u88 88),Z4832,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1342,Z5962,Z1342,Z1342⟩,⟨(R u45 Z2337 45),(R Z7112 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3564⟩,⟨⟨Z738,(R Z5141 u78 78),Z738,Z738⟩,⟨(R (R Z1646 u16 16) u30 30),Z6350,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2604 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1011,Z5345,Z1011,Z1011⟩,⟨Z1959,(R Z6752 u88 88),Z1959,Z1959⟩,⟨Z2956,(R (R Z7658 u30 30) u88 88),Z2956,Z2956⟩⟩,⟨⟨(R Z299 u78 78),(R Z4620 u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5624 u127 127),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2175,(R (R Z6920 u16 16) u88 88),Z2175,Z2175⟩,Z3393⟩,⟨⟨(R u12 Z475 12),(R Z4882 u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z6050,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u49 Z2493 49),Z7216,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3620⟩,⟨⟨(R Z776 u111 111),(R Z5166 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1756,Z6438,Z1756,Z1756⟩,⟨(R Z2677 u120 120),(R Z7377 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z5213,Z922,Z922⟩,⟨(R u107 Z1828 107),(R Z6550 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2749 56),(R Z7430 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z186,(R Z4251 u127 127),Z186,Z186⟩,⟨Z1076,(R Z5395 u126 126),Z1076,Z1076⟩,⟨Z1993,(R Z6797 u30 30),Z1993,Z1993⟩,⟨Z3105,(R Z7755 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z348,(R Z4762 u78 78),Z348,Z348⟩,⟨(R u91 Z1281 91),(R Z5741 u126 126),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u107 Z2234 107),(R Z6976 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3488⟩,⟨⟨(R u12 Z581 12),(R Z5077 u78 78),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1498,Z6214,Z1498,Z1498⟩,⟨(R u113 Z2521 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4138 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z968 87),Z5261,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1870,Z6634,Z1870,Z1870⟩,⟨(R u56 Z2795 56),(R Z7507 u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4462 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R (R Z5471 u96 96) u126 126),Z1114,Z1114⟩,⟨Z2049,(R Z6843 u92 92),Z2049,Z2049⟩,⟨(R Z3234 u64 64),(R Z7792 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z381,(R Z4797 u126 126),Z381,Z381⟩,⟨Z1317,(R (R Z5778 u96 96) u127 127),Z1317,Z1317⟩,⟨(R u109 Z2317 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3522⟩,⟨⟨(R u109 Z659 109),(R (R Z5101 u78 78) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),Z6298,(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2554 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4162 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,(R Z5296 u126 126),Z998,Z998⟩,⟨(R u109 Z1918 109),(R Z6722 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7634 u30 30) u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z276,(R Z4561 u96 96),Z276,Z276⟩,⟨(R Z1147 u88 88),(R (R Z5508 u126 126) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u112 Z2084 112),Z6886,(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3352⟩,⟨⟨(R u1 Z414 1),Z4852,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1352,Z5978,Z1352,Z1352⟩,⟨(R u112 (R u109 Z2357 109) 112),Z7155,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3583⟩,⟨⟨(R Z749 u16 16),(R (R Z5148 u78 78) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6370,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3823⟩⟩,⟨⟨⟨Z141,Z4211,Z141,Z141⟩,⟨Z1031,(R Z5363 u96 96),Z1031,Z1031⟩,⟨Z1968,Z6759,Z1968,Z1968⟩,⟨(R Z2968 u60 60),(R Z7674 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4668 u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1213,(R Z5636 u126 126),Z1213,Z1213⟩,⟨Z2201,(R Z6928 u16 16),Z2201,Z2201⟩,Z3433⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4892 u126 126),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R u91 Z1412 91) u123 123),Z6114,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u49 Z2499 49),(R (R Z7228 u88 88) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5177 u78 78) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z6466 u88 88),Z1771,Z1771⟩,⟨(R u49 Z2694 49),(R Z7385 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R Z5220 u126 126),Z927,Z927⟩,⟨Z1841,(R Z6570 u30 30),Z1841,Z1841⟩,⟨Z2779,(R Z7454 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R Z191 u76 76),(R Z4274 u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u87 Z1084 87),(R Z5407 u127 127),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2017,Z6812,Z2017,Z2017⟩,⟨(R u109 Z3150 109),(R Z7772 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z357,Z4769,Z357,Z357⟩,⟨Z1287,(R Z5754 u96 96),Z1287,Z1287⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6992 u30 30) u92 92),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3495⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5081 u78 78),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1509,(R Z6234 u16 16),Z1509,Z1509⟩,⟨(R u49 Z2526 49),(R Z7302 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4147 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z5268 u96 96),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1879,Z6657,Z1879,Z1879⟩,⟨(R u56 Z2841 56),(R Z7533 u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z247,(R Z4468 u127 127),Z247,Z247⟩,⟨Z1128,Z5475,Z1128,Z1128⟩,⟨(R u56 Z2055 56),(R Z6851 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z3317,Z7834,Z3317,Z3317⟩⟩,⟨⟨Z388,Z4804,Z388,Z388⟩,⟨Z1327,(R Z5806 u127 127),Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R Z7065 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3545⟩,⟨⟨(R Z665 u78 78),(R Z5119 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1582,(R Z6314 u30 30),Z1582,Z1582⟩,⟨(R u113 Z2558 113),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4168 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1002,Z5314,Z1002,Z1002⟩,⟨(R u109 Z1931 109),(R Z6732 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2904 49),(R (R Z7647 u88 88) u92 92),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z286,(R Z4566 u96 96),Z286,Z286⟩,⟨(R u87 Z1188 87),(R Z5607 u127 127),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u112 Z2093 112),Z6895,(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3372⟩,⟨⟨(R u65 Z446 65),(R Z4859 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1356 u92 92),(R Z5994 u30 30),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3606⟩,⟨⟨Z753,(R (R (R Z5155 u78 78) u96 96) u126 126),Z753,Z753⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6402 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u56 Z2647 56),(R (R Z7362 u16 16) u30 30),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3829⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4216 u96 96),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1039 u92 92),(R Z5371 u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1979,(R (R Z6770 u16 16) u30 30),Z1979,Z1979⟩,⟨(R u124 Z2976 124),(R Z7682 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4692 u127 127),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u56 Z1217 56),(R (R Z5652 u126 126) u127 127),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2205 u108 108),(R Z6937 u30 30),(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3451⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5058 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u12 Z1430 12),(R Z6134 u30 30),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u113 Z2508 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3653⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5193,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R Z6498 u30 30),Z1775,Z1775⟩,⟨(R u113 Z2713 113),(R Z7399 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z904,Z5200,Z904,Z904⟩,⟨Z1782,Z6522,Z1782,Z1782⟩,⟨(R u113 Z2725 113),(R Z7411 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z164,Z4232,Z164,Z164⟩,⟨(R Z1063 u23 23),(R Z5376 u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1986,(R Z6781 u88 88),Z1986,Z1986⟩,⟨Z2992,(R (R Z7736 u30 30) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u87 Z340 87),(R Z4753 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1222 u23 23),(R (R Z5715 u96 96) u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2217 43),Z6943,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3458⟩,⟨⟨(R u107 Z551 107),(R Z5065 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1489 u30 30),(R Z6186 u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2514 113),(R Z7259 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4048 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,Z5240,Z934,Z934⟩,⟨Z1858,(R Z6586 u30 30),Z1858,Z1858⟩,⟨(R Z2785 u126 126),Z7468,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4331 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1099,Z5455,Z1099,Z1099⟩,⟨Z2038,(R Z6824 u88 88),Z2038,Z2038⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7782 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z366,(R Z4782 u126 126),Z366,Z366⟩,⟨Z1305,(R Z5762 u96 96),Z1305,Z1305⟩,⟨(R u45 Z2309 45),(R Z7003 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3503⟩,⟨⟨(R u45 Z625 45),(R Z5091 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1516,(R (R Z6254 u16 16) u92 92),Z1516,Z1516⟩,⟨(R u49 Z2531 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4155 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z991,(R (R Z5276 u96 96) u127 127),Z991,Z991⟩,⟨(R Z1888 u108 108),Z6682,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u56 Z2850 56),(R Z7578 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z267,(R Z4550 u127 127),Z267,Z267⟩,⟨Z1139,(R Z5486 u126 126),Z1139,Z1139⟩,⟨(R u56 Z2065 56),Z6869,(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z3322⟩,⟨⟨(R Z400 u88 88),Z4827,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1339,(R (R Z5837 u126 126) u127 127),Z1339,Z1339⟩,⟨(R u45 Z2334 45),(R Z7086 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3557⟩,⟨⟨(R Z696 u30 30),(R (R Z5138 u78 78) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u87 Z1612 87),Z6334,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2588 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4186 u78 78) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1007,(R Z5326 u127 127),Z1007,Z1007⟩,⟨Z1950,Z6742,Z1950,Z1950⟩,⟨Z2946,(R (R Z7655 u30 30) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z296,(R (R Z4588 u96 96) u127 127),Z296,Z296⟩,⟨(R u87 Z1193 87),(R (R Z5615 u96 96) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6915,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3385⟩,⟨⟨(R u12 Z470 12),(R (R Z4867 u96 96) u127 127),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u91 Z1398 91),Z6014,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u49 Z2490 49),(R Z7184 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3617⟩,⟨⟨(R Z773 u111 111),(R (R Z5163 u78 78) u126 126),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1743,Z6426,Z1743,Z1743⟩,⟨(R u124 Z2669 124),(R (R Z7367 u16 16) u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3978 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R Z5207 u127 127),Z908,Z908⟩,⟨(R u107 Z1818 107),(R Z6542 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2736 56),(R (R Z7425 u30 30) u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z179,(R Z4248 u126 126),Z179,Z179⟩,⟨(R u87 Z1070 87),(R Z5388 u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1990,Z6788,Z1990,Z1990⟩,⟨(R (R Z3021 u27 27) u60 60),(R Z7742 u92 92),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨Z344,(R Z4759 u78 78),Z344,Z344⟩,⟨(R Z1276 u27 27),Z5726,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2224 43),Z6967,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3464⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5072 u78 78) u127 127),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1493,Z6202,Z1493,Z1493⟩,⟨(R u113 Z2518 113),Z7280,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4128 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u23 23),(R Z5258 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1866,Z6614,Z1866,Z1866⟩,⟨(R u56 Z2790 56),(R (R Z7502 u88 88) u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4444,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,(R Z5465 u96 96),Z1107,Z1107⟩,⟨(R Z2046 u111 111),(R (R Z6839 u30 30) u92 92),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3224,(R Z7787 u30 30),Z3224,Z3224⟩⟩,⟨⟨(R Z378 u16 16),Z4788,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1311,(R (R Z5772 u96 96) u126 126),Z1311,Z1311⟩,⟨(R u109 Z2314 109),(R Z7007 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3517⟩,⟨⟨(R u45 Z633 45),(R Z5095 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z6278 u16 16),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u113 Z2551 113),(R Z7317 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4159 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,(R Z5290 u126 126),Z995,Z995⟩,⟨(R u45 Z1904 45),(R Z6715 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2859 56),(R Z7599 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z271,(R Z4558 u96 96),Z271,Z271⟩,⟨(R Z1143 u88 88),(R Z5493 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2079,Z6874,Z2079,Z2079⟩,Z3337⟩,⟨⟨(R Z405 u88 88),(R Z4836 u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1343,(R Z5966 u16 16),Z1343,Z1343⟩,⟨(R u45 Z2338 45),(R Z7114 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3566⟩,⟨⟨(R Z746 u16 16),(R Z5142 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6358,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7349 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4202,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,Z5346,Z1018,Z1018⟩,⟨Z1962,(R Z6755 u30 30),Z1962,Z1962⟩,⟨Z2963,(R Z7667 u88 88),Z2963,Z2963⟩⟩,⟨⟨Z300,(R Z4644 u126 126),Z300,Z300⟩,⟨(R (R u87 Z1197 87) u88 88),Z5626,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2176,(R (R Z6922 u16 16) u92 92),Z2176,Z2176⟩,Z3395⟩,⟨⟨Z478,Z4883,Z478,Z478⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z6066 u30 30),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u49 Z2495 49),(R Z7217 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3632⟩,⟨⟨(R u112 Z812 112),(R (R Z5170 u78 78) u126 126),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1768,Z6442,Z1768,Z1768⟩,⟨Z2681,(R Z7379 u16 16),Z2681,Z2681⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,Z5214,Z923,Z923⟩,⟨(R u107 Z1830 107),(R Z6554 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2750 56),(R Z7435 u30 30),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4252 u127 127),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1078,(R Z5396 u127 127),Z1078,Z1078⟩,⟨Z1994,Z6800,Z1994,Z1994⟩,⟨(R u45 Z3108 45),(R Z7756 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z353,(R (R Z4766 u78 78) u126 126),Z353,Z353⟩,⟨(R u91 Z1283 91),(R Z5742 u127 127),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u107 Z2239 107),(R Z6978 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3489⟩,⟨⟨(R u12 Z585 12),(R (R Z5078 u78 78) u96 96),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1499,Z6218,Z1499,Z1499⟩,⟨Z2522,(R (R Z7297 u16 16) u92 92),Z2522,Z2522⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4140 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z969 87),Z5262,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1873,Z6638,Z1873,Z1873⟩,⟨(R u87 Z2829 87),(R Z7508 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4465 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1121 u30 30),(R (R Z5472 u96 96) u127 127),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2050,(R Z6848 u30 30),Z2050,Z2050⟩,⟨(R Z3235 u64 64),Z7819,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z383,(R Z4798 u127 127),Z383,Z383⟩,⟨Z1321,(R (R (R Z5788 u96 96) u126 126) u127 127),Z1321,Z1321⟩,⟨(R u109 Z2322 109),(R (R Z7059 u16 16) u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3524⟩,⟨⟨(R u109 Z660 109),(R Z5116 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,(R Z6302 u88 88),Z1572,Z1572⟩,⟨(R u113 Z2555 113),(R Z7327 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3738⟩⟩,⟨⟨⟨Z87,(R Z4163 u78 78),Z87,Z87⟩,⟨Z999,(R Z5301 u126 126),Z999,Z999⟩,⟨(R u109 Z1924 109),Z6724,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (R Z7643 u30 30) u88 88) u92 92),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z277,(R Z4562 u96 96),Z277,Z277⟩,⟨(R u87 Z1185 87),(R Z5598 u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u112 Z2086 112),Z6887,(R u112 Z2086 112),(R u112 Z2086 112)⟩,Z3353⟩,⟨⟨(R u65 Z434 65),Z4853,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R Z5982 u88 88),Z1353,Z1353⟩,⟨(R u109 Z2360 109),Z7159,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3589⟩,⟨⟨Z750,(R (R Z5149 u78 78) u96 96),Z750,Z750⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6386,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2626 u123 123),(R (R Z7357 u16 16) u92 92),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3826⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4213 u96 96),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5364,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1972,(R Z6766 u16 16),Z1972,Z1972⟩,⟨(R Z2970 u60 60),(R Z7675 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z328,(R Z4672 u127 127),Z328,Z328⟩,⟨(R u56 Z1214 56),(R Z5637 u127 127),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2202 u108 108),Z6932,(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3434⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4893 u127 127),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1424,Z6118,Z1424,Z1424⟩,⟨(R u49 Z2505 49),(R (R Z7229 u30 30) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5181 u78 78) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R Z6470 u88 88),Z1772,Z1772⟩,⟨(R u49 Z2700 49),(R Z7388 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R Z5221 u127 127),Z930,Z930⟩,⟨Z1849,(R Z6574 u30 30),Z1849,Z1849⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7455 u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4276 u96 96),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1093,(R (R Z5417 u126 126) u127 127),Z1093,Z1093⟩,⟨Z2018,(R (R Z6819 u88 88) u92 92),Z2018,Z2018⟩,⟨(R u109 Z3151 109),(R Z7776 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z359,Z4771,Z359,Z359⟩,⟨Z1290,(R Z5755 u96 96),Z1290,Z1290⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6995 u92 92),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3496⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5082 u78 78),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1510,(R Z6238 u16 16),Z1510,Z1510⟩,⟨(R u49 Z2527 49),(R Z7303 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4148 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5269 u96 96),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1882,Z6658,Z1882,Z1882⟩,⟨(R u56 Z2843 56),(R Z7535 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z249,(R Z4513 u96 96),Z249,Z249⟩,⟨Z1129,(R Z5479 u126 126),Z1129,Z1129⟩,⟨Z2056,(R Z6852 u30 30),Z2056,Z2056⟩,⟨Z3318,Z7837,Z3318,Z3318⟩⟩,⟨⟨Z390,Z4805,Z390,Z390⟩,⟨(R Z1330 u30 30),(R (R Z5816 u126 126) u127 127),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2326 109),Z7068,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3546⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5120 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1588,Z6318,Z1588,Z1588⟩,⟨Z2574,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2574,Z2574⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4181 u78 78) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,Z5316,Z1003,Z1003⟩,⟨(R u109 Z1936 109),Z6733,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2924 113),(R (R Z7648 u88 88) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z289,(R Z4568 u96 96),Z289,Z289⟩,⟨(R u87 Z1189 87),(R Z5608 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2098 u120 120),Z6898,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3373⟩,⟨⟨(R u65 Z449 65),(R Z4860 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1357 u92 92),Z5998,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u128 (R u112 Z2475 112) 128),(R (R Z7176 u16 16) u88 88),(R u128 (R u112 Z2475 112) 128),(R u128 (R u112 Z2475 112) 128)⟩,Z3613⟩,⟨⟨Z755,(R (R (R Z5156 u78 78) u96 96) u127 127),Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6406,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2652 u60 60),(R (R Z7363 u16 16) u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3830⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4220,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5372 u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1981,(R Z6772 u16 16),Z1981,Z1981⟩,⟨Z2982,(R (R Z7688 u30 30) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z333,(R (R Z4730 u126 126) u127 127),Z333,Z333⟩,⟨Z1218,(R Z5708 u96 96),Z1218,Z1218⟩,⟨(R u43 Z2212 43),Z6939,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3452⟩,⟨⟨Z512,(R Z5060 u78 78),Z512,Z512⟩,⟨(R (R Z1435 u27 27) u60 60),Z6158,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u113 Z2509 113),(R Z7251 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3654⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5195,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,Z6506,Z1778,Z1778⟩,⟨(R u113 Z2714 113),(R Z7401 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z905,Z5201,Z905,Z905⟩,⟨Z1784,Z6526,Z1784,Z1784⟩,⟨(R u113 Z2726 113),(R Z7414 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z173,(R Z4245 u126 126),Z173,Z173⟩,⟨(R Z1064 u23 23),(R (R Z5380 u96 96) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1987,(R Z6784 u30 30),Z1987,Z1987⟩,⟨(R Z2997 u126 126),(R (R Z7737 u30 30) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z341,(R Z4755 u78 78),Z341,Z341⟩,⟨Z1254,(R (R Z5716 u96 96) u127 127),Z1254,Z1254⟩,⟨(R u43 Z2221 43),(R Z6950 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3460⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5066 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R Z1490 u30 30),Z6190,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2515 113),(R Z7261 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4122 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z5241,Z936,Z936⟩,⟨Z1859,(R Z6590 u30 30),Z1859,Z1859⟩,⟨(R (R Z2786 u120 120) u126 126),Z7471,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4332 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,Z5456,Z1101,Z1101⟩,⟨Z2041,(R Z6825 u88 88),Z2041,Z2041⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7783 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z369,(R Z4783 u127 127),Z369,Z369⟩,⟨Z1307,(R (R Z5766 u96 96) u126 126),Z1307,Z1307⟩,⟨(R u45 Z2310 45),(R Z7004 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3505⟩,⟨⟨(R u45 Z627 45),(R (R Z5092 u78 78) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1517,(R (R Z6257 u16 16) u30 30),Z1517,Z1517⟩,⟨(R u49 Z2532 49),(R Z7314 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z5283 u126 126),Z992,Z992⟩,⟨(R Z1889 u108 108),Z6690,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u56 Z2852 56),Z7586,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z268,(R Z4554 u96 96),Z268,Z268⟩,⟨Z1140,(R Z5487 u127 127),Z1140,Z1140⟩,⟨(R u56 Z2068 56),Z6870,(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3324⟩,⟨⟨(R Z402 u88 88),(R Z4828 u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1340,(R Z5842 u127 127),Z1340,Z1340⟩,⟨(R u45 Z2335 45),Z7088,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3559⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5139 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z6338,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨Z2600,(R (R Z7339 u16 16) u88 88),Z2600,Z2600⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4188 u78 78) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,Z5341,Z1008,Z1008⟩,⟨Z1955,Z6745,Z1955,Z1955⟩,⟨Z2952,(R (R Z7656 u30 30) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R Z297 u78 78),(R Z4616 u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1194 87),(R (R Z5616 u96 96) u127 127),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3388⟩,⟨⟨(R u12 Z471 12),Z4870,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u91 Z1400 91),Z6018,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u49 Z2491 49),(R Z7185 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3618⟩,⟨⟨(R Z774 u111 111),(R (R Z5164 u78 78) u127 127),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1754,Z6430,Z1754,Z1754⟩,⟨Z2670,(R (R Z7368 u16 16) u30 30),Z2670,Z2670⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3979 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z5211,Z920,Z920⟩,⟨(R u107 Z1819 107),(R Z6545 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2746 56),(R Z7428 u88 88),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z180,(R Z4249 u127 127),Z180,Z180⟩,⟨(R u87 Z1071 87),(R Z5389 u127 127),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1991,Z6790,Z1991,Z1991⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7744 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4760 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1278 u27 27),(R Z5731 u127 127),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2225 43),(R (R Z6973 u30 30) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3465⟩,⟨⟨(R u12 Z573 12),(R Z5073 u78 78),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1494,Z6206,Z1494,Z1494⟩,⟨(R u113 Z2519 113),(R Z7293 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4130 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u27 27),Z5259,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1867,Z6618,Z1867,Z1867⟩,⟨(R u56 Z2792 56),(R (R Z7503 u30 30) u88 88),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4445,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1108,(R Z5466 u96 96),Z1108,Z1108⟩,⟨(R Z2047 u111 111),(R Z6840 u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3229,(R Z7788 u30 30),Z3229,Z3229⟩⟩,⟨⟨(R Z379 u16 16),(R Z4789 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1315,(R (R Z5773 u96 96) u127 127),Z1315,Z1315⟩,⟨(R u109 Z2315 109),Z7023,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3519⟩,⟨⟨(R u45 Z634 45),(R Z5096 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z6282 u16 16),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2552 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4160 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z996,(R Z5291 u127 127),Z996,Z996⟩,⟨(R u45 Z1905 45),Z6716,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7600 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z272,(R Z4559 u96 96),Z272,Z272⟩,⟨(R Z1144 u88 88),(R Z5497 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u112 Z2080 112),Z6875,(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z3339⟩,⟨⟨Z406,(R Z4837 u127 127),Z406,Z406⟩,⟨Z1350,Z5970,Z1350,Z1350⟩,⟨(R u45 Z2339 45),(R Z7139 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3581⟩,⟨⟨(R Z747 u16 16),(R (R Z5146 u78 78) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6362 u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2613 113),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4209,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1019,(R Z5350 u126 126),Z1019,Z1019⟩,⟨Z1964,Z6757,Z1964,Z1964⟩,⟨Z2964,(R Z7668 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z309,(R Z4648 u127 127),Z309,Z309⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5631 u127 127),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2177,(R (R Z6923 u16 16) u30 30),Z2177,Z2177⟩,Z3397⟩,⟨⟨Z495,(R Z4887 u126 126),Z495,Z495⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z6102,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u49 Z2496 49),(R Z7218 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3633⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R Z5171 u78 78) u127 127),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1769,(R (R Z6454 u88 88) u92 92),Z1769,Z1769⟩,⟨(R u49 Z2682 49),(R Z7383 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z5215,Z924,Z924⟩,⟨Z1833,(R Z6558 u92 92),Z1833,Z1833⟩,⟨Z2754,(R (R Z7444 u30 30) u92 92),Z2754,Z2754⟩⟩,⟨⟨(R Z189 u76 76),Z4254,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1082 87),(R Z5401 u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1995,Z6801,Z1995,Z1995⟩,⟨(R u45 Z3115 45),(R Z7759 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z354,(R (R Z4767 u78 78) u127 127),Z354,Z354⟩,⟨(R u91 Z1284 91),(R (R Z5752 u126 126) u127 127),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R Z6982 u92 92),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123)⟩,Z3491⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5079 u78 78),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1500,Z6222,Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4145 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z970 91),(R Z5266 u126 126),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1875,Z6642,Z1875,Z1875⟩,⟨(R u87 Z2832 87),(R (R Z7522 u30 30) u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4466 u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1126,Z5473,Z1126,Z1126⟩,⟨(R u56 Z2052 56),(R Z6849 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z3236 u64 64),Z7820,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z384,Z4800,Z384,Z384⟩,⟨Z1322,(R Z5795 u127 127),Z1322,Z1322⟩,⟨(R u109 Z2323 109),(R Z7062 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3525⟩,⟨⟨(R u109 Z663 109),(R (R Z5117 u78 78) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,Z6306,Z1575,Z1575⟩,⟨(R u113 Z2556 113),(R Z7328 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3739⟩⟩,⟨⟨⟨Z88,(R Z4164 u78 78),Z88,Z88⟩,⟨Z1000,(R Z5302 u127 127),Z1000,Z1000⟩,⟨(R u109 Z1925 109),Z6725,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7644 u88 88) u92 92),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z283,(R Z4563 u96 96),Z283,Z283⟩,⟨(R u87 Z1186 87),Z5602,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2088,(R Z6889 u88 88),Z2088,Z2088⟩,Z3357⟩,⟨⟨(R u65 Z437 65),(R Z4857 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u92 92),Z5986,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7160,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3591⟩,⟨⟨Z751,(R (R Z5150 u78 78) u96 96),Z751,Z751⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6390,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2628,(R (R Z7358 u16 16) u92 92),Z2628,Z2628⟩,Z3827⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4214 u96 96),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5365,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1975,(R (R Z6767 u16 16) u88 88),Z1975,Z1975⟩,⟨(R Z2972 u60 60),(R Z7678 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4689 u127 127),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1215,(R Z5641 u126 126),Z1215,Z1215⟩,⟨(R Z2203 u108 108),Z6933,(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3437⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4903 u126 126) u127 127),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u12 Z1425 12),Z6126,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2506 113),(R Z7232 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5182 u78 78) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1773,(R Z6474 u88 88),Z1773,Z1773⟩,⟨(R u113 Z2708 113),(R Z7392 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4010 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,Z5236,Z931,Z931⟩,⟨Z1850,(R Z6577 u30 30),Z1850,Z1850⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7456 u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z193 u76 76),Z4288,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1095,(R Z5433 u96 96),Z1095,Z1095⟩,⟨Z2020,(R (R Z6820 u30 30) u88 88),Z2020,Z2020⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7777 u30 30),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z360,Z4773,Z360,Z360⟩,⟨(R u91 Z1292 91),(R (R Z5759 u96 96) u126 126),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 Z2300 45),(R Z6997 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3498⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5086 u78 78) u126 126),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1513,(R Z6242 u16 16),Z1513,Z1513⟩,⟨(R u49 Z2528 49),(R Z7304 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4150 u78 78) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z981 87),(R Z5270 u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1884 u108 108),Z6662,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u56 Z2844 56),Z7552,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z261,(R Z4514 u96 96),Z261,Z261⟩,⟨Z1130,(R Z5480 u127 127),Z1130,Z1130⟩,⟨(R u56 Z2059 56),(R Z6853 u30 30),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3319,Z7843,Z3319,Z3319⟩⟩,⟨⟨Z392,Z4806,Z392,Z392⟩,⟨(R Z1332 u30 30),Z5817,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u109 Z2327 109),Z7075,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3550⟩,⟨⟨(R Z693 u16 16),(R Z5121 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1593 u23 23) u27 27),Z6322,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨Z2575,(R (R Z7335 u16 16) u88 88),Z2575,Z2575⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4182 u78 78) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R Z5317 u96 96),Z1004,Z1004⟩,⟨Z1939,Z6734,Z1939,Z1939⟩,⟨(R u113 Z2928 113),(R (R Z7652 u30 30) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z292,(R (R Z4582 u96 96) u126 126),Z292,Z292⟩,⟨(R u87 Z1190 87),(R Z5609 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6906,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3375⟩,⟨⟨Z455,(R Z4861 u96 96),Z455,Z455⟩,⟨Z1358,Z6002,Z1358,Z1358⟩,⟨(R u128 (R u112 Z2477 112) 128),(R (R Z7179 u16 16) u30 30),(R u128 (R u112 Z2477 112) 128),(R u128 (R u112 Z2477 112) 128)⟩,Z3614⟩,⟨⟨Z758,(R Z5157 u78 78),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6410 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2662 124),(R (R Z7364 u16 16) u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3831⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4224,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5373 u96 96),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1982,(R Z6773 u16 16),Z1982,Z1982⟩,⟨(R u124 Z2986 124),(R Z7703 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4732 u126 126) u127 127),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u56 Z1219 56),(R Z5709 u96 96),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2213 43),Z6940,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3454⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z5062 u78 78),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1466,Z6174,Z1466,Z1466⟩,⟨(R u113 Z2510 113),(R Z7252 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5197,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,Z6510,Z1779,Z1779⟩,⟨(R u113 Z2718 113),(R Z7402 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34039 ok34039)
