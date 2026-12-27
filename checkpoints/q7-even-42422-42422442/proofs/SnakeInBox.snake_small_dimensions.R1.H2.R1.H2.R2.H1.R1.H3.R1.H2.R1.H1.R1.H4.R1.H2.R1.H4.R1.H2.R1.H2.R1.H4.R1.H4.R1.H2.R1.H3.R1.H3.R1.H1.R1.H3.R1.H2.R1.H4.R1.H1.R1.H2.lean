import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s38274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 8707601871202370748430) (lf 57349)) (node (lf 128654337392778) (lf 1144030866671910996) (lf 8707908152260916215888) (lf 128654337392778)) (node (lf 130306155323533) (lf 918833285130780716) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663182) (lf 122605076414478) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 92919001325703) (lf 3416479) (lf 8781415881189735350308) (lf 92919001325703)) (node (lf 64325255864341) (lf 105565331324982) (lf 64325255864341) (lf 64325255864341)) (node (lf 729159) (lf 113262583201838) (lf 729159) (lf 729159)) (node (lf 17114800375) (lf 1153044111562899498) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 927848736896958504) (lf 8560145025396877279270) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 136350046027820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193522637144144) (lf 1144014369366425654) (lf 193522637144144) (lf 193522637144144)) (node (lf 9445872513900345131228) (lf 8707493781512778776584) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29140078370853) (lf 105565331415094) (lf 8707718984583891894322) (lf 29140078370853)) (node (lf 6912811079) (lf 1144030864188883028) (lf 6912811079) (lf 6912811079)) (node (lf 7047274537) (lf 9371900862525073948744) (lf 7047274537) (lf 7047274537)) (node (lf 3195149) (lf 6125057699778824273932) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3539285) (lf 9445777878926756741134) (lf 1597579)) (node (lf 34637770743823) (lf 116558836990036) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967751) (lf 109964048269356) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657395038999347280) (lf 1044951121959649300) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 9597722763) (lf 98966986489908) (lf 1153011673150717988) (lf 9597722763)) (node (lf 134702322458773) (lf 109964048924744) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827015) (lf 1117005965339246638) (lf 1827015) (lf 1827015)) (node (lf 113643749955258445950943320) (lf 130856849883192) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7822230218758660702340) (lf 112161125400620) (lf 8781451913285289263146) (lf 7822230218758660702340)) (node (lf 16912982196) (lf 105565197156404) (lf 16912982196) (lf 16912982196)) (node (lf 1892515) (lf 9371900852629469298742) (lf 1892515) (lf 1892515)) (node (lf 141304358953151) (lf 9445471630853560107016) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88858040197222780681601030) (lf 112163272884282) (lf 1062952873400696888) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 92362869424168) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129196200) (lf 950352988990685192) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162407) (lf 7674593209172499939340) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 9445534687845413175316) (lf 10000343173)) (node (lf 32439284441139) (lf 10200924204) (lf 32439284441139) (lf 32439284441139)) (node (lf 663631) (lf 1117009263874179116) (lf 663631) (lf 663631)) (node (lf 66528305913909) (lf 1071979317867429924) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9887797121270128132100) (lf 138551552573564) (lf 9002947946860493013028) (lf 9887797121270128132100)) (node (lf 93694038668630720082395158) (lf 1144026465739718732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368537) (lf 900818886352912436) (lf 14564368537) (lf 14564368537)) (node (lf 8523849851) (lf 1071972722542493758) (lf 8523849851) (lf 8523849851))) (node (node (lf 972861642219094152) (lf 13086703662) (lf 8781496949281563050026) (lf 972861642219094152)) (node (lf 139650796011678) (lf 1144014371514466358) (lf 139650796011678) (lf 139650796011678)) (node (lf 7852564549) (lf 954876376337989690) (lf 7852564549) (lf 7852564549)) (node (lf 1056895) (lf 846751500763332616) (lf 1056895) (lf 1056895))) (node (node (lf 22542605918217) (lf 113262583201859) (lf 1153055653616320568) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 9150404808059149271080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 1153044109281198088) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 846753699786588172) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 9445831925420820168724) (lf 13355786375)) (node (lf 1482805) (lf 113259898847278) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 105565330522158) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 116009885696042) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1171597) (lf 113262785183822) (lf 6936777503711955402790) (lf 1171597)) (node (lf 66524279136297) (lf 105564391850024) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827019) (lf 9298059832039456702516) (lf 1827019) (lf 1827019)) (node (lf 14020102025499227619388) (lf 1153049062921994344) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 105014032031895) (lf 878301994975412276) (lf 846774590507515954) (lf 105014032031895)) (node (lf 97926681115943859833552900) (lf 918844285750181960) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 954876383585796174) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 8781532959386884407304) (lf 3219847) (lf 3219847))) (node (node (lf 128104447385737) (lf 1117002671837872200) (lf 8707908141265799938108) (lf 128104447385737)) (node (lf 59928820162629) (lf 9371873823335123632168) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 950367282910494732) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3326265) (lf 8707745985290935238668) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 6936741461720796839950) (lf 77978150488493595035746308)) (node (lf 33538124898317) (lf 1144052854756982908) (lf 9445795929609149972560) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 1144013269854748716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8657952877) (lf 1004407180038225934) (lf 8657952877) (lf 8657952877))) (node (node (lf 13490004101) (lf 3539325) (lf 6936777502612443775012) (lf 13490004101)) (node (lf 64324987297813) (lf 954863186761908278) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 139650862661678) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 1044951123972915250) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704687637) (lf 10939121708) (lf 8560226090190170095654) (lf 5704687637)) (node (lf 68723570860085) (lf 100066161770542) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 954868686333313078) (lf 942183) (lf 942183)) (node (lf 9335178535360133824700) (lf 6936642379230459625480) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414891845003001860) (lf 927848737836482614) (lf 8707800049377184710706) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 810740295393443880) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 9371900864724097204300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293455) (lf 6936714439023520940044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3359067) (lf 6936714443421567451156) (lf 1089541)) (node (lf 61027123585063) (lf 92369177641000) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532717199) (lf 136352327729196) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 950352990869733412) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403045515) (lf 10939990074) (lf 8560136017098110894116) (lf 10403045515)) (node (lf 1098977826827436180) (lf 136352327991416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1630359) (lf 1144030862041055278) (lf 1630359) (lf 1630359)) (node (lf 113643749955257345633878072) (lf 950367286131720252) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691175943) (lf 116561319460908) (lf 855777391849963562) (lf 3691175943)) (node (lf 69823216705591) (lf 954862087652933684) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990851) (lf 112163071557690) (lf 1990851) (lf 1990851)) (node (lf 140204310388927) (lf 8560036922513145774088) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88859811120685952352403462) (lf 116561319460922) (lf 1044939574134423608) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 954855485616799784) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960523) (lf 122604673761288) (lf 7449960523) (lf 7449960523)) (node (lf 3309863) (lf 6936741460621285212172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 1153002877057695764) (lf 11074117765)) (node (lf 63225878470707) (lf 12886147116) (lf 63225878470707) (lf 63225878470707)) (node (lf 663625) (lf 1144050653250650156) (lf 663625) (lf 663625)) (node (lf 112434528969722038816768052) (lf 1004396186532397094) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 98966650126371) (lf 9445777891021384646692) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 1144027565251346510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117012018828214424) (lf 1116991671687921716) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 8255266875) (lf 1062965523690389572) (lf 8255266875) (lf 8255266875))) (node (node (lf 118757524668552) (lf 109962102112302) (lf 9445588743135569625130) (lf 118757524668552)) (node (lf 17248559293) (lf 113260301500474) (lf 17248559293) (lf 17248559293)) (node (lf 16443580645) (lf 1144030862041055290) (lf 16443580645) (lf 16443580645)) (node (lf 1056889) (lf 1098953083654176776) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241161) (lf 116561118134339) (lf 9002866895261339729980) (lf 57727112241161)) (node (lf 1663051) (lf 954855485616898088) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 950349690724188172) (lf 7315693613) (lf 7315693613)) (node (lf 3227955) (lf 1098955282677432332) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 7674593222366639472676) (lf 13356032135)) (node (lf 64325255864371) (lf 139648178307118) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544182333624451366932) (lf 1116992771199516718) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 134705544077493) (lf 950363986388828202) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1712271) (lf 136352529367160) (lf 1044926379994841126) (lf 1712271)) (node (lf 1405189058262908980) (lf 1116985077168799784) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1728667) (lf 9150512901047276126260) (lf 1728667) (lf 1728667)) (node (lf 141304224768237) (lf 1099008066416705644) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999903581552459918) (lf 107215270084660) (lf 1044932977064607794) (lf 999903581552459918)) (node (lf 117111478853765) (lf 1135017067864358984) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 1135023667215827028) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 9002947931467330224136) (lf 3293443) (lf 3293443))) (node (node (lf 25841543503883) (lf 954875284275494988) (lf 8781713131959281877052) (lf 25841543503883)) (node (lf 12249124497688531386436) (lf 9372062974519473537064) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449960495) (lf 1044957718492545036) (lf 7449960495) (lf 7449960495)) (node (lf 3473723) (lf 8781587004781436207116) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 846754799298215950) (lf 1335429)) (node (lf 59927477723173) (lf 10604445742) (lf 9445831973799331790956) (lf 59927477723173)) (node (lf 8707854107422429315212) (lf 1116992771199516716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8657952849) (lf 1071979316391034894) (lf 8657952849) (lf 8657952849))) (node (node (lf 13490135177) (lf 3441023) (lf 9002812838871671652388) (lf 13490135177)) (node (lf 103915996995733) (lf 12886147130) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777875) (lf 1117002666804314158) (lf 1777875) (lf 1777875)) (node (lf 9372063017957968363702) (lf 122608163455032) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 117110136283283) (lf 100066497314860) (lf 9445777892120896274470) (lf 117110136283283)) (node (lf 4094074925) (lf 112160789856302) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 7527172402059630149686) (lf 1892581) (lf 1892581)) (node (lf 14093889002893577470062) (lf 738665109437841416) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 125906229436549) (lf 1116999922186387510) (lf 9003074055346641010738) (lf 125906229436549)) (node (lf 13893165191) (lf 900812289283031080) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 9372081013107238862932) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391773) (lf 8560027917512914272268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 6567806583544469602324) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 92369177755688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092566125297806) (lf 1135017065582231596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 122606552809508) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 12886147139) (lf 9445579732637779984420) (lf 13624500363)) (node (lf 34638441930803) (lf 954873082366558280) (lf 34638441930803) (lf 34638441930803)) (node (lf 729173) (lf 819754092120686644) (lf 729173) (lf 729173)) (node (lf 141303956185305) (lf 1062965523153518652) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12282175639) (lf 138551552344108) (lf 1071950177184972842) (lf 12282175639)) (node (lf 140200686117047) (lf 100066161803318) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 138551351017530) (lf 1876069) (lf 1876069)) (node (lf 9445881518900173848766) (lf 765686707202113544) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 127005875298439) (lf 138551552344122) (lf 1044942872669356088) (lf 127005875298439)) (node (lf 128107132035269) (lf 864790095776350248) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 950373879711924232) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 8707628891700623392780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 9002857866071852417044) (lf 13221798021)) (node (lf 100617462112403) (lf 116558433779756) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432137) (lf 105565196288046) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320629) (lf 950373881725190182) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671480971) (lf 100066498166838) (lf 9445831934216913190948) (lf 10671480971)) (node (lf 855784546461073558) (lf 1135043455740772472) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1007643) (lf 918839889180065844) (lf 1007643) (lf 1007643)) (node (lf 17114816755) (lf 1062965524495695952) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 116561319460910) (lf 8707800044979138199594) (lf 10671579275)) (node (lf 614467) (lf 139648580960314) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 927851487286640712) (lf 15906676933) (lf 15906676933)) (node (lf 141304224751809) (lf 8560136001704948105224) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 57728185999369) (lf 136352529645688) (lf 8707746011679214305340) (lf 57728185999369)) (node (lf 13893214411) (lf 927847087629516840) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 1004396184787566604) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522869) (lf 7674692288364302270476) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1188989884648439812) (lf 3408249) (lf 6567806592340562624548) (lf 1188989884648439812)) (node (lf 29140480991253) (lf 900818891721736244) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 112155286781998) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150688575524852891828) (lf 1044951123436044330) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 114358739894408) (lf 139651064250494) (lf 7010609516003201613862) (lf 114358739894408)) (node (lf 34638710399019) (lf 98966650126380) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956932425629850) (lf 9371900851529957670964) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719069) (lf 1153055659991761012) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 319523) (lf 954862082686738484) (lf 7010609522600271380530) (lf 319523)) (node (lf 125908377182341) (lf 1135019266887614540) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577847527) (lf 1144052856703139964) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 9445777875628221857800) (lf 3514795) (lf 3514795))) (node (node (lf 58827831894059) (lf 954876383787122766) (lf 9445831947411052724284) (lf 58827831894059)) (node (lf 130306155323595) (lf 109955994992684) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449731119) (lf 1071979316256817164) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 9445777877827245113356) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 8560136005003482988558) (lf 1335431)) (node (lf 11068532865973856010252) (lf 12886196376) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12322920481182758551622) (lf 109955995090988) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8657903697) (lf 950352989795991572) (lf 8657903697) (lf 8657903697))) (node (node (lf 1006739467) (lf 10939990060) (lf 1044925280483213348) (lf 1006739467)) (node (lf 134702322573461) (lf 116558433779770) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777815) (lf 1117004865827602478) (lf 1777815) (lf 1777815)) (node (lf 70926621122617) (lf 127557509644344) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 117110136283269) (lf 12886237228) (lf 7010564482205951082538) (lf 117110136283269)) (node (lf 139101174472885) (lf 138549069316142) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876131) (lf 7822338321638029361206) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529086) (lf 7674584199774221926408) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526037914533249156) (lf 12886237242) (lf 855787287454646328) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 1116985074618040360) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 1004380791356112904) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227941) (lf 9445471633052583362572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 801722101290909716) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 954855490180513832) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465229) (lf 1117004865827602476) (lf 5436465229) (lf 5436465229)) (node (lf 64329148440629) (lf 950373881590972452) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5167489035) (lf 116561320018004) (lf 9445588739837034741796) (lf 5167489035)) (node (lf 31339772698647) (lf 927853683625541708) (lf 31339772698647) (lf 31339772698647)) (node (lf 991321) (lf 7822239241346715402292) (lf 991321) (lf 991321)) (node (lf 1121531563521933528) (lf 1099000917242314812) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282224791) (lf 107214463729710) (lf 7231970447087142141994) (lf 12282224791)) (node (lf 139650863194294) (lf 927841589400289334) (lf 139650863194294) (lf 139650863194294)) (node (lf 7047258149) (lf 1117002666804314170) (lf 7047258149) (lf 7047258149)) (node (lf 8658083965) (lf 8560054936911655288840) (lf 8658083965) (lf 8658083965))) (node (node (lf 8486322021408760414342) (lf 109964250579016) (lf 1099005860212703288) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 9297969753449839362088) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 1062972116733624328) (lf 16040943787) (lf 16040943787)) (node (lf 3457325) (lf 6936777489418304241676) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 9003056024455457079316) (lf 2617319431)) (node (lf 1089971177462849698) (lf 98966247473198) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1745107) (lf 954862082686615598) (lf 1745107) (lf 1745107)) (node (lf 139104933028053) (lf 1071979318001647654) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892837519) (lf 12886237342) (lf 8560054953404329705510) (lf 13892837519)) (node (lf 1107989974220062870) (lf 92369580310568) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 1135012671294242868) (lf 1810635) (lf 1810635)) (node (lf 70926889558077) (lf 1062977069569114216) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 499733) (lf 138551552344110) (lf 9445777894319919530026) (lf 499733)) (node (lf 1613893) (lf 116561118740564) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 927853686309896268) (lf 15369543845) (lf 15369543845)) (node (lf 141304157634752) (lf 9445579717244617195528) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 15637749927) (lf 139651064529022) (lf 8707800054874742849596) (lf 15637749927)) (node (lf 13893197963) (lf 7527172394363048755240) (lf 13893197963) (lf 13893197963)) (node (lf 1135037413930598604) (lf 950362884863918092) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3178809) (lf 9002857861673805905932) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188989886728839172) (lf 3187075) (lf 7231889378995314442276) (lf 1188989886728839172)) (node (lf 33538930286613) (lf 1116991673835913268) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002018649834406036) (lf 138546787074094) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 1071972721200316458) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422773267) (lf 810740302842593320) (lf 8707709970787567370278) (lf 3422773267)) (node (lf 94905178124558541550665770) (lf 109961766567980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827023) (lf 105565330554934) (lf 1827023) (lf 1827023)) (node (lf 141304224522429) (lf 6936606350433440595976) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1368227) (lf 1135014320561684532) (lf 8781496953679609561138) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1135020366399242318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 9298077857433082495048) (lf 15503777959) (lf 15503777959)) (node (lf 3227913) (lf 8707502790911056789516) (lf 3227913) (lf 3227913))) (node (node (lf 11476942986) (lf 1117009268907638868) (lf 8707800059272789360708) (lf 11476942986)) (node (lf 121510062301381) (lf 138546786975788) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773452495) (lf 1004392886386851854) (lf 140203773452495) (lf 140203773452495)) (node (lf 3227973) (lf 6125057700878335901710) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 8781388847497343172622) (lf 90117)) (node (lf 33538124898341) (lf 1135043456478969976) (lf 8781695128555888640080) (lf 33538124898341)) (node (lf 130306960629957) (lf 954862082686615596) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654017630414) (lf 950362884998135822) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 110511187370119) (lf 3441021) (lf 9002776810074652622884) (lf 110511187370119)) (node (lf 33538661720085) (lf 900819991233364022) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 116561118134318) (lf 974937) (lf 974937)) (node (lf 16712130791) (lf 97862105366578) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1116985077504344104) (lf 8707718977986822127654) (lf 12013756563)) (node (lf 1548349) (lf 138549069316140) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 900825490804768822) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 9445363544462503018504) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 55528894341157) (lf 107215270101046) (lf 8781505960878864318514) (lf 55528894341157)) (node (lf 6912860231) (lf 1135043456143425656) (lf 6912860231) (lf 6912860231)) (node (lf 8121032777) (lf 9372062992111659581512) (lf 8121032777) (lf 8121032777)) (node (lf 3244301) (lf 6272631652368769122316) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3359063) (lf 6272631656766815633428) (lf 1335443)) (node (lf 61027123585067) (lf 136350046290040) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 112163071557676) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657395038865129552) (lf 1062965520469164052) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 10403029131) (lf 107214464548916) (lf 7010609514903689986084) (lf 10403029131)) (node (lf 846776247694688404) (lf 112163072180300) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023647) (lf 1135020364117164078) (lf 2023647) (lf 2023647)) (node (lf 113643749955258445950943288) (lf 140751649374264) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 954862087049461892) (lf 112163272884268) (lf 9002812842170206535722) (lf 954862087049461892)) (node (lf 138551351550132) (lf 900818892124389428) (lf 138551351550132) (lf 138551351550132)) (node (lf 1990891) (lf 9298276005921082507318) (lf 1990891) (lf 1990891)) (node (lf 141304358887615) (lf 747672308692598792) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88859811120685952419553314) (lf 113260637044794) (lf 1071960072789655608) (lf 88859811120685952419553314)) (node (lf 99135754527527676485877828) (lf 105564390932520) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020815994978472) (lf 1004396184519131144) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211559) (lf 8560036924712169029644) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3228003) (lf 846758097833099284) (lf 11074084997)) (node (lf 30240126951443) (lf 98966247473196) (lf 30240126951443) (lf 30240126951443)) (node (lf 5436448841) (lf 1135023662652096556) (lf 5436448841) (lf 5436448841)) (node (lf 68727329300565) (lf 1153037514090479652) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13758472331) (lf 139648916717694) (lf 9445669804630327558180) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 954876380901441614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885001) (lf 918833285130829876) (lf 16711885001) (lf 16711885001)) (node (lf 8389615675) (lf 1071979319612260414) (lf 8389615675) (lf 8389615675))) (node (node (lf 118757524684948) (lf 12886237230) (lf 9002857878166480322602) (lf 118757524684948)) (node (lf 12953575613) (lf 12886196282) (lf 12953575613) (lf 12953575613)) (node (lf 7852564517) (lf 1117005965339246650) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 936823494652919816) (lf 8658067577) (lf 8658067577))) (node (node (lf 57727112241189) (lf 113262785462350) (lf 7231979464182001549372) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 9371765736944066543656) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389501035) (lf 1004380791624548364) (lf 8389501035) (lf 8389501035)) (node (lf 3522863) (lf 882782497342423052) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 6272640672762163413028) (lf 11208351879)) (node (lf 33538930286643) (lf 116558433779758) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610181) (lf 918834384642424878) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 122606955462698) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026924173) (lf 116559172583508) (lf 8560090982201348735014) (lf 14026924173)) (node (lf 66524279119913) (lf 900812295054622760) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056415) (lf 7822338320538517733428) (lf 2056415) (lf 2056415)) (node (lf 14020102025499227553852) (lf 1071986467847127148) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 105014031999119) (lf 98966985719860) (lf 855781789896474674) (lf 105014031999119)) (node (lf 117111747322053) (lf 927851485004939336) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 1117005970171428942) (lf 7986798631) (lf 7986798631)) (node (lf 3227907) (lf 8560226073697495678984) (lf 3227907) (lf 3227907))) (node (node (lf 15637749897) (lf 1135017070347386952) (lf 8781695117560772362300) (lf 15637749897)) (node (lf 44535388872717) (lf 9150539916047970631720) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554371768524) (lf 950373879980359692) (lf 138554371768524) (lf 138554371768524)) (node (lf 3359035) (lf 9445615748240659480588) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 8781415869095107444750) (lf 1106053)) (node (lf 59927477723179) (lf 1144052856904466556) (lf 9445804936808404729936) (lf 59927477723179)) (node (lf 8117504253868195217548) (lf 900819985864507436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 1004417075643023374) (lf 7449976913) (lf 7449976913))) (node (node (lf 92919001325701) (lf 3359103) (lf 7010564478907416199204) (lf 92919001325701)) (node (lf 93091568025198314593337364) (lf 1116992773347541046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 581655) (lf 918844280247222318) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 1062965522482430002) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645083369476) (lf 13086605356) (lf 9445669805729839185958) (lf 10182981059645083369476)) (node (lf 4094124077) (lf 10603675694) (lf 4094124077) (lf 4094124077)) (node (lf 942187) (lf 1116998272918945846) (lf 942187) (lf 942187)) (node (lf 9445872510601273245884) (lf 7674512142180183867400) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 88255274414894044026257412) (lf 954863187500105782) (lf 8707908135768241799218) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 819747494782402600) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 9371900865823608832078) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178773) (lf 7010501415318493364236) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3391835) (lf 8707601874500905631764) (lf 872488965)) (node (lf 61026049777679) (lf 92369177657384) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 138551351017516) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 1004396186398179364) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 13087473722) (lf 8707709969688055742500) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 138551351246972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 1135043453861691438) (lf 2023575) (lf 2023575)) (node (lf 141303956283625) (lf 1004417078730031164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893331) (lf 136350381572140) (lf 882798990016839722) (lf 10268893331)) (node (lf 69823216705583) (lf 1116991674238566452) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990819) (lf 113262583201850) (lf 1990819) (lf 1990819)) (node (lf 9445881521099734106334) (lf 8707610875103090622472) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100616656707719) (lf 136350381572154) (lf 1071961172301299768) (lf 100616656707719)) (node (lf 128106595147973) (lf 1116985074618056744) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 950362884595482632) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 7010528436916257636364) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 7010609506107596963860) (lf 13221601413)) (node (lf 92484965266054652776169490) (lf 109961363914796) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858317001) (lf 1144052852273938476) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434676543674628493180980) (lf 950362886608748582) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1215997189164187654) (lf 98966986539060) (lf 8781713118765142343716) (lf 1215997189164187654)) (node (lf 105015642841255) (lf 1117009266021957716) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007699) (lf 1135006070465839156) (lf 1007699) (lf 1007699)) (node (lf 17114833147) (lf 1098994320709419076) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269787) (lf 109964249595950) (lf 7674728333653995716650) (lf 1269787)) (node (lf 140750441922748) (lf 116558836432954) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 1135043453861691450) (lf 15638241477) (lf 15638241477)) (node (lf 141304359002361) (lf 1152996279987929096) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 31338833158153) (lf 116561320345684) (lf 9445588753031174275132) (lf 31338833158153)) (node (lf 5302231115) (lf 1116985074618155048) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 1004392886252634124) (lf 8389501005) (lf 8389501005)) (node (lf 3326259) (lf 1152998479011184652) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 8560036937906308562980) (lf 7305658333200028598407)) (node (lf 33538661834789) (lf 819754098428919860) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308436063486623764) (lf 1144014369366392878) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9298276040563618513108) (lf 1004407181917274154) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1155209) (lf 138549405139068) (lf 1062940778772758566) (lf 1155209)) (node (lf 11511308765289750364200) (lf 1134999475678314536) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2056395) (lf 9298086853637220974644) (lf 2056395) (lf 2056395)) (node (lf 139105067245805) (lf 1153051261139943532) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 999903581552427150) (lf 900818892459933748) (lf 1062947375842525234) (lf 999903581552427150)) (node (lf 125907571875973) (lf 1144024267119116360) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 1144030866470584404) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 9445669789237164769288) (lf 3318163) (lf 3318163))) (node (node (lf 58827026571307) (lf 1117004870861127756) (lf 9003074060844199149628) (lf 58827026571307)) (node (lf 12248998395249496195084) (lf 9372080988917983051816) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927727) (lf 1062965519932293132) (lf 7449927727) (lf 7449927727)) (node (lf 3506491) (lf 9445669791436188024844) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 7010609502809062080526) (lf 1597573)) (node (lf 59926403915789) (lf 98966650945588) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 1135007169977434156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8657936489) (lf 1153044109683851278) (lf 8657936489) (lf 8657936489))) (node (node (lf 13490266249) (lf 3473791) (lf 9445534696641506197540) (lf 13490266249)) (node (lf 134702859460787) (lf 109961363914810) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827033) (lf 1144024264971190318) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 122608297689144) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190661) (lf 107214597963820) (lf 9445795906519405789222) (lf 99516071190661)) (node (lf 8389107765) (lf 113260301500462) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 9298059833138968330294) (lf 1925349) (lf 1925349)) (node (lf 14093889002893577470014) (lf 6936714436824497684488) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 810740302977712260) (lf 1135007172595253302) (lf 9445795913116475555890) (lf 810740302977712260)) (node (lf 8486430125394151096454) (lf 918826688060948520) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 9372081032898448162936) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473693) (lf 8707601870102859120652) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 765693304271880212) (lf 1409392645)) (node (lf 11142328842320922066958) (lf 105564391800872) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8781650092566125265038) (lf 1144024264971190316) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867123) (lf 950362886474530852) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7453250302387237781643) (lf 13087801496) (lf 8560145024297365651492) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 1117002668952191048) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 864791196093300788) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360920) (lf 1062972120223285308) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10671546515) (lf 139648916504620) (lf 1098971775351849002) (lf 10671546515)) (node (lf 140200686117023) (lf 105565331374134) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315726437) (lf 139650862661690) (lf 7315726437) (lf 7315726437)) (node (lf 9408965512754617893054) (lf 6936741458422261956616) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819747502366670982) (lf 139648916504634) (lf 1062957271447273528) (lf 819747502366670982)) (node (lf 114912455598217) (lf 7379508369780556333096) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 1044951121154342920) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 8781415867995595816972) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 9445579723841686962196) (lf 7231862348606289805445)) (node (lf 133602945179827) (lf 136349643374636) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912791199944) (lf 900818886352863278) (lf 114912791199944) (lf 114912791199944)) (node (lf 139104664576213) (lf 1044957720237375526) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892706443) (lf 107214598815798) (lf 765703199876530214) (lf 13892706443)) (node (lf 1107989974220161190) (lf 1144050654995529848) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558312546783019034) (lf 927847088434823220) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 17114816747) (lf 1062972121565462608) (lf 17114816747) (lf 17114816747))) (node (node (lf 86871821664394) (lf 136350381572142) (lf 8781587021274110623786) (lf 86871821664394)) (node (lf 1614019) (lf 109964048973896) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 954873085050912840) (lf 15906676901) (lf 15906676901)) (node (lf 141304291885304) (lf 8707709954294892953608) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 11342766245) (lf 138551351337084) (lf 8781532987974186729532) (lf 11342766245)) (node (lf 15772262603) (lf 954868685393788968) (lf 15772262603) (lf 15772262603)) (node (lf 110016824868412175078228012) (lf 950357387305697292) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3359031) (lf 8560136003903971360780) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205152082650513412) (lf 3424633) (lf 765702100364902436) (lf 9740205152082650513412)) (node (lf 64324987412517) (lf 918833290231250996) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 113254932627502) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 1044957720505810986) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1204243) (lf 92369915838504) (lf 7231970444888118886438) (lf 1204243)) (node (lf 33539064487979) (lf 100066161770540) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832804045) (lf 9298276004821570879540) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719037) (lf 6051162634893771505672) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 352291) (lf 1116991674574110772) (lf 7674692309255023198258) (lf 352291)) (node (lf 8412670172896167502018) (lf 1144026466142371916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 7600977402648716738632) (lf 16040911047) (lf 16040911047)) (node (lf 3383707) (lf 6051171644292049518604) (lf 3383707) (lf 3383707))) (node (node (lf 90068884478223274941366282) (lf 1117005970372755534) (lf 8781587032269226901566) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 112155286683692) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 1098994316951322636) (lf 69826438094895) (lf 69826438094895)) (node (lf 3547567) (lf 8781713105571002810380) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 8707709957593427836942) (lf 1597575)) (node (lf 34637770743847) (lf 109961767223368) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322785372643846045710) (lf 136347495383084) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13577380159482921549904) (lf 950362885400789012) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 2885787659) (lf 13087473708) (lf 1062939679261130788) (lf 2885787659)) (node (lf 103915996881045) (lf 136349643374650) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728711) (lf 1135019264605519918) (lf 1728711) (lf 1728711)) (node (lf 66528306077753) (lf 127558314950712) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 810731505810817156) (lf 13087801388) (lf 7674647268860702900266) (lf 810731505810817156)) (node (lf 12886450356) (lf 139648580960302) (lf 12886450356) (lf 12886450356)) (node (lf 1925351) (lf 9298077847537477845046) (lf 1925351) (lf 1925351)) (node (lf 141304358985975) (lf 8560027915313891016712) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1026919682161262724) (lf 13087801402) (lf 882808885621522488) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 1134999473395957800) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 950340894362599432) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260709) (lf 6272640659568023879692) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 6936777493816350752788) (lf 4630683653)) (node (lf 1581225) (lf 1116985076766146600) (lf 1581225) (lf 1581225)) (node (lf 5436465229) (lf 1117005965339246636) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867109) (lf 1044957720103157796) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3020005381) (lf 136350381834360) (lf 8560226089090658467876) (lf 3020005381)) (node (lf 65424767508519) (lf 954875281389813836) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901705) (lf 9150404814656219037748) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186392) (lf 1153037515701092412) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282159239) (lf 100066497314862) (lf 7674692304856976687146) (lf 12282159239)) (node (lf 1144019871287656606) (lf 954863187164561462) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852630117) (lf 1135017065582231610) (lf 7852630117) (lf 7852630117)) (node (lf 8658083965) (lf 8707628889501600137224) (lf 8658083965) (lf 8658083965))) (node (node (lf 1035927981061849222) (lf 112163273834572) (lf 1153049056546455608) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 9371756729744811786280) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 1071979315988381704) (lf 16846250155) (lf 16846250155)) (node (lf 3506477) (lf 7010564465713276665868) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 9003074038853966594068) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 100065759117358) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728707) (lf 1116991671687872558) (lf 1728707) (lf 1728707)) (node (lf 139104933028021) (lf 1153037514224697382) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113810124955787) (lf 13087801502) (lf 8707628905994274553894) (lf 113810124955787)) (node (lf 9076653868811560468630) (lf 810740302507049000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1144019870549000244) (lf 2056413) (lf 2056413)) (node (lf 70926889492541) (lf 1062977070374420584) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 499725) (lf 139648916504622) (lf 8781713122063677227050) (lf 499725)) (node (lf 46734412161093) (lf 136352328040568) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 954875284074168396) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 7674701293364533772296) (lf 3162371) (lf 3162371))) (node (node (lf 128104447402121) (lf 927851487487967304) (lf 8781587031169715273788) (lf 128104447402121)) (node (lf 15772246155) (lf 9150485872852442087464) (lf 15772246155) (lf 15772246155)) (node (lf 138554371817700) (lf 1004406080392364044) (lf 138554371817700) (lf 138554371817700)) (node (lf 3211577) (lf 9445579719443640451084) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10268778631) (lf 3219847) (lf 7674611236765148987428) (lf 10268778631)) (node (lf 64325524332597) (lf 1135006072345428020) (lf 64325524332597) (lf 64325524332597)) (node (lf 9002984002601856041108) (lf 139646432919598) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 1071979318270083114) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 92369915953192) (lf 8781496947082539794470) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 112160789856300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2089183) (lf 927841584031416374) (lf 2089183) (lf 2089183)) (node (lf 139104664527037) (lf 7231754255613330292744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1400995) (lf 1144013272338382900) (lf 9002857882564526833714) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1144027565653999694) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 7822347338732888768584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681))) (node (node (lf 15704875170) (lf 1135023665269669972) (lf 9445669822222513602628) (lf 15704875170)) (node (lf 130306155323589) (lf 139646432821292) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983758) (lf 1004393985898496014) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3260741) (lf 6272631653468280750094) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 6936723447322287325198) (lf 155653)) (node (lf 24741897609229) (lf 1135043458626453624) (lf 9445777915210640457808) (lf 24741897609229)) (node (lf 130305886822541) (lf 1116991671687872556) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983758) (lf 1004406080526581774) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 110512261111943) (lf 3473789) (lf 9445498667844487168036) (lf 110512261111943)) (node (lf 64325524299813) (lf 918834389742878774) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 136352327729198) (lf 729111) (lf 729111)) (node (lf 16712130743) (lf 950362887414054962) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 1116999921246863400) (lf 8781505954281794551846) (lf 7748434236364146507923)) (node (lf 33539064504365) (lf 139648580960300) (lf 33539064504365) (lf 33539064504365)) (node (lf 827459) (lf 918839889314283574) (lf 827459) (lf 827459)) (node (lf 9445872513900345000124) (lf 6936615357632695353352) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88253503491431971867082756) (lf 900827140072210486) (lf 9002866889763781591090) (lf 88253503491431971867082756)) (node (lf 5302181895) (lf 1144050655398183032) (lf 5302181895) (lf 5302181895)) (node (lf 8121032745) (lf 9150539935839179931724) (lf 8121032745) (lf 8121032745)) (node (lf 3162383) (lf 6567779557548658819084) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3424599) (lf 6567779561946705330196) (lf 1597587)) (node (lf 61026049810447) (lf 138549069545596) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717255) (lf 113262583201836) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255348851) (lf 1071972719723921428) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476770955) (lf 100066498117686) (lf 7231970443788607258660) (lf 11476770955)) (node (lf 1098981675319574692) (lf 113262583808078) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826967) (lf 1117009263874179118) (lf 1826967) (lf 1826967)) (node (lf 113643749955258445950812216) (lf 140752454680632) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 954862087250813060) (lf 113262784528428) (lf 9445534699940041080874) (lf 954862087250813060)) (node (lf 1564735) (lf 918833290633904180) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 9372062982216054931510) (lf 1925315) (lf 1925315)) (node (lf 140204578889919) (lf 6936723444023752441864) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 88859811084653856798556166) (lf 113262784528442) (lf 1098981670956531768) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877768) (lf 918826688060964904) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925227) (lf 950357387037261832) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 6567806579146423091212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 1062930883168108564) (lf 13221568645)) (node (lf 63225610018867) (lf 100065759117356) (lf 63225610018867) (lf 63225610018867)) (node (lf 5436448841) (lf 1144030862041055276) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1153044111160246308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13758472325) (lf 139651064201342) (lf 8707908128071660404772) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 1117005967487074382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564270233) (lf 927840484519788596) (lf 14564270233) (lf 14564270233)) (node (lf 8523833403) (lf 1153044112905076798) (lf 8523833403) (lf 8523833403))) (node (node (lf 972861642219094152) (lf 12885450798) (lf 9445579735936314867754) (lf 972861642219094152)) (node (lf 141300197744829) (lf 109961766567994) (lf 141300197744829) (lf 141300197744829)) (node (lf 6778560549) (lf 1117009263874179130) (lf 6778560549) (lf 6778560549)) (node (lf 8658067577) (lf 1044909887320424456) (lf 8658067577) (lf 8658067577))) (node (node (lf 31338833174537) (lf 116561118134307) (lf 8707718990081450033212) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 105564391030824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742765) (lf 950340894631034892) (lf 7315742765) (lf 7315742765)) (node (lf 3162419) (lf 1044912086343680012) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 747687701855387684) (lf 13355835527)) (node (lf 31339638579237) (lf 136349643374638) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 927841584031383598) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 950362886877184042) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171593) (lf 116561320067156) (lf 846767993437749286) (lf 1171593)) (node (lf 1405154423445291048) (lf 927833892818894888) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1728715) (lf 9150503893848021368884) (lf 1728715) (lf 1728715)) (node (lf 14020102025498824900668) (lf 1071986468652433516) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 999886538786652302) (lf 107214463778868) (lf 882803388063350834) (lf 999886538786652302)) (node (lf 112713432342661) (lf 954873082769211464) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 1144027567935701070) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 8707800026287440527368) (lf 3252619) (lf 3252619))) (node (node (lf 1044928033423917192) (lf 1144024269602144328) (lf 9003056046445689634876) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 9371900844932887904296) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1004417075508805644) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 8560226075896518934540) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 801718802756026382) (lf 1138821)) (node (lf 59926403964941) (lf 92369581178920) (lf 9445795942803289505896) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 918834384642424876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8657952873) (lf 1044957718626762766) (lf 8657952873) (lf 8657952873))) (node (node (lf 110511187370117) (lf 3383707) (lf 8560090981101837107236) (lf 110511187370117)) (node (lf 93091568025198314593222676) (lf 1135007171857055798) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 974871) (lf 927851479636181038) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 1153037515030003762) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516071190675) (lf 98966985670700) (lf 8707908129171172032550) (lf 99516071190675)) (node (lf 68723570860077) (lf 12886196270) (lf 68723570860077) (lf 68723570860077)) (node (lf 942147) (lf 1135012671428460598) (lf 942147) (lf 942147)) (node (lf 2089087) (lf 6125057697579801018376) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063557) (lf 954870335600754742) (lf 9003056040948131495986) (lf 99517145063557)) (node (lf 13490512007) (lf 92362869407784) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915977) (lf 9298276022413756923988) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195157) (lf 7231862344203410636812) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 9002749779680795328532) (lf 1409359877)) (node (lf 61027123585039) (lf 810740302104395816) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297862) (lf 918844280247222316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 950357388916310052) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 12886147107) (lf 8781496945983028166692) (lf 13624270987)) (node (lf 1098981675319459988) (lf 139650862874750) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798002143725928598) (lf 1144050653250650158) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303956283609) (lf 1044951124644003900) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10671562903) (lf 136352529055788) (lf 1044928579018096682) (lf 10671562903)) (node (lf 69823216672815) (lf 1135006072748081204) (lf 69823216672815) (lf 69823216672815)) (node (lf 1597603) (lf 116561118134330) (lf 1597603) (lf 1597603)) (node (lf 9445881521099733975230) (lf 8781397851398063046664) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005875314855) (lf 136352529055802) (lf 1098982770468175928) (lf 127005875314855)) (node (lf 110514274869385) (lf 1134999473395974184) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1004406080123928584) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 7674611223571009454092) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3260777) (lf 8560136008302017871892) (lf 11074183301)) (node (lf 92487031319406406334308386) (lf 112160387203116) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14027448525) (lf 819754091852234798) (lf 14027448525) (lf 14027448525)) (node (lf 112434676557187076642734132) (lf 1004406082137194534) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1216014781350232070) (lf 98966650249268) (lf 9003074047650059616292) (lf 1216014781350232070)) (node (lf 100617327796375) (lf 1135023664531472468) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007691) (lf 1144013269854797876) (lf 1007691) (lf 1007691)) (node (lf 16980599027) (lf 1153037516237963332) (lf 16980599027) (lf 16980599027))) (node (node (lf 483355) (lf 113262784528430) (lf 8707746001783609655338) (lf 483355)) (node (lf 1597507) (lf 136350046027834) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 1144050653250650170) (lf 15638241445) (lf 15638241445)) (node (lf 141304359002305) (lf 7231970428395444469768) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 57728185999397) (lf 136352327729187) (lf 7674728343549600366652) (lf 57728185999397)) (node (lf 7181295691) (lf 1144006672785031208) (lf 7181295691) (lf 7181295691)) (node (lf 8389500973) (lf 950350790235832332) (lf 8389500973) (lf 8389500973)) (node (lf 3424565) (lf 7010609501709550452748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8707610890496253411364) (lf 1122313)) (node (lf 33538661834773) (lf 98966247522356) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307415701) (lf 12885377070) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040563618513076) (lf 950367284923760682) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1712269) (lf 138551552622716) (lf 1098969576328593446) (lf 1712269)) (node (lf 1405189058262892584) (lf 1144006674933071912) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1663131) (lf 9150539922645040398388) (lf 1663131) (lf 1663131)) (node (lf 139105067245757) (lf 1153051261945249900) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140077751713934) (lf 927848737702264884) (lf 1098976173398360114) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 954875281792467020) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 1135043458425127032) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 8707908112678497615880) (lf 3350935) (lf 3350935))) (node (node (lf 58827831877675) (lf 1135019269370642508) (lf 9445795918614033694780) (lf 58827831877675)) (node (lf 12249124497688531386380) (lf 3892690988) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 1062972117002059788) (lf 8523735119) (lf 8523735119)) (node (lf 3522875) (lf 8707908114877520871436) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 7231970431693979353102) (lf 1138823)) (node (lf 59927477723149) (lf 100066162573366) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 1144014369366392876) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 950349691261059092) (lf 7315726417) (lf 7315726417))) (node (node (lf 110512261243017) (lf 3506559) (lf 846766893926121508) (lf 110512261243017)) (node (lf 99517816152213) (lf 112160387203130) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 927853678659469358) (lf 1777863) (lf 1777863)) (node (lf 66528440393785) (lf 116011630624824) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117108257235077) (lf 10939220012) (lf 801734195918815274) (lf 117108257235077)) (node (lf 8389107757) (lf 116558836432942) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 9371846809433940754486) (lf 1990885) (lf 1990885)) (node (lf 14093889002893577404478) (lf 7010501413119470108680) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 1026919682362613922) (lf 1144014371850010678) (lf 9445804920315730313266) (lf 1026919682362613922)) (node (lf 1646665) (lf 927833887449907240) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 950336496316022792) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178789) (lf 8781388846397831544844) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 6936741465019331723284) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 900812294651969576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 927853678659469356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159669) (lf 1004406082002976804) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1155085) (lf 113262785134670) (lf 8707718976887310499876) (lf 1155085)) (node (lf 31339772796951) (lf 1135017067461705800) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901717) (lf 7527091336166825705524) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315284712) (lf 1071979319478042684) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 139651063988268) (lf 1153014971685601322) (lf 12282159251)) (node (lf 140200551833759) (lf 900819991636017206) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852597349) (lf 927851479636181050) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 7231889363602151653384) (lf 2105473) (lf 2105473))) (node (node (lf 1035927981128999074) (lf 139651063988282) (lf 1062977062656868408) (lf 1035927981128999074)) (node (lf 128107668906181) (lf 7822230227550390878248) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 1044957718224109576) (lf 16846282987) (lf 16846282987)) (node (lf 3375405) (lf 9445498654650347634700) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3244397) (lf 9002866873271107174420) (lf 1105927)) (node (lf 133602945163411) (lf 138548666662956) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728595) (lf 918833285130780718) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1062965521677123622) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671480967) (lf 10940039226) (lf 6936741474914936373286) (lf 10671480967)) (node (lf 1107989974220161174) (lf 1144052854018785404) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 954868686199095348) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 1071972723750453328) (lf 2072701) (lf 2072701))) (node (node (lf 221197) (lf 136352529055790) (lf 9445669807928862441514) (lf 221197)) (node (lf 1630403) (lf 112163072229452) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1117002671636545608) (lf 16443547845) (lf 16443547845)) (node (lf 141304291885248) (lf 8781496930589865377800) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 128104447402149) (lf 138551552901244) (lf 9445615774628938547260) (lf 128104447402149)) (node (lf 13758980235) (lf 1116998271979421736) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 116007872430092) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408183) (lf 8707709956493916209164) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 6936741473815424745508) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 927840489486008372) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 116553870164014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040562678857908) (lf 1062965521945559082) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3422724115) (lf 107213658357800) (lf 7674692302657953431590) (lf 3422724115)) (node (lf 34638576115755) (lf 10603675692) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353237) (lf 9372062981116543303732) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653533) (lf 6272523563778688778248) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 417827) (lf 1116999922052169780) (lf 8560136024794692288562) (lf 417827)) (node (lf 7822338331541218279556) (lf 954876381304094798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 7822338331533634011208) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 6272532573176966791180) (lf 3178761) (lf 3178761))) (node (node (lf 90068884532266470469812234) (lf 1135020368882270286) (lf 9445669818923978719294) (lf 90068884532266470469812234)) (node (lf 112713566560397) (lf 113254932529196) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361574202983892762670) (lf 1153037512479866892) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3178821) (lf 9445795892225754628108) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 8781496933888400261134) (lf 1204363)) (node (lf 25841409253391) (lf 112160790478924) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920481182758551566) (lf 138546787074092) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1657395038999380072) (lf 950367283447365652) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 2885804043) (lf 10939990062) (lf 1071946878650089508) (lf 2885804043)) (node (lf 134702859460773) (lf 138548666662970) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023635) (lf 1144026463994478638) (lf 2023635) (lf 2023635)) (node (lf 66528305946681) (lf 129756532932664) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 954846693886673028) (lf 109962102112300) (lf 8560090984400371990570) (lf 954846693886673028)) (node (lf 138551351550132) (lf 819754098831573044) (lf 138551351550132) (lf 138551351550132)) (node (lf 1990887) (lf 9150539923744552026166) (lf 1990887) (lf 1990887)) (node (lf 141304358985967) (lf 8707601867903835865096) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1368103) (lf 109964249595962) (lf 936852081955274808) (lf 1368103)) (node (lf 57730333745221) (lf 1144006672784916520) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117020816129425576) (lf 950349690455752712) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309861) (lf 747674507715854348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 8707664924895688933396) (lf 4630814725)) (node (lf 1573032) (lf 1134999475275661352) (lf 1573032) (lf 1573032)) (node (lf 5436465225) (lf 1135020364117164076) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 1062965521542905892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5167489029) (lf 136352529318008) (lf 8707800041680603316260) (lf 5167489029)) (node (lf 34638307680295) (lf 1117004867975446604) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 9297978767246163886132) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410180968664) (lf 1153044112770859068) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 84122774184073) (lf 107214597963822) (lf 8560136020396645777450) (lf 84122774184073)) (node (lf 139650863194270) (lf 1116992773750194230) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315693637) (lf 1144024264971190330) (lf 7315693637) (lf 7315693637)) (node (lf 8658083961) (lf 6936777487219280986120) (lf 8658083961) (lf 8658083961))) (node (node (lf 1384489) (lf 113262583201827) (lf 1099008059235991608) (lf 1384489)) (node (lf 8560262142083443769540) (lf 819747495050919976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 1098994316682887176) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 7674647252368028483596) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9445795896623801139220) (lf 9597689991)) (node (lf 1089970077883973778) (lf 10201022510) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1990867) (lf 1144013269854748718) (lf 1990867) (lf 1990867)) (node (lf 136905641205973) (lf 1153044111294464038) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 927828394254614662) (lf 109964250300488) (lf 8781415882289246978086) (lf 927828394254614662)) (node (lf 31339772813353) (lf 819747501761806376) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 7600959377255090946100) (lf 1810587) (lf 1810587)) (node (lf 68727329366077) (lf 1071984269629177960) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4093812749) (lf 139651063988270) (lf 9445795908718429044778) (lf 4093812749)) (node (lf 97926681079912863791333380) (lf 138551351296124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 1117004870659801164) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 8560145008904202862600) (lf 3187075) (lf 3187075))) (node (node (lf 11342749833) (lf 954873085252239432) (lf 9002947960054632546364) (lf 11342749833)) (node (lf 1679437) (lf 9150503887250951602216) (lf 1679437) (lf 1679437)) (node (lf 130307833233612) (lf 950363984375562252) (lf 130307833233612) (lf 130307833233612)) (node (lf 3277113) (lf 8707718963693170966540) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11342520455) (lf 3375485) (lf 8560054952304818077732) (lf 11342520455)) (node (lf 31339638464533) (lf 1144013271600185396) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 109964048269358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 1098994318964588586) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 105564391890984) (lf 9002857875967457067046) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 113260301500460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826975) (lf 954863182198292534) (lf 1826975) (lf 1826975)) (node (lf 139104664395965) (lf 7674476113383164837896) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1466531) (lf 100066497347638) (lf 9445579740334361378866) (lf 1466531)) (node (lf 1630279) (lf 1117009266424610900) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9371873840927309676616) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 6936642381429482881036) (lf 3293449) (lf 3293449))) (node (node (lf 128654337392778) (lf 1135023667417153620) (lf 9003074065242245660740) (lf 128654337392778)) (node (lf 114912724033677) (lf 105565196288044) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 950352989393338382) (lf 139654017663206) (lf 139654017663206)) (node (lf 3293509) (lf 6936714440123032567822) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3293515) (lf 765690005736996878) (lf 155655)) (node (lf 59926403964965) (lf 1144050657881211000) (lf 9003074071839315427408) (lf 59926403964965)) (node (lf 130306960629901) (lf 1135006070465789996) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976937) (lf 950363984509779982) (lf 7449976937) (lf 7449976937))) (node (node (lf 10268778629) (lf 3506557) (lf 801730897383931940) (lf 10268778629)) (node (lf 64325524299797) (lf 927841588997636150) (lf 64325524299797) (lf 64325524299797)) (node (lf 680007) (lf 138551351017518) (lf 680007) (lf 680007)) (node (lf 17114783987) (lf 950367285460631602) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220629) (lf 1144021519011135528) (lf 9445588740936546369574) (lf 1220629)) (node (lf 4094124085) (lf 98966650126382) (lf 4094124085) (lf 4094124085)) (node (lf 876647) (lf 927847088569040950) (lf 876647) (lf 876647)) (node (lf 9445872513899808129212) (lf 7674485120582419595272) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274378863047984037892) (lf 918841538581725238) (lf 9445588747533616136242) (lf 88255274378863047984037892)) (node (lf 6912794631) (lf 1144052854421438588) (lf 6912794631) (lf 6912794631)) (node (lf 7047028777) (lf 9298113888429124780108) (lf 7047028777) (lf 7047028777)) (node (lf 3244303) (lf 738667308461096972) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 738671706507608084) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 139648581173374) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 116561118134316) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1098994317488193556) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 107214598766646) (lf 7674692301558441803812) (lf 13624254603)) (node (lf 1098981675319574676) (lf 116561118691412) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2023623) (lf 1135023662652096558) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445145505848) (lf 1004407183125233724) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 116559171977260) (lf 846770192461004842) (lf 1237015)) (node (lf 34638576148527) (lf 927840489888661556) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925283) (lf 109964048269370) (lf 1925283) (lf 1925283)) (node (lf 140204578824383) (lf 7674593206973476683784) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88859811120682653817520134) (lf 116559171977274) (lf 1153024867290284088) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 927833887449923624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742763) (lf 116007603994632) (lf 7315742763) (lf 7315742763)) (node (lf 3260711) (lf 765688906225369100) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 1098959680723943444) (lf 10000375941)) (node (lf 32439284424723) (lf 10201022508) (lf 32439284424723) (lf 32439284424723)) (node (lf 663629) (lf 1135043453861691436) (lf 663629) (lf 663629)) (node (lf 112434676557187077582389300) (lf 950352991003951142) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 112159649513604) (lf 13087522862) (lf 8781695104366632828964) (lf 112159649513604)) (node (lf 93696104730989123407757334) (lf 1135020365996589134) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711884953) (lf 954862082686664756) (lf 16711884953) (lf 16711884953)) (node (lf 8255332411) (lf 950373883738456132) (lf 8255332411) (lf 8255332411))) (node (node (lf 118757524684936) (lf 13087801390) (lf 8707718980185845383210) (lf 118757524684936)) (node (lf 17248559295) (lf 112160789856314) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 1135023662652096570) (lf 15906709733) (lf 15906709733)) (node (lf 1056893) (lf 1062924286098341896) (lf 1056893) (lf 1056893))) (node (node (lf 57728185999399) (lf 116561118781524) (lf 8781505966376422457404) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 900812289283145768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501029) (lf 1004384090159480844) (lf 8389501029) (lf 8389501029)) (node (lf 3195187) (lf 1062926485121597452) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3195253) (lf 6936723459416915230756) (lf 11208417415)) (node (lf 31339638579221) (lf 138548666662958) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486623812) (lf 954863182198259758) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 139104664330421) (lf 1004406082405629994) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14026924169) (lf 136350381883512) (lf 855775192826708006) (lf 14026924169)) (node (lf 11511308765289750364200) (lf 954855490583167016) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2056403) (lf 7822347327737772490804) (lf 2056403) (lf 2056403)) (node (lf 141304224768245) (lf 1099008065611399276) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 999903581552459926) (lf 105565197197364) (lf 936846584397103154) (lf 999903581552459926)) (node (lf 125908377215173) (lf 1117002669354844232) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118569510) (lf 1117009268706312276) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3285391) (lf 8781587002582412951560) (lf 3285391) (lf 3285391))) (node (node (lf 32438747504683) (lf 954875282128011340) (lf 9445777904215524180028) (lf 32438747504683)) (node (lf 59928551661581) (lf 9298275998224501112872) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960527) (lf 1044951121422778380) (lf 7449960527) (lf 7449960527)) (node (lf 3440955) (lf 8707800028486463782924) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 6936777490517815869454) (lf 1204357)) (node (lf 33538124849165) (lf 10604445740) (lf 9445804950002544263272) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 954863182198259756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 1062965520066510862) (lf 7449944145) (lf 7449944145))) (node (node (lf 11342651529) (lf 3408255) (lf 8707664933691781955620) (lf 11342651529)) (node (lf 103915996995749) (lf 1144014371111813174) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557378146326) (lf 954873077803057198) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16577781943) (lf 116011093688376) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 107214463729708) (lf 8781695105466144456742) (lf 117108257235091)) (node (lf 8389107771) (lf 109961766567982) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 1144019870683217974) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023726655) (lf 6272631650169745866760) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 125906229469349) (lf 1116992774085738550) (lf 9445777898717966041138) (lf 125906229469349)) (node (lf 15503843527) (lf 105564390916136) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 9372062998708729348180) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293461) (lf 7674584201973245181964) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 9445471637450629873684) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 819747501359153192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191291231262545068174) (lf 1117002666804314156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 116009483042852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 12886237336) (lf 9002857874867945439268) (lf 11476885643)) (node (lf 1499191) (lf 918844285347528776) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1144052852273938478) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 1044957721713770556) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268893319) (lf 138549404860460) (lf 1062942977796014122) (lf 10268893319)) (node (lf 106115691372703) (lf 1144013272002838580) (lf 106115691372703) (lf 106115691372703)) (node (lf 8929278100447367282850) (lf 136352327729210) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099197104318) (lf 9445480638052814864392) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127004935774343) (lf 138549404860474) (lf 1153025966801928248) (lf 127004935774343)) (node (lf 128106595147913) (lf 1144006672784932904) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 936823494854443016) (lf 16846266603) (lf 16846266603)) (node (lf 3195179) (lf 8560054939110678544396) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 8707709960891962720276) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 113259898847276) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027448521) (lf 98959939239982) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028083) (lf 1004407181648838694) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9961593105863866925062) (lf 107214464598068) (lf 9445795905419894161444) (lf 9961593105863866925062)) (node (lf 105015642742935) (lf 1144030863786229844) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 900825490670551092) (lf 614427) (lf 614427)) (node (lf 16980599019) (lf 1044951125986181200) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671579283) (lf 116559171977262) (lf 8560226092389193351210) (lf 10671579283)) (node (lf 565315) (lf 138549069316154) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 918844288031883336) (lf 16443613413) (lf 16443613413)) (node (lf 141304358969537) (lf 7674692286165279014920) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 57727112224777) (lf 136352328081528) (lf 8560172059089269456956) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 900825489865244712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 950352989259120652) (lf 7315497005) (lf 7315497005)) (node (lf 3506485) (lf 7231970430594467725324) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1188972292462395396) (lf 3375481) (lf 9445480653445977653284) (lf 1188972292462395396)) (node (lf 64325524299827) (lf 105565197107252) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771093) (lf 109955995090990) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618382004) (lf 950373881993625642) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1712265) (lf 139648916766846) (lf 1153012772662345766) (lf 1712265)) (node (lf 34638710399027) (lf 10603577388) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056347) (lf 9298113875234985246772) (lf 2056347) (lf 2056347)) (node (lf 141304224719085) (lf 1153052361456877678) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 303139) (lf 954862082686615587) (lf 1153019369732112434) (lf 303139)) (node (lf 117111747289221) (lf 1117004868378099788) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1144050657679884408) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 8781695088973470040072) (lf 3449251) (lf 3449251))) (node (node (lf 32438747488267) (lf 1144026468625399884) (lf 9445804925813288452156) (lf 32438747488267)) (node (lf 12249124497688531337228) (lf 12885278764) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735087) (lf 1071972719187050508) (lf 8523735087) (lf 8523735087)) (node (lf 3178813) (lf 9003056020057410568204) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 7674692289463813898254) (lf 1204359)) (node (lf 11068532865973856059404) (lf 10604445754) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806735) (lf 12885377068) (lf 61028331806735) (lf 61028331806735)) (node (lf 8657936465) (lf 950350790772703252) (lf 8657936465) (lf 8657936465))) (node (node (lf 1138699) (lf 13087522968) (lf 855774093315080228) (lf 1138699)) (node (lf 134702322573477) (lf 113259898847290) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023641) (lf 954875276826345518) (lf 2023641) (lf 2023641)) (node (lf 70926621122665) (lf 116012436029496) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 117110136316053) (lf 13086703660) (lf 6936777505910978658346) (lf 117110136316053)) (node (lf 11658900734477227950124) (lf 136350046027822) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1876163) (lf 7600977392753112088630) (lf 1876163) (lf 1876163)) (node (lf 14093889002893308969022) (lf 7231862342004387381256) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1026913085091496068) (lf 1144021519950659638) (lf 9445831941913494585394) (lf 1026913085091496068)) (node (lf 57729259987013) (lf 954855485616783400) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474212521) (lf 1004379691844468744) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195173) (lf 9002749775282748817420) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 9002776801278559600660) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 918826693161484328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712209) (lf 954875276826345516) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 1004407181514620964) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3020005387) (lf 116559172534356) (lf 9002866882067200196644) (lf 3020005387)) (node (lf 34638441930791) (lf 1144024266716463176) (lf 34638441930791) (lf 34638441930791)) (node (lf 729161) (lf 7600878312461798129716) (lf 729161) (lf 729161)) (node (lf 1153058410315284696) (lf 1098994320172548156) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10671546503) (lf 98966985670702) (lf 7010609518202224869418) (lf 10671546503)) (node (lf 105565935550622) (lf 918834390145531958) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258181) (lf 954873077803057210) (lf 7047258181) (lf 7047258181)) (node (lf 70927023841401) (lf 7674611221371986198536) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1035920284480454790) (lf 109964049014856) (lf 1071984262045827128) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 9150395800859894513704) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1062965519663857672) (lf 16040943819) (lf 16040943819)) (node (lf 3391789) (lf 801717703244398604) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 8707800032884510294036) (lf 1006706695)) (node (lf 819754100241744018) (lf 139648178307116) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 696403) (lf 927840484519739438) (lf 696403) (lf 696403)) (node (lf 139104933028069) (lf 1062972118746890278) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 13087522874) (lf 7010528451209908797478) (lf 13892706439)) (node (lf 1107986125593821334) (lf 92369580294184) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 1116998272784728116) (lf 1810643) (lf 1810643)) (node (lf 70926889558125) (lf 1153037517043269712) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 172045) (lf 138549404860462) (lf 8707908131370195288106) (lf 172045)) (node (lf 1663171) (lf 113262583857230) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1135017070146060360) (lf 16443547813) (lf 16443547813)) (node (lf 141304291852480) (lf 9002857859474782650376) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 11342766217) (lf 139650862964862) (lf 8560226102284798001212) (lf 11342766217)) (node (lf 15772278987) (lf 1144019869743693864) (lf 15772278987) (lf 15772278987)) (node (lf 139104127590605) (lf 122604942196748) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424567) (lf 8781496932788888633356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188989886728839174) (lf 3506553) (lf 7010528450110397169700) (lf 1188989886728839174)) (node (lf 33538930286629) (lf 954862087250280500) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117540287063797563540) (lf 136347495383086) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 1062972119015325738) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 92369915854888) (lf 8560136018197622521894) (lf 3422740499)) (node (lf 94902964506261946789871642) (lf 12886196268) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353229) (lf 9372080995515052818484) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653501) (lf 630578718380752904) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351843) (lf 1135006073083625524) (lf 8707709977384637136946) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1117005967889727566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 9150503904843137646664) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 6936615359831718608908) (lf 3211529) (lf 3211529))) (node (node (lf 90068884532267569981440010) (lf 1144027568137027662) (lf 9445804926912800079934) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 136347495284780) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485263) (lf 1153044109549633548) (lf 140203773485263) (lf 140203773485263)) (node (lf 3195205) (lf 9445831921022773657612) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 9445579720543152078862) (lf 1335435)) (node (lf 61026049810471) (lf 113260302106702) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758518798) (lf 139646432919596) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1657395038999380048) (lf 950373880517230612) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 5033517067) (lf 13087473710) (lf 1098968476816965668) (lf 5033517067)) (node (lf 134702859460757) (lf 139648178307130) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728663) (lf 954876376337989678) (lf 1728663) (lf 1728663)) (node (lf 70926621024313) (lf 129757338239032) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 954862087250813074) (lf 109964249595948) (lf 8707664936990316838954) (lf 954862087250813074)) (node (lf 16913006781) (lf 98966650175540) (lf 16913006781) (lf 16913006781)) (node (lf 1892547) (lf 9298113876334496874550) (lf 1892547) (lf 1892547)) (node (lf 141304358985919) (lf 8781388844198808289288) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 30239724216359) (lf 112161125400634) (lf 1044938474622779448) (lf 30239724216359)) (node (lf 57729259970569) (lf 819747494782418984) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 1004392885984198664) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3326245) (lf 6936723446222775697420) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9002812830075578630164) (lf 9463472261)) (node (lf 1466419) (lf 1144006674530418728) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 1144027563506122796) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 1062972118612672548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5167751181) (lf 138549405089916) (lf 8781587017975575740452) (lf 5167751181)) (node (lf 30239992635415) (lf 1135019266484961356) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 105565196337204) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 1062972120357503038) (lf 2056315) (lf 2056315))) (node (node (lf 84122707067016) (lf 10939220014) (lf 8707709972986590625834) (lf 84122707067016)) (node (lf 1144019871287656606) (lf 1135007172259708982) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693605) (lf 954875276826345530) (lf 7315693605) (lf 7315693605)) (node (lf 8658083961) (lf 7674647250169005228040) (lf 8658083961) (lf 8658083961))) (node (node (lf 31338833174565) (lf 113262583898190) (lf 1153051255569743928) (lf 31338833174565)) (node (lf 7969930299079227113608) (lf 864791195287994408) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 1153037512211431432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 8707664920497642422284) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 9445804903823055896596) (lf 11208302727)) (node (lf 1089971177395601554) (lf 12886147118) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 100059450884142) (lf 1728659) (lf 1728659)) (node (lf 136905641205941) (lf 950357389318963242) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9597722761) (lf 112163273556044) (lf 801731996895559718) (lf 9597722761)) (node (lf 66524279136309) (lf 92369580408872) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827027) (lf 9150485879449511854132) (lf 1827027) (lf 1827027)) (node (lf 14020102025499227619436) (lf 1099005866588143720) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1279055281267048460) (lf 819754099167117364) (lf 9445831937515448074282) (lf 1279055281267048460)) (node (lf 97926681115941660810297348) (lf 139650862923902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1135019269169315916) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 7674728314962298044424) (lf 3195139) (lf 3195139))) (node (node (lf 15637749925) (lf 1117002669690388552) (lf 9445669817824467091516) (lf 15637749925)) (node (lf 42336231399437) (lf 9150512894450206359592) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371817676) (lf 1004407179904008204) (lf 138554371817676) (lf 138554371817676)) (node (lf 3309881) (lf 7674728317161321299980) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13490004103) (lf 3391869) (lf 8707628904894762926116) (lf 13490004103)) (node (lf 64325255864357) (lf 100065759150134) (lf 64325255864357) (lf 64325255864357)) (node (lf 729171) (lf 112163071557678) (lf 729171) (lf 729171)) (node (lf 16712130803) (lf 1153037514493132842) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 107215269986344) (lf 9445579733737291612198) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 116558836432940) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1056849) (lf 1116992771199549494) (lf 1056849) (lf 1056849)) (node (lf 139104127525053) (lf 8559919828922833928200) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351717) (lf 107214597996598) (lf 7674701316454277955634) (lf 1351717)) (node (lf 5302198343) (lf 1135023664934125652) (lf 5302198343) (lf 5302198343)) (node (lf 8121032807) (lf 9150539933640156676168) (lf 8121032807) (lf 8121032807)) (node (lf 3326217) (lf 9002677717688710758412) (lf 3326217) (lf 3326217))) (node (node (lf 128654337392778) (lf 1144030864524427348) (lf 9445795923012080205892) (lf 128654337392778)) (node (lf 130306960662733) (lf 900818886352863276) (lf 130306960662733) (lf 130306960662733)) (node (lf 131407344877774) (lf 1004396184921784334) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342661) (lf 8560027918612425900046) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p38274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c79f82f3148d0ae6793818f02ee339479f876b055e0aec7a782b91ec6077c2a681970092215215ccce51e7e0abc7a182b71eb60aec7a78171031e157c0e382b90daa1b7436c8f651ed6154c1a385db0b4a16b42d98f671e6e087c1cb8f07013a493c3d187610f5e07dc18681f2872f038477e813f0412292215ccf43038e157c34d853519ca3cfc15782bb031e3c2c285858b072a1f7c32688650eba1e8415c42bb82ee0a3c2f142b99e861a6c29a818f1e16071c2af850b0b160e543ef864d10d21d9c3fd82bb05720adc318878f073a0e5c7af439d86a601442ac8376872f063c78583950fbe3d0c0e385351b5e0d3c1ac803b073a0e5c1b0848f104620943b9876f1066204444885f51eca184c28045f590ae20fc2af853502e2154c2ee85a50b5a16cc2878f671e6e3cd4312860d249e1c4c2fa83cb08351e3e0c78f0b07ba1e3c7af834f00760d823c7cf4f1e860adc7ad818f1e1636c41a980510ab20de42798479097e214c3c78f6490a7184c3038f6b1ece0d1c426c7230ead1f7e23084651ebe174e1a980510ab20de2285cf430d3614d46728f3f031e3c2c0bb884b0ec2214c433864d0c8e1184232850b1ebe0d4c028855906f6066c1ee828f1e9e1f7c7b285d3042a082c3038efd1e6e3d9c05286028fbf3d3c3c7c4050f1b057477e476b9e4e063c7858f430ed606f40ef8f630a6a1a6c2af878d08c211947af835300a215641bc83950b1621343b387dd0f1d1e36793876b03be3d8c7a1869b037a05c40c78f0b05ce1f643ed875d0ec21e843c683c70002001c085478f85d63d0a3b5c18f1e163d0c4908f5f069e150401d846524263d8c34d92570c9a1b543b587a10eba1fd41b083dd0b96177c7b2476b9e86071c0b883c7000e3c2c7a182e70fbe042c3b5878ea4af071c43387610fb60b9a909c18f1e16339479f81770a9a065c0ca8049051e1fba42ac8551df91eb643c87ac99cb05c40c78f0b1e8603d431382b3049e1f143ae87f510ca33944908f5f069e150401d84650c920d7c349869b072a16847b14ce59e860acc0b88627031e3c2c07a824f0f8a1d743ec81bd03be3d8c34d82ea831f3d0c0bb804d031e3d942a98197033606f40e981df04c20a6c14a82a11e4e3d8c7a78f3f1ed205c42af82b30a6a189c90986d50bb616b42d98f671e6e087c17981a3049a30e63d1853b90f61f1a0c7c04d1e8605dc0c78efd19ca098414d829505423d3c79f8f690dba05d4313853b2426065c28885130a9a3d8c34d864710ca1d743d087c518723c9c92a824d05e60c5c79b5255855e06d261cc175038e0acc61c52138c4e05d49318f4299cb063c77e804d1e8605dc0cd81930a2a155c0e98f691e4e339479b921304d23cfc07f8f8d0246046c09884c1028d484e11d80e11e0e08746284ce582ee484c0c78efd062f02940fe418f8b8201340bb80b5031e066c0c992590a2a15342ac855703a63d7c20683e724aa3da47a18f630d3633947938f3f0566495c65a418f862e3cdc0268f4304c20a6c14a82a11e9e3cfc7b482150dba05d4313853b031e2484931c1bd03a6077c7938f6305661a6c32388650eba1e843e28c39878e001c127418f9ed23cfc05a85c11e8605dc7af840d07ce063c0cb81d303be3c9c7b182b30d36303461c92578d0a0b5c24c86b8831f3d0c0bb85110a2615340c78f631726071c79381b7082700540fe431781360834209831705363d3a209c0b50b8201347a18177033614542ac85571ebe3da41f3840d24ae3002206c41309b210323f7cefd02ba3d3a18bc2610b4e05cc14a82a11e7e3da417986dd03ea1eb43ae87ef062d1fe643687f890ab05747854191809a3c2c0248efd005200341a781770a2614c42a9855703223d947b483e708ca0d843fc876510aa07f479b85a7041a174c0ae86d506423d3a490c17700a215640cb4799813a3c1c04d80e11df916f65f98921043e08ac79b8f07015607e20ffc86d0f3102c62de80b103fd4986314825ca4b349647858f4324bf099c1408f3f1ed249762ab925b8c520974007819aa4b301340cd85150aae3d0c7b4925784d23cfc92ac0ff04b9494e9278f0690871d94421850ea4a33c1c7b380ab0c05178e12b8259001e14540cd45df8bbe144c2f1524f82e6016c10e81a4a49b152c2cd524b8aa21c02924c4ed0815491e02c855f034949165cc8587185d490e2498491015202b42785241815608062d982008b47168c571858516cd3d86591858316553cd679a821f1ece0e647b04f359e6e0e6479a45a38b0e160c57445a18b4614442d0522389f2488a1dac3b5075612b291fc5b90bfd37766ee8ddf095948f63948600a477486c0b6923982a2009a1e3c55f034d0f061e38495078148de1a984730aaa0dea390c7210ead48d62db85b509e148ce2628144a46313140a3522f906a48b6440881aa45705440595229910220d2913c17702f2079240ac4fb095a1c9427847718ee22052912c4f907120f44225842ea4470e2421952218c5a0972301c5b904011806301851b0c01487e26381468293053418382fa827f052424c813ea43b08ec0cb800d03f9486e099814f02d948662ea85d70a5d485e12082c4a42b0d3c224844706b9029e307860b23c1028e05180a709e1484e2938513009a066a7c6c0ff04b53c5e0b781869df73c5c01a802f1df53c5e7c6802b1e2d) (ReplayFast.packedGroup 6 0x13ec9418b9b0cb61bcc376831b0e5a0ccc56b52838daa0c8414f8a29098e2b5c940c12d028549fe2b4872aa45348a443f527d8262050a93dc64f0cae14ba3c8c8810f2149e641d883d10ed49de098868d05a949d636086e0a4e71a043309271897e1ada937c15102cd061e01e8186a4db13cc1b184768f4301cc2bcc7a110f21dd22bbc5790aee12b2935c5b90bf949a6346872c8f8f05e42bc87c6a4cf148c293810304b94996293851b00be06da931c047018d497e2aa84730ce949762a3859ca4b715242ce52598a8e177218bc17b062d495e2ba85fca4ab02bc2785253898612b27b4c4c70289104e2ba85b9082606ea3edc79710f61f6c7b452518a8e15bc0ec859ca46f1a0435c5213814a07e2793c17d1e4d3dae2aa866c9ed31a6c1764f678d32191a7afc5ab044a02740f94f5b855e0b9212fc17d04bd3d0e2b781d90a153cfe31487fa9e6b15a42fe4f2781fe0a649304f0b813a08740f94f078986166435c4daf815607f21fac4f101460fd406347fd90621ff2672c3230f2930e6063886b87ee101c278486987160f1242bc1c31e4d215607f80470235214e0528200908f0e340134811869e11941af47fb81fe1fbe0be825c8fbf12f425647d98a92167a3e4c04f08e6048a3e3c06903711db602792368d7b1db443546b58d6a125c35e47c58b5a176a3c0c87b0f011ec627b8704851f1ec4147924e8f5f148c2fe475b8eb600223d2c171056609323afc75f00110dee1a9840506f51e661a7854108ca0d823c7c177009a0a6c0cd478d897a11e23c5c40307e613c23b9c8790f891dbe39183388e1713ac20747038e06136c385476b86a60dea3b3c06909591d9639185fc8ec315a42cf475d8ad216722f1c7fb0b7b2164434450d82ee01240c9450b80c606da1e3c17724b90e5e0bb85e2864721e43d042b98ad21aac2ce428f8eca1e92114c50f0eda211a0fac35500ca10ac2b98392836316bc2d884f0832314bc01381b10a5e009c347813b05b1063e0bb85570c52066c007825a812f05dc7a1818f1e16025c130925e82171e8c43d87ae812f063c7858f4302ee025c0e989211ebe064419182e91e6e08a47ad828f032e002c0db81b30ade0abc1658f631e7e14dc07a810b05e63d3c14e8f6908ca1a6c313850b049d042e04b82e91e6e074c1148f5b02ee0a3c0cb800b036e15d47b385ab03660b2c79f80491dfa026c1578323032224847af818f1e16042c1e3829d0f923d3c3b282090f6207d2114c0970646074c0c882b904510a3e0c78f0b0aae3da404b81d3124215341e087df1e863d8c34d85310a220ba479b832303223d7c01d834f02ee06d40db805500c63c1c04e850d051e3d6c1658f3f01ea189c0048649072e1d6a286c2af031e3c2c2ab8f69012e074c490854d07821f7c7a18f630d3614c4191819104523d6c165850c85d3074c0bb82e88647074c0bb81731e6e0ba617481970a2607ea174c00b001a06dc28d81fc8573074c0c88177051e3cdc0fd81f90a2600340cb428f85e20bd4147419192423d7c0bb81950322064a147cf3f051e3d3a114c18f1e16025c0e989211ebe08a47b484650a823d0c0bb82b90092065c2a685531ec63d9434d832305d23d3c147850d9e7e189c1e3850b8c921f141cbc87910c90ba678584650a823d0c36e864d10ce1d843ed82e88647144404b81d302ee495215cc18f1e860c8c15882b91e7d0c8e0c7809703a624847af822902160ae614788551e9d042e7858f6908ca00ec79f80f5078e1f143ae878b021508a604b81d3031e3c2c0bb8557032e0654024829d0fdd025e0c78f0b1e8605dc793817105723da42ab80971eb60adc1918f4f053a06540cd81bd03be00340078f630abe0e5c11481a30f461d843e383c724c23cfa1e3c0f5049508a610d82291e6d0e5e9308f3f05ea0e5a191c0971eb60ae47b4855702ee0c8c1778f3f052e496a191c3231e6e063c78583c70f1908a6114822724a10f1e7938f43012e3d6c15b82b91ed2155c0b8818f1e1605dc02480a5032e066c0de81df052e3d8c79f855f01ea092c3e387610f46068c11481fd0b723d9a191cf43012e3d6c79382b705723da42ab8171031e3c2c0bb821b05e2057477e8049032e066c0de81df052e3d8c79f855f01ea068c61c824a812f0ae47b4818f1e160c8c2858f4f012e01243c6409785723da4191850b1e9e3d9404b8f370416169c2ab8f2702e2063c7858f4302ee066c14b8f3f01ea0acc179824b0f921d943d8879903e9025e15c8f690646142c7a785571e4e05c40c78f0b1e8605dc2de8197033606f40ef82971ec63cfc07a82b303f2025c05580a51e0e3bf402d8033078e1e8c3b0875f0f8e0024286824e8b7b3d940bb800d009201440fe8efd1ebe10342dc83e7042a16f47b3450b9eca155c0bb829d0336003402480511dfa3d7c20683e7180208341cbc1f91e6d0c8e15c8f69072e3d3c14e86fb06860c8a1cbc2b91ed2155c0bb850b0bea3cdc1048efd0092065c0de82b91ed205dc2ab82091dfa01240cd82971e7e0bcc79381711e860acc0c78f0b01ea092c3e387610f46065c0ef8f630abe1d9c34f8f6b068e0e5c929476785723da42ab8f2702e2063c7858f4302ee082477e804903360a5c79f80f505660bcc12582e70c4b1f1443c87d88a1705dc2858f370beb16cc0fd450b85723da40c7813f1486)) (q (ReplayFast.packedGroup 6 0x486e27e921aa6c304ac0a0416d89fa05b29afc6b70d6a1c143418593265d4d761c4844f07890fa61e583e8a6b70f442075359a53a009a9abc6cb0e961c120b4c4fd02d14d56377840ca6a711441df53518a3a167297bc4590cc64bda93fc68b24fd4d3e2558142a69b0a041449094a697050c0a3810f11e54a7627e929ca5231914948534994922bdc9a3c091268b04b4918480d907a2032948c45706264a429a1c81f110d4c9e2f2861a982f246448d8af7025a305c18786c30dc219145fe932725e54a46370810925214d060cf90fea67f034406a8026a67b0f041df85490ada167299dc4a907894ce6170867b0d494cde43886a0a66b045c90b533388921882966c17725994cc60838142a65f1b3c366852ea65b1134204532b89ba13bc384480390ea200a994c12d01220502993c14f02a24c62445c88d11161c4a992c6852647196c35b52858d8a0ca433e87128fcb4a143f253218d0a1aea98fc6c506524baa98ec65b0d692fbe2f88beea58313f41c4844f25814c6e170867b0d4d4c664798146a5d31304974526989fa0cd49344801901e200298bc0c5004d11a622b846888eb20cc280436788ea4aec1b385dca62b0dfc1d252d7897e4b5a959d2b30e054c4e0bb82a4a6231aec2b684aca61f1d2c986c6810d6d4c2e27b84f518460d6c6135305854a4c141534769801220c43b452e98cce4ba223cc45909ea11e2984c1d11e414c1e22b810708d54c1602681969e5b12a40a0481f907a207a78fcf6f1e3e070c796480f911a203a981c65b0e094c0633c9300840305ec10053018bde188438b929710b54b5e22c92d6a5ff121424182c6a5fb115c25a81090c8211aa95dc459257549b622c926c90bf218442f52fb893212ac35b52f989ee1c0297bc36708e94bd627d874b0d021cb23c6c45909ea199c3c652d78cb24b5a974c45909ea4ba2979c12d09fa05940a3814301a2043447947c38fe61f0a3dfc8610f7d4bc622c92e890ff1a94169c2d310fd4bbe47a86a4a5db04640888026a5b70f4427842d3910221c2168c2d109560b4a40dc6c10cf2115c25a863d10354a8e361863f253f0c243705283a5b61a82914c68d171d485e0988b938982050a5c7c4fb0e9a2e4a5c4c4570c7a11aa56bc4dd09aa4a8a514c0912461206e235881b103e220441e8871111e221c35087110c0e1b7a47ad22d10e123ce043807b004d097656b8b8f17124a940a784fd02720cbc0b588f311ea28a406a9283010e04fc0a38113092e0b5416c825d0a3a06da5cec2fb0faa2e6e44087e48fa722343e94b99a52e21ba5cbc37f10472234411848e972b1a1c345852e88f3130423c481390c2204a5c9c6cb0e592e4633384f50e092e265c48ad6971b19ec16f9216971712d422b863d0dc205642354b8997162e2424c8b8f171a05342578497092a2e4c5cc8a29098213145cb8b9108ae2e545ce92cb0e6a1d345cd830f0d8618f491492e4972b13f45c98b990cf61b14194873f0e26222c447888d110220cc415850109a610dc21e83c925822e525c4cb8f17162e245ce833309fa23cc47a8a29025a059c0b5926f029e03540138087028d2e2627e8b93173219ec47988f50e7e28a40968b8d0d8a0ca4389888f11021f949758b890286051c020810d253d4bae1208148a5d3045c23c52e78976160c35352e5896e112428052e381b24892970c56f0b3d4b7e0518026a5bb1b3438252db89120e9296cc6850d6d2e4e5c98a28a59b15340ca52c389fa0cbc941805d02d52e4e9668b9d171e2e4c3a88b9b0d821cd426388f311ea2b5c0968143028e010403d8091172212dc2248501106622344459283171619f4389832917194a0e27e832f254a49bc0a7802697272b5c9668b9d2506131c35b868517162e3419486c50956051c33b84a7094602445c892d9096e1c4c445888d1066140421b8443087a2e4c9618b94a5b34b343a08b9ca5af13d423c52d5821a009a969c0910b3d4b4627787048faf21d43eb52cf8d0619fc29752cda5061a045c7874f0d6e131c51452cb89f60ccc39684ef02cd4b2636986d10a5d4b1e023811b003a031a962c45d0da218ba961c3d12583036421752bf88b213cc23c52bd88b211e295dc36308e94ae622683d108154ade2a385daa56b116423a483b907a20ea959c4f7256316b492c52af81fe095a956c5690a8e167a947c5e50c411946328865f0a5d4a0e56b8b8f251e2e7494192ab8e9e0ccc1a552a9898e050a953c5ef0e294a9627e832f254704e40b352a1898e49f2947ca29171e4a3c5cb8ad7098e23cc47a84fd025a050c0a38115021e4a7e03d8027253b05440688164a51f2e349478b89060e1b14941863102124a7441e87eb110e4a7c5cd875115ae0d2c192832f029209045c5528f971a1b14318865b0cc22e6c5cb830f15ae4a3c94e883d110e4a7e39d86e0a53b115c40f84b108d54a6e942881aa53320cc94bc88d11154a0e9418b970cb21984190529587120f12914d2290dc14a4e440887ea523220c944846a903b2074370887511054a2e120828aa507115c31884b1250611ac9478ad6a5074a2c5c79283173a118440c888d0fc62b5c51484c7025a0c0c0a18147053e01045c4812301fa059c192832f171a2e2c0a686c504820bea947c10714524a362639280a51713f456b528990ea2072943c87f250b220444752838d02) (q (ReplayFast.packedGroup 6 0x1d3ca0283310d761cb4398865f281f15a4964540d8e5a1cc4a0286bb0da61b442b485490a5d4a9e19592a6a8174b2439554098092066a2cbc5910b2e14baa03c5ad0a5d50163a7930ca53f1b0c94f540390561ff41ae54018b321aea9ffc33125921cb29fec7ff0f3d17e62fc85f70a5d4fee95e92b50e0204549fcc55106ed4fde1c984aca7eb042482953f391ea1a829f2c803091e0e9409393e4a7e31474336488985f61fb63f68888a7df0f5420853ed85be1a929f5c4a707894f960368146a7c30e2421653df8262051a9c2d29d10b14d2690c932f0e014b0e27992bf08ee18c41ac92c2949313341f649199492246426093dea61704b49ec4c29812204fa613c3cb10493096276840e984715541bc4c218962110c1ad9384982f035c0134bfd86f215442074bef80c606ea57bc5892635246e34086ba9233309c9a48c2127c230a43a492e51072217c41a922d0f22160c60b84490962292448c891b27ca041c9b8846908d62ff41ac835b261618c411e810d0226308c0478af7025a4a740a38027092a0354035816502d606ac0a584ed09de0ce49f480b502be0c0c38287090e46170421a861b17de30929f4c41127cf170431153e5949204fc047823ca7c7023c09f53e19492131c9efcaf7025a4f6411e52838e961b2c615c6810e55305e9a48c210892309c2588a4918561d1c9728837182e30a49b9928327bb041c9edc06d027d305e9a48c2118561d1c97288352526305a9ecc08f028d305e52484c71856305c6134f2d892a3cb29ebc67d26f54f56064841ea7a716542975283900620b494153d18ab21daa9e7c4ab028d4f364098838a79704b40a353c9887248ea9e3c3bf06b211a29e2c3590c624ad29e1c33502cd2006400841ea5df4bbc23553c18bca1c429dfc04b06ed4ef69a186dea77704e4346833505a94ee62758410a76f1a3419a8732a76b1d0c36093ad8cf24eb29d9c01702354ec699784f0a60f18c498353af8d7215f41d253ad8bda1c429d5d21907a610229d4c68904a618ba9d3c4cd0e214e9644793a3a5264d329d0c6c10cf21c429cfc01d02354e7628e866aa7371b149ccc6790e7e1c4a9cbc389085d4e569978704a7270f542055391808a0dd2941c63d0b064a0a9c7c54f0bb54e36254842e826b04ec09a5355a5760d8c9aa538ba45e119a9c4c093098616649ae538782d605a425584ef0e654dc63209370a70b11a49c1d22d106a14023b8c77110c54e0607e8164a6ff04cc013537d8cf24dee3608712a6f30ce40b54f0b9e160f0a9bbc55506ed4dd606480f08ceb0dfc20f466f8cea145433753738e8a18f49b8c501245e11aa082c13302094dbe91a85fe8ed31da4415536d8d1a1cb29b5c54b06ed4d36361830f0dc14b0e96186a0a697160c1d3530180a215640cd52c389120e8a923c6cb0e5548ee1e584189e17129c35c488d899a1b8a440c04f06ed21ee1e8842e90f317bc196871690eb0fc427848738a960dca436c041008a11da433c13b00c212b2430c36d256904d609a802690b313049a5436788b20d9a428c5ad0bb9212639e9300908b04e4961484189fa48ea40dc73d103520fe143934c830f15140c345f582f217d241ec17b0be920c60b88f0a882705ec20947f38392491a0fdc17903f506860b881a0849f05d4127424d82ea0932125c175049506960b881a4835305c40d441a382e2068a0f9c17303e507de0b981f686bb0d3c1ae435f869e0d7a1b0c34f06c1062e0b7818a88d7115c235446788ae119a0c4c16f031106160b781848fdb1fcc3f647d18fe61f42413c83d104d201641e8804801321b4004477990da1de2414c87b10511d7e43d875e905f21ec43347f790f61fda3cbc87b0f2d159e43085669017218440547b990c21ee2247c875091d20b643a88728f9b21d43e648079102201a404c88110111ede44087b6904b223441247e3911a1f8a3dec88d0f791fc63f888508fff1fc43ff43cf90620f3a3c4c8310f111df6418877c8fbb21643ee450f90f2143a3adc8790eb51e1643c87848acf21242b3450f907e143a415c8450a1d20a6420850e89a720b42694827905e134a412c82909a5201e41584d2891f20942474805904e123a1e7c807079d1d8e40283ce80131d8c00453698abe069e0b881a6a6cf3c6429181f9003a1fba95dc4bd09e64aea9b2c12d02cd4bde27a92f6a4ff13ec93f5321898e4c82994c4c5265149be27e926ea55f05f4957479980761e627afc1731ebd36be0bd8dae8a1705e4285524182f64902930c17d24c10f1e14b83c6831f0a5c0c7522182fa4882301c17b0c05066e0bb819a833305dc0cc437386a60dca1bcc35306f118be22e862e820b117c082419582ee06520cbc177032d064e0bb8192837305e40dc41bb82f206ea0fcc17b03f106de0bc81b6836b05e40da41b382f206ca23ec45908f911de22c847688f7116423d437586a60dd21bbc35306ed10be27c842e87270d541c94f1982f607ea0fec17b03f910c627c8430885b13e4216443389f210ca21ac4f908691cce27d87328e5713ec395472f89f61cba04bc0971e31096e0be825a84af05f412b425982fa09627c6c17d1f194d8e098921e82d713f40b5416589fa05920b3c4fd02cd1cb627d872c8e6313ec39852f58d964bd2914c33124514b1634392c490a705ec4294f4382f23d0a058c17b0161) (ReplayFast.packedGroup 6 0x471489b820d1f994a2e2a994bf032d492e2a98196a2cb1d24a1850e38aae065265dd41d0b391a1e3a686870695300e1099074971f079c86b498f864e2c1a4b0c4f50cc6492c95a490f82ee05ec8424687a2ca08ec871890f131e1a1c5c78497063212ac3a686cb0e5e48a45f7896118064a2c5de818105c64282601c3190e9a48a46018193032a32ec0268557263219045445319a382099c830528ba4b60bd4945496192c2257c535899116394a2e8d782652171496e89a8265210932ee27a849702ee52bc0cd85130a2e32ea871c23b0d0e2e3c3a6868b24524594871518da85e1a9a871c1b52316441c15990e2a3170af415890eea2cb1d244c7511d888250ca871d1af057a43ba846c19f21dd32ee27a86cb172a198ca638700921f2e3c24b84ab121e245c48a8af51322291a487c687171e125c18c84ab2452243c489891115e62644522490f8956125c120890d121e2bc45218991a90a49bc98c498fa4524bd418c8687171e125c2558cbb290a49bc4c789ab135a4c6454d498f931e09044b9897524de521498c8a78931f49bca42898f13224c645454cbba4524bd418c8cbb0d0d40e60ee819299772cac9458b3c8d0f1d34365872f0d0e2fbe2dc8f188d0f48a418c874d29461b2c39792f50d0e08ec65d825d180a304416e9163222a2fbc5fb4cbb863248a43a68cbb04761a1c81c8b8e9f7f42348718207040a3efa871d08f041a3e1281cd4a30956125c97a90e3180640e2871d0e3028e40e2871c0e501d605aca66908da23e41c41098fa4a073299454594631535403600e81228d0f2e3c3459229047606d43434c038956125c0c98043009a0502343c687047632ec5c7849724520c643a694a30d1612ac97a8147028644740208193180640348c9869f0d32462c92d9190a01b01040c9900d2072081c12e81cd037e438a81cd0930d3e4232806c0910b41300e8b5916f21be421c103825d038645a42d083bb09fe459a343c23b197648a418c874d29462e3c345868725ea403408f911d299245ac8b7903929aa534c8c6916d0a9a152ca65908722ca081c2328c02a9a715243099168a99348a43a686cb0e5e0c64a5194d329915356338859d2319447689291150d3e1a6488e925b224540363a6831904764bd49148cbb29462e3c34586cb0e5e13d43808663201a534c89291150d3e167488e54d3a9a62fbc8b1500d863208ec3658cbb0e9a13d43808663032a48a4a51900d29aa45ac84382071481535618c922929914036a64911497df086c11090df17de4032a69d4d305be29140f38a7ea9a7290c0f38a6ca993296c16f8a58997748a418c874d29464bd437d94c9224a448c65d8699222932eea519123222a32ec13f828120e240c4a68c5530f1d32ee6028cbb1992518c62d54c98df61d34365872f0b5a2e3c914831929461a2c25592f50476530c92e918d2992533658094cd199233fc5e594cf83020b7484354cd83ce2c5aa65d4cb299a42441409024a99b09fc13e903ea99745b481c8289210d46368c6916f232e1a6c8c7518da996463434c9168a9971a7c34b916ca98f125ca4f92b50aa2531aa64d4c502d5531e01180251729531606c85fea987154c0ca54c1808e048aa5fc01100262e52a27c0bf02bd2fbe2ba8beea85b1c34a16944ea97b2a6c31f8a9ca977013c01354b98e5e1cc434592c8a96f0ccc99f54b5888e1402a59c631257552c6595867b163952be026805108ed52b628f85250bfd52ae28c80110a56046c33692bca953144c2ff54a783761a2c2ba8732a94b153c336549fa56a527c95e54a384b218b4315872ca9434af495a80ff293f013c08d549d87b2009a936c4bd24d9526e28d859aa93313740b35497808e012c23b533fa90a4cfaa4ad37f02c94cfe99f9239a90a05ac0b481372471524e024943ca9231b0c370548f8d8a0492a46c4eb0811522e24c84a9078552261c880d7085d521e1829172a88319e4a205485829e04cc0b3528b84822d32082c14f02091a9635282d30dc91f3e23587cf251551a697e8109060e0904a345483951a090454e548180e61df4427547fa63e1f94942547d829e13c2a3dc43928f30f2c20e537f826e4dfaa3bcd8b0be232a2a3ac49709324b2aa39c3330e5951c62f2872aa64f1704993546f8d86172c371546d8a46177243fc74510fd209e4138886a2930c9c0f39148a8d71b4c39954698f9e0a2aa33c1ff0f0551962e886e2a8c70c9c0f3911890ff18fc43f54618e7e31eaa2fc04d28bb155c0cd545ba8ae5166584832b1661515ea298329161551562c18848a8a70c9c1968b50a8a3013c3b5544f8cfa2a2aa26cb990d4d512e38b9449a5321402a23c56d0ad612b2945c3052515511647a846aa8871d243a08cf4a83b1524a0e54418e7e4bbaa1fc67d024b0494280543d8aa6066aa1dc0d902c950e627e84fb06813bc677686dd1de150de1ad8468a86b4d0c93a543390761402a18c6a5285f49e4280542d8cf219ec54747cf903e1f3aa15c6410c7e2b32a14ccbb0c7a32f243fc87f2545222e04a8131246104964458832823f0494007811ea84f4f3420f54258c7a1a92a11d2930dc150862f78620a83f210c3b1541d8a8e1c0aa0dc449186520ae19992f48b5316a42f5882aa8331b0494854178d8a0cac389541586ae13c233ac80f0ce916562ca86b4a827191494f54118d0a)))) (q (q (ReplayFast.packedGroup 6 0x37b436d834a9b8f13f458c448d89fa2bbc27d84fd091a2c126dac6db094a124cab38db50286394c72b8dc71c9236e46d44dc79b8e3a9a72bc23b1bd938ee27d84fd1c76514ca2d8b409ca737b436d954d03f23c6400a851b1c9f08ec0db4db58db6138c25184fb094a13542498db52a9a0b540fc8f190532005428d8709036e0764a9d4db59bda08ecab386db1b7236a412e8db509f613f45828aef065a2bca724c4fb09fa2914520832d160937b6ab386db1232383478c8ddf1d4e16cc10a8ebe9b7307e478c800d2ad11b6e41e86db068e549a36dcded05d2392427184d50e0e393c36d8e5304ba3a7c0e58db924ca3c62729cded05d205ec7294e4f9bda0ba40bd8e4f1ca7484c6d44e4f89fa2c0a6f6cded1c9b02ac0fc4dff8a263c626f6d5672a62548c7248dff107a13e427d860109c613543838e4d1c9e553c6d48ded2aa2182472b4ded97f21ce45fd4da99b52376c6e582111bd9393e27c84fb0c0209746d495451be139366fb8e451cba3a946d481bf04b937fe26a84e309461294249921d0e0e39340a18147052a0a8474982d70d6e1b5c7278dff1cba3a9477081c72a9137fe6ff9515033e395c3098e52aa2b13ecaa38bea9c9b135427187072aa6545474f8e4d0dae07142ab8e3f1b7148760bd85530b664872a98c4fb09fa0d1c19e4e4989f613f4a98823b1c9154c611d9530aae7007429181fcaa63129424981d7028e54c2ab8d5711cce081c75955718406084473b556f8b7e14ba3f9c1710fe555b600880c6aad73af4740820b1dd938deab58ebf10a639ac1018e3724970124925556b841608447358e37014a07f402495698a26065aab3c0a503f155962a695638092065aab0ce372aab128425184a5092655546ee4e499c920cfaaafc56f03693a4e2a681e11c7f010c0cb4e3183b63a4a6d4ce3f0426083c7594d9f9b3e36a4718555d8f3a3a6e3be806e9b5336a40e78e9aaab701ccaacc77d0f39555e28d85dc9c7f38d410a8e3eaaab084c75f4dc782b605646e3555389fa2892a98c4fd143154be5ac835b16a53a4e2b7805f0371393e27e8b3e9c93128c252952305b136d60de8e931c6e06fc0e681cb1b69383627d84fd1c9e54bca984e018aea06d26ffc4fb195e1cfc6554df98e9232b26ddc1bd1d4207340e58edd1d7236ea6ccc1bd1c0237e40e681cb1c1a3ae46cc4dfb9bf608ac10f8dfe9bf737ec1128e48aaa308ac70081bf1bf1553e72c8ea1037e3902aa6c4a3094a0b62774c0630365393e27e8b429c7713ec27e945b163536d67748e4e9b3f367c0e881cb1c75367e6da81cd1b3d552e2b795348db71b6c7224db99b7236b2778c05f036d3a7e74f8e908db738d436d8e3e9dd306d40d9856f00be36d26e0c05f036536e66dc86db1b813ae602f86d98ade06da36bc6d91d723af436b8eb29d3f3a7c36d8ea48db33bc436d86d91dd139367268e5d0db6395aaa4c4fd15d5551627c84fb2a8655145d755478e761cfc5f3554589f213ecaa185f117c1550e2f785ed174d550602b806eaa3f547c27d84fd2a7f2bb41958ade9c2338446ff822d1cf5384611182211c2154f61919524aa771ae43a94ce599ca5492a9cc5ed1ddd54de25b8d528c8f150c3138646aa6b06dc00d852eaa670ca45a1553189fa2c32a8dc0592a3554be1958b5eaa5b075c02f952b8aea06daa94c059034d549e27184fb09aa1d543ab865b0e11549602d822b2a35548e27d84fd0679548627c84fd1625547e27e8ad8aa3b13e427d8600aa3715840d2551983ae0b62a2dc4fb09fa516aa8bc05b0abe0692835c66120d5545627e8a0caa2715d428550b3806a06127aec4c70d753c5613c827d215d0b0e16181cd03963d72246c32b15e90b0e85981d11e290b06161848d058154460178f16aa1f01a4031842eaa1b00d478b550b80e654263ff877eaa0f1d4499155058be61c5220dc37f087a106aa81c5f108821072a80c6790e7a1c42167c4ab0e561cb42ba82cf037553fe314825aa11f53fc13e8267211d53fe84d827122d535ce2238441089235caa7ec5ad0bb153ee25f84f50cb24ad206dc0db24554df639b937ca76313dc9d843b7876e152c0228378a0d7131c08b92bf20d611ea785c4c31e1553e62a3854f0d6553de25b843d0a0153d607e80a9004d53ce25b8500a9e32a8495d8aa2a54f1b149534c6598ca4a1463954ef82720cbc0b553cd888217b4a7687110906122428093cd083153b64498895102620ec20c84810a0153ae2608087022a0502a74c4b708920492a73c6270f4941ae34281310d7205147a2c0450a960edc1bb4f1b9e52426483581c51e353ca67a281bf03963ca27a2cf45038243a2a72c85f1071538e27a84f70ed553862a885550e052ece2c18bb2a9bf16e418b5101864e067c880524584ba16149224fa5885e17fa7c2cf8529be445c1078fa4a9bf080c1028fb89f0b41c484482091f095376a6e90a7040a3f42a6ec20904063e3aa6dd13b1f5a083c83d54d9855a462607f825e980746246018fa9040e3e22601c20d180546267ea90ab040a44fa7c9cf930412083c83f4f939f62080c7c94fbda2e63ef410a9188a9af08348ec54d581c203b421754d3801a007408e54cd8016005c08e54c98972111c8b254c7a2b2080c86454bf8e9233faa17c0210026031a98cd319285e451c1048fdca85f082c10a8faaa633) (q (ReplayFast.packedGroup 6 0x447aa9ac2f505e245daa98c35508b612b2a93c4fb08b213d436580a2a6c313040879360aa434974a8fc5472aad5476248849f02815456248849f02854d3e24b934ea9cf04bc03554dda98606542ab8700a9b705f40bc82d6a93b127422e87ef05ad3a9e0488ea71c21517e1e283bf28b7152c3b55459911e2e6c17d4079822e4f8a03bc077000201e2351c6a309061aa2a2bc13127b1134625a84d0a8830ab4151862904bd50ce2279396a7a705e4a9a53cd897251029b8c4b926e14f0e2d985dc8573152415c53bd84d2539a43cc67d10f104ce09981649e2b0a0478a4acb89722b2a9b9d4590e1a515a1e7c351079d1d8e1a887629d8b13ec7624ebf86323afa17cc55505f14bde2b4925c859f019c16740db87b2036a81cc0432071487609c93c2830f05bc0c352138c56148c28e85ff0c5a1cca84ec2a128bd3dbe25e92f69e3f19e43894eef886610c41c8949c8fbf4b94224883910be188a20cc4590fbd0eb621e837f0831018603083ad07253b9615682a30c5219aa770c12d028e4a744794edd8796106a762c45b06aa131c34084ac9d871b149e64e9f86a60d5428f8517097a3a7a75fc7511d6b196c3814eaf9d5e3ad413d828521353ad68d091eb04fe42aa491c9231262173c4f64eafa37a433413b91ea9d4f147c28b859c9d4b023c2cf4ea1a866221a40ec4b10c7a1d1440e846a9247172c2e689228dbf223c94986de9d3f0ef41df80930b3938de78f8e3703a2073c84e4e918d021d3c7ae4e8188a237c273dc3530a52145c2608477256a045c33644d18c7a134273bc4c7280939ce36286c1136139ae04a8e109cc7532c8238265205939662c291009caf17f421a4e5383ba065a724d1ed23260bcc8ae4e4589de1c1a720c5f10bda257271bcf6f221e07048634e2b8cf60b7ca644e1388922122708c35306aa383626283c29c17522c9184e09a9ba536a702c17f180608447c94dfb89f6116c1aa8de58d1a37926f8c35306aa377604884c5077d372e4e8873f13b1233e39a852f0e921d1c3a088cf1bba372c4e889d91b8e22ca6e5c52f1b96281c6f888f09bef131c9924df1804a196c35a831906960cbc12f8ded854a077c9824ddf83be55926e5cdcb0d0e0ccc4744ddd940a377c4ea48cf8e8214bc3a488cf1bb937a6263845b06aa1a146f2c1310959233e3a087470e6a233c5028ddf94161a0447688c1025a4b2a467c01306ae116c01280211bbe13ec91486870d96096c199815309e213d409184f50d0e0ccc914873511d2235c46788e511a6225c340830704820424263903b0dfa1ada6efc74106a6004c0128a0729f6048c478928d118937764e889d9116613ec22d868106aa131c256812d11b5375e09c82d89ba30cc493b4dcb8632196c1a994fb002600949148dc704be04741534dc78cb6131c9874dc383be1ad26d6c9bb06b6272a6d1c2070426449c18b8fc09b3f034c1ec842e9b3353f42ec85af0e55365e258850089a34ef423542f988e60de217bc2f909a20bda5fac58f27a51b6e2e6861e8daf12e49b944d58156180a1bdc04b0aa20dea246c2051bb5094e5fa8e0d04762fd436d83251c1a38ecaa68d9f02f2128c25282d504a61234a8f84d51b321b5c7318e2b039655c40e68da31ce649942a3954a8daf547c110951d0dae017c0db856f1b2e080c10480eb1b95365e7488eaf039a38d236bc6d7040636b40e58e908daf13e427d8e351c820bc463d85ed18e513565fa84e30db60c94a8f8e0d1c7655346cf84a3094a0b5424684fb09aa124c7298e5d052e1ae47088d97032e154c3848dc70ea61b5a6cbc0490086370c6e88d9703a23a441048dd69b2f365c1048dac9ba337a41048eae9b87368c73981d11cc5367e072823b2a3e370c2858f430a22065c6cf4dc389f213f46ddc00b001a03725facbf51b7654c46e180e11c26038407684ff1c15370e6e8815b1b8637dc07484ff1bc937467028ebd01d213fc7554dbb9d4e3824070815b1bbd2fd65fa80c90db6128425184931b763774a8e8ded044a37ec7408e671cd6548c6f88e771c6e38ac1078dd11c8a1aeca8394f903b215bc2ed85df0b3e49942028401077d3916928860d1ce538de7408e630946129427e84930aa6074c72e81970d7639cc026869f0286288a6f8c6db1bda08943048e809bdb39ec75a821d0412080c1058e591be2390477281d32495377636d95311c9239aa6ddd51d1b7637b4a9085ed17ea1b6c25084a309f612942498c8904760d1c7358ea7041238dc6ee4ded8db62fd46f68ec51d7a3a04ab595230412080c6fb8c3b1c8937b627184fb09aa37b4382865b1bf31d046fc4ded8e8e13ec657c741195d255e4ab89590a5d36ee5fa86db1d8639ec75a95230412080c1058df11c823b9461dc0490aa608ec0cb4bf58db613e427d89191bda0d1c61d8bf517f618043a095389877032427c84a309f6124ca8e8dbb044a37ec7318e811cae1aec739869f187617cc6244e578ade076472e81b704ba38ac02f81cb1b4536ee73d821d1cb2395c72e81d91c8236ec12e4e5d8ade074c2a68197001606da72bcea11dde128c27e84931dba1aec34f8b009ca713e427d85751ca537b636d8ded1cd5394e0db8605001655a2724c4f909f608943008ec29bdb54746f682251d851b6e41e86da9bdb547476184f909f62fd42f68bfa9b6b077c0cb46db9b6a) (ReplayFast.packedGroup 6 0x3b82422c4b910fd02360989231011a211236fc4b90cf21d0c9be81250dbe224430a95fcad1b04ec16a568b8e8235aab44c747190d5a1e3a38d0cad0b2604a01c1310d0a536a2c9c5930b1a4b2231cc5410c72500ab41c7472bf1218632e84bf10c151c621d9470ab2f12c423544678962119aa74c3f32b2d50de25994368267053c09953e589764f92961c4bb258552ae01194aaa7f713d49fd51658e8253a22d4c4b922c90d461a885a8a7ff1a349ff4ec38e823b0ab00d60108155a0632c92baacfb12fcb3e567f852e18a433953c186fa12249e08434acfb1d4432c92d8acf719146a25679876e01141bc85550d710e2e2c6838b077959de3a08ad4aceb4b9455056738b0e1f7ab38c58d0d7559be36086e2acdb18c493a566b88be117412d56698e8e35b2b33c7411add59963a087471ae1598e6b7873b1ad959861c7842e99ef1d043a38cf6acbf1d045694d938e8e1d046c95639889258e2b2ec5cd0dc5596e25f92beacb329bc16f8a80aa97113caa5534b86b64d2ab2bc44119cd4ea69d486550a5e19949d4541588b6505230dc5830c35595684290cf041a3e62b29c5170a5219c2aa4c17d2a915946226964f87a210c2b26d3ed14dd592e32093ecaaa752240134cbdaaa6347c3208cbcac93117c22e825eabf31b0c2e695f8a5b713e496d564786de11dab22d2250b35590e253806aac83542c1ae484b8fee212ab1fc3d108964f82884c68d06621cc247ac5852b3d1a8e32092fd11ea1a8a7b1cf6321760704884563d8b061f7ab0ed61d111d4fce9f9846aac7702a407853c7a45a4f1ab1cc4411aa14b7e24f812f25bd58de188944e8b13162417186a6a88b12e432094452b9d58d61858918ac67161498d5631825604340a0562f8c625322b16c0110046046ab15d4a1258958a605180c6a75713dc228809325760d8c32983c10b224eac2cb5627a57a11f425e839cac4b0f44a445623870a1da2b10c4492c3f111c6a7561d97360bf2ad8d5b1244d586e2a8876aac3300bc29f818885f3013c17c5617835601aa973c67b25cd4f3e24b93cea667160c999558182265602b0ac80f2791584e0268192a7534ea490c8708ac23131408a95e085b705f40bc82daac1f53943105539ab9e21c49499538ac1b04c4514560b86fa0efab04d361004d581e6678bb115ee32cab02c63f27d9580e023811cac0315442ed487b889a21eaaffc51b0bb534d622484411a6935ee22484411af557f641686a0abbb0b8caee55ed8a3205dc29595ecab0304c409f934f2b01571e2e695c725c957ee29385daabf30c3437155f788a20d8c20555f5910e57ce41d92e4abe31d4c1a55425896a5092af7c087027d2bde25d8af6abdb19ac15455eb805e06225fecbfd081557a604595e7822604fa334c517004d0db6334836d08f957961e8844d081d062e29c818aab8f571c41a55e38952051aaf0c36910da525ca578052abbf041c5c455dd8b121a8aaedc43f0c4157661b184bd108e01fc1df4bd98b0a160c5ec5431897250c23b8c6210ee2107a7b5c4771ed64af2354c583097620b4354848925cd573e17195ceabaf16142c18bceabab340c1708bceaba715441b955d18712113ca2f55cf8b0a1a8aae6d1cd07ce3f42ae5c63f0c7a3162ae4c5110bfd211e1aa8846ab8f4a4c37253c586b20fba3c0c7810eed1aa641688030d524f141d143ed8b9e0fb2ae2c5470b35570e3f980590f413b96156854f1dc9570631e86e080fb01f401355518d865542adfc6632579035e227922280fb04d40d5807d01ae0e4403555bd81260f12addc487247556e628c852b0cd94fc628893f0ab6f4694141909e9113222494f55b58a2e14a43364e598aee06e247cc17911f224dc4b18e5912bd56ce28f85290d2254c2ad8c5190a42166aad7c5170a3e166aad6d4470b35395e28f83550a4a0d5c72b55ab8a3214842ce52ef896a4bbaad4c1dd2b19569e16c82d10d121fba9e8c05127a1134e24784d2ab4b53841b94cbba4fe32eaad1c5130a361672ad0c04d0331567e2e7862286030e44013417582e605d418054d9809a50f2a26d4d905493c7e33c944d1e3d567628c85270bb951362c2944cab3706cc0da80670aed51b628a946c976716145d9536b87624daa5c4c4b51711566619181a0ab2f15442d885d8ab2b29f416f8a8eab2728e41708a88ab23125c24c82d4aae3126424b82d729b655c236fc6c10dbd4db6198936cab1f144c291866aab1b155cab1558ba36a426c0e78f46ab13079c10b55878aaa012c3b5558584ca40f2ac1c68d0e611b7e36f937c8927124c2785581a9b623caabfc3cb087217cc38bd4ed0e2d55f61c683c4aaf710e42804c1781a6305aabcc54f0cd555de3658706aaeb13e41c48418aae306ac013556b83ce4512aa9c63d0c7e32e2aa8d551061a079caa9556986560492aa8c6c32aa1554e3f682fcaaa30c34a32554fa3be45541059208aa9b0ccc06c8168a8a31544a28554b8712367a9f6c67b27d94e2e221835b27161402a7ec5570cd951ae2a794fd28d61762aa4c1770545551e182954583ce0bf21b3c709097a0d9aa9dc86d028151c62f89478a40f19dca385057a40e415c23291f88e27216c42e92971012292438955398c7e172c3725535814a009a8c0d1810c7e18f466a518199b219046b4511fa23e451c8c082f32389447ea9a913f05de))) (q (ReplayFast.packedGroup 6 0x32ea41fd043107e56da843c285210d09be13796aaadd75bac134827f21115bae84a827322c15ba60ef92cca4430cc4346927724421cb2a00cf5d0a9239da312c4c728010bae17586252cad212e0168535073e11941af884b0b15543629f82132a1948ee40792972476122438856e78e8219e44b856e58d0a0b52b71c3152cb95b863a8931cadbf4a849b1804102455b76288856f0ce61ae2b6dd28728dd5b660cf90f0adaf0cac18687e5282d5b562f2844925ca160cb074ce9866604b49b28ce902d55afeb5f816aa8b30904a2c9284aa8b05341859544861b1b0c1869544ada71b0c18796d1829a0beab67c343069246bab66c5f3079653b4a8256cba4d213bc90e488980d206da422c67b10890c26361824106122222b64d693106515ae38286b50d6e15ac9974083825e020c91856c7a3da42c41039144ad8b197cb61c5470d695b0621c8501184e20ca147c28f1061599e3408730aadf1c8c30043db87b616fc27780b2a15f116c22e84e509ce55ba2f1c5410bc542462a58378a04b0f841cd835c9f270ec41b9464d880a4f0a2f1c4651022178c3264ce58a36167a143c7492ccd09b6672818884d709b47c996c1050a09ac81f426da04a09b48578275211109b6136828721214096812902904de40b2b60cf93207609cc8284f9385120a0c138917a9807300c7c9821504163e0ab2bc627049d58462a182890072062265ec031197a01ca3d9c0cf0f121ecaac0c539031125d61598974aab306fc0c4554782725a548c2c4ef02d92f7e2628847004e020c1df4a3b809e102a481ca3b12062ba2482c1072b2d240e096954717ce24144818bd517962eac361955917820c9c8c2965710fe56045ef8495095e0ccc06c8be902ca1cec33e84ed024a10dc2175185825a2eac5e58903120a55645e0832717ce2edc120961117d20ccca5b948529d6095c5f1866f0c8a4612b08c903120a55645e08bcb2c22223c5cd931eacaf04b45d58bcb12062414aac8bc1064e1b0c43f8a29095e2f6c21e958106662fa4a1fc73b287d5606096929d290a4cfc47995e6aab304b494e9558aa8f2ba45ea812d253a241448195471782556695294ef065e4e4c0a79581267d551e5d58bcb2c462fa419586c5029a5564b088319111e09745db8b9b2a8d588e1998686ac232f2c3a09284aab304b45d58bcb064e4a74aac55cb906656ae94b92a6aab32eac5e5825d03f20c2c0f3913706660d1c5f487412289039e09681471dc2039ca9cc14f02c94e4e197813926ca053cb5e95a7092e142c16a851d0fdd49e609780d502c9463604884c509e60d8c93684512c220efc087884701864e4a820d04104fa09c48b75041a09209948204cf399e64634817826d21254636141826b208133ce858905304e245f2675cf59073e475214cc2991f192ee601e87970fee061c2e7835c976b0f5c21a481b97722edc5dd881b1769040612b92af02020502673c0fd02a533863a4874717cd25e63a28978997b55640c34cb98972463265bc743062618fca9c49798c7e50c24bbc67b16322c1c58582df108925d619187732a521424127496f8a6e0e7c03b88f9aa120d72045c96f19da25d41998977092e04b40a3808b011e56ac47c497792de125c676812d0666059c26e94850d0e5af49a780131cf6048a4b8c4b90b064b9493c86a092df33b44ba8333025a059c27787330bca1d24276868712de25e44bb84b912e220e442f96bd098a4ccc67049718a024b942208ce1258233aa4b7ccf32d820ccc096816709de1ccc2f28ced12ea1d24045814b24de521434380c901b252b4479933f005225bc65c8cbd196e4d3422088871076365a4b7c4b9061e1b0cb6186330c7618f4ae5897112de339cb2b83270a0220cc3f1880f05fa0bec20f81f103de091c1c19622ad8712e418786c3269a221c41d813f268a1404083881d1af533ce199812d02ce13bc399852119e55b06096833302ce13bc39984e909ba49bca4284fd098254ec25681f50ae6211c679c527298933b6096874f0d024b2a674d2cb092e5af24bac12d0666059c4ba8ced0d0e33cc3a380d919d211046cb883525265a0c6024cf399e625e44bb96bf898e5af60a3814300ba0104a7a466982ee19a40cc56bb80865ae62a68198ad6f117c22c8122ad6b08ec0d9408b825a4a941978151029e05acad3817900c65ad4b5b8027011601049e782d50fde1474727408ba54a05440a7812d065e05acad3806302f25ad4b5b8027269e04fc16a808b0fde147428556b78a52004c3f78123269e0b52b5ac12d065e05ac952814f2b4e018c27484fd098215dca2b81b692eb25cc4ba9385825a4e12a9dc4c1022a54eab59c62904b1568615095a0ad63015cb57c02b00e55ab629b87f306ba1fdc3d152f189824bc2af0c4bd2bc15aaeb55909122f609dc8b656abad5642bc13291a4ad57098c135909ea90f0904a4356a9860a079c88b56a783ce0c141209116ad4b0c14120818121115a4e40792972d255a8e197834aa81b0cc4346874f097e5032b50c603002a06dab4fc4c70d6d409e8138275213d5a762bb93f6ad3719f416345bb8b763c62830d061238209f4868569981fa046ab4bc45908ba19cab4ac68d0e655a4e20f841d09124e9ab48c32d033e4412b47c02b0a660f9cafec39f06b9410e8219047050a409a979c1e31452167a43fd2f3029e) (q (ReplayFast.packedGroup 6 0x2fb43629285112220b461e9165185d30f625c931a97db2fb460d8e13183130ce096921e986313dc96d4c1d829a1b14183945897f7295c5fd828b025a246411d825d183a4b945148c32983b20dc4168c1f025a305449a8933051628a4619941b15ee312426397252552039c60492af22cd2fee5fd8a57123224d4499828b29de4d0c04680c9187e30cca0d85f129ee0dfca134c13888217b4b644c07865a55fa5fcc16509da4b02581c3c507820d944234a5586621a343a797650e5924be4978a549263045c23d492f960604b4bbf812d12322fe4625833302d6036461e8931125e52dca758c4301924d942778ced188e0a2c21e837f29ee20cc41a880f245a107c97e85e5180e1ccc089934e97f3246460e812d253a24c4497828b17f24d0c06c8c1302ca4a1426e84ed09de053c4478891112a4b04a3e8b9b105a20ec6188c47263e12dc57b8c070a020974af484372aa52fe660e812d17f20cac362828b187a541444a883b29ee5dfe5148c30aefb045cb94575b894e5c52413c82728dd5d3e096833902cd5a7619a9582a5e7125c39550df8b5a57244284e31a95e5172674c7672d390a2e39a828b19d24bccba784c72eb65a7c35a92fb0d0a19fc3a08c09182a4f64954814704ba3e3471882dd1d26437c0cf8bfaaeeb50742cf575baeea5d3c32b977f2efa147c292975aaeff0a2c3a08932aefb1d04bbe547d89fa5c8c22f947caefb5d3c67484c705162c149c0928caef70314848574f85165d3a979c9192eea0a2c979865b2e9d4bce145974f0e6a5dd418c870319d24c74b4f92fb2d8a1a0c97993ceaef3076c75c50dfa1da419413990de853318a414c577585165dd2bbbc12f028d0a7614e90e2aeeb1d1c3a08c4aae9b13d422c94fb0cb24b5c35a927106a6152c027962d09461a0c33f96990a5e4cbcba65773865a0ca45f65771a312097c156800f1b6933a61458ce88f631b343d8946caedb147434787ef05a951a618c96a299d31d0452b482b8c820b7ca34428b99d22464415828b2ed952ee0488a29010604fc09594ba85171d24b11922916022bcc57a8e771b8e18c45788241060e0424acb88210fa20a2c16e9768aedb33a448c9623141d33a63a38ce9123120ae48c882b0e8e33a6581892f12621cd46748a54905720ac48c96232ed95dbe1a18686aedb1d24580482b8e6a1a0441592712d3e2942415c659123220ac57f576ba2c25acc38255fd806257f2bb4c23b04b95d9e19882d8aecb1a0426185930d755d8eadb8f24aebb0abc0cf82dd04825d7486f516784820b748b35761820e30a2bafc451081d503e3409667281e1cb2baec4fb1c02566c2738c2aa1af067c19390d705e643c2badc529119d5d661fd93f8973b2e74160468b836a38043459246aeaf05ac0b484ab09de51cabaac1b51dd206cc28f800b24715d4e010802502a65052ba8d4c321c61c0aba7c7490e823122ba6c1b10e01595e1349656a6d7087402d924f01961e243d447b387fa4daa1fac04b07e907de04e8225082e1ecc0fb574b89824ad2ba4c7f10b155d1e1cf80310b9e5ab2408c03b102125d607a8974ae8b01642af81c9034d0bae15982eaa5c30764970574389f61d5aba0c4610c91394e0218e52a90352042c5573f853a517290fc08f243d5cf631894a0a7fb18c425f92bc92371d2c48d41878a8a0d7c9fe8186ae773d0c35a521385aa484c3f75739a43a13bc9db5737a6fe12b2b9ac685098e4c843ec86b6ae671a3416c57318d024c3c36592830e96193c35d87070b5a2fd2b64d6c91b2d205e33c972e8f871f0c40b5465862a5192b97d4f70be620cc4079297274f4e9c1d65207a792481c247572d86565512b95c4bf0cc25012af0c1192bc15ca6330965aae2b1664b8a52eda5da4af2b93c4f509e15c96263887e877704fc9a783bb1eb95c8e2638ee0ae4304b49c08142ae3f0cacb8ec88f17365512b8dc4c70122023c47986bb0d6e117c2a494470b3d5c66261859ead9b10e4b6655f7868e4512aecd71709da1374228926d2bee463407e969901865764976571789da13742288365018a102a38cc32b0be61b1438c40df87a248941c4840b01be0efab8ac4c307895c4e2118600ab43155cad0571182fa05e416855fd8a6e57f2b87c509034d141e19187ad249e141c41843af89421254254849b288e078c1d7859ea29744f487b821d203141a68a5906903923d8a8a5c17f039e3d8a79bd14b073e3cda77dc0311df55c362a385d8ae1713cc1b18408ae1347bc8a2821f21fd0bae13482eaa5df19049775707812a48c2b82c12b021a4aa2b34c7492cd15bf676289d8acf73324b3d8d4a9bcb5bf46f2570388ba1fbab80c5a103c604fab7fd6fd165537966f28b2cadfb5bf45c1864516f95bf631f864116fd379631e8b289aef13ec6f24bd997b2240c2c38d76abff1444aff558fab1e4e3a8c0d1811ada359c3228cd6abd7150caf556fb85ea086c15e8c5eadf304c40968336a5bf04ac96f56f78b762fbc39552538b3e16743429252814f5bdc05391d70c0e4762b7bd1db23c618548f456f581c205922b5c4bf09ea15aa9a1c0d929dd2e2631e934d26862e22b79d1a7216206fc87f5381825a051c77080e527015bc60a88164addf003c12f56ed865e097a8f2d6ed0d3e1a648f256eda3e21a6c8f355b78396071483350438ad216b44674cbb8d96) (ReplayFast.packedGroup 6 0x147c470832f116a1304a2b93d305a130fe130890113e60b7c1208c3f13ea56d431f916c987f24044f988e12c4627dc39f947e983b009429482610fde307261ec109103930bea658e6304ce09c484f4c1d92020984230965313e6190400980250a2e048c084903f208e09940cd902c9267147c00d8e4e83c30784b5d4901916a240460e8013004a24cc470494d86620d2a480c90111c1249633e8329116a45940968a2913b5240644c89f5134a05344928c1f1312240419283330f8e0c344fb8b9b0cfa223c39d94169203262449289f50a4a147c28b801b0476176c4a681bb12021734193819f2205307e28f801b0d0a04e41978e4f05b122663a89469113130761a984bf183a198423d8117116930163428c04983b12fc60e89890d0a30144704c1d934a25b41a994fb13ea22d460489f719da2382604c73b28fd301627e81392a612ffe27384e309592fee7c38fa7040e3f1a5fbc4dd1c892fc66b285f119112e665cc966297db13d495a4ba99f921a7c7f74b998e8a35c25c9c6850d1a1d5a4aec04d0536064a4acc27f2bd501de1d08076902314d41cf881092a748c4262933a92a3155cb3f494b809a065a162c24105ba0b121c0c37f0702507a4a4c73726fa18f49d24939822e2e4a44cc319121d1f1e49c88990f8e0ccc1928a5d14d229643a08c1c92730d0c49c87c714ce22643e38333064a1d1c52e8a690d864f5c447879117364a4c0a6830f2da64d3417e86e3047e18c4153810702be0834520493984760cbc48788990f8e0ccc1928a6514561d2425c82e114ba29a43628f1e921f1d4432d8ebf2d8a1ad43d8823b2ee2242e989930491331f1c1978a5a8f8f0cbc1998325121622643e3890f18be31ac63486c50cf212d449c490f8f8e22640968a2912160ccc19284b1121e252c4a48c7728c2365c41b882d15ee253e11d8ba092970c94199812d145222643e3890b0962243c65687491b2e20dc4168af704762eba4a4c67d0d8a253a487cc9318de324433e86c512711f1e0968a29065e0ccc19287c712b624ec49f8949103319f436291648f8f04b49548819113228a4485832f06660c94b928529127a25044ae894b231219f436284b3024a1cec3e389589033242c230812d121e206426392a9028e021c9c0882b804a048a40cc90b065e0ccc40c8c5f18f631dc627864105be04249e6481992160cbc1998325105631ac6348c4d0d8a4bf440c9297273120ae4858333064a20ac656867d0d8a12c444c894f8e820492415c90b10560ccc62e86c50cf612d4192873f11320492415c82b1215243e485832f0666256c49d893f126e253c4a984b5121d253e011801112161184499c12d02464aa2487c73f250a2e64b25490b825a4a741978333064a226448584b7121e319c6548c750cfa1b1449984c7194a24e639f81249267243c4a7895118ea0cbc6338899025a4f640a1887f01ce2ea4957916718b1243e44c812d253a0cbc199832509fa13049ec8143028e045c957890f10b224ec49f88f7126e03bc8b3490f86a624f44a0895d2b6624e4a7d8c1d0e762562485ca291292252c42c8c8e845305c42b08228913322640968a29089211046464899886e04b419980d902ca13b40a7842f086212541aa838f1dc2149c2fe42c982ee05f4849817721620bcc48742c7a11e411211bc2371216290211bc90b058e226411b890b04ba0abcbaa82c9033e439a164c19f05c2294c16487510e9e24bc52b85ef0d8219f419691652d22292c30080d9258213b40b442c98516441c163c327148d08de12e819f12160a2c1928333148e0b1c17082dd14ae290c529867d0d8a4a14447889111262e6c3eb87bf12660b240938bed17e217bc11b80c902ca137427796d3260624ba5f8c3032da12fb6145833314ae4a144478b9b064a1d44b69892e92670a2c12e890b0666291c52b928511261efc0cf82af068e0ccc52b832505160d0c2f7823105e643fc70091ee8f8f1d4432d8ebf06321ad4b628dec858f0ccc4858a57064a09740cf890b05160abc27e867d250a224444a87d710764bfc16082c7024e4a740fc893314a62fb43e38ee91c02059427484ed2b3610d42618a4f0a0210f45254bed833e4234869834505e64392499c25d033e0c94145928511221f5c97f891f905a58ca44cc89912172fb436a812d253a07e412e828b121628a42d09245123e2fdc5f884490cf60b8465c491f84ba0a2c157819f126643a448f82e1183524ce0bc97551dd23804199875322b2483c1129020923f067c1459101068e444248ec2e105ba3012485cbed0daa04b494e84fd098e242c288851d0a3e1484341887f2e46216422f8673288e1ae2485c12d098e28a4954890b187e167a485c12d055e131c0a38dc117da09745fd812d145233b426389332ee6247443f85251216247c2fe85ef033e161c887491d8cfa2472499c933126a21fa5fdc12d145233b495484c7055e4abc5fd8933126a307ca0d8c0901ce459a5fdc12d145219f4bb986c117f6459448f4bfb825a28a433e9381123b1b048b2891c97db04b494e825d05160abc27e892f2c462fecbb98bed0ea2131c9548a29028e370461792af187a30fc2cf8c430b0e306460e8bfe9887463c8dd82b3222130fe28b8519270130f628f85210d065c6a617c4c70ea20c64a8396e10d065dd25f6c25d14524914bb9867d0516))))) (q (q (q (ReplayFast.packedGroup 6 0x22544f5883b1d0253dc4f048278a4a14a4296851f0a2e233c00d8567140a0c3c0a688b51056225c49189eb08ff51bc413888708fe20eca5a48978036159c45e482b8036159c45a8a0513f212c42208501106a4a4cafc892c8acf22d438c89f1097211042808833252e27cc2b3882b118a588c44b482b916a27c42b38441118212e42808835252657e444d4567916a27c425c84410a0220cc94b89f3106a4a4c00d88dd0ace282c415934d1246270a2b3c8dd116a1c644f8801b12da12e42208501106a4a4c9168833101e1494294851f0a2e159c096833326ca05ac26e80c91cf624a44f6947112ad25b625c84410a0220d4949922d1066203c29285290a3e145c4918e811252278c476837f025a0ccc4ab816b0be24f52494c6c32bf22e2c49448dd8e32006c46e823b1d4d237646e88b50e3227c425c84410a0220cc94b89f308a613dc453896d13c9229e27d88a692db22d44f884b9088214042c1883910be390431048dd8e3222d44f884b908821404419929713e6006c292851f1be256bc46e8583240a1d342fd8e41240523766f8896d2c4623724f9c6c5275927c629285290a5a147c28b88ce914f588c45349ef8cf2277625c86c50e7e55a24c2c98513b70ccc9b24985a54a26124e1ca010c7a282a4d2c63d0fc1262626294571d4d261e20880ed0811209e36183cb104d261609695b2927b433c7fa820522b9248e2798e7a920f13049e5486588b60d542608d768e331c6400d88b5120e248c21e8864924727444ec86790d8a372c25c81250656251a483c01b13a212e438c88ff116a1d2422088db0a0220dc41696331306237e292851f0bfe5ce2432c9b91d4e22ca38cc865116a006c22089d10e92237c38c89d490cb006c4e884b910c9237e4e884b90a0220d4949968312311c6645a801b11661c6404788df092e52b49234719888227443a487190972023c1a983572e861d5c3ac86cb11be130426289cb1372365c1bf8835106e20e43c8880310be0e8c6d684f7282a052c9f181072c6a057c05a93e891bf4f2c46d48a78d965d4a432c8b5003611044e8874913b21b142f694492a0120c619a95468fc31b8494993368e3315f42c18e6b13710b1619a92690272461211cc4b12715006e162801b118a0b1411c88970d7b1d3c292851f066617fcb334605985e532c1348273204d08e616288b280370b14459801b058a227a00dc70d058a22d4292851f0be6181435e801b0192307c2f9832b0a52009412f88a70cfa1c6444987bf0fc2149401081fd047220c4890401b8a4a00840fe8529004a147c00d94ef04be229c0dd87e122424374418c2b322611f860f3889a8d7b0b1444b45819c0a300a242d105056646aa1ddd6ab0776421cb7543bbad5609ecb75434d8e9e599a162c34d077621f441985290a5a145c292851f119e22d416292e5090a02447409345134a159e46f88ed099f0c3ca374485924627921a6c3bb10fa20cc294852d0a2e149428f88cf116a0b1426392e51d860d341e584850262301451488dc890b26147408986869b4a1444988130882365c2f6850125ca53b42428481099e0f2c1e6841f0d260d342b3858101223a049a289a516e116061a989dd29f6278a2b3d47f250a223c5cd83290d8a05d444887d7112619f49a6830f2bf25b4c37182fd0492171c32488650d7a1eb428787e110625a6c2b3858105d90eee294852d0a2e149428f88cf07764a5c2639285254e24f460288c6877714a429685170a4a147c46788b5058a0eec740892313ca53dc41a9293120e1d4450595f91269241e263851f120e515cb9a490793ca14a4012851f0a2e006c12f899711e230cc0dc89070b3e161c62149238a3e145c748823b0b3d0eee294852d0a2e149428f88cf116a0b14263845b004a0d544d283bb10561d3c73b8d7724e653fc28b85250bb200840fe832112463922415c44113de282c4c4814d061e309ca37847f1d410eee45a82c5134a11041dd874f13de28044c48457029a309a1ddc5170a4a22d416289a50bb214a4296851f119e0094010882b03fa248c776915d241237a4229825f012248c41dd919325f60bcc14f91ec9057004c29485170ce620ac97d92a8934b0d4c00985250a3e145ca7d87510bba3afc41593e3269e04fc9698f5c858b0d4c29285290a5a147c28b89a513aa53ec4e584570962270c4dc8df101223a0421b8e11137616641e588cf11fe3b0c6cb96fd13b220cc41b812702624bd43658dc70e961f4c407920713060c944b484890589270e1a989a513aa53ec29285290a5a147c28b89c3252e233c46d84c7180a04b44c192852df9270e21e89cb0a4a14a4296851f0a2e20cc4678d96934b270c4dd8e81137212dc21e89a49387053418789c30d861494294852d0a3e145c23f8c2710fa233ca3749c38872269636184c711b6301409689832dfa0ca4a1f49898d8a1b0c505496d9be22792499c12d1d89249636285ed0e29240619a92f491c3198449848b59386238449289f5120227cc3a2892513ea24044f98933131219ec60e896d134a22d4096893913e212d431e8b89269a041c4438883028620ec40f882d098a365c23386a10732276a492c8e12c4627dc4d286c5126624944c44933916a04c4470832f02d624cc07293cf05b124c62608930983b2694294802504c21fbc60e89f10a52145c61f89890a4a) (q (ReplayFast.packedGroup 6 0x39b401e824d0f3616f40ad87fd1cca001c73e80f701f3055c70c40f780820a7cb5b40079cca0c940ce8455093a127c0ab8e1907660b5c72f82b32cae189c9de80f7000e03e40d385610aca0d842b18e7908c620143f582fd0d863d9c73f83450edd0d861b083df0c96192436186950d3a134a1d9c45d08be0a443f7424d8342092c736803d0f3a1df40df87b284971e7c3f8879d0efa06fc1258dcf006a1e941268e65041e0ecc3d9c7a71b410ece22e8459076e39c42af83b31cde14241ca858b0c321854349869b1cfe39d473e86ef2af11426272845909ae14221d9ce6509ce116426b83b306ea308c1fd8e7d1cea1c243b2c6dd125d09363ce877d0496373c3d2800108b209343d98da1076e0ecc9c88e7106f20fec28885131cea184c73f86070eca39e23d9c035037e1e9e02c806e849b092c6e78035037e09343d2c045009e368470c82e580b239aa126ce6f0f3e1fc43ce877d09ca116426b824d1ce2157c17283950a132ff41ba42e58b16186430a860f0d3639fc73a8e791cfa1bcc2a787c4849b11641db90911b420e54127424b8f3e1fc43ce877d037e1164025824d1cde092c73883b7212236841ca802f049f016403a424d809611643d983fd1ce2561c1ba855f1cfa0e5434d858a849711641bd86151ce906860d09559005e00d46d080eb1b9d06860df84590a8a14fc2a185391cda39d473e8e7106f6373c859820f1cca1bec2ef8c4b2b1e0fec73c86ab1cde184473f400180021e9c3ee849d093e067416c81a31cd20adc0df82e48003127424f819d05b2068c73482b7037e11640d087730f2a00049b481a71ce2140caac803d005e39b41db8da0800306fc22c800100b25564ac08da10a8a39c41db8e6c83470984132966b1cbd068673482b7037e06840d19529044e36840728dfc8343092c7328e69056e127424f819d05b206fc27484e709ca135c284824d1cbe093c3d2800703420cac76183490e5a255c5a04ec389d2127c0b38b32849b127424f819d05b25922125ce69056e127424f819d05b206fc22e845f04ee097c72f82ef04960934003970e9d4f0acc4af4e819ce638f41058e289ce708441018e74892712442494e6b838200bc13e955d2ab1398e4ba87749caf105c727d5250f521e240674e4987ce3b1a722c54f2d2d390628885130bf9384e1f28ec897331a4c39f8b98812b131404a92949c23129c394842c907f20fc7f191fb07ca47fa702c4f90936109c278483f907e48241f18ff4907f0f841f38fea877720fc7028f15205209fc828426f84de5bacb55426f84de0eea702c83f1e2a09dc13d902c867f00bcaad8184821716ac10f810a83e71a14340833e8217546c08581f29be33f5c856821323d1372e3ab87550d561c224a3c0ff0239231e2fc92828e6f12e4a2487368bc7178c4a3489f873e3d922f1c8c7003603643e3816b025a227a1afc39f06bd0b9e17382af04bd00ee01d85e2984f00c4b56496f806225ba5dcc54517711b7e36086de92e31d244b84445888a309a6d6c7492889368e015954093e71cf44f94d6586665d5a0c3c03d030d324e098973299231a34b7b4c8f8a7a4092323c2730c8d32363a292a298b31a04a00484585be21124fcc45f13f127de2a289f692b3072c4ac4c4b8b5a4ada623c06d1df51cde39b93a0987f395c00d486189e62182617c4f727510646b88819086cf13d41b34c27896a4d2a60fc4b527e530761088da28b1313049fd44bb89761622601c7492c7927e624f949c93ef00f41b049f58c4253946cb4767a87206ec033876693db04b4a75933e93d7131c3ac49e593ca519ca8649e5806a0f9406049e38526040c93049c3a4ce48d24d0c1811e22267684c81c920c9262607080e500a52616279964692db1d3c2ce495789fa13c424f816692ab13dc190494182f6003401080ab2471237672688dc92672a1454a947f158124a629f951091bf127c27848dd82d205440fc48cf9fd6482410990c2916b04e4ad348ab96ba2d6431e8b5a8f9714549a846bd898e4f2a348cb3b163a17ee25892908a5b048c013812f10b1106e3e5824c8037233c27e852d0d26006c294851f0d7a22ac09685fb083626742629531116a262434848b5803622ac296869309fa17ec20d899d098a261426e812d116a588c4d88e7b1352110499886d68bf714b400d867b0cf225fc46f89b48837006c45589410bf614b445a843d025a12e434985012e5e20cc41a89b5101e48b494983332c464d940b589b109ba032473d841b135213345c548ab803622aa413d5b5023611f238cc3530026009408d95b508f51af600d899a8bf7006c4cd852d0e7e1d1400d89b12c4626d2296c719119e14b400d89b50d7a266a296c7190a5a233c46e88b5003627c4386843906a6004c29280250a3e266c49488c51ce653ec44c87511352259409185fb104d24a62f9894091bb006c4d048cf8036235a462c3cb29da48ec388883309061402460c4c3078514b62968718917b19f441548978bda19f4388452d803614b4455482b8bda4e9a296c01b098e14b460288d68a5b006c74085250a5214b428f851712fe233c45a801b133a20ac4da893311ad20ae33e972f1281209e084905e8e33006c4d645678e765a4a00dc01b0ace22f4294852d0a2e006c2b385250a3e233c38c882711d2588c50386c5116a2554953832b2d9a) (ReplayFast.packedGroup 6 0x1c7c8f8476f833e43922b1c56321ed1d9647981408eb710841c9466d89823daa0c3cf41234a497c33694fd0a92153c8cd9095233e46841cf81cf183a061a379c4ef26c91a7636884c70d2b04c493b87fb0285192e47588ed170628945fa8f5c8c93087411290fa8c8f58042ef45e78e3e059a2dec22b043e403c6d791168acb1b4436984e709f604c426393212eca2fd4a2397348ac7073c833450588be5c0a269c11f27e9118e70a81c11c2d06860d08e491da1116e2a58f9288ab3b9437782ac87670ecc76c43df9c463b9c2328ec887673b9c34d8e9c86c31b7476f42e78b5a153c37785da806700d40198e148497116424d84912c36574c02283c483430f8c7094121828e05ba03ac49f0922051a02fc147024100060008e290342427470c805f053a5634125405f80be36840008e290342427470c802d037a074c0ef8e471cc239c402c855f05ce39b41cf80750eea0c8c0d382af0566063c72f42e780b20004714909d1c3200b422c85d326020e54130829700ea398c72f41a180be000471484e708b2126c26b84911cfa0b9c0d081bd03a6077c7238e611ce214d434d836127a2174c2ac83c50f1e0fec1fe8e651cea1c246e782150ec90d86738855f1b4201647368031073e52020d0c0011c52013473e8da1093612742488921032e39b4730854d1ce21ae41e1869b03a20682173ce6100be368470c802d000238a422c849f0922051417381bd03a6077c7238e7100b2157c29a869b109639b42e9839529010b9e02f8da1000238a422c89211cda119451c81c503a2391c72e8e7080bf39840008e2903ba139c24e84d70922017cad08e7d1ca63a4c4ae85110aa639c435c8e650e1239d434d86dd17ce071c7788e468497373c0ae8e6480bf386473080011c52010c0ee8459093a12447298e931242155c7388e6d1cfa1ae4232869b17c6071c02f8e46830b0c2c497416f88b2117c08e40398ad200e2000c0011cc103de2a583be80bf116c22f817900be009c27484e501d6039405940e39732598a050c39f184d00e622e845b0a8e501a000c0f70002391c0bc845d08b6028473c85752a5a368401781cb007216b429785310a8e153c0c48e710fb639f201cc0011c8e028473c952d1b42072c01780391cca03dc73981850f361f7407181d91eb6557a071c0390002391c0508e792a5a368401781cb1cca39cc07b818506c21e6c2de87dd1cea05bc22e845f1ce2038c736824b1cfa1a6c36e864705ce397a1b0ce6502b6373a125c4590922561c02583fd252a308a071c0011c8e028473c952d1b4200bc07b81cb0072399473981850f3a1ff473a839f2d1e323c6e78e6f01c637f402b8cbc849316b42ff416f8002391c0508e792a5a36840e58575007239942ff85ad1ce65da448c40a1893613942f2824b01420d8422a8da103960ecc22a8da1039602841b083df0bca000472384e7093a1ccc1a3816f1ce2557c9db8ad90be22b920b7c4551b42072c01780a101ee05bc29c958104921e5222ac0a106c20f7c2f280011c8e139c24e8ef11b8215bc73881cd07661ccc9db834715c10f7e2f280011c8e139c24e84911cfe1cac1ef8ef10ade39c435d81cd0d3e2fa21efc5e509ce12743958da103960ece5f085f1175d0d860008e4703b239c41b0860d1cfd0d860008e4703b239c40de80f703ae368401795810f2a14e405085e502de13a427384e5093a127c26b8491028e09241a3873312ae289a124c55d0bca139c22e845f093a2fc439983611902251458685e70a1e0cd4630825f049231b21b0c5e5093a139c399845d08be17a42f889c116ae143c19a8d0704be34ac124c2491cbd02862f284e50936092c050824d8bde17b464040a1814239a41a387411cfd02862f284e9093e0c940b380a1065609342f68b12849b139424d824b886a03a421640a18bde2c2a01cc0390142011c22c845f023a03e624f849101d6051a050c03909d2127ca8a80eb1b42072c05096f514310286274849f0686059c03bc23b141900e607b8dcf006a02846d081cb007239c4ac0879d0efa39c46d08da31bfa01dc0748e6e807302846d081cb1b9e00d401c80f70002391c7a18dfd00ae02646d1816f0eea1ddc3cb81892bd6141473e875b05260a7c72f80f51c3102860008e4700be075c05080011c8e00e40eb805f02f213a4272845b08be03e414f8041004e092c7a180b2849739f424e84911ce21ae40d1c69b120503e607c8dce83430e7c5ed4039834654540008e470072368402f80f703ae28b4050c1cd0db239c201cc1a301ee0004723849f092201b40e58145145a00e40ec8e7d093a124473886b90d3629e201cc0f70922068c24f806d028a38640e580390002391c0038e752c321e743be81a11b9e0284aa08dfc814301b40bc845b08be126c24880630142009c0258e6d1e8639c41e1839f14e1068607b80071cea02d410981a08347116408f849f0922117c0918041028d06860038e751b9e139426b828b1cfe1bccb4b85551cda10441f38c0081ef1174130827d04ca38643fd8e5e807b011cb5b40078df63912000c19d000209844fc81a2800306fc22c81a10f3a1df400085450a7e14e47368e751ce20dec1db8dcf1b4200d43d340018002373c0d0824b1cda00f43ce877d037e03ac6d0805901da01cc1cd8e6e800306fc00081a10f2a0c8c3b9879d0496))) (q (ReplayFast.packedGroup 6 0x1b2c26d81bb01ee11843368f6b0bce4b2408d863129fa15242a78041008e16040f28187148a247412e40f780ca1a4419986b3024e0c3c1a4874f0e3a076c08f823b09de05a40b384a90932039407480d900364cfc96480f7014e154c2a8898881ef03dc2d04695846e2912348c7a500c918ee8e5863b22f919b6012801306a6209a2c9c2dd0482164a32ec00b276518ee17a91448b270c9c0cf8b9c87030d0cb7941f1a8ce03020edc1270d6601940f884ef13b61b4436586bf0e8e17ec1c085930d1a0cc409886952ece0b5426284c10ff619bc5b28b7d027e076c4a245938d7e1d1c2fd82590b2621145be82410e8e0c3c31d864b96ce4b9441a92932d062c0231dc8e7231a2dbc19085df0b9645da2c9c747061e234459e8691097232342b28887166e20ec8c68487a5ca2cd21c0c1270e8e1acc03281f109de276c36586bf0e9e39dc74884c70c621a549a6887d110e1f8c41d92e507024bac19287b287032344469859316690bee8508267212507c609386b300ca0e0424387350e9e07c427789db0d960bec34a8633931e2c722b2c4471d4251ba17dcb2b098a13045918de50ac907c63a7871b0e3a1cd427789db061e053436886cb0d7e07c4098869505aa131411f82fb0fd620ec9728b2283e32c7439a84eb0d7e136c59594b1097207c49728501164610dc22093e1164d07c659588cb061e20d49169293171651bc5948b25231a07c44bb448787021bcc0324381824e1acc03284ef13b60c3c36986cb0e3e1d1c583832115e23c64ab541f1965612e446488cd0e8e0c3c0a68f6116461f8497284490c6218ec3198de5106620d441b84c1256a19b43f187912526200c1ac810705fa057ca3783a3013607c42438381100d1596afa934c80cb049c35986d10d960c7432587270aca019415782590e3e0c3c1209171064e13bc9b28b0c80cb01942b2871f0c961a7427793651665159639380650c96049c3b996850aca2cccb4285651306131c34086d10da61b2c35f84e709b613ec09696870bf6342432e93110a5d1dce09386b3061e0abc365831d0e4e090436882590fa9159627d8de90ac9158e2b18f248e4f019432584c70d960c7409386b3061e1b4c27784e709f62c84096921d26ca49e494e8c3302ca32cc38f872703fa2ec472c8c512e12067c27f89f88c97192c27787728faf06b416c464b8d6629bc36882af04b21b2c18e81270c961c7c120830f0f9b45c41938a5e8c971b441578259024e1acc18786cb063a1f5c537406580ca29bc3e680650da213bc32582588f9b0194365831d024e1acc18784ef0ee609048b082df15511e6e0848aa68ee7286490e8a808e4b00349cf40659472136c36586d10cda04540878107098239ec3b9831d024e1acc0328b5b0c7e0c3c646884511062ccc3e6945715c20b8c146c28d03022462032c30f0da613bc27584e709b613ec096921d26ca059438f87270e4a20543cd8daf00ca2f844e7935897c31d14422970918c128e63b986cb063a049c359830f0da213bc35f91810cde2f8490e936504b21c7c8bd91f10e8a28e25f0cb5b187a2d623b9c6cb19ae2f848c0866f0d960c7409386b3061e13bc59093650e8a1dca5f0c96712d21b4436584ef09b619b4087811516422e66096927926b128e666b82411a1527e607490f48cbb12fc32e46b393f228e465f8b1f19da29b232ecb990cba1aca51cc1270626049c3a389f90d7e28e45f088d711aa285c73b8e910c62164c3708be3abea2d125f0c9f90e9e1e9636587a494731b2c27784e709f60c745a18a91243a49e4619812d26ca131c67c8bc51cb21c7c87f819f18d927e609384ef0d7e27e46978cbf0c7e1d0c18986e1110620b45a184b92c0a487467c49f989de27e451c89db163d28e653689f9824e1d1c4fc8a9b062613bc35f863f09721b844418a17105a4874b028a7e93f31d1c36886cb09de136c4ed8a39110e27e440f833124ee1fec3368b4d25fa2d2a51cc74706261afc370863f169927e6441882d169a12e4b028b30928b18fc3a3858325ca46e482c883504f2508a0edc1db0b4120161a1834c8fcf251488446958da20cc434a47d784821f563a3917c8f4b0ccc3d946f38d961eca325d21d1431179e27784db02ce521424c949e8b7b090416f9162824f13bc093864b13b6049c325812d09de179c3d286cb1a620c1c18e81270c9604b440286d10da61afc27384fb2d3a0964686824122f21bcc19287250292321c2de87e721c21f5c3cd82c1098e0b7c6b646f38c961bcc093464b824e1e9436886cb16ba1f5438f83310e4a096459f86cb169e090458c86d10da627e45c1864b098e5d7457549f985be28e23eac7a50d962d3c1838b5d024e2014368834d17061f5412c8b3f04820b7c4fc8a389733152c2a492b494731d248b749f98da209641a491608fab1b2c1a68b830da2136c346813105aa1fec3368b7f021236b49f18aea824f20143d286cb09de2a745558a2506660d3456889f9151a2e643ea8167024e28e45c64b998d962a7435f8b9b14724baa572c01d002e17e406e4a39864e299a4fcc6cb09de48745124993a806264a402c6cb0e4e201438e87b2928b324c910927701fe212ea96813e900b1c9c36584ef15564d945ae47db81b235923d2c6cb09de1e94596936514f51ece190834a8f4b1b2c66c833316591e6e2bb87668ee7) (q (ReplayFast.packedGroup 6 0x3d0c06081571c2a388410281f1031714e40e78f16818300cc04d8d9d1b3636cc10280c10f0607fc0c5826105060a246d580071b7910fe07286b309ae038407484e5081e4904000855101ca1c742d6843f0a120f142b482490bfa036450c803902fa15a411d859d12da312ca83872d06860dac1458cf3121910fe920800107ba004401c843f00b2055c019809b1c3e38542318e21040a0e8406087812d5d02ae1da84ad01d20384072866d0022013c055845927a20394074877100021c9c1258f4300721c7638e81571b3638940858e168e4f03a4393477181d24904393c1571c460f9470f40ab895a03841da80e901ca19b4027800d08b24f4405589190e3a07e410280008e3b055c70a46b382ae366a336c45928be142221fc1571c2d02ae22c93d101d213a4272823b01564904b0d85510002002c0068851085a03740b392a506860dac11b8c0c86d708141048e32815708ec07480e501c211649e88bff087e0dac22c93d1015613fc77582131c8502ae22c93d109d2139426b83470692255c2c084d5015636bc216851301ba002c3b5436b8476116407480e509ca11042248c35185a10b4ae883c50ad20dac027859d2552293221fcdb11c723b44109825d03963a5a1dac0e101ca03a425684e509ae0efc20583b5087e3b1c6d8866d04761acc767839f0e3a06847688bd9185a17343098d790ea23b5a38ed24100021c6c2858e5103921bcc12e8ed5040a21442a98e388e371444aab46f38392087c19e46b381d203946d880e109ca135c20583bf0d6606842a3871b10a23b52359c0e91e86394411d80e50e3919b607280e9095a10fc6d88ec7076a038427284d708160efc3368d4f073e3b3c07280e91b623d0c72880591d8e00dc07084e509ae102c1df86f31daa1c6c768871d037a077c3598e388e3b36c40a38e97038a28da38dcf431ca24904000810b1c72547c38f410b81360704102810a8de701642b4871f1c72070435992b11da11aceaae950c8cdb039407484ad087e3b1c1da80e109ca135c20583bf17fe06841f380e501d236c422e84590cda0e7c1ad87df1d9e1cd4b458547138e410c395466d96a603a406c8c7d1aa217c486f8ed4887f12b407080e909ca135c20580e5077e588425683b501c203a427284d7081603941df843f09fe3b341a4815b1d5110fe07283e3087e19b427f8dbe8cdb0d240ad8daa887f0e6c6b980d916c10ed607080e909ca135c20580e5077e378c6ca8de10736587c11d83b51bd60f8461686150c2e17346f38df51af21d442d043b59bc613942ef8d7309fe10b46fa88510e9a390219fc4f7081d0cf601595c282c703a4070816283e712fc1bc4163867a08f4072833d03e63d0c2b481df02c619b41244163837a152c0b1849109ae127c22c84e5028e103c1b9876b0b32002c006833f01b2286219fc84d08ba117c30080dd066a097c35f8df51dd6390c109833e82c719b430084fb0ad248f41ac857d0bca03240b1859918fa320425b843f06fe20041d141638a96166c1da8163161919b606c8b0c8acb12fc256433d83e6152c2b4833d0476167219ec0e1067910a6279935a867b15a40f9854b0f8e0d0c2f1823b0b3e248426a84c3067a16b462585fd24524c3c93d865b2d6624fc47b893712125a9449d433d92421aca0f9c5690aca10a421580e529aa036438e81f3068608ec26a833d0d221c7c2cf8547081a160438d433d868615a4368925d0d6507ce2b2842b0852535406c871d03e61afc19e840d0d3a312a19ecc7f256220fa0f9c5650856039421494d501b21c7434881f30ad21c7c625866c83e7159419e85f70ad2178c0f9894324f507ce2b280d903e61c74379471f8a9a077c2cf433d8aca036419e466d881a5a243368c8b17e61124467471d868e1c8c19e471b851620fc5f946f3ad3e2862368c54d03be167235fc74919091ace2c08aee8d3b13dc205466d87ba20fc2d6970c8acb15942b485ff0a260924ab785e50cda08f407081df081a20fc64a8bf30882233a336c57d0192039411d80e10b3a167c206883f0986582c336469189860efa19fcdbf1cb601647518dbf1c863a3476b826508920cfa2b2c0e10ad248fc12485ff0a26159420685230a4e1a44223823d03be0a2c2e791511fce081485e4565868608ec2ce859f0516130c2b285808d2318042f18c950e8e1d242208c9b193231fc9148ebf06861f1c6318c5515ca1fbc6389487051519b664a84410ee1159607287c71242065c1df800b001a0e2406e41db89622b2a093c7470ac903dea4f811e80cb019407b812706625c42093c1db01ee22840ed80f72c5a049c359814d0d7e136c336889d114a22dc3a38327108a0c249fe88ba8cdb1d1c2fd45e78fc60bfa07bc6cb064203da15bc2f524b5061eb6790b904ca461a09bc3bb0ff609ba07bc6d31e3204dc07b81db024e1acc1878a0f1426284450685cd03ce060489f94c320e904de11d806481ef076c03281270d660c3c36886d30d9613bc19986910e3a1d3c1a49485243a05a43f78daf01ee4fc42f3811f04765d5409b818722e245e48709161222e40ec11182b7050250a4ac98ca4830f19b417a904b2332061c878466da06a4354893818784ea0acc5354137a2f643f48e496fb228503de3598127061e0194199869106921b44a4286d309de05a46d78167026e126490e874f03b6) (ReplayFast.packedGroup 6 0x2aecb118d871b7a36143a2833313d2279c09689db09de05acb5e8497098a1cccb6a8d749b7b356c6768aba9b6736cc6de90a9042a3e426dec21104263f4a6d9cfed218a083c8f04db183863c8a6d7c32f267d368608a95ee9b3b09947534d9593320c3c4e94d7983864392686ccbf061e336267acf7d209e083481a4cf39eb242c40e791e699d3449c10e9010998f011c02080f0998708347a34cbd9e9207248764bfba9120f44645416f82de44bc5fd820521351cfe699873f1a5d327662a94c0993719ec65c4c9988b2525cb14446388c645bc849827f232d325656f824115b9118e23190a104e64702649d373144d322e0058015018d31ee26c84dd016531ce1aa8357085a006a638c695141d31be6c2873f1b11317e41e85bb0e0d16ae27a86cd0ca61c120fbc5ab03ed13262648ce898b7007cab64c55803a003c0634c5388b25c9a344c0011d820894703462f8a561a2401382550c5d313e0088023024531360fc8f19002a007428d8523036e1fbc1684c3d802e002c0914c39889232e261ad7112686259600d933e916b13045f547e5ab4e0b6407f934e887b0c6421e8965029a0c0cbb78b2f160e1b143a081e7116a17bc17e87e50e2930b65ce8ce6984f131c96786b6983b1d04a5a48b5864a1a1c1958b2e887b22d421e962312ca0c641818a7d14b229e44f1c14d0cf21cfc5fa48b5863210f41a194852c46259418189e3116a29f460e8a5893c70d0c3a884fd0632309c9528ad70272233427684ef2dca07644f186b4984f05e41a1823b2ea93076535814d0cfa1d045fa443d887a0d0c600c6bd025a2ffe072816a887b10f43a0962306321d2467a443d868610f24b9c14d0cf22fd249bc1f91c9a02bc0b2443d825a588c4b283190606059c0b5814b0ee210f44bd89730cf224dc5fac6c503ce0cacb0e94168ee3036400d443d97ea04b40b3816b2c46259418c8c5d17fe4a1444a883b18020abc99f80d918ae10f421c8c532e2e1dc2600cc5b097214025ffcbf5025a05ac18c8c4d04764e4a5fac96503ce04b493781f902ce13b40b5948506324cfc4f680d9268e57bca60804f01d20d2434e8d7322a9259618c896312ca2c7cb118ccd14da04b46278bf5199219e439f834302ce05ac99f89ed019203646638cc52e5e17cc66096c92e2e10e46614bf586322c7c536896512c60d0c3d24bf386522c7a5f5c4f5260238c45f6447d89ea11f25f3cbe7206644cc13a911497cf2f9c81b826722452f9e140826920611e3e3c785150ff52f8634292fb05b12ec60818152974316b479a4b9f801e040c61c42c7ab0a0b1a17dd04105f640ba5cec00d2019278e28289e2971f41845c7827f050240ba5c7d049051242825c5c55728112b960218192959718ac51cc4c725b128de12c957304ad278e4f184f0946b14449ce49f98cf625c24b6c56f1de225b24f2c3311925263e979959a9313050c0959440874b4f041d24977808e10fa4b6c13126c648c42d0495785a215d4484494f8d1a04e416c8947ae72544c0b54945822e04fa49dc7472ced247639c8800921b1d2448147af8a3a1eba484c1b5036e1a34b4648d3a332428c469827f04fa4724793904a91a74664851826522e1233e3c08aea919b521409c816b116a5db428548c98d021cb245dd53f15b122964528b9f17420ca45d748a5914a0cac1938bc2914b2ef41968bcc913b1a04032872c904f1d1c5f5481589e612fc95a4801a50a1f5618796da8f4b04b4b5f93648f070424235478195be2b740a687810fc621f4b41825c8f032b6412e832706191dce5cd96d288f70ddc23d462b84b25acc315969e8ee331c464e8c6328fe3152393c7270cda2972393c7c7127e178c99f877118e25214b8b8c6f14ba5c8c63b87490e4d011627684dd018a113406c840b008a03c23b8c7c70ee231cc06c816b025a29723b8c43907961e0463a84b10ee231dc3a4957b106620dc407882d0ee6317cb19894e8f03178c49f87c713da29723b9c7c729de4a9406484ef083a17942f6969518f51dc649f85e30f8e5214b918a5c8e4f31b452e893f0bc62c2c3e3812d13da4cfc0b58c75010e036409f8c73020e044c21e9371189d1c761e8932c8d671b2c3a587068cdb1f1c9b24445a7ba11122bccce905ad118e132826921a110fe08f894705490ed610989e4850712ac24b80ef028d092e5868b33064e2d0a0ffc1ff049641dc1068f8a8497084c1038faa83ff3f7485a8205228d07c615882b314be2e3c548416f97f60834109907282b3028c93140c1a26644d434b912c815713d4adf4039898e4c8a019c53d006e0d72003c4ad08b203a407280e1076a00cc00380c11b91001e055800701c203946ca80e90022013c6e28159007237ac0b78de30c2a379a0b7c53f1e86373402c8e6b1ba900e601c824a82b303840728d9509ae00440748de309ca103c1b280391bce0e840e78a3504762a8201cd241000200bc7a180391b9a37bc02c81c1043e048603785792a35001e07080e51b2a00bc07484e509ae14243368395078a103c7a18dcd00b2070403987750eee1e5c0b78dc52c2237cc00381591bb1001e0038dd504c20a4c4ba8dd2815703940a34033876a12b407280ab0066013c090403388b203a407280c117fe050401940c18ba624840ef83c48067135c07080e909ca103c920800101360f740728033087e)))) (q (q (ReplayFast.packedGroup 6 0x17242f5876893ff079c130824106365aa489d825701d254e2411c7352d1631bc55d84f70d964a0c6e38bef1906335418d81e704821c14b599116870b132c364876902520e14411498b889211046a992e31ac1249e4718b58923713dc26394031b8e4a0c48d930f063615a432792190d65238e26489a71316238c096833313b6249c34692772ece5ce44a381ad025a05ac61a94c52bd2499a493c12d066605acb118ced1562053406c893711ca12e44ee8927268e35ec2808835252657e2493c12d066605ac06c801b181e249c11b8845296e57a404549dd9a3e24bc653830b064e079c8a48349226d239668e8c411b1a3294193830c91c7279c4d384c913162ac4471922916fe58345b292e51bde20d2471c8e315622df459d88e516fe2bfc36196e310fa1f8c69b8b1491cb2cec27b874d162a2bfc0f3830b11ca0c6462f914491cb0c2c36586870e9a2ca412082df06865daa471cab11cee3a442a4874f029a238c472940f162a0c944ee8b7f061a2bfa4eec74f1b8e4a0c3158bef1b0e2bfa425c2911095262e4f389a709922ac44c589dd025a27fc5fa8d211b1e12e45738501106e20b4b19823b17c92b9e21b844115ce362a4ffc9ff01d253ba5fac12d140212e453b88951076140421b8ae7268e35ea573d29d07a20364a448c3f02ca10bcb27814f008a15cc2fe8527004d29de9428a3ba54e319a500c6c51a3a0ca433e9165268e35fa4eec9e714022df45c0960d0cf22d9422489dd162928066fb8b7d17022cec27b8d3e93ff0cbc9528c3515ae13b4af780c51475262e6008a77098e2ac44c594030d0a5834a2b9363254259e40368087020e27fc6028dae93ff05345bf8b6515ce0c3c25b92e50b0e112441a88370f224a4c401815f0dc64c5405a85c116ea1134206498b98022ac46fb86bd00f64a340208c33025a4a74263814d1bf65c144ff898b046e0c2c5fa49ff940227fc0134bf5a50a19f44478bf5252657e46534dfb8246008c01293809bef2dfc5c08b3b250a223c6f7d2932bf22bfa600cab109ee131c52a8def01cf29543a884c7025a4a3435e8899268e30cc49b80411b82300409187c7004600940a780e702ca03643008d7b2416455410f910a9bdf2bfc5c08def167529563a884c71bee4b643278a549bdf1b1447288e30ea20ca4a3f867d165210f48b2865b26be2d92558cab11bde30dcb11874916f937be5588ced19e237bc71c4df581223a926f7cced1cee371c94196b305162fbc6c3c30b16522c5459d81e704825dbc88b4cf1898e500c6fd8d86956338944d4ce19251a1af40208b6d1b7e26a409684c71bea1cd427f889919e218ac091828b126e0904011802503ce039c88d4a558d0a4c8409884c728ae4aa44b687fb05ad26a63a08d2089932a9c4d489a713ce37bc0a48a550d1a22dc45c8a2102721324bb34a5586621d3c44e868d06621d3c39686d3069a1794b8888b92822295424c8ab12ece112497285751072194442f86b50afa18820a4c14914c52b0e9538d9094ef1b143618d9093d34a9c5c04149959e1b149538a210656223c44a8139065e2e6c41d814903b61404220816b01b22b0a0a4d6e5047e0524b698a7713d22b326f7cdef245238a271cc74716fd38a63a38acc9c4b1d045c04e1f861e35a2671c32b1ad526a64d389e7154e26a46fe8ce314a305345318a89064e2884b118acd14a20c36afc87ed0619338e6fe81db14c62a245678327144250b43629165024a2ac42208ce29bfb30dc6fe8e198e921d046c749a9951238643a78e0714c626a47098acd0d862944afc87ed1a6d26a63a789a89c33381c5318acf064e4a9c362888f173655145284e079c0e37ba709c4f70d960c649814e078e8e2b346fed62314412db63a08b6c9beb1d046544cf18e8233c26f7c741159d2f265e48ace9a6f0c9caa24cfd829a19f45318acd2dae29424d4c9a917932a24a3f8a769353288464b8ace934f2a644f38d2d169631d44d489a71b12351425c87491bde1404419883710724a5c416885f179233f40468d370b0637d46a4928f2e7137d62c1942097931d2425c812d1352269c4c696331a922f2419989db2e0e05ac2778d372d7a160c24b928f0e6537be22484411a6e4b8c6a04d899352269c3d28ced065e352467e8741131a225441d92e5268e34da6c3c331098e1d3ca08889c931b1d0443c498b931a262cb928b3a9b0b15342ab86b89aeb10d400d4d5b8892515269fcb15097219f447288e3065a17bca258437089211045b28b75098a037caa594ba8be71104b4944c98d1a04e427e94b726864874b8b84e90991159e2f984410acd27a63a8865b25f627a268cc0c3262d338e9718ac2992f0ccc44e4c6f8e8e35a261bc7470e9236325b6c7471b212aee3a48d6693cf279c6ad49e98ea21a14992865b1d7e1ad416c84c32d8a4b824f3c9e916da2aec4f38c371a3202346ba8d8919c6361433c8d3f2686325c6b989dc986f35d46c48ce318de34fc3628329250a223c5cd8c972a8a30da671cabb16da34fc6ba8d8913d2279c26387a5065e34646f78d87181221fc6714def96da27a44f38abb0f4a0cbc68c928d0d7a01043a88def19c600e498e83190cb63afc33f854703c6065ca264def9a7e35d46c48dcf8e8251fa6dfc139065e1a1416c96e5254a053c0b5875128d24984b9d4dbd8b9a1f7a6bacb6d1ab6) (q (ReplayFast.packedGroup 6 0x211c1e24c45a4da0a7c95d4c41825a24e261bc393002a054a60ec1050ecb04b494e8764981f0d541ab8d74980f468c893822520212f96bb68ef091c31fb4b69447b8cc2131c12c96b302024abc28a80912cb611ea330c4c70cc2045cbbe88e1027e4d3c5f24bf58cc22fd24c2c115130930162f895da97eb4bec5fa4c01897e19849764bf58cc2045c470977d1ed23d1435a4be59e8a1ae25e9d4031bd221625e4c05107812e062c0828a96ff10bc00d48938b96224a5bed26129412dd625f8659261d0e2e228838a96db06c42ed4b658932059257fd29726f5256e57f82a4870f256c2f180268253131c57340098012210c0948387091d15e609684fd098e3b842bc814f28752d2e44482d6967713dc9a44b29825e01ec0a34b1589ee4ae257fd307054522262568577111115e609684c70d0a246c95096df268e117c07f85788fb31adc3ec86ba95cf03949e54acf9e0e024cbad446ba86a11aa566c54725c12b0e1c48ddc928f04c434694db066a2a240b5894701b2006c44646658cca175c97c4abb8d1643fa558c5510781259606c8964953307f4006819695131a3419a8dd694ef1bdc3ac4a638d1a0cd4398473d8ad252a43ae47318e621cf43994a01802e04ac9fb42a9823a0aa24fecb07033e2c724fdc51d135127768b090e5057a46624e4c5770a1527162748164879f03bc2064351879e0d424d4c5230bfd239606c965091c7036443d48c581b205aa1d6c5f10759224e223861e90270f2c21d85ef029a4a9c36288128e6f039c39b8d66911b515c24a93e3011e04c494e95e9021a4cfcab880270596203606a806a8e7b1b2c3ac473781ce1cdc6b5873d017612e4a5a8833252e320c9538d2c8e6f1cdc3a180e71576320c5ac812d017612e4a5a8833101e111c36580e71a5a203468487b51231203619a93b702d6179406480d928f6358239bc0e71ad21cdc05d84b9296a20d494984cf1a591dce0738b58883b187c42d885d101e4a4c446841c8e87039c55347379ace1d0c6b44727898a1b8e04895d08d93131c3a88ebf2a0e4c7438d96c5099337d49e744af9bd21e920a4c773111d039e26484af0dc60524b118d490e8227144f38447025a039c3938d450bde12e433c8c1d289620cc192880f0d9205aa371c4c90292238c4e289e7095e13240a48d47088e1b8c6a48c750bde362439b8d448dc704b467683331a8a05ac25c94b51066203c364c0c901b21c9ca388d40895f20343a08149095e203438684c9138a279c22380e70d9229dc5008895097220ec60e46c98d8a1c344f3960d065e4d0c449860108a623148f9832b193d12be4068149099227144f386e30e821c3436489fd13f6329c68f8ac328fe2254677883b10fe12bc60e480d899205244069623135227144f38149101a1324b1184471952039c6c784b9296a20cc40788e51a421ed462248e5ac1a53bc9a18d8101923b746c5480d8992052440688e3986e33b45b6480d829213244e289e7101a33b49a38d91061e2722406c14909921b8c4e289e7101a0ccc6c88a211b1d2036096814d126e239451089dc8f67021caf346e3825a0cbc9a18c35290a5c4400d95ef0f4a044c3d988e30ea513265a581490dc6203438689c513ce1b147128447162a132419596cd112a2dd441d8c1d25ca12e45b28b7d2c1a113c3a8834123e91b8e5a5880d138a279c3628b7f162a0c3c2e587390dc6212e94392a6901b2d2c42589c513ce2e0458a844724522cec3da8afe8f77161464d47b5817e0c2c2e781e7042e1ed43dd87e3101a292469b484b9696212c5c04a51833e4442425c9c513ce212c3a78b7f16fa288618788b78972049a425ce3902921f9c45b89c513ce2dfc59d8b15064e554457f47e782621a34198976724ee560c3f3884b069527266c08b6d2bea51ba449d4770bda17bc64f4813911e224c40388132b75271e29085270bfd1b26187880128de4a1c36448b98d0253e46cc48b7829a2d2a328c67d180d052654c8e071392052451096230ca236fc5e446519392052444c8a208293194451088b702922f2245bc74f192d194656688b9116e27144f38a210ca22b3c0a48cfd15111946340874f066651cc1a686d3138e12bc3284a3b89b227fe2758704939337f44e449e980ca4db24e4c9c915310fb605f83ec939327240ed89c513ce2b34a5a8833252e27a456792a714c527a69148a509393076c4e289e71532271e1878126938b0f7405d46738d6a19fc33946518d02501435d85690ca1269e0a6830c93172fbc2dd8c2a924f5c7c95348e38d1a0cc490946c994763482264c9e9162902ee4d389e70992238c49386c901751dc619a812d0d1a0b6c4e2877102d5246e27e94031bd25c92364c12d138e272c364891913920cd448d86cb1576359c9db84b90bca262c99f921d02d61404b8b8045019220cc6a986751ac12726b458d6b0d8a320c671971d254d1b264e589c70d92271619a933f243a021c277936310471d6493446c99ad2387c6378d6b0eaa262c64185ef254e1cdc4478d6725261a14b36969e8177249c47184c9134e279cb1a8d09025a05344e389cb138a272448c8823253a262c6418937064e079c4ff8cd52e4a359c25c8501106620d441b88390fc61e44416885f1a6e0bdcb1986c70d92091c5e993e32e0e57a4083810d1aa6057c01385830fbe02ec05b80550c42) (ReplayFast.packedGroup 6 0xa2c1f280e901de3b147a48f9317de3b0a1f2c3e51b26398426a89211e8a3cd42a68e930ec2065c348804d1e5a24ea368c51b0da10f963818e611ece24842ab95a1081a0f94729813f0e822b027b3ce6109ab2e0479a80b10c0249ac26a8f66a09712fc26185d28e17136c385504989b64ee2821c165143141063a08c88a07704fc50c4c2589ba3092817c5570d6940b60749012a04f435489381c51e653b46381865b2ea13986ab380ed01d63b448f690ff228a477c7ac8e612162377c30a91e69cc3081c7304ed181da0a2c7688ddf1e8932be3a38caea04b13fc87a919d038e475a810d1ed228a42c41038918a02713fc7b2501180ce494a413c741104d3f8e5f78fe2a01f15d4b50500d9e663d4c1068ef89fc739347614d938e92364a7eecfa523c218248f14fa58c1a184c8f4498fa212263a2dac5752a2638040db83310d1a01a439684eb0b6a3e927e4c1bf23413e4e3a08bae975b1d1c5d645b78ad218042fe8e410b6e4e5c3b04f6ba24e4684103909499571d243a38caa9ecf15cc2174f65a1ea44ec10f91da9eb709fc8ee4f499e925d8c8724f499e920704adb90949e933c4c0df8f409e8b3d148ec861323ad3d1630b861923c13cd679a91db0c12476279ac6110c2e47a2791c3d12a1d3b4627f8ee09d9f3b3c768919f037e42a278fd0950382439278bc37506e63bee0058511036d0e661cc91cf07423d32775cefb1dd50e661cc839b1ea133a667490e49daf3b5c8f04f15a3ae429c0e78f4e9c070004701821d1c953bee77d90050436402277dc22704424352777cf131ea6081c7994eed84ca09f481d4eeba02643c410e91369dcb41d4833821d1ff93b467688ece9dc33a948ec4edfa1523c4c0e890949dbb478c89e822520313b460e381c321293b360da81b30a22002c0cb43e587ca47647668fd48ac73b442b14ec7a0363ddc1098ffc9d873b0c763821323d208ac80d472b8b761caa397c5bb0e5d3b1676290f89d473a8c87c4ed7a152081c89e4ed19da2070c0e48f129dab3ccc7aa82251e093b468548f51038243da2b2c4590ac93b3e87b9067039a4392766c3e323a13b1e856822b1ff93b167cf821320cd3b0e7eb822b1eed3b068ec90a704263f421f2d5cd07ca0f847e74ea79d4e43ec86a822520093a9e7538649043e4072753d14104564022752d13b040e429a751d067040e43522dcc5b9247e552c0fe4429873a10a42e94e978ad215c435d4e7faaca064c0cb865f0d6939b627e9736992300540fe44139922104a09ac13505ad1ff624e84e70e550ff624a84970af6502a147ceb71d52119470d40038006033a0c5c18b1ce23d64a968e7e83173a5c0c590b107ba0a3c87f83fd0c2a477a3ccc92123a90ff6a6f914507ba0ff48ea80a1043a39b2147c06d0aea074c0db892100aa475467595fd0062542a0c5d4df228a081c0c58f592a5a43fc0e1952d21fe157ca6f9145040e169c1478e6c83170f740c5879d0ffa57f48ea861507fa477a3afc5b9153103d60b9834f0fee1d7c3cc80f523e20f1c8be4e9781d63d62746c057019d39fe73e90fe84db09b413091a704fe099413e91f122fa3cfc8294e7d838e469a73dc0e5203d2e469e88b91260139e62a9885123de377c07691e71ceb183c8ef4e73a3ce39c60e891a69cdf5394a5a4e6d81c2407a735c5531ca539a60e291a69cc7026c04c8e63228939962a893be9cc7490480f4e618382097272fc2051fb5396e41e91449577067c55d4e5196aa172c5ae4e4981621024207804b06f2144c18b45238a2a148c2ed49a58cf21b044d2494192820802723d52f16a9391657082e1166512ce36084b3183619e42c189a49c7320045aa4149a50a0ca40a44e319a5a34bc31e8d309b3347b438182131b3138a67e09095040a449a712cfc1212a084c8d04e1f881a102c2768b6c9c3310f41904e1395ca064c026813e9c0f13049808e312e9537f62e685cf157d37ee322942b15a10fbe1f787929bef42ac13291769bdf03fca604d5f8b9a173c6af4de599a20d6c6674beba15a3f5c102914095971d44263865917d62b2c2314ddd90c215aa6ebc0c310b204ac0978d189b3342748584445888a50da6c8d5a72eda06da6c7c347234d3636a91976c9b17103c07883d511e5362616f86a89b0f33541df4d8187a25c2a6bfc5ab04b245f257fc6c3252112be197971109fa12ba241d4192826120c57f887c9af70cac1968cf889a7134c0734d2185be34823ebc68f0fad35d665481469ac3006c06c8c3e84a304341288104920f241c39b4d53a9d6582214dc29b03c91ca627e835506ae006ca9880d9086a1ca40b54d4989e64bc269fc00d1a7d0b060cf82c09a8f1b04b714217817e173c10b45f38bda17ca6a2d51305b13506541835b15091eae11487aa9a7f0f545fe4d2182124bba1f7c80b07dd325e64b96fe9a3f31cc7774d1d8ea2384a4a7c335129d1e3e14a878e86bf14dc1af43b581320ed24bac26712e9342614892ae831700bc0c5403387ce00ca647c031191d31663a78c58930b13044c24cfdaee20962677c02b0f4118e61a7863899c71474b6e456b8cb215aa45ec741117920ae3a0882a99ab0d4ca5d4ca9894a4b7a4bac1c512e9329e0bc9754994b02749b547b18f621c0a64fc06d20d1037e22780de992f1a4c6f24c75a1c2403c115917898df41340ab8fd298cf))) (q (ReplayFast.packedGroup 6 0x3a4408f8ad919d23b947768ada8d5f15a495686af01be09223afc56303160ff42d68f190ebe0fc47084baba2961a7c481475f83160ff42d6875f0bbe176c22695c88ebf03b407780e903160ff42b183f1051608ec2d68f191c523d243af92f7120621ec34f914a8ebf0fc40778f4901da16b478c8e29245203a411d864f1fba21442288d1d255a09647488f8514563b941328a2c87e308ec27d85ad0aa639ac925875f298624840cb88510bb6347458a800b001a003c1ee86cb2c4613dc97b815301ba03c41f884f11c963aa47568e03014236aa5bfc5ad0ad24ab42ff842b0d2121ee3a48baa8ac72dfc2b1818b07fa16b443d8ba10c0217f4720857101ca03842ed871b162a1aec82581e496ff0a1c11d856293ff475c7a7839f2399158e2b1818b07fa16b44ff887b24825c4c0708b7f1c2324a4145487b83160ff42d686010bfa0e3c43d871a99573ccc1028f1296ff154c75285da953344f410290a893ff062c5d083fc8ac7062c1fe890d1b264bdc2d686010bfa0e3c38d844d07a210bca6a80e5162a24842b1435793ae1cec4e9435586aa0d5c5bf46119fba176a1fec18b107a3cd40c58e6b07fa062c79a8cab0c2227fc708823b104e32bc75380e9204918464ff818b1e6a154c2ef81df0bb6209c28d8a990e3e114465786111ec927fe708823b07fa3cd40c58ea503163cd49258e1107fa154cb7481971242196c02692fb1ed227fc0748ea71e7d27feb74865b13fe1c6c38f84c30d22129ca834ea5a63a530a708ce1103f63a9c07487b11ec9384679a8d9983be08f24ffc4f713fe1a72655c55309f61ff49418c2b09b613bc5b64c0f9efa3f3c2328fd887fb062c79a855302ee0ff40748c73181e08ec0cb800b001a3a94a5c833301ba38442d883d10bb9303e6cc83fd83163cd4735855302ee303c75381fb0476492c4908cab1e2a37e492383fd094e4a2c1e180f10baa2ed42294e11885a38441c7940a9e6b3cd411d81fb1fa20a2a3d8c6190c22478a1b5c00106d63762327c64f0f613f762a796c29e6b3cd41458bad1fa33a9c7c9c0e101d224a25d6cbad0e921d045d59283175d3d9e8548fd3040a44f27a2d0a3226e08147e64f3f8e8229a279ac28b1e9203ac07789289e2b151c92e8df90a3632ec2ed4ea5a02637e273fc7492cbd366681681fa925313fc704426da4f64e520fdc6bf2d124a0c820418b831609b44948d9903f609b40ec91e723da181c8f7492984da062c80781fb23da47bc494860723cd24a6136818b03f63af475d955f12522e02738c2131fb5062e73f81fb228a47b475e8ebb04da074c75291ef0aea54b47ac8ec5036e479c0c5825d03f639c2752c1d31d7a3aec3038ec523cd39fe752823b1cfd062e1068fdb0316322a762c54d1d732e04aaf4ea583f6451485881fb23da081c136825d234e072c0e68f591d72479a73fc1fb20410f96018802b1f9d07ee13683e503f636662ba841324d507ee13681fb03b23f72648c7972b020984757826504fa45dc79f904e970315bc36c8069202125363428564925314443d3c513192206da0fdc26d07ca1e9c13681fb07c91e9e3d381b683f7146c0fd47a7802a07e229fc1d123410f9613683e51702074c29f8575036e002c7008197047a2534720453f84da0f945c0853f1fb91e760e98e530a223bc229fc1790ade153485781d30db2557c005806900ce5ae4129925287cb0f943d345078d1a1a2a1f2c26d07ca141c2ba823b01da06dc6458575036e16d479186008a0f09b41f2823b01da0a2c3ce958d00923b343818e7f2212364a1f2c26d047a074c0768928876b13fc78a426d84da08ec1da426d87ca14fc7ed826d0a0e47b48d389190b9a055c829909d1b321ad48f28d6c8a0f0f9429f8fdb23da141c858453f87ca09b48f691e70c2a03b48ef426d87ca47b41da81df216209b47ed850784262462136c3e521fe0ed407081df2162078c7ac802f23da14fc0de901f0a0e4514a6f826d23dd141e10385069cfb12acb2143e587ca0ed411d8f4501da03bc73e8ea5213a31bc3098fd502ae413a752c7030d6a59a273ec1e5076937c689d94d71fa124a6145879d89fe3a921f2c3b503be0f941458ec501da13fc87a43e585160ed40ef892903c60f940de8df101d21e726f8cb811ea63b1c5f78fd51be23986a9287a90efa368a494c3e50f4f03b43cec4ff23b10f961f2828a8f2b1e143ba45078a0e1e544944617a02e087489d43e5876a077c1f28b810c122fbc6f843e587ca537c0768f3487cb0ed40ef861701da3b821dace6107ca47b487f8fdb1cfa0ed4858825d041a36e48a243b5806a54343ce877d0f4e3d6407280ef203e0ed48ef4ed180b25aba73ec3e521fe39a47ac8ed11d2639f2768c3e52de539f673e91e68da3055c82943e587ca398407786d117022fbc79a46d19d263d121f2c3e5047a3e4c368890d1da20d2c1998331119d1b467c98e611d861b447b3828a9f270f947308b811e923e4c5d6828b1fc63b127c9cbef131632ec7ee44d59ca63a4c81743e587ca03bc14584d5104e39847a48ec30da23d9e1068db9204d2a6687d91a3038a3d52368d0f91ea607148d044d58e061354ba8865b0da21d243a08be88da31c0cba8865b0aae394c14595a11cc23d9c3af8a990da23f727b3cec302ae33d2761cf9f1f82071477c4c5f89ee317a26ace611702) (q (ReplayFast.packedGroup 6 0x42c8f380a123de549434f822b0f52477c3be87890742105c00180728143019c80f8f5902c6477c050914529be03c2050c3a10abe015c033818b043a493c19e80a10f523f6c73c877d216200bc039416380ce058c80f410b80ce3d6480f8057037a077c858802f021647bc30c95248217019c80f818b1cb6019c08591df1eb2077c858802f0316151c02b81bd00c6087407a8fdb10a210148ea839b06ba01ca085c06703be42c40c5806301da3f6c72d80f5840a2462031c10b00ce062c11d883d228a03d47a18063216233cc0708fdb040a097207ac067031620f48a280f500ce3d64739823b0216019c75e8ebb0316151c75c40f580ce3d64085823b203e0b3c8f780f523ce089473a823b04ba019c08582cf23de062c0768fdb017e141c5d78ba5089a550a07ac05700ce062c2a392e1072a17d48a2809d044a03d48ef8417076a1e5474640f5813a0e540c5854700ae019c07683b11fb647541f296b10eea1ddc3d68f5f040a02fc85880f5032e013482942cf8476042c167818a8217019c87f823b0216479c0338f59039201640c583992482451407491df074209741da80e10eee3f6c3fb8205017e57f43cc90b08733019c7ac81c90abe01640c5901f0732477c1d083b50eea0c8c927914510a603c21ccc06702c7062c0768fdb1cc60e640338f59039201640c587f3067a1ea41ca8ceb0f120fec067841508a5042e11d80671eb243fc0c585470b6a49048a2816323de03847ed810b2162065c02686d082c7019c0c59241228a151c7ac85ad25ee4ab42b4856f1742130c2b1842316fe0d4c0b1930d04ba312c93d81e711f5058e0b188f7281d16d60c585470476019c87f8f59203e16d48f786af23be39a420b822b00b2019c0c5951b0f521df43c483b5019e0e6c04e8e6323aa45143268fda8d5f019c734869f80ce03b47308fda8d23016409046199d361ea22dac18b0a8e08ec956856f244a21422b7c5690491158e0338e6886bb062c3ba877706461fdc0d2850306ba0f7442843b580ce062cb5780731fb600bc92590b081430f741d0805900ce062c3f980a10f5247543be84052d5e3f6a1ccc21d1cb509b62a388510ad25914124406784da019c0c592411f260a2a136c26d00ce062c03181d30479018e0e9850b0a36154c2ed81d329863b342858553032e0034925892100c61c6c58a946901b907ee1cc89fe80d316b492b4067831609b40fd8067047a0b3c07680eb06aa01a4429924b076a1abc5d6406982f215bc2a386d90b3e4944034869106f610142b585de80cf158c0fd826d0316019c11e85078ffa13ec884898f0a0e06d426d84ef0a222db2246c48d2159019e2b181fb04da062c145806724a224346fc85f51dba301c0e881cd1daa1e745f5848d9ffa089483a40678ac607ec136818b1fba17d42da848d195e209c2ed8c070a3649940db8ed5001601a403381cb03a2065c7198e3524a642a2246c26d03f61a7c2b1818b1fba0a2c2da836b17d612345c08618891b38d42468e668d3f397498e97508b6b0a2c2b181fb04da557c766869e8a0f141c923411182221e322b1c26d031607ec11e82cf8aea16b42fe8e01049248a42da844d0bbd07ee136818b03b208ec2b180ed10a60b3c0fd86af9dba1ec430691da859f158c076823b04da075c0c585ad0aea17fc2fe82cf07ee3c8ca6a81bb092a0b14a2b8a18859f09b40c585df10a21b2c2a782cf14761c14a6a84dd092a5bd40a38a188ac7158c145826d03b2074c0c585f50d3f2fac30cc60d1ecd185e80482051ff918466b98e088ac70a2c13681d903a6062c2d685750bfe17f42098f670ac6113430c8e088ae332ac77c456384da074c14581d90aea062c2d685fd08263d9c714869f0bfe08ec2ef88510d9615442a78fdd0e0a28ec27a94331aba359c6aa835b017e3f3a1afc03106bd0fc6460845284db09b41f8823c87fb31ec479426d87e209b41fe818b2cd216b4308426d84da038413680eb03160ff413680ed29be15c41ee84050ac613fc87a91d70c2e3d3c05091cc8ac7158c365826d0ae213dc382818b07ee175c1fe80ed06aa077c2b48249244a5354ae284a9094e193c463865b29b613fc0be90f5214e46746ce91728ae3062c1fe83f101da537c42890df2562153c51d94d5092a129ca7c86bf2296186430b426d8ae20394074826d0ac61b2c0de83f107fa062c0f292270aa621441ee84f70e0a42749f18a1901aa034406c83c70036041401380510d5e186463746afa3ae3d3c4b791cc8ae3062c1fe828b0ae21abc7358bef12511abe078857184da158c36583f103160ff407786af21be13dc38285710d7e20f48a581e519d2427434f93e3155115c60c5883d04da03bc1fe818b0d5e437c2b186cb09ee1c1432d85ad0bfe15c414583f10ac607947ae945d1432003c544825714be29bc54096a715211abe077826d07fa062c22688510aa60792136c18b07fa15a4124826d084649040ef8e1084db062c1fe85690492158c36585690a8e16b495884f707a2489422687052b8a0d5432c826d00222ff230bc61721e90fc60c583fd0d5e16b42ed8c4b0ac60fc411d8ecf1fba3382357c18b07fa158c1f8823b0b5a3c643af80e101d63d2435792f710f62eac67446af83160fc40758f4901c216b478c92292c461b2c11d864f1fba214427b8d1d080a1c1412c94fb0d5e) (ReplayFast.packedGroup 6 0xca444788910dbe4a4c416863d2d0658cc0738a0f00f209722e3cb01167a4a1444792932d0513465c28b41160a1b0c2e68a2709a212e45829683110620b4b1993e30f01158e16284b30442364c1818a1916be158c447929324ea2ccc3978e3889670b146c985c7063e0c0c2fa86c10c9a19e425c84b30b9a59bc43e8887252e20ec38885010c1e26940738c410cbf17bc52e44b38d82291c09687951272050c07384c509663062326cc1b19fe351c43e9297131a31da2facd011a9a2a7c33d812d127228a40738d3d0c7a25c22e3c2c51b26171c2fa864d0d860c0c32f86790972049c34f96830f1a21f494b92a70e22319463185e511c91a7e5228c0d268e1decb738c0a8cbf304414c8c688c9b2a3c60a8d25268e17346018d148beb0c0c5408d0f1a1612e49a38c410d3e269439b45c7858a364c18f823b0b8e4a1444792932d0608da2e3c5c709721b0c11b968310fa220c3f1882d1a6e58cc5d745c797d2312456985cd268e59cc6c145958cbe1652162c2c5063e17d473b829f18b23a449f18c290ec2201220ec4b12a6d0d36095944686632664b9242c5858a0d3450b42c5863e10743a7927301ce1ec43d683310fba44249b682c50ad2179427586d30c9a17fc149940517c21254a89842f086e283c51287470b8d1eb61a68a0f144a1d1c3d6434d863e1074199834d0d021d3ca3986d309de51d435d85690fb51b6e50f86218e8e1e32162ca892d3a544c16245c79b2e539436d4351889211041a88aa08b6b14042208351a5c62a9217ec4410be227d20f7c14d0d86112497287df106620d441c85c70b861f8c2da929310be5b4c17e9491180a188431381ef06a11f763a783310d1a1ad435d82932b211f6eaa685fe8f6308ec18f47ad94221e2450a47a98d023c1c2248aa08f33115c403472b97de24dc255872a8f1b5a0c2208ea08e5f18c46a488aa8ba3174405f8501106a20249498a4928c90db608b836c8beb10742fa872f125d1dee318863d0f191cbe397892d12561dec580472f85161ecc39787990f521b9448b8915296e2bd23d4c67b051630a49f1924504ba08dc1708c3915f11e665798911122652da372c107022e2e2407345f5883a1b942fa8a03140a2e0c3bdc7b3296d17d6372841d0f6617d44d889af296e2d3a2fac77b083a1b943a48343069217d43cc812d02d64b2c07293ce8f332cfc8a48b188dcb1b9420e8799135626b43d994b716991e66372841d0f321d1c3d986c32d0621f444387e310764b943d48333025a4a740b59485268e03544ef89e1004d1ea659e879d9a6e2c5a3ccd60d128e37443f382910e6a4f8c5b385a31b791e560838117103a039a268c107022e1344073478d9a92039a372c41d0f661e343728333025a05ac9a3893901b2039c00d8d35267e1e5436b46e5883a1e343a283030b9a1cbc598867b0dca039c08b80791852168c3ef8b448dcb1d1431e86e512e2221c5a2881f2bbe30a23c6c41d0f660c0c361878d066604b40b5893901b2039c00d881d267e1e56083817d2bd91e3625c87450d861074181877b0f1a039c08b80791852233c2d18795263621c4949965c8f2b2cd42e68c028f1b12e43a283030c7a2074ae08107110e220c61493e3107620b44679339090d1e2619389a68ef71074397c3490fcd046608c84f3018a0db41b78e1e883b10743978a0e8ebf1b0c25c828b08ae570443e88870b6a20ec1e492e50a02292c22092c1149d1cbe1a496cb0da308ec638441d883a2b4454e8749144a0ccc53388dd06925b2c8a48a8c883b0d2420e461d81b2238c254816a883b0c0c20e8a9b144629943a383332d9623748a48a8a883b1d1430e8a1714ba17346b280c901b22a5c2f884410839187636184b90e8a1734b41887d110e22143f1883b10be1404220872f1a6e1874368472f94221f6c53046d1942a1f6c543461dad9644242f2823b0c3a1614506436d89e60db2357c67b1a411a7e68185831a1519364ab91088beb2fbc39745b58d86053441241638e72058a169c63d284a0b4ca4840a18d0a028435b456fa52e4ed22b1d37d27ae342a283d5f9169912d636282fc88271a14209442385322c62209d27d0262062a1f2cf070b321db470543b5acb22aa2050c3030c6249d443e9297254e297a034c06901410e66289949a86bb09345f842eda50e59ba110c22116bd0b3e5518c4515410a663628926844354cc599418b85220b520b1c5cb2cdd042e77b8cc31e6103d66428c89190e320c25a89a480d301a410382051fe502868ad8fb304264202034d0cb041a3e52001c063047a018c033818b000649048a2806903a603d2034c00300ce3d6487f805900d2477c05090b103be042a050c0670316000c920914500c60282085d1e70742019c0c59241228a06f40318f5901c202847ed90b12d5e055c3bd9053234e1f7484e94d923ca098417640f5a16202860708e5f123101a6074800380ce000c87f81d923ce01a48f78e7500ce000c87f81d923ce074c8588f59037a018c0c580ed01423f6c8a28919017e25bc8ea855107f64f0a034c067000643fc0ec91e703a642c47ac802f234e407c02b81bd031616b42ba80690bfe10542099145013a02848ef83a100e61dd43bb87850f2e033cac08959044209f413291f12396414c8be82cb0531028603380ed1fb6018c07a400380ce3d6480f8057037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c25c87350bca05ac0ce80c901b208cc552911d0f8111ae209803706322a4448c830314be278c5544413806e0c6450c834512022ab21a2c03706322a4448c833194be0c7e3a0829885ff1b14b968b18859f0ce40968990858b22a419793431b5e2b5c54b95e12e5e2a4a149c1310119091e942939b1679062e09893cf031604fa0f7c8dd225103d67da821321090286194832b14b5027e5088973144500de050809f006e2d72050c2c5013e00dc6b8809f006e34c4162809f2cca00dc55580a11ada0b141818c41268e355c224858313de03d2050caab13a62754b92409f813e00dc1628b87013e00dc5a78741084624ba04fc09f006e0b140508a0914161ecc1a1933e81430b140508d93013e00dc096893901ce07bc6a58c79136226bc09687b314524cfc69d83251ab507be497812d05321f1c0b580c91826036465140a1813e00dc16284c703de02845048a0b10fd07be26389af136221fa050c741006e24bc14c809f0d7a04b43e38bfe813f00dc49782c5153a2b543a0829914cd023694e8d6111e500de01b809f03de028401b808d15221b0439d8a47142e5b8ca77934310fa032452e8567152d028601b809f014207be26382c52542104c14f8a39068a1d52050c08d0142283c0a5c73b0295028601b809f0d0a04e4050832f02d65b9416c829306925cea050c037013e023416287550e7602842618aa114be0466ae592e4813f00dc046809f023204c4360873b06064cd40f780e70962091c3ca863d134a04fc93e934f2dce1b7c2c284c5064a54645e3424782ea2d320f7d335026234bc71896e71452349a08cc6c10e760c0c5488a9b0232283c2e6966f10fa4a5c32f950082331b0439d8a472dc64d0c43e856f152d027e04686c1006e0c0c04f8119266a039c0ba81ef0f2a18f493e96e70dbe13141958b0e83df1cec5809683110e20ecb0692e516cd05d619787b31869046604f808d006e0c0c08c817516b5046608c8175a66a1cec39b8b890c7a252408396e7065649f42628c7c82334cd4098873b139e27444e68d6708ae12c40938a29111a35546428bd50b0e0cac0f7409f811a1cec01b8303013e0464507814bad0621f494b92a7142104660a584b9024e05d408c875f01cd05d625c873b05321e349a18a6082334a942748139065e05acb8884fd1136293408c8dae82971cec529829914c904660748118813f02341818aa9097228640938aa306a227bc52f408d806e0b14046809e817702ec5a8409f953e34cc4d989b50f6636bc5a8408d8e8e00dc1628303011a027c835814b095e0b3a0a5c2c509a22d7a04fc08d006e0b1404f8a270606295cb41887d0fc61a143618139065e0b5411f92a502960bfc0f38a68813f0b14556408d8d861d1c01b82c50606027c18f808d170a1e545829683110e20ec972927d098a2daa046c1310d861d1c197971102d605d4b41888710764b94046879501ca04fa046ca07011a360a0bacc49126a1e54af7933e813f2ab4513874714ae2b4c25c878d26862b2201bc2c5096600dc04f874702ea2d4450b866101ce12c459886c10cfa2bd46a3887d110e4a5c41d88970e224b94a5a8b490bca2d14b1f8b4682eb02ec0ba897f12fa5c9453f41758d8219f40a486bd251a198408380e7096205d46a3887d110e4a5c41d881f131a1c446cb94b508d21f1c33685e5086e0d6426e84ed18e603ac3d2840b133d05d62638917122a21fa0a4ca471a8e21f494b898d14b902ee4d989b52e4a2a7a04fc4b3006e2d0c548805d93360cc201bc4b30176017401b873b0606027c33080e700122bccb41887d252e4a9c58440098e764a1444792932cde170cb4183290d8612c433e81250882459409380092ec22be204fca150e764a1444792932d06283a01bc3030bea4a34330810701ce12c4093803701ce12c49468113020e1af4263873b013e351c14c878d110e19b441d881f09ba13b4972850108d203ac21b8359081634443718d16813f24444899724806f12c4093873b0d8619f49428329024a223c22092932cde170c004d285111e48b4234834f17361e4444883290cfa11ac321863708ae1b0c0a681490f32057c0ba84b5048e027c01b80090ec517d618185b50e7629142e3c29914b516d639d86c30cfa4a141949165111e4a4c93a968328de18c45268a4b08a22b3c11b405d8e8e0b1402e8303144e1984167c0e70962049c25886c316e65c1447788f1160a5b8c3c687b3110e2dec41d83d1182e4b94a198b6a80bb0b1402e8995132e5c94547405d858a0b3c1a1928d02265c1435e812d098e05ac937805d26160e1c3c48236859f1b0c1628a572dc621f43f18d3714d102ee25982c50eaa599405d822116be286459986c3060619f49429165111e4a4c93a863125f628a45a940bb858a59943aa84b309a202ec4c089832e4a2a0205dc14d0d860c0c33e928506522004447889522ca2e6c41d84b50b6a12c405d8bf5059d16d6949966f0b4e48b43c89165024a11042b18bf5025a02ec9548799020e027c3b1815f08d21fe40194563954616d455044d193ae2764b928aac896712cc2688563058a364c5a88b4d06061b0457a8a171a8e1e546148be28ac713442598b4289a312cc1628d930ac613442e384b90d860c0c09385f515e61e34b41887d110e4a5c41d950125ca2cdc59c85e52c7e2cd22fac4b9250a) (ReplayFast.packedGroup 6 0xdc15542a7806e0a9a156c03705590a9601b82a4854700dc1514321806e0c8218dc03706350c7601b831c8ac71014732403d806e00f2296c037207114a601b954889a300dc2864253806e094a266c52d023512d600e8b9e896749f44c44489806e37b2235c037185d115601b895a883b04c45e94413a80615e21d6c45f14010dc64b6955e868b00dc22a433d8d064c42180c68319c50b6628289c2858314a4317415583920cf20a4c2e10581019e0a48067006e5a8c44c8e7f06020b640aa8a8f153e295c0f3830b095e451462f8ac082ab226401b96a302aa0c7a180ca9b15a629940aac29902a90b1611d8a3e8293019c18082c502922a3c01b8a57153e0c9c18581e7068e0cc646e91368293019c162875106021cd418f829902910c7ea1685ef153629fc25c832d289611042238449152e2a549718a92858b0c043a88735006e0cbc1628a57153e0c2c0f3934311ba180456485f122810b162f7832f1ac253bc9a180e90c020b1414c832b149e11048f942c5a9de03249a18a9b152e19e460982c501cd0c063a88a650e6a0b665208a69097208ec51582d914b658cc4379297250a297216cca69006e53bc9a18a5d01d21804530830b052502ee11d823680cf019c05d892e849b1d1c44940bb80ce02ec0aac0372d461b4205dc0670ea602ec368414984761a5205dc037065e30d4a77934302721a1411d800b01d2180416c81b70db257fc053830f148d019e11d824d00ce1d4c6c98291006e57c419287c701760c541858a9c8177000c6e080eb21fe3f6c0cf8155147a0c345184067849a0a4401b8301153a0c5418f8067029202ea18fc73506332a740a48a9e86030c2c14d829f8e6a019a14dc29b05320c9c4d38ad485370c2c53385b514d10a461488a7e852717b422091da852324ec2e38a8e849b358427e80372d460cbc9528c3529de4d0c09c8ad70ea65c4493788dd09d213b400580e901c21a1460082d901ce142c4e495ff09861ab420785811e2e35cc0268dfd20ad01161e8844d29124b6c0a8814f008a009a11ac37108f908ce09894da845f1d045af41ef86622ab20c5c18b0892349a0c5c441088e34ac9718d28816f1b1422492e522ca20dc33b848910064eba05ad4b50ac500de0f78037063202d45a180b71b8e1b2c46c88db12324ba439b8b0d16b6079c0c58091098a58c451493df095212ac09796f904962ccc398872d095e2fbc53b8b5508a2346411e83c503be07fa0c5c74912322d4c2c1844918060bf42e085cf16ae2d5422683d109ee39249ad84092ef6453a05bc91916be0c7c58640b583de4d1c0c58233006e0c6448c92e9016a1cdc05b84571a5e349c2c1874918060bf42e78d2b1a5203641e88292816f07bc119818b016e13fc3a480b70e6a02d401b83191232079c974812d126e09349a38d0b1aaa0c9c2578d5d046a032406c8d6306fe17c41174235806e0c644e889cf025a4a740b2814f11e600dc365866510fe125424b9247027e044c14f8291004e4b14a738575167508be11a87c3083d02de01b92e90e6e115c05a8319123204b449b824d253a4d1c12880b701b20594276822f0527160c22492e5180620dc41c85cf10be4ccc2f28431086a113424a837d1a0a19ec9f2422f829e340c4dc89b7095e353c4718045060102de01b8319268e58e46cb8833106a20dc41c87bd0fc61e44416885f052602dc0afc5f1266502de00d814d006e0c6448c81e725d24d1c20e812d253a0c0c68389bf138226f4b1993330b060c9c33d8d3718062f442f585e90d4e0bdc36385c927c657a442182b3020e04340138787045e057c02a80b701990a4e9a38037063258e46cb8837105a20cc3de891903ce4ba420e8d031aa258cc19385f105fa2f3c118857d27c6023c0ce829a84a3079c6858d55095e0c9c22492e51aba20cc3f1880f2a8a13341d68d6301b211341e8816b08621c8c8aa40b5806e0c649749347083a04b494e83030d7e250c2f18c6d190a320c6308c7d029a19ec224858325ca32e441a883905c21e44916885f17464f8caf48107021a009c610846902be49e463f8359016a137427693e8849b0a1c3ab833902d6032406c860104a2093469991491a1d09361268d7b23ed09466448c83182632020c5c1ef128e08cc0f78413006e0c64143891903160a646b080370632275c1a2418ba68e094401b8319133234cc6978d27052611242c1818b064a2122209c0370632250c2f18345911a08f2119c1ef025a00dc6e3831912360ce4094816a83df00dc18c8a1904660d1420981ee856b0f4422695e5291234620f7c03706322ab401b846b06322aa4540867b1522297c19384b91232079c36583030e9212bc55183510a0220cc3f1954505ee132c0f79155226a114422682b515422e5c55241ef95520c0c53b81ee895f111c3da41ef8e92246452f8a810cf62a4419384b903ce22bc45983510a0220cc41b87bd0fc620b417b81ef0e4607c415986a7225e181c89841f1846208bc2f880c92ca22a920f7c919267e07bc00594a703e111ae36584fd01621cac49b81f9015e1be446f4413868a08cc01b8319143200dc18c8aad006e0c64548891914be4a0c3a58a81115e22cc32d823d0f5216543da930f0d6a2a8c24a858f11c626a459d4233806e0c6450c8a91082611ac09c8037063224645568a5f15525b2cb9c83351512)) (q (ReplayFast.packedGroup 6 0x17a4944904720aa40fc44182630562520ca488a7e85ef2a5455e8abf09723a8464642c5888e110455c429b80ce0a6c53580a12c4629ec199829314f212e445088a300ca179c536812714e60b14073845909e6011453a82d38c4202ea162c67b0e8e0b4c170823b14590a6e03380a12c4629ec3a38333052629e425c88a1114652dc90e973929de4d0c2f285e714da032453a8127088229cc2809717106619d453842938e9e2272148c311053d08c618e829f03e3343418983071a61076e0338a6f15220c1c18d829e82c7039c0ed85e90f0502860508677155a019c5378163150251fc54841638142058c548813914be19dc55681f1254e1a1444a883b016a4b942588aa1154e5a04aba8aa310262a920b1c13901422ab433b806714de13f455586c10bf62a9c5488163129a07c20b1c0a100ce29bc55583130eaa2ab452f85ef0cee2a4418e92a723de2254300842510764b04b3a40a180ce058c1498d6101421d045348a9f151e29f4461832704820c1c52b84af03ce2b0417b84f70fd21efc11880d9089a238cb27849b071e39049978044846329a454f8a5703ce2a3c1938ac90be208c40cf82c481430a4c0b1806701422a3c53e829101b20a6c3a8813315a6565433d86af01ce13d418c848f244a12f4560962f293d0c66224858319710a6e0338163052602841488a9f14fa0c1c547824106320c9c14d87af04b2461c1a1917c853703641838241064e019c06b848f25ca20cc3f182f703ce02ea148ca9f14fa0c1c547824106320c9c3008ac90be21104148875115a612e4aca867b0d5e140465c85a901ce20cc2c186310fa6203c2478b8d2576122c9e48ac0852346548f78d092d660aec5c740a180ce0a4c18c8d610522036414d942d063e505c0a680a10d8a223c8b2848f25820e24aa580d709b213941e484ed07ae201c0b285fd08ae126425585210ad2039c736886d26b90a6e14880d900ce0a4c18c8d6105360cac4548a7f131a225441d92e5091e113c26193892582552c06b85b7252a13b404494948537019c18c8a6b14da0a6405d429180ce0a4c18c8163065a0a6c18f947f150e0a44545432d8c020c643a8832d05320cac521432d8bde2a5c53f84410ca219f49058a952e5e1144247432ba8fe0a645224293a68618040b18dbf1cfe53bc0648d611b7e4a949a1832f00ce120c23a82930bde47dc195832c890729a453e88c315922b4c2f88441097214044198835101e48b4a38841f25fa2b041bf80e72bb22ada149d4ef019236fc9a1806705360a4c183832d95360cb454b4293a68636fca7780c908ea120c14c8349152e03a41494483948e293c1488a5288eb2984532832d888217cc25c8474853729645368a7514f20a4622089ee82c70df4148806712760c640b18ad5153e2a3c53e84cb029a09043618845065a0c24b69859315a618c43f58a3f10764b9435a8599091d058e033837d12760c6414d84830cfa51fc196898d153a223c3608313252617ec8b281630dc2039c24794b31529120e18c8a7f0142120a18cc31914b50a6e49d806714d629642f3829b01750df6033837c8bcf29b41878a7a8af7566c0da84590601120e5468a7f151e29ac9538483111e225407392931076133c9a692e5150a18c495d8a8289972b541898a7c865b0cb41938a9e890b17bc196848523050c6652c8a6928fe297214dca7d14f61734176429180ce0df4148823b00ce1d4c1be873518e20a6c18c429185222912247ca71156e2a0ca3f8a9286fb0cbc1a8c23b11990cc6548830f15550afe697830f1ad908fe06480d928f62a920f8caa9155a297c25c95cb016907be2f88d2a816b4b9405a419d89ba4b42033c5e700ce246401b819d053e0c2c3a48d2e833b07bc34a85e70cbe019c48c803714be2a4455481e7061612e434f8a81064e12bc1988aa306a2140441987e31a6e0bdc265819d0e5645120cec23f155212e428088330f7a20dc27b867b116622bc3658721109a07c40ce82b3057e32e42d4848f0afa18c41be857b0e124b1490c469f923200dc09c8a6315120cd40b58937035a038406c81d3049216020f7c06703dd1a5601b85e700ce1d6448c86652cd2297c5488aab03ce05341869145064a23720f7c1ef123119de3a08aac85db0bb44c6466d8d961d2c941870525661ad22f3c0670bce2462332c3150cc9179e033803714be2a440f781e7029a0c2c14f85e715020c9c257830d15462aac27b865b26ad179e9dd8335047e4bd455596830d86179c43e447d8cce11f449082ac83df07bc5484665861634c232fc067047919367e5869b1fed190e8f291a68c6f0c2c14f45f5831a0ab20a4c29f062a0a2a033c14900ce1d1c3a483330d0e17d4568462f864e5b620a4c0670c5e17d40a4823b00ce0ccc3438ca718e228c401b8a7f1536297454e82e1033e0c5487241498c5e17d401b823b066623743438ca718e205245178a2b0f1228f20a4c30b0c6e12e432184b92c6621bc43887d325265a0c533832721ae0522321ca5b151a3bac31080d9150d18de5328ad10f122a2a317c23b129d17d601b92aa83ab075476245eb8e924cca2f4c4611bf5178e01b89c28b9300dca2645c7806e242a2e1c6c52e5916d63a08c128b2b1d3c4c5458f806e38622bcc7391a8d04ee09d96168717130c1c542358cc608d22b7d2e91169159e01b89548557) (q (ReplayFast.packedGroup 6 0x51c26080e7036a04fcb09810700824d1c2d080f30e820b14164832506860d1c031823f046e097211fc2d30246053cb7a823e85a7011c11f42c9825a04fc08381470982039c16285ef189e4abc9a385a11ac24d94a42816b194e4cfc26e84ed29820364074804f081618046b984851c6e0b4a162c7c702d6032406c85b518ae2e9c6d68ca0846f0a645e58d5b178d076eae2932a836b019c0968939006e05d43d99347058a06d407280ef01d6059426e84ed029e2fdc5fe959d011906d6033804104c2076c11d87b31ac203cc0da81771d9a05b20edc0bd017106d6033812d028e1254162803700c605d411d93470f66358449c80e7096201040da816d02fa148429384550bfa48b441a850102b6076c12e830b11f5076e21b85a103b603842198d3505920c2c9228f28836b019c09f810d025a051c24a803700c608ec9a3893901ce12c40798e0103663ba40da92790a3a13b45fb825f086a170422a922d106a140469a830b046e49143ef8c0a858b0b1403342d397822ef44f78bc2858b04b449c80e70f6635841628177068e4cfa162c7351ac20d1c9a387b3096204b449c936502d64cfc26e84ed01b203a4070817d17fa11546b99382853713f477489c52b3505d60ba80410ea6364c0798067025a0a6c03d808f012206cc2d0832115ca24dc162914521fe42c48f3855f0386329473d42c5858a0c54188830b19950b16497823706260c3c658429b80ce03cc0969347028e04fc26082c5029e19bc95781070ea6364c190823b2dea584c231829a858b19bc95781070ea6364c09194c1009a118c190829b8ea6364c031823b0b42206c11fc15b03b505d602080f302ea019a0edcf031f9607447f84175825a24e40b3823b1ac21ecc0b1816d01ca54e4046416d90fe1254096929d027e203496a416782fa14640bb852b0cd60a920b1cecd036a147451a85c880830104033816304c205b2094c343053d01060b180f300ce4a3413092af0d7a0104263812d09fa487c94e8b290af604a40b581650f8e053c04686690a4205ec29385fd02ce0d0c63a848d04ca33a20b3c313060e26ba094c12900cd058e03380f302c613fc0b380bd0175059e35e84c7006e0a7c0ad81670e6a00dc1a587c72e0a1af4263812d243e2ca404680ef01d6209c0d981491326067c7d0416d898e04b427e928d0d7a0104b5b8751067a03940b284ef029e048c32c89611bea1ad20b1c16300ce03cc35e812d268e04a40b58165064a053c046897b12c625ac40c895e82cf541c75f865b0cfe39ac2e4416380ce03cc096893901ce12c409689392e0a4a3435e8041268e023444c817d0a3214840bb85270a560de422a85c90bfa48b441a8d97086e03940b284dd09da10c46b9938f081103ce033832f02ea0d4206bc7410e92349205ec0b5051502ee3a08ccc81731d043a48d4c816b163c31b40a189864b82044c63124e1019e04481db011202ec0b18a8102ce2aa43578aa70cf612e445988af00ce0ed40508a91108a2aac27a80b901b202d418c8837154220b425e8f6f01ae59342fc86312c5502e60448a91154a022405d81631502059c55486af154e211455584f50482053433d84b9116222b403383b5016a0c642208833106a2a8465c9431101212f429a857f0c6218d45f694a1293e53c41ac8e8301e60f2cb6083eb017202f41c241678142058c05d8089150205b452f816716ea2aac5488313029a1b0c193859325d628cc3f59389107659d20b6c08900ce058c050816716ea2aac54880bb150209040a6831d062612fc552868108fe2a8c279816d047e0904192872306125cf48be423f96ea0c745488a81290a095c3e6416d8482053418980650e660c941848a5f0c6217c4a50917882cf02ec04480a100ce2a9c258811f154e1e6c548830715fe2aac3a5831b20a5058e0b180a1066a04e4044816702da2314552416d81122aa405d84b9014202d441a922d25fa2a9c419880f00ce01949db833502721a34220816b1166179409c82db019208fc6a2841f15464eac1bf8aa082cf0224050806700ca208a0b1c0a112020cd409c80bb0112019c555833115221b0c2fd8aa7097e058c06c816d24365b9426e8b7c82c713f409c80a10d1a022405d890115561b0c2fd8aa70aca0534033806511664edc552847f15460cd409c868d05b648740b595d903e902ee044806714dd022603380a106660a4cb1180890e8e1d24568408982ce0df414d806701420ccc14994852c46095c0b184590112553406c84dd09da05446b2816b2582126425484ab06561c64a4f94ab1cda10d4a359497295e180c1a485810175022603380a10666588c149829b06fa521412b816302ce006c16282d305ee0f5c1968089153652f471540898536019c050814d060e12f41998293290a588c23f88bf15a252dc16f867b06d2022465c85a90afa18c4a459499293d0f5e5468a8b14fe0c4c45b416781420ccc30e801b06fa0a6c0338293290a588c12b816305a64aec9368363097a1144adc811b00820efcaec84a902cd0b4e1be829b00ce028419982932c460cac196806701420cccb11829305360b4c54d94bd13f22a4a169c29b00ce028419982932c460f5c25b92e5106e20b41698ad105be4b9a1ebcab3108a2ad2196ca97158e2114562432b951a2a2c53f8a83063f57d4646416381ce047c0b1866f0212) (ReplayFast.packedGroup 6 0x104263812d133634c418e841300ba30cc14d8cf9197e2f14636831305ba1dba022c0670082022c386804501c6266407940e3808a1c34020835701c5050e28f85250bfa31ca022c08b008226643868067008a04b494e899913362162079c73f00ba050a022c1db008a022c0208d2f1a5a32fc084818b26e1011603384c703b6022c020812d133634b465f80f302125d3c67c84dd09d213bc0a78765024608dc0c280451a4e308469442379a5608dc69397171a5219446364237a9ee20cc40792971179076e11f803701c6022c0208067025a266c69693471a4e0a3406c816509ba13a427780451a5208e431887570339038e6b080e3270a019a071c04104a2038c0458d611a6608dc162808b0082019c0968e311a5a349c06c823902ca34a426e84e903b50b16020808b051b31b46978d27102e34aa128c251047e01041184251847e019c0208d6104a235c466d8c3301e64e141898bd71a1e35ac16e81090c8a565c41087d105190afe22194f284a3010411f8067011609446b08d2d01e60ce44f642518082022c2588d31283232fa11fc067098e358443f408b8082022c18d9635053d022e0458237a68e019a0d7c31d0eb2000a0b6c447088226fc8c68d58811705b4045869300ce08fc128808f120e019c045816d047e09440478041035e12e40968461046e1404419883510724a5c916885f25fa25a44b38cb3199e4a1466d86cb27c6051c6288107092211a46f284f7008a057c66942378082019c21b96392c42112406c83d10862238c4dc89b7092a08da128c067025a4a7425c8693008213f42d095d7058a1cdc22c84c125022ca49578e5904a2140441b882d057e21644c088fd15ee26da128c2510892310c68142c58082575c34985a1058a365c97282512baa46ea162c835106e48b441692fd2c0d08fe0338041011605b434982c528ae4f8c24a84c1020e1cdc11f962126e2333c6108cd0847f12e447196390a024dc441c8ccf18a2334c42f815e83b713bc02241af8d260c7411f87590006023c2d095d723cd05b6033934705ee0b6c3658067058a023c0de812d253a022c34982cf022e1cdc0868113020e00dc25c814d00822464b1a81f900060b24280883510721e44916885f289e565c234863102da25bc34d8f4082db023cad8812d253a00dc16989bb18fe009c0b681e724f206bc0ed913c85b7019c162808b0d26023c01b80410eae0b6a17bc08b0d26019c162808f006e01043ac82dbac6a000a169c4f727ce1c22167c06727c60b12164c4372c7203640b581650e4613b421842c5808208f215fc983263623fa128c4372c72588406c83d10862213430e423f860e343205bc17d02ee0a92045c23f0082022c03380b70d960afc642812d268e246449b8250857f019c0208c8513a227344e7812d066a251c9db816b267e27b466b85e5019203640148d671ac612c408484410a0220cc41a880f245a540c20f94792b2e11a41e6837f070618e211fc08b016e1b2c033874b036908de096929d0ae607d40b2814f11e61d94a608c3d0eb603c20dcd2e50892161cb0741b5825a487c34084c7268e1aec93f87d8816f022c0208067016e05dc29589d7139e500cb42947f12ce196c2e440b7808202dc6b78067190a4a9c44a883b25ca4d1c6aa40b78116019c02080b70285061606c8bf8828703cc263812d2796050c04382cf004a0d4ca7d812281e704b494e84fd083a37a420940b7898e198448d865b2e4a272c9a393cb130627644dc84b100da0ca405b408b80ce010418e80f30116019c09680410eaa1dc43ac921f13d60a6c18e818502f623f4b428943064e067c87890d50e4619245739004830b019c09680410eaa27ac394972100cd03ce15f8d95061e0c1c2638cd913aa21fa045c003011e02440c2808b0a3214844db88fd0b3e03ca0c2cd5512061684079c58723cd022e263809100f6023c75d812d09fa050c8d3833d0fb25cd40dc867f21fe46248be82b313064e02020c08b00ce0104676962301e605d63a487471a95059e21b83c51a6903ce0458067025a0104199816b19da588c06c801b01e6061433d816702ea1abc16f80e713da26bc4d1844112f105d64b1812d02d6036400d817513da332c66280e708821b5c31e810712e24ca4660418580ce04b4020833302d6036400d808b19da588c4d58d4302ea27b42208cc901ce59ec0848d97245e565a079c067025a0104199816b01b2006c0458ced01e633fc4be8cfb02ea27b42208cb101ce04249b84167825a059a045c0670082276c0a780f3030a095c096833302d6022c67696230642039411d81471c261304337826e830b019c0968041066633b4b1181679272059c0bac12d02d61ecc4b240d7861e0612020c23b0081023600580170999010603381b502ea010409680d701ca03bc075816b02ca0d0c1a384dd09da053c0ce8bf7011a153cace852b0ce2102c26084730285035e0da804101e6019c09f9613046e0b141a1834700c6035c12e830b1799035e03181b500ce04fcb0980f3255e04b40a384c100824d1c2d0823f01ae510c05c96a505150b1609f8107025a051c26080e7058a313c95793470b4235849b2948502d6329c99f84dd09da530406c80e9009e102c3008d73059222945dd8bc317d216f45e642c99c6e3d8c2f885871af90b1662e8baf1b5a32b211bc067025a)))) (q (q (ReplayFast.packedGroup 6 0x4d34443883b103e14049728467086e1104591835915862c9a092c0e30012035c03280e7008a1d3c73b8c591d220a4c318927f024a06d40f78217860e0c2c57841ef80ca49fc6fa976f000506d6004806524fe01145968df5060e0d0c0014125a69a221c6fa881f120a04fa071c0d700120494073804503b6038c079922914261abc50a41258e9e039c02280e301e65dbc09283071425049602284d3142503ce0228a2481c712c40228aff1425035e07180d7001203cc914874d006e011411d8cbb024a053c1858af304ba161417091ba829f018c8f380910b45049659e8b1716022ba41858aba81e7038c06b80e701e604940228b83167e00dc497830b029e363c170816384762baa0a7cb3f006e08ec58c88cf02c618ba092c0e701e60494361830f0962011437295c127c630a44438883119e168c41d882d2636121a092c6c3008a2cf4580850710fa1f8c3ce40f3806e0114b06823b0b4616840798b69163224bc22487df05fa0c2c8eb85cf16f211345b840f3806e011418780f30dca04fc0758c6e81e72c046de8b6681c7035c00480e324521d3401b804514462854079830b141d03ce8d382e100ed038e0738045144a011418786c3144606d45c4888502ae1ee45088a0f0b9a562206bc00901c633c462c8dc7098e1d3c01b80450f662ca411d81b3119e065c06b96f281c7038c01b865b0cd9038e3a780f28013002407180450e822d42071c00901ce053c3a487470e821cd42588045165e2e1c5c281090516038c52a8b410c5609040f78631024a1f3a0f7cb2f2d3e1ad497d93cf03c2487ca678aec829f0024045c26101790026045800901ce01145a68b51029e2c7c32086af2dce2cc450b815fac1a2d120a7c04511ae235407384b1033e1ecc0af8c292c1a020c0868b31004e053c419929710f22c2a0afc7b3169a19e446b88d5168a4b94b738833106a20dc31e880f252e48b44018b4f105611145a48b4709ee11341e8948917fa346408680eb027d022e00480e702be022c02281ef042e2cbc08486af26e22d042248231ac1a2daa10bc1ef0116085c022960d26e6091c447922d25fa2c1c14c8af0842f07bc022821716462c3c97e929b254d085eb7384490c8227bc58341ef808a07bc5c241db808a288a0afc08b001201141188b850f66076c0af8b05008a0c2c5a0803716360d04a29823b23320b84576415f808a583458d804516d64b9441c885f106a1edc582830b03ce057c10b85eb16f62dcc2f284f707a211345fe80e12c9d08c6045800901ce12c411b81ef0cf201149b98231048e523c2628091145230a444784370952041c9e341ef808a07ba11bd60d0461046658b811916cd08c602281ef046208dc224830b13de2bba11bc04503de19e4362803704624b942c1844922ca20cc41c89ef252e217c577823b13e622ec2d08b1311ea475c2268b1084632c3c14c8af883df2c5c14c8b0083b700dc02287532be208ec1a0960d0b46168406b91e6836b011418795c1144503ce01b814d008a0d2c1928a0f144a0c345084009836a03cc00480e70962011458f8b5128322d3c52a8b310ea229543159373068246bc8c3823b05ba32520dac0f3033f011450b40f38116002407384b1008a03cc5978aff170e1d4452a862b168209048b7812585ba08ec57640f381e6295436284c701ce12c4022812528fe2bcc14c8b0881e71b1426380e70962011407981852832049658e867d17e6049421b88cb22ca11045918b270122062e1c4954b1b0d0616596947f167d03ce2638b2928ae500cb6f868525420074007802501fe04d418081b681c70114513400981ce038c004803701e65c143d9804516a2131c59484b1008a23545a788d7004e053c41a92930af22bd20a7c50125ca11045a2954b169100260718037001203ce3a896e10072507434184c88013038c00484c70f662ca4b8280e7096201144778b8711e2009c187812716e60f5468c80f316f6305caa5844d030a593a079c4b10c422c12004c0e301ce03cc362814d01ce115c0a78833106a20dc3f19297104a4a4c40183c90f665c1436284b1008a4a9c00484f9098e515c9b194031bd2044c56c806d182e161c22483a4829f053c073418597fa2fbc63d414f896214040228449029e223c5cd9293030a0026022818b00120bfc4974009808a0c3c004418b967e5a0c5794185808a12c42808449029e223c5cd960d0226170c57c414fa50a4a9c5848113ac1a2c3a079c4b101e6225441d84b10a020114972844116c62de4b06830f00122ce2079c04501e620d494986c5008a4a9c58989250bda08ec9b98b1911765834b7181b915f103ce28092a708822c4a071c045142e022e0228a27008a283c033c2991421017608985f4808b0114045804113362664033812d253a216402e808b008234bc25c87490316140441c885f106e20b441a922d00ce31b44cd89991a5a4bf465f8037268e251c6938cf915ee160c33d8bc50d424c2c9f195e90c6238c424a8107021a30845cc8d292656238c2e08d2b0be2186a022c041008a022c699405d808a022c020806701c61164263812d09fa26644cd8d33253a53ac4f6841d00ba30cc340829b08f639b467c8b75046232fc5e28c6d183a34c418e8313033e043c87f80270e460e440f790fa81c7038c033804501160104699874b0d9606d2071c0670116) (q (ReplayFast.packedGroup 6 0x4961878037053e00240228b6f1446130408b8c2909662d9c1ce82bf126220d431893a281af02240338045168e2d3406b8b1f0c7e04947158b30824b011450b80090982515c65b8ade81af01140448b4d0e8a019c5a38009142e045c99a8c2901ae2d140da887681af2cc461493e3168a2bdc3c0408980ce002402280832e5601943a7936d01122dc459f8b4f1632111c3da892e81130024041874f2e562274044830f00ce04a4004972b00ca1d3c44e936d0d0212fc22c81251cee3a4462c863124fe1d9c0048da101ad0496004972b00ca1d3c44e832526da1b0c0228a13142a287497587ed099d0226022815f01061d3c004972b00ca4db4340889d097e019c22c8045168e2cc40cf8e910c5649fc45c87670b9646fc8c982b32225020e0228083169e020c0338089024a059a0dac83b057d059e0228747168e2d445988b1f0b960c4c1768b0a824b00243308083033d02260338083001212fc0228b4716a21cec0cf94572c1a2b7c5a285870b961f7a041c08901061cd400480f317ea044a044c083061e0c8414f4083811201145c38009144a1984041960d02ce20ccad58b188233284c50a947f144d022603381190112049402281b516e62d0458d84cf0482514c47041b5808a30240dc87d5166d0226044830f008a06d425b92e5024e20cc5b995ab162106d60228231008a58345b08b0f1096133a092c30f008a2c945978127123a12dc58e8b232c1a284a08cc009023201143308a27142a247450e4119801241ac044c045143a133c43e9297047d019e033811300120224260836d022e0492089c32102c607ba044c08901e5037e47688eb036a5034071408980ce0c840a4406781be019c0448045169e011400488d5231a2d1426084b909e64b942c18449106e1aa441688032586045c58f960505c62cc4a2b8ade81bf00240338089008a037c475918d16d2130427981670b06112441b86a9105a200c9618117165a0b7c1718b3f28ae2baa06fc08900ce044c00486c3061e1a4c49180450232085c0ed831f130a130425c869309e63d8446594b125ca11243f08837107218c4401885f2e964afc1ac810f0746037c1bf8b26842f4aecadc918c83b72cd44228b228233130401b8117127201e4594926d0a5204ac2d185a11a3231ba089c08900ce0c3c00484c10d26116402294572c1a16840a587530642053a044c0450112285a06fc3d1089a0ad460b9327086102260228a2500ce002402284b909e6283c2e686db1806286c25e836301bd019e03380450112044c5a6804502322e0a0a5c4fb02622794346945711110466004804511ce4634325411380ce076c044c009008a1d3cb95806518560224748811910c22354089411980121164b9582930e9e01949b68681097e0224748927f0ece39dc615863100122614430804501ae23ac089d18d04761d8206bc14d064a0114187934d110e20ec97280d70c4a1e040cc838081af2c8c1848b348113011450b80f3029a0024b958293064a1d3c032936d0d0201145098a1501120c22033c04500ce2e1403380d7001201145a688e7231a046206bc1db00cf0024033804516a22e1c4778b052d06221c513883b231a4b945b54067801201140338b4f11aa2bd42bc888710764b9450b918d1689019e0a5804500ce2bc4a3f8af3141e583457c92e52532085a033c0450846052c12e947f00ce0c2c190800901ae043c1468631253e21f444387e31076170c58492e502250a362798e0710c212fc95d826f04ae1fbc34293630a3a1ae40f1859e84bb0a6458340d789e6381c19080452cb649b490b863106824dcc46980d680cf0114033414b80125df40228a17008a283c022814b144909463a087491709058e0b1829e848f5a7c35a941d259d08fe50b8a11254e289a11bcb3f170658cc5754217960a2bd49538aee83731b049b981b883df0c841458149016a332a0dcc71527ae17bc58441b58e8e1d045c3418596462cbc5838adb0bde06e20b3d2e516d1035e0228b2d15e22c8c18a95c6817b011406b408b8b4616848dd83472351020e0c28b868013011404180bd042e002404580830e6a02f40228b1f02be067c62c8e9103de058e188828a817b020c004808b017a1d243a380451656058c07140bd81061d1c0b3800901160a4c04187351d2231640da80bd060e07ba0b3c08b010600243a380f3008a284c0b1c3072ede0a7a045c0830012022c0b18167008a085e3a48b4c82cf01146e3815e82c7022c0cf415f8e8e2d3a045c08b0105038e3a48b8281af1d24511408381ce035c04180e3033e011458f8b4d02121abc9b88b310892057a071c0090106019406b80e70e9e067c73b84c718b23a4493f8631096201146fa813f028e041c254812b2b2e1f2491688350a024b9421b83bf1689020e06b800901ce020c0714125806e1ecc9f181970965020e01b80450106371c3a6922916162d34598823b15be1a2c65d858514a1020e3d9804511ae23545a78125169a18f40b18b310cf625c45a28091185213140418a29020e043401384a90dae307caa5857d02cd058e5a68b4f2c1a2d1460185cd15e9049601b874f098e33c45948b3116162bd411d81b3062a4d0456f40e3833e035e07180d7001204940b18045042e1d34022976f047632ec0a7416381ce011464b823717062cb40848dad02c508de258804515fe) (ReplayFast.packedGroup 6 0x24fa17bc2db010605ec0bb817d060a0b841769089040e447c14f863b0dde09ba176c2e105b6020c182817705ea234a170c2db01060c140bd817702fa445c83a8265224d0b6e02288ca85b31444a54428b89b65232046c045164101ee00c807b011a04fa092c09f0012130411d8125165206ca092c083087a027c022812513fa2b6a092c045163e020c18580b50c6604948784285841e41f212ec045165902360098015011908de04190a11b1e080c89a4143806e027c487401b8b92171cb778196802708dc00984f5050a229c0a140138516019c16c89f10026149428f85170bb2006c2cd89b913aa26ec2c185cb0eb2483200dc2370026097400d42d980260114474423780120a12010ce6f0499004e0a1828505b250bc29285170bba004c11d8197046e008497a42d9850a006c292851f089a31cc2fe828b09ee229a145c01b089a14941aa83530a2e176c070840c8287050c0748c3e850b011446d40218686008211bc5250a2e0c842f080218a4a00840fe81848467466484b8203225106162c08082828b425c14291ac815b06fc87b4083923202b40448009097e11640a2835301061d4432c84f5030a00dca838ebf29c2067405b84a303624b3a0c2c919001202b40448083013e01141458af115960462044c00916ea02220a2c0ad12320024a7d8088815b02b448c828b008a002404f814515e62bc416f818504662c14a3f8af484672bc4579891905161a1c3a6832515ea0c1c12081f5ad9e35fa0c2c919013e011457982df0cf612e4004828b125e0c4c31f89790d4a17042e5897108822bec57c823715f905160228b00815b02b40228a0e81af035c03340ad923202b449780d7a5d20022056c6d501ae2462055d6c70156433c10590848157080c108915c80c30184346823280c30b2427a8459098235dc3468131015655d40fa8335015a018467382ed08ed018622c84c11aee02ac27a886505920b6c05680af03ea1c8c054952705fa5d2c1d4868d026255d403080f0815b0b6c0fa87230d1a04c405595750982219416486cb030a13d422c8d7709f6314c0588145108e549c05682fd2e9601849ef4145859213d409884c1021e11dc030814483eb1a3405581312aea1b2cb4a82c925d213d427d85ff05b249da055c2db0e96130443286cb2452061497484f508b235dc27d813105c20e440fa80ab0e46108421284f124ee0c0408182f6860313ec22c86cb09ea13c4974810f19ce549c05792610ff65d2c28a888109ea103c37b856f1232382417fc44916a502ae16d82e110ca11642608d77030a0b241c880ab0d9613d427d9217021e009c68f952707b213c405782fd2e965d64914818508b213046bb82e10722219416482db0156485c08780272a4e13ec36584f507b213c405782fd06361c2217ec6630ca61bbc1ed852e8157061422c84c11aee0e4436582c909ea219421584271c0a53d405484790156194c377852f03f216fa0faca63066a07d442042f7a4c211e2170c459098235dc164839309f61a3443393de85b7219416486cb245213d422c84c11aee1a3427d9269248e0b6c91a85f705c20eb461b42e18d9613d4346924710ca116426082c92452258416d84fb05c2178c098888b16950bb6030813e85c313d438385ab280d0b6e26089610a5e0c6c2d542d381ba03c2164c4c128ae027c90b92e902621164260810f05910b4678c8580859314743fd82c8859f0b3c83182251ff10b3e115821f1ff50b263478d8d1695067e06183d5067d025e64f8f6310ae025a0c2c4f5026254ea04fc04100ce48a404f8a55029f011412840bd817a3dcc10a9000817b08441078f78813f019c02080bd2cfa0022045cf831f4e07347d74041847601040458a0f0116019c004967d2452285c513830b013d022e033800909ea59f40cf922925d2381cb0682c9064a0d1c0c285a10b46022c0a7827721910b2609892170982043c5948d90833f0024033967d2452067c5078303142e027c513419f8686002426093df242e043c098803717ca067a162c11f07750a6eaff85471be90a6616c85fe8527434490882131fed067e09887e505a1046602282610232067a146c4f32e950096007802501fe04d212ec44f1d3d096e96e85c8847f1964004423788963602118d3d11c15085e8778f2f039641ba0f7ccbd2371076e0ed82e305ba2cf20edcb1d05c22caa0dcc26f255e0eea0dac6730d750216042957c81030204bbb4167855a03fc152415f9e3e3d020a5c683098659c2094c1bf1e41049e86491bb03963dc2092c34721fd044e24a95e2820310bc218838f24d503ce28a825a81c72ecc5db858719bd037e20488530815019e06b808900ce011406f8b711706038c25c94b5106e20b411d823681bf035c044800908b201145c180df02022cb407984c12c1a515c0a585a115d6168c3a982e3237504060049335008a289406bc06701ae049408084b9061e049c004815f09821d140228b25254618fc422888711062cdc41d882d28ae583497295cf15c504060928113001202240228a23098204940338b6f01ae0c3c0a68b2b088e11fc0938b77096e2d9cb068091089e2cf40808321290e2c02092c0d7061e02240338009008a0494094815f022e12e401b829f024e2cdc33d8c2927c62d843c082e10631057e0228a21143904a625c830f0012011499a81271439))) (q (ReplayFast.packedGroup 6 0x3fea196cb29037a00dc709808301de03a49ef81b31e320b3c034428b898e146c1e9975f065a103a0a5c4c7006e007c1a48077037a13dc14586ed0296146c1e982dd2ebe0cfc196c2830fb10b7600980eb018a35d20a5c01300ee0d2401b801f0516196432b84c716522954b5a8083087a060427b83430d0e1e940de8e1324f63c649678e9702963d74196871d065e04fc0a38b9d0256037468c816f03fe01a416e9373059e31aa197c0eb079d0cb684882f92bdd0a2e00984f7098e1c0435a86b70d9e0a0c967854b05150c760098037003e0d2403b83210df617542eb8c270012004c1a18321006e007c9c2831c86574124a6e4329a5f2364a193c1bd0622038a18fc7231c810c7634382508237046c08f804f17d90c66254849926a50c4e16e82e31a150c3e10882151f0d0c36301818484f709ec7ad90a684f709dc13d90c0861309840dc414591a6051413d8277216d0c0e26386b88603072c79c42fd88b257fc291854f294a11bc5b684a30fb109fe938969f023d09ce139913304ca448a139c27f04e6445217bc5750491085e0e995628253085c17b81c502510bde7a581c121410b861a3834305c2020a17ad081041e3eca170c2e105db0bb41018e5e85db42c41048f98846f08dc8588f99042a433a11bc2371ce247b211bc211046d0b861a3834301063ed4842820f2bed08de1078ff4823342f41078fe680ef0b841a4803700ee5ba435a83212ede046411d8e128233046411b80831cfe027c17642e185c201da176c5cf1265046603b811905c308ec14e42db873e055208cc2e1046e01dc08c82db0e6a00dc140852d2dd20e5c09f86b513d239fa16dc07704762572140c2db050245ac13a91bc85030b6c140826723210b8611b807702320d248df82e1242242741e3905d04ce464a170c28104d241743c7919285b7416c81e826920890ac601b889c80ef01dc11b4293806e33da050c5cf0b9a346a03bc0a100ee046401b832118aa322c1a487ef24c2095c31689e90e0213d464e834301d608ec5c7813f1b224bec73f40a180ee00dc9b380a0830f076475c40a180ee04640508187010604641a49655068600dc04f8257294652141284187810605bc1a18349006e09fc13e82b10026007c0418f27255e1fec14985150a3a18b49ff8d9304a22b5c38040a18232020c0b78343069201dc01b818704fe09f416d8f2701410b6e01b808305630ac4163c09f2d650ac681b82051efd061e0418349068600dc15881870642041c96b810901cd0ac6041816f0c620a04050827184e2408a050c6b5255e1fec5f092d90a2a02820c3c18704e23c9c16d4271a05608347bd4187a0463c9c84140778232020c03b81871f7e05bc132826704d209c41908083023205bc1a181ff056200dc16380090cb20b6e866820d1f2d0b1e009801f20fe3e0c81190830eda196483c811f07ce29543d28b3684e3020c08c8077030e0d247df816f04ca5954134834303fe0ac413882f521060024190811920fe020c1a496550cc6184c304907d00d208ec3ae4271813e52fa12cc25904e209f4847820722290966163820720660994818418784b218141a1818706421a1c075813f047e39fa12cc013030e1cd401b801f258e3274931804706424e14260952709ea03ac0a393cf19521bb4b4f8250830f004c01b801f06860d240c3846305f64b1c01e8c9d24c6011c0878321191611c4376823b014632a46c88e3a80ef096403b86ed064101de058834305b6020cab382e10302096401b81f911ba02bc19086fd18a613c45ce951500ed0b8625284a305aa04640418e3b2aa90b6e1a182590162046401b808306421bf43769567047607e4626800d015e0b8416d84f085c35adc7178e1504ce38b216dce3b2ac1096608c83210692096427a82b78b761c0212cc605006e2e740fc421b8d6a3f74b8c92d8829b079c6fc4119813e086c04185df087a1bec37f85c1017e00240228119088e2cc40a68a1508f25d2c083835907de58da08cc5df0df6027c00483430d0e020c21e8259020e11e496b8e7f023109662ef86fb04361bfc00483430d0e111c0228083017e10f42e08259029a373cb1b8a270f265d2c40593c484b3177c37d803728da027c12c86ff00120b6c1a18687008a020c21e834916a21d04231421b8bbe51b401b82b7055e0964bb78083087a1bec37f834900120b6c231874104350b6ea689626856f027c0228b36843701145b94191892e129c1e183fb0789007e02288d9003306441a481910436020c21e817b02ee05f404f801908c61bec1a18187003e424c89282072325007e0bd817702f20adc8c5897c8033027c00c804511a100660c8821b2ede00643a089b28033020c21e83432ede05ec0118011003e05f400c824128c60b6c194838685b70d0c041817b02ee05f4845911909fe08148bf80ed1f7508de2c7808284370c840c8c08305b6086c0bd817d046e0c4429381770a32064417082ed2112081c2ed911e8323004c0be852b0a4e05dc0118011003e05e428c82fd11a606444be82b113b9086e10d823785b605ec0bb817d068e0bdc0b1823704ee098c84942f782ee05f414f90b122fa09946c7421b85b6020c17b831102f61a1c4d985270a4217f449f821b0bde450210dc9b30a4e05e429085fd127e17bc8e3821b21f50bf60bd817d02f245c488b90e10436) (q (ReplayFast.packedGroup 6 0x7d200cc17d02ee006408b82a28083020c0de80970082021c26393631652051c9e7813f036604ac1118f4903b6049c06b818102c6541c09241638026020c7a4820f0406094468c81b501164adc2d98ef503963e9a06bc013024e020c0208087098e2ca409f9363037a06cc0a3812b279e088c04b8f4903b6058c1288d1901ae082411685b3271e4adc18142518a3257ea116cf0f20c6071483941638026049c0418041010e131c594813f26c606f40d9814702564f3c11180971e92076c3a8864f2a0e3e3400f8125107a34647c280d704c6082483941278106010404384c7165204fc9b181bd0366051c09593cf0446025c7a481db0bbe1d44364812502c6049a0edc1bf045a011c0ed8215213641b40e28f1c837f08441288f47037e3caa128c1cb038243aa116c01304a209740e2909b061e082c116907284bb004c83682150416035c116906284a3004c78e82150416035c787822d82f654d2111cd851295076e06b82111e02072c7e340d79de63e040e28f86810f035c0434175861602e2059c0b50171021e0598097010e058c09240878166025c043415f9eda3d4410a820b1dfe0c5c79c415ba1ee443410a820b1f460c5c86c414984060c02097d19f029242a2071c0e3218a080c8ab40e38422082c83e40b38166035e0208945001102ce06b80b30082025c0de80831c26049c0978edf0302038c8cf814983963d42071c1bd1c26056c07140d78166004c00f80d71bae002206bc013012e0104001807b027e007c1a38047267e06f42868c9d09824f7c0d981db02bd02ce06b80b30082020c0a4832702b7010409f80972c1a382c4a9934708a21db41848585165505260de80831242584c7968e0d064d035e0208097037a020cb7485a12b46035c09782ed046e548495b8451024a03c40c09241210904be0de85a12c1a568cb74809701060b44b748097256e1bbc184812481af06f42d084c50f965ba40208097010603b409f8a29095204ac1df87c9026e0c54092825c8167025c0de80830166035c097850d219104be0bf8211298e214c90640d7808206f40418e1301ae080c108812f0396562c429912c825f3db44298f3881af004c00f8347008204fc023933f037a384c9e7909903b604c49ef82d5098237ba059c1bd0106384c6d980d70115021e041829f0622052412e4041812e03ac07780910166021c0ba812f1cd60d1c39a81bd0446056c0208dc082b7020c0a5815b041e06d20adc1bd0106056c0e38f810412168c4a0906282b7056c7c34223837a1d44aff8ef10296056c0da8f870387071c7c041b5839a070c7ce414b829607346bc414ba0ce071c84a412f9cd604bc0a54175810e02cc04881bd0b421d4414d412f9cd606f4041808b025e02b60ad80ac825f020c6e08ef12bfe13dc1648d3f040204bc54c408b9fa63e44101883d0115052e0de85df0e361d4492e8ef1015a04bc7c88fc5037e3e8a056d19f015a42a2097c08301af0824107883d20f9021e043809101de03ac04b808301ae1604058812f065e103c2798dff06f104be041809701d603bc06b81010b0202c407280911ae604665f784308203046476040d781ae40e2059c09101de03ac04b81bd010602cc080812f1242394c19785570e0636e40a5829f061605d20a5c5a1107e2f648ac8ff10412479a097c237053e13fc08c4101907a025c07580ef069639ac041892905c102ce07780e5010e02440758097010613540598fdd0202177442893c30b6210c430841018026025c048808701de02cc7ee84c701d6040414d8df509ee14846ee8bfd1a7e1394270834d11e5040604b8091010e03bc05984c70696039407581bd0d6a1aec74884ab269e0be408094fb127213cc92482fc82034c8426386bb0956040427681650681040600986b50122131c35d934f05f23f7434e840b0bb606d429385b32e0a0ff2059c4d501ca03bc0758083046e160414f80b10b2a040408c8d73065e103c05984f30445046608c8211042a3e3a059c0ef01d60cbc20784f3076d025e00981bd006e01dc1a4801f1c26025c09380eb01de024404380e50166131c097814b065e14241db854b09e60ebc6fa840f1b161a0c270812b0959052e1a4803701060c8421e86fb14aa18ac231412f869206f401b8e13012e049c05984c7012201dc35a86bb269e0be419786fb0641049e0de812906e2049c09781cd039e3d2a097d309214102ce0098097037a00dc709801f06920d0c0418091010e168499f8321087a06042d190c8812f004c01b801f069201dc1a1831d0296025c07580ef0122021c072832f0e1602cc097801d10b2308c97c8320825f004c01b801f0ace362a059c013095604ac11684f31b15025e0a5831d037a00dc709834900ee0d0c9e7813f012e0a0c095812d025e02cc39682508167004c01b801f09d613bc385904901d2013c01385bb01650a0e0a384c1001108b6385840d0e5a308c1944097802604fc9e7801f037a03b46eb94c100f637bc09582d5145206cc2d084ff012d052e0098037003e01dc2638b29029603ac68c812b028d052e03b85670295088e61186b482970c741a48077029613ac38590492ebe03bc141813f05f25a7a0a5c013037a01dc1a4831d051657940a584c716520d0c01b801f0f4a384c04188c9195e0a4c3008181065a103c05883d503fe01a406e822d0446) (ReplayFast.packedGroup 6 0x4bc78d8149036e41f486390bb1ffe015417881f682d3020c0dc8a0d01c606fc04f955e82570384075816902d613bc24c84a909561ccc39e83c5138e04ac2ef8d7307690b9e3a7834704760f1c1a480450106061434395ff24ba0a140e1c0190373056c506414b8e9e0d1c343823b078e0d2404181b9030a177caff83d10c3a4974a448285036e052c0af41b9868e03840dc81c32a9906e60418349068e0f1c11d874f01d603845fd868700320fa42ef82512c9e0a6c17381b902ce284a1f4ca0d02b606fc36c80e287b710bc218838f871e17f21ecd01d2006080c80543d7809e2ff21abc3571f810f4e7208850879f46841068fc0879b038421743c988be03f43c543c784760d4604b806684e702c41a88272838705ac276938c836b11242208cdc83473a3c0d18eb68297052c0da820f04120e0c0e39062836b0d5c0da81c2876f3a740e38e548663127c24d845f066108b624a849900d506fe1968f49037e0eb411681c5041641b21dacee1075f0ebc105821120f50ebe8a8820321790eb6787820b1e390e968f0853f1ea50e8e7f3820922a10e5e30b837e87271ba45b643878aa6252a1c2c3851f5e08548ab4385841608247f6437da25a467c10482031f8a492c84c430f861e3892142cf67050a08241be4383a0e63e9c107912687033ac46f5820f1c790dfe7ba8f7304063dda1bec2031f210dc62ef85b11476153c2ee40e381c63b5a1b6c36d1fde3f1434c8ff086db193434b8ba8861f0c3c7e3820f21350d861058fc686af3e9c1018f8686ab190c8f2919f0d2e46921a9c0b10b7649540fc4285850a3eba05ec0bd1d8d03ce0c98195001e03ca01fc03f008e04fa1a8c201001a50f21a6c43907d10d0eaf9886283531eac0d441b982ce06e2096c6cb02590d0605b817480431d1c010413784c204da05bc0b7003d0cfe0be862901ad0a2e00f828a867b117c25a4339816e1222012c025004d0cc60358026865f0a54a6c432d9ed60cb48398211225d0cb6101820b21350cae74080011d62081c719432189ce139419083611d5909565ad87730d462c820dcc13703720954137432982060a9a193ce8b04ce388a192c04516b50c8676d8ed909e10c6e188830b197d01a6190831b047601a218ec4c727c6515c7c6430187fe21d217dc04516a90bbe22384411ab10b1e2208b56857b2ccc3578b5a856f08ec18d427fa25a46d41068fc4821f043c013418b8122131c227818a84e74c042084259808a096401b8b2084e31204b0a885a84b300dc00c8a1284af09744068026846b5ca42e942298aa61f1210dd301081107fe08693e2820b0a844a8810483fb01145ae412da76e0cd4096948502d603644fd87ef24ed07beb78802682eb0a4c35c415b8b0a288a031c08302ea018a0a6d1a10d36478204bc04503fa01a404b8e3f0aae1c0c3a6809f010600641a380eb1b72324c98c409782be07f404f8ecd012e2484034814d2c26013414a909d1d7e065c38185110a2614c42a6874d0bfa056a0afc0191419056e04183470032288c2c2815b02be07148cf91a9236a46c40f79169236e17141a7862705de0af4114841a829b04fc04b814d142507f62a994c3032e01340a6c47d001102e61858082812f09840ca81932c261454007823501ce1fbc1308193001a065428990e32c261434a618069124207f4041828117ce082c1068c0e80d302e41a4803700ee159c034892129860caa034c0770ace006405c976f0686011401b8083069210f404b81ff00d2053412b92af023e197407f94a1093236420a6c083069201dc2b381ff087a00dc12c846304e6047c138974d029901a603b856700325794300806883ff20f415b409780ee159c00c80b92ede0d0c0228083069210f401b86fb2bca180403480b103f23134208975f001a1c9451b8c2305f64b5c73f40698106025c0ff80690e1e289a05cc03701720b1c10d80b901fe006401b850d2ede020c1a4843d04af095c5c740b98436117cab380ed01d6006403b8567006e1434bb7804501060d2421e827f023e03ecba6830108c609cc0a680b8860300dc08f801f0df611bc23986530cc64cf44c385a109c20f4c06b8577141a288c17189a084ff006401b850d2ede020c1a4827f0879086e03b80c3018a006401b850d2ede007c0418349087a0a2c10d827f85f6095e73f92d70011086e01b80770186007c062828b0032159c286976f01060d2421e87ef04ae498428e86cd171e1c0410d8e7e82570314095427384e641c4841826920e509c637d8037003e0d2403b80b90baa175c149827e84b3181437d8fbf02de0964133827085fb0a7c8f64247aab60622009c013048d0ad600982b4826b004c09a42ed802639b2170c0131bad0b560098d5285a3004c3b242c98026300214dc0131a310a4e00992ce8517004c266428380265cc2131c013182d0976009937e8483004c65441f5802615aa0edc013270106ce0098bde8303004c235407d802601f20b1c0132761051e00994f48257004c99f41278026165a092c013265d045e0098b9481eb004c90c40d7802614ba013c013004d025e0418349127a595410380f4810f0bb48a28fb5041e4212020cf4f0c1e3d4200cc23b0012004c033804125d2049400c9385010e027c56e8adf1b9e2bb2043d22915ba1a1c192922916ea1d3456f808306220904574874905be))))) (q (q (q (ReplayFast.packedGroup 6 0x547424e849f05ae116401d85d3046600dc12c96e904ce3a546ea8da7056e3a62133c2a104ce0b0c6e9426784ce0acc70b42c388b200ec2e98e871b4a3a2415bc3e7073e2aba150c4590076174c15082b704ce350474342b788b200ec2e98e1d1c42366c1f3839f1a210a8622c803b0ba635046f04233aa3a127424f82d70346079c10d82b308b200ec2e98a851a8202fc6f0421b9baa085474741e79d0a08546e941a39c9608546e6403d8106377c22c803b0ba6127424882a10002086c01e909d0d7208cc1058e8f1d523ab475b869b0586079c15b81a31b560e7cba38bdb03a6392a0d1c03d1d1e377c75682b7093a124484e86b903ba068a15bc1d1056d0b0e04182a10002082c7478ddf1d5a1a6c22c803b0ba63aa469c839f056f03ac6d54233893a12446ef86b909ce135c38482a1000211647458eb11dce0bcc1e38e3084370a840008ddf0092116401d85d3056e54741198ec91d160f7c76c8db72e7e0e7c10d82f3152508ce04182330416086a15bd5a9054e40e2150c04902ee09d617480a5062e39342898e53066108ce15b84d08437377c22c803b0ba6127424f8e8f051e3aa47428ead0aae56a410b951d1b560b5c725839f05662a0a107c4d708b200ec2e984e5033b10440ce403b841e248401d420f807611649e881df02b507860f08eb1041a37620fac0372601070e6f982151dcd056e24d849108a256f20accdf31ba6379c0ac8dcc807700ec041415985661a6c69140a1893a124435c8ea91d6e3a3c7568dd91c960f9c34d81c717b900ee0ad803b052a0a8424d849103ee0f0c73584910936056c01d82a1052a07dc1e181dd093a1ae401b81590142070c10a820d1d523adc7478ead00020f9c34d82e917ba071c72541c382b600ec150829503ee070c01b8eb103ea0784174800083ef153419c41f582b600ec74e82951d163954159849d093e0b5c150849b09220f0c35c83b31db207741db8bc08143056c01d82a109ce135c01b870903860a540ac849d093e37646e98dd51bd6078400082e905ae373415980a083c3082c1048dea8077127c01d92330922126c1e184e909be12740ef800702ca0d4450c403b8076155c729403b8076070e24d84911bbe03ac1e1403b82b211640e189e70922126c0fa83c30a9a056c01b803b1d9637cc75b83e703ee3b9a01dc1c302b600dc248849b03ea0f0c0ac8261072a07840ce81df0a9a177c0fb86d52a42386c01d8ea883c3077c6e28de103c2177c36a952100771a4c01d41e188b2135c07384e70e1237ac0f08d688387124424d81f5078615340ad81590436070c0ac815b0922126c0fa83c30a9a00dc107828e843700dc1478df3041f06740fbd3c30106082400041f59cd6056c01b8159033b067404141e188b2078436e828f13cd05766f58eb102ba388a0f0c1bf07ce3b2c36e8ea8837f376436e8df2833b139c26b870908b206740f080e7037e279a0f0c28f07be08540e1cdc508ca37820dfc459017e35a418a8dd8833b389c6f9815d1d6d05a66e28df304ea374a0adc49b0922056cb7483c282b7126c24881e101de0ef20acc451093612441df8e930779052e26f849b093a127c2488007208505261ab8209070504ae1018dc8820704ac83b820f020505161078f9a825f0dfc1078ffa82573d141048102825304a41028209205104a681a820f2045040e7a28fab04063e2a02ac83d00a902b60948bea812f040c07e82a680ef02a40a3832902a5015604b808300ee177c02a801500c6021a04bc09700ee020c38d85df00aa02b44288145025e0a1403b87350e3656742ef823b025616720a2c08300ee0a7c0949283047618342ce8284815b015403b80830e6a0dc4022946d0bbe151c2a78285033a04bc27d92290d96314c2e48019015904be02a807701060a7c30683d302530bd410482031f29025e2ef80638476025a02ac0eb187604bc38d85df0032322c11d925d036e018cb11805502bd018e03b8015191608ec38d81b7025e018c094804502bd04be2ef8c5b00ee1d447ee812b83ea0022057d43d0435022e04581b116da1774374886a81171bd420385de802b00543a88066803b013c1314015803a559c00a405582b63c6a00ac34706920054af883c70476007407580e1008a015404586f50dd2020c0578233028a04ac1e9952105862b6c56c8253055a1a240ac412b847601140af801d018a0d241a383c700aa02bc0a28083046608ec07580450116006416185a12576284c21f8344815f00540228019013e324a045c01902d10156022801d01d60d1c1a480152be208ec00c83c70dde05a200ec015068e0d24af88083078e006411d801d008a015437786e903720a14ad185a117425484b1f836708a2022c0568167068a533408e80dd198d02b61628a12803b0d1c1a480152be2020c1e380190476015437786f50dd202c410088dd003a02bc0458493293e094c629408ba9a60d141dd8a1280ab061478c88dd2b4606e46d9401584760f1c1a383490e9e015400a95a31e31005646e86870256559c11d8019010636cc10095ff002a06dc50680ad011504ae46e823b038501563a783470d0e08ec1e383490106015407680e9030a177caff844d08a2092492e8285270e168a02ac74f068e1a1c11d8019078e0d24041814b05ce03ac070812b02d257fc124925d0372020c1be815f0586) (q (ReplayFast.packedGroup 6 0x16c1158e56847301a400281571fa904ee0ee816481cf06f40b2403f80d215347588eb31d71001603480eb007e377c1d2806901d63d4c07691d901a2406c02b803f01ce377c8f0813b000a00b4018904f23a2427414a8559234247ac8bb82170d360bac87c413b848608f403480d1203603ac7a9805701da476401f8ddf23c20e8403987750646074c87c855f0489039e0348ddf23c20e845c593010a1a47ac07391d1037a074c0a6803100de43e43bf855f2e9100fe03480d1203603ac7a9805701da4764855802f2342072c03787770f2e25648f5816504d209846fb827d003e08e4314904f007e044c7c680ff0276222c013829b1b3e35ca134c06902ca46840758f53215600bc068901b00ae072c03787770f2e1dd419195810312478428181d921f20916a92924f23d2537c89f4239848629bc03491a1215637dc13e8855209d05b639182fc81a3393403480e1030a03a48ec80e51ea603441cd83a123a2478402885591b69034603480e1030a0394074823901a20f040ef8165848608f2068c06901ca03840c2805101d208e40bb91d9048609a49e880d1048a4d84131816c81a3035406c80d104ba0b540b2426981d2038411c806905fa0384074870b184a090c0c2817723b23ac4220804516ae28640c58c310eb108e6034818523b209a48e8842904720054b1c426980d23f548ec835907c610341218d4e84cf0e749e881eb083109660348395073e0ddc8e842459432090e00a823980d20bf2119c069094213e475597151ae508be0348e4304063aea111c0e101d608b210dc0692186477c1019154842300c4647950900dd083e034829f0cb601145a18307164107de01186cb03c301143a38b5c813f01a41c08211042a372200dc069030a01a40ef92cd054e153400d81e119fa027c6cc401b83be4b342a684c3047a005496c86b70cfe006a01bc0371e3607dc6d88f1083ef073c4ce41f5808a28620c7c0451642063c5ad41eb892e4faa0f4c60106ba02b20f3cdf1074608541058fac83c3145428e859e83a3011419b41cd8e6a020c158829f25ea028433241c7a9be10c20e1c3f307f61e2c629803b17f906feb0182ac821f043c2608080836f3cec7d89157229a436c0a5c537029500de78d81cd006d06a67f38fe50c0e3fa20d1c08f279e0c0a08ac0590f425d12087c115021d06860228b42833b2a247a1883081ef03dc26284bd023d06562238b54832700ac037418f85c62b820bec04515c105c64558b5516a608e45ac414b873e157c0a5858a80470114117401182fa004401182a882df450c1028fd88207040c7a24165954a10ec551415d8a8a0164123404380862f220acceef075a08441018f3a81830db410480c0829305240ac912f042a3e9a0acc20906c105261e791268217052471440f386262f5416f8bbe806f071c0e88f0c806705bc13f80f30066042c29680371f4e082c7e04037841a0854893403381e605940b78031073e05640ae820d0066085486987ff224e074c3bf8037032a1444285900702d3015c038415d9f3a3e9c0e9820b1f8200dc0ca8efb03250566079816500620d3c299816f02e2157c02c974702ba5d1415781691f4e082c2d381e91f82096415d81591f6d05a6079816500b207241cf80312a1600ca0b2c16f02ca083410a912b03ea449a0b2c16f1f863e9c0fa820b079d05763d187f70b9e57f2079c16f225e3f1c104809b2342096429681f5021646cc1cf802b069e14dc07991bd053a06f40e990eb00b233bc02c855f02e65d143f982af03d6063c8b58159848609143b440f3841246840fa91b30a6e096401b863102b225740ca8193208a0a04288800b102203cc3fa82af06465d140db90ea82b30e7c10491a104b20d3c0b981bd03a643ac2af814b0b16190431a835f0fea0c8c28781eb0fe5052e1cf884f0efa3b42073c5370a6a14cc8fe40a1802a0d2a02fc667001100f622c803d01ce017c07580750141017e274849f0922126c24e84df007611642e9805f007a139426b841113ce052c003816501de01d450c414b834237846f583e11bc5017e02f8e6b2a3a00f422c8742814300f422c8aa6807b0f1c05084e9007a39aca8e814a814300f402fc04d1cd6116422f8075023900f622c845f007a017c01e84590076174c27284d702b2057414b819d02b2116401d85d3007a057414b828f014205dc0248083041609d4000415d8a0a00f20acc03d006e1412050c03d08b200ec2e9845f01420f7c14b92608143116422f805f809a0a54091403d80be3a74745803d04b20c9c134909d1dcd00f602f8e8b007a3ac40ac800102ba0ba472a8e9d0106116401d85d31d920d3c84e81c30a82189c1598bef1c9a3b8c70785610456016c0d485a51e31017e01e805f05d200040e980a102b3078404140a184b2020c4ae829d041a05a202fc45908be127c248820f009a02840ac803700bd056604180a1041e127424f82d709ca135c22c803b0ba600f420884e909ce068c0f3821b213a0acc3848159042a3aa475b8dab07ce09a46888d1b196a0e7c0fb832082b3116401d85d31bc206fc68d835b1a250286107849d093e0b5c27284d708b200ec2e9803d0822139c248852d03ba568438480831d26086c11180a10386085436e8158841f00f4119852d03ba083c2ab8e3e846700f427284d708b200ec2e984110106) (ReplayFast.packedGroup 6 0x3d2086c0f303c6043c2b183f307f610b4086410f801203cc07b86ef055a078c92886e909ee01ac58a810d81e649440418a1900d2539c07496391c1101ae00580e1044601ac95a813c820701a41ec40ff8dde031405b86e901f6101495d80ff2c060d1207dc25301fa03ea07fc2530366043407dc33d055503e604781e481ef020c05a80f881eb01a4097407580d201d2079c08309ee03cc07a80f700d20f440c280eb01c203b44c3943302b2593c1da807b249a038c42683a10c3a2d4a07bc06901ea0f440c2800909ee196c384932b0d9a03dcb7a84a929a903de034818501d628649b185c881eb01a40c28083008a03b416383b481e701a4041800909ee55dc0558eb5050d02d618581a08103130c2c6886880f70f44b30402580d2088419d8102801301a40798009004a020c03d80811c1211340f4408180d203cc03d81850dd21bbc2ea80830176009405a801f086e0eec04083d129122c54618804f028e0f6a040c069001202d403d81850dde0eec13780ff086e13dcb1c935501ee048c048804f063248c203dc069016a01ec36686e7026d01ee034807b010603b41da8009004a1d5c05a801f09ee1c246e586ad0cb2038c16e832d0c2a047c040800480f7009400486ef07ee100437485d70eae02d400f808301d60c4407a84f92912535414d849b00f6022a07ac4010dde007c07a963901f503d6034840508021ba437780c3018a0e2c26183bf01ea0e34160830881f701a413d919c81e703ec05a4001845e000205dc06900020dac104812a816b0234004c0690012005408780250106034c04380eb00060c2c0228b1e801301a400a810f004a020c0048087016a02ea004c069002a28ec08780f3004a020c2008405025a086ca218815001104b6202840100124aec5f681b5092a0f32087c01501f7020c18880f881e701a40128083002a02ac381829101a708fca21408184f209dc815820b20450096012868701061d3407c80190666284c1828a1680f701a419e80fd04d501d619b824b020500960228b2100d2020c27d86cb03ea01d427b801f00f60094079808f062203e407d818501021bbc06983fb051903ee00f82e101a501d6034810b065a03ac03a407b80f608f2069c0690e6e0a4415e408181f607d400f84f701e2020406983d1162a08f409f8cd5021e0f5a07dc1f50d9613ec03ac0c5018604fc03a828b01fa21aa040c0690baa007c2eb811703ea020c70480f1027e044c03a823d01021314b1c40818d9613ec00f84ad0102076c07d80dd1b76048c1ea80a918a501ee034807a81f301a414f800301d6021a012c4f70d9608f407c8025143103e627d8335276e04e49dd861d0fae0a62012c069047a007c27b802500f7131c141402580d2020c11e808f0d9613dc01281ab035a01ec0c293e3003e03d422e812d0d9613ec27b8061173a30b418092db05a501ee034823d035a06ac0ec808f09f6007c07680f9053604fc07e831b10d64b6c9b780a6804b08f4047868d003e052c06180c5027e01ec012414b847a1a3404781e502620b5c0a5851d0b221fecb80414b80d208f40c2808f03ca222cae2411d81fa04743339698827b03ec08e8241027a56c209dd15904123fc2073c2372ace02aa068c0691d45016e0348f9f041a435201ac21f0d21005e20b8e8c800b01a4068800502763d4c073805b23c23f5400b90ab006a406c8d08da319221dda09dc06901ce001400b818501a2406c7ea809901de47640b281d721f2090c09d40cd80d20a7a02dc069019a144402d90f903b2001400b87a70309016e034805b1ea603342a491eb002e42ac0a5879712b246820a5c06901a2406c0028fd5002e42ac02d8f5303821ddc6d1411587360f8c47c96b080b701a400b90ab01a2406c0028fd5013203bcbbc91d921f2016c08a91e880b701a4068901b2ef243e402d80ef23b203342a591d10a6200147ea8017215600d416c84150296089c8e2831f05f9052e04c80cf0f0e1fe490a41159f92090a066c069000a005c0c28eb11d66061c87c80cd037a078c7a9811502772fbc8f4411580d2034480d80051cc23f52066c0691d663ac40c390f9002e42ac7e48069019a3d4c07791d91d663ac40c390f9000a005c0c280d120363f5404c824323d215a42dc8760819b01a4068901b1d663ac40c390f9002e42ac0028fd50382033473091e8819b01a400b90ab1d663ac40c390f9038200147ea80d120361d841ca82fd2d620ae43bb91eb1d5e1e5caf5403f80b608ac727401780d23ac475980170a9a075408a90f8802f01a401f814b029a00147ea813b1ea600ac068901b00ae08e4827804d01ce05dc8f08199022a43e40e9952b002e05b48e880cd00e60e5412c842907f20ad2066c099019905b602b809902d90666034814d01a2406c09d8f5300ae039c0028fd5013215648e8816d873e5ac4066c7750f0a03320a6c415029600fe03491e902763d4c0028fd501a2406c01f90f9022a08ac2ac854d23a20b6c8f0403f80d247a407380d12036074c174803f227e47841128fa523da00545d1414b80d208e4827804d05b2180408a90f903a615d40cc829502da242208ac069000a3f5409d8f530056034480d80570472413c02680e7032e42740cd81df23d6098414a91a1029a47848bb814b0abe14d4159862723a2069c08a87a3072a20bcba085d28487))) (q (ReplayFast.packedGroup 6 0x6bc25b944b0bde2c32046c67d0e6a196c05b818b035e161c04185cf017e1c4cacf406580124de2009c009011a004c18381a08027002400983dd011a0334022806516be0a340d781b503fa0734a7d865925ae013c9fc818483fb033415f8837105a19e425d817d011e000a032c0cd011a01940fe828d8122000a0fec00907ba06bc25b82bf106e20b40da80610b122dd4599863127da07320dac1b50ee507c600481fc8027008c0f88003088e03bc00941f1801207c2046c009011909660048d2a835f00240228b52814b00240d740a38146029401d828c82fb00240be41b5872a0f741ad825903690a7e1f3839f03ed083e11f80ad03c2183c2cc828483c30024b1c41d1801240ea011c7490012008c19241cd80120c92011c73503c2008c0e686cb041e0a64934800903a1083e0f0802300121a0439a820f2d3d0a7600482fa8047002401141e18012078214cc00914310a5621a83f08527144c67241fb89e21bac5b6406980d207ea148c06920190a3e0348396829301a40a440ad80d202b2094c0690251042e034810a83cf01a40f3416f80d205ba142c06905090a36034832a82b301a40ac40bd80d202f2043c069010d0a2e034830e850f01a42b840e380d2038a141c06907690a060348ec284ff01a4186410180d20402020c069008109ee034830884f301a41aa400380d2000a13bc069153109d6034848c84df01a45c8426b80d236ca134c06919e9097e03486b284b701a432440a780d2029a12cc0692b490916034954e848701a46d4424180d23ef211fc0691c1108ee0349318847301a47c2423780d23e7a117c06920cd088e0348e34844301a46ed421b80d237620fbc0691fa507d603490f683d301a47ec41e380d243f20edc0690e09075e0348fcc83ab01a47e741bf80d240520dcc069238506d603491d4836701a47a641ad80d244e20d5c069239d069e03490f2833b01a48e6419980d21c220c2c0690e050606034870682f301a480b416d80d2474a0b3c06923b505960348f5482bf01a48f1414d80d23f5a0a5c0692039051e03491a2828b01a487d414380d240a209fc069215904f60349074827301a47c4413780d24292097c069030904b60348f12825701a47be412380d240d208ec0691f71045e0349174821f01a4733410d80d23c2207fc0691e7903ee03491d681f301a47a840f780d2467a07ac0691ead039e03490f481a701a477c40c380d2429a05dc0691e9d02e60349004816701a487240ab80d23c92050c0692031022e0348ffc811301a47bb407f80d2450203dc069227501d6034900880cf01a486a406380d244f202fc0691f510176034914280ab01a4893403780d23cca012c0691e0900760348fc0802b01a47a0401380d2477a004c01504760d4403480090026039c04140098012019a00cd15504123faa009c0670026002602a85d51e320022009c06900320a7c03387350e06020c188801300be1d24664401380d20a7c033808306220224009401980d202e414f401380d21cd43818ebf01a5004634d915e8013018c000c069010600241308011002a004c012801d016602ac000801900d20284202825309ee00dc32a86eb10d6028c02e82a3067a5bb45d8405d808e047201bc0690142005427b825b02ce02dc15682a50596580c95a82230535009603484f71d7e196c202825b055a53ec51c8976803b004c0088015001234740348687066648a411d80eb1976057c34580368027004400a80090106004c68e80690d0e0ccc00c823b037232ec142401380d2020c0088015010e002413081430165004603480090022196c07985d5003a009420294fb02ce02dc15680132c05009603484f70012004432d801d0e0a020c0fb8086803b0024008865b02ce01a400e80110e96020c0128b1503d1009600480110cb60ab40278083003a02ec12980f30dd21e2c1fd83f3016e1d2c2ea805d2912098c03d802703020544012405d80d2020c00e80110e9607a200ec0090022196c05b801101e61014a7d80090cb6175c2ea8293003a0c0c0df401d801203cc008840529f61ba432d84f70d620ab416e9602802303cc2eb800901ee1bbc374801d00ba100420280c5018601d404592bb0782024403f8011004d022e041800901e6175c07b86ef0dd2017403a80c307ee100400e84f7008a0bfc0358a190b4603e40bc82dd02a6124a03ac25308be03ec045406b80d2475c8a78203217501760fa8083047a01ac00e80f301ee1bbc2eb85d500124ba402e80f90eae0de40bc82a5162a045c17b8731059601d2035c06901061144704801d050a01ac30780ac80d703cc228801d047a024c1e083f300d60bdc0f2406b812a4b0450c401d81e603dc377800900d615a4ae2824904da059c05b82ad07a20e24a6a801d162901ae07980f70dd21bbc2ea8009010601acae280b7030203d403ac04500e901ae035823c81eb114492885d704a6031406180eb01c203fc198808a80d715b4290851d01e6494407b86e90dde175400484f7024e078c0b382ad01ea1014035829a81eb01a407980f70dde002415281670baa148428e81270ada020c0568757021e043407a8a18821f14740ce825e81eb01a4041800901e603dc3778167053601d405d92510dd2175c12984f700ba04c401395ad248603d458682cf045608940a290d481eb01a41bf83970412) (q (ReplayFast.packedGroup 6 0x155400f808502ee4c04490805103a6077c14b866729c6308c3b5800308a25794baf80a703d6067cab780b1008a04d4084823a810b007c01cc005007200a43058607020209ac1d882f9008301140e8403997de04ba014c14d042604fa00fc10f0aa203742ee80410052007c1508039009e0da496b81af073207342c182848073154406e85dd003e11640208255054200a4087808503625674a3693f9097a000c37792bd01fa041c08d93cb00724f7c13d4107897a1164974829902a2211c17681070b9104464238256821f01042a880dd2b3a1c6c09285dd10a2095400f845905424c04490856f04de01440e981df073a094c33384bd022206c408780e90152319a087c0f10752043c2558e7d03dd043e783841900c204c40b0829881bb0104014801f000215bc036c04505310106014801f054215442ef95ff29d209443e285db07f60d8c1b785af00820be4236805d0e3e021411f83c903c2098c218405d800601e491b806c8083007c2ef836f07f615443e28029054201741438165032e077c020405d803e177c1b181af06de100c1fd855129d257fc01482a101ba1c7c02e802d005e050a06ec0dd03365ca405240dd847e0e84142406d80da000a014c55127860fec92082a101e1007e1508551003e174c1bc8373001a00a402783fb08060fcc100805d835e08fc00082870742191c3e2828507320a4c0568acd021606f4038805d0137019c102823680bb00d409182e50a860a3402e4071827a00d4117401f854215441ca801f07f621441d893c32c3651449e8802901ba04e409e809b050e03a4147827500ae01c43ba8785019503762ef93c3050e0a1442883950a72073c06e812b01d2000c14786ef00ae05bc144824681bb02b4142855d050e177c1ca8129040a037402e81058dde000a06ec205039e14e4b08879f0fe2162c34d8054810b088408782050445007e1518085054215442018003054e007c06e4085810a1544151800305420376078924100021f1403c963f041e02fa042c5510546000c1b282a102ee065c0cd81df032208f4114963f01e202a403c80211e0e0214581810501b90aa6013822d160502ce00a801d00aa02cc0a386f301ed08f60ef81d302ee000c37780970552021411680d504790aa6b1d8026854f139c27184ef0725049e24d845d024e0f12151c2a10aa221442ee93c327a216c411f93e103150a862a884050ac60dec25e85df0e36567412a812501da000c64c8233017d0a363558002846708cc06042798b9e287203dc1ad073601ea138c4f7033101de03b819a84ab1bd4001424d80c60e7c0d6424b81420e7c0df41ef83de0a6211ec4c5053107f60b2816d073e057a0f9c0ab034e0e7c0fa4069878201a40d741ef826607ba0b5c39f035d02d6165816a8013002405a40f3801203ca0cac009032906d60048d98834300244e9418f80120c6a0c5c00905dd05c60048b5c827700246af413180121cc2084c0090495041e0048b9281830024ba140bf801208f205bc00919a502460048c80811b00245ab407980121d62036c0090ea90186004875680770024586403980122c8200fd301003e094c3c5401186da09e410480c1002204ea010c4c303e5007e22c803b0ba5004e004829d143200e45908013003e1cd4010817d00c206bc0368b590982515c59984f50982004c39a81af057e20dc22180791b12073203cc1af0886004c05b808280db042461040618012286401c801f02fa023c14e801300421cd459084c511162ccc0ca806d057a01845ac406d811e4f8c9e783e480c3002427a8735039a1d5c25c82df0cf61b2ca5a94c9193620d4318857d10122fb40cc935d06b217041a68b5680730024030807902fa01b450c80910006065401c81f1062a020a03cc00900c2286414e80792bd21dcc39384b1058e0232030c00914320a740d78061017e05f49f18079020e1dcc0118c2080c3008c0048a190cc20a740d7844300c102fe0048a19039a02fc97481f10e8a04c205fc009035e0a742218a190046018201cc00914324ba43b984b1053a0244046817d00da00e40e680230012024426293df166612c46cb891f106d00e69e78038811b0024af4872700462d5ca5a83cb106a2024046406d817e05c40e6406180121dcc6cb8837100612c40d78e471842041c9f1817d0b0e4f6c1d3401f8012286414e80130e6a00840308195003e02fc59981af26c64a842c384b7057e01b408388371842200c5ac83a706b253ea030c009053a28640098021032a018205fc009004228643a580be80c3002439a81bd143207340c787570b0a326c12a8061166505c60048a19012213140de873527be2ccc72281950f7504c600481cd14320a740d78171057e20dc4168af716664cd4590863f2bb9008600481f114320a7439a87550eb2111c7288681026200240be8a1911b21cd4b3981af03162d5c0108b0c8263023c9f183e5035e12dc2e88082804317c40108271049902fe004829d01224d8c39a804511b22d7c599818b16ae194458640b78012011439a85cf017e02dc0be801f166659cc0988a29035d02de0048735011e4f8c9e7810707ca06bc15f8c21106a2d6440493c529f502361f68082803f00243a5804516be002414e8447008a54cc33e829d0e6a007c1e585ed0e2d007e004804516ae002433e829d0e6a0114046801f0316) (ReplayFast.packedGroup 6 0x3b40014015802a04fa00fc0ed050500760068017000500560068137025a0054001401781da01a200ac01501da030a00ac031027a0e6c00a80e10115005602b8225013a005c3c387790055000e00e80f1003e00e40018015003a00cc045813d0132015c01480bf037a01040ec822f043a368c3ba83230f0a493ca9280cf0ab6012c09f4041817e06f400f80390006005400e80330116026402b800d026e00a4142839f035e5ac4228844f0eea437c3c28275019500ce0198039907a00a2019c003040a005401981cb00a900ce0018015003a007c147802900660f742ef810b1b461ddc3cb8959020a05ba019c003002a007400f828f040a00340d68c47005201542a2896f1b4609dc3bb85470f2e1fdc4ac818913ee05bc130827d04ca1184094823902fa047c314831d0ce10076014924100060054006801f188e02fc0de80e900d208fc0ec8033015a01c4102809b003a06b403d815c803b060c102809b035a01ec02c83e32c81000e0068003011200747a18038803b000c044800d003a00e60748068803b005400f8139046e070402c802900060224920805f001a07542a28c47006605342b0821f034a1e8c3cb8189003a256413e826503d204ac793811c8067151c42887c50ad22c54124402d90a200043e24003802a015c00681d5003e04e42a28029188e4dd401981bd00720e54228844f005a091c03985df21be000c0fb87770efe053437787f70fe215740f4835f0c82162a01cc1bd00ae15140d7839f03ee151c5668237003a01bc3ba877706461e5ca928959031205340f482650b5a15a419f811c8067007c09c801502fa072c00e402d835e151c02b80c90436088405f8187037a166411b807304da1dd4a9e814c80530054006801f188e0014014802d00d20404647839b0ffe1dfc019803902d202f2015c02b00e500e67a180bf046e06f41274033800a323c3ff877f0736084c01980bd1e8602fc11781bd1da100ce29e802b022900b600f8005025e00540168039042603a405e8057017e06f40ec822f03261dd41919525006500e6006801f000a00a400a8c47027200e41ca80e9017a015c05f81bd00e62ee43bb4039802a007c09c802d00060a2c0e5812f001a311c07480bd00ae01bc3bb879712b207a435583991e3100b6006801f04d600540028029073e06bca45812f08a248c449b8278805706f405f402983aa084c09b401f80520034015801f00d20a040ef817c803f10dc0bf801f0b8200ac10c87b710ba0054014823700b200340ea803101d202240da81f7073e07240398775019a0c8ca92861e80570054014801f005606d40068069005a03a4125402d8aa606bc0748451037e028405c93c310a20b6c03a821f029500ae00a802b003e154c014800d013200b40da8069007201040d784510006029442886ef0166017402d822b043a01fa02ec1f503c61a6c0e6405b813200ac0aa805a808300340168015003e00a412681f3043a010402dc0f700ae016a01cc015001a06d404c802d00ae00ac00f8029007206bc12681f3043a010407b805b838a01bc3ba83230f0a54940d280cf02be156c025c4150491010602b81c90c32545a01cc00d036a01a400f84510006177c3778f0a805b20f400fc0bf036a003400a8029000a007c0348003005a00e41cf80e901420a7c01881f300b206f40378775064654940fe8603053a17349f784f703e100e600a8029001a06d4002801f00d2000c01681f300b207540d5802b039203a40df806f0eea0c8ca928bef02d900b601681d5034e06ac0d780e9089e055430381bf044e05b4ab781b8805b06bc0748451089e00b41f3829c805b02240fb82372e8e181c113814d2ade075a00fc0050052005402d801f03be05f40e28148803f0034002802d002a01a400f839f035e1144a458a29008a09e2016c1d5041a06b200fc063041a07da00ac01f050e0054055802983a602fa00ac01f006e05cc14882870aa600340d9834f01a600a407f802d01ea15043138157021a53641c38339037a005403480f901d2157c012924f0f4614ec41481ed277900b6069801f050e42740ab810c8053007c1438291065e04340ab80d2803f20f40698005003e03e43038bef02c9007e10981b502590036006801f213a010200fc003003e021401c8078801b003400180bf01da012c00f80050b9a00a409d81a100f200b42a58599008a0de41708298805b001405394df050618540714029801a000c05f80e101da007c01680290de201740cf81f900010176001804b003e031c9bb8233014500b627586cb0d9e16ec1ed80f303160a0a014c04b04e2066406384f529c6516c1ba85110a26029caa585fe801b007c002802d00ba0614042812f001a018436582710332136427a80fd04d6181c019400d803e00b402e8085030a00143a580dd04e2066426c84f501fa09ac303802904fe003472094e281fb516c22d8873001a04041d5827f085a062a06ec5bb025d02160c2892100a215640ef94e303321b2c367806100420d0202ec01f000a17340f840399242077c825805c805b007c016803880672fbc014402d803e0014042813b260224840ef909d005a000c5f780a700f2114411a402d924206f49808297213a077c0e98051003e0014042813b00660a44134805b005a0164052806f2e521dd4611897508a2090430a8116810b)))) (q (q (ReplayFast.packedGroup 5 0x1c6cace86ef039a068c3a5829901b600a4005804f25ae574a005d4fb001500a6099825d00fa0192005c00b00a6047c0f282a503760b3405a4021802203bc001844f035e03a422680bf03a60e740148021031a063a014c003037a0e142c1829d0b9e06dc1048f01073e3f82010c17728da1c6c2a9885101ae2ed42548391022607ba008c0bf09f2001c0f3823f02ee07742a9800300420e249ae83c10086008c24c801904ce1bbcb128011244a238c03b40218006079c11f8553005e06bc2c181cd004600643a58029073a01441e880208053000c017802904123cda017c0fb1fca08248a7401b800e079c09780ef00360e140014021804600cc0f3869d003217543778061004205d200dd5652dd215342d081970cb6013400d4007800e11240d7402b8ba6199c98040118002077c1e083f3080a1564021803d006600540e1816303f61b2c1538081029e0042003c0bf012610dc01580070002077c1e0803107e600bc04a92c1053100be05f8093005e000a018c02b017e024c0018015006257940174031805602fc049800301c248940174007805602fc0498003006200cc21b80150162037c1b280350922127c24e849b02b6049c00381d90b66067c1984035802a02fc049800306a600c627c8253006100ce0bb817b000100c61888441016d00be220830b04b100b62ee9259156100ae00a802b017e062ca1984ed09d613941c484f9086e024c07883f5032a2d941df402b831603640ca401589ee0052008cdc300220732014cfdf1dfa3f941e0816a804b08b473e86b8803b160c0e64017913e47e200ac0450025003618a8170800b454c10190be8007000c00680051bbe005a002c003001a001400b81d9017d0016001801529be0074014801f00060054a6f801d005205640068005004a00c406880590736323c3ff877f005500a62a3802c804b04dc10381ac802b000c0068017000603b400a8853000a00940b2860b0175009600a800301da02fc4298005037a003401280290c160672014c031000a038407681d90c16039c0bc8059045600e2012c00301c203b4006816d02ce052c02b80bf037a214c1088004802b000c0068015004a059403f816d005e151400e80ed01c2059c081839b00ae02fc0d781bd03b216640398247028e096c0a281cd0eea0b7cacc4025800600340148017006e000c07680e10176009420b809d017e06f40ec803f015500a600a8003001a00bc014806901c200cc0df819d035a105c04e80bf037a076401f81a68067000c070800d00d202fc0de81d9006602e401a80748067015c01980390736105c0d79223012100e609080e6806708ac11280668053) (q (ReplayFast.packedGroup 4 0xa64099922b022100862b782308033008c00285530bba00f400a82530362567438d8125003a39ac0018011000e0064377809701e202a401380d502a50076024949304a658a2002c0110016001c01080ed01d6000c86f801d00090086005801121be02b400ec045007617c40464011aace20f405f8007002203bc0ee81008023005405f8bef000e000c008801d03be00840d482151da60d4a010c0150b762fbc001801d017e077c0088181016203a401084a104a6030413993010529008600a8352803b00441218352802300f404f400b80162fbc00880e9001602c427c8015086a126c1a94011801600442dd8007002a007407280d9248204040cc909d03a100760588118802302c407080ed038d002e05f8015001603840768bfb002200cc1e880c500020a6c057813303fe0a62008c00b01da2fec07084f9002a315462d8011007a01240138d1f2c52367c36786cb071d00460058c5b18aa02fc07080ed01d6000c0088007002a01ac1d7802110a20f4c2d6854f0d9600b40ed81af0e960072010c0ed01c203ac2198d1f08621254254804709da5bd40a082988023001c0ef8001075e496495885b10861002e05f8007001615f40ef823f025e113c2e081af00460d0c311400b817e0044226844f01d203bc0d7802300420a1409780870b06) (ReplayFast.packedGroup 3 0xe1400081af0b060734022829903a242740d140098002001400880070afa0024076812f03be006a000c0050022001c00a8001001e079c141804301c203ac0bb803d0782008c2ac9301010a091410b8253213a1b9c05181d12c5204cc154400f8002001400880ed08a203bc097802100d900060028011000e000400480ed025e077c1dc806d025e15340cb804d001e05dc16880128013079c6ef82828003001c00084511bbe079a002c011000a000473580090005001600280191cd6063c0014019800a00640c680be803300142a9819703be074c00a803d2b3a1c6c092801d0bba16c473580110016006422980e90042))) (q (ReplayFast.packedGroup 2 0x6bc00a80eb0b0e160c00b817d039a4c041ce85d30056074c012819f0591002e0038011000a00240098019000206bc00580150416160c30381cd22a6097c3004019a29e480410580fa802703b4007c009000206bc0028011000e079c0778003070a003c2c3817c801f00240028011000e079c09780ef0006) (q (ReplayFast.packedGroup 1 0xa640478003010500060008082800700340014001800e0044002800f003e003c000800b01d6000a000c0070022001400480130032003c07081770002) (ReplayFast.packedGroup 0 0x2280bf0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38274 : (runProg 6 (evenMask 217) (s38274,get4 s38274 0) p38274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h56 h72 h78 h86 h87 h88 h92 h93 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u16 (R u14 Z781 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z790 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z793 14) 16) 48)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,Z7078,(R u1 Z3 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4692,Z7833,(R (R Z1094 u87 87) u93 93)⟩,⟨Z1985,(R Z5435 u86 86),Z1985,Z1985⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6132 u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z175,Z3875,Z7420,Z175⟩,⟨Z1323,(R (R Z4992 u12 12) u32 32),Z1323,Z1323⟩,⟨(R u43 Z2212 43),(R (R Z5544 u32 32) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3031 107),Z6448,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z446 65),Z4288,Z7541,(R u65 Z446 65)⟩,⟨Z1492,(R (R Z5219 u15 15) u86 86),Z1492,Z1492⟩,⟨(R u48 (R (R Z2456 u46 46) u47 47) 48),(R Z5662 u93 93),(R u48 (R (R Z2456 u46 46) u47 47) 48),(R u48 (R (R Z2456 u46 46) u47 47) 48)⟩,⟨Z3205,Z6727,Z3205,Z3205⟩⟩,⟨⟨Z894,(R Z4474 u32 32),Z7708,Z894⟩,⟨(R u43 Z1792 43),(R Z5302 u15 15),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2635 56),Z5806,(R u56 Z2635 56),(R u56 Z2635 56)⟩,⟨Z3373,Z6932,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z7166,(R u65 Z30 65)⟩,⟨Z1162,(R (R Z4931 u12 12) u15 15),Z1162,Z1162⟩,⟨Z2028,(R (R Z5464 u32 32) u86 86),Z2028,Z2028⟩,⟨(R u56 (R Z2865 u24 24) 56),Z6214,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4070 u12 12),(R Z7452 u92 92),(R u65 Z221 65)⟩,⟨Z1353,(R (R Z5012 u12 12) u32 32),Z1353,Z1353⟩,⟨(R u107 Z2235 107),(R Z5569 u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3073,(R Z6560 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z509,(R Z4338 u86 86),Z7585,Z509⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z5237 u15 15) u32 32),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2514 113),Z5697,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3244,Z6792,Z3244,Z3244⟩⟩,⟨⟨Z957,(R Z4524 u93 93),(R Z7737 u92 92),Z957⟩,⟨Z1856,(R (R Z5329 u87 87) u93 93),Z1856,Z1856⟩,⟨(R Z2679 u120 120),Z5978,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3498,Z6953,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,Z7247,(R u65 Z63 65)⟩,⟨Z1255,(R (R (R Z4952 u12 12) u86 86) u87 87),Z1255,Z1255⟩,⟨(R u56 (R u48 Z2057 48) 56),(R Z5496 u86 86),(R u56 (R u48 Z2057 48) 56),(R u56 (R u48 Z2057 48) 56)⟩,⟨Z2962,Z6340,Z2962,Z2962⟩⟩,⟨⟨(R Z270 u8 8),(R Z4116 u12 12),Z7477,(R Z270 u8 8)⟩,⟨Z1381,(R Z5035 u12 12),Z1381,Z1381⟩,⟨(R u107 Z2272 107),(R Z5599 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3108 45),Z6618,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4380 u87 87) u93 93),Z7602,(R Z613 u80 80)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5257 u15 15),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),(R Z5732 u93 93),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u56 (R u48 Z3272 48) 56),(R Z6839 u92 92),(R u56 (R u48 Z3272 48) 56),(R u56 (R u48 Z3272 48) 56)⟩⟩,⟨⟨Z992,(R Z4563 u32 32),(R Z7768 u92 92),Z992⟩,⟨Z1886,Z5360,Z1886,Z1886⟩,⟨Z2734,Z6028,Z2734,Z2734⟩,⟨Z3542,(R Z6992 u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7292,(R u65 Z118 65)⟩,⟨Z1307,(R (R Z4972 u12 12) u87 87),Z1307,Z1307⟩,⟨Z2155,(R (R Z5522 u32 32) u87 87),Z2155,Z2155⟩,⟨Z2988,(R Z6410 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4228 u15 15),Z7513,(R u88 (R u72 Z382 72) 88)⟩,⟨Z1422,(R (R Z5198 u15 15) u32 32),Z1422,Z1422⟩,⟨(R u109 Z2319 109),Z5623,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u46 46),Z6688,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z762,Z4424,(R Z7688 u92 92),Z762⟩,⟨Z1756,(R Z5277 u15 15),Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z5768 u32 32),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3320,Z6866,Z3320,Z3320⟩⟩,⟨⟨Z1031,Z4612,Z7787,Z1031⟩,⟨Z1955,Z5402,Z1955,Z1955⟩,⟨(R Z2785 u86 86),Z6074,(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3587,Z7018,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7098,(R u1 Z18 1)⟩,⟨Z1103,Z4730,Z7839,Z1103⟩,⟨Z1990,(R Z5442 u86 86),Z1990,Z1990⟩,⟨(R u56 Z2842 56),Z6140,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u72 Z180 72),Z3879,Z7435,(R u72 Z180 72)⟩,⟨Z1327,(R Z4996 u12 12),Z1327,Z1327⟩,⟨(R u43 Z2222 43),(R (R Z5550 u32 32) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),Z6514,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4314 u86 86) u87 87),Z7552,(R u14 Z478 14)⟩,⟨Z1526,(R (R Z5223 u15 15) u87 87),Z1526,Z1526⟩,⟨(R u49 Z2496 49),(R Z5666 u32 32),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3209,Z6755,Z3209,Z3209⟩⟩,⟨⟨Z907,Z4488,Z7719,Z907⟩,⟨(R u107 Z1815 107),(R Z5314 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,Z5827,Z2648,Z2648⟩,⟨Z3388,Z6937,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7193,Z35⟩,⟨Z1166,(R (R Z4937 u12 12) u86 86),Z1166,Z1166⟩,⟨Z2038,(R (R Z5470 u32 32) u86 86),Z2038,Z2038⟩,⟨(R u113 Z2928 113),Z6298,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4078 u12 12) u93 93),Z7456,(R u65 Z231 65)⟩,⟨(R Z1357 u92 92),(R (R Z5018 u12 12) u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2239 107),(R Z5576 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3078,Z6574,Z3078,Z3078⟩⟩,⟨⟨(R u43 Z532 43),(R Z4348 u86 86),(R Z7589 u92 92),(R u43 Z532 43)⟩,⟨Z1585,(R Z5241 u15 15),Z1585,Z1585⟩,⟨(R u113 Z2518 113),(R (R Z5709 u32 32) u93 93),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3255,Z6801,Z3255,Z3255⟩⟩,⟨⟨Z962,(R Z4532 u93 93),(R Z7743 u92 92),Z962⟩,⟨Z1864,(R Z5334 u87 87),Z1864,Z1864⟩,⟨(R u49 Z2693 49),(R Z5992 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3505,Z6962,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R Z7256 u92 92),(R u65 Z67 65)⟩,⟨Z1267,(R (R (R Z4956 u12 12) u32 32) u86 86),Z1267,Z1267⟩,⟨(R u56 (R u48 Z2066 48) 56),(R Z5507 u86 86),(R u56 (R u48 Z2066 48) 56),(R u56 (R u48 Z2066 48) 56)⟩,⟨Z2970,Z6352,Z2970,Z2970⟩⟩,⟨⟨Z300,(R Z4201 u15 15),Z7482,Z300⟩,⟨Z1386,(R Z5041 u12 12),Z1386,Z1386⟩,⟨(R Z2294 u112 112),(R Z5605 u93 93),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u45 Z3125 45),Z6638,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4386 u87 87),Z7611,(R (R Z617 u80 80) u92 92)⟩,⟨(R u88 Z1666 88),(R (R Z5261 u15 15) u93 93),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2550 113),(R Z5742 u93 93),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u56 (R u48 Z3281 48) 56),(R Z6846 u92 92),(R u56 (R u48 Z3281 48) 56),(R u56 (R u48 Z3281 48) 56)⟩⟩,⟨⟨Z999,(R Z4567 u32 32),Z7774,Z999⟩,⟨Z1890,(R Z5367 u93 93),Z1890,Z1890⟩,⟨(R u56 Z2747 56),Z6042,(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3557,(R Z6999 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,Z7405,(R u65 Z130 65)⟩,⟨Z1311,(R (R Z4978 u12 12) u87 87),Z1311,Z1311⟩,⟨(R Z2177 u46 46),(R Z5529 u87 87),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2992,Z6418,Z2992,Z2992⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4244 u15 15),(R Z7526 u92 92),(R u88 (R u72 Z389 72) 88)⟩,⟨(R (R Z1436 u12 12) u32 32),(R Z5205 u15 15),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u109 Z2324 109),Z5635,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3186,Z6696,Z3186,Z3186⟩⟩,⟨⟨(R Z774 u80 80),(R Z4432 u32 32),(R Z7692 u92 92),(R Z774 u80 80)⟩,⟨Z1772,(R Z5283 u15 15),Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R Z5777 u32 32),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3325,Z6872,Z3325,Z3325⟩⟩,⟨⟨Z1045,Z4628,Z7791,Z1045⟩,⟨(R Z1964 u46 46),Z5416,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u56 Z2791 56),Z6084,(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3594,Z7024,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R Z7128 u92 92),(R u65 Z22 65)⟩,⟨Z1113,(R (R (R Z4923 u12 12) u15 15) u87 87),Z7851,Z1113⟩,⟨Z1994,(R Z5451 u86 86),Z1994,Z1994⟩,⟨(R u56 Z2848 56),Z6160,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u72 Z185 72),Z3883,Z7442,(R u72 Z185 72)⟩,⟨Z1339,(R (R (R Z5002 u12 12) u32 32) u93 93),Z1339,Z1339⟩,⟨(R u107 Z2226 107),(R Z5556 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3047,(R Z6536 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z495,(R Z4322 u86 86),Z7560,Z495⟩,⟨(R u14 Z1536 14),(R (R Z5227 u15 15) u87 87),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u113 Z2506 113),Z5672,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3232 u47 47),(R Z6783 u92 92),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z929,Z4504,Z7728,Z929⟩,⟨(R u107 Z1828 107),(R Z5318 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,Z5862,Z2664,Z2664⟩,⟨Z3452,Z6941,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7216,(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),(R (R Z4941 u12 12) u93 93),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2046,(R Z5479 u86 86),Z2046,Z2046⟩,⟨Z2946,(R Z6312 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4083 u12 12) u32 32),Z7460,(R u65 Z239 65)⟩,⟨Z1361,(R Z5023 u12 12),Z1361,Z1361⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z5587 u93 93),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3095,Z6586,Z3095,Z3095⟩⟩,⟨⟨(R u107 Z548 107),(R Z4364 u86 86),(R Z7594 u92 92),(R u107 Z548 107)⟩,⟨Z1605,(R (R Z5247 u15 15) u93 93),Z1605,Z1605⟩,⟨Z2522,(R (R Z5715 u32 32) u93 93),Z2522,Z2522⟩,⟨Z3262,(R Z6808 u92 92),Z3262,Z3262⟩⟩,⟨⟨Z982,(R Z4548 u93 93),(R Z7749 u92 92),Z982⟩,⟨Z1875,(R Z5342 u32 32),Z1875,Z1875⟩,⟨(R u113 Z2713 113),Z6006,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3521,Z6967,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,Z7263,(R u65 Z71 65)⟩,⟨Z1283,(R (R Z4960 u12 12) u86 86),Z1283,Z1283⟩,⟨(R u72 Z2088 72),(R (R Z5511 u32 32) u87 87),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2976,Z6378,Z2976,Z2976⟩⟩,⟨⟨(R u72 Z328 72),(R Z4206 u15 15),Z7488,(R u72 Z328 72)⟩,⟨(R Z1407 u92 92),(R Z5054 u12 12),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2311 45),(R Z5609 u32 32),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3143 109),Z6658,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4400 u87 87),Z7619,(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5267 u15 15) u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),(R Z5754 u32 32),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3303,Z6851,Z3303,Z3303⟩⟩,⟨⟨Z1009,(R Z4580 u32 32),Z7778,Z1009⟩,⟨(R u109 Z1918 109),(R Z5375 u32 32),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,Z6052,Z2754,Z2754⟩,⟨Z3570,Z7003,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3859,Z7412,(R (R Z163 u8 8) u12 12)⟩,⟨Z1315,(R Z4982 u12 12),Z1315,Z1315⟩,⟨Z2200,(R (R Z5534 u87 87) u93 93),Z2200,Z2200⟩,⟨Z2996,Z6430,Z2996,Z2996⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4252 u15 15),Z7531,(R (R u72 Z401 72) u80 80)⟩,⟨Z1468,(R (R Z5209 u15 15) u86 86),Z1468,Z1468⟩,⟨(R u109 Z2328 109),Z5642,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3196,Z6712,Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4447,Z7697,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1777,(R Z5290 u15 15),Z1777,Z1777⟩,⟨(R u113 Z2612 113),(R Z5788 u32 32),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3337,Z6877,Z3337,Z3337⟩⟩,⟨⟨Z1057,Z4652,Z7796,Z1057⟩,⟨Z1972,(R (R Z5422 u86 86) u87 87),Z1972,Z1972⟩,⟨(R u56 Z2797 56),Z6092,(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z3613,Z7030,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,Z7140,(R u65 Z26 65)⟩,⟨(R Z1121 u24 24),(R (R (R Z4927 u12 12) u15 15) u32 32),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2017 u47 47),(R (R Z5455 u86 86) u93 93),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u56 Z2857 56),Z6182,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4062 u12 12) u86 86),(R Z7448 u92 92),(R u1 Z195 1)⟩,⟨Z1343,(R (R Z5006 u12 12) u93 93),Z1343,Z1343⟩,⟨(R u107 Z2230 107),(R Z5563 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3065,(R Z6550 u92 92),Z3065,Z3065⟩⟩,⟨⟨Z505,(R (R Z4330 u32 32) u86 86),Z7580,Z505⟩,⟨Z1558,(R (R Z5233 u15 15) u87 87),Z1558,Z1558⟩,⟨(R u113 Z2510 113),Z5681,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3237 u47 47),Z6787,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z933,(R (R Z4514 u32 32) u93 93),(R Z7733 u92 92),Z933⟩,⟨Z1849,(R Z5324 u86 86),Z1849,Z1849⟩,⟨Z2674,Z5960,Z2674,Z2674⟩,⟨Z3491,Z6945,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R Z7238 u92 92),(R u1 Z43 1)⟩,⟨Z1174,(R Z4946 u12 12),Z1174,Z1174⟩,⟨(R u48 Z2051 48),(R Z5485 u86 86),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2956,Z6326,Z2956,Z2956⟩⟩,⟨⟨(R u14 Z256 14),(R Z4100 u12 12),Z7467,(R u14 Z256 14)⟩,⟨Z1368,(R Z5029 u12 12),Z1368,Z1368⟩,⟨(R u48 (R u43 Z2248 43) 48),Z5592,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨(R Z3102 u92 92),Z6596,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4372 u87 87),Z7598,(R u107 Z557 107)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5251 u15 15),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2526 49),(R Z5722 u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u56 Z3266 56),Z6813,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z986,(R Z4556 u32 32),(R Z7761 u92 92),Z986⟩,⟨Z1880,Z5350,Z1880,Z1880⟩,⟨(R u113 Z2720 113),Z6016,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3531,Z6983,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7285,(R u1 Z91 1)⟩,⟨(R Z1302 u93 93),(R (R Z4966 u12 12) u87 87),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5515 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2984,Z6392,Z2984,Z2984⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4214 u15 15) u32 32),Z7496,(R u72 Z335 72)⟩,⟨(R Z1411 u92 92),(R (R Z5194 u15 15) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),(R Z5615 u32 32),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3171,Z6674,Z3171,Z3171⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4416 u87 87),Z7626,(R u16 (R u14 Z683 14) 16)⟩,⟨Z1731,(R (R Z5271 u15 15) u32 32),Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R Z5761 u32 32),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6855,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4588 u32 32),Z7783,(R u88 Z1022 88)⟩,⟨(R u109 Z1931 109),Z5382,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2781 u120 120),Z6066,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3581,Z7007,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3866,Z7416,(R (R Z167 u8 8) u12 12)⟩,⟨Z1319,(R Z4988 u12 12),Z1319,Z1319⟩,⟨Z2204,(R (R Z5540 u87 87) u93 93),Z2204,Z2204⟩,⟨(R u43 Z3005 43),Z6438,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z423 1),Z4262,Z7535,(R u1 Z423 1)⟩,⟨Z1488,(R (R Z5213 u15 15) u86 86),Z1488,Z1488⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5653 u32 32) u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3200,Z6722,Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4464,Z7702,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z5296 u15 15),Z1781,Z1781⟩,⟨(R u113 Z2617 113),Z5794,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3353,Z6897,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z4684,Z7819,(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1980,(R (R Z5429 u86 86) u87 87),Z1980,Z1980⟩,⟨Z2830,Z6112,Z2830,Z2830⟩,⟨Z3635,Z7068,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,Z7079,(R u1 Z4 1)⟩,⟨Z1100,Z4722,Z7834,Z1100⟩,⟨Z1986,(R Z5437 u86 86),Z1986,Z1986⟩,⟨(R (R Z2838 u87 87) u120 120),Z6134,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z176,Z3876,Z7421,Z176⟩,⟨Z1324,(R Z4993 u12 12),Z1324,Z1324⟩,⟨(R u43 Z2213 43),(R (R Z5545 u32 32) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3033 107),(R Z6493 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z449 65),Z4302,Z7542,(R u65 Z449 65)⟩,⟨Z1519,(R (R Z5220 u15 15) u86 86),Z1519,Z1519⟩,⟨(R u49 Z2490 49),(R Z5663 u32 32),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3206,Z6730,Z3206,Z3206⟩⟩,⟨⟨Z901,(R Z4476 u32 32),Z7709,Z901⟩,⟨(R u43 Z1801 43),(R Z5310 u15 15),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u56 Z2645 56),Z5815,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3375,Z6933,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7189,(R u65 Z31 65)⟩,⟨Z1163,(R (R Z4934 u12 12) u15 15),Z1163,Z1163⟩,⟨Z2032,(R (R Z5465 u32 32) u86 86),Z2032,Z2032⟩,⟨(R u56 (R Z2866 u24 24) 56),Z6218,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4072 u12 12),Z7453,(R u65 Z225 65)⟩,⟨(R Z1354 u92 92),(R (R Z5013 u12 12) u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2236 107),(R Z5570 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3074,(R Z6566 u92 92),Z3074,Z3074⟩⟩,⟨⟨(R Z510 u78 78),(R Z4340 u86 86),Z7586,(R Z510 u78 78)⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5238 u15 15),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u113 Z2515 113),Z5705,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3246,(R Z6796 u92 92),Z3246,Z3246⟩⟩,⟨⟨Z958,(R Z4526 u93 93),(R Z7738 u92 92),Z958⟩,⟨Z1858,(R (R Z5330 u32 32) u87 87),Z1858,Z1858⟩,⟨(R Z2680 u120 120),Z5980,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3500,Z6954,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3769,(R Z7248 u92 92),(R u65 Z64 65)⟩,⟨Z1257,(R (R Z4953 u12 12) u86 86),Z1257,Z1257⟩,⟨(R u48 Z2060 48),(R Z5497 u86 86),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2963,Z6346,Z2963,Z2963⟩⟩,⟨⟨(R u72 Z277 72),(R Z4118 u12 12),Z7478,(R u72 Z277 72)⟩,⟨Z1382,(R Z5036 u12 12),Z1382,Z1382⟩,⟨(R u107 Z2276 107),(R Z5600 u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3115 45),Z6620,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4382 u32 32) u87 87),Z7603,(R (R Z614 u80 80) u92 92)⟩,⟨(R u88 Z1653 88),(R (R (R Z5258 u15 15) u32 32) u93 93),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2531 49),(R Z5735 u93 93),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u56 Z3275 56),(R Z6842 u92 92),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z993,(R Z4564 u32 32),Z7769,Z993⟩,⟨Z1887,Z5362,Z1887,Z1887⟩,⟨(R u56 Z2736 56),Z6032,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3543,(R Z6994 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,Z7398,(R u65 Z126 65)⟩,⟨Z1308,(R (R Z4973 u12 12) u87 87),Z1308,Z1308⟩,⟨Z2169,(R Z5524 u87 87),Z2169,Z2169⟩,⟨Z2989,(R Z6412 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z383 72),(R Z4230 u15 15),Z7517,(R u72 Z383 72)⟩,⟨Z1428,(R Z5199 u15 15),Z1428,Z1428⟩,⟨(R u109 Z2320 109),Z5626,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u46 46),Z6690,(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z767,(R Z4426 u93 93),(R Z7689 u92 92),Z767⟩,⟨Z1768,(R Z5278 u15 15),Z1768,Z1768⟩,⟨(R u49 Z2590 49),(R Z5771 u32 32),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3321,Z6869,Z3321,Z3321⟩⟩,⟨⟨(R u88 Z1034 88),Z4616,Z7788,(R u88 Z1034 88)⟩,⟨Z1956,Z5405,Z1956,Z1956⟩,⟨(R (R Z2786 u86 86) u120 120),Z6078,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,⟨Z3589,Z7021,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7104,(R u65 Z19 65)⟩,⟨Z1104,Z4732,Z7841,Z1104⟩,⟨Z1991,(R Z5445 u86 86),Z1991,Z1991⟩,⟨(R u56 Z2843 56),Z6148,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z181,Z3880,Z7436,Z181⟩,⟨Z1330,(R Z4999 u12 12),Z1330,Z1330⟩,⟨(R u43 Z2223 43),(R Z5551 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),Z6518,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4316 u86 86) u87 87),Z7556,(R Z483 u12 12)⟩,⟨(R u14 Z1527 14),(R (R (R Z5224 u15 15) u87 87) u93 93),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u49 Z2499 49),(R Z5669 u32 32),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3210,Z6758,Z3210,Z3210⟩⟩,⟨⟨Z908,Z4490,Z7723,Z908⟩,⟨(R u107 Z1818 107),(R Z5315 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2652,Z5842,Z2652,Z2652⟩,⟨Z3412,Z6938,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7198,(R u1 Z36 1)⟩,⟨Z1167,(R (R Z4938 u12 12) u87 87),Z1167,Z1167⟩,⟨Z2041,(R (R Z5471 u32 32) u86 86),Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z6300,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4080 u12 12) u93 93),Z7457,(R u65 Z232 65)⟩,⟨Z1358,(R (R Z5019 u12 12) u32 32),Z1358,Z1358⟩,⟨(R u107 Z2240 107),(R Z5584 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3089,Z6580,Z3089,Z3089⟩⟩,⟨⟨(R u107 Z542 107),(R Z4358 u86 86),(R Z7590 u92 92),(R u107 Z542 107)⟩,⟨Z1587,(R Z5244 u15 15),Z1587,Z1587⟩,⟨(R u113 Z2519 113),(R (R Z5710 u32 32) u93 93),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3258,Z6802,Z3258,Z3258⟩⟩,⟨⟨Z970,(R Z4542 u93 93),(R Z7745 u92 92),Z970⟩,⟨Z1866,(R Z5337 u87 87),Z1866,Z1866⟩,⟨(R u49 Z2694 49),Z5994,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3506,Z6963,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,Z7257,(R u65 Z68 65)⟩,⟨Z1275,(R (R Z4957 u12 12) u86 86),Z1275,Z1275⟩,⟨Z2076,(R Z5508 u86 86),Z2076,Z2076⟩,⟨Z2971,Z6366,Z2971,Z2971⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4202 u15 15),Z7483,(R (R Z321 u8 8) u15 15)⟩,⟨Z1397,(R Z5044 u12 12),Z1397,Z1397⟩,⟨(R u45 Z2307 45),(R Z5606 u93 93),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3134 109),Z6646,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z618,(R Z4388 u87 87),Z7612,Z618⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5262 u15 15) u93 93),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2551 113),(R Z5750 u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3291,(R Z6847 u92 92),Z3291,Z3291⟩⟩,⟨⟨Z1003,(R Z4568 u32 32),Z7775,Z1003⟩,⟨(R u45 Z1892 45),(R Z5370 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2748 56),Z6044,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3561,(R Z7000 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z3849,Z7406,Z139⟩,⟨Z1312,(R Z4979 u12 12),Z1312,Z1312⟩,⟨(R Z2178 u46 46),(R Z5531 u87 87),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2993,Z6420,Z2993,Z2993⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4246 u15 15),(R Z7527 u92 92),(R u88 (R u72 Z391 72) 88)⟩,⟨(R Z1437 u12 12),(R Z5206 u15 15),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2325 109),Z5636,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3189,Z6698,Z3189,Z3189⟩⟩,⟨⟨(R Z775 u80 80),Z4434,(R Z7693 u92 92),(R Z775 u80 80)⟩,⟨Z1773,(R Z5284 u15 15),Z1773,Z1773⟩,⟨(R u113 Z2603 113),(R Z5778 u32 32),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3326,Z6873,Z3326,Z3326⟩⟩,⟨⟨Z1046,Z4640,Z7792,Z1046⟩,⟨(R Z1965 u46 46),Z5417,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u56 Z2794 56),Z6086,(R u56 Z2794 56),(R u56 Z2794 56)⟩,⟨Z3595,Z7026,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,Z7137,(R u65 Z23 65)⟩,⟨Z1114,(R (R Z4924 u12 12) u15 15),Z1114,Z1114⟩,⟨Z1995,(R Z5452 u86 86),Z1995,Z1995⟩,⟨(R u56 Z2851 56),Z6168,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u72 Z186 72),Z3884,Z7443,(R u72 Z186 72)⟩,⟨Z1340,(R (R Z5003 u12 12) u93 93),Z1340,Z1340⟩,⟨(R u107 Z2227 107),(R Z5558 u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3052,(R Z6540 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z499,(R Z4324 u86 86),Z7563,Z499⟩,⟨(R u14 Z1538 14),(R (R Z5228 u15 15) u87 87),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u113 Z2507 113),Z5678,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u47 47),Z6784,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R Z930 u86 86),Z4506,Z7729,(R Z930 u86 86)⟩,⟨Z1833,(R Z5319 u86 86),Z1833,Z1833⟩,⟨Z2668,Z5872,Z2668,Z2668⟩,⟨Z3455,Z6942,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z7217 u92 92),(R u1 Z40 1)⟩,⟨(R Z1171 u24 24),(R (R Z4942 u12 12) u32 32),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2047,(R Z5480 u86 86),Z2047,Z2047⟩,⟨Z2947,Z6314,Z2947,Z2947⟩⟩,⟨⟨Z244,(R (R Z4084 u12 12) u32 32),Z7463,Z244⟩,⟨Z1362,(R Z5026 u12 12),Z1362,Z1362⟩,⟨(R u43 Z2244 43),(R Z5588 u32 32),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3099,Z6588,Z3099,Z3099⟩⟩,⟨⟨(R u107 Z551 107),(R Z4366 u86 86),(R Z7595 u92 92),(R u107 Z551 107)⟩,⟨Z1608,(R (R Z5248 u15 15) u32 32),Z1608,Z1608⟩,⟨(R u49 Z2523 49),(R (R Z5716 u32 32) u93 93),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3263,Z6809,Z3263,Z3263⟩⟩,⟨⟨(R Z983 u87 87),(R Z4550 u93 93),(R Z7750 u92 92),(R Z983 u87 87)⟩,⟨Z1876,Z5343,Z1876,Z1876⟩,⟨(R u113 Z2714 113),Z6010,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3524,Z6968,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3811,Z7264,Z87⟩,⟨Z1284,(R (R Z4963 u12 12) u86 86),Z1284,Z1284⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z5512 u87 87),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2978,Z6384,Z2978,Z2978⟩⟩,⟨⟨(R u72 Z330 72),(R Z4208 u15 15),(R Z7491 u92 92),(R u72 Z330 72)⟩,⟨(R Z1408 u92 92),(R Z5055 u12 12),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z5610 u32 32),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨(R u109 Z3145 109),Z6660,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4410 u87 87),Z7620,(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5268 u15 15) u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R Z5755 u32 32),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6852,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4582 u32 32),Z7779,(R u88 Z1016 88)⟩,⟨(R u109 Z1924 109),(R Z5376 u32 32),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2759,Z6058,Z2759,Z2759⟩,⟨Z3572,Z7004,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3860,(R Z7413 u92 92),(R Z164 u8 8)⟩,⟨Z1316,(R Z4983 u12 12),Z1316,Z1316⟩,⟨Z2201,(R (R Z5535 u87 87) u93 93),Z2201,Z2201⟩,⟨Z2997,Z6432,Z2997,Z2997⟩⟩,⟨⟨Z406,(R Z4254 u86 86),Z7532,Z406⟩,⟨Z1471,(R (R Z5210 u15 15) u86 86),Z1471,Z1471⟩,⟨(R u109 Z2360 109),Z5650,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3197,Z6716,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4458,Z7699,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,(R Z5291 u15 15),Z1778,Z1778⟩,⟨(R u113 Z2613 113),Z5789,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3341,Z6886,Z3341,Z3341⟩⟩,⟨⟨Z1065,Z4664,Z7805,Z1065⟩,⟨Z1975,(R (R Z5423 u86 86) u87 87),Z1975,Z1975⟩,⟨Z2807,Z6094,Z2807,Z2807⟩,⟨Z3620,Z7031,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,Z7141,(R u65 Z27 65)⟩,⟨Z1159,(R (R Z4928 u12 12) u15 15),Z1159,Z1159⟩,⟨(R Z2018 u47 47),(R (R Z5461 u86 86) u93 93),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u56 Z2861 56),Z6198,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4064 u12 12) u86 86),(R Z7449 u92 92),(R u1 Z200 1)⟩,⟨Z1350,(R (R Z5009 u12 12) u93 93),Z1350,Z1350⟩,⟨(R u107 Z2232 107),(R Z5564 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3067,(R Z6552 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4332 u32 32) u86 86),Z7582,(R Z506 u78 78)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5234 u15 15) u87 87),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2511 113),Z5685,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3238,Z6788,Z3238,Z3238⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4516 u32 32) u93 93),(R Z7734 u92 92),(R Z934 u86 86)⟩,⟨Z1850,(R Z5325 u86 86),Z1850,Z1850⟩,⟨(R Z2675 u120 120),Z5962,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3493,Z6946,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z7239,(R u1 Z44 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z4949 u12 12),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u56 Z2052 56),(R Z5491 u86 86),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2957,Z6332,Z2957,Z2957⟩⟩,⟨⟨(R u14 Z264 14),(R Z4110 u12 12),Z7474,(R u14 Z264 14)⟩,⟨Z1369,(R Z5030 u12 12),Z1369,Z1369⟩,⟨(R u43 Z2250 43),Z5595,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3103 u92 92),Z6598,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4374 u87 87),Z7599,(R u107 Z558 107)⟩,⟨(R Z1621 u93 93),(R Z5252 u15 15),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2527 49),(R Z5723 u93 93),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u48 Z3267 48),Z6814,(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4560 u32 32),(R Z7762 u92 92),(R Z988 u87 87)⟩,⟨Z1882,Z5351,Z1882,Z1882⟩,⟨(R u113 Z2725 113),Z6020,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3533,Z6984,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,Z7288,(R u1 Z100 1)⟩,⟨Z1304,(R (R Z4967 u12 12) u87 87),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5518 u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2985,Z6398,Z2985,Z2985⟩⟩,⟨⟨Z341,(R (R Z4216 u15 15) u32 32),Z7497,Z341⟩,⟨Z1412,(R Z5195 u15 15),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z5616 u32 32),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3173,Z6676,Z3173,Z3173⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4418 u87 87),Z7627,(R u16 (R u14 Z685 14) 16)⟩,⟨Z1742,(R (R Z5274 u15 15) u32 32),Z1742,Z1742⟩,⟨Z2575,(R Z5762 u32 32),Z2575,Z2575⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩,⟨⟨Z1025,Z4596,Z7784,Z1025⟩,⟨(R u109 Z1936 109),Z5387,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2782 u86 86) u120 120),Z6068,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,⟨Z3582,Z7008,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3868,Z7417,(R u72 Z172 72)⟩,⟨Z1320,(R Z4989 u12 12),Z1320,Z1320⟩,⟨Z2205,(R (R Z5541 u87 87) u93 93),Z2205,Z2205⟩,⟨(R u43 Z3009 43),Z6440,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4270 u93 93),Z7536,(R u65 Z434 65)⟩,⟨Z1489,(R (R Z5214 u15 15) u86 86),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5656 u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3202,Z6724,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4466,Z7703,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R Z5297 u15 15),Z1782,Z1782⟩,⟨Z2626,Z5796,Z2626,Z2626⟩,⟨Z3355,Z6902,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z4686,Z7822,(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1981,(R (R Z5430 u86 86) u87 87),Z1981,Z1981⟩,⟨(R Z2834 u120 120),Z6116,(R Z2834 u120 120),(R Z2834 u120 120)⟩,⟨Z3637,Z7069,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7086,(R u1 Z5 1)⟩,⟨Z1101,Z4724,Z7836,Z1101⟩,⟨Z1988,(R Z5440 u86 86),Z1988,Z1988⟩,⟨(R Z2839 u87 87),Z6136,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z177,Z3877,Z7422,Z177⟩,⟨Z1325,(R Z4994 u12 12),Z1325,Z1325⟩,⟨(R u43 Z2214 43),(R (R Z5548 u32 32) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3035 107),Z6498,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z455,Z4304,Z7543,Z455⟩,⟨Z1524,(R (R Z5221 u15 15) u86 86),Z1524,Z1524⟩,⟨(R u49 Z2493 49),(R Z5664 u32 32),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3207,Z6739,Z3207,Z3207⟩⟩,⟨⟨Z904,Z4480,Z7710,Z904⟩,⟨(R u43 Z1802 43),(R Z5311 u15 15),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u56 Z2646 56),Z5825,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3382,Z6935,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7191,(R u65 Z32 65)⟩,⟨Z1164,(R (R Z4935 u12 12) u15 15),Z1164,Z1164⟩,⟨Z2034,(R (R Z5466 u32 32) u86 86),Z2034,Z2034⟩,⟨(R u49 Z2898 49),Z6222,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4074 u12 12),Z7454,(R u65 Z226 65)⟩,⟨(R Z1355 u92 92),(R (R Z5014 u12 12) u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2237 107),(R Z5574 u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3075,(R Z6568 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R Z511 u78 78),(R Z4344 u86 86),Z7587,(R Z511 u78 78)⟩,⟨Z1572,(R Z5239 u15 15),Z1572,Z1572⟩,⟨(R u113 Z2516 113),Z5706,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3250,Z6797,Z3250,Z3250⟩⟩,⟨⟨Z959,(R Z4528 u93 93),(R Z7739 u92 92),Z959⟩,⟨Z1862,(R Z5332 u87 87),Z1862,Z1862⟩,⟨Z2681,Z5986,Z2681,Z2681⟩,⟨Z3501,Z6960,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R Z7253 u92 92),(R u65 Z65 65)⟩,⟨Z1258,(R (R Z4954 u12 12) u86 86),Z1258,Z1258⟩,⟨(R u56 Z2061 56),(R Z5498 u86 86),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2965,Z6348,Z2965,Z2965⟩⟩,⟨⟨(R u72 Z286 72),(R Z4120 u12 12),Z7479,(R u72 Z286 72)⟩,⟨Z1383,(R Z5039 u12 12),Z1383,Z1383⟩,⟨(R u107 Z2277 107),(R Z5601 u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3121 45),Z6628,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4383 u32 32) u87 87),Z7604,(R Z615 u92 92)⟩,⟨Z1655,(R (R Z5259 u15 15) u93 93),Z1655,Z1655⟩,⟨(R u49 Z2532 49),(R Z5740 u93 93),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u48 Z3276 48),(R Z6843 u92 92),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩,⟨⟨Z997,(R Z4565 u32 32),Z7772,Z997⟩,⟨Z1888,(R (R Z5363 u32 32) u93 93),Z1888,Z1888⟩,⟨(R u56 Z2738 56),Z6034,(R u56 Z2738 56),(R u56 Z2738 56)⟩,⟨Z3553,(R Z6996 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R Z7401 u92 92),(R u65 Z127 65)⟩,⟨Z1309,(R (R Z4976 u12 12) u87 87),Z1309,Z1309⟩,⟨Z2175,(R Z5525 u87 87),Z2175,Z2175⟩,⟨Z2990,Z6414,Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4232 u15 15),(R Z7522 u92 92),(R u88 (R u72 Z385 72) 88)⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z5201 u15 15),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u109 Z2322 109),Z5629,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3184 u46 46),Z6692,(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4428 u93 93),(R Z7690 u92 92),(R Z772 u80 80)⟩,⟨Z1770,(R Z5279 u15 15),Z1770,Z1770⟩,⟨(R u49 Z2591 49),(R Z5773 u32 32),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3322,Z6870,Z3322,Z3322⟩⟩,⟨⟨(R Z1039 u92 92),Z4620,Z7789,(R Z1039 u92 92)⟩,⟨Z1959,Z5407,Z1959,Z1959⟩,⟨Z2787,Z6080,Z2787,Z2787⟩,⟨Z3591,Z7022,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7118 u92 92),(R u65 Z20 65)⟩,⟨Z1105,(R (R Z4921 u12 12) u15 15),Z7845,Z1105⟩,⟨Z1992,(R Z5446 u86 86),Z1992,Z1992⟩,⟨(R u56 Z2845 56),Z6152,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z182,Z3881,Z7439,Z182⟩,⟨Z1333,(R Z5000 u12 12),Z1333,Z1333⟩,⟨(R u43 Z2224 43),(R Z5552 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),Z6530,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z488,(R Z4318 u86 86),Z7557,Z488⟩,⟨Z1528,(R (R (R Z5225 u15 15) u32 32) u87 87),Z1528,Z1528⟩,⟨(R u49 Z2502 49),(R Z5670 u32 32),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3211,Z6779,Z3211,Z3211⟩⟩,⟨⟨Z923,Z4492,Z7725,Z923⟩,⟨(R u107 Z1819 107),(R (R Z5316 u86 86) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2662,Z5860,Z2662,Z2662⟩,⟨Z3413,Z6939,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7200,(R u1 Z37 1)⟩,⟨Z1168,(R Z4939 u12 12),Z1168,Z1168⟩,⟨Z2043,(R Z5473 u86 86),Z2043,Z2043⟩,⟨(R u113 Z2937 113),Z6306,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4081 u12 12) u32 32),Z7458,(R u65 Z233 65)⟩,⟨(R Z1359 u92 92),(R (R Z5020 u12 12) u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2241 107),(R Z5585 u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3090,Z6582,Z3090,Z3090⟩⟩,⟨⟨(R u107 Z545 107),(R Z4360 u86 86),(R Z7592 u92 92),(R u107 Z545 107)⟩,⟨Z1590,(R Z5245 u15 15),Z1590,Z1590⟩,⟨(R u113 Z2520 113),(R (R Z5711 u32 32) u93 93),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3260,Z6803,Z3260,Z3260⟩⟩,⟨⟨Z971,(R Z4544 u93 93),(R Z7746 u92 92),Z971⟩,⟨Z1867,(R Z5338 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z5996,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3517,Z6965,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,Z7260,(R u65 Z69 65)⟩,⟨Z1276,(R (R Z4958 u12 12) u86 86),Z1276,Z1276⟩,⟨(R u72 Z2079 72),(R Z5509 u87 87),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2972,Z6368,Z2972,Z2972⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R Z4203 u15 15),Z7484,(R (R Z322 u8 8) u15 15)⟩,⟨Z1400,(R Z5045 u12 12),Z1400,Z1400⟩,⟨(R u45 Z2309 45),(R Z5607 u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3137 109),Z6650,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4396 u87 87),Z7614,(R u45 (R u14 Z628 14) 45)⟩,⟨Z1678,(R (R Z5265 u15 15) u93 93),Z1678,Z1678⟩,⟨(R u113 Z2552 113),(R Z5751 u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3294,Z6849,Z3294,Z3294⟩⟩,⟨⟨Z1004,(R Z4577 u32 32),Z7776,Z1004⟩,⟨(R u45 Z1904 45),(R Z5372 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2749 56),Z6046,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3566,Z7001,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7407,Z141⟩,⟨Z1313,(R (R Z4980 u12 12) u93 93),Z1313,Z1313⟩,⟨Z2196,(R (R (R Z5532 u32 32) u87 87) u93 93),Z2196,Z2196⟩,⟨Z2994,Z6422,Z2994,Z2994⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4248 u15 15),(R Z7529 u92 92),(R u88 (R u72 Z395 72) 88)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z5207 u15 15),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u109 Z2326 109),Z5640,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3191,Z6700,Z3191,Z3191⟩⟩,⟨⟨Z776,Z4444,(R Z7695 u92 92),Z776⟩,⟨Z1774,(R Z5286 u15 15),Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R Z5786 u32 32),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3328,Z6874,Z3328,Z3328⟩⟩,⟨⟨Z1051,Z4644,Z7793,Z1051⟩,⟨(R Z1967 u46 46),(R (R (R Z5420 u86 86) u87 87) u93 93),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u56 Z2795 56),Z6088,(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3596,Z7027,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7138,(R u65 Z24 65)⟩,⟨Z1115,(R (R Z4925 u12 12) u15 15),Z1115,Z1115⟩,⟨Z1996,(R Z5453 u86 86),Z1996,Z1996⟩,⟨(R u56 Z2852 56),Z6174,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z187,Z3885,(R Z7444 u92 92),Z187⟩,⟨Z1341,(R (R Z5004 u12 12) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R Z5559 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3056,(R Z6542 u92 92),Z3056,Z3056⟩⟩,⟨⟨Z500,(R (R Z4326 u86 86) u93 93),(R Z7578 u92 92),Z500⟩,⟨(R u14 Z1539 14),(R (R Z5229 u15 15) u87 87),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u113 Z2508 113),Z5679,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u47 47),Z6785,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R Z931 u86 86),Z4510,Z7731,(R Z931 u86 86)⟩,⟨Z1837,(R Z5320 u86 86),Z1837,Z1837⟩,⟨Z2669,Z5954,Z2669,Z2669⟩,⟨Z3488,Z6943,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,Z7218,(R u1 Z41 1)⟩,⟨(R Z1172 u24 24),(R Z4943 u12 12),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2048,(R Z5481 u86 86),Z2048,Z2048⟩,⟨Z2950,Z6316,Z2950,Z2950⟩⟩,⟨⟨Z247,(R Z4096 u12 12),Z7464,Z247⟩,⟨Z1363,(R Z5027 u12 12),Z1363,Z1363⟩,⟨(R u43 Z2245 43),Z5590,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3100 u92 92),Z6592,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4368 u86 86),(R Z7596 u92 92),(R u107 Z554 107)⟩,⟨Z1617,(R Z5249 u15 15),Z1617,Z1617⟩,⟨(R u49 Z2524 49),(R Z5718 u93 93),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6811,Z3264,Z3264⟩⟩,⟨⟨(R Z984 u87 87),(R Z4552 u93 93),(R Z7759 u92 92),(R Z984 u87 87)⟩,⟨Z1877,Z5346,Z1877,Z1877⟩,⟨(R u113 Z2718 113),Z6012,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3527,Z6970,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7270,Z88⟩,⟨Z1296,(R (R Z4964 u12 12) u86 86),Z1296,Z1296⟩,⟨Z2102,(R Z5513 u87 87),Z2102,Z2102⟩,⟨Z2979,Z6386,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4210 u15 15) u93 93),Z7492,(R u72 Z331 72)⟩,⟨(R Z1409 u92 92),(R Z5056 u12 12),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5611 u32 32),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z6662,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),(R Z4412 u87 87),Z7622,(R u16 (R u14 Z673 14) 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5269 u15 15) u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R Z5758 u32 32),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3314 u112 112) u120 120),Z6853,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z1019,(R Z4584 u32 32),Z7781,Z1019⟩,⟨(R u109 Z1925 109),(R Z5379 u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2768,(R Z6062 u92 92),Z2768,Z2768⟩,⟨Z3574,Z7005,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3861,Z7414,(R Z165 u12 12)⟩,⟨Z1317,(R Z4984 u12 12),Z1317,Z1317⟩,⟨Z2202,(R (R Z5536 u87 87) u93 93),Z2202,Z2202⟩,⟨Z2998,Z6434,Z2998,Z2998⟩⟩,⟨⟨(R u1 Z414 1),(R Z4256 u86 86),Z7533,(R u1 Z414 1)⟩,⟨Z1477,(R (R (R Z5211 u15 15) u86 86) u93 93),Z1477,Z1477⟩,⟨(R u109 Z2361 109),Z5651,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3198,Z6718,Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4460,Z7700,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,(R Z5292 u15 15),Z1779,Z1779⟩,⟨(R u113 Z2614 113),Z5790,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3351,Z6888,Z3351,Z3351⟩⟩,⟨⟨Z1067,Z4668,Z7807,Z1067⟩,⟨Z1976,(R (R Z5424 u86 86) u87 87),Z1976,Z1976⟩,⟨Z2813,Z6098,Z2813,Z2813⟩,⟨Z3632,Z7033,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,Z7142,(R u65 Z28 65)⟩,⟨Z1160,(R (R Z4929 u12 12) u15 15),Z1160,Z1160⟩,⟨(R Z2020 u47 47),(R (R Z5462 u86 86) u93 93),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u56 (R Z2862 u24 24) 56),Z6206,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4066 u12 12) u87 87),(R Z7450 u92 92),(R u1 Z206 1)⟩,⟨Z1351,(R (R Z5010 u12 12) u93 93),Z1351,Z1351⟩,⟨(R u107 Z2233 107),(R Z5565 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3068,(R Z6554 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R Z507 u78 78),(R Z4334 u86 86),Z7583,(R Z507 u78 78)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5235 u15 15),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2512 113),Z5695,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3239,Z6789,Z3239,Z3239⟩⟩,⟨⟨Z936,(R Z4520 u93 93),(R Z7735 u92 92),Z936⟩,⟨Z1851,(R Z5326 u86 86),Z1851,Z1851⟩,⟨(R Z2676 u120 120),Z5970,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3495,(R Z6949 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z7244,(R u1 Z45 1)⟩,⟨(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120),(R Z4950 u12 12),(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120),(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120)⟩,⟨(R u48 Z2054 48),(R Z5492 u86 86),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2958,Z6334,Z2958,Z2958⟩⟩,⟨⟨(R u14 Z265 14),(R Z4112 u12 12),Z7475,(R u14 Z265 14)⟩,⟨Z1371,(R Z5033 u12 12),Z1371,Z1371⟩,⟨(R u107 Z2270 107),Z5596,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3104 u92 92),Z6600,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z593,(R Z4376 u87 87),Z7600,Z593⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5255 u15 15),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2528 49),(R Z5724 u93 93),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u56 Z3269 56),Z6830,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z989,(R Z4561 u32 32),(R Z7764 u92 92),Z989⟩,⟨Z1884,(R Z5352 u93 93),Z1884,Z1884⟩,⟨(R u113 Z2726 113),Z6022,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3536,Z6986,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,Z7289,(R u65 Z115 65)⟩,⟨(R Z1305 u93 93),(R (R (R Z4968 u12 12) u87 87) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5520 u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2986,Z6400,Z2986,Z2986⟩⟩,⟨⟨(R Z352 u87 87),(R Z4220 u15 15),Z7498,(R Z352 u87 87)⟩,⟨Z1415,(R Z5196 u15 15),Z1415,Z1415⟩,⟨(R u109 Z2317 109),Z5618,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3176,Z6680,Z3176,Z3176⟩⟩,⟨⟨(R u14 Z688 14),(R Z4420 u87 87),Z7629,(R u14 Z688 14)⟩,⟨Z1754,(R (R Z5275 u15 15) u32 32),Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R Z5765 u32 32),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩,⟨⟨(R u88 Z1027 88),Z4600,Z7785,(R u88 Z1027 88)⟩,⟨Z1943,Z5394,Z1943,Z1943⟩,⟨(R (R Z2783 u86 86) u120 120),Z6070,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,⟨Z3585,Z7012,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3873,Z7418,(R u72 Z173 72)⟩,⟨Z1321,(R Z4990 u12 12),Z1321,Z1321⟩,⟨Z2206,(R (R Z5542 u32 32) u87 87),Z2206,Z2206⟩,⟨(R u43 Z3018 43),Z6442,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4274 u32 32),Z7537,(R u65 Z437 65)⟩,⟨Z1490,(R (R Z5215 u15 15) u86 86),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5657 u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3203,Z6725,Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4470 u93 93),Z7704,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R Z5300 u15 15),Z1784,Z1784⟩,⟨Z2628,Z5801,Z2628,Z2628⟩,⟨Z3357,Z6908,Z3357,Z3357⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z4688,Z7828,(R (R Z1091 u86 86) u87 87)⟩,⟨Z1982,(R (R Z5433 u32 32) u86 86),Z1982,Z1982⟩,⟨(R (R Z2835 u87 87) u120 120),Z6118,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,⟨Z3639,Z7073,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R Z7097 u92 92),(R u1 Z9 1)⟩,⟨Z1102,Z4728,Z7838,Z1102⟩,⟨Z1989,(R Z5441 u86 86),Z1989,Z1989⟩,⟨(R u56 Z2841 56),Z6138,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z178 72),Z3878,(R Z7434 u92 92),(R u72 Z178 72)⟩,⟨Z1326,(R Z4995 u12 12),Z1326,Z1326⟩,⟨(R u43 Z2216 43),(R (R Z5549 u32 32) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3037 107),Z6506,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z459,Z4312,Z7545,Z459⟩,⟨(R u14 Z1525 14),(R (R Z5222 u15 15) u87 87),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u49 Z2495 49),(R Z5665 u32 32),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3208,Z6742,Z3208,Z3208⟩⟩,⟨⟨Z906,Z4484,Z7711,Z906⟩,⟨(R u43 Z1804 43),(R Z5312 u15 15),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u56 Z2647 56),Z5826,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3385,(R Z6936 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7192 u92 92),(R u65 Z34 65)⟩,⟨Z1165,(R (R Z4936 u12 12) u15 15),Z1165,Z1165⟩,⟨Z2035,(R (R Z5467 u32 32) u86 86),Z2035,Z2035⟩,⟨(R u49 Z2902 49),Z6226,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4076 u12 12),Z7455,(R u65 Z227 65)⟩,⟨(R Z1356 u92 92),(R (R Z5015 u12 12) u32 32),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2238 107),(R Z5575 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3077,Z6572,Z3077,Z3077⟩⟩,⟨⟨Z512,(R Z4346 u86 86),(R Z7588 u92 92),Z512⟩,⟨Z1583,(R Z5240 u15 15),Z1583,Z1583⟩,⟨(R u113 Z2517 113),(R (R Z5708 u32 32) u93 93),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3252,Z6800,Z3252,Z3252⟩⟩,⟨⟨Z960,(R Z4530 u93 93),(R Z7740 u92 92),Z960⟩,⟨Z1863,(R Z5333 u87 87),Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R Z5990 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3503,(R Z6961 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R Z7255 u92 92),(R u65 Z66 65)⟩,⟨Z1266,(R (R (R Z4955 u12 12) u86 86) u93 93),Z1266,Z1266⟩,⟨(R u56 (R u48 Z2063 48) 56),(R Z5506 u86 86),(R u56 (R u48 Z2063 48) 56),(R u56 (R u48 Z2063 48) 56)⟩,⟨Z2968,Z6350,Z2968,Z2968⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4200 u15 15) u87 87),Z7480,(R (R Z298 u78 78) u86 86)⟩,⟨Z1385,(R Z5040 u12 12),Z1385,Z1385⟩,⟨(R u107 Z2278 107),(R Z5602 u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3124 45),Z6630,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4384 u32 32) u87 87),Z7608,(R (R Z616 u80 80) u92 92)⟩,⟨(R u88 Z1660 88),(R (R Z5260 u15 15) u93 93),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2549 113),(R Z5741 u93 93),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u56 (R u48 Z3278 48) 56),(R Z6844 u92 92),(R u56 (R u48 Z3278 48) 56),(R u56 (R u48 Z3278 48) 56)⟩⟩,⟨⟨Z998,(R Z4566 u32 32),Z7773,Z998⟩,⟨Z1889,(R Z5364 u93 93),Z1889,Z1889⟩,⟨(R u56 Z2745 56),Z6036,(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3555,(R Z6997 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,Z7402,(R u65 Z128 65)⟩,⟨Z1310,(R (R Z4977 u12 12) u87 87),Z1310,Z1310⟩,⟨(R Z2176 u46 46),(R Z5526 u87 87),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2991,Z6416,Z2991,Z2991⟩⟩,⟨⟨(R u72 Z386 72),(R Z4242 u15 15),(R Z7523 u92 92),(R u72 Z386 72)⟩,⟨(R Z1435 u32 32),(R Z5202 u15 15),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u109 Z2323 109),Z5632,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3185,Z6694,Z3185,Z3185⟩⟩,⟨⟨(R Z773 u80 80),(R Z4430 u32 32),(R Z7691 u92 92),(R Z773 u80 80)⟩,⟨Z1771,(R Z5282 u15 15),Z1771,Z1771⟩,⟨Z2600,(R Z5776 u32 32),Z2600,Z2600⟩,⟨Z3324,Z6871,Z3324,Z3324⟩⟩,⟨⟨Z1044,Z4626,Z7790,Z1044⟩,⟨Z1962,Z5415,Z1962,Z1962⟩,⟨(R u56 Z2790 56),Z6082,(R u56 Z2790 56),(R u56 Z2790 56)⟩,⟨Z3593,Z7023,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z7119,(R u65 Z21 65)⟩,⟨Z1112,(R (R (R Z4922 u12 12) u15 15) u86 86),Z7847,Z1112⟩,⟨Z1993,(R Z5448 u86 86),Z1993,Z1993⟩,⟨(R u56 Z2846 56),Z6154,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z184 72),Z3882,Z7440,(R u72 Z184 72)⟩,⟨Z1338,(R Z5001 u12 12),Z1338,Z1338⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5553 u87 87),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u107 Z3045 107),(R Z6534 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z489,(R Z4320 u86 86),Z7558,Z489⟩,⟨(R u14 Z1529 14),(R (R Z5226 u15 15) u87 87),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u49 Z2505 49),(R Z5671 u32 32),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3220,Z6780,Z3220,Z3220⟩⟩,⟨⟨Z924,Z4502,Z7726,Z924⟩,⟨(R u107 Z1827 107),(R (R Z5317 u32 32) u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2663,Z5861,Z2663,Z2663⟩,⟨Z3418,Z6940,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z7201,(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),(R Z4940 u12 12),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2044,(R Z5478 u86 86),Z2044,Z2044⟩,⟨Z2942,(R Z6310 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4082 u12 12) u32 32),Z7459,(R u65 Z237 65)⟩,⟨Z1360,(R Z5021 u12 12),Z1360,Z1360⟩,⟨Z2242,(R Z5586 u87 87),Z2242,Z2242⟩,⟨Z3092,Z6584,Z3092,Z3092⟩⟩,⟨⟨(R u107 Z547 107),(R Z4362 u86 86),(R Z7593 u92 92),(R u107 Z547 107)⟩,⟨Z1604,(R Z5246 u15 15),Z1604,Z1604⟩,⟨(R u113 Z2521 113),(R (R Z5714 u32 32) u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3261,Z6805,Z3261,Z3261⟩⟩,⟨⟨Z972,(R Z4546 u93 93),(R Z7747 u92 92),Z972⟩,⟨Z1873,(R Z5339 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2712 113),Z6005,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3519,Z6966,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,Z7261,(R u65 Z70 65)⟩,⟨Z1278,(R (R Z4959 u12 12) u86 86),Z1278,Z1278⟩,⟨(R u72 Z2082 72),(R (R Z5510 u87 87) u93 93),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2973,Z6372,Z2973,Z2973⟩⟩,⟨⟨(R Z323 u8 8),(R Z4204 u15 15),Z7485,(R Z323 u8 8)⟩,⟨Z1403,(R Z5046 u12 12),Z1403,Z1403⟩,⟨(R u45 Z2310 45),(R Z5608 u32 32),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3139 109),Z6654,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4398 u87 87),Z7618,(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5266 u15 15) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R Z5753 u32 32),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3297,Z6850,Z3297,Z3297⟩⟩,⟨⟨Z1005,(R Z4578 u32 32),Z7777,Z1005⟩,⟨Z1913,(R Z5373 u32 32),Z1913,Z1913⟩,⟨(R u56 Z2750 56),Z6050,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3569,Z7002,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3858,Z7410,(R (R Z162 u8 8) u12 12)⟩,⟨Z1314,(R (R Z4981 u12 12) u32 32),Z1314,Z1314⟩,⟨Z2197,(R (R Z5533 u87 87) u93 93),Z2197,Z2197⟩,⟨Z2995,Z6426,Z2995,Z2995⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4250 u15 15),(R Z7530 u92 92),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1467,(R (R (R Z5208 u15 15) u86 86) u87 87),Z1467,Z1467⟩,⟨(R u109 Z2327 109),Z5641,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3195,Z6708,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4445,(R Z7696 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,(R Z5289 u15 15),Z1775,Z1775⟩,⟨(R u113 Z2605 113),(R Z5787 u32 32),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3333,Z6875,Z3333,Z3333⟩⟩,⟨⟨Z1056,Z4648,Z7795,Z1056⟩,⟨(R Z1969 u46 46),(R (R (R Z5421 u32 32) u86 86) u87 87),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u56 Z2796 56),Z6090,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3598,Z7029,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,Z7139,(R u65 Z25 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4926 u12 12) u15 15) u93 93),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2006,(R (R (R Z5454 u32 32) u86 86) u93 93),Z2006,Z2006⟩,⟨(R u56 Z2854 56),Z6178,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z194,(R (R Z4056 u12 12) u15 15),(R Z7445 u92 92),Z194⟩,⟨Z1342,(R (R Z5005 u12 12) u93 93),Z1342,Z1342⟩,⟨(R u107 Z2229 107),(R Z5560 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3063,(R Z6546 u92 92),Z3063,Z3063⟩⟩,⟨⟨Z501,(R (R Z4328 u86 86) u93 93),Z7579,Z501⟩,⟨(R Z1541 u32 32),(R (R Z5232 u15 15) u87 87),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2509 113),Z5680,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3236 u47 47),Z6786,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨(R Z932 u86 86),Z4512,Z7732,(R Z932 u86 86)⟩,⟨Z1840,(R Z5321 u86 86),Z1840,Z1840⟩,⟨Z2670,Z5956,Z2670,Z2670⟩,⟨Z3489,Z6944,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,Z7225,(R u1 Z42 1)⟩,⟨(R Z1173 u24 24),(R Z4944 u12 12),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2049,(R Z5482 u86 86),Z2049,Z2049⟩,⟨Z2952,Z6320,Z2952,Z2952⟩⟩,⟨⟨(R u14 Z255 14),(R Z4098 u12 12),Z7466,(R u14 Z255 14)⟩,⟨Z1365,(R Z5028 u12 12),Z1365,Z1365⟩,⟨(R u48 (R u43 Z2247 43) 48),Z5591,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R Z3101 u92 92),Z6594,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4370 u87 87),Z7597,(R u107 Z556 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5250 u15 15),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),(R Z5719 u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3265,Z6812,Z3265,Z3265⟩⟩,⟨⟨(R Z985 u87 87),(R Z4554 u32 32),(R Z7760 u92 92),(R Z985 u87 87)⟩,⟨Z1879,Z5349,Z1879,Z1879⟩,⟨(R u113 Z2719 113),Z6014,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3528,(R Z6982 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,Z7279,(R u1 Z89 1)⟩,⟨(R Z1301 u93 93),(R (R Z4965 u12 12) u86 86),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5514 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2983,Z6388,Z2983,Z2983⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4212 u15 15) u93 93),Z7493,(R u72 Z333 72)⟩,⟨(R Z1410 u92 92),(R (R Z5193 u15 15) u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5614 u32 32),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3169,Z6670,Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4414 u87 87),Z7623,(R u16 (R u14 Z682 14) 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5270 u15 15) u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z5759 u32 32),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R Z3315 u112 112) u120 120),Z6854,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨(R u88 Z1021 88),(R Z4586 u32 32),Z7782,(R u88 Z1021 88)⟩,⟨(R u109 Z1930 109),(R Z5381 u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2777,(R Z6064 u92 92),Z2777,Z2777⟩,⟨Z3575,Z7006,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3863,Z7415,(R (R Z166 u8 8) u12 12)⟩,⟨Z1318,(R Z4985 u12 12),Z1318,Z1318⟩,⟨Z2203,(R (R Z5539 u87 87) u93 93),Z2203,Z2203⟩,⟨Z2999,Z6436,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z420 1),(R Z4258 u87 87),Z7534,(R u1 Z420 1)⟩,⟨Z1487,(R (R (R Z5212 u15 15) u32 32) u86 86),Z1487,Z1487⟩,⟨(R u109 Z2363 109),Z5652,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3199,(R Z6721 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4462,Z7701,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,(R Z5295 u15 15),Z1780,Z1780⟩,⟨(R u113 Z2616 113),Z5793,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩,⟨⟨Z1068,Z4672,Z7816,Z1068⟩,⟨Z1979,(R (R Z5428 u86 86) u87 87),Z1979,Z1979⟩,⟨Z2827,Z6100,Z2827,Z2827⟩,⟨Z3633,Z7036,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,Z7144,(R u65 Z29 65)⟩,⟨Z1161,(R (R Z4930 u12 12) u15 15),Z1161,Z1161⟩,⟨(R Z2021 u47 47),(R (R Z5463 u86 86) u93 93),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u56 (R Z2864 u24 24) 56),Z6210,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4068 u12 12) u87 87),(R Z7451 u92 92),(R u1 Z213 1)⟩,⟨Z1352,(R (R Z5011 u12 12) u93 93),Z1352,Z1352⟩,⟨(R u107 Z2234 107),(R Z5566 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3070,(R Z6556 u92 92),Z3070,Z3070⟩⟩,⟨⟨(R Z508 u78 78),(R Z4336 u86 86),Z7584,(R Z508 u78 78)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R Z5236 u15 15) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2513 113),Z5696,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3241,Z6790,Z3241,Z3241⟩⟩,⟨⟨Z941,(R Z4522 u93 93),(R Z7736 u92 92),Z941⟩,⟨Z1853,(R Z5328 u87 87),Z1853,Z1853⟩,⟨(R Z2677 u120 120),Z5972,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3496,Z6950,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,Z7246,(R u65 Z62 65)⟩,⟨Z1254,(R Z4951 u12 12),Z1254,Z1254⟩,⟨(R u56 Z2055 56),(R Z5493 u86 86),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2959,Z6336,Z2959,Z2959⟩⟩,⟨⟨(R u14 Z267 14),(R Z4114 u12 12),Z7476,(R u14 Z267 14)⟩,⟨Z1374,(R Z5034 u12 12),Z1374,Z1374⟩,⟨(R u107 Z2271 107),(R (R Z5598 u32 32) u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3105,Z6616,Z3105,Z3105⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4378 u87 87) u93 93),Z7601,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1623 u87 87),(R Z5256 u15 15),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2529 49),(R Z5726 u93 93),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u48 Z3270 48),Z6833,(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩,⟨⟨Z991,(R Z4562 u32 32),(R Z7765 u92 92),Z991⟩,⟨Z1885,(R Z5353 u32 32),Z1885,Z1885⟩,⟨Z2731,Z6026,Z2731,Z2731⟩,⟨Z3540,Z6988,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,Z7291,(R u65 Z117 65)⟩,⟨(R Z1306 u93 93),(R (R (R Z4969 u12 12) u32 32) u87 87),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5521 u87 87) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2987,Z6406,Z2987,Z2987⟩⟩,⟨⟨(R u72 Z380 72),(R Z4224 u15 15),(R Z7512 u92 92),(R u72 Z380 72)⟩,⟨Z1417,(R (R Z5197 u15 15) u93 93),Z1417,Z1417⟩,⟨(R u109 Z2318 109),Z5622,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3179 u46 46),Z6682,(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨(R (R u14 Z696 14) u46 46),Z4422,Z7632,(R (R u14 Z696 14) u46 46)⟩,⟨Z1755,(R (R Z5276 u15 15) u32 32),Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z5766 u32 32),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3319,Z6863,Z3319,Z3319⟩⟩,⟨⟨(R u88 Z1028 88),Z4610,Z7786,(R u88 Z1028 88)⟩,⟨Z1950,Z5400,Z1950,Z1950⟩,⟨(R (R Z2784 u86 86) u120 120),Z6072,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,⟨Z3586,Z7016,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3874,Z7419,(R u72 Z174 72)⟩,⟨Z1322,(R (R Z4991 u12 12) u93 93),Z1322,Z1322⟩,⟨(R u43 Z2210 43),(R (R Z5543 u32 32) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3028 107),Z6446,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4276 u32 32),Z7538,(R u65 Z440 65)⟩,⟨Z1491,(R (R Z5216 u15 15) u86 86),Z1491,Z1491⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z5660 u93 93),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3204,Z6726,Z3204,Z3204⟩⟩,⟨⟨Z883,(R Z4472 u93 93),Z7706,Z883⟩,⟨(R u43 Z1789 43),(R Z5301 u15 15),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2633 56),Z5804,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3359,Z6915,Z3359,Z3359⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z4690,Z7829,(R (R Z1093 u86 86) u93 93)⟩,⟨Z1983,(R Z5434 u86 86),Z1983,Z1983⟩,⟨(R (R Z2836 u87 87) u120 120),Z6120,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,⟨Z3641,Z7077,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38274 ok38274)
