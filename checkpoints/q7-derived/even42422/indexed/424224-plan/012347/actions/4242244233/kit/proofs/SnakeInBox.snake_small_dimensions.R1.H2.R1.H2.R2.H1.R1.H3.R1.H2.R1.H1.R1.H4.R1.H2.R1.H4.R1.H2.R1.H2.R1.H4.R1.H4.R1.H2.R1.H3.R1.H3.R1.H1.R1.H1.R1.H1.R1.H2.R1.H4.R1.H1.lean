import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s34507 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34560930545) (lf 5851894024521736) (lf 3589)) (node (lf 15829952975015) (lf 28476212788) (lf 13491852308522) (lf 15829952975015)) (node (lf 8106588688450694) (lf 17475181245464) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770855) (lf 26868748340) (lf 62770855) (lf 62770855))) (node (node (lf 22722974343) (lf 207153) (lf 17615039779852) (lf 22722974343)) (node (lf 8468586023) (lf 17483234322467) (lf 16798721298488) (lf 8468586023)) (node (lf 14919441995) (lf 11979762719784) (lf 14919441995) (lf 14919441995)) (node (lf 31871310509) (lf 17341768319030) (lf 31871310509) (lf 31871310509))) (node (node (lf 45949583) (lf 218459) (lf 8314939138657300) (lf 45949583)) (node (lf 15718443541) (lf 12526286301200) (lf 15718443541) (lf 15718443541)) (node (lf 32939281045) (lf 45137972) (lf 32939281045) (lf 32939281045)) (node (lf 34557255377) (lf 8742242753765440) (lf 34557255377) (lf 34557255377))) (node (node (lf 7656974857) (lf 14044983498768) (lf 6908391025828900) (lf 7656974857)) (node (lf 129196) (lf 11565286838296) (lf 129196) (lf 129196)) (node (lf 24422989) (lf 17065815602222) (lf 24422989) (lf 24422989)) (node (lf 16267915833) (lf 8954181137791096) (lf 16267915833) (lf 16267915833)))) (node (node (node (lf 13351210519684) (lf 201987) (lf 18268315656) (lf 13351210519684)) (node (lf 6587435529) (lf 24452826678) (lf 25517649968) (lf 6587435529)) (node (lf 28104297097) (lf 7262019845134360) (lf 28104297097) (lf 28104297097)) (node (lf 33483510503) (lf 28479367220) (lf 33483510503) (lf 33483510503))) (node (node (lf 7048439726935172) (lf 198969) (lf 34396467212) (lf 7048439726935172)) (node (lf 32123999911) (lf 17350645315704) (lf 17623916009552) (lf 32123999911)) (node (lf 10892384841) (lf 12529508576296) (lf 10892384841) (lf 10892384841)) (node (lf 8882986310277292) (lf 14595394670650) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 6581131785) (lf 209257) (lf 8315763772384276) (lf 6581131785)) (node (lf 5588619561984085014) (lf 12526297312272) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6165082517612825622) (lf 33868019770) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65922739) (lf 17344184238152) (lf 65922739) (lf 65922739))) (node (node (lf 50149007) (lf 13214557423128) (lf 17618535745572) (lf 50149007)) (node (lf 34276212407) (lf 23125344280) (lf 34276212407) (lf 34276212407)) (node (lf 51779) (lf 14042152343598) (lf 51779) (lf 51779)) (node (lf 17625670340824) (lf 34415126548) (lf 17625670340824) (lf 17625670340824)))) (node (node (node (lf 43326085) (lf 206095) (lf 8177086256685064) (lf 43326085)) (node (lf 31182900360) (lf 13770118172736) (lf 16386939738160) (lf 31182900360)) (node (lf 54368971) (lf 8881050729097240) (lf 54368971) (lf 54368971)) (node (lf 8742248285587656) (lf 14592978744374) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 44906123) (lf 220481) (lf 8596275873204238) (lf 44906123)) (node (lf 15183667759) (lf 8876926486720528) (lf 15183667759) (lf 15183667759)) (node (lf 15192072777) (lf 7050091124785192) (lf 15192072777) (lf 15192072777)) (node (lf 34288819919) (lf 33855422522) (lf 34288819919) (lf 34288819919))) (node (node (lf 27955370120) (lf 211321) (lf 17618531551252) (lf 27955370120)) (node (lf 16257413687) (lf 7472300371771408) (lf 16257413687) (lf 16257413687)) (node (lf 31765065) (lf 33331146848) (lf 31765065) (lf 31765065)) (node (lf 34022484723) (lf 17482160586828) (lf 34022484723) (lf 34022484723))) (node (node (lf 20003) (lf 13424769657896) (lf 16377544466470) (lf 20003)) (node (lf 99907) (lf 12527360043032) (lf 99907) (lf 99907)) (node (lf 16661580728514) (lf 8953896327770158) (lf 16661580728514) (lf 16661580728514)) (node (lf 26130210416732) (lf 16383600024618) (lf 26130210416732) (lf 26130210416732)))) (node (node (node (lf 52240007) (lf 208165) (lf 8595176093132812) (lf 52240007)) (node (lf 31452649098) (lf 27431583820) (lf 17620150034482) (lf 31452649098)) (node (lf 5984022775292528652) (lf 13767024873512) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772907) (lf 8458017653690422) (lf 62772907) (lf 62772907))) (node (node (lf 11839114384516) (lf 215375) (lf 17623898707982) (lf 11839114384516)) (node (lf 5516420680164066322) (lf 14041896491024) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 16520780028048) (lf 17477328748584) (lf 16520780028048) (lf 16520780028048)) (node (lf 15195757137) (lf 8458293873776704) (lf 15195757137) (lf 15195757137))) (node (node (lf 4974933052512019460) (lf 211867) (lf 8596416264948772) (lf 4974933052512019460)) (node (lf 5624718383880622104) (lf 8458424870280208) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 6237280849675981850) (lf 17478134032430) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33353271) (lf 17070915895380) (lf 33353271) (lf 33353271))) (node (node (lf 30646815364) (lf 34142509182) (lf 8598065800838182) (lf 30646815364)) (node (lf 28642216581) (lf 7260508016634904) (lf 28642216581) (lf 28642216581)) (node (lf 64346853) (lf 25195572) (lf 64346853) (lf 64346853)) (node (lf 13449173914926142) (lf 32804497464) (lf 13449173914926142) (lf 13449173914926142))))) (node (node (node (node (lf 34315) (lf 34560406209) (lf 7329637663262728) (lf 34315)) (node (lf 86569) (lf 51167284) (lf 17618537318442) (lf 86569)) (node (lf 14112033289) (lf 7472301445513240) (lf 14112033289) (lf 14112033289)) (node (lf 16270021223) (lf 17481623703604) (lf 16270021223) (lf 16270021223))) (node (node (lf 22720877189) (lf 202035) (lf 14312462639116) (lf 22720877189)) (node (lf 14914708015) (lf 32241664067) (lf 34422185016) (lf 14914708015)) (node (lf 6020685853485730830) (lf 12529507526696) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34020383437) (lf 8953347645694006) (lf 34020383437) (lf 34020383437))) (node (node (lf 54337163) (lf 215393) (lf 11702189970452) (lf 54337163)) (node (lf 10844765592766484) (lf 14038120556560) (lf 10844765592766484) (lf 10844765592766484)) (node (lf 8599858840176788) (lf 34136456244) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557252305) (lf 14045642004552) (lf 34557252305) (lf 34557252305))) (node (node (lf 40183944) (lf 19352552976) (lf 8386134664569892) (lf 40183944)) (node (lf 17062723131) (lf 7470652178059288) (lf 17062723131) (lf 17062723131)) (node (lf 47693) (lf 13217518616622) (lf 47693) (lf 47693)) (node (lf 13237654827085880) (lf 14311929716744) (lf 13237654827085880) (lf 13237654827085880)))) (node (node (node (lf 18092549) (lf 207763) (lf 12250335175688) (lf 18092549)) (node (lf 14103628297) (lf 26222821434) (lf 31703724080) (lf 14103628297)) (node (lf 31327621769) (lf 8739763483875352) (lf 31327621769) (lf 31327621769)) (node (lf 33481412265) (lf 17483234322484) (lf 33481412265) (lf 33481412265))) (node (node (lf 3938827) (lf 208185) (lf 8317824282959884) (lf 3938827)) (node (lf 25681546895) (lf 6132545443344400) (lf 17623922301032) (lf 25681546895)) (node (lf 13040393801) (lf 8456778824051752) (lf 13040393801) (lf 13040393801)) (node (lf 17075330639) (lf 27405621306) (lf 17075330639) (lf 17075330639))) (node (node (lf 12853769) (lf 207213) (lf 14313536385044) (lf 12853769)) (node (lf 33201942183) (lf 8949356815739920) (lf 33201942183) (lf 33201942183)) (node (lf 108231) (lf 17344196835400) (lf 108231) (lf 108231)) (node (lf 16271074869) (lf 8954174695340104) (lf 16271074869) (lf 16271074869))) (node (node (lf 97422) (lf 14044985595928) (lf 8601226628356132) (lf 97422)) (node (lf 50163375) (lf 17477872450584) (lf 50163375) (lf 50163375)) (node (lf 58987) (lf 8739903875619886) (lf 58987) (lf 58987)) (node (lf 33355379) (lf 16795915315236) (lf 33355379) (lf 33355379)))) (node (node (node (lf 51726981) (lf 214297) (lf 17620139024392) (lf 51726981)) (node (lf 14376787499) (lf 26222837824) (lf 13080607617074) (lf 14376787499)) (node (lf 54367883) (lf 17337741787160) (lf 54367883) (lf 54367883)) (node (lf 8742248285573288) (lf 17341768299574) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 20191755) (lf 206149) (lf 17615040304142) (lf 20191755)) (node (lf 15183667729) (lf 6415119933788176) (lf 15183667729) (lf 15183667729)) (node (lf 28105874121) (lf 8457466018824232) (lf 28105874121) (lf 28105874121)) (node (lf 34288293551) (lf 17488066179130) (lf 34288293551) (lf 34288293551))) (node (node (lf 40708755) (lf 217465) (lf 17623363407892) (lf 40708755)) (node (lf 8739121705) (lf 8879675265810448) (lf 8739121705) (lf 8739121705)) (node (lf 56994457) (lf 17350639286392) (lf 56994457) (lf 56994457)) (node (lf 34022484693) (lf 8458845508642894) (lf 34022484693) (lf 34022484693))) (node (node (lf 10277415441155076) (lf 16518890971176) (lf 7330603762476070) (lf 10277415441155076)) (node (lf 104131) (lf 14039194298392) (lf 104131) (lf 104131)) (node (lf 27576901) (lf 14180660309044) (lf 27576901) (lf 27576901)) (node (lf 66451189) (lf 34404351530) (lf 66451189) (lf 66451189)))) (node (node (node (lf 9804452359) (lf 204071) (lf 6274107029604364) (lf 9804452359)) (node (lf 62216875) (lf 17482178690124) (lf 17623908145202) (lf 62216875)) (node (lf 27567950477) (lf 23129538600) (lf 27567950477) (lf 27567950477)) (node (lf 121453) (lf 8458292531599414) (lf 121453) (lf 121453))) (node (node (lf 14041896524420) (lf 211285) (lf 6274108103346196) (lf 14041896524420)) (node (lf 63532211) (lf 17065553489936) (lf 63532211) (lf 63532211)) (node (lf 42515) (lf 23399000110) (lf 42515) (lf 42515)) (node (lf 15195742769) (lf 7473268886903872) (lf 15195742769) (lf 15195742769))) (node (node (lf 14588969297028) (lf 219519) (lf 8596691142857764) (lf 14588969297028)) (node (lf 8471205403) (lf 8740312165951504) (lf 8471205403) (lf 8471205403)) (node (lf 113307) (lf 7471617203530798) (lf 113307) (lf 113307)) (node (lf 65400551) (lf 8882982927523924) (lf 65400551) (lf 65400551))) (node (node (lf 13838868007) (lf 13426113413166) (lf 8388196517322790) (lf 13838868007)) (node (lf 8036632260609156) (lf 8738251655375896) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342693) (lf 34124362804) (lf 64342693) (lf 64342693)) (node (lf 34560929471) (lf 16386402865235) (lf 34560929471) (lf 34560929471))))) (node (node (node (node (lf 75397) (lf 17695063011520) (lf 11425699351560) (lf 75397)) (node (lf 14103629349) (lf 34142485556) (lf 17623906048042) (lf 14103629349)) (node (lf 5912387943877872648) (lf 8879676339552280) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16270021161) (lf 16520084232244) (lf 16270021161) (lf 16270021161))) (node (node (lf 27022135941) (lf 219445) (lf 12250872046604) (lf 27022135941)) (node (lf 8468059663) (lf 33337176160) (lf 17620154753092) (lf 8468059663)) (node (lf 32132404879) (lf 14041341782056) (lf 32132404879) (lf 32132404879)) (node (lf 34019330733) (lf 14182002491450) (lf 34019330733) (lf 34019330733))) (node (node (lf 7259957204161670) (lf 197987) (lf 19878928404) (lf 7259957204161670)) (node (lf 15986880051) (lf 16512031156240) (lf 15986880051) (lf 15986880051)) (node (lf 61017) (lf 17479219870774) (lf 61017) (lf 61017)) (node (lf 17624595026128) (lf 8458432386473032) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 56701576) (lf 17343518406672) (lf 14315683868708) (lf 56701576)) (node (lf 8471211567) (lf 11980314270744) (lf 8471211567) (lf 8471211567)) (node (lf 66435789) (lf 7261747920015406) (lf 66435789) (lf 66435789)) (node (lf 34559355625) (lf 16795909023756) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 9710085) (lf 198921) (lf 14311925772296) (lf 9710085)) (node (lf 14107824649) (lf 28505319482) (lf 34411153456) (lf 14107824649)) (node (lf 8177644761352328) (lf 14176638508056) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407669417) (lf 34124382260) (lf 32407669417) (lf 32407669417))) (node (node (lf 19682827) (lf 219451) (lf 8601223407130636) (lf 19682827)) (node (lf 13080233331854) (lf 6765864145661968) (lf 13080233331854) (lf 13080233331854)) (node (lf 13040393745) (lf 13766462829608) (lf 13040393745) (lf 13040393745)) (node (lf 14925209135) (lf 17070110579770) (lf 14925209135) (lf 14925209135))) (node (node (lf 28089589389) (lf 211313) (lf 16787446984724) (lf 28089589389)) (node (lf 33067462310) (lf 19352548368) (lf 33067462310) (lf 33067462310)) (node (lf 111193) (lf 27693989966) (lf 111193) (lf 111193)) (node (lf 16808995413) (lf 14595934693452) (lf 16808995413) (lf 16808995413))) (node (node (lf 49689) (lf 20426294808) (lf 11704603792422) (lf 49689)) (node (lf 17480567057582) (lf 6767377047903256) (lf 17480567057582) (lf 17480567057582)) (node (lf 124645) (lf 8458841213675566) (lf 124645) (lf 124645)) (node (lf 66976507) (lf 28364529706) (lf 66976507) (lf 66976507)))) (node (node (node (lf 10228231) (lf 217373) (lf 17611281669132) (lf 10228231)) (node (lf 10492233332311050) (lf 17343530989632) (lf 16241715605554) (lf 10492233332311050)) (node (lf 14649955909) (lf 8953343619162136) (lf 14649955909) (lf 14649955909)) (node (lf 28628523) (lf 7261199237939254) (lf 28628523) (lf 28628523))) (node (node (lf 9434636550935556) (lf 214345) (lf 8386131711779854) (lf 9434636550935556)) (node (lf 10703754299202576) (lf 7470651104317456) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 28105872017) (lf 8739765631359016) (lf 28105872017) (lf 28105872017)) (node (lf 8953355324476622) (lf 13769690353728) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 76309) (lf 211325) (lf 17624168717332) (lf 76309)) (node (lf 16255314473) (lf 13763247902736) (lf 16255314473) (lf 16255314473)) (node (lf 17071611154584) (lf 23369115694) (lf 17071611154584) (lf 17071611154584)) (node (lf 17350658483412) (lf 16520352677966) (lf 17350658483412) (lf 17350658483412))) (node (node (lf 10280715586651140) (lf 45123124) (lf 13078997004326) (lf 10280715586651140)) (node (lf 5840188786643076100) (lf 16513104898072) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 28625445) (lf 17066889342004) (lf 28625445) (lf 28625445)) (node (lf 67500765) (lf 23912542258) (lf 67500765) (lf 67500765)))) (node (node (node (lf 4757210232804084740) (lf 199979) (lf 8385169370662924) (lf 4757210232804084740)) (node (lf 31855037069) (lf 17345008171086) (lf 15968447265848) (lf 31855037069)) (node (lf 29717011085) (lf 17477876644904) (lf 29717011085) (lf 29717011085)) (node (lf 12815647716463716) (lf 8458429970553910) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 10615528967) (lf 218453) (lf 8385170444404756) (lf 10615528967)) (node (lf 7664330277) (lf 6415532250651664) (lf 7664330277) (lf 7664330277)) (node (lf 108179) (lf 17340707174446) (lf 108179) (lf 108179)) (node (lf 15194169905) (lf 14594324080704) (lf 15194169905) (lf 15194169905))) (node (node (lf 28494080644) (lf 13423689620496) (lf 14315683864612) (lf 28494080644)) (node (lf 11056284949046298) (lf 17061789089808) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 128715) (lf 8878992097569838) (lf 128715) (lf 128715)) (node (lf 66973415) (lf 8954176305952852) (lf 66973415) (lf 66973415))) (node (node (lf 5299825134215644166) (lf 16518892544046) (lf 17624173435942) (lf 5299825134215644166)) (node (lf 19172871) (lf 13764315345944) (lf 19172871) (lf 19172871)) (node (lf 27577895) (lf 14594320924724) (lf 27577895) (lf 27577895)) (node (lf 17626477227246) (lf 7328125834763272) (lf 17626477227246) (lf 17626477227246))))) (node (node (node (node (lf 99975) (lf 197891) (lf 8174200038640648) (lf 99975)) (node (lf 7661178377) (lf 14044993460278) (lf 16241715602480) (lf 7661178377)) (node (lf 31327621831) (lf 8458013627158552) (lf 31327621831) (lf 31327621831)) (node (lf 6489131342348980264) (lf 14596199980084) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 27022144137) (lf 214327) (lf 17616113525772) (lf 27022144137)) (node (lf 5444222897855679502) (lf 34142485600) (lf 8319482677219408) (lf 5444222897855679502)) (node (lf 16383207117966) (lf 16515252381736) (lf 16383207117966) (lf 16383207117966)) (node (lf 8882986311862444) (lf 17068231524410) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 4464137) (lf 199017) (lf 16787446980628) (lf 4464137)) (node (lf 8470160935) (lf 12526287350800) (lf 8470160935) (lf 8470160935)) (node (lf 42519) (lf 28499290170) (lf 42519) (lf 42519)) (node (lf 64875251) (lf 8881057171548232) (lf 64875251) (lf 64875251))) (node (node (lf 79507) (lf 20418684952) (lf 16789594468388) (lf 79507)) (node (lf 11193036841708590) (lf 13767020679192) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 65119) (lf 8739491558756398) (lf 65119) (lf 65119)) (node (lf 17625670871272) (lf 14522665423892) (lf 17625670871272) (lf 17625670871272)))) (node (node (node (lf 39129733) (lf 199949) (lf 34395418632) (lf 39129733)) (node (lf 31317118601) (lf 32263430202) (lf 34414305328) (lf 31317118601)) (node (lf 20748875) (lf 8951007156935704) (lf 20748875) (lf 20748875)) (node (lf 33483510473) (lf 17488066179124) (lf 33483510473) (lf 33483510473))) (node (node (lf 53287563) (lf 211265) (lf 17612087502862) (lf 53287563)) (node (lf 8737021481) (lf 7469551592681488) (lf 8737021481) (lf 8737021481)) (node (lf 10891858449) (lf 16515252384808) (lf 10891858449) (lf 10891858449)) (node (lf 32409245391) (lf 17345794844730) (lf 32409245391) (lf 32409245391))) (node (node (lf 14313150027912) (lf 199029) (lf 8598063384919060) (lf 14313150027912)) (node (lf 7664855577) (lf 17474107503632) (lf 7664855577) (lf 7664855577)) (node (lf 23374361) (lf 17070929539156) (lf 23374361) (lf 23374361)) (node (lf 16807938613) (lf 8951426453121100) (lf 16807938613) (lf 16807938613))) (node (node (lf 25440785) (lf 17343520503832) (lf 22294847526) (lf 25440785)) (node (lf 17068593) (lf 11977615236120) (lf 17068593) (lf 17068593)) (node (lf 118467) (lf 16516057710638) (lf 118467) (lf 118467)) (node (lf 66975467) (lf 14526160865322) (lf 66975467) (lf 66975467)))) (node (node (node (lf 37556871) (lf 199973) (lf 10189287729164) (lf 37556871)) (node (lf 23399061130) (lf 16519569137736) (lf 8598067411450930) (lf 23399061130)) (node (lf 14651005453) (lf 23129516072) (lf 14651005453) (lf 14651005453)) (node (lf 62248651) (lf 8738942876680246) (lf 62248651) (lf 62248651))) (node (node (lf 23257750149) (lf 216397) (lf 16786641678350) (lf 23257750149)) (node (lf 7932765715) (lf 8948394743058448) (lf 7932765715) (lf 7932765715)) (node (lf 32401365649) (lf 8951421621282856) (lf 32401365649) (lf 32401365649)) (node (lf 8953355323415726) (lf 8950600208781376) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 11422413333) (lf 217469) (lf 11429459545124) (lf 11422413333)) (node (lf 16257413657) (lf 14038125811728) (lf 16257413657) (lf 16257413657)) (node (lf 63059) (lf 14179586566190) (lf 63059) (lf 63059)) (node (lf 126583) (lf 8883531878035534) (lf 126583) (lf 126583))) (node (node (lf 23129574020) (lf 45137987) (lf 16377544470566) (lf 23129574020)) (node (lf 27567426181) (lf 12527361092632) (lf 27567426181) (lf 27567426181)) (node (lf 62247653) (lf 26862449716) (lf 62247653) (lf 62247653)) (node (lf 9024618900871388) (lf 16246163167282) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 4758337233298133508) (lf 216367) (lf 6696456936770572) (lf 4758337233298133508)) (node (lf 6589011495) (lf 28505325652) (lf 15970863194168) (lf 6589011495)) (node (lf 8317833031813260) (lf 6767379195386920) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 32408721101) (lf 8881054755629110) (lf 32408721101) (lf 32408721101))) (node (node (lf 27821153931) (lf 221527) (lf 6274245542300692) (lf 27821153931)) (node (lf 15717393957) (lf 11976541494288) (lf 15717393957) (lf 15717393957)) (node (lf 6128138514200037396) (lf 26888671284) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557255405) (lf 8951424842508352) (lf 34557255405) (lf 34557255405))) (node (node (lf 78361) (lf 13213483681296) (lf 16789594464292) (lf 78361)) (node (lf 66421421) (lf 8883523556536336) (lf 66421421) (lf 66421421)) (node (lf 25475669) (lf 14042147091502) (lf 25475669) (lf 25475669)) (node (lf 127609) (lf 17350626701408) (lf 127609) (lf 127609))) (node (node (lf 24606232199) (lf 26222821428) (lf 12254898578474) (lf 24606232199)) (node (lf 54366919) (lf 20426290200) (lf 54366919) (lf 54366919)) (node (lf 64869095) (lf 17480549957684) (lf 64869095) (lf 64869095)) (node (lf 17557085609150) (lf 7328538151626760) (lf 17557085609150) (lf 17557085609150)))))) (node (node (node (node (node (lf 5637) (lf 34560930497) (lf 11288260397064) (lf 5637)) (node (lf 15828877659782) (lf 28505319476) (lf 16378081341482) (lf 15828877659782)) (node (lf 102985) (lf 7050088977301528) (lf 102985) (lf 102985)) (node (lf 64868007) (lf 16519547359284) (lf 64868007) (lf 64868007))) (node (node (lf 27017941639) (lf 208177) (lf 12250870472716) (lf 27017941639)) (node (lf 6589009423) (lf 17483234322499) (lf 34420609080) (lf 6589009423)) (node (lf 6020685853485732934) (lf 8737704047041576) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34020383461) (lf 17479207796790) (lf 34020383461) (lf 34020383461))) (node (node (lf 54338191) (lf 207763) (lf 8385307883359252) (lf 54338191)) (node (lf 15717386773) (lf 19342583824) (lf 15717386773) (lf 15717386773)) (node (lf 8600134121530564) (lf 32257400884) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557254377) (lf 8953898743689280) (lf 34557254377) (lf 34557254377))) (node (node (lf 14955017) (lf 14182422453264) (lf 7330603494040612) (lf 14955017)) (node (lf 97855) (lf 6415121007530008) (lf 97855) (lf 97855)) (node (lf 32815701) (lf 17478134035502) (lf 32815701) (lf 32815701)) (node (lf 13237654830239832) (lf 14522662278152) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 68101) (lf 203659) (lf 14311925768200) (lf 68101)) (node (lf 14105727525) (lf 26220216374) (lf 26324529200) (lf 14105727525)) (node (lf 31329718981) (lf 7473126079240216) (lf 31329718981) (lf 31329718981)) (node (lf 32407670473) (lf 16521157978164) (lf 32407670473) (lf 32407670473))) (node (node (lf 7048439728771718) (lf 201017) (lf 8316587332369420) (lf 7048439728771718)) (node (lf 25681548943) (lf 17488621141116) (lf 17624184446032) (lf 25681548943)) (node (lf 13040393805) (lf 6767928951204904) (lf 13040393805) (lf 13040393805)) (node (lf 122479) (lf 26868748346) (lf 122479) (lf 122479))) (node (node (lf 10876099081) (lf 199021) (lf 8597238751192084) (lf 10876099081)) (node (lf 25683650215) (lf 8456775602826256) (lf 25683650215) (lf 25683650215)) (node (lf 111315) (lf 34136456250) (lf 111315) (lf 111315)) (node (lf 8813030826419378) (lf 17481623715912) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 78990) (lf 13214558224408) (lf 8599302482993188) (lf 78990)) (node (lf 50691759) (lf 16515799769112) (lf 50691759) (lf 50691759)) (node (lf 54887) (lf 7473266470984750) (lf 54887) (lf 54887)) (node (lf 128635) (lf 14522669618212) (lf 128635) (lf 128635)))) (node (node (node (lf 51714693) (lf 212243) (lf 8317823746088968) (lf 51714693)) (node (lf 31182899336) (lf 14044996081728) (lf 34421659696) (lf 31182899336)) (node (lf 61709003) (lf 8951419473799192) (lf 61709003) (lf 61709003)) (node (lf 8742248285587624) (lf 24452822070) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 53302923) (lf 222127) (lf 17614234994702) (lf 53302923)) (node (lf 15179472401) (lf 8947295231422480) (lf 15179472401) (lf 15179472401)) (node (lf 13040390673) (lf 7190828614189096) (lf 13040390673) (lf 13040390673)) (node (lf 34288819887) (lf 34124382266) (lf 34288819887) (lf 34288819887))) (node (node (lf 75283) (lf 213369) (lf 8599300335509524) (lf 75283)) (node (lf 7664849433) (lf 13213492084752) (lf 7664849433) (lf 7664849433)) (node (lf 31765017) (lf 33868019808) (lf 31765017) (lf 31765017)) (node (lf 33484564181) (lf 8953350598484044) (lf 33484564181) (lf 33484564181))) (node (node (lf 22051) (lf 26216526888) (lf 34403278886) (lf 22051)) (node (lf 35395) (lf 20416325656) (lf 35395) (lf 35395)) (node (lf 117349) (lf 8954171205679150) (lf 117349) (lf 117349)) (node (lf 26130210412636) (lf 16795916888106) (lf 26130210412636) (lf 26130210412636)))) (node (node (node (lf 52252295) (lf 197927) (lf 17612086978572) (lf 52252295)) (node (lf 45438629) (lf 16520106008652) (lf 8600953629495346) (lf 45438629)) (node (lf 5984586550283113484) (lf 14041902782504) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 65918635) (lf 8880230121902134) (lf 65918635) (lf 65918635))) (node (node (lf 14038137640068) (lf 216399) (lf 17624167144462) (lf 14038137640068)) (node (lf 5516420955310408722) (lf 14591652309008) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 16520780026000) (lf 8883526777761832) (lf 16520780026000) (lf 16520780026000)) (node (lf 15195757105) (lf 8739768852584512) (lf 15195757105) (lf 15195757105))) (node (node (lf 28628560531) (lf 213375) (lf 17614509198372) (lf 28628560531)) (node (lf 5624718865320136728) (lf 8739899849088016) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 113363) (lf 12530313882670) (lf 113363) (lf 113363)) (node (lf 31247927) (lf 17345794850900) (lf 31247927) (lf 31247927))) (node (node (lf 85543) (lf 26218096686) (lf 17617730960422) (lf 85543)) (node (lf 8036632798268098) (lf 7471614250740760) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62245573) (lf 32241644596) (lf 62245573) (lf 62245573)) (node (lf 13449173378055230) (lf 67151416) (lf 13449173378055230) (lf 13449173378055230))))) (node (node (node (node (lf 4650039322884967428) (lf 34560402113) (lf 8174062599686152) (lf 4650039322884967428)) (node (lf 6587436581) (lf 32263430196) (lf 17620147937322) (lf 6587436581)) (node (lf 14114132489) (lf 13214565826584) (lf 14114132489) (lf 14114132489)) (node (lf 15194181161) (lf 14183613110324) (lf 15194181161) (lf 15194181161))) (node (node (lf 27015844485) (lf 211253) (lf 16236615327756) (lf 27015844485)) (node (lf 14911036943) (lf 32263430240) (lf 34423760952) (lf 14911036943)) (node (lf 6020685853350202382) (lf 22563809320) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34020383405) (lf 8883528656810038) (lf 34020383405) (lf 34020383405))) (node (node (lf 45948551) (lf 217441) (lf 8596688995374100) (lf 45948551)) (node (lf 93751) (lf 14175560034320) (lf 93751) (lf 93751)) (node (lf 8600133718083732) (lf 14593001826358) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17624595028200) (lf 8458294947518536) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 29031213192) (lf 26210254864) (lf 8597240898675748) (lf 29031213192)) (node (lf 8740695599) (lf 11565298372632) (lf 8740695599) (lf 8740695599)) (node (lf 64093) (lf 8457466824130606) (lf 64093) (lf 64093)) (node (lf 13237654558650424) (lf 14519710525452) (lf 13237654558650424) (lf 13237654558650424)))) (node (node (node (lf 5511685) (lf 209815) (lf 7330599735944200) (lf 5511685)) (node (lf 7663276553) (lf 26894700602) (lf 31972683824) (lf 7663276553)) (node (lf 8177645701663940) (lf 8880500973279256) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31333388969) (lf 32241664052) (lf 31333388969) (lf 31333388969))) (node (node (lf 11278859) (lf 210235) (lf 17620140072972) (lf 11278859)) (node (lf 32128196263) (lf 10464701460496) (lf 17624190737512) (lf 32128196263)) (node (lf 15187877449) (lf 8738253802859560) (lf 15187877449) (lf 15187877449)) (node (lf 17075330607) (lf 14596199980090) (lf 17075330607) (lf 17075330607))) (node (node (lf 10884489737) (lf 209261) (lf 15962810118164) (lf 10884489737)) (node (lf 25549431974) (lf 13213483693072) (lf 25549431974) (lf 25549431974)) (node (lf 126675) (lf 17481635789896) (lf 126675) (lf 126675)) (node (lf 16807945781) (lf 7473270497516620) (lf 16807945781) (lf 16807945781))) (node (node (lf 49886350) (lf 14182424550424) (lf 17623904475172) (lf 49886350)) (node (lf 34275684015) (lf 11977603701784) (lf 34275684015) (lf 34275684015)) (node (lf 6381115388755739682) (lf 8880641365023790) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 33355323) (lf 34415134756) (lf 33355323) (lf 33355323)))) (node (node (node (lf 6907426824589445) (lf 211229) (lf 17624165571592) (lf 6907426824589445)) (node (lf 14376785419) (lf 16518897262656) (lf 13492926050354) (lf 14376785419)) (node (lf 8247326714725514) (lf 17475181264920) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8742248285049000) (lf 17479207777334) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 4463109) (lf 209221) (lf 16786641674254) (lf 4463109)) (node (lf 10700453750263824) (lf 11564214669328) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 32401366733) (lf 8738940997632040) (lf 32401366733) (lf 32401366733)) (node (lf 34288291535) (lf 7191381591232576) (lf 34288291535) (lf 34288291535))) (node (node (lf 47000211) (lf 219513) (lf 8390118246766612) (lf 47000211)) (node (lf 8739121689) (lf 8950044010512400) (lf 8739121689) (lf 8739121689)) (node (lf 65385161) (lf 17488078240888) (lf 65385161) (lf 65385161)) (node (lf 33484557013) (lf 8740320487450702) (lf 33484557013) (lf 33484557013))) (node (node (lf 10280715587439138) (lf 17068646789160) (lf 8386134933005350) (lf 10280715587439138)) (node (lf 100933) (lf 14176633776152) (lf 100933) (lf 100933)) (node (lf 27576869) (lf 14592978742324) (lf 27576869) (lf 27576869)) (node (lf 66451181) (lf 31165818416) (lf 66451181) (lf 66451181)))) (node (node (node (lf 9808646663) (lf 208167) (lf 11288799365132) (lf 9808646663)) (node (lf 31855040141) (lf 14596229081166) (lf 8601365946358834) (lf 31855040141)) (node (lf 31863445133) (lf 16515803963432) (lf 31863445133) (lf 31863445133)) (node (lf 16806894187) (lf 8880504999811126) (lf 16806894187) (lf 16806894187))) (node (node (lf 73231) (lf 212309) (lf 11289873106964) (lf 73231)) (node (lf 32528492178) (lf 17340431398928) (lf 32528492178) (lf 32528492178)) (node (lf 109267) (lf 23399003182) (lf 109267) (lf 109267)) (node (lf 15195230801) (lf 14182007217216) (lf 15195230801) (lf 15195230801))) (node (node (lf 28494080658) (lf 221567) (lf 17615046071332) (lf 28494080658)) (node (lf 16525325867) (lf 8881049655355408) (lf 16525325867) (lf 16525325867)) (node (lf 108235) (lf 12530323844142) (lf 108235) (lf 108235)) (node (lf 65400503) (lf 8953351672225876) (lf 65400503) (lf 65400503))) (node (node (lf 13838863879) (lf 13770113454126) (lf 17620146888742) (lf 13838863879)) (node (lf 8036632797480068) (lf 8878989144779800) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 60132005) (lf 13769684058164) (lf 60132005) (lf 60132005)) (node (lf 34560925375) (lf 16799283079276) (lf 34560925375) (lf 34560925375))))) (node (node (node (node (lf 99973) (lf 17695063007424) (lf 11425701448712) (lf 99973)) (node (lf 7663276583) (lf 26220196918) (lf 23905461296) (lf 7663276583)) (node (lf 5912387943877871624) (lf 8950045084254232) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 15194165801) (lf 17069842143284) (lf 15194165801) (lf 15194165801))) (node (node (lf 22722978441) (lf 220469) (lf 8315762698642444) (lf 22722978441)) (node (lf 14910510607) (lf 33874049120) (lf 17623375990852) (lf 14910510607)) (node (lf 32132402831) (lf 14178781259816) (lf 32132402831) (lf 32132402831)) (node (lf 31869737645) (lf 14594320924730) (lf 31869737645) (lf 31869737645))) (node (node (lf 74257) (lf 202083) (lf 13076581081108) (lf 74257)) (node (lf 8470687271) (lf 17061789067280) (lf 8470687271) (lf 8470687271)) (node (lf 45591) (lf 26888671290) (lf 45591) (lf 45591)) (node (lf 17624594501840) (lf 14595397822536) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 79387) (lf 17480957361168) (lf 15964957601828) (lf 79387)) (node (lf 17062196791) (lf 23125321752) (lf 17062196791) (lf 17062196791)) (node (lf 33880910028) (lf 7472854154121262) (lf 33880910028) (lf 33880910028)) (node (lf 34559355609) (lf 34396481036) (lf 34559355609) (lf 34559355609)))) (node (node (node (lf 18098693) (lf 201993) (lf 15961199505416) (lf 18098693)) (node (lf 5335924988247821320) (lf 25195555) (lf 15970863194160) (lf 5335924988247821320)) (node (lf 8177645701663880) (lf 8458425944022040) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481411273) (lf 17074673999924) (lf 33481411273) (lf 33481411273))) (node (node (lf 37558923) (lf 220475) (lf 17623898183692) (lf 37558923)) (node (lf 16380782793894) (lf 7047339124469776) (lf 16380782793894) (lf 16380782793894)) (node (lf 15187877393) (lf 14041341785128) (lf 15187877393) (lf 15187877393)) (node (lf 17074789935) (lf 28479367226) (lf 17074789935) (lf 17074789935))) (node (node (lf 28089589385) (lf 216433) (lf 34398564372) (lf 28089589385)) (node (lf 16930540709030) (lf 16512031159312) (lf 16930540709030) (lf 16930540709030)) (node (lf 25473621) (lf 17345002141774) (lf 25473621) (lf 25473621)) (node (lf 16808995381) (lf 8458845240207436) (lf 16808995381) (lf 16808995381))) (node (node (lf 33297) (lf 26212352024) (lf 8385585177187366) (lf 33297)) (node (lf 98881) (lf 7048852026711064) (lf 98881) (lf 98881)) (node (lf 117443) (lf 8740316192483374) (lf 117443) (lf 117443)) (node (lf 66451187) (lf 14523744937002) (lf 66451187) (lf 66451187)))) (node (node (node (lf 10231303) (lf 218397) (lf 5850795049756684) (lf 10231303)) (node (lf 10492234942923786) (lf 17480969944128) (lf 16791473516594) (lf 10492234942923786)) (node (lf 14649955853) (lf 8883524630278168) (lf 14649955853) (lf 14649955853)) (node (lf 29152811) (lf 7472305472045110) (lf 29152811) (lf 29152811))) (node (node (lf 23257750155) (lf 216393) (lf 8597237945885710) (lf 23257750155)) (node (lf 10703754299199504) (lf 11564224630800) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 32401366673) (lf 14591102855208) (lf 32401366673) (lf 32401366673)) (node (lf 8953355324476590) (lf 8458018995867712) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 22293011) (lf 212349) (lf 17624974026772) (lf 22293011)) (node (lf 16255314457) (lf 8458012553416720) (lf 16255314457) (lf 16255314457)) (node (lf 47691) (lf 13217510221870) (lf 47691) (lf 47691)) (node (lf 17075377129684) (lf 17070110589006) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 23264053893) (lf 51206196) (lf 14315952304166) (lf 23264053893)) (node (lf 5840189336398889988) (lf 17062862809112) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 30722629) (lf 17341768297524) (lf 30722629) (lf 30722629)) (node (lf 66448109) (lf 28366630962) (lf 66448109) (lf 66448109)))) (node (node (node (lf 4758337232222555140) (lf 203051) (lf 8596275604768780) (lf 4758337232222555140)) (node (lf 62216845) (lf 17482447125582) (lf 16380765699128) (lf 62216845)) (node (lf 31863442061) (lf 11979751185448) (lf 31863442061) (lf 31863442061)) (node (lf 12814822679300172) (lf 14592981903414) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 9502943711335430) (lf 221525) (lf 8596276678510612) (lf 9502943711335430)) (node (lf 7664330261) (lf 11976531532816) (lf 7664330261) (lf 7664330261)) (node (lf 109141) (lf 17478146128942) (lf 109141) (lf 109141)) (node (lf 12955629021876304) (lf 8458843629594688) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 14430743) (lf 26210232336) (lf 15964957597732) (lf 14430743)) (node (lf 11056284949042202) (lf 17336668045328) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 104091) (lf 8949360842271790) (lf 104091) (lf 104091)) (node (lf 66973367) (lf 17074673999968) (lf 66973367) (lf 66973367))) (node (node (lf 5299825683971458054) (lf 17343526271022) (lf 17624978745382) (lf 5299825683971458054)) (node (lf 27041351) (lf 14039194301464) (lf 27041351) (lf 27041351)) (node (lf 29150759) (lf 25795002420) (lf 29150759) (lf 29150759)) (node (lf 17626477227198) (lf 5991532002289672) (lf 17626477227198) (lf 17626477227198))))) (node (node (node (node (lf 75403) (lf 199555) (lf 17614501858312) (lf 75403)) (node (lf 14107824679) (lf 14182432414774) (lf 16379155080240) (lf 14107824679)) (node (lf 28104298121) (lf 8739488605966360) (lf 28104298121) (lf 28104298121)) (node (lf 6489412817325690920) (lf 27674057780) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 5921439234722948) (lf 217399) (lf 16236615331852) (lf 5921439234722948)) (node (lf 5444222897720151054) (lf 17074693664880) (lf 8389851421921360) (lf 5444222897720151054)) (node (lf 16383207115918) (lf 17065010292776) (lf 16383207115918) (lf 16383207115918)) (node (lf 8460567284127916) (lf 17343110479930) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 6581132809) (lf 201065) (lf 34398560276) (lf 6581132809)) (node (lf 5586648824694721558) (lf 6767925729979408) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 61023) (lf 45137978) (lf 61023) (lf 61023)) (node (lf 65923827) (lf 8951425916250184) (lf 65923827) (lf 65923827))) (node (node (lf 79499) (lf 26212329496) (lf 34402758692) (lf 79499)) (node (lf 11197297584794670) (lf 14041898588184) (lf 11197297584794670) (lf 11197297584794670)) (node (lf 12391577405141072) (lf 8950597792862254) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 17625670871256) (lf 28358766612) (lf 17625670871256) (lf 17625670871256)))) (node (node (node (lf 43324037) (lf 203021) (lf 7331424369671176) (lf 43324037)) (node (lf 31317117577) (lf 33337176122) (lf 16248963387440) (lf 31317117577)) (node (lf 20223499) (lf 14588955371544) (lf 20223499) (lf 20223499)) (node (lf 33483510441) (lf 17488603052084) (lf 33483510441) (lf 33483510441))) (node (node (lf 40705675) (lf 213313) (lf 11289065703438) (lf 40705675)) (node (lf 6589010449) (lf 10464712994832) (lf 6589010449) (lf 6589010449)) (node (lf 15192072781) (lf 17065010295848) (lf 15192072781) (lf 15192072781)) (node (lf 32409245359) (lf 17483234322490) (lf 32409245359) (lf 32409245359))) (node (node (lf 14313150027912) (lf 207221) (lf 17617726241812) (lf 14313150027912)) (node (lf 16255315509) (lf 7050087903559696) (lf 16255315509) (lf 16255315509)) (node (lf 25473609) (lf 17345807448148) (lf 25473609) (lf 25473609)) (node (lf 16807930421) (lf 16520084242508) (lf 16807930421) (lf 16807930421))) (node (node (lf 25461273) (lf 17480959458328) (lf 14315952300070) (lf 25461273)) (node (lf 21998972989488) (lf 8737701899557912) (lf 21998972989488) (lf 21998972989488)) (node (lf 124651) (lf 17065815621678) (lf 124651) (lf 124651)) (node (lf 17488635880682) (lf 14527771484202) (lf 17488635880682) (lf 17488635880682)))) (node (node (node (lf 43848327) (lf 202021) (lf 6695219986180108) (lf 43848327)) (node (lf 31452649643) (lf 17344202864712) (lf 8598479728314418) (lf 31452649643)) (node (lf 14654151237) (lf 12530074283048) (lf 14654151237) (lf 14654151237)) (node (lf 62248619) (lf 8950049110786102) (lf 62248619) (lf 62248619))) (node (node (lf 27552717445) (lf 218445) (lf 34396991502) (lf 27552717445)) (node (lf 15450532403) (lf 23123224592) (lf 15450532403) (lf 15450532403)) (node (lf 32401363601) (lf 16515252404264) (lf 32401363601) (lf 32401363601)) (node (lf 8953285932850350) (lf 7262025213843520) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 13904389) (lf 219517) (lf 6696460157996068) (lf 13904389)) (node (lf 16255308313) (lf 8458287431325712) (lf 16255308313) (lf 16255308313)) (node (lf 63051) (lf 14591904999470) (lf 63051) (lf 63051)) (node (lf 31780467) (lf 8953900622737486) (lf 31780467) (lf 31780467))) (node (node (lf 30646816933) (lf 51206240) (lf 16789862903846) (lf 30646816933)) (node (lf 30791799493) (lf 6767926803721240) (lf 30791799493) (lf 30791799493)) (node (lf 64344805) (lf 27400369204) (lf 64344805) (lf 64344805)) (node (lf 130687) (lf 16795918985266) (lf 130687) (lf 130687)))) (node (node (node (lf 20573393543) (lf 198961) (lf 8314938064915468) (lf 20573393543)) (node (lf 8468586027) (lf 16521179750484) (lf 16383181627448) (lf 8468586027)) (node (lf 8318658068976780) (lf 7048854174194728) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32408721069) (lf 8951423500331062) (lf 32408721069) (lf 32408721069))) (node (node (lf 38084231) (lf 210267) (lf 11427312061460) (lf 38084231)) (node (lf 15717393941) (lf 8737700825816080) (lf 15717393941) (lf 15717393941)) (node (lf 6128983214411523092) (lf 27425544244) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409246417) (lf 16518473629760) (lf 32409246417) (lf 32409246417))) (node (node (lf 7656975881) (lf 13213484482576) (lf 34402754596) (lf 7656975881)) (node (lf 98476) (lf 8953892301238288) (lf 98476) (lf 98476)) (node (lf 25475661) (lf 14179586569262) (lf 25475661) (lf 25475661)) (node (lf 16271594041) (lf 17488066179168) (lf 16271594041) (lf 16271594041))) (node (node (lf 31052354215) (lf 26894700596) (lf 8386135469876266) (lf 31052354215)) (node (lf 60658375) (lf 16513104901144) (lf 60658375) (lf 60658375)) (node (lf 61198023) (lf 14045636759604) (lf 61198023) (lf 61198023)) (node (lf 34560932601) (lf 8313700577454088) (lf 34560932601) (lf 34560932601)))))) (node (node (node (node (node (lf 5639) (lf 34560926401) (lf 6274106492733448) (lf 5639)) (node (lf 15829951401606) (lf 25192483) (lf 16790399774762) (lf 15829951401606)) (node (lf 14114132549) (lf 7190826466705432) (lf 14114132549) (lf 14114132549)) (node (lf 60657319) (lf 17069305270324) (lf 60657319) (lf 60657319))) (node (node (lf 27022135943) (lf 197939) (lf 18805186572) (lf 27022135943)) (node (lf 14911036967) (lf 17483252431956) (lf 16799258171448) (lf 14911036967)) (node (lf 6020121941324106766) (lf 8878441536445480) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32408718029) (lf 8742241411588150) (lf 32408718029) (lf 32408718029))) (node (node (lf 27829019279) (lf 211297) (lf 17614505004052) (lf 27829019279)) (node (lf 10840642020722708) (lf 13213483690000) (lf 10840642020722708) (lf 10840642020722708)) (node (lf 7755433910044820) (lf 33331146804) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32408720081) (lf 7262026287585352) (lf 32408720081) (lf 32408720081))) (node (node (lf 5047131659050690568) (lf 14594739316752) (lf 8175028430464036) (lf 5047131659050690568)) (node (lf 8740697655) (lf 6766964731039768) (lf 8740697655) (lf 8740697655)) (node (lf 47701) (lf 7190829419495470) (lf 47701) (lf 47701)) (node (lf 13237654830239800) (lf 14311926571016) (lf 13237654830239800) (lf 13237654830239800)))) (node (node (node (lf 3412485) (lf 205711) (lf 15961199501320) (lf 3412485)) (node (lf 7661177353) (lf 16518894641206) (lf 27938287664) (lf 7661177353)) (node (lf 31325522569) (lf 14039199553560) (lf 31325522569) (lf 31325522569)) (node (lf 32407670441) (lf 17070915889204) (lf 32407670441) (lf 32407670441))) (node (node (lf 7048439728771716) (lf 202041) (lf 8386956077071372) (lf 7048439728771716)) (node (lf 32128196267) (lf 5921439209238544) (lf 17624989755472) (lf 32128196267)) (node (lf 15187877453) (lf 7471616398224424) (lf 15187877453) (lf 15187877453)) (node (lf 15195756111) (lf 16519547359290) (lf 15195756111) (lf 15195756111))) (node (node (lf 12853773) (lf 200045) (lf 17616115622932) (lf 12853773)) (node (lf 33201942195) (lf 8738250581634064) (lf 33201942195) (lf 33201942195)) (node (lf 111303) (lf 14183100881992) (lf 111303) (lf 111303)) (node (lf 125557) (lf 8883531072729160) (lf 125557) (lf 125557))) (node (node (lf 97434) (lf 13426107645976) (lf 17620146364452) (lf 97434)) (node (lf 34276212399) (lf 17065555587096) (lf 34276212399) (lf 34276212399)) (node (lf 58983) (lf 14179591298094) (lf 58983) (lf 58983)) (node (lf 33356411) (lf 14523743364132) (lf 33356411) (lf 33356411)))) (node (node (node (lf 43330181) (lf 214291) (lf 8388192490790920) (lf 43330181)) (node (lf 87595) (lf 14182435036224) (lf 34422185008) (lf 87595)) (node (lf 53843595) (lf 16513104920600) (lf 53843595) (lf 53843595)) (node (lf 8460291869348008) (lf 16517131433014) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 7118946179815563) (lf 198981) (lf 8385307078052878) (lf 7118946179815563)) (node (lf 15183667753) (lf 11842336346128) (lf 15183667753) (lf 15183667753)) (node (lf 15187874321) (lf 7472303592996904) (lf 15187874321) (lf 15187874321)) (node (lf 32409231023) (lf 17074673999930) (lf 32409231023) (lf 32409231023))) (node (node (lf 13380115) (lf 214393) (lf 17620142170132) (lf 13380115)) (node (lf 16255315497) (lf 8457462797598736) (lf 16255315497) (lf 16255315497)) (node (lf 56994505) (lf 34136456288) (lf 56994505) (lf 56994505)) (node (lf 34021435093) (lf 8883531609600076) (lf 34021435093) (lf 34021435093))) (node (node (lf 26147) (lf 13426111840296) (lf 12254361707558) (lf 26147)) (node (lf 101059) (lf 13214557431832) (lf 101059) (lf 101059)) (node (lf 28627557) (lf 24442858548) (lf 28627557) (lf 28627557)) (node (lf 26130208839772) (lf 34404345386) (lf 26130208839772) (lf 26130208839772)))) (node (node (node (lf 13628773830791) (lf 200999) (lf 5851894561392652) (lf 13628773830791)) (node (lf 23264578189) (lf 17069861826636) (lf 17623371272242) (lf 23264578189)) (node (lf 5984586550283110412) (lf 14179341737000) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 61707947) (lf 7473130105772086) (lf 61707947) (lf 61707947))) (node (node (lf 14041896524426) (lf 218447) (lf 5851895635134484) (lf 14041896524426)) (node (lf 32662972051) (lf 23123247120) (lf 32662972051) (lf 32662972051)) (node (lf 16520779501712) (lf 8953895522463784) (lf 16520779501712) (lf 16520779501712)) (node (lf 15195755089) (lf 8880506341988416) (lf 15195755089) (lf 15195755089))) (node (node (lf 28628560517) (lf 215423) (lf 6274522567693348) (lf 28628560517)) (node (lf 5624718865319612440) (lf 14587881629712) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 113355) (lf 7049404735319086) (lf 113355) (lf 113355)) (node (lf 65400563) (lf 17483234328660) (lf 65400563) (lf 65400563))) (node (node (lf 7394316839) (lf 13424771230766) (lf 17618536269862) (lf 7394316839)) (node (lf 7473132551373956) (lf 12527371054104) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245541) (lf 33317483572) (lf 62245541) (lf 62245541)) (node (lf 6885977045520137278) (lf 67216952) (lf 6885977045520137278) (lf 6885977045520137278))))) (node (node (node (node (lf 69253) (lf 34559353537) (lf 8596275067897864) (lf 69253)) (node (lf 7661178405) (lf 33337176116) (lf 8389846321647658) (lf 7661178405)) (node (lf 5912387943877872708) (lf 8457463871340568) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16267923017) (lf 14595931543604) (lf 16267923017) (lf 16267923017))) (node (node (lf 22722974341) (lf 212277) (lf 16374054805516) (lf 22722974341)) (node (lf 6319525391) (lf 33317503011) (lf 8388199738548286) (lf 6319525391)) (node (lf 32132931271) (lf 13216704915496) (lf 32132931271) (lf 32132931271)) (node (lf 32408705709) (lf 13769684058170) (lf 32408705709) (lf 32408705709))) (node (node (lf 54337159) (lf 218465) (lf 17615041877012) (lf 54337159)) (node (lf 8470687283) (lf 14587878467600) (lf 8470687283) (lf 8470687283)) (node (lf 45651) (lf 24472764470) (lf 45651) (lf 45651)) (node (lf 16593399697616) (lf 7473269960645704) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 56701588) (lf 16518884679696) (lf 17616119817252) (lf 56701588)) (node (lf 17062723127) (lf 8737289582694424) (lf 17062723127) (lf 17062723127)) (node (lf 58043085) (lf 8738941802938414) (lf 58043085) (lf 58043085)) (node (lf 33485089513) (lf 14522663326732) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 9705989) (lf 220075) (lf 8597237140579336) (lf 9705989)) (node (lf 14107828777) (lf 27431573562) (lf 32779563056) (lf 14107828777)) (node (lf 7614145052117128) (lf 8950869717981208) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33483510501) (lf 33317503028) (lf 33483510501) (lf 33483510501))) (node (node (lf 19667467) (lf 212283) (lf 17623361310732) (lf 19667467)) (node (lf 32123997839) (lf 6414020422152208) (lf 17624996046952) (lf 32123997839)) (node (lf 10892382737) (lf 8878991292263464) (lf 10892382737) (lf 10892382737)) (node (lf 15195741743) (lf 27674057786) (lf 15195741743) (lf 15195741743))) (node (node (lf 21258769) (lf 197999) (lf 16237689073684) (lf 21258769)) (node (lf 33067462322) (lf 14038120559632) (lf 33067462322) (lf 33067462322)) (node (lf 126663) (lf 16520099979340) (lf 126663) (lf 126663)) (node (lf 15733664309) (lf 14183617829964) (lf 15733664309) (lf 15733664309))) (node (node (lf 12817) (lf 14594741413912) (lf 17624172911652) (lf 12817)) (node (lf 66944695) (lf 6415533324393496) (lf 66944695) (lf 66944695)) (node (lf 118501) (lf 8951010109725742) (lf 118501) (lf 118501)) (node (lf 32302651) (lf 14522670142502) (lf 32302651) (lf 32302651)))) (node (node (node (lf 69127) (lf 212253) (lf 17624970881032) (lf 69127)) (node (lf 10488934797427722) (lf 17068231524387) (lf 14317562916914) (lf 10488934797427722)) (node (lf 105037) (lf 8742237385056280) (lf 105037) (lf 105037)) (node (lf 120427) (lf 7050093003833398) (lf 120427) (lf 120427))) (node (node (lf 20193805) (lf 211273) (lf 34396987406) (lf 20193805)) (node (lf 10703754299202600) (lf 6766963657297936) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 28105874065) (lf 13766469128232) (lf 28105874065) (lf 28105874065)) (node (lf 34288291503) (lf 7261750335934528) (lf 34288291503) (lf 34288291503))) (node (node (lf 47003283) (lf 199555) (lf 8601224480872468) (lf 47003283)) (node (lf 16257413685) (lf 7191375148781584) (lf 16257413685) (lf 16257413685)) (node (lf 56988313) (lf 17488615111804) (lf 56988313) (lf 56988313)) (node (lf 34021427925) (lf 8881057976854606) (lf 34021427925) (lf 34021427925))) (node (node (lf 10280713976038404) (lf 17343524698152) (lf 8597241167111206) (lf 10280713976038404)) (node (lf 11428729413) (lf 14588952209432) (lf 11428729413) (lf 11428729413)) (node (lf 30726757) (lf 24452820020) (lf 30726757) (lf 30726757)) (node (lf 67500789) (lf 32779576880) (lf 67500789) (lf 67500789)))) (node (node (node (lf 9808650761) (lf 216361) (lf 6696319497816076) (lf 9808650761)) (node (lf 45435533) (lf 27700019278) (lf 17624176581682) (lf 45435533)) (node (lf 31864494789) (lf 17065559781416) (lf 31864494789) (lf 31864494789)) (node (lf 16806894181) (lf 7473267544726582) (lf 16806894181) (lf 16806894181))) (node (node (lf 10607664647) (lf 214357) (lf 6696320571557908) (lf 10607664647)) (node (lf 63530642) (lf 17477870353424) (lf 63530642) (lf 63530642)) (node (lf 108227) (lf 13767294357550) (lf 108227) (lf 108227)) (node (lf 15195230769) (lf 8458431312731200) (lf 15195230769) (lf 15195230769))) (node (node (lf 14588969297028) (lf 51167267) (lf 12254091698212) (lf 14588969297028)) (node (lf 11052161375425562) (lf 8951418400057360) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 128723) (lf 8456779629358126) (lf 128723) (lf 128723)) (node (lf 66973427) (lf 8883532683341908) (lf 66973427) (lf 66973427))) (node (node (lf 5298136284355380230) (lf 14182430317614) (lf 17623368126502) (lf 5298136284355380230)) (node (lf 101959) (lf 8949357889481752) (lf 101959) (lf 101959)) (node (lf 118375) (lf 14044563013684) (lf 118375) (lf 118375)) (node (lf 34291441343) (lf 34423760979) (lf 34291441343) (lf 34291441343))))) (node (node (node (node (lf 71303) (lf 17695061958848) (lf 6696456399899656) (lf 71303)) (node (lf 6587436553) (lf 13426115510326) (lf 14317562913840) (lf 6587436553)) (node (lf 28104298181) (lf 7472851201331224) (lf 28104298181) (lf 28104298181)) (node (lf 16267907625) (lf 17344721098804) (lf 16267907625) (lf 16267907625))) (node (node (lf 27017945737) (lf 210231) (lf 8386131443344396) (lf 27017945737)) (node (lf 14914706983) (lf 34124382243) (lf 17623912863812) (lf 14914706983)) (node (lf 16383207118022) (lf 14591099693096) (lf 16383207118022) (lf 16383207118022)) (node (lf 34019318445) (lf 25795002426) (lf 34019318445) (lf 34019318445))) (node (node (lf 4464141) (lf 207203) (lf 16237689069588) (lf 4464141)) (node (lf 7664848407) (lf 17336668022800) (lf 7664848407) (lf 7664848407)) (node (lf 42567) (lf 27425544250) (lf 42567) (lf 42567)) (node (lf 124531) (lf 8458844703336520) (lf 124531) (lf 124531))) (node (node (lf 30235) (lf 26217623576) (lf 16239836557348) (lf 30235)) (node (lf 17062196783) (lf 12530070088728) (lf 17062196783) (lf 17062196783)) (node (lf 49759) (lf 13767274434606) (lf 49759) (lf 49759)) (node (lf 34559349465) (lf 34396487180) (lf 34559349465) (lf 34559349465)))) (node (node (node (lf 18106885) (lf 206089) (lf 16236078460936) (lf 18106885)) (node (lf 22726658697) (lf 25200186) (lf 16245742149680) (lf 22726658697)) (node (lf 8177645701662856) (lf 8739900922829848) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33481411241) (lf 17349552955444) (lf 33481411241) (lf 33481411241))) (node (node (lf 40704651) (lf 197951) (lf 17624971929612) (lf 40704651)) (node (lf 16378768215182) (lf 7188076613873680) (lf 16378768215182) (lf 16378768215182)) (node (lf 13040392777) (lf 14591099696168) (lf 13040392777) (lf 13040392777)) (node (lf 6597710796861000750) (lf 16521157978170) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 28089588361) (lf 218023) (lf 8316588406111252) (lf 28089588361)) (node (lf 8739122741) (lf 17061789070352) (lf 8739122741) (lf 8739122741)) (node (lf 23374409) (lf 17482441096270) (lf 23374409) (lf 23374409)) (node (lf 16271067701) (lf 8740320219015244) (lf 16271067701) (lf 16271067701))) (node (node (lf 49681) (lf 16518886776856) (lf 17615046595622) (lf 49681)) (node (lf 8740696625) (lf 7259958260816920) (lf 8740696625) (lf 8740696625)) (node (lf 120551) (lf 8881053681887278) (lf 120551) (lf 120551)) (node (lf 66451179) (lf 28364533802) (lf 66451179) (lf 66451179)))) (node (node (node (lf 10235399) (lf 220445) (lf 10189285632012) (lf 10235399)) (node (lf 23533541003) (lf 14595423774792) (lf 34406428722) (lf 23533541003)) (node (lf 14651005509) (lf 8953893374980120) (lf 14651005509) (lf 14651005509)) (node (lf 62773995) (lf 13218592358454) (lf 62773995) (lf 62773995))) (node (node (lf 27552717451) (lf 218441) (lf 17616114050062) (lf 27552717451)) (node (lf 91699) (lf 8737288508952592) (lf 91699) (lf 91699)) (node (lf 32401365705) (lf 8740315387177000) (lf 32401365705) (lf 32401365705)) (node (lf 8460704723606702) (lf 8739493974675520) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 13906453) (lf 213919) (lf 11429457447972) (lf 13906453)) (node (lf 8739115545) (lf 8739487532224528) (lf 8739115545) (lf 8739115545)) (node (lf 63069) (lf 13767268132910) (lf 63069) (lf 63069)) (node (lf 17350255036628) (lf 17344989544526) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 30781297317) (lf 51206202) (lf 15965226037286) (lf 30781297317)) (node (lf 5840189336935760900) (lf 17337741764632) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30722597) (lf 17479207775284) (lf 30722597) (lf 30722597)) (node (lf 66448093) (lf 14526162962482) (lf 66448093) (lf 66448093)))) (node (node (node (lf 4758337233296296964) (lf 207147) (lf 11426236222476) (lf 4758337233296296964)) (node (lf 16241060825228) (lf 28479367203) (lf 16793889441848) (lf 16241060825228)) (node (lf 8318658068976836) (lf 6415535471877160) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12815647313021004) (lf 8458842287417398) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 38084235) (lf 210263) (lf 17614236567572) (lf 38084235)) (node (lf 15718443571) (lf 6767375974161424) (lf 15718443571) (lf 15718443571)) (node (lf 15725791765) (lf 24472742964) (lf 15725791765) (lf 15725791765)) (node (lf 12955629020815408) (lf 8740318608402496) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 14429715) (lf 13424763366416) (lf 16239836553252) (lf 14429715)) (node (lf 11056284544029722) (lf 17474107523088) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 128667) (lf 13217510224942) (lf 128667) (lf 128667)) (node (lf 64868023) (lf 17349552955488) (lf 64868023) (lf 64868023))) (node (node (lf 24607806119) (lf 17480965225518) (lf 22831718442) (lf 24607806119)) (node (lf 20745735) (lf 14176633779224) (lf 20745735) (lf 20745735)) (node (lf 6453313995429153830) (lf 16518473613364) (lf 6453313995429153830) (lf 6453313995429153830)) (node (lf 17626477223102) (lf 6273006981097480) (lf 17626477223102) (lf 17626477223102))))) (node (node (node (node (lf 99979) (lf 199939) (lf 11700579357704) (lf 99979)) (node (lf 14103629321) (lf 14594749278262) (lf 16791473513520) (lf 14103629321)) (node (lf 31325523593) (lf 8880226095370264) (lf 31325523593) (lf 31325523593)) (node (lf 6489413298765205544) (lf 17070110579764) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 7047339141565572) (lf 219447) (lf 16374054809612) (lf 7047339141565572)) (node (lf 25681548967) (lf 17349571573872) (lf 17623379136592) (lf 25681548967)) (node (lf 16383071587470) (lf 17339889248296) (lf 16383071587470) (lf 16383071587470)) (node (lf 8882986311850156) (lf 17480549957690) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 12853775) (lf 202089) (lf 12251945788436) (lf 12853775)) (node (lf 5588619561984091174) (lf 7190138198191120) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 60999) (lf 32257400890) (lf 60999) (lf 60999)) (node (lf 64349875) (lf 16519547371592) (lf 64349875) (lf 64349875))) (node (node (lf 10765) (lf 13424765463576) (lf 8386959298296868) (lf 10765)) (node (lf 25954184879) (lf 14179337542680) (lf 25954184879) (lf 25954184879)) (node (lf 52837) (lf 7262022797924398) (lf 52837) (lf 52837)) (node (lf 17144231350488) (lf 14526155098132) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 51712645) (lf 206093) (lf 7331836686534664) (lf 51712645)) (node (lf 22726396040) (lf 33874049082) (lf 16386402865200) (lf 22726396040)) (node (lf 28089931) (lf 8458838260885528) (lf 28089931) (lf 28089931)) (node (lf 32407655081) (lf 13218583966774) (lf 32407655081) (lf 32407655081))) (node (node (lf 44899979) (lf 215361) (lf 6274107298039822) (lf 44899979)) (node (lf 15179472425) (lf 8454714018508816) (lf 15179472425) (lf 15179472425)) (node (lf 13040392721) (lf 17339889251368) (lf 13040392721) (lf 13040392721)) (node (lf 34288819943) (lf 32241664058) (lf 34288819943) (lf 34288819943))) (node (node (lf 27955371148) (lf 209269) (lf 7331838297147412) (lf 27955371148)) (node (lf 8739122729) (lf 7190825392963600) (lf 8739122729) (lf 8739122729)) (node (lf 31769177) (lf 17483246402644) (lf 31769177) (lf 31769177)) (node (lf 15729994293) (lf 17069842153548) (lf 15729994293) (lf 15729994293))) (node (node (lf 25461265) (lf 26217631784) (lf 15965226033190) (lf 25461265)) (node (lf 67470015) (lf 8878439388961816) (lf 67470015) (lf 67470015)) (node (lf 120515) (lf 17340694577198) (lf 120515) (lf 120515)) (node (lf 129661) (lf 15971283161130) (lf 129661) (lf 129661)))) (node (node (node (lf 52236935) (lf 204069) (lf 8313701114325004) (lf 52236935)) (node (lf 16103756617354) (lf 17481641819208) (lf 17618539415602) (lf 16103756617354)) (node (lf 14649952781) (lf 23129519144) (lf 14649952781) (lf 14649952781)) (node (lf 65920747) (lf 7472855227863094) (lf 65920747) (lf 65920747))) (node (node (lf 27560059533) (lf 210255) (lf 17618529978382) (lf 27560059533)) (node (lf 7933290003) (lf 12530067991568) (lf 7933290003) (lf 7933290003)) (node (lf 16520780028104) (lf 17065010315304) (lf 16520780028104) (lf 16520780028104)) (node (lf 123505) (lf 7473131447949376) (lf 123505) (lf 123505))) (node (node (lf 22292997) (lf 221565) (lf 7329778860313636) (lf 22292997)) (node (lf 5622748059043647512) (lf 8950868644239376) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 38427) (lf 23379077166) (lf 38427) (lf 38427)) (node (lf 33354359) (lf 8954175500646478) (lf 33354359) (lf 33354359))) (node (node (lf 15691170269828) (lf 33337202808) (lf 34403282982) (lf 15691170269828)) (node (lf 28641168005) (lf 7049401782529048) (lf 28641168005) (lf 28641168005)) (node (lf 61196997) (lf 27669328948) (lf 61196997) (lf 61196997)) (node (lf 13449173917031518) (lf 34415141938) (lf 13449173917031518) (lf 13449173917031518)))) (node (node (node (lf 22720877191) (lf 201009) (lf 8385306809617420) (lf 22720877191)) (node (lf 6589011471) (lf 17070935568468) (lf 16795500060728) (lf 6589011471)) (node (lf 8318657665534092) (lf 7189591663598632) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34019333837) (lf 16517131452470) (lf 34019333837) (lf 34019333837))) (node (node (lf 23526186631) (lf 212315) (lf 6696458010512404) (lf 23526186631)) (node (lf 7664323093) (lf 8878438315219984) (lf 7664323093) (lf 7664323093)) (node (lf 32940337813) (lf 27693980724) (lf 32940337813) (lf 32940337813)) (node (lf 34557255401) (lf 17068231540800) (lf 34557255401) (lf 34557255401))) (node (node (lf 6564361) (lf 13426105548816) (lf 12254093272100) (lf 6564361)) (node (lf 66158764) (lf 8954167179147280) (lf 66158764) (lf 66158764)) (node (lf 32817757) (lf 14591905002542) (lf 32817757) (lf 32817757)) (node (lf 16271069753) (lf 17488603052128) (lf 16271069753) (lf 16271069753))) (node (node (lf 24607805063) (lf 27700010036) (lf 8597241703982122) (lf 24607805063)) (node (lf 52792967) (lf 17062862812184) (lf 52792967) (lf 52792967)) (node (lf 61197991) (lf 14183076237364) (lf 61197991) (lf 61197991)) (node (lf 34560932593) (lf 8595175556261896) (lf 34560932593) (lf 34560932593)))))) (node (node (node (node (node (lf 9735) (lf 34560406257) (lf 11288262494216) (lf 9735)) (node (lf 15829952974470) (lf 25200180) (lf 34404331562) (lf 15829952974470)) (node (lf 10890807817) (lf 7261195211407384) (lf 10890807817) (lf 10890807817)) (node (lf 119401) (lf 17344184225844) (lf 119401) (lf 119401))) (node (node (lf 20573393541) (lf 199987) (lf 13075507339276) (lf 20573393541)) (node (lf 8468585999) (lf 32241664035) (lf 34421659704) (lf 8468585999)) (node (lf 6020685853485732878) (lf 8948810281147432) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32408717997) (lf 8882978900992054) (lf 32408717997) (lf 32408717997))) (node (node (lf 45948555) (lf 213345) (lf 6274520420209684) (lf 45948555)) (node (lf 10844765592773652) (lf 13763241601040) (lf 10844765592773652) (lf 10844765592773652)) (node (lf 8600134121530516) (lf 33868019764) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557254353) (lf 7473132521691208) (lf 34557254353) (lf 34557254353))) (node (node (lf 29165431433) (lf 19352536592) (lf 8315765919867940) (lf 29165431433)) (node (lf 8740697647) (lf 7189177199251480) (lf 8740697647) (lf 8740697647)) (node (lf 32815693) (lf 7472304398303278) (lf 32815693) (lf 32815693)) (node (lf 13237654830231608) (lf 14527762571272) (lf 13237654830231608) (lf 13237654830231608)))) (node (node (node (lf 9703941) (lf 206083) (lf 34395414536) (lf 9703941)) (node (lf 14107824677) (lf 17480967322678) (lf 31165804592) (lf 14107824677)) (node (lf 31329723081) (lf 8458288505067544) (lf 31329723081) (lf 31329723081)) (node (lf 33481412297) (lf 17345794844724) (lf 33481412297) (lf 33481412297))) (node (node (lf 71179) (lf 205113) (lf 17618529454092) (lf 71179)) (node (lf 32123999887) (lf 11840188854288) (lf 8390129521055848) (lf 32123999887)) (node (lf 10892384785) (lf 12529518537768) (lf 10892384785) (lf 10892384785)) (node (lf 15195754063) (lf 14595931543610) (lf 15195754063) (lf 15195754063))) (node (node (lf 10884489741) (lf 203117) (lf 13488899518484) (lf 10884489741)) (node (lf 33199842983) (lf 8878988071037968) (lf 33199842983) (lf 33199842983)) (node (lf 126681) (lf 26888683592) (lf 126681) (lf 126681)) (node (lf 16808995443) (lf 8953899817431112) (lf 16808995443) (lf 16808995443))) (node (node (lf 49886350) (lf 13770107686936) (lf 17623367602212) (lf 49886350)) (node (lf 66945727) (lf 17340433496088) (lf 66945727) (lf 66945727)) (node (lf 52803) (lf 8458428896812078) (lf 52803) (lf 52803)) (node (lf 32831035) (lf 28362960932) (lf 32831035) (lf 32831035)))) (node (node (node (lf 51718789) (lf 206101) (lf 8599298724896776) (lf 51718789)) (node (lf 7931188747) (lf 14594751899712) (lf 34423760944) (lf 7931188747)) (node (lf 61710027) (lf 17062862831640) (lf 61710027) (lf 61710027)) (node (lf 8741766846058664) (lf 17066889344054) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 72205) (lf 202053) (lf 17614503431182) (lf 72205)) (node (lf 15179469329) (lf 11564213096464) (lf 15179469329) (lf 15179469329)) (node (lf 15192072721) (lf 13216713310248) (lf 15192072721) (lf 15192072721)) (node (lf 34288293583) (lf 17350626701370) (lf 34288293583) (lf 34288293583))) (node (node (lf 4938833749578622995) (lf 215971) (lf 8600949602963476) (lf 4938833749578622995)) (node (lf 16255315481) (lf 8738937776406544) (lf 16255315481) (lf 16255315481)) (node (lf 65385173) (lf 17487004499056) (lf 65385173) (lf 65385173)) (node (lf 34022484709) (lf 14596203128910) (lf 34022484709) (lf 34022484709))) (node (node (lf 84517) (lf 26216546344) (lf 6697285060158502) (lf 84517)) (node (lf 102083) (lf 13764315342872) (lf 102083) (lf 102083)) (node (lf 30724709) (lf 13218583964724) (lf 30724709) (lf 30724709)) (node (lf 67500795) (lf 34415137834) (lf 67500795) (lf 67500795)))) (node (node (node (lf 70153) (lf 202023) (lf 11288797267980) (lf 70153)) (node (lf 45438605) (lf 17344739735628) (lf 8601228507404338) (lf 45438605)) (node (lf 28105348749) (lf 14591658600488) (lf 28105348749) (lf 28105348749)) (node (lf 8812479994762410) (lf 14043226085430) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14041895736452) (lf 221519) (lf 11289871009812) (lf 14041895736452)) (node (lf 47802002) (lf 16515797671952) (lf 47802002) (lf 47802002)) (node (lf 43603) (lf 8954170400372776) (lf 43603) (lf 43603)) (node (lf 15195755057) (lf 8950875086690368) (lf 15195755057) (lf 15195755057))) (node (node (lf 20440228996) (lf 217471) (lf 11704337454116) (lf 20440228996)) (node (lf 8471209515) (lf 8458837187143696) (lf 8471209515) (lf 8471209515)) (node (lf 128733) (lf 7260510969424942) (lf 128733) (lf 128733)) (node (lf 66974455) (lf 8742245438120020) (lf 66974455) (lf 66974455))) (node (node (lf 7394315783) (lf 26218099758) (lf 8177090283216934) (lf 7394315783)) (node (lf 8036082504795268) (lf 8456776676568088) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64342725) (lf 33855403060) (lf 64342725) (lf 64342725)) (node (lf 34560929519) (lf 16795923703876) (lf 34560929519) (lf 34560929519))))) (node (node (node (node (lf 71301) (lf 17695063011568) (lf 17614233421832) (lf 71301)) (node (lf 5513169417) (lf 33874049076) (lf 17623369175082) (lf 5513169417)) (node (lf 5911824443228325896) (lf 8738938850148376) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16270021193) (lf 27405621300) (lf 16270021193) (lf 16270021193))) (node (node (lf 27017941637) (lf 214325) (lf 34396463116) (lf 27017941637)) (node (lf 14910510631) (lf 33317503043) (lf 17624179727422) (lf 14910510631)) (node (lf 32132931215) (lf 13766462826536) (lf 32132931215) (lf 32132931215)) (node (lf 34019330765) (lf 14044563013690) (lf 34019330765) (lf 34019330765))) (node (node (lf 54353551) (lf 220075) (lf 12251944214548) (lf 54353551)) (node (lf 7664854567) (lf 19352545296) (lf 7664854567) (lf 7664854567)) (node (lf 45639) (lf 17341780916278) (lf 45639) (lf 45639)) (node (lf 17624595028176) (lf 14183080959048) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 29031213192) (lf 17068640497680) (lf 13491047002148) (lf 29031213192)) (node (lf 17062723119) (lf 8948395816800280) (lf 17062723119) (lf 17062723119)) (node (lf 66435797) (lf 7191379175313454) (lf 66435797) (lf 66435797)) (node (lf 34559356649) (lf 14523737072652) (lf 34559356649) (lf 34559356649)))) (node (node (node (lf 18094597) (lf 210183) (lf 17616112477192) (lf 18094597)) (node (lf 14105727497) (lf 27700010042) (lf 67137584) (lf 14105727497)) (node (lf 8177095005538440) (lf 7473263518194712) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32407669449) (lf 33855422516) (lf 32407669449) (lf 32407669449))) (node (node (lf 11279883) (lf 215355) (lf 8390117173024780) (lf 11279883)) (node (lf 32128196239) (lf 10464703033360) (lf 17624191786092) (lf 32128196239)) (node (lf 15192072783) (lf 8949360036965416) (lf 15192072783) (lf 15192072783)) (node (lf 17074802255) (lf 16520352668730) (lf 17074802255) (lf 17074802255))) (node (node (lf 19499129481) (lf 205711) (lf 16375128551444) (lf 19499129481)) (node (lf 33065624742) (lf 14587878470672) (lf 33065624742) (lf 33065624742)) (node (lf 33074291910) (lf 17069855797324) (lf 33074291910) (lf 33074291910)) (node (lf 16808995429) (lf 8458432923343948) (lf 16808995429) (lf 16808995429))) (node (node (lf 33305) (lf 20426278424) (lf 17624978221092) (lf 33305)) (node (lf 66944687) (lf 11977605274648) (lf 66944687) (lf 66944687)) (node (lf 120549) (lf 14591908161582) (lf 120549) (lf 120549)) (node (lf 32298555) (lf 34415135782) (lf 32298555) (lf 32298555)))) (node (node (node (lf 3936775) (lf 215325) (lf 9776968768524) (lf 3936775)) (node (lf 10492234943714850) (lf 17068653080640) (lf 15966836650034) (lf 10492234943714850)) (node (lf 10891859469) (lf 8882974874460184) (lf 10891859469) (lf 10891859469)) (node (lf 29153899) (lf 7190830493237302) (lf 29153899) (lf 29153899))) (node (node (lf 20191749) (lf 213321) (lf 12251140482062) (lf 20191749)) (node (lf 10703752285147152) (lf 7048438636105744) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 32401366729) (lf 7473128226723880) (lf 32401366729) (lf 32401366729)) (node (lf 34288279215) (lf 7472856570040384) (lf 34288279215) (lf 34288279215))) (node (node (lf 14455021316243) (lf 201607) (lf 17623900280852) (lf 14455021316243)) (node (lf 7664325145) (lf 7472850127589392) (lf 7664325145) (lf 7664325145)) (node (lf 65385113) (lf 12530312833070) (lf 65385113) (lf 65385113)) (node (lf 17350658483428) (lf 8951426721556558) (lf 17350658483428) (lf 17350658483428))) (node (node (lf 5263726380768838660) (lf 17480963652648) (lf 17616120341542) (lf 5263726380768838660)) (node (lf 13578310213) (lf 20426287128) (lf 13578310213) (lf 13578310213)) (node (lf 28625477) (lf 16517131430964) (lf 28625477) (lf 28625477)) (node (lf 67500781) (lf 32779583024) (lf 67500781) (lf 67500781)))) (node (node (node (lf 9808654857) (lf 197931) (lf 8314800625960972) (lf 9808654857)) (node (lf 62216869) (lf 17070130262094) (lf 17624981891122) (lf 62216869)) (node (lf 28105345677) (lf 17340437690408) (lf 28105345677) (lf 28105345677)) (node (lf 16806894157) (lf 14180665039926) (lf 16806894157) (lf 16806894157))) (node (node (lf 10615529999) (lf 217429) (lf 8314801699702804) (lf 10615529999)) (node (lf 32528492178) (lf 11976529959952) (lf 32528492178) (lf 32528492178)) (node (lf 124627) (lf 23399022638) (lf 124627) (lf 124627)) (node (lf 15195218481) (lf 8739906291539008) (lf 15195218481) (lf 15195218481))) (node (node (lf 28493292676) (lf 13420736819216) (lf 22026412068) (lf 28493292676)) (node (lf 11056284949046314) (lf 16512031178768) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 108187) (lf 8738254608165934) (lf 108187) (lf 108187)) (node (lf 64874167) (lf 8953901428043860) (lf 64874167) (lf 64874167))) (node (node (lf 5299825684777029154) (lf 26218119214) (lf 17623904999462) (lf 5299825684777029154)) (node (lf 20746823) (lf 13214557434904) (lf 20746823) (lf 20746823)) (node (lf 29151847) (lf 14182002491444) (lf 29151847) (lf 29151847)) (node (lf 34290392767) (lf 7327988395808776) (lf 34290392767) (lf 34290392767))))) (node (node (node (node (lf 75399) (lf 17694793523392) (lf 7329775102217224) (lf 75399)) (node (lf 14105727527) (lf 13770115551286) (lf 15966836646960) (lf 14105727527)) (node (lf 31325523653) (lf 13764321644568) (lf 31325523653) (lf 31325523653)) (node (lf 6489413298765219880) (lf 17482160576564) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 27022140041) (lf 213303) (lf 8597237677450252) (lf 27022140041)) (node (lf 14910508559) (lf 34124382275) (lf 17624181300292) (lf 14910508559)) (node (lf 14321487285390) (lf 22573770792) (lf 14321487285390) (lf 14321487285390)) (node (lf 8882986311862476) (lf 16518473613370) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 6581132813) (lf 216423) (lf 16375128547348) (lf 6581132813)) (node (lf 15986880039) (lf 17474107500560) (lf 15986880039) (lf 15986880039)) (node (lf 61011) (lf 27693980730) (lf 61011) (lf 61011)) (node (lf 30729779) (lf 8740319682144328) (lf 30729779) (lf 30729779))) (node (node (lf 15480331) (lf 13423691717656) (lf 16377276035108) (lf 15480331)) (node (lf 17062194735) (lf 23125324824) (lf 17062194735) (lf 17062194735)) (node (lf 48719) (lf 8458016579948590) (lf 48719) (lf 48719)) (node (lf 9024343486091480) (lf 14522663851022) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 37032581) (lf 208137) (lf 16785836371976) (lf 37032581)) (node (lf 31317118629) (lf 51167290) (lf 16383181627440) (lf 31317118629)) (node (lf 104011) (lf 8880638412233752) (lf 104011) (lf 104011)) (node (lf 31332864681) (lf 17350626701364) (lf 31332864681) (lf 31332864681))) (node (node (lf 44898955) (lf 209815) (lf 5850795318192142) (lf 44898955)) (node (lf 16380782791822) (lf 7258445358575632) (lf 16380782791822) (lf 16380782791822)) (node (lf 15187876425) (lf 22573773864) (lf 15187876425) (lf 15187876425)) (node (lf 34288819947) (lf 17070915889210) (lf 34288819947) (lf 34288819947))) (node (node (lf 19498866824) (lf 219505) (lf 8386957150813204) (lf 19498866824)) (node (lf 7664855593) (lf 17336668025872) (lf 7664855593) (lf 7664855593)) (node (lf 31765077) (lf 28499296340) (lf 31765077) (lf 31765077)) (node (lf 16271059509) (lf 8881057708419148) (lf 16271059509) (lf 16271059509))) (node (node (lf 49729) (lf 17068642594840) (lf 12254360133670) (lf 49729)) (node (lf 17071673) (lf 7471064494922776) (lf 17071673) (lf 17071673)) (node (lf 124647) (lf 8951422426589230) (lf 124647) (lf 124647)) (node (lf 66975475) (lf 14525355555882) (lf 66975475) (lf 66975475)))) (node (node (node (lf 4722237929827078151) (lf 198949) (lf 6273007517968396) (lf 4722237929827078151)) (node (lf 31587130027) (lf 26894712904) (lf 8386961177345074) (lf 31587130027)) (node (lf 10891856397) (lf 8954168252889112) (lf 10891856397) (lf 10891856397)) (node (lf 65919723) (lf 8457467897872438) (lf 65919723) (lf 65919723))) (node (node (lf 27560057483) (lf 212301) (lf 16374323245070) (lf 27560057483)) (node (lf 7933291059) (lf 8878025998356496) (lf 7933291059) (lf 7933291059)) (node (lf 28105347729) (lf 8881052876580904) (lf 28105347729) (lf 28105347729)) (node (lf 8953355324464302) (lf 8880231464079424) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 22295061) (lf 215421) (lf 6274247689784356) (lf 22295061)) (node (lf 16257413673) (lf 7262018771392528) (lf 16257413673) (lf 16257413673)) (node (lf 47643) (lf 14042147088430) (lf 47643) (lf 47643)) (node (lf 17350658476244) (lf 17482429022286) (lf 17350658476244) (lf 17350658476244))) (node (node (lf 30781295237) (lf 45137955) (lf 16240104992806) (lf 30781295237)) (node (lf 28642218693) (lf 17475181242392) (lf 28642218693) (lf 28642218693)) (node (lf 26511909) (lf 25786610740) (lf 26511909) (lf 26511909)) (node (lf 66443997) (lf 14317566861362) (lf 66443997) (lf 66443997)))) (node (node (node (lf 4758337233298133510) (lf 208171) (lf 11426238319628) (lf 4758337233298133510)) (node (lf 89647) (lf 28479367235) (lf 34411153464) (lf 89647)) (node (lf 7754883078391948) (lf 11979752758312) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34020383467) (lf 8740317266225206) (lf 34020383467) (lf 34020383467))) (node (node (lf 23526186635) (lf 214359) (lf 11427309964308) (lf 23526186635)) (node (lf 7126927893) (lf 7471063421180944) (lf 7126927893) (lf 7126927893)) (node (lf 6128983214411523140) (lf 25814925364) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 12955628752379952) (lf 8881056097806400) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 14429703) (lf 26210235408) (lf 16377276031012) (lf 14429703)) (node (lf 5660817893911712794) (lf 8742236311314448) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 17209452237978) (lf 13767268135982) (lf 17209452237978) (lf 17209452237978)) (node (lf 8953906156129462) (lf 17486992433248) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 23532490375) (lf 51147828) (lf 34404327466) (lf 23532490375)) (node (lf 27037191) (lf 14588952212504) (lf 27037191) (lf 27037191)) (node (lf 62771943) (lf 17068231524404) (lf 62771943) (lf 62771943)) (node (lf 17626476174526) (lf 10188750858248) (lf 17626476174526) (lf 17626476174526))))) (node (node (node (node (lf 99987) (lf 201607) (lf 7330049980126216) (lf 99987)) (node (lf 7663276581) (lf 24452820003) (lf 34406425648) (lf 7663276581)) (node (lf 31327621829) (lf 8950594840072216) (lf 31327621829) (lf 31327621829)) (node (lf 6489413298764681256) (lf 17344989535284) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 7048438653193348) (lf 220471) (lf 16786373242892) (lf 7048438653193348)) (node (lf 23533014671) (lf 17487010528368) (lf 8390126299830352) (lf 23533014671)) (node (lf 107089) (lf 17477328726056) (lf 107089) (lf 107089)) (node (lf 8882779749193900) (lf 14183076237370) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 4463113) (lf 204137) (lf 6908388878345236) (lf 4463113)) (node (lf 5588619561984091158) (lf 7471613176998928) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 60951) (lf 33331146810) (lf 60951) (lf 60951)) (node (lf 64874163) (lf 17069305282632) (lf 64874163) (lf 64874163))) (node (node (lf 19528686249996) (lf 26212332568) (lf 8598477849266212) (lf 19528686249996)) (node (lf 50691767) (lf 14591654406168) (lf 50691767) (lf 50691767)) (node (lf 54885) (lf 7473129032030254) (lf 54885) (lf 54885)) (node (lf 17625670865112) (lf 16246155302932) (lf 17625670865112) (lf 17625670865112)))) (node (node (node (lf 39131781) (lf 208141) (lf 17618528405512) (lf 39131781)) (node (lf 31182900388) (lf 34142485562) (lf 34420609072) (lf 31182900388)) (node (lf 20747787) (lf 8740313239693336) (lf 20747787) (lf 20747787)) (node (lf 33481396905) (lf 14180660311094) (lf 33481396905) (lf 33481396905))) (node (node (lf 53288587) (lf 217409) (lf 11289067800590) (lf 53288587)) (node (lf 8737021457) (lf 8736188997316624) (lf 8737021457) (lf 8737021457)) (node (lf 15187876369) (lf 17477328729128) (lf 15187876369) (lf 15187876369)) (node (lf 32409243311) (lf 33317503034) (lf 32409243311) (lf 32409243311))) (node (node (lf 27955371144) (lf 203659) (lf 8598475701782548) (lf 27955371144)) (node (lf 8739122713) (lf 7261194137665552) (lf 8739122713) (lf 8739122713)) (node (lf 25473561) (lf 32257400928) (lf 25473561) (lf 25473561)) (node (lf 6705586425683814452) (lf 17344721109068) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 18979) (lf 26216523816) (lf 16240104988710) (lf 18979)) (node (lf 67207870) (lf 8948808133663768) (lf 67207870) (lf 67207870)) (node (lf 124611) (lf 17478134054958) (lf 124611) (lf 124611)) (node (lf 13378667733375068) (lf 16246161070122) (lf 13378667733375068) (lf 13378667733375068)))) (node (node (node (lf 43851399) (lf 207141) (lf 8384069859026956) (lf 43851399)) (node (lf 31452124810) (lf 14595960645708) (lf 8599304362041394) (lf 31452124810)) (node (lf 5984586550283113540) (lf 13217269055528) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772939) (lf 13768348176438) (lf 62772939) (lf 62772939))) (node (node (lf 27560057477) (lf 213327) (lf 17620140597262) (lf 27560057477)) (node (lf 15450533427) (lf 23123227664) (lf 15450533427) (lf 15450533427)) (node (lf 14390073069712) (lf 17339889270824) (lf 14390073069712) (lf 14390073069712)) (node (lf 15195757161) (lf 14044568262720) (lf 15195757161) (lf 15195757161))) (node (node (lf 22309397) (lf 210303) (lf 8174203796737060) (lf 22309397)) (node (lf 5624718865320142888) (lf 14175564766224) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 63003) (lf 17065815599150) (lf 63003) (lf 63003)) (node (lf 31780407) (lf 16521157984340) (lf 31780407) (lf 31780407))) (node (node (lf 30645766788) (lf 33874073724) (lf 8386959566732326) (lf 30645766788)) (node (lf 30791801541) (lf 7190139271932952) (lf 30791801541) (lf 30791801541)) (node (lf 61196965) (lf 28476208180) (lf 61196965) (lf 61196965)) (node (lf 13449173917023294) (lf 28371355704) (lf 13449173917023294) (lf 13449173917023294)))) (node (node (node (lf 27015844487) (lf 203057) (lf 17614502906892) (lf 27015844487)) (node (lf 14911036971) (lf 17345813477460) (lf 34414305336) (lf 14911036971)) (node (lf 8318658068973708) (lf 7259960408300584) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34019333805) (lf 17066889363510) (lf 34019333805) (lf 34019333805))) (node (node (lf 27821153927) (lf 215387) (lf 8174201649253396) (lf 27821153927)) (node (lf 15718443557) (lf 8948807059921936) (lf 15718443557) (lf 15718443557)) (node (lf 32941386389) (lf 28499290164) (lf 32941386389) (lf 32941386389)) (node (lf 32409244369) (lf 17480549974080) (lf 32409244369) (lf 32409244369))) (node (node (lf 14955029) (lf 13770105589776) (lf 6697284791723044) (lf 14955029)) (node (lf 129216) (lf 11842338443288) (lf 129216) (lf 129216)) (node (lf 49757) (lf 23379080238) (lf 49757) (lf 49757)) (node (lf 16271061561) (lf 8883536441438320) (lf 16271061561) (lf 16271061561))) (node (node (lf 12530342776454) (lf 28476205091) (lf 17616121390122) (lf 12530342776454)) (node (lf 54365831) (lf 17337741767704) (lf 54365831) (lf 54365831)) (node (lf 62770887) (lf 14595394670644) (lf 62770887) (lf 62770887)) (node (lf 34560932545) (lf 17612085929992) (lf 34560932545) (lf 34560932545)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x350e60e12845c780fa04632584fa17180be7f845c780fa04613b8c9613f8406300a0890ebc5c63c983ae82384de38a43af17183ae0ef808a7fc80827f780460088f269aaa07a1e1a6262e985f681585ce13184de9a2a03e8218d4205588ba128a65298643af3c9a6be3c985c62f2a61680fa0462efa0828218dda2f4a08e35083ae2e18b5a9aaa07a1e1a626017815622e8ce6491924e40d9046437918e12887aa13b8c9627989ea1019ff299cc02e0b745c71718f27818a6a6815a61e82386029a745c7171a06132cce6696845c717189fb137a085171c5c681589fa82386029a349fb131a03e171a0561369fde0558ca20ea8412989a04638e85d29a284a2437903643da68699c45c781885ea82385e67fca62613185c616ba03e1369fde05584de8218ca21b3a0760e983aa8119f0e9aca6c211ba0822e28dda339924640d90de12884ee13e84fe7f8a08a02f8c02966865227e8cb23a98eaa3e68f3e2a782e132cdf0e2dd8cb23898f9a3f58eae36d8f262498a5d32ccb7632c66c380f8ca2104a02e32584a243790e240d903e49190ca99c83de0f68b6e2dd8b3a2f980a6339a08a7f88dba1578cb1495d05649566af4a690c5989c38680f84c60e2a056989a69f7fc808a0a5a69d985c4c698545c7171a6ae2f284de0ed66af171a6aa81e87868218e2a8238b9a350a616131a03e9ab83be01180820229fde7fc815622ea61a99484a59abc5c638aa08e98584c680f8d428218b9a9aaa07a8118bbe8208dda9aba6bf1369fdd9abc15622ea60e12966ab0248bd60ef667b2e6878601788ba1ea8e7633a661738aa08e0ec808a99e9ff1350e0868118c9a3278ca2822a03e131a6420eca07a007808212e9fde23c854e22e8d4138ae0862f483b60ef804602080920229fde81e9ff2988a6163288e29988e0868118dba376a576820a0922fb8f2232166178218b9e22e8786339924e411918e9854e2b131a03d171e046104a622815a6ae81885e617aa6aa9a99ff2823a03e0ea83a613684de1269fde82190de43890e6328903640f904643d924643291129ac85c61668ce619a8b3a2e283de820846e80b45c7104a046376a082824846e99ba02e38a861e171800e0f666bb4918ce5433d0464335a5b0f08bd681e8bca821a0467f788f222e9a5a35066b702083c19a9c5e617a9ff29a9a08d9abe622815a0469aba03e325846e818a08217985ea7fca08e0228bd20f084da1379fde82181562e28dda32884a643790364918ce69acc89a22ea5d681e66af818a6ab17985ea7fca08e131a6a7022a6a32f483c127ec9fa2808a5e21780c31e380c22498bfe200669f0f08b62176669b328849d9a5cdba32ccda63f5a09132bccae32c8aed9a4c7a681e668b80fa68a8116623988a68f9939ff19a2cc9613d864681d664f0a5808a993668711b8646820a076376876a1666683166a67f431929a43d6623988a03e131a62599ec60281845d72f48e3a0f08022175667738e8e9d988e62299da061126c49a1279fde32884e282166770ea8412811860282384da1378e3a7f7a0860558ca212990de40d9232491a67211ba0822e28dda3388ce63de889a22e8e9e81e8ef2997880630e6673120a09299bcf9a3c88e9d988e062180a621126c156126666b32aa085999d29e4386663442929a450665f1e280922f587cd996cfd640a66571e280922f587d1423ca8e2845053414908d994d29a437664f0b782ce992ca920c848ff00385c123cc8fe2b288f141ed20641e664749f918d990c0922f583b998fc61e818663b493a63749f90b598ccba201883a198bccca06184bd98ace3a176662781885e6180a056988e08e987cbd238e85da00883c1696c17a30383c22d78bca12ea0861538dda3869a59986d18a985c2be1ea522741192262d56613141850a7f8a08a05e8cc212e660f33990de4a69245982c5ce17480222d883c1350dfde7f8827608b95c134ec4e634e8b5e35066070e180a614683e1980cbee32065ff2f18fb197ece3a3a965f758996d239d96f197cc48211e8bbe32065ef0618aed97ac17a32d84c1979d28a4a39179469d26a4694c9780ba04613ca03d324cc962d68c91211c84620b8a5d978ccc236a65df2dd84c1976e59e0d5886b0cd8041217c86a292885d975c78a2808bce1f565d33f4902932eccbe32e8aed973ca9a0c765cb2a68321971d20e30fd2aa4754c3b30f8b3a30e65c30cd818996fd2aa48351cb21c88c1416d05a47265bb1fc8882264892d96dc7f224d65b3808a04210da04936cccc21304daf36c8b6a36b65af2a7832196ac32a1b865a706084bd968cca2338659f0cc8355966c55a10365972ed8c8133eccfa3478b8133fccfe3488b81964c66a1c2a58f16b863d962c5ae18365872a1868e3c365830d2a57f0cc82cd19fe57e19f9cb219c9bed95fd81e5f4866a5e9467f1a5867e6e8657b7fc82fe8186577822a086371a04505cc16a05c8aed95ccb5e95bc08a0f0656b0a585d5959c37e0e6656301f81c5) (ReplayFast.packedGroup 6 0x1dca061350d05649e4b533cc8a4e3d049fb171809a818a04627ea07612ea03e13d83ae67483ea67a861a982a05527ee06281187720eb99ee1dea09123fd27e48e46fb02684ba80f86fa81147a702684ba80fa04613fa08a30084ee171846e8208dda99aa6951bec4fe13ea08a7f8849730080be966409b12e8c9680ba03e0e185c6104a0621208bbe0268496815861e0f790ca40f90e244386fa12ea03e0e183ae95b9ff20a285c22d484a2055a6b67f746fb12ea03e23fa6f5125c09a81884ba325a02e80f83861718412125a07618983de432903e43886fa13684de7f7a0860558ca212846fb1718412818a02e125a07618983ae811876a12ea03e0e18c9602683de431903645086be3bc90f61668dba432903e438918a1208bbe4e899d20f085660118082024808a2fb9fde81e9ff297c815620184a22cfa61e1e989ea823449717184822ef84ba32583ae12586fa67483c2157808298446fb12585c61208bbe12e8c960eb86fa27e4bdb0e190c643783e22d3c00a12849fb98299d21ce99ed1bec4ba80f876682483c21be80820248f9e7f7a07a821a576126cb9e3504497026a06212e8c9680ba03e0e185c6104a046125a08a329849a0f8800a12890de40d90f61dc84ba1718c96104a046166859695d84e20929fdd126c4ba80fa08a3298386432903e4388bd9125c5c6026a06212e8c9680ba03e0e1841212586160f790ca40f90e21269fe205789f9126c616993449712e8c9680f83862d3849a41c849695e507312e8c9680f83862d389f9411d29e41c4b4f171848202684ba80ba03e10490e240f90ca9819fe215785d22dd83d79a3a091026e06212e8c9680ba03e0e18b462d3a5fa026861618783d6815a57a439904641084da1739fde0a1829605580160159ff195ec4ba80f83862f6c8fe128409b97e84ba80f809a23fc1569af409b171a5fa0e9a02e2f9a08a2f68b4e2d18b3a818a63e12e8c9680f838610483ae81188fe128a05643790e240d903e43d914246290ca0f6800202680a67f8a64e81d876a95e859a1af86ba7fc8dba3bc82f20a582da97c804227988061e2a691993c4ba32583ae811855e6a787721cf9aa595ec2a212e8c9680f838617184122d184a24379036450a0620eba0461daa57997ee02e2f9a08a2f68b4e2d18b3a17184822efa06212e8c9680f838610483ae811a64e0118082024808a7f7a61281e9ff2674815615788fe128a07681590de1da862640d90f6450918a16686be36e8ef297c88061e989e627aa5fa823663f007a63e993c5c61208bbe0f05113822855e7f848ff12e8c9680ba03e0e185c610483ae2d18b4a12890e2439903e411a062432911223f663f05384ba325a02e80f838617184120eba64e815a6f643890e640f9046432911298f8b4a81888ff18788fe0f6663f12e8c96053a64e815a6f6438903e432a02e80f8386171841298f83dd9bdc4ba80f838627ec4a232889f99bbd0e6433a605993c5c6993814e00d84ba325a02e80f8386104a04613684de7f7a08632884a243790e240d903e43d90ca17386160f783da8188be6029a08a7f8855e81d876a0928595993e062171a6ee05384ba325a02e80f838610483ae993a05618784de8218ca212890e2439903e41190ca44483de0f68b4a23f664f9bba64e171814e00d84ba325a02e80f838610484de8218ca212890e240f90ca0f78616173664f053803612e8c9680f83862d184a24379036450a046173a64e185877217184120eba57b95e86b99bccb7636966ef12e8c969bb503340c80159bbc3ae6745a5b33084b5175c22e16544bb13184ba1758bbe0f08082984854e151a076696a57632d8e29984dfde0eba0467f8827608b95b5696c5c6175846e80b84ba13ba062104a0461daa6f1175c4ba131a06217183ae811a082120853a0fa854281d99ea822876a1868dce67ba05668185d6388a08e4068efa68244bb13185c60eba61280b846e8209a5a12e8cb6330a5769bb5a5b1319a599a3cbee37ea68d9bcc59a99fa6dd9b8c4ee9b780a681da6e20f85a5b007816e69666130eba04698499d19bbce1a68166eb997a0799b9c38213b83de0f88632029a0761519fe19b8cbe6152a0899b7c4ee0e086260f783da2f980a6822854e7f866db3738c2d9b5ccc62bb66d349f924d9b3c23a7f866cb1e287d723987d59b1c7862e989ea1ea510b4a691099b0cae223d66b33278bde3388b56491929a48866a71e287d59a7c0c6297668f3f58da59a2cbee3216627985924938ac01e12f45c738aa08e0eba0469aaa07a2e9a6262ef8bca820a086376a6867f788f222e99f6131a03e1718d419a1c08213683b1350cca20e1815622e8d41989ce2a823a6aa81e8ba61e183b60ef84c613684de011808a80f85c67f7a0867fc83860558ca222e89ea12887aa437929a4624e2b2f48e2a13183b5988c0be10166174a790f9983e08a7f88f2705e8db138acbd20eda03e137a0863288bd298885c60e184da9aa9fde81e815622e8b9e)) (q (ReplayFast.packedGroup 6 0xe6804601a87d681ea08695da5d62268ce508ec012815809a80487a608ea03e026a01205890e242b9fe24a6855e2f6a08908ec012815854a8228be69b990c64a690ae004a056026a012074c7a6058c09a804837e0e48396011806a018805a2e88baa81e9ff27f7a08682388e69754013026a0120dfa062811843e9ac905642b929a431801280b8162074a07608ea03e151a6e27f8423b074a076058801280ba6b241590ae4a6a062026a012811843e2f690e244441d305884ee004a02e9ac905642b929a43790c6818809a804a04610f837e189a6de0f783da80f8b462d34163004a6b2818809a804a04610f816211e8c9663941630589fe2004a02e9ac905642b929a49690c6818809a804a04610f837e443817a97aa0761308db295d8c9a822850a2f9a6c60f78d6a1d9861648e4163004a02e9ac905642b929a431a062026a012811843e0df850643880a680f83e24438be62f8a076822a08233083d5004e6b241590ae4a690de026a0120df801281d8646058918a41c81d21309fe280fa57a8228c0210083d61214163004a0769ac905642b929a437809a804837e14e8556154a69680f40139ac905642c929e43e90ae4a690de818809a804a04610f837e1da8162185904a16580127f7822e7f881d2156853e822a03e329815612841d302fa6be12183fd004e062026a012811843e0588616412876a9ac905642c929e43e859600498e6121a6be9b340138118162185904a818876a9ac809a804843e0df905642b90b242f929a4a7920643790fa464859a1658dba1afa03e08e9fe2156a08a95d80123298dce128a08282480061398bb23c88f9e3caa08e34ea6ea22688e60749ff108ec23a81146bf15084d695d4163818a0461daa6b2026a01210f837e05884ee1afa03e14f85427f886d27f784d6821a5762e8859a98583951b4e6b2818809a804a04610fa6f9135ccb605b84d612f46bf05884ee818a0461daa6b2026a01210f905642b90b242f929a4a79206437914643e91921af859a1658ef2004855a9b3401336ea046026a0120dfa08a95d8ca637384a2820a09200180120558bfa2ec8f9e7f78c8234e880622688e681e8bae1e84163818a0461daa6b2026a01210f837e443a03e13d905642b90b24a6929e437914643e86be16685963bc8dba089a6fe058a08a95d8ca695e8dce1289fe2820a09205580be0888bfa2ec8f9e7f78c8234e87f22358929058e062026a012811843e443a03e13d876a9ac905642c929e43e859a36e91461af8ef242f920646490ae4a6916a437837e7c49f0e7c28d46300a60e8218ba23768ca29a6a08212886d21b5800600481620579fe29af864e1cd8fb63ae8da63ee8b5e4b18c824aa880621191fa81e8ac222d87a1983cc02811910e80f84f6818876a026a01210fa6b241590b24a790fa1668dba42b929a45a8caa98366ff811910e80f84f6818876a026a01210fa6b241590b24a790fa1668dba42b929a45a90de0df814e1288c9a329a08a300a60f3698fb61cd510f818a0461daa6b2026a01210fa60e9b19fe2443816e7f7a6fb08b90569bde616165510f9aca062026a012811843e36c84c232d910d9b1e6b2818809a804a04610f817a97a8db2443e5764439055985e61642c660f8118512143a60d966c6262f9a5999afcbfa9af4d3f3e98bc234f5057818809a804a04610f9055074e6c681e41cb072801e0745057026a0120df83960e48baa415a08d9bac29699385da2dd8e3e34c8f9e3cd66bf02f840d450c37e450914e4a6925e43190ba0f783da2ce80020e766b3818809a80485fa17f9ff2993a08d2f6cca62f666978229fe295ecca6149815e12850e3029851a0df90e20f88b3a2d1839695ea61d438c37e43190ca4a6929e42b90e20e58b3e98766930da971599ac362569664f0a5a62998fd0b24a79145987c15e14684a12f6c51e2f98bd9984ced697eca9631f8f39966c37e106852a0f747ab1e188ba1ea657b99490ad67bd20646459eb01f82cd4e8cca233a527b36fa6b148fc7fa010523b3ed8761462cb6a2dd840e00b85dd443d0b29858599412c4ee412907300a80361038b6e177504b13b9072103802e02f85de7f88b7613e904941cc4ee2da8c02130a08a13fa03d415c09a804804601a806281e9ff228082960b747d72f0809a804804601a8062016a07a7fc9fde1e28a021f5504b130a03d40fca8a29750378118f4310fa0613cccbb632249fb026a0121e9c5e281845c7031840912ece3a17443af155840d026c3ae17189fa026846e820a06212ea03e0e1841281184de136a0867f78ca2376815612890de40d90f61bec77216643af27e85c6026846e820a06212ea03e10483ae81184f61bea07618587a63cc8f4212484de136a0867f78b8a41586be451914e40f904a492923e3398c3a22688ba201a6e9415c4ba80fa04613fa08a13da076171809a11ba0828188ef23bea08e8248f9a1de8fd64084f433cc84ba80fa04613da0761be83ae1cf9bad3cce046) (ReplayFast.packedGroup 6 0x4a89b609f672f48791e146ed2c246e52632cc8eba49867031cba701498cd5637a8fc645a92619cacece3fd9f0a2d0cf2e81d8b4196fc9d696f67272898a2219067232738a6e0af8e6e2c289f580bc9d680b46d727586d59c7cc2a2a080da1f7895a20865b30dba5b19c6cffa9c5cd863fa526749a92659c4cb223448fb19c3caee3ec8d6a34488959c2ced23108f2d281cb223ec47b71ed8a059c1cff63b38fe596fce9296f65b30d79741118e37a118a5b19c0c3ca19066ff49a90f19b9cf0e4a9e6e64a966fb5628f0d9bac8822bb51d72c191d59b9d2aa4a166e3429921e4ad51d73d28eba2738a6e39891d59b7cf4e9b3ce663e058b33b998b1963ca920c658b33ff98b1638c9ce39889f5634cad20d256ff04aa5c9475c9f647591e24aa921e4a192c64ad8f063ee8dbe3df558b30f92854dec10e03d8041415ce6e3c34c0b41598d2302925a0cc873e0d4937a0d8836a5bf958a08081f6631810e0c88a4e19686621768b6e10158df3ae9039636c63e635c6e2633d12e632d2aa456512b4b09129364cd9262f58c345a928147ad2c247a8a4162fceda3b88b81283ca922835183461918162ed2ce471d26a47158b734489b223d58b33d88fe5438cebe19da58d412cb163988f81302d8b662c98d241298be62e832a2988a4e2928c0a6368b2a2bf83620da96fe5628a922a698ce63089ce63298e28228ffe40298de6358f4e39890e29a558cb2ca8c0a6368ebe3d587263ef92be4b192c24aa920a47e8b362b0893e254886e81598c962cd05663498b662c98e21d3937a0d8836a5bf958a0d283521cc833207d8042043832162ccb3230298da3af98ba3d587263ef92c64aa915a62ca6c716ba5a99acca829a6cc1e3c4669729d89822cd660f081a5b924dc9a624d65eb3b58f35975cc5a2e08d6b33b8f6a3ec4c0b35a8c09824cbbe0ed60631cf98c602c835135ae092638905635a90126378f4a6348afe40698d62a78b324de836a562831a0c8807203d812a6308a762608b3648292c24af98c662d8ec23ef872662e58c71cf925a1cc83320104d6b82498e235a8a9e3cd8ed662d98ba1c98f560c88eb22968b326348afe0da958a04a98c229d8fbe4af92c24828b3624f896a25498c681898c996fcb1e283657b04a8c8944cd28e44c50934a3909195dced23b28b8122dc8b64af60933b3904a62f9006822608f3608929822c74e821cfe6820caea0d2607b3dc8f6e2e060772778f6e391508f275908d818c882815c20624b60472758b1a283603f2758a0d80bc7ae2816013266888223b5ff321b88f97f8c9d6281521b48792197f7c2961735f131d7814b3618fed051c14600681492d0cc5a2d04d9b3648d9a2e05f0b4008ece3a08e8e3d89f097c3cf4e3e05f0b3f898e735b8d7a2e0529719c863d496c73e0d2523b0cd81ea0d1513f461913d476ca9631c8f3d464cf42475518b482916b4b092bd451cc7238951132cc8ec21c68fbd35acd6a6338e921c0510f3b0871a40e50e32d38f81437d2aa4a950c74ab907227d50b74768f824a392ad35acd6a634509b47592aa4674d6b2c289ce3928a6635a909a27d4d6b4158d6a63889e647492c245583625bf8a9e0c6832201c98b20b782920d287061cf98ba62d832a3d585ae1b8509b0a882ae30196fd41cd28e476505762f904b0db98d140ecb323d287a63ef90374a98f434aa92c535acece32598de3e68f921bd8d371d38fe5325cf7a1c04c0b5bf83626344c072a783192f6cbee3f84b4f96f92a52d0cece3108b823dc8d6e3f849fb3a08e8e2e048e74aa9099235d21a487929522dd2c245c47d73b986591e9cf4a3e047372a38f351ccc3360d2439b01a83991b5cb1a1eb8a091b3cc0a3018a5d1afccc236945c73b98fe508ecc0a17141d32dd829a176416302d8405004c6be074a04608ea07613b8012815809a804a062186843e1da816242b929a45a87311afc01227ea05514ecbb232141d3811809a8048f4207443d72ee884632341d3004a056026a012074a04608ea076004a0561b3a03e1af853e7f883d67f7822e054809a804805a150a08a13b90b242d929e49f90fa41d859e0688dba95d8dce2268cb6134a0822ec8d350f5c23a81d801281586ce80f86be14f8542026a01213586d2821a5763268ba20f590b649f924e339889a133827e07243d714ea046026a01208ea076004a0561b3a03e135a0862e886d232686be150a57613384ee0f5924a4a790fa16687661bd46bf08ea076004a0561b3a03e81184ee026a0120dfa02e18c84161b59fe2153a08a2f983de431929a42b86bd1b5e046026a01280b8416004a05608ea07618c86ce80f84ee0df81d6029856e0f68cc243190ca4a6929e42b903a05885b21b49fde01681520e68b4200546d305b84ce12f46bf8188012815809a80485e2106816108ec23a14ec09a40da01108ec012815809a804837e08ea02e14e8556154a03e8229fe295e90e649f90b607443d7004a056026a01205885f282385ee7fc837e))) (q (q (ReplayFast.packedGroup 6 0x3658d8e2e0692b80f9fe23ec82ca2f187cda49c2be49b69230cd82120d1691f2008a5da40d58a3c14823468a90220865972eda5962db8e9da46cbce1f169171b891664ae691322288f9a43ce363a7690b3448d061f3690719d8f0da40c0ce0c868ff48e91b533eccfa9e38fb1a3ecab623168f721c9089a3cceca39168ef34489b238968eb02187c9a39cae623d68e32f387d1a37ca9e97568db1f79289a35ca9ea34cc763cf67ab2bc8a6625a879a9ea68cf31d8b51a32c7d22f188f5975d00e975420f083821601068c730aa7699aecb569ae68c34008ece3cf68bf2f68c89a2ec1260c468b73fd8f62a2ccece3f868af0338311a2ac1260c868a7244823637a68a32928315a27cec29f8689b0758911a25cc6a2e068932f5a6a5a23d1c6485688b2519289a21ceca174688345a91ba3d28d523ee8a3a244687f02d847da1ec7963929fe1a1dc75a0d268731a98f0d9bee6fa27d686f24198ba3ee680b267a809a1acee61d68659a19c07a04e68633b9875a3fc685f02c8139a16cf4aa10cebaa10685704ea85300b82cda13e78e2bb684b3558fc1a11ca3e3c368433548fb9a0fc07a01b88f1a0ec752987683733e888623a68332ad8fb9a0bcb82a0ac88e35c8929a09d2c6437a631a08ca861a9a7a1a07cf4aa06ceba3ee681700d82cd209c826426d09a27b68133d5a80f3ae8fbd248ccba24888959d9c68e9d9680b1fc892da01c88a23b68031f789099ffc07a1f267fb97189ed9f0c12e2a58c7e9f067f762e890522fc79a9d388be46c91dd81ac2fa81a67f344a90e19f3caf239ba7cd9fbc91262e8fc19fac75e9c167ab9d38c3e4838b3549bcb021e6a7aa9d3505b416926d9f9ceba9f8cf4a3ef67df2b989399f6cbce1f367d71f789113abcd5a2444ea33ab8b623a86617959a61616967d32bc8e629f3cb3697189f59e7e636959504f41391f19c0cbba1f366332c59f0d987c3ea198661b0fc86614a7d29e3c152c333084bd4aac0922f583c14a7ca3a206529b3d88fe14a3e6d23f8528b21c890549fdfe249ac08e1f3525f220892d492cd561cb8fc5490c3ea195522f3b58f3948ac07201e8a0902ec0ba2974de72cb8de5488c78698651b72a491b5487cafa9e752073b0a701480c66a962439b2eb839947fcb161e943830e0a61d1eacb9e1ea51870dfa6310f6c3820f645c30e285c10f8c3820f843df0e083dd128c38612844a70e184a5127c38612747a31e187a10e5c37e0e543a30df83a1242cb2e24249f727389f527bc9ce27b4b372ca8b353efcb323ef4fc32cc8fc13eecb323ee4fcb2cc8fc9245cb2e24549132cb8911241cb2e241490f2cb890d0e7c37e0e743930df8391459d1864595127461912547bd21e47b50a748790a546ad21e46a401749f8015419d27e419514b49f914942cd29e42c51fb4a792492fad26a2fa51b349a91b1436d26a436505f4a3905d0a3d28e0a351f74a39289447d28e44750874aa9085410d2aa41051af4aa91ad446d2aa446508b4b0908902bd2c202b51574b0915545bd16e490519745b9195420d206420506b4819069453d25e4534b574a68b5540cd29a40c4beb48b8be92d5d2222d551f348a8b552b0d1fe2b051ef4808ac1422d1f62b0508747e8ac1290d1f2290505f47b8a410a3d08a0a35043421828d02bd05e02b401741080159e1cbe20f9c3820f966972caa69599bcbb699b602f2a28b1a80b4fc72cc8fc5961cebe96147b72c787b59dcca9e9dc67532a6a7859c2c99e9d447c71e287c51f4c78a1f44e472778e450a7c9e20a74a172758a15282c9d62824a132758a11225c79222547cb1e287c91f3c78a1f348031e388019c1cf629c158b31d098b181dceda81d65d73cd8b529c28eca97567cb1d483559f1c7f629767c31fc89a221967bf2a5900e9eecc723cb58c36308f0d04dc06e04d67b71d698d19eccb6e32147b72758e9a1ed4bdb3b88bd99b4ce9a3a298e5478c7f229751b70c683220b19379431ce76431518f1638de927ce6d246348cb29a89ce2c58cde1e688ca27c91e248792b63e148cb2c5833a3e188ca4ad921e46d50c72738b1643167af9cb92b5431cf820af90c59ead09a20641eb07a81f6010679f29ea79d9e9c68a3af8f0d9e8ceba3d28b16399a79f9b98f819e6d2863c165e797987759e5c98237a679322d87759e3cf6a3d98b81468d28e468678b341a78942ad18642a678b33b8b819e1c12a0c56753362a7519c6cf621d7a7199e0ceba3d587129dfcf124a092bf4b08b324af8fbd9dec23a29767779938f39456cf562cc87263b08fbd3d0cf4245667733b58f3d9dbcf561c9a6c57fcc20221ac27e0d180f6043833221a4de737989063349ff1815c7f2268a0559dac68a9d9cebe3c4676304a83219d7c75a171675b36082063f88a5a24d675706d80419d4c21e96d674f27389f19d2c2060d167471f7882143cd26a43c853196fca8e96f67433cf8bf6297673f3fda73b3b38f359cdce4a283504f00592064134a0f2758b1e2836733) (ReplayFast.packedGroup 6 0x326c2b12f8b7a0106c2705b84b10eecbbe02083b9b08c54612d539b4e69379b07cc764096c1b2ef847601d83b9b03c472b036c17b0590bd570c8b25706c1741a80e1b04c85204f6c0f2feac0b02d8409b01cca21285b573549b55b00cc021006bff02f83fdafec07204f6bf702d83fdafce6661686bef2fe8405afac24a1696be702780e1af8e67e1756bdf29d9d9daf6c40600c8b81af5c18e12284e9af4c0a20f94ca732984a1af3c3626bf6bcb0c180e1af1cd022e06bc305784faaebebae1656bbf300a621aeec05a0e4463b2a78f3d18dc63a28f8635a4ec04e9594df732a8c0237d891ea4e6bb7016a565aecc8429976baf99984a1aeac506167a67e0f851972ce8b46339506f465906dae9c15613c84a1ae8c67218f6b9f1d1aa31ae6cd663f06b971f789522426b93356895e2436ac301b825eab05e237889e162549e5d5d3c3625d35e0b25d9e09ae3c94a2559e11782c95e2609e09788c94625a9e218a2e28a8d285fa93f6b8b2a38b1e3a49fe1ae1cb1a220899634287be23a684f2c8a84dae0c84a2ee807a1f46b7f29d89522cd41770a481760106b7b29d8afa2cd527b2e29279addd80680b9809a12cf56a126aab02faaa9adcc73e0d46b6f2578d52ada8fba2888a3a2cda88e2416b6b4b392d2471921a2418a1e2cd6b672a4810e0b28315ad8ca7626092bdad7cc6a3ce6b5b01e8bba21287cd132c4ca02081cdac0d51654894464e393de308a0231a283ca8ea60170d89521801e0068c9a2be10ca015801e006106844a80c6007819841e8ea600364c8c1e6474453114844610b845e80044538018452108a021801eb028016b5720187a1ad4da1a0d89729ad3c0720506b4b68d83625cb6b4729e8976a6c6b4356f819a68a6b3f5488c1e52b6b3b54594ae25594d9acdc36a59a6b33588836a7156b2f563836a64b461339b8611acac16e4b06b2733086d1ac8c5f687d640327aa401ac7c54269665ff2c78e9a97f9fe1ac6c36a57851270da9591184e7220af91e64498611a8fea3e5f26b1798b8cc29698aedac4c36a59169afa6b8f11ac3ea860a06b0b0f2a3b9ac1c11a0408041ac0c43a8aa6aff7169d7e16b9cfdabec0360b76af70d897595c8d7226776af305caa8607057230d89721abbd5f20d69771abacffe1df61d3abaaaee8c586028746aef17f85fa8916aeb929a23a181a2f9ab9ea2a0818da9ab8cbca0ed6adf01f82dda7dcfb6a6aa9f5ab6d7fa39997fd55ad56a25e898e613556b55e897655a6ad72bd8b35ab4c74e07a6acf2bd89762cd6acb08682120106ac7021aac305981c5aafce4a80b6abb389891e3856ab70228a15aacc08a0248a09aabcb722de8da9aaac40e3b88c023fc6aa72be8af670a6aa32ad8905aa6dfe2aa6a03daa7e03e7f88296aa6c08e0b36a971b3840daa4cae60d546d72a286d5aa3c4f21b96a8b2da8c81aa1c07e0218a099fdcd661f788729fd8fc907aea6a07a8351aa0d8be3fb6a7f04480fa01044e302084e13fac1660884d933f98d923fa6a7b2d885d1467c7de49b881a46791ae0ce91c9a9dcf564af6a731ff81fe24b6a0304baa01a9bcebaa736a6b0cc8349a4be92e1e86a6726d8281a98c0420a7c3320a74f8b3c392a63e26a5f0d696e1962e7220afa589a96d7d616b97fda95e76e3d09159a94c3322bb6a4f24789c1a92c06e0716a47251aa4321c890da8fc35a0d89641a8ec35aa8dc3625b26a33080834d232c96e2326a2f7a78d5a6db6a2b1d1aa270808351a88ca4e8226a1f2b4aa1b1d38349a85c7460d4481f466881da84cd8638551673d38cde3e14a434598a41a83c8962bb6a0b2be98cda68d1ee4ad460f27da9a21836a0715384b1962e9a29626a0331e89b621758cf39998cda7fce663989c41a7ecc1e498484f29e884da7dcec25f469f33f1918b4628b35213ca6e2a1987520cc84e20c8a5da7bcbf62fc8a5da7acaf227d69e72998a7229a982d29fd87e29f9ec1a78d58a27d69df16b9641a76c3860e669d73b092bf4af8b35138cbca13883c1a74ceba3af9651a73caf29be69cb0b990e1a71c79a9d369c39eb87a5a6fce6e58a58c33d298c23ef69bb3ae8ebe73d69b74868b35a6ccf0ea6bc8d62cd69ab3ae8ebe5f669a73ae8ebe741513f44f92d5a68e72e44866e739b8e6662058cf9b9a6dd18fc2e616b87263b0a76e633863d999e66643e699f04ca5c9a66d256339695b3b5a9594afd2be48269974299161a64c6a689842e32c88d1223a42d70b880220b5698fa238911a62ce623c369872a58c7221569832fe840d22fca6a22f697f3558fc5a5ec5863558de9a5dc98269569730878939335ccd6413696f3d290c5a5acf561ca8fbda59d1f696169631e48aeda57d1ba9f56873399a871a56d01a476695739d9f0da54cf3e3dc8f6e2fb8bb62e0684b1caa849a53ceba3c3694b3158c6e2e069472f08caa2e069430fa8481a4fd0069ce51f347c99ee1e8693b1568da9a4dcc7e3cf6933110a45da4bd1964304d9791889ea88d4d8f)) (q (ReplayFast.packedGroup 6 0x9105833619a8da60c6e27289ae25b92cc1e2a091f63c58a3a9ac51df25b91ddb91c6821a686b25e06e2f1a8ae2db90cc223079981b8fdc9a1a29981b8ed60a19d9635477cb021e68c1e477529f4a7a9fe7174bc73baa7c51f1cbc61f151df2a091ddb8dcffa9d66e3304ca5cd4a7e9fe39b9ec5477c9ee4778c3e46992864a76e2f3088f09b8ad1a22066e2747da845b76ce663989ab53dfedda3df9c6948fc78e48f6e231a9868e6e3687b3079bd53c5d1f64688f16a1e88191d5cee61d58ff1b87cee61d58149b86c3ea11e6e170e984e9b84ca2a4216e0f3b98fe1b27c2b2b274f0f3af86823c36e0b2ec8c81b81da7e16099ddb80ee026dc858a6406e0315c858266d6dff3ad904db7ecee23fc4e9b3a6a03d96dc9a296d6df7307896e37a6df321c91ba422adef28a9289b7acb5e34384c213a6de70fa84c1a45e9167c36de313a8e0e0a06ddf2d98b7e3a76ddb3df8e6e7b46dd71b38409b74cb662dc8c8534bcb5a34b6dcf88ca29a376a28db72cb722df8eeeb416c972df8b7a1e4ac95b71cb662dc8c81b70e9ee32066bf11ea6be1216dbf71d8e627146c872dc878e2de8792b2166fb29ba6f9b6ec706a046db70468311b6cc74a0526daf19886563b785d9b6ac12aa996893024a891b69c7ca1f1a65e01e8bba1216da3130ad9f2d78b6a32146ef02283bd0e2c12e12043870e1838a1bb6d9b022ad51b65c57a8dc6d930a585d9b63ceea3b78cfdb62c7fe29752633079261b61c6ce100418706184c11fec7fa40f6d8303e83f211e606b45aa80d7fddff681a57135c486b61a39949498c5864984def1638c2237b45670fa8566195848a16a86e9800cdba308a0019c0c83e9c058e329b98e1b5fcbca0ef4d2f2da8d2d5c4d7121a297c5b5eca4e1964e3738d8f75b5dcb5e2dd8e9db15cf4ab1545c71d085c5a41cebea416d733d38f4a65f5ff70bf83067fd6d47b51979e1a89715b5bcbce021a6a5b5ac64a2976c57b15a7e5b59cb622dd8d2d81ae06a8966d6329b8a827896d5f21c8946359ab6a3f16d5b0f2a3d5b55c946ab56d532f283c107fc1fe09f6d4f402877db52cbd20ef6d471a986b664b6967a5992adb50c7fe24e6d3f1fc903db4ed1ae2306d371a88f0da1fe87e12167fb29e8af639ba7f9b4cc96a25e960db4bce623999b95b4ac72a4af4cf733d8b81a1fe87e04e6d273aea969a41ceba74441f31fc81f1426cebea4148a34378c3e2c38a6e39889ee22890999fec96a1e6a7fa2cd6d2324c893a1fc89c9b47ca8a4784f7f3988e6671148a32288f7d5a9c96a5a96d1b1d2aae9b45d22a0c56d134a98f0945fc5821c38d5a1dd8dea499917db43cd5aa9068fb3e18aaaa3e46671768665b42c8721f7accd81ecc4a318a07972dcebe3ae9cb5b41c78e2768a5db40c1a606c8041b3fca920b18315b3ec7fe26e6cf793ba50e22ea141b3cca460c56cef84288ae9126ceb2918319b39ca4e0c641fb07e87fab0b6ce31e68c2a9496cab29589de176865db29ecaa0c840cb1fe80c9b1dc12ab29ac75415ca6e4156cdf25f897625296bdb36d2c663286e1426c9ce2c0908503cca822c3879a398909a20640ef03b800203c4f0b3c28a223c56cd73f198baa90661f1d58ee69876cd33d8875e3f96ccf3ae8f56354a86db32cf623f98d92293a5fdb31c7520d46b8f2b98345a71cb02a716a6f29eaa6d459cb0e459669b29da6999f3ca7a9f3526f29a926d788de0a7886767257ab8d492cec24924443110a93929fc84e29f49d32a1a7650a3c9d20a350432749041280caf228046df2f386dd444cf4a44444cb05b84c90e6c37e0e647ab01787a9b30ce3e2dd8b6e36a8e423fc51d72cc91d51edca8a1ed6cbf3d58712a03503f275903d241c9521f78905248caee05f8921b2ec32248e9379b2dc872ae56cb3276878e2a78ece2976caf3d5ab6db2aca4e19754ff3848281501d4fe5018e625076ca72dc8b66323ac7a32154ff39b8e6653f6c9f39dac9da6de9b64ad6ca32998b06398ac9f42d89f5b15d2c64378f7d93cc9aeb1563cf93ca466109a3cdb26c78a2df8b662a48e9e7f86c973dd8aeda4fca9ea4f6c933d58f4a51e6c8f04cac7594ce5329198dc694d54b3b1594b1b22e1d289885e28796c873698939b20cd5a35493e9b1fcebe19dab472bdab45acfeb3e5456c7b26dac55b1dc78a1e38a9a2186c730d69315b1bc02600e81c207382e326c82e1b1ac35a4d96c6742a833db18c9da1e3ac5f3b98a5db16c9960b8c78a1e482e1b15c78a1e3812a2a68859b14c9a6b126c4f1e287922c88d1223e6c4b1e4878e82369871e2878ea616c472a38a09b10ca9eb0fc9da1e38ed62976c3b0d89349b0dc7421f56007939a33a178a4ad224d4861e6948d07cc1f2224892d2afd002a2c4a032998b35114c45280146df28087d11b6c6de2af86d9a25cc52a2569533fba9523f967d329ea7d1a81c17aa8166cb0218bc69b24d7f35f8d762e053e74f98b81575d5d60da9a85b0cccce2e06bab029aba9b0bc3ee) (ReplayFast.packedGroup 6 0xba38aea2b983262b48e0e3ff90166fe9aae3e788f96abdc1a6fd9bb670b9c222bc8eba3d5ab629a5872a4829aae45a821ea068d527055bfb2bd9bfa6ef9bfe7149c4625a8eba3d5ab62b42872a70c821e6ad5bfb2bd89ce9ea9bb27049c063ae8f5625d8b364af920a1caafb26aa821e6fe4e0f37d9c2aaa99bfe6ec8e0e7036aa725aaad69ea920a4839c4e6ef91564378f4e459836a1ba9c4658699fe122ade170adc1a70a9bb6383cf4eb284df723b88fa37d8e0e3fc901d42ddbc27108b0a800929e71789f63d390b5800c6f2680519b49683360cc873e0d4adae02faff6bfe8042ba381d62baace60c4ad62196810e04685da2d88b6e323a622087855a14f8ff21dfa00270d9c02587992e7188c2a256a71e3ae919a469890e4a48d523c19c56405929d800c07601bad62800901e1c084ea346aaa6b4cafe25846aa7aa98b3648291ba0da960e585acb6584600340586f23e789c6a0f9e22681a00294c6ffb2df802617682deb398659bfdc73e0d4925a0ccadae02f8ade2b48a92b4586ce6319412bfcaa2aa2a8405bfcc36a4b96fef506afeaa3f9625bfac36a7166d172a482cab456fe73d88ffa9d76fe325e89866fd6fdf0078221248c9220d56fdb33184bdbf5c5ae19ba3897eeef2a7ee490f46e916a2436fd30f28531bd6ced23b28b8227eaf59bf3cd823d88abdbf2e47293f843e8d26fc72a78f35054c1520686fc302985060f863278b7a32610ba2b1befe1d617da331beec6cea476e471d9ae4619f6fb73b08641beccb2e2bda8f5bebcb1e3d88fb1beae2a694585fa8d76fa727589de3aa697f1c7a97dbe8cee63fc490f244890e28ea831be7c98225a895271a9c2a8239c3d052d00a05258bb3f198ba2456f9b1cb83ca8ef52232e788ba4886f9717385d200b8b6e1036f93089af3a768898a77d503b2889039a82ca7aa826e8f972811e8186c572be8a7a3aea7e64afac564b28dd6ba351f37c2a7112e9cba639691f1be3dd3a3549d2d476d00e47641fb04b81f9b43c94ab4367171d2a715a7aca66a7a6d6329ead61a71ca6aa716f8b0cc8345061ccca06148232a088219c3e9629c36b03b74ab01a29c966a296af3275aaf1a4acb1ea4a522301792214e6c1264e667f7250a7f5a73ca6ea73692729aa925209ca6a2096db33b39006b6c414b1d2a716361814a3dc8e1e34298bdbe1c8863336f833a4a02dbdfce7675b6f7b31387f62156f7731c8b51bdcced23cf6f6f2f08ea9bdac7921e288f9bd9cf4a3e16f6339287a5bcccd9ebcc6f0b400a739481c6864815ddbbc29dda7696f0b260af09bd7e8961216717402a715811ca8e8116f5b3168b51b88ce6a4134c5fb88978a19d97b507cc9a207c4c473178c45bd5cafa9b74c473118b81bd4c1d6ae56f4f70c895e7116963276a961bd2d6762589d99bceef3a59d898e769528f3d88ffa4a36f4723e88f222089c5bd0c986254967dbcfcb662df8ea5bcec9862609689bcdcafa1e96d373aead35bccc20abcbc99a2208931961e5864269789b4bed2e73c8e6e6e96f2b27889de1774997220899623d6f2726a8e19bc8c7c22826f1f1b5a64e80b6f1b0228479bc5c3a611e608f2208996823558b39ba7225628f0962dcb2262d6f133568de5776c9827766903a4089f5bc3ce6e29b909a4a18c3e9c86f0b2579d99477ce6e477456b3518569bc1cc929416f0330a86a23c46d5f2bdad5da78ca7a2bc8e6ea78ae2dbbfcf569df6efb308a769bbdc2ae27d6ef3063aeb9bbbc2ae6f86e373d8ae35a0dea9e81d4c5704baeb5217cb2226b812e80b87ae3a2885e315a836a526eeb1fa904dbb9c98225d9d95776c95277646b71ad970a1a897891adc6a61ad9919bb8c04e2e8839db29eca611eaedf0a5808a0b746b31a086b25f26edbb40826d1b7c08e1b76ed73afa6b1bb4c48211e8c620f06ecf2938321bb2cbd61f46797307a795bb1ca0a9f6a03d9dfceba9df6e632c881ba34aae61bb0c08a0ec6ebf1a686ae1ac9701025ca9a0b28095baec26e0a081d624f8909032c3f203247573a28755badc9ae2b867133fe8f629c46eb31a8a7a1babc33e063ada9baac0be1026ea76f5991aa319b8dba8ce664266e9f033a745ba6c1ba1bd6e97351a8d9497c99a4975d5f3078c2a6645d4b0d897dd74fdd3e26089527575d3f74f895e7525e1b78689822549e91786de2a2579e19ba4c742b536e8f47d8f05ba2c1260a06e8725a9d9d464e7e646498e13abc7de3ab6c9f2c1ac9dba0d2b6486a695b9fcc1e72f41ef09e828207bae7b02c8041a62ca6ea626e7704383119ccc1d69cc68c72a0a8c5b9cc9b20a068cba3288eda3ac8dea3a6e6f03dad0209e6e6b26c88f1b99cb660106e63220899a23d6e5faa181c5025c7ba48aaa86aac8095a3ed0a242a91b24aea8f9b96c18e09e68db250a8d91d5cd9a1d558e32c198e1a43c4ea9aa88f1979e5e63c24ae306e82811efcea22b88acea4387be2f088e9a6cca7aa6c6847289a845b95c91a2976e5326d8e25b93c572)))) (q (q (q (ReplayFast.packedGroup 6 0x9335c676f2af7e76356db328a6ed2abcf4e399869a16b8ebe5b68aae9b398ce4a88a269fc56db3af86e2636ae2645756d739d9e69501d4065b556d397d96d24c256d753e941a39d95413dfcf7e7bf9c6639d9ecd5b4ce62a6f50573ae90555b3c206adc56cb398a6329eb98e15a7c3360d1482725c879a2094e2f2a7a9351b0c6c29988e2d5a0cba2aed4a3b46e916a4a28a3a3ee565f3b5865958fcc0696b80720b7561b40d916557bc74e0d2ad620d455732d3aad54c2d65ebfa9682586963e55caa36b6d96da4c295ee1caaeb54c2efea5a0930a1ce925a571dc2e0d455a31ce877d55cd6d25b2957257196d555cd65e586963e55c96da29eafea5a08afe0ca873e9e886a2a9ab006b6b95a21caaff555cca7abfa96822bf930ab768ee65b5a6de0d892b655ca08a486ae8e4028b365a789825b3563f586965e58f832ac0596d25b28676bfa9682bfb96d6b76b011c05d61a597832abfa968258fadb6c04d6dac03cf561c9b009a8dea3655c700b16bacda4566eb757196d6597832a2c5afea5a0930ac0196d2b6d8a9e30196da0c88072818963ebada89dc01cf4ebfa96829b78e664a8afe2a45916a58f85aaa03873e1f596d9571efea5a086f257170033d3a5a9910e45e1dea441bffcd6621cab6aae66ff70fa95ed28ae75e2baa875245d0864718a2a2456ff3160a9f9393ce4e0d440c70318405bfbcebea826feb0db96c9a45cf4ea456fe33d385aea456f9f243920922dc8b64564d0b3428b81bd3c1ae06f8041bbfc72abbf6f1b251aad6bec92099bbe6ee0e06f173f5855e36b6eeb14f8bfa9886c3327689de2b58adab0c6e672ee87d1b4bc8aa20387a1129cca2129523f34688f1212c84a48f416b05a8345957c06a018a2810b0c28a0b04e2f38b85c10e7cbaa18180620e759c72e5839d41bc61e41b50d7106839d0f8d0d643b83e200284a166acaea0d5523f2ee8c8d041ca9a48f804204188594e5d39666e590702388ed4e5d3960d897194e5d9ba4e5836a56a539766eae660db9996a8a990665d939695799561c899c664d85aeb4b99ca1d3aad2a9aab6617399aa3a88e7692c6d2f4e5a55e6559976b4baeb74b198ca9db655fa8aa55db99d9bab99836e665655f957ab71b99c6f23026ddb1d3aae9b4bd15a65d6c6708189a621a6aa7482a9df45aa849a65e6c6a65833da6bc322b2ea807099af89957c73e0d2833270aadae293a6221968b6e17663c304a8a9a2c687ae1b589ae025885a0b1923e06aa8050eec4da0ee5c6b71a95760d9981571ac36a0db956170cdc320d9836a6f95c33582836e5875c23767836e7895bab6ea85fa17ba4a96eae266178a2496e5d662a77961d3a7cbb63c68e9d6e4c02e00d822164ccdce376a55d44ec33e4299139475d93a64d993264f91d664a5abfb1991e534bdfde0c5453b34b8539507ca7aa6b41ff26881fd500c17a13053ff121847e02d840d41be6ae442abd22d285c12e4cb9220480ee41b87a14e6ceba3af9ba9383ce0e293adb61d3834a2b4aa6aaba9c2ab398026b2682dd397c74eb534e4f70a8349235ca7a307a6962358f05383ee66b6d9abe383874e0d28aea3fc8496351a08a4028ae61ccaa6aaba8e4e717941e6e99c6a2bf8a7a397921248591f6499aefa64e9c2270a8a4a2a69c0ebe78c1e37a8586683962a4e6af1607a4e5f2cda696263895e703962a8159c3d393edb61d3aaeab998ea26af8e0e0d28aea3fc8496a9a85ce3ed8e4e6e69c42a7faaa63afa6321c892ae8f0a4b247d861ea624e4fb99874e0d28aea3fc8d46822900ab6d9abe38383261ccaa6aaba81d60daaeb6a8a8206aab937a07a80463939b96b4b9b926e7a63225792b64868a01393ca7a2c58f4ebc68e4e3978e62b7694024ff9c32bd387222cd920a45591ba1b986e2244849212385ba1f9aee9bc6ca7a2c58f4e98c92b648683129728b360a8aca27866eb72c592e65869622398a6324ad921a70aa6962a6960db99c74e0d28aea3fc8ade2b48732a9a8a92b458a5e48f80c1b6dd006b4ccece8225abfb4c874e0d29abe402ad638229c6f2939c296afdabe1d3834abfb9c4a2739c5aaba9c6e3d3ad320c98732a9a81d6719afea58982064de9c3a2578d5a280920a46eafb22449c261f79a0abad9c096afdc5a6afaa2a0da9625b4cecb25065c6f71b941e70b5c231ccaa6a0d2ad320099c22bfc6d332ba9c2a2938ff2125ad3201082de02c8311b4cc11abc68311aa9c34a2ba8ad2a9a9c625049abaaba9c2e083a7167179c5ab459c56a7f9c4298c8a6e4ad92ae9cb91f6638aefa0a8adb664b5c2f2a79c2b0c8831a02c807205d5c23a8a81f64f18041705ee660ef5c1301d9c072ef83bd6fec3ca64b5bf705e84b16ede8ba049a56e11e5aaf27889d60b7519b91f8efa92350b7a2e812695b8485383c73e1df925a0cc873e0cd8352b6b80bebfdaffa010919a01c832229882a242d925a1cf83360cc8352b6b80bebfdaffa010919a01caece19685aa0c88a62023808a01f82a2) (ReplayFast.packedGroup 6 0x69259d72dc8ed2b895283302b05a6889a2a29e868a6818c22bbea77e4a08f5645a924a6755a076819a1268e5a2fa6b886968ada3e6849a0967ec47aa608485674c40e97c53a74e986f667999d2c1699fa0d8972e684972524dc20624d59fbc169a21674d3be405b0614eac3625c953a74ef86f640599e63b0aa2ac169a222bf93aa4e999d2b1999fa72b96fe67c53ab2bfb05a3b09a124ea99d6b199a2eb579cae68a9a26a3ba7528f08c720a89a326789a3d688da366809a130caa9cd679d3be6a29a566a383625d4923aa5d9a22679812696b9a964f091b6a2e9a1269e82a267859e7a5d9a2230286f6405aa2a69199e668483ca16b866e8eeaf9692a69771bd9a6b405b055695da8ac049a8a69a8dba2bfa976302aff29a596fe695697748e8dba4f0812696b83125bf91b66a582a2a5d9a7a9f39a11bfcd21247d9a4668893c25bf9a56a5da8c66a58a9e301a9ae6849fdec0c5a6b2bfa83267983625d486f636e93c2adc96ceba381d669a9a56a5da98f356ab7e1f7a98daa8c6769ac69cf3d5b009a34c95e3549d0d947cc76389513f3b0913e456608b1cbad5d6a6c3462b9a0556a4d2ce471a8d96a1c2d68995a771f78956354aaa2a065a670aa8b0a8225a53106a44d690c72a9475a1f32e8db5683ced6a34574f3ae8f569fd55d71c7aff144fd13e4a553bf6a193be5d352970b985ae4a553bf4ef95d5678ce6e3af8676a7353bf69486f66789a9a1d383520819a666a18afe4efaad2ad99a76b6d9a92adf920e30fa72268359e31bd9a4267896ce687915a4b198ca9db9a0d678da862bf86f6690aa2a678872a3d59a66ae692d2486ab7e694d6fe694708b023a701b7dc75ea89505b1f789421608d5ab7d905a4a26e1304ca5ada1bcf4a3ae894a21ca85a354ae12a1b7087066833db33cd52b33a819c20e9a2459707f4a89165c1ec34a0d182021d86ccfb33ae13b8492c5a0eced6a0e6fbb9a7afb9c1dc66e16bafd6c1ce2fa105a425c1bc36a4c26a53278aa51209c0da30388253f2d15e41ca9c53d0cec23d5a76e3d08fc9c1ac65e0f185318ede3b68ac85f28e26c1b993865da51c3225688161310ced23108f3d8ddc73a05862e33b48eca38862bb8aea44a8e984168c862bb8dda2e2109a2b98ddc41a10fa375026ec1a0264e23389a94638870670b99205803e042809841680370631d1877d44bd11a44b705f44aa591bfdcb1e275ab8a3a4a5be2d487361e28bba0238ed23b2a57e2e0a78ebfd705b1cb872667570571cf877dc14cb6e3bab04f1768659a15c072a15704b059a561a5de9766a365d72c78a8e3a4a5d5962ce6e19da589a54c74ea88a9529ce70473b685d1c10c74e1df703f1d08661c0eca8e3cf70378ea84468dc703316b866e926667301fa671c0bec02b618adaa2c701b0f2b019c0ac556b00702702387c98e3ea6a173a38d574c36a57460831d3a0829c558d76358635100c402b008ee24a67023aff8351c07ca92a85ad16b72820dc06c7228e365832db8c8d209cb0220947bb2a29fe280f87ba96070170d89a89c04c3625d470070d89749bffce866396ff732b8fb1bfac8de9c06f9f0b7906f2a49fe10a2c28a41b6f7f049a5adbbdc20e9764f0b4a18f09bbcc36e7a05cc3730a9c5badd01a1df6ab7024aab5b87c65aaf2ecc21766b130d6979da41e8762baa861a0cc202b3167ef3b58a9e9dc8f323cd672b3b986619b8c7de21caef247264f7049826d8f4c7de2568911744cd669fb5d0fbe78a01742cf56a755cfb2a7a7292d0cece2d05ceb3b09cad2a9ca7a2548aa6ae591ba471920a4b38b362aaa80d2a9ca7a3ae8ab62a992bd738ceba72b5cd329e98c33988eba6305cafadf8d6648291ba45a9953a0c89055f3d95272b97cd730d1d246ea8d948ac20207aaa8648a826d72bc36273e5c8b2c2aef5591d9525f3835a5915b9f2c78aed654d44a73e58e39b8833d512d8e2744944a2bf99520da96460d1835272283321c18f566b69d0a29ea9064af893e21a5adb2a7acb9654eb122bf98e26e799527428a7aa418b36482916a6389d120809c8aa5a9ad9654db9e6389d125128a9e0808206a6b83226b69ce236b8126afd8d668f4995291b842693d5b9f5bf9cc2254820673858e3512ae1e72b874eb76adb60d283527229d0e73e9d0a2b48b1629e9b9e4ad921a9cb8b360da9646ab48206b459ce273aab7e25198e2730abca7346e272a7812a049937a3cf8f362788bb6a7b8c89b87c36e73e680748ea8064de5b9f2c5a6de6e76dfb2a591e1b58caf6251affdb07eac61b5a3c295f6ac72b98ad226b87b2ab16bcb0a8a7521b597ce0ab9ce9ab1c1b623b6a371ca8d663d58fc9a6fc8deab166072478dad1bbcbd21bb652f08fabc92d1e6ae994a6062d18381825e096955881294b69373ae8fc59fcc402b00adf99ebcb1a1eb88e966ac75e08799aa3fc46c317a86c19bece6e9be66ef2c18e6263766cf1cdac1e3ce6663402ae1d97decb2529608b39b86a69be518f308918d7bfc5e2)) (q (ReplayFast.packedGroup 6 0xbdf840a4e78c8a3099a31630cdba1959a2a68e98c2b6d94d325794d255194e20caafb24598a1a55c58c31e280262dc8b66ae29012630a8bab39831295e863968ec78a5249a3a528ab8a5238af2691948293cac7a521949621cacae97d5a471e29a3a528ab8a691916a2a7ac3e50a915a97d5a475248952523920a2805a3f2ba8fb168ed49268f948693c948229d895268e5a3f524832a68f8f4e5248a1a29dafb252092a2b1e91665255a3f2519a3b2be8f4e2a7ac3e50aa5f61c9a9d568bc03a00c834a0c887460d182660885a2b0db835e4d9acb254c9a07b1094465c8ea5650454e739d910d538cf563d39545537c3664c554db19e858a1dd54d71c4945d522c9b6a61545f3d58d523f054371e29526ae294f14fec75a9c153573b390027c453072a3ac3d195d4da195836e52246574fe945e2df803e1769a0653594da2df8b6653794362de8b721cf83620da93564c18a92a2aaa2aaf68655537d722537867616b94e6538adde399a4a5539eddaa9594e5681c03e2df85da5179a065388f4e5c894de0afaca25365a27874ac8a17985ee8cc5a075c889e6bcf94de39b802600f8b660b782be891a26217886f20f0a1e5676c47670457236769a06009803e5c85a2329990c5684cd561caa26d681ca8e681ac3e50d5a0751793faa95adb653959db53683624d5590f2b1a9ed63fc1b663dc1160a058ef3278ba2338a63aa4e58eb2c79fe133dcd0e33d574b3b58ee640a5733328aba557fc24a83b513fa29a745290c2de006afdd18ac7462909afe1d1862a44f4a431cf87461d387062909ad66df9a126ae55e39f98e62a09512f6b5912e6df53d739da9e944fc36a5794a431d3874618a8a420da95fd290c36a1d1873e18a87065789a12577462b29087466bf873e6b5874e6df862a1c1913e6ae462b290862a1d19771290ca4218a87461d387060d8975e5df9a125d552c30d8975d290c62a1cf8746abd462b4f589e61cf87461d387065ccaf7e2a78c065bf92c20c89fde043abf65d298c2a6b9a2e081862a63aa2ba701ad4a18bc77a2d4462b18a9aba6b08b0a2999d0918ac9ce16bb0328e49fae92698f663f990e18b862a29a87de290a76d630c03e0b7574b0c8abf60439ac64f39aa263ba9ae19ba2ba912a3a6701842e8f357334f5873e1d1874e5cc9ac66c19b026a88e6e19d82bea9b9afd5ccd3d61cf87461d387065cc9ae66b79a9e3d5a72281a91d15ccd3d61d1874e1c197326e08ec23d598c22bc8a665d258c31d19b755ccc7465cc9aba4f597321d18b0a1d39ac23d58ebe29b87065d2d2c24af573396293d55c8c2de30153d75c8923a1cf87461d387064b093d629d97326b49b6e6be8ec23d58afe4af573348e873e1d1874e1c1973246d573f19bb0715ccd3ca4f393ea68493c54f5d6fe4f591b66c9572348e87464f793a746d9b5d4b0d6fe1d1974a4b0973e6ca9b4a2509b4206e99dd4b0d23a1d196fe5d293a61d3973224f873e1c1886a4b0972263089526b39af66849ab1630c74667652c35bf93a646d825e0c483220a88a9e4b098c22549aca6c999e26aa58c36b39b466789ab15d2c93e08183462b9833224b8a4a1e3acb95cfc93e1d1973e08193de21a573f5c8893e5bf923a1cf87461d387065cc9ad64f79b2a6d291b625589420a09b5e6dc9b42043812629a99025cf8702a3b8d12b9988f15cfd0164069b7a6dd868a630572324f827a1d1923a08197225cf96fe1cf874e1c1877a5cc9ad66bf9b2a6ae89562508f426dc9b423518d1a387573f08187466d2572324f828204396fe4e997226c891b6260896a6d39b3a346973e23c572324f828204396fe5c889522579b2e46d973fbb2adea1f457336cd9b5a2549b7d5c8c93e25189522579b1e48f9b2d4f6ea7a0ef53a74f589524f652c36cc89526d4512f5dcaba26ae4c9744b860908ec23a325aa2a5c85207080ab9e158856e0cd92c108ecc96302861613b83ca08eb0224e9a3a248187220d89a35481cc0a325823a18584eec0883ca4818c0a325823a18584eec0893a60f297321cb9752402ad965d1573308e8c96302861613bb0224e983ca8e853a70f284ee1a1868a5d29206406901240197425d193be5d48afa3558f4a3b0872ead8af9a5cc8dae081aa9281552078f187225cb423b3028c961c1874e481823a1a1866e5c952075cb9a460b9920644c92ca492a89e4e99a3908ec74e325823ac05975108ec70630283ca13b8c961858ec245692ca4b49132486a72619082e65cf974a681823aaffac020d18ade2b9ad8624e97422a5973a2bf8b3625497315cfc4ee30283ca3b0870645692ca44c864232582e69c991f61d38616a31aefa5cc97465d093a6734973e2758a8ab619a071deab094a0c43e8e14c973259281679d8cac0059d7a7b8f394a0ea2a48e8c0a18593beb7699e64e9b05a4a090122a78c065bf8322043abf66889a067f783b26759a2a3229a323099a2668499f168ce4ca941861e8f65a2b5bf8b66a6b9a2e8ae8206260895e) (ReplayFast.packedGroup 6 0x530881a472d3b6469c9b206e923d206d4de14d45272c6ac9903cc382195853653795222a08b722d98526323938e1ab8c2a206a8da35180f29e0953103cd5224e38c2a2508a821f780f2a4194f2511a8c64a491a69d180ce037a64a4d9481b5488c2a2508a821f791c247191f646892ce9daa746206acbe51180de1e695329edafe64d9ac9a53c490b276878e2a4ac5d03ccc2a1e2ace203c8ffa5494527548894221c87de2de803a2dc80320ca835e4d981264a991ca46f92c6a36890ab2f8d460759532a4183521d784c24f7840e14951cb23991ae47252a70d7936604988721f7818e0ceaeba46f8c3ea71a64a53c51cb2c489420cf91ca0a8879a0c58a9253c452725088721f7a8da1498909336c36e5484af326a8d1a9eb453714d8cd9224ce62a6292a698c453752485360e086562248af22bf93c12bcc9522bc53c352794a63ae8f5629e92be1c9872a50b48930e0949e29e85364e2865622494962578afe2cd921247daefa50a8c172de8b72a0c8daaa4148932248af3520ac76b0e4893527895222494a22be944eade48932d98b722018c8e4e2949e30a8032bf9a71a50a840a80893d114dc382527865630592fa14d934a5248af2224452714b8516149a3612bcc78aa8094822548a7a4f0920a2bc916a529915a50c942f50aa8324f453c32bf8b352bcc78aa8094822bc8b7200c920a48391ba43793c2528a71a4f4840e50b53c32be93c150bc7de0b88ffa521a88ab2d852e145a3852bcc9da1e3ac5ebf9a8ba2a494a20a896ca523489322486560e09492525895e52a8af25284893195838230592fa14d934a2248b7a52794965248a7a049878a2dc94a6368942e354adc6825948152ad49e29e8afa2cd944f48390de4f0e6de4fc4af3195838230592fa14d934a22481260c88a4e4a6acd2aab48935249496257949e4f08a7a049878a40a902e3d883222a48a9a52394822bc8a021f7920a483921248591ba23991a2499881a2248b22a588326a2e82a20cf818e09b8de60808d5a4f454370ab96c950ccf563ae8d663ee542f195838236e94922578b7a5278b725298da240a8f56354a81a95192d226b921aab594854f2cf82437a7994f0cc0e307ac8e520513f2598a8230787de44f4d431568221146c2261958b7a00e8b7200c862a1d181de3598db6088840e4f243830e0851ab1a836a146c3821468d424dd836254c4d43b6d8d414d3e21e88384f287c5307689a1d217a85f2bef52971d784c1350c38268a8d41146c38268a851a350ec3a52445370d89491146c5360d8853614693164f7a832511aba25044537146838214d92dd287d01ac1845370e0932ea0c933aa959335146cfb60e086562de8b7213b8d6636d8a1e4d9851a0758536b0f93062a5935a4d389527434537359872a13b8b7e00f8b7200c85de4ce840e3b0aa364b3a6fe14d8d428e585ae4cd4d4313ca436187a45514dcb7a00e84ee1308536350a3f5146cb7a00e84ee1308b7e00f8b7200cab72177933a10393ca146a3f68d98d43187a405146c51a13ea381287cfb62dc8b7a13b8db61958382359872a287802600f873e4c1a4e60b482fe89b4a1f1ca8a1e3b0aa364b291324a583625044a1f0d894450e0c3822878d42b6d93c24c9872650b8f424b9542fb6d93261958d66354862a4c6901a2ae53cb868a1ae187a1894f0cd42b6d8a1e0da972254c51538ef861e9394d4368a8382336d2fa305c36a5244beb406a8d52aec03a00cb06229dc2220d44a1f287ac425114a1f0e0ac420da92e90e0ca9e68a865668e83820e18a1e2aeaf7e2fa8a76b0f97cd29dc7062dcac7a1b2942e254ac7a50b8a762a7acb25138f56b418eb24af4bebbad8b7e00f97ce3b5b04d2aec3821959a2a68e8aba1df901a401953ea9594152aec65668a9a3a2aeaf7e0098b660ef8beab6d94212fac6162dc8032102803e2df85de16badb64e7973ebf54abb2a78aba9d88be92aec6560e18a1e1c18ec23d58a762ae4beba9593f52aec9524af4a1f1959a2a68e83822df803e2dc8032545af7e1b285de511840a4e380262d994120efb0751b2d01a2a78ed6301a946b06a5e90e1cafe2c58b0a50d43830e08afe0e143830e093ca54c43870e093c2482865668a9a3a9a596feb6d94b90e0d3c24a8920a1959a2a2a79a062bfa696b2b838221cac3e50ba4f250c438345692ce471895e2808d522cda696ada8a262878aba21e89120bc8ef21e083825bf878a52aab8a52d4383a95915a4b198ca1c98f560e192ca44c92ce3b0a632c008f861b985be3368e7e49c8d429948b564548382bed8bea30586c94f0ca9e45a93c24f2953245698c3b0f94454f2c65668aadb668e53c31959a2a68e895e4f28afe4f053cb45a8b7e00f8f56456945e354a84a1c1890e3ee81d63acb04ea8593c94f0c65668a9a3a2a7878a630a4f2b6d94baadf920e4379a4640495465388f864f08cd206e88f2bda8ad268b5a4736e8a9e2dc9a46a2aa7ed691d4ba36e8b7e00f8b722d98032177944e))) (q (q (ReplayFast.packedGroup 6 0x2d9852693c887e52d87dea8a874e4f98352356a89921fd40698c479f0b880de19582f625783822bf8a7a2cd920e437879e149836a4c8930a3d390491e7c36a4c891664c042e303cadda19580de0bd8afe29e895e2cd920a45a851a0b8836a4c947832a6878a1e388562168132b7442e35bf865603c80de0bd8afe29e895e2cd920a45a851ab7694ba03786562bf80f20b88a7a0bd895e2cd8c1e1f78382b71920a45a851a485926646e8b7a2dc8da2a8a8b7a00e84c2b2093ea37a891213ea419146cf56a1042f70378afe19580f20b88a7a0bd851a1e092d24868b36adf893e52c93c11e0edda54f8ebaa8d93e2a8a836a4c6451b0b8851a03742f70b8865603c80de0e0953a1e094c60bd953e146953a14994f6578836a1ca931aa8a93e11e0ca7ab55920e437af5650542f70b880de0bd851b0d893690bdc2e254e8f4e03c80de0e082ba14997ce53d942e3afaca2487836a0a8868a4c6a8ba4e442bb1d3a72aa418352156aaad037c2e203c83821958b2e545832a037851a5498f4e2c589d254c82f63538d4a35693de1d28aba53c89ce29b8e625b2a6320a882a60ae92a24ad92ae42291aa9cb91f621f890227b87825118ebe9e993ca4e3ae32acf478329b92da1e089da1e3ac5e9878a9a4e3ab3e52ba7463c1879e035adfd2aed8d2b2642f714695262c58f4e037832a0b895160e086562cb82f653c8526530894ab7cb07d0bdc51a5498b16037832a0b895160e086562738a6e39896ca4a9a6320a894c24ad92b246a92660bdab3eace94aea2ba745274d5262cba85aa1b92c653090de1498f8239894f1146c0de0b8951603c86561e2adda54c851a3d58d52a1094f24b292ce2a48b1e47d91a247192667f89412392ae2e4e3a8aa4c5913ea6794ad146cb0a27380de0ca8b7a0b895160e086562cb878a2dc8da254c8f56354a8424b192ce42191c649988725308b220bdadc6acfab3a52ba5361f789c62748de50bde4f24c58966463a99e4e340df2de82e254580f20e086562dc9366037adda36895323d58eba354a8424b282f62ae94f269994110bdd1a247d8a861958b2eb71ab3eace94ae7f4a7463c487de0bd905d037c65603c82e214693660e095263d3943653c8b1ab1c95261e287922de8b6603788ea23b81ba34c40df2c5951624f89aeb71ab3e52b80de274c1ba4ed40df1f78a861e2879223e8cd23e192a24ad92ae4ac91ba46a91f6499a7462748de603380de5118d5a4e3a9424f7451b4d98a860ca951653088722528b121469532b76952645992a64ab8a2e47da872504451b2cb8f56b3342e303c86562cb851a0b893660ca835a4c591ca53088722c493c6b7695323d58eba4ce932e53c89ce2b090729c894114f1d5264d98e5e54ca82250451cb1e291c94cec7261ca9446a0c93dd4cbcaba52baa2a9fd93dd0b8c51a03c86564f193f60b88afe29e83624d4adda25193763d58eba4af92fe1c9932ea0c93394fdca7a0d893724fd9352b55920e437af564cd53f71e291a64ca53c7146836a0d892dd2aeca8a2c7878a009803e0b38a0929dceba4bf451b0e080f200f851a1cf98d21df9016b26aff9146c51a03caa2a0e08e5eb728a921958382146ac7a03c8a762bf8e5e00f8b7e1778ab94e6cf561c992bd4bfca7a3d5ad292aec02600f8b660b7af3ea2e83be4c1939a50893f672b93c529dc0f21468382195aa2a4f78a761cf98d21dfad4e4059532549ac9a1ca95e253c4a77a8a93de39794461c88ebeb1e94ae1e29532b728f569fd8a9253094f20b891a657893bd146c0f20e08b7e00f944e4c58a7654c8aba1779446b7287262a494f25789526405851a5214abb4bf944e53080f20e0803e1cf8aba4058526bfe544f0da944d521caba03c544f4bf80f20e0930229d9326513ac4e1bcac6d513cf5629e85264c8930a43192e529dc03a00c8a754bfd2fe2a680f20e0865652993160ca948629e944e4c88ad23d3ac9abc689ce4c254a74bf8a9a195887203c83822cb94865138ad20c9ac9a0da952653c8b123d38e6227391ee4ada631521c0f240594a9513ea1a51352ff19580f222689be52194a64bf803a00c94dec188221537c94e0d4862a077a1bd29dc74e8208a754bfc78a4c592fe251879a94854a7405900a53889e62268b262c08a6e27388722cb89dab25832647baf1a4ad904a549548703c83825218a925299016402ac9a2b4944d529d48603c83825298a9252ac0f20e0addab72873e2ae54a752194a3b268a922b4aa1e5135487c1b94f1513d25ab7254335428e62551542f53d8e6254e53c3258895e4c6453739893c903cc5360db80f1206ca9aa2aac7503cc53603c881a0d796fe4d9481b4f0881945fc3664c24cdb2a6ac5d305eacea23a8d903cc53603c8cda0e0adc6195836eacfab3a545942e0d9931630594461a0917eb7d93dd50bcb7a2dc95161959532368902a354a555336c38233653c30db85354a9cf4e2cb8872c20523f080834503cc53603c836e52b40f314d836e1e280f2) (ReplayFast.packedGroup 3 0x482916a14682e21e78362b7693751e7c2e20378afe1958a7a0bd895e2cd920e437879e21fa63239883624d6479f19580de0bd82e22bf8a7a2578b3648390de1e7887e45983624d4479f257879e21fc3624dc479f2c68afe29e8b3648390de3d383620da8f864ca92de33481babda42e319580de0bd8afe29e895e2cd920a45a851a48390de0e082e21e79546534a63214994311e7c2e2037865603c82f60e0879e2408afe29e895e2cd920e437920a46e8b7a2df8b722d9aa2a1d3834a0d48ad2075ac9a21f94ceb4393e5240cafe29e895e2cd920e437920a46e8b7a2df8b72)) (q (ReplayFast.packedGroup 2 0x3c86560b8953654883624db94a2550832a3d3878a53e89ce299af1a532836a4c791a64ee42e30e080de5508b160ca86560b882f6149952253291664a992b6286879f486aacd0bdc382037a0164db42e30e080de548954253e8f4e29990c650640df19580f20378a7a2bf82f62578b36) (ReplayFast.packedGroup 0 0x3cd476037c0de0e080f20b886f24ee42e30e080de)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,14317174956040),(5,7154040715702963204),(37,15146926027397),(38,8212275476602888),(43,7442412104758857735),(46,16934037426823),(48,32130567823),(49,15832234676391),(50,7084657174188167),(55,54101563),(59,9293627408785417),(60,33340098168),(65,1922089187255280800900),(77,5921439235773062),(81,13766483845257),(82,4602165374808064687),(84,9434636551461380),(88,15828877659785),(90,37296779),(92,17209452206731),(93,6836439740124292),(97,53304491),(114,27425579149),(116,61695643),(122,26088120964),(123,3753832703699785860),(124,27835835019),(126,13836147303047),(127,14251947528327),(131,13355104935556),(142,13285988573751),(162,3588920376148969138697),(163,14816060118673427),(167,46737555),(174,8988535257137847),(176,4974933056136686084),(181,55652501),(225,65373789),(226,15969940753553),(228,20073077033476),(229,20079522631717),(230,39209685029),(231,20081801185813),(232,20079522630148),(235,8424896092262022),(238,31316855437),(245,4476242228448692904),(246,10347922430381574),(247,10351222040580135),(248,7317582353863036967),(249,10351222039006726),(256,4620675443810980007),(272,20079521843721),(276,15965241806889),(280,4185190413478416934),(293,32125832847),(294,3948149370017293),(295,20492646374443),(296,20492643227146),(297,20493049026058),(302,64318643),(306,27425327757),(309,62215821),(312,62212749),(326,13449173781487163),(333,1155123526656907587669),(334,4548370673212692648),(345,1485021667352345550812698),(346,12048769031279),(368,10774259140945426),(369,17626477200055),(373,5478632320135077389),(387,1071571583011455788052),(388,8326479899172),(394,50691630),(395,17143959749311),(397,10911423485731878),(398,17625670865049),(399,4472477235046937),(405,54101582),(409,8672011196648594),(415,8738942885097529),(428,6414017346175545),(429,6766964745994297),(431,8953355323399339),(432,1108914338275098898450),(434,4494080493966151833),(435,31061025959),(436,61429389),(437,28642218644),(438,21586252686378),(439,32935873173),(443,32927468181),(446,10703753359678504),(460,97419),(461,17625670871253),(469,1206541478492579000053423),(480,8742244922525337),(487,29495847596109),(488,11406618723912196),(489,26130479638620),(490,22279762250253),(493,34017225417),(494,8600133715721368),(495,8883743705374925),(497,16315023724741),(498,14595962014340),(499,15695473642116),(500,15696547383940),(501,34275421874),(510,33073500807),(512,15833181032070),(518,17069459190417),(519,7425033918024812552),(520,3886936129131874652742),(521,4201442091381051921),(524,16936319165129),(529,16936319161029),(530,8741766837915785),(531,28494066265),(535,4565151208675299985),(538,14319729582734),(548,4406377427793464),(549,16108059989642),(552,3848402240003217070618),(557,43117213239),(559,997784500822728020500),(562,4406445476190793),(565,2183901962205182025),(569,213789),(572,16245767637132),(575,203625),(577,11759152459977801),(578,17552106155673),(579,14539887831195150),(580,11759150178274318),(581,1029557300732077436670850062),(584,4512023838823906458),(589,16593392077969),(613,8495681052187276),(636,187205),(637,11970670340647444),(638,8918790232984770),(640,47270111824),(641,9024618900871373),(642,15147331848340),(643,17418832654996),(644,16796599290004),(645,16797136160916),(647,33483489967),(650,67239607),(654,7444423398232464973),(656,3826312441886220431),(669,2292092597885236783),(671,17070924280404),(681,2292092596138572814),(683,2256061597810978357),(687,17557086397166),(696,14321211220616),(700,8494098489643693),(717,24202299093072),(720,2365785690763346150578),(721,26737658318351),(723,195425),(724,34425137384),(725,7011619336587609122),(740,969825588630150713860),(745,145095759336887301696730186756),(753,15903245308599),(758,17626477220583),(762,8777846038549145),(769,65352340),(770,45174824),(773,2039503990122388041),(782,12674635349135400),(783,213845),(784,17625669553880),(785,8531210907521730),(789,14114515931793),(791,6767926818668601),(804,17074703667368),(805,10946195136989204),(809,20493314315786),(811,16318114931866),(812,3359491287917557475883),(814,16455553885338),(821,79369561411658638195984836332548),(822,8986473002528409),(829,8531211309384877),(830,1211263736783643931155138),(831,8918308121838765),(834,4367980190951381698),(843,14867881603720),(845,17626477227201),(846,17349582624909),(847,16868142848172),(848,4312700719934018694),(858,9024618094778076),(863,8531211577296047),(867,8988677133934274),(868,4620675243831819439),(869,9020688167119408),(870,8988677133927599),(875,17487022103726),(876,32123737738),(889,233661715312371593230745868475974),(891,6633563740329497105),(893,83561302351645188558490950268952204),(899,8985298314491444),(904,2365605300280283996354),(906,31452124805),(907,9024343474786969),(909,17488635882218),(913,17212950832818),(915,29041982617),(919,66970305),(934,8917412483279508),(935,17350524265705),(936,33888004820),(939,6020790444393520654),(962,28603573129272),(963,13237654554444343),(965,521705705897697483715250523192),(969,32123737743),(972,8636695169306792),(976,4475982734716469),(991,8883536464505456),(994,1155105406568379756600),(1006,26267917806702),(1007,26267917806654),(1008,26267917802558),(1009,26267916753982),(1010,21658063901204),(1018,7259957204163206),(1036,7009925527627107332),(1037,196477),(1038,4477020783292990),(1039,33073500870),(1040,14675322630318099),(1041,201485),(1042,26130210419285),(1043,276136600307031751799606276),(1044,207637),(1045,13238067541602357),(1046,2183723492885955119),(1047,7588219999861902358),(1049,203529),(1050,207625),(1051,16797136160921),(1052,215893),(1054,207629),(1056,207631),(1057,7516303143849202714),(1058,7444245549811274778),(1059,17143954770068),(1060,215833),(1062,13237654554439221),(1065,219933),(1066,221981),(1068,201509),(1069,8178465495134865),(1073,8606332267061),(1075,203559),(1077,5263726725977360900),(1078,217897),(1079,213885),(1080,5588725115503012374),(1084,7659993914521963534),(1090,199475),(1091,4477020783280695),(1092,26267918565943),(1094,213813),(1095,215861),(1097,6415119945067560),(1098,211767),(1099,4582072754743834158),(1100,215863),(1102,21384112121868),(1104,5640410269157969445),(1105,9024342812893385),(1106,203577),(1107,204601),(1108,4294123298166959667),(1109,211771),(1110,51304494647),(1113,26130208037435),(1114,211839),(1115,208745),(1119,28491950145),(1120,222017),(1121,20080730589717),(1122,26332602871888),(1124,4477021452532756),(1125,25028950543948),(1126,9023997977326128),(1127,491976252709082385125956),(1128,215881),(1129,16588959996561),(1131,213837),(1132,217933),(1133,14663326966410),(1134,211791),(1137,217935),(1141,1201809852431848031932436),(1142,17419512439497),(1143,4265085752349237),(1144,16934037462729),(1146,7444104811786046486),(1147,7732475925962986522),(1148,8989434393762498),(1149,215929),(1150,201581),(1151,51036093044),(1152,5552520602782034452),(1153,6803664047000721),(1158,220001),(1159,2256100638004920888),(1160,13659036068358669),(1161,7155734524663464994),(1162,3970782159793905297),(1163,17143959761079),(1166,74379),(1167,45954193),(1168,13081309175465),(1170,26267915415087),(1173,208749),(1174,50687642),(1175,14252498297486),(1176,1173551972241622195729),(1177,217969),(1178,15695473642133),(1179,1876493624525753364),(1182,2237804076113101858),(1183,2254617815286635663509),(1184,9018614349057061),(1186,11759150178277958),(1187,4602590203994286786),(1189,17554923673226),(1190,17626478013678),(1191,17345794075232),(1193,1154960374246271120922),(1194,51730597),(1199,1173570163732780195902),(1200,11977615504430),(1215,1173552149334268605999),(1217,16791486146613),(1218,28491950096),(1235,3212555705253387796),(1237,34290918063),(1246,6836301899043977),(1253,33330098216),(1254,1173497366922792039991),(1256,12815647311435819),(1257,1792474073682277345326),(1258,23125344820),(1263,66148476),(1266,1155123526658521348184),(1269,11971289486223892),(1270,12531013864068),(1278,34291970743),(1279,8178604277584548),(1280,31452649103),(1287,2183901135422660664),(1293,8606197249561),(1298,8456776810807862),(1303,13449172698823739),(1314,17143548970641),(1333,13449172698825275),(1334,11266773109730857),(1337,2292232990832750133),(1343,9058976331536520),(1370,4330643718895084056),(1372,26195162865741),(1378,8329037639733),(1384,34410426031),(1392,3680998918189228045),(1393,17137237833369),(1396,17065553490017),(1397,2292093695784419887),(1400,4477021452532795),(1403,17626462519961),(1407,5850234022546449),(1414,26336366467643),(1423,33475867282),(1425,16517139849270),(1431,33470115506),(1440,20080727443981),(1447,72843),(1449,2217217242806245169680),(1458,8606197249556),(1459,27833757329),(1460,8883532688583184),(1461,2291222503841972131893),(1462,3842111726177807),(1471,52769425),(1476,3825467605035296825),(1484,10492439893397005),(1490,17694120313015),(1491,1173550775766812751407),(1523,32260022326),(1548,808697719081336033459083800),(1580,34291942071),(1581,8918235100029580),(1582,1173497823424394329102),(1583,17556679805122),(1584,17140191903798),(1585,13357530549380),(1586,213819),(1587,1155105404916419293237),(1588,113342),(1589,1126370360937509571610),(1590,577218187782886806533142),(1591,4477021460674622),(1592,26194475493388),(1593,8988677405264066),(1594,17418833472196),(1595,2237733707351869961),(1597,14320667007109),(1599,14321218560645),(1601,3970500136124356741),(1603,31333399256),(1612,9023586195264049),(1620,3529349403719634296393),(1642,17556546625199),(1649,10281059184822788),(1652,1173364647401579100835974),(1653,8777846451187922),(1654,61164169),(1656,4263986234944020),(1657,28672815298098),(1658,20440229005),(1659,207685),(1662,6415535634976902),(1667,9024342807637673),(1668,2198590496517863005716),(1671,2347050046156984376474),(1672,8606334626357),(1676,9023166107668535),(1679,9024618093459611),(1680,4620072972759627311),(1684,8169927603408421),(1686,32123738283),(1689,8330916686361),(1690,34020360887),(1693,6893260554543341129),(1697,17620680077332),(1700,26334344288841),(1702,27835835022),(1707,55388804),(1711,23445696423948),(1718,17137228129425),(1749,2328006850205146471982),(1764,14179604701327),(1765,12526297310736),(1767,8918854651188378),(1770,17616115624485),(1773,8033879312642705),(1789,23399061135),(1790,5917578976321063),(1793,31316855428),(1797,5922332856618116),(1800,14595422988360),(1802,14869485925007),(1803,17137228657295),(1804,50405428),(1817,8883532682291770),(1818,25809723416),(1819,16999789703823),(1826,23380214458905),(1835,2291987044768715311),(1837,8950049109503552),(1840,3876132708717076),(1848,2292092597884981807),(1850,2291247827611053615),(1854,4602590409603507353),(1860,1173568825486730616334),(1871,8458432382542394),(1874,13214566088762),(1879,4330222602856731200),(1910,4330717392616596032),(1922,7262026296771153),(1926,4330928912239732817),(1928,8458432946422353),(1983,2254760445845004642853),(1986,8989434394829506),(1987,26130208831547),(2030,34415143986),(2039,47802005),(2040,16797136956100),(2044,14319735354001),(2045,16237696440345),(2048,34007728180),(2049,4294124130061024309),(2051,5851894029242888),(2052,7754814357316236),(2059,32805067465),(2063,16797136956052),(2065,17143954774676),(2069,27836125841),(2072,13357530550916),(2077,34289608370),(2078,8989295878964393),(2081,34426711230),(2082,2291987043023351343),(2083,17555867409094),(2084,31317905573),(2210,9021514956447797),(2222,14315974336553),(2232,2365677534072268759234),(2249,8174203784155684),(2269,4150115391020027529),(2275,6697559938065446),(2285,4401787484004968998),(2288,14664815948433),(2292,11759150042456590),(2304,3536811502715556885),(2320,25920303152),(2364,14114521690769),(2365,11634164964492),(2375,9024342812893353),(2379,4757809466238569476),(2380,4295746327935242320),(2391,17618531535365),(2392,14038809516682),(2393,20079519484420),(2394,32528492181),(2395,30646815381),(2396,31586339477),(2397,17144362944706),(2399,20843670148),(2400,8742454443479208),(2401,3471452006726422790199),(2402,8326480686645),(2403,55915156),(2404,5588619768545176086),(2405,8883537142993608),(2406,10351841726713381),(2407,49882766),(2408,12815647716460587),(2409,31452124827),(2410,21594306541106),(2411,65352328),(2412,45166657),(2413,16383071298190),(2414,27836912270),(2415,34022468244),(2416,13904188610699),(2417,181077),(2418,52769416),(2419,27017947272),(2420,9059459271852223),(2421,17419511114434),(2422,13357117148292),(2423,32660608650),(2424,8460704180427947),(2425,2183830762375639088),(2426,17625670332599),(2427,8811239537718411),(2428,4476030912020434056),(2430,17144231334569),(2431,9024618896928981),(2432,8742249091680456),(2433,8953355317894287),(2434,24474638501),(2435,27836912273),(2436,17143951617705),(2437,1034821363151129550852),(2438,16930540704391),(2439,34273582761),(2440,15828877659791),(2441,187185),(2442,64317074),(2443,53303467),(2444,51035564091),(2445,203557),(2447,160549),(2448,26486067365),(2449,203589),(2450,55915144),(2451,64317077),(2452,199467),(2453,28506688165),(2454,9059458332065983),(2455,27432946341),(2456,17555863727791),(2457,156459),(2458,11564209943056),(2459,34558305513),(2460,28493290119),(2461,17350658476211),(2462,3363148210608413108749),(2463,156455),(2464,10387094950403112),(2465,44124813),(2466,8742249091680424),(2467,9058839049895598),(2468,11565283684369),(2469,24204447889481),(2470,6777679272678298168),(2471,16934037442183),(2472,32928516740),(2473,15696548432516),(2474,51728549),(2475,199463),(2476,13237654829437496),(2477,30646815373),(2478,539384764021271092560930),(2479,6415535634980488),(2480,8847524773337740),(2481,11056284949048885),(2482,31865277069),(2483,1201809870659558281937065),(2484,4602590134737414850),(2485,8283473964521114),(2486,3322579573783420494376),(2487,13378667592840757),(2488,809131613017031022560449092),(2489,4547097972903799320),(2490,8811239547181722),(2491,8744182524478),(2492,8953561618435246),(2493,10313425657286672),(2494,2183900309168876052),(2495,217903),(2496,16039743163012),(2497,34291970750),(2498,32400839343),(2499,620167088609873187894277258),(2500,17557487739597),(2501,17557084275375),(2503,11548799724179985),(2504,45665790517),(2505,10913279717174822),(2506,34275421862),(2508,16588411838991),(2509,17414656174197),(2510,17626476964056),(2511,17557489051864),(2512,9024343482675410),(2514,54342801),(2515,11969020535539732),(2516,27017947281),(2517,3699787515171247238),(2518,9024756339023505),(2519,34426713271),(2521,14045646463567),(2522,13237652943826473),(2524,17625667169945),(2525,8777844836624021),(2526,8670227174346919),(2529,10351428197436934),(2530,8918308660563138),(2531,17419776673986),(2532,26328300023856),(2533,6633563740602405424),(2535,27295064541700),(2536,4477021453316149),(2537,13237654554439209),(2538,6677217972756),(2539,8318177032639689),(2540,8742455384328360),(2541,66960055),(2542,4620463864881197257),(2543,8918790369829577),(2544,17138985554577),(2545,16936052303049),(2546,24607798414),(2547,4263986241497620),(2548,4406374609231892),(2549,11759150178275854),(2550,16863704746628),(2551,16383070516878),(2552,26267918593086),(2553,26267918594622),(2554,34291970735),(2556,4602480794114019495),(2557,1173570162493812407343),(2558,4263986240721461),(2559,14595962014345),(2560,11757088458445326),(2561,14388449059465),(2562,16589230019214),(2563,26267917808190),(2564,26267917515835),(2565,20440225412),(2566,26267917808238),(2567,26267918594670),(2568,8744182508057),(2570,16592989691590),(2571,2236405611061233683650),(2572,48062097),(2573,4602273335125060248),(2574,33468276393),(2575,16245767606917),(2576,13449173917819471),(2577,25854794035223),(2578,26267915417135),(2579,2337664473476933190810),(2580,20440223364),(2581,13764335575177),(2583,7047339143139972),(2584,34291178679),(2585,7050432593597062),(2586,66940594),(2589,66940570),(2590,3609643431588298804),(2591,4186388964260782212),(2592,7444423604793548302),(2593,33485057203),(2596,28507736741),(2597,8777570231616681),(2599,26267918564407),(2600,26749511816),(2602,29035410065),(2604,17626477228782),(2605,34291970798),(2606,22722979985),(2607,2365785725671769739432),(2608,17556950077656),(2609,25854782762537),(2610,2032968233056112547972),(2611,17625670345385),(2612,4476193597595150),(2613,9024343485272729),(2614,22967089928777),(2615,4566420531505628313),(2616,16864778488452),(2617,8318658068952716),(2618,14596633102989),(2619,9024617689750161),(2620,17213353486002),(2621,3811453721503374023194),(2622,5138509055785998860),(2623,28639310481),(2624,1118157804029905775124),(2625,66968759),(2626,8918239394499204),(2627,4258730508389273740),(2628,8318657663932555),(2629,2255887531376403482),(2630,16864779538629),(2631,4439649310559801478),(2632,106123),(2633,1876493624525753397),(2634,1211263844939439642087577),(2635,10315903189158404),(2636,17599713004041),(2637,26267917540414),(2638,20079519484425),(2639,17556950844057),(2641,2365334166203839631001),(2642,8530729728574633),(2643,13238067549745208),(2644,9024756206109889),(2645,13378663698691637),(2646,17143548969655),(2647,14538715573293582),(2649,26198391418393),(2650,26267916727855),(2651,8744173873717),(2652,16383071587503),(2654,6633774846025162257),(2655,13449173378826799),(2659,1043991679290422091278),(2660,4400728854022599188),(2661,576978380109859588155404),(2662,14327750679119948),(2663,52777625),(2664,6867784797507851290),(2665,17479206497888),(2666,8949357888204312),(2667,14871509414545),(2668,2183901960056381496),(2669,26195163918416),(2670,8951423499038292),(2671,14388849352333),(2672,23450420045916),(2673,23376050819604),(2674,5588725115503012377),(2676,8949356814462480),(2678,20075359522853),(2679,28398219195951),(2680,2183724730905022996),(2681,26883437141),(2682,23380216818196),(2683,31333396690),(2684,1173497824663765557310),(2685,8738251657244184),(2686,1173551972241622196271),(2687,14585338063456),(2688,16588423123601),(2689,32123213455),(2690,2256065244640866357),(2691,2310066133485564802186),(2692,9024755129766063),(2693,50683534),(2694,66945690),(2696,34426696385),(2697,49897105),(2698,50683537),(2699,2346562809799903600212),(2700,25547322513),(2702,28491950105),(2703,12527383658550),(2704,11759150178277902),(2705,11759152459979278),(2706,14038137640073),(2707,8460701361315983),(2708,33612207251),(2709,17061146165),(2710,4546042442127009304),(2711,17061789089817),(2712,6838020152560772),(2713,16588409739400),(2714,97427),(2715,2292093904227692564),(2716,14321487258247),(2717,1173497366922792041531),(2719,6837401410671753),(2720,4620674420012319934),(2721,15147331820165),(2722,8742248554809544),(2723,2898338761682664050202),(2724,53312654),(2725,7614279934627462),(2726,8600134121500818),(2727,8600134121514648),(2728,6777679272671997493),(2729,24275050591791),(2730,4602480794114018959),(2732,15147331832453),(2733,16797136145029),(2734,9023792384941711),(2735,28642218613),(2736,27417975433),(2737,14114511200901),(2738,14251008269956),(2739,24204447887437),(2740,17549555475076),(2742,4548364609746659864),(2743,28493292685),(2744,31854776485),(2745,4331880818483208847),(2746,34291942078),(2747,11977627844654),(2748,4511355061270552717),(2750,28493289092),(2751,17066889363507),(2752,2291726594265160174688),(2753,6837402350457993),(2755,3970782161661137029),(2756,20426287121),(2757,8812546560186539),(2758,6415532261927982),(2759,32123213479),(2760,2995605487352047142),(2761,62740109),(2762,32123213453),(2763,22586353704),(2764,32250060852),(2765,17061789090362),(2768,14041896481805),(2769,2183901962205174328),(2770,45166650),(2771,7048439730082438),(2772,24472793142),(2773,11413562613336580),(2774,31326309001),(2775,8777846450663593),(2776,1173570164832963957310),(2777,28628558469),(2778,6903391588219657802),(2779,2292128882443198026),(2780,50687630),(2781,2254346609730105933848),(2783,24202299088457),(2784,31328406153),(2785,16592185695949),(2786,34022468292),(2787,104078),(2788,6020791612624887310),(2789,11758256689549838),(2790,13449173906783279),(2791,25949975697),(2792,8735306836505),(2794,2021204811648344079),(2795,978832084612323221514),(2796,14389802781321),(2797,20079519484429),(2798,20073077033485),(2799,16447352950415),(2800,1911781414854991887),(2801,4367838971614823597),(2802,4602130050979814546),(2803,23369112601),(2804,10351222039006729),(2805,16241059190285),(2807,3826102565609973824),(2808,5316502733549739533),(2809,4757210232805659140),(2810,10703754299199501),(2811,16035036089990),(2812,10527832438758416),(2813,12530342776457),(2814,7048439326118534),(2815,12530342776463),(2817,20493045880330),(2818,15829951401609),(2819,31320526473),(2820,4204719950711295108),(2821,5279627789579062276),(2822,16937922677909),(2823,14664815949457),(2824,16106038318735),(2825,23399061133),(2826,6063482661833860),(2827,6978554302107783),(2828,8390129283606186),(2829,34276208306),(2831,33476937399),(2832,33471426201),(2833,17140733544596),(2834,17555867672259),(2836,17555867403921),(2837,1173624349318292226622),(2838,17418428455619),(2839,17552512748727),(2840,34282243767),(2841,16589227897489),(2847,2183831385149828661),(2849,8953351019256974),(2852,33874050683),(2854,8883533780453017),(2855,4406442120735257),(2857,3825502860014332552),(2858,28367998098),(2859,2291811122908271675),(2860,34290894489),(2862,14869485397137),(2863,26267917517371),(2864,4602237942708659886),(2865,48062094),(2866,4620675447976983727),(2869,1173497823493786729486),(2870,13484006623175706),(2871,14175569224269),(2872,2365369486352437252649),(2873,64828052),(2874,55390868),(2875,7327980474101808),(2876,28360124552),(2877,9023443394665016),(2878,8458639104904839),(2879,28628559496),(2880,6837676288580230),(2881,64598211),(2882,1173551972242431447611),(2883,11759356201950734),(2884,26198391443512),(2885,29583815301),(2886,34291942063),(2887,16933634809545),(2888,4331843775197945998),(2889,26267917514287),(2891,5840507096467247620),(2892,34426712769),(2893,6777890585469545001),(2894,7515246648598497292),(2895,33073503945),(2896,16383071558791),(2897,11565304954937),(2898,32927468164),(2899,34288796350),(2900,31854774916),(2901,24202298039885),(2902,4619015786006863401),(2903,2291987043023354927),(2904,2292127780511710255),(2905,17349986081484),(2906,7614282086575795),(2907,16864779537037),(2908,17477328500264),(2909,33888004843),(2910,29175148210),(2911,31853726340),(2912,12598390104711),(2913,7614279934628007),(2914,16934037462663),(2915,8918651709779629),(2916,63530645),(2918,31854774933),(2919,17074704208552),(2920,4476031114689728650),(2921,14595962014377),(2922,16588411839116),(2923,25549425810),(2924,17556950057647),(2925,66974401),(2926,26276509053499),(2927,4584538268647090740),(2928,4476031121949304008),(2930,17488089810614),(2931,4403832710939861524),(2932,17074703664808),(2933,7614279933054598),(2934,66976449),(2936,2374754182113194743944),(2937,8245741728648842),(2938,4349539242445183114),(2939,11759150581194317),(2941,66936465),(2942,17144222424777),(2944,8456229064049201),(2945,8456229600920113),(2946,8742248823246024),(2947,17626477223095),(2948,33472991897),(2949,8315423143827589),(2950,12599196731528),(2951,2356399869862363356306),(2952,76837976435003962367519381523460),(2954,7587727005259697220),(2955,13237654560991785),(2956,27022144148),(2957,17557486935697),(2958,3465177981402509840),(2959,1848139587001627213881),(2960,3609646662479565376),(2961,17066897736249),(2962,1990149329748908232970808),(2963,6689505799069225),(2964,9023792384938641),(2965,8671808534979279),(2966,27955371021),(2967,3970782161124006538),(2968,17413864512145),(2969,16040144767620),(2970,8495679036007052),(2971,1921962274406718053513),(2972,16588946610312),(2973,20574184069),(2974,6835820458218116),(2975,3609291587867426870),(2976,26197312714825),(2977,1958964513591634729536),(2978,14316374139532),(2979,13838703750809),(2980,34288796343),(2981,22984404015689),(2982,27565040269),(2983,5913550128744013385),(2984,13237930103434805),(2985,3471597533488258252852),(2986,15829951401615),(2987,2623786211099896984596),(2988,4477021453314601),(2989,33483489982),(2991,11565304939065),(2992,23129574037),(2993,3970782161138690180),(2995,64828040),(2996,8491276149788804),(2997,13237654147854391),(2998,3500890259753341062),(2999,28501166741),(3000,10281334062729737),(3001,3681987379683697216),(3002,16034633436815),(3003,7472289625944597),(3004,17482160576577),(3005,6838848412257412),(3006,13237654151786025),(3007,2292093078379196463),(3008,6777679269316553257),(3009,4620428262267473976),(3010,17556950868696),(3011,16262655541),(3012,233661715312371593230330330123311),(3013,9058908433383055),(3014,2201175560589974042),(3015,28642218675),(3016,7755433908709509),(3017,8495820645178057),(3018,55405747),(3019,16383072346766),(3020,17551303466641),(3021,26130479638625),(3022,4330505730185798208),(3024,3717731401039385152),(3025,2217868441569631215756),(3026,1903624284602066309184),(3027,7226151114709638),(3028,11761420202710089),(3029,13378667594151477),(3030,4620604808930645186),(3031,4494115953346693256),(3032,26146317859420),(3033,26130479634524),(3034,16247378249356),(3035,17350255041236),(3036,17625667194584),(3037,17625670345417),(3038,8776811894903492),(3039,33464595089),(3040,17419503770313),(3041,8812479994763946),(3042,75406),(3043,4584114679768186938),(3044,8458018987737105),(3045,24474639527),(3047,4403267287765034116),(3048,17557083487415),(3049,33887209683),(3050,9023988857628725),(3051,9024756742478037),(3054,8670227180654759),(3056,10351221367918095),(3057,17625670871193),(3058,17620146364457),(3059,17557489050319),(3060,2787442124183280833038),(3062,33733826186),(3064,1155014416064719907354),(3065,34291966647),(3066,16039741299332),(3067,2256063796430794293),(3069,17626208512664),(3070,7472512730215058),(3071,2356454091391522417346),(3072,21594709194290),(3073,17065555587169),(3074,2292125372639898138),(3075,8735306836506),(3078,1755653094604706176553),(3079,1201772453589260542227090),(3080,13081173905575),(3081,14595962014357),(3082,16449638322343),(3083,2365785688831270932647),(3085,8174189284707365),(3086,17625670865109),(3087,17556534816422),(3088,67239617),(3089,34290363571),(3090,14038809517709),(3092,31054196370),(3093,67207863),(3095,7444102815021820438),(3096,67207855),(3097,10915890115400217),(3098,1428426930253012072947214),(3099,28491956820),(3102,17480564683921),(3105,9998694206679057),(3106,16039743163029)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34507,get4 s34507 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34507 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105842269445130e487466fd834505bc39205b81c2135c746114dbf65a784b1070ea6a2bdac2a12c82160d4416f05b809a104839298b801e12c84be1d18b5e2da8cb623e88f61eca64201e877e1148e12322416f0e4809a104a62e05b86d213584b22d78b6a1d19206070808601b808223a834a2b7877e1148e122068c8500ec39202684122b0803a4c187023e6803a1df862a1d19bf66969baa1444e2b25196c12bdc17a0d4403b00e84b212f87462ddaa6a176403b00a801e00d803a63185cd2b0c3b60ec8b5e38a490392fa286179a4f914be06e7fe85e6816434f39996d5026c39214b834e6fd821e080817aa9a8216b0a84be2d78b6a2dd8cb62bda62ea81809a1c041230da954d026ea6aaba85da1df90123e88f9a405adae2b0812201d809a0c495560da979d026c09aacc412311e847e0488c81026e6b601daab624084827fd89c23ee809a0be913d3eeecde45082ae7064ac34c1a6b60248076240831212089c242e8ac23ee82aa367ab4244f9142591aa567a151433778dc288b513f02683068944ac327093062b082aa36788b222ea279367e0b283085ea82b4ac32708d9e2b0956a253acde7a84ac32b0809942ec3127fd8d9e3ee819a845825a8544fbb5ef97e6a9598593c9cba2a4e4d9f5578d4f561aa565564d330d896dd2bdc3920d3817a12f8cb62da8b5e14baa6a6fd8216b0a821e080aa0698b8af62ae834a352831234c8ad2386806e01e89bf23e89bd352cc0634c8c8d2bdc3920d3817a12f8b7614baa6a6fd8216b0aafda080aa062bd8c060c68a4e3fc877e40783123e68076acb930619885d134cca9a04783152bdc3920d39bf60808ab92b0c25208fa1110d3c52e0e4834e2b48ade2ba8336ac5856e12c4abb2ae835a9a44abb99a9549240c8f627187b31ec88f914bc39218a87461de9bf6696852e240a3e2145a18d240c50a141a1c514be386866852e9224513144a2c6142a359144e2aa8bb852e85d439324085120e484ce14a863218a877a0cea0a2141a11d240c5120e484ce14a83521de833a83f45130e484c6240a1ee144a1c9240c52a18c862a1dea236141a17118cc35214ac54e3c945130e484d21338766829a202092805a2e8a1f610fa56698590b236e8dda43ea1fe88285962fb877a13ba1fa36ca5e2143821285b439313484c613387660e4852a144a206872a0a68808dc6092805a2e8a61610fa1f5144c4ce131839214a851217bc33a8324513133833a83e851217ea0ed144c4ce134a0f6371876646190b243e85ee83c8512168859a10f95fd17bc4ce1dea0fd14ae0ea0cea1ed0e4c4d21338632240839218a87461cf877a88d8766922852e14a833a845a10a827918610682fe05e90ba130914e2dd86ba174861e841452b17b860617ea42612ea4590e4c6321338392846833a88b4393a9a890218c84ce1d9adae173839214a833a843452b14a833a84285fa189841a0bf91421ae4393889a22282aa21e966841a01685e243290b20e4490318c84c6133a0ce0cea1cd18cc4d213184ce18c84ee140850a240a33a1dea359240c4d21338766240873e1de8aba17385d200da5dd2aecac21058ba22aea0be84ea12a01885fa18782fe959a63e1ae4abb0cea2a1240e14a0cea26d18cc76618aaa6a24086322ae8ac3857833a8a54abb10587662ae824a9bd96812aecba2105876682fa14a018a56642e914e84e85fa18982fe1ae4633105aa6a2f98aba2b08af6371968221fa0b61858632173a0ad2bdc41689aa0ba092abb61658baa43fa29a433a62a0f786328904ac310580620e4a56617e8ba20cea1352aecbe642b90b29ab90fa0f7859616686160928dc6173a12618ca145240caba240a1de0cea0dd240cbe618a87663718902876a1d6109862621f4abb878833a838490324084260cea0d5240cbe621f8616173833a8368632834487f166a67e0f7481b3228f1e20c46572d8a7b10e1cd9e1d7821e66a8356296a7dd03cd1b60b740df03780f251b42bb47092ca69d40f303c8ef2037838621f82ba195945620689010aec0f20378eb23af8ebab41942651faa2240282b9195c0de21f8aba4f380f2195895229e8ef22bf8b3672b920a483947e46e90de1d3adda0d2835251e8ad2075ac9aae594622ad90492aec0dea8a890121fc0de21f43870378385274cd661c78fc50e0d20a2cd43773548fc50bdcb0653940f303c80de51b40f303c82f6037947e0ddadb65144377b2c83764cf42f703c83822748aba0db86560378fb6251878a0098b7a00f8b725148af628eac92ae2901251893ee2b0945652282de36882f52bdcd52359947228793cd2b0c2be7304abb037945928ecaf621cab6a28e8fba4828a222cd49ef2bd88723d2ab6d0e0c38203c45273b085250e0c382274c0de240c36a4bb4383037838221fc3624cf452735499510e0c0de0e083870db94510e0ca9eb0f80de0e1a4f2509865603794560e0acb251f43833b09caea8a93cd0bdc2be8a842e31e2802600f82ce2c6ac45) (ReplayFast.packedGroup 6 0x8f9332275979a0039f5a03b9f0602d82d27cc80620e3837e2b589da2789f6210f970211c9f7a09199c603990ae7df83e6376806e4ce97265e880427cbad020539556a1fa80a0a99796076903103bc2d27cc823e0039f5a27789da2758a46033844a0c0831e5c0979a08c9f860e789ea42f9f7241a82462fe8bba7d882562e083e67c6824203b97262018d02b6943e70e384ea5c942572758086b99afea2019f7609580ed091df862958a467de8f3a3be97a508cc23e29182d2033831e7cc83021129702018800e7d6838e0399f7ebb890be67b906a0919f1a0f99f2e027823203843e77df80ce2b68ad627689e202f816601080867dc91467dd8d4233389de27689d6121af5e4c0424708f80e60e3818e13a82450b4c9d60b58a4627882de01c8321091c0e67df9f1a2b58ac67e38f9abe98bce7dc88fa22e99f508fc9de17e85e27ccad927d940eb01f9aad039cfa62f0400f0f1800e42e85c1003c41a27582d242f906a0038bae2e88baa2e59f727df9f867dea6caae09f1a7c1805a028823e03980e220183021b79f31003c00e1879f662778616177400f0919f1a0b480ea7dc806a42f906a42ba6ae003841a0f1838e107855e0f99f06028abd20f68be67e086ba7cb85067d846bb7c19f721ae9f627c18ade11e876e2478dfe36ba87609495911dbdf067dc8a522919f76216880e095959d1aec22609880e62039f750f9df621ae83da02983e51aec5060f9455f13b83de0f68be60299f821579f2d107df7a2f8a786af480a67c183e74ce9f2d091c2460f9833a7cc43e701c9aad0e5c9de27885d9091c2d203a9f7201a90be41a841a0f99f0503ad0be41a80ea7c68396430916e10689d6091841e7c1ab82210a7fe7dea8e22368be27e19f7e3be8c2e3769f61107c05a10683e7028a52d0e5c07a0239f067cc80a208f841d091c0ea7c6805a1069f760e5807a0239f067cc80a2091841d0e5df767c690c245b90be41a8ad62758ac60e59f7a2f883e6201a8ca1f243e730c8de27d84397275ab82b999f0620180a24b740eb430916e42f906a10689d602183e67dd83967deab82b999f06201804e028830603a43e702189d6bfa88de7dead6e1f28be27e188063be8c350e5c9d69b29f7e0218be23758c3230b88063bea8e27e142d3106839610689d60f9400f10683c62758a5619885c200390ca42c82d20f9cbae2e89f727dfa6caaee9f190b4c00e434914e43290b229583c619885c27db862610689d627890d601180627cc876e1ae82f20b4400f29583c619885c27db862610689d6003910a42b8b4a9e183e67de8b3a435806a0139f72ae09f052d2c41a275800202890d66719f062eb9f7aae09f71170c5e2bca9f65003df6e189841a003933e0f7400f7db86261068b4a4da9f66170800e4d4536b29583c6198af29177c9e217753530f6933f1409f614cec06e27689e2059ae794cbca462bb441f107804e17e8302b0590d54cacb1a23d532317f9efd2f0cbc2be946ab1aa9935261c9862639e154c6d31a25f89765a8531b5a6898e78448af22ba14e94888b294a48af4c6a54222ba1654c6c8aa22ea1554c0cbb63a952e34958ce94b7c246039457f4b7857e1649b714b7d5f216096dd4b6d206605835a5a152070d79c69462cafa29e918aa074f0f4f78f0e0db93d13c3cf0e037820618a83513c3d3de0da92e1350c166098891e02f8d41052cf0e0524b930148b9147ccf4ab1551cb2c5af6546ac9ae63f4f431c98f41463c102b0b518735291f1451cb9eb4b514319dafed07fc0fe07f513f2e893a142ec9e2b2a4fbb098a9bd3a7ca727224e3338c8e9d3c5ec860374f0fb1280dd365ec520374d4bb1680dd34cca823c54cb7b2982d5322cf0e9614b0329ba9012bdc94ab424ac32a4a929270ca82bc048bf2c088bd1adcb06a55410bbaf86b5032c10a032481b02282cd1ece69e10346d32fe84728ddac0d17bcb5a2db8ed2314b03a3aa456f26a901a451455b0e98485144eb6607a44d7156abbd057c4fa057ac05118c29a98a445f0748cb910ec35a10e444f4c2836a61d43730dc96de0d698890dcc3720da95790dcc37234c443b0d896e50e8c3a2587836255543a30daab110e4c42a109a00d070cb1abc8416f365a48d00ec39200e816e48e84b105bc746481409b0809bf500ec43a026842205b803a1048392113877a2bd81c212c84be2d78b6a32d8cc2352856e08784d68ae81ca0e88462144a37287ba37e117a0e9144c43e8eba0ee57f95c1118c5ee87243a30e88461135ce12270446311884268caa0d609295c1118e2de873a0ce8ba845f0bf88b25cd43a30118422104841e105841a803a45201e81462e8a44620188520e8aceea4b444f135877d10ec09a10483922b0416f05b8ad2144834910cc43210e8462116845680c443b10ca0268dc845e8ea443310c843a10a842e819443b10ca04210ea44d10cc42610d8432812442311384228c9842610da2e5113c6d2c0d843e113a3791b4e2b28aa845a8af4423)) (q (ReplayFast.packedGroup 6 0x533d4ce88585e68fe54cf18085ea88354cb5329aa21c99a9d532c72a1cb9b89329dbaa329a1e9531ced619854c31b3a9ee10854bb007aaf952dc5ea7d254a30e594a1181efaa18185fe180a1e9181e266181a33552ccbbe95b54af01d83b152aca9e97a44bf17485ce2dd803612f54a792885f294254a31188aed12ad9fa12a84e9522cebe23554872ef8c8551fd0064f554772fe816251d547b1d0a72951de5ae9728c9138dcee61988d03a4184d60d44a130c883122a482dd06bcb1a0cd81ae2228a122bb8d2a3408e351bbc6ee51cd9da2d4545b2dba6f1513c08ab648b620ef54330caa91550bea6a0d4adaec14a6214f5cece821539f26b8d2a23c53872e6a6b94e0d61a456537f513942eb5c912665d93866458c06688996a0b19ada50c51274e793d6449937ea9593814f5d956a959935449e5ae30193d66449a2265282c66b691254f5c2a20ca8afaa95915a4b192d2239921a0cfab2e063a80604a827a6478206adf99254e7d95e672939e64f8c060a894561c1a6c6457836a41c95b248e91b64f599b1515d5c60d2544f50b8a7a5139456657914264f545729e94564e09912a5b836a652a8fe564545750b8a7a51391421c9937eacb95e248e91b664a544f650991665f943719da7a150bea1ab6d8b1639794364e5944e650938664599723af8e6619d88d6ad1942e6589966ab1aad1513edb61d383524e58f4e3839142688836a4e09592144994950dc74e0d4aa1a0cc83262b4adb6653996e66e992e4e38b16399a58abf899a61c8ad16083990150bd42e50cc36a565542f1d38352a828e0d509c2be27d54233928706bf8541ba95992d284cb1aa4447cf1f38a11505c1266ed847a2ef84814fbc5d212e8e3ebf14a436e48a414b0d3e218a8f0e07a92c26bc9afea9aaac66bbabce5d79ada4fb9b0101ecae62b481b6266820623b807a09c52c318a92c26bd940708183514b0dafe18a8f0e50192c26be41172a2811626dab0d501daa221c94064709afe18a83625d796fe0d4af526bb540718aaa6a3c39072af3975e6b6a7226c052c314492c14fdc20609e53ef0db9aea0d8975e3c3836a579862a14481ea0d49afa04382060c49af60a889529f39aa14fadf0a4e453e7ac183114f8c62a0d253dfbee865d27ccb9e4cf89f233a53d30db9cfd4f3c5e217aa35d219c86664b53c70d7988d4f0ca562484d1f34788f94eed3ba4f0a43a178a2f14f0c5fe17aa2d94eee45a8b785f29094e9b2c78e994e4ca963b390029ee53771a4937315c87754dbca5632ea5754dad01aa33a2e23cf535371a83624b6533b15380b224782664ce533f2e7805e1e8533b05e82214cccb2223d53032a38a5d34ec4fa057a6661674a7f9508d3a8554a7329f884e2998a726234f73aa682d5366cf6e3dc8d9aaa052df29cac9d453d79e716943671051473088e6637f510b08eab51435c66e434c5ae40c50cb006a851418c2be18350331c883ca6354dffb44a631329e336179a31930dc97655c91652f9c3f61984bdf0af82aa6044bd7007a8152f3c35a5984bc3402aa110acc6a60ac8e6e8984baf356a4ad2e5c5ae19da4912e4cf621bf4b4b2ee8bb67f849eb3d886fe2baaa19276c02204f48db1b387b1219d94e16b996d216c7661bf480f4de83151f2c91a200476f2c5832a638a6311aec3625fb45df0229c05170e9ee200455f4559171151e792a27441fbee86610f9c5466fd43af29586590e7cb9e0dfcdc632788ba33942db150816108cc42e08c42d311f842230242a72478e02bc5428b092abad091cbde2e3845a3bea6d908fcc020eb40ef11a8161039c4fe329400f0039f4603999da0a2800e7d182467e19f7a7da8efa7d8845a2918a563ce823e7c680ee7dc8ad62b18bca7df88fa22e99a20ea9a5d0a2c00e7d180e60919f867de9f6a3be8a462958f3a08f9f1a03b9f7201d8ad62b183c21379f7e23e839622e9f6617a9c25091c9de2758a562918bd23aa8ea63e68f3d08fc00e7d180e601d84da9a89f8603b9f727de89d62958a4603a9f327da8f3a27a86023be9c4903bc00e7d18bd60a989d60039f4699580e6210a8922b58ac623d84de4aa40e77da9f060039f46291823e7cc831e0c0828a7de80e67c68082136824603ba6a25e386027e140e70a29f7a7c1800e7d1823e7cc8302291831e7d889d62948242039a89299592aa21984de26a89ae7df8dda55e40e77d89f06090828a7de800e7d1823e7cc8302291831e1158a527dc88622e4881222e978e7df86020399f850a2df060039f4608f9f320c08a460c79f6211582d27c6828a11b9f1a0039f462b58ac6824a6aa1379f7223e9f7e22e970d08fc9d62788a46022823d0a2df5a028804a7d88242115830203890620e59f6617982890b4c00e7d18bbe0a9c08213683c1095c4261879945091c9d62948a462188866237a89108fc3220b642332f8afc1076c26a13a414f37faa4d003c00e7da40ef275880620488167dca8ea7dd40634658c2d003c2d27cc82fe0b4acea) (ReplayFast.packedGroup 6 0x7a8d460758206ab19d567509d3e9f553ab359a81d362cee6ab496cea1daac62b78d89243c95e24341ab06aa7554dad1aa07a52ab983985d4a0c362442c36e6044e0b0d8988136dc36e749434f0d38e092bec21eaa4ad210d3cdb66119e6252f8afe4429282732925a1cf835270aad7a16a92aa79b9e6279a8a7a2be9d4e0ca9e72706834ebaca916667872a54d9b3d4aade62c1b94be36d98464a09ccaba38afa79c910a79a8eba7988afe753a8325b3809a6cf9e224bf52832be9e724429e6a3ae9e6229e8afe36d98467538f5652f87260da92be4c2893e5bf9e0e254886a0819e55442cdb66119d4e2be9e7252f94561cf9ccaa959c1942dc09ac1b4faf1cf94e5382ce0a76e4afb7988afa0db9db92bedd4eb769e6e7988fae79a8afa73291427064afb3eb9e6a798adda79b8afa1d39d4e52f8ee670689ea9b783623f992b6611900a486ae8e799a6967834faf382adb676e4f2740093d5382c36e7984db70d89e6135acc764da4d3f1cf81e9341c652bee4cef33b9eba3569b8533bcd566d54623bbb9789106c622106444308184be2698442326c27e01b827924bc4bea9f827d236eb228e24697236869619a9705236d94619c97091f1c07613a46ab888a45a17da425188c10a1a586925c64553940a4c6179a28d138c206269ab8e24c44430818042ae3aa71106c10a5e986aa6fb43b364b991e25a9921026d01602086f20ec809a26ca8ee3448e1e52c877e1068126505827e1cf8495026c3b21bc809a40580823de84421389016020877e11083b21bc94b295b94f6022a5723898e162d694166ab89a615588da36d44e31df82f21d98dba089841a10481265058486318926a138a3428d5a2f68078b9e169805243f90fa41991fa038a5a2338809e8b58c9ab08a185138c4e216990fe98d839a81f8f2694a44e3921a04e2e88f2663b90c29229256ac7a5a28fb441b1df870630284b204380f60c39aae1388552910841a530a94610245531df84e212c843e10584468eea506530a946b0344e312ca3368bd845a109a34e1b4a2c5110cf960738cee1bc8d3e020809a4058ac20ecad9a34182a21df8fae11082fe7f7ad9242d86462db8c8e0b444431bc9a0267d99fe9ea99f10bfc2fe92aa31a17fa4dd0ecd016c15844207386f2020a8ba405aae233b8d1234f809a30283b218186f23448cee34f90163e58ac21f199f667f99f23ebace2682444369a90161108e1602086f2a2e94f61dfb02a0b44443405b05640580820ecc6f2a2e83b10edcb6296043b382483e6302409b5bf80831bc809a69a90161d98dba0898f7a02083b60ec910a10484e28ffa31a90f85a643f90fa98d91fa154a9da110a566968a4ba8178046934812ea4245532e88baa934a4de3448cee34f44e312e84cb7f786050edd3aa68043b3ad285aead442ff4f3a33617ca515073c0de08184bd020da6a40592aa9828082073a0920ec83b6ab895c6bb0a8ee01d8bca13241cf4aaaa020209a6a98290161df81ce00680760228282b9c826e26984ca33b8e0a34f84822d48a161548aa210386ce0bf9f41132c77e13882ff1c1ab52b76862a0cea13285086220bf84c9138e2667ffa2828a7a0c60c188ba5cd44cb5d097365d4ad5e5ce41cf40583c2b548b5a2d78bbe38989a6b769016385877e1d18db5020da6a40580829a1a6b61388bbe3858e26a3b826a073802a1df823ebb444bf1e4892d12dc46e2feaea90f9c4b60f9ac0e106a45e105a3b9106c41a4a044b78cda2f61158426807ac0e8b144b30f9a3368bd845680743e70f9a07210fa04d0f9c44aa4c409b02686f269a9a025d084be6869a36405970d026c6f2405809a0f98b1e35aa5a6ae784b50f9c6f269a84be0d8972240582d612c877e0f9973e57084ca38599da09b409b1bc901602684b3696854a1df409b4058fa6385809a1bc8faa3e4972298b90163e996c226d969ec1884b1026c2d6026573f32997255c8d01626c8d1298b8e1eaca98b55c3c6725b5c5ae92a56c3387aa06ac982795a7c01e0608bd64cbaec5026c6f269a9016026803ab03826ec18ac255a0ce1e2fb8e25591e3ba13ca40d24bc78e24b80dd362caa2bee4d7f36280de35f561b6d79ec27b29d667989e8e5d39e25570c4e2570ad512f2cbbe2f2aab957fc9d66e74e473b780421728e45199cb6e3ba8665571e6860ec95c301d826d24bc9a624b50b73418f963e986f2049941642d8c4abb38646391a789567ca9e31089fabd6afc53ebcfae3e9a8dd55ec30e6ab8a5d236eaeab4698b21bca8ba0499416bb3929a236849608f8a9299ca4f555cc02e00682dd55aca9e97a8c06993965d555c2be2c29abe9c8554f260941d552c20e0d455475b380de07a554355286a255f553f01f80824c1553b0faadad54dd2420faadae1988296b3954fb0a8833d53dc3b2bb0ae750bed4f60be82fe80e54f77f9830688454e7404877d538c1820d154df1df90163e7828223e89b9534c25e0d14a172c78a15533d4ce884a40a17da3f1))) (q (q (ReplayFast.packedGroup 6 0x1d24d8b7799df2362920a45aa84a5c29b0d3a0ea26c1b4d8b2bfa6960da9d9e362930935dcd4a35d431f3528b222a78ed6403831d386ea6a552431f5678c42a35afc63da8886528865e0c7802e1014deb06d86f62b88db606d814a0d3836e7798deac1b4ab32ac8f5e41382ee1fa91e937ad73e37a832a2bf8e1a77b8f4eb7d9b0e3a09dea4509be13abc9822579d9e9839dd13a0ef7e6f890d66624e1b34aae62774895e3869dea29e8ebe2cd921247daefa6628c566f8aaa27674e1b3d88ff69faaf7e1008a066c39be266284ba16b83ca8e74deb77caa566f84d8b34a81bab9889ae4cc9dd221bacad2b8c1b61bd834e0528d1a0da8ae24c24d033468ae326c91a606e96fe1d2828209eab8214a8e1906dc14a36d834e06d8e5e1d3aa1a2b88ee61f5b03ea418d020fdb06e0d48d63074aae52b8eddab6d8e5e2b89a724ef874e0d49a164508e0d2b8c74e0d4836a4c28206a8a81d6b76adb62bf8ae278686ca29e8b36482920e46e90de33caf563834cf37b49b6a7a68eae78c46cb7869ece6d99e96a639e2d08ec1ba287ae7106dc34e36d814a1b2823ac1b8afea8a81b63589ed673d9ede29ea9ba33c8b3648491f6bbe99b2a679e369a686767144cf37b5893e2578cf27a741b71cf925a5bf81b6adc96ce63495462b98266098ae76023877e537901d358ea2a2bf873a29e886a4b4921a2cd893e33c96fe7864cf348e8882081aa723c5834601ec33201e804121ad15a6389ad11cecf562bf9cee7b387263b0ab625bf9e2d08ef06e0d3814a26c823a06dc73e49695466348ae6b9d81b6641423b36d809a635834e26c814a36e86ca0ca8afea8a823a54295065409ee273d9b6e21aac661c881d67a796fe78dab7e25487de482920e45591ba437b0021b989123e18f8216f8492358938508eea2a2bf823a50e9cee6b4ac663ae9cda6859cae2b89cb908ec09a26c832a2bf8726a95915a4b188e663290de1ce82a27138f861b9833e334848a063adaaba2ae6a08e874b99584e91ced15a4b291f6a95809aa2ea7521ce937e712a8c66ff473b7b69e32a3199ad1b2f06e2a786ca96b810eb0f8d3d1b2c73a33c86ca96b8c0601c82de1deaa691b2e5ae3018072bdf96fe6358a9e3bc82de1bb803e0cca9ae0d18206786afca1b2473b33cb06e114c73a40486f22a78c0696baa2a5bfaf7e1148072afd94e60b7862a00f8332a6b83460818dae786a546905851e8f5473b4048a9e97a956a3a0873a1d24cf3c1b901a42da5ae1c08a1f26c8d1a469ab82389474b3b5a7722a7a8aa3019476b64865d1b2d12666b444f9dc8c762a78c421b2414b0d8910a3628db60d3814a0d8b06e61e935a1138afebcc985e257874a29c987e2cdaad20808a1e48481b660a91a209b8c1eba7474b1d2947d113c36261e844e6214bc36218f5637a444f2bf8bc25f1a8321134bc33d5935a1c98ec2ad8982a1138a1f1d19369052cd8a2bf834e2878362402874a3618fee296a08e0378ee23aca7163dbadb2998987e0528cf224f8bc2303a07a5c4941d287cd8a5c28a1e36d8d8a42d98d60d88deb29c8afe4d697c6621a9f61c9836a1d192be4c2893e07a82023264a1f2878d8b4a08dea36d97ee0d398ee34283623b9935ac0f8d8ac1b58ef63b83625db58ef0d89845638e84aa5a8eba7b358d73d58f4e7b858472bf987a6218f56a12872a4b192d21cf98ca486984629c8b360da895e0d4930a081985d611d65e16aa5a95fbcdea36d83624429736ba497235c883623d5976e61f979a1caa80e0da92c64c290de020af566205737406b0554aac9b246981baa3bab820a04deb36d834e5cd928237a92aa0d8974f61f97c65e691425d352ab0d88a722bf976e5f1988661e8722a7d8f56ad892be0da982a25792aa4c24deb5c6900637a574fb7698815cdd7364a0571b5c697215cfc36e729573736d970f5c69722402970d5c8c3626214deb37a971b0d897c6a9597995c3c3621df874e6214deb0d8ad326214db736d8de935dd00e5678f6a344900e567888635d8cce12b86f55c2e832c1b55a340695a15c1c53e13a56c327a8abd36dd3ce36d55c726c9ff14f3ea2ac1b4deb1ae834e36d9afa5188afe5719d6a52f9d6e29e96c22cd920a484921646e916a47d92665c19c82ba39d42307970a75da9064f38de95c2cc1e69da97a75596ce4c2570729e924a75dadda75caea26ef4deb351930a1618de95b0c98e260895e4c29d429839d5552fd4622bf9456b6d873e75d9c8249292d2486a69652f9d41571d46257095c61cf925aa9a87320d49c2a293866202f98c65b082224de81b6b9c56c35b3b06d571dd6e6be946272095c675d969f40295ed571cebe5188afe0da930a5bfac667509cae75555c3c1b9462515873e96b8c06406af7e1bb996aafd94f70f98421342c74251f4cf333c8d09530c11a11e431f2a78c42a35831d52fd6fec1b54b306e8d2613a431f101816200682de0c74ae30da930a26b812a2b854178b88b514f3c75a518a876a418352) (ReplayFast.packedGroup 6 0x75a9ed2020adb67b3836a4c28bc25129142711444f08e834e2c4844e1ce86cac1b9d651b2c082759adda75d823a0d38976a8a84524b09d6e3558a7a3aeaacea7c920a1c191ba1b283511cec23a0d3844e0209d7275989761ce9d7627b9d561e7862a3f99af91e7cd5652f918a75b473b759adb61d39d6e0d48a7aab3920a46eb06e1b2c1d6a8a82064b0ad0e755444f020823a0d3844e4c286ca1ce879e3eb836a409479f1ce836a7b0902653c873eba38f6a0d49e266d78af60879e8d1ceedda0da9ec91b2c23a0d3844e4c280821b2823a020834e4c2897e066873a30182a21e7836a7b1479f0ca8b12337a8fa0cf473b3ed834e4c2897e066901e0da9ec653c8cde4e08a7e739ae8e27246cb0da897e066832a2c49eca7b194f2b6daa1a33791667b083320cda8fa4ac833e49982a24f98dee669444f020844e1b28fb6a8a823a0d38ae225d8452213886a1ce92d229e879d213cf563edaa2a0d396fe1cf96ce2138dae26e8a3a946872a6d14ae31bc9a6d113c6ca020823a0d38bc23edaa2a1139cf2a959c4d1b2c6cab7686f269e46d32d88c811b2c08208e834e2c486cab6d96fe2b89ee11b2c0822f0823a0d386d21b2874e7b88afa7b746cb25daa2a2c4835207582065bf86ca29eaace482920e46e90de4598cf11b4c0821b49ec12f0ea2a1cf96cea9a80de515877e362901d2beca7a30d4ae37b29e36ba09165245c97625b9e25213c9162139e923559b45245ea2e7b5484f3598d526d846bb4b192ce42191c6b7b45232cc8872359ab9a4b189164b3444f4e0916640d8d7507ccec2822408311386ba1488082113adb65c6973661181f1148c362113c08261d9d663db9d66020844e7399ec61489ebe2138dea710484f406ad31148d4f208e834e4e09eca401884d113c0827b19d6611397367af444f61d823a0d391664a891ba0d691264c2408311380821ae41f35c2976d020c52211381f23828082c1b452311381f229c823a0d3852261f987a620aace482916a2b898863d5915aa04a84aa10a81a5f187065db985e351a8322be4ae362c974d148c362113c1f27599ec61139ebe0208db5113c23a0d39ec261d82d671082aa1a9844e7b28deaa8e96ce4499e8e47192ce146444f3ffa26507cc44e1ae8ae2113823a0d38b0e29c836a3d3930a148900a49883624d6987e5f19886a6a8bc21c9976e4afad6224f896a617982a08181fe07caf8a3268041498e8325c8452329c85212b8c44e3de8a7208e834e2b886ba3a8836a0ca8f4e4c2970e0d8987e5e68e667f696cebc6985d2b8c23a0d386ba148cc360d89879113d8767599ec211385224028ae27b245237b0987608e834e2c38f7a7af8cde45992a246e835a4c29126739868e148444f3de9ec21139875449e8325b3ab726d79e8e075ad0d442d41618e4f8b18a94553dbcfaeb769ce67b2aba2710484f3b3a9511bac86e4cc423b08e889a0529d65148c84e3af929e3e2444f0b59c423a8929e0aaa2a508ec89a05286ea7b2823a1489ebe53c844e405901a1de9ec67b08b163ae834a0d49c2a2989c42a95aeb29b79ce666992a254d916aa5a9b5d113c89a05286ea7b2823a1489ebe3db9ec21139027739aa567104f6f226814a1ba9eca3aeb0626d7a96a4b19a6e43786f27b1929e98c423b226814a61d86ea7b285227af823a405901a7b19ec22b8e822710423b226814a36d889a05285227af823a69b46eb148889a0529ebe1ba900a53c95ed1bac89a05298761489ebe4029a6e08eaa39148c89a052832a3db85227399a6e1bc9ec67108b16a959eca1b49ec251f9422a4f46d37399c42a959eca16b9ec62c5832a53c8ebe4a78676a4598ce1c1aa1a0d48a6270a45233db85223b58c0696b963e0a5965e197877a1b4a771148c89a0529a6e1bc9ec62c59c423db8dba7b08ea24a7a6de4a892ae45a91f6b8b99a61489ecaa12a8126d787064094523455889a05286f27b18b163d3832a53c8ee61d087d627aa61e98685aabe89b5ec0086ea14884f67e7a1967e6908a9edaa6a1cc98c621b8d8a4f981be2b850271469e8e3f9c21e0d44f6f226814a69b98760b59c420aa8f6e7398dea19c85ae1d3aa6a173a2393dbdc420aa86f23db9eca3b9874227a8fe64019ec23a8929ea644f6f1bc9c420aa9ec636ea8227b08ed61cf925aa9a835219681d2c14835a4c2a832ab99a126d74f6b16194f21caae8e789898aa7e4e83262926137ad8767b2aba27394db74c2835a61d4d8b3b98742b874d7773da84a6b4455f1c285ae15787752b8c08e24788ed0c7ccd2af541b735d831d052cdb60d3814a06d8dea2b88d89157c55e1b84d8b0db8d891d2cd2a3d8a8621d68b2206e923ab7daf6aa1d8db207a8ae61d24d8b3a08d8a1bd4e835238e82c1b8eaf1d681eaa1d810e2baa5ae40ba75d3a0ddee7798afe77c9026c1b8eaea0c9b0e355a84a46292c677a90de3b5af62bf14d8b362875a3a0948e3d8a8621d68d2a2c8836aa1d87324c28ae636c81ba07a874b23eaac6)) (q (ReplayFast.packedGroup 6 0x75f870e37b82be21689ea27985820f3875aa18835235181d60819ea66a0874a79ead0e73091ce78f9182a6793764e543cf02b9d7e1c3832a546951e0af8b0a4f4aafe19a87761578a2645c91763d78f5a39e912a45588e6446863621a86da0cf860a0f483ce28f848e01690424134def02b836e7164deb34086f536dc0ae0db96e1349cd26af14d8b2c2833ea71818eb6a9e3d361c0ae2bd4d773b9875a1984d0f1d78386a9a80de55244533b9875a3fb84523fc456308085612bdc36e4f140af02b8abe2bd4cf336c852a5384b9332685cd238c8ce2388aed2afd0021d98b922af8d6e36080de56786fd326c02ea474af702b90024f5875a2bd80ad305dc367009cc27074af72c2835e2bd8e4a0db979e5f297f22f0cbc20af8a252f0d79e19a97c92bdc35e1d98b922af8d8627982d6400a8ce0db979e5dc97162bd82be15ca2212eac75a3c94af75c5867a5f24ae32cba8f661241e32db81e102bc36e02b48cb0d996dd02bc8ca02b8ae21d6a7062164ae32a787662c2836670c966259082be19a8a263928e769cf96e5281c67a19a992d164c59216295a527bcff627b48cb02b88ca281885929fcade0d14a2716b920218391162898a22c174a071d98b9227bc9ee3a3af7e2a78ece3cf96fea2f49ef3b3afc5232cff621647eb6fe9b9902bc0ae1d99351078cb7636a40d734a8a0502bc36e0d789ee62280ae6248ff69fa80d60af979d035d77216089e60b5a23502bd7ca5fc870ab7d97721609742035984a02b81ba0cea10e8478fd68468d5a6188206bcb40d73d3870a0ca8b0a27391664a992ba61888ca460982e536a7c25c540af5f297f21c2adf65dc97423d3832a4d8935e0898b0a61281ba29f971619e83ca40c94da16e917245d912a45588e630f90de9c986e60cfa74e3e1848e1e5805e33481a223c907626689ae005986260b82ee1fa81e203580ad29fcc5629f4aab00683a604499f9284c20649749ef0db835e5fc875a9c198923d3936627b8a12a1d81eaab18a7fa7990c65e74a130db984927bc36e0d7875a9c18b0a273989262297f20ca92a6501986126ecf2abee497f3008661241cd5a241484f3438c6238946cb226aac10bac2ea00e9de60db9ebd1aec8722528b123558b320caa84a3d586b9113c1de8f442eb00e82ea77a836e7b042eb113836e11386ca45f42b721a86361b68f5a3d782ea0bba8460ad83d2123ae211b2c44e21386ca6d7808273985821c586823af877645e91f69ac96fe78949170f2a726bbe486b0ca871616ba5929b1860a48086361b682ea0bb8aaa3d68f5e2ea83d2123833e016904d213c44e45f86ca11380820db9b5e213834e5bf9e26245905a5759e8e7b282061d68351213dd661c3858253c803a21399a61ab877645c916aa129eca3ab874a69b484f759870e160803aa2aa99e2989e263079c421a6aefe9799eca4a7879f1d286f51b2c44e020917e00ea8320db9ce63af8682b7daa267b28706759acbe4b292d647d91829ac94da708a99e66944533d8902d113c03a1139df2778814a29eaace482916a1149b0ea129d25114c03a778814a1139df229eaace482916ac1baa26b6e9d25113c44e020803a77884526c3b06e0528a7aab3921247d920a46e8f6200e86ca729aefa1bd998a049879e77482060d1826e0cc81b2284479f052803a3568c16a679d9d1b2c75aa18835235181d6081aa46774445300e9de2b7db06d113c03a77b9de20528a7aab3920e4379166749423b5cf9ce5020c03a4a0803a778835e61d403b113803a75990b600e80821139d6608e901ac1895c108ec03a08e834e020844e759946275b84527208ebe1b29d764f39afa822836a755ac664c246cb518969d114c03a1b29d6500ec44e114809a4c2836a020844e1149a6a08e834e026930a066adda0ca8b127b28f56739872600e9ec230182a2a659c4100ec452b769eca1139a6a73987263d5823a0d3809a4c2819a405832a2c4b0626d79c4219d85ae9b18f42457916244c90a618d833e0f1850a14782a200ea3e9114c44e1e78452c1b8082301a5ae01c8a9e4068c4208e8b265bf80f60b787026ab803e0a4ac66a6b88024428a5e3168eca4db8cf638744531e78452020844e397823a0d3836a4c2aa2a5bf98d62c4884e25f872a21a497f6b4aa566ad486bb58886a3b0aa567129bfe25a92fd21ad43ab199cd9213dee273d9ede4509c511e7c44e39784524099ec9114c0821138e5e08e834e1b284511ceec4251546cb020844e1cf93ce1dfb06e1cf925a1cc8352a9a81ce07a937a70aae76b5e807e02287020749402b7844531cf8352496845253c94567b194f27b29b5e7b09c2a1caad7a9f985aa67992c5114c73e0d481d6496aa2a568821e4c29ec20379e8e2539c2aba388722939e26198a8020fa91c266991a29c7444f1139ebec1b844e75a86cab769ed60209ebe08e834e2c4aa2a1149b627b38eba4bf896a5bf9e291b2c44e7afb06e1139ebe1b29ed675a80822f0944aa959c451b2c44e) (ReplayFast.packedGroup 6 0x34b9fde2d8812a81187cd164d23ab2c91b5157c36e229836659096de587966239e85920ca8f4e157510b0db83661d9af7e43c96e940cdebe4c2af7e33d99a673990327b2871a7595033710af7e669858a2299ce6b7d9d666d7832a1c285ae0f2903218d8f4e44d9ec69bf8ff6a2d8402351853207583460cc85ce8db504f0db835e1d990b648198764d989d62a3910a3b5a8325fc97720ca870e160910e6258f56a128d564b192ce632a6fe1b886e616a848a96c80c6197904e0f1853207583462b98332b408f59443e8323b589d61d6a9069ed835225f820636a845e597510b0db835e5f2910a22dd896443979d1c6c71a22d510f0db835ea9597f1442c76643cc8261bf50832b49229413c3f219750272c594313f2cece40096c24e4affe3a5ca8e3a58c5a3cb4acb333af862b2927e80f41c30b281c10feced61d483fa1984f6b0d78f6936dcdb67604eaf2c5910d362c2c60b2820d18fd7ce715863e75e4d873b58a8e9b34d7f3b58a8e275a6121074cf753c8dee61d4a6b3599a92ae64a27b1091b5281e62aaa748272a38e929cf46c326baf7916cd16a9f842ef2cba8f502bc36e0bb83665b88af671680ae75f87122899ef23d5832a0af8b322c289cea959cfea0c9b7616c9ee620992c62398c3e421833e21b818e62d8d8a79e45b30bb80ae7169d7ea9583665b88af60d787123d582be2c2a84a16092c64b598ca30f918296a93761dd85b24e586c2a2a8a6227d48cbbe28441209eb9a3f09ea635184e102bc2ee02b836e7bd454739288250bdced23b28cf50bbc8ca02b82ee0bd836615148a7281994e1a49b99183c71a1c49c85151c546229900e2a789e61d98d7e36181b63b594aa476a8d6392a91a0db8b0a58796b25a895a60af8a6a1e686921839fbe396c5aa0314d871d990264fb87620db9b96590961e19aa49135fc546229900e2a78d7e3b5875252a91da196866298a8396bee821e9674d7f0db925d2f0cd7e1e4a9720374547279876615148a72f0836e22945472a7831a0c8810e0b7803e1514bc30db904d0bdc2ee02b836e0d989e61d982f654996e6151cdee39642f727982f622987ee28994125878dee15148a727995326df96ea37b91890bdca9e27988a60bd871228994120f3961d0bdd6626f0a8320bd9c85229c76654c910a5ba486ba48aaca3ab804119eca9e0c8820248e84be4de4547bdf8a2621a992e15c992e7179b9a19e85450bbc8ca02b8d860db82ee2cc835e40387665fc8f564208bc2229979e0af92063f28c721bd8d16b944fcb27982d6612982ea46879a8a048a73b5984a5fc832a4038b0a27989ce1d9a8ce9ef971660b9206a0c977215c82d65e782be1bda9c634591d2479a22a42290aa229833d2f0c35e5fc8b0a5f28bc20d797ca420984a0bb97f21c48f56403979ebdd82be9b18fca60b50830d7900e279876648192aa5d04bc33928bc25e7505f6ae9c363598c15410cfc2ae68d4613898611fbc71e1c49afd0bbc35e3fb401700592260bb87ee4174fef0db9895232c36e3fb80ae41090f254589e64208dee232508371590825f3866a75e832a3d585ae0d990325b7af7e66d50f341090b53fbd0423fb836e6dc50434458fee02b917e473836e355871e16089e64108ed6b108dee0d9963e30196620cc8296a12834619792ce07583c643c504327987661d88366a9a9042497d61e590aa5659850431d99041473d17e0db89e654c918a37b8e8d462dd867188a9e1d9876274185ae0d9834aa9a96ea2b785cebdfad86c0699c145fd17e0db8f0e2799aba6bfaa566b5918a37bca9eb2e8dee0cca749468c71e160924a281a791462c36657c517f0db9b7d449c2a230140c7031865d445cfee21680ae27982d60d7836e62597725e797f21c785820af8f56a1292c64b598ca460a5aa1dd85ea88c8f9a88d4cfb2c88cf9442e83239650b70d7836e62250830db9eed3fbc3663fb504f5ba95322a789e60f3c2020d1923a0cc937a0c5aade0f34fef3fb80ae0db89e6413966258796eaa959642416d63e0cc8c79413c9e61d9a83208083460cc90432a78e5a0c680260b7503b5ba9532b2e43fb0feaef5409c71a1c496313ffc0f60c84fef02b87660d78feea0c92053fbc36e3dbd7f262597ca3daea565e74f5b09ba5c2be2aa7d3cccb228044f2796b8ed61c498ca437b00247f85aa392865e3ce847251d4eaf29f80b9031ca5e1b380c53a3c3665ba4e7b0d9836e5b948b722d94d9396ca9e382c32204381eaa6b9ff21d84def2a78ed6301963e5bf89e20a593dd36dea567174d8702b835e0db989262597f21c48a265e74c7b1d4834928fcf363cc8f3d079d0820794a272c28e7640ea96d21adad60bd9ab90f4e9c227d43cf48e83460cc937a09b40af0d98db60db8d86b7d8dee0af885a3de89ea02b8b0a2798766547951a6dd9d7e0f49ee63feafe69d68dea4f483ce7a99e7a19a857221c8a266a093963968d161d29e3e1f7894222f926e49e9cc11d2cc7ab9443d302b8d86b7d9b76)))) (q (q (q (ReplayFast.packedGroup 6 0x100c0ae0db8df23658ffa100a45e8ee85721fa994e96291b6669457f40c80ae0db8df20d9964258795ca02ba58a4c2890e4c595f21c5903a15f877645c917645e912a45588e644691f624b503b3fe8d16963afae0a88e4a9b49202385911a2bd50330db83663fa96613fbd27a22f4feb48e9c8602b8ebe6f0946e37c8fcb36491b675943fb02b87667419d865ba83fa7b2a58a7184fbf14482391c4cb0a02b8a6e1a687113dacb4a3214f5f6ae91b69629b5d3c9d51254382b67154f0b3d784921b94df31a686826e6492f598930e4c482b5243d6621c296e51f1cb169b7471339b9061110e5b20db84411accd5224344431c486b211080ae3ae87c6a0c97721c7869a5e747131d992d9110c36e3c2989202b86b25fc8712b2f92d646087664b68df2a0c977238d97160ca8f564b198ca1b9848a4b391c642d8eba5e7869a364877602084fe13e8442081986224b984a2c4852124bcd164d9885e06e89b260b93321f7886e62e444348e93660d18ae60cc8f5a24b844206e893e618aa426124f0b0db80ae1ac97f2b2f92c64378b169b7979d37cc36e1f1d7f21ac8f6a5f246b31d98fee0db92dab7d836e5fc97721c386b2160935e4d993621d992da3fb80ae36e81ce27a979e1a6877645c917645e912a45588e644691f60ad97ca3b9a9069d7875a33c87c640b81ea06c83a637c42b702b869a1c38ebe16b90e20ada6c53a6c8323204df33e784e91f1cdba3a59716196a59e30885da195a4e11acc36e1f198966228d163feafe65fc97ca02b86b25e785ae962a4aa02084babeb47c71d9836e4b690b64d998963a68a2a9eda8321d6a906a1d81ea33c83523808df22b981b223d87c60a04e9b3a680ad3abc1bab9c4e9b62497f25f2870a5e74e97135866139fcb0a2c4834d39eee6e09f4e5b29b8e620f44e371ab9371366cf4ea68a6dd364cb0a0afa6f91c7c582a5f871e9e44d7bb2f8712b364a3b2518a392afcabeb8e4d6f1579ff1106c7661064d5f1d68e35347cb223474cf706e939d157c78e1574bc322e933d070ca920704087021afe9073cef20734baba2d8d6e35eafce03789f92e9c9429b84aaf00faff91e1c7862e9470b1c28aad2e4ceea2d04b6705cae5d2d0ca5a3b7a82d1c5c70a1c595e52bdcc0e3c24abf1a0869a5804957b5d8da922dca2e0bb48a7a9596f50b0c75e0b0488bb458e19203e90603083511f3efbab0640af0db836602b460f1d48e19113cd6611343cf34489aa1c6a7ad02bc1ce5b8860e02b81ce0f39ec11f1eac21f14757aa1aab213a471b22286d61eb89aa0b1810519ed23a203460f0738af5162c7c2469455f2d98b7e2f0431f1b9831e3e143cf548a8fd0ddc75eb3243173d88b1e3a6875680f42c33668d91073c37602b82c22a7836e0d9835e0f389d60c5855e073931657c871e598832a3d5858a5908ed6301a5ae297a5d60b282c602e87da39e886a0108b165af8336ae683464b181d63fa817e437852274491ca5ac893e3349329162cf560ca871e0d9836ec02961d073c55e3ed83161d9923aad98a261d8aa6a0d481f60738041157c9d62a7836e0d9858a5ba93163b38baa5b08fca1578d8235e8b91162c3162a7836e1d9923aad98a261f383fab2c855f400855e2d043fb1d8953214443170db83660c583fa5879316598aa565908c0615acd8ab3143fb48f833219e43174d58a9e5ba95327189d861449ff2bdfa83208095c60ca870624f89b6269a8062299d067a09e467ab831609b85ae2c487de0a8818e0cf909644a915646e86361b6928a0f1848a15a43cf2a7876653c930a33daf7e7399c4266983ce6d787160f28abe759876216bb0228e342c30dd836e0d780ae61d93660b083fa0d7836e5dc876616298961c78a8e27592063de8b163d290424b198ca43787a6392860e5f28ed636197f20ca8e5a1b8460f0db835e22d858b2a39366bc2855f4008ece3a58e8663996c10b0c36e0d7936602b98760dd82c20fee5d662442c30db835e1d983764d598965fc8f560ca9206a0c860e5f2820213b935e4d880ae2c591123abaa564b192ce23998ca43791c61b986e24728ca216f8b9a39f927249da6522d590520fe827a063833e0b08006b0143fb26c89b6269984a60b9862357a8d90ddc0ae0db83660d7904e40c89d62a7836e0d9855e0dd8ed6b108c0696b8a5e0b282c602e87da21a83fab2e80425af95f21fb96de59883365358f560d192c61ae81d63c996b27448e7abe089565a843771578fb62758a9e0db876640eaf7ead9923a229860e0dd98c25f39c8665381ea3d5858a1d8877648f91720cc916a0108fbe5178eb2b629cdd0ddc36e157903a183ab66bdf923a0dd951646d43770db923a468871a6bf923e0808ae60cc83751c6c71a50643773b0996e51b8042536917245a83763f19d5a351ad4140ec36e164c366497455f2758a9e0db83661578ed6b108c0696b82ca0b180ba40e80420cda875157c36e0d9910a1579532a3f96e9157c826164855d1f3ca9e17484ba) (ReplayFast.packedGroup 6 0x7189d0654c9b7e16b87224098e4a3999ef6301a5ae5159fde1de8b5267682fd0fec0ae6f983f772a9dfe0dbea5674a436739982b50d7c72e0adcb1663740af0d780ad08eceea2f941fb944a1b614aa40d073c1020c440af0db82b611081ce07e875202b823a1a686ae64b924216a9bc20ca8f5635e423b07e80ae3aea8321d480ae1d9836670cacc6a9a98d24c58d92083ad164c241fb164923e0cc8326080923a02b8eba1d98df21c481fa5119b9a721937a364acbe09b823a4b1818e06e8a922399cce0c68b1253e41fb1648202a89870648f8ad20c980ae1c4885a3de8df20cc83f6049826e06381ba07eacbea9592c65049c1e239aeda2c4833e46382a2a2841fb049827e24f826e06e818e02b8eba51b946651a9bc2754aeda3648b1207e918e7599d4629287daa2887fe0a89d5a0cf8872425909e42891ba45a8d3246ca8daa0388c63d492790fdc0ae37c923a3ae96fe0fdacbea9592ca64b9c0247da8c50fdc0ae51b8fca6f0434f36d9d01073c2b607384410d0c0de08184be3c541cf0d980ae3ae81ce3c39aba57c869a0fe41cf1c287ee0d980ae3ae84920739a0268d869a364acbe69b92d62a49182a2a8e3630241cf48e87ee2cc80ae073869a1ab96fe5049bc2700992e46d832a3d5acbe2a08126a2aa8ba71092c64b48a460a88cb62738b0a9bb88e66328c3e0fd91ee0cf9c5e1b986e29d3a9c621b818e12285aa1e59c1e3d68d1eb5e8342a1341cf1fb80ae3ae8fb61c785b64b291f60d38126a2aa99ea2e8a622a482a23c48c0e12183a60b783320d1820607390564178d0271541cf073961a34082e90d3c0ae1fb8eba1c785b64b5918238d923a64b938e0d345b73aeacbea4d89d275e8d461389d59124c0ae3ae95ca587930e4c59312598869a364832a3d5acbe1c7930a4b192ca4b596de2758a9263290de47d91821b986e21f18e361dd849216d96e656984f22c78d16a67ad160c8a58e5a881020b18a82010aefea53a9221cc8c1a5af8d0629a93868eb470b1fb83663ed87661d8925e0d283261c29ad66aeb00e6bf470b0d283261c4aa6a173870e1c247136869a02c039a351c3c0ae37c8eba1c7835208180de07d834a0c9aa6a48e87661bf8fea3d5acbe4b198ca1b9848a1c39c56010ad02345ae151c3c35208180de02b8eba1d9aa563648fbd1c2c0ae37ca492b9388650fecd9248e93a50d3d1b636499a50adc36e0ad83fa0d3a61e357434f0d384411a0cd1abc9434f0e180de1d7adf602b83665989642587834e962930a2c7888915fe02e70043fb0ad83faa0c8e8d0fec4420d996ea48e9d0602b8682a6995327188d920fe440399282e9072c1ca2c6aaf10d3d61e24396410adc442073836e0d982b60d3a99e100875a3b9a876a4183521968ade030ac5e2a4857e0ba85aaa9a87661768712b30820670c457f1d98573bf986fd100c0ae54c96ea48e812671891b61a69eca184a72239b838e30f8af6121434f0ad8d5e0d9836e02b81ce1d99a8a5ba99c21ab834e7bb902a30896febc143fb46d9ec90d3c36e54c83665baac667ab9d860ca99c202b9c620fe9eca3408b0a9c882bebbc91e60d390aabab9e450fed532a3f42b70d9836e0ad83f90d3ca6e30a879a250919d0adc57e48e903202b836e37c81ce1d9840204982b66b58f0e6779aba1c2a58a16b9b7a6d78a92ad9903ab3f851234b9b7201081f639e826e06e87163b88eda9748fde33fa43e9368dc693442b715f903248e8402049832a02b836e37c87661c3885a0ad9a1a5119b9a0d397ce160877645d88e630fa72208e8a92ad9acfe0c680420a881f609b818e06e833e2c49ccd0d3da1a510943e3de812602bae363fe8d163ab9cde1d29cce21c9cbe0d389421f79ce636482bea499cc222f8eb649e42b740c870e15f923a10081260ca80ae0db8df23af82b615c9a0271585821dd917245d917a46e88e647da6b2700a75231582a27078b120cf818e09b81d6081ad0e70d45731c3812602b8df2073876696285ae0ba8a9234b87ea4eb93b2b8185721dd47eb2a487fa04987e91fec78e1e480deb41820624e8fde0d447ebb3fab662a4923a144804207d826e09f81ba1c5a5d23f7a43e86a8516936471727587fab3e8a5d0adc36e40c857e48e84022168f7a049ae363fe82b66809c363458eae1d29c1e7008b1221c89420d39c421e68716293929a3518c16a36833ab4e91bd1c5dc4270d9c021f79c1e2508872502940e0ca831a1c582a216f8c163fb926d0d3cd96a3f42b71d986f616b80ae9628ffab8d8d96049832a0db8df21d98d163ab874a40e9e8e53b94ea708834e25087de1c58a4e4a68d46a3691be47088e644698ca47d91320ad471739f80ae0c68d2e0a8b026817a4ba934881222e8822427833d15cd17245d917a44a9156239911a47d82b5100c36e02b84026b58f0e3d744035bf80ae0db8df21c3885a100ae021dd917245d917a44a9156239911a30f91f615c94466e691b69c89ce515cc70e02b8ebe3c989169ac9999)) (q (ReplayFast.packedGroup 6 0x3ac8a362888a2e3b1a5fa44790920a390a647b92a2791860a0c2833e0568f8601380d233542ef40682ee1cf8ed6a5696ce10742ef7619d0619c85ae0bb458b54c862a6df9082ae742ef8999fde92a41434068eae34689b206e856e947827aa0f81f6050410700586fe0d681064ef96e67bc9efa159803a0bb901e7ba9d8236d9d021cfa8325b38dae6de8cee69042ef5499d8236d8f56740873ea0c96ce34f98d26de9eaa045872a7908a6a1629e7d041c35a16e901e0bba8227b996e20419d7e1cfa8325b38dae6dd8d5669042ef16e8b1654c9ef67bb96ea2a186a639985b27ab9d860ca8f4e1f198ce37f92a228ba9a630782ee34f925a791aac67a045bb16e8f4aa0892de6a095225b8803a16f9e7a18e9e3e041873e34f98d2045463b0419d7ea0c96ce6dd80ca7a945bf5488eae34689b2a0fa06204145bb2c59a8a7bd96ea2a186a616e9e8216c9eae761832a3d387c663388b64a845b35b385b116ed5323ab8d1a26ca83e81885b3a6998ce76145673ae9a65151d64ea95966d14ccf4a3d39d910dbc7da1f78a1277541b70758565032c72a29a401700580ca16e81b61bc848e06b41b7032801616e80ae6f9949277f836e72a8ed614c9de237b8b0a0af968674a81b677d85464169b11151cf560caa84a161872a35592c64b388e6632a6fe0cfa5aa08a85aac1a41b702b9de23b58a9e40381b668391da18e94aa76f998e1519da114cced65248a9e275a5beae28e92975856a0b18f3a74a9df66c4acba3038846a129686be492ce499a9790dbc0ae77f836e6f9444f15eafd1032c01616f80ca113803a2c281de1cf9a6a2abae8e1bc9a8a6809a8269f9a4e3ae85b1113ca922c7ad16077832281886f24ed41df1bc81af6a29a360ca8711041def675f9c5aa959cfd032c5be00580ae1bd9be677f9dfa3ae9d2aa959caa0329de29c88d9247486a245a998ea04a96a1c195366c440cb02b9be677f9d2aa959caa52484be2c78a9227580ae77f9d2aa959caa3d5832a77e8eba5249b121caa96a4b192ca4b398ca47d91c696a86e612281de77d902a14c9da21ed80962f1a78e0419dbe1ae9dd6b4f8edeb638b823ec888e39295feb8b83360cc998e010821a03241071eda78e2c780962758d2a03586d61eb8e8a0b181ae2e08106be1899236b41df2c78a922758eba02b9492b45844e76887b62f183ce76f8b121839dd607785229cc9685183c99e2d0ad3d113ca923ae9492270998ea2a8322963968604082c61138042a489dd5077cd6625381deb3545bf00585bb02b98161bc974116dea5658d45b30af8e6e3078b01159cd6662e45332a0a6b230785ea3c140171c080161bf853215984ee30193e2a85a5ae087821601c80de05d456714c86fe5fc98925e78f6e1d1a8325979576159803a0b58e760af876e0928c7a118a231159c7466348a8e1d1965eaa7aa6a98a45331bf84ee1d1853215993e2a858ad2087953611080de00e9c2aba38a6216c9efa7179ef266f8eba1a88d9116ccb0a16c8f4aa5b9c5a64b9c023ae8e6230a93c916cdd8671885933d390c5159c5321d198965fc98925e7988e3d2832a1f192a2455916aa078d46159979e1f192a245aa81e35192ae47d8e663ae8b160ca8f4ab5197169e88dfeb8b89c22868c0e622982e9c286822b8986115fc74654e453313b8f6e4f88ad20ccb01e00e85320d3857e6f09b9a71687269bb457f2c582be3969cfea959d7d14cdd867189d069629ef512fc752634ad16183449339d8e6e7c043fba2092a1005c0160fe86fe1cf925a634aa6a1cc942e0d4adae0fc877e123901e1108aae4f99c2a05daade0c3ad7a02281d212184c238184e9123c73e1ce44432a4ac9a70a43fb02b981662597f2624979e5dc872a065873e0d9803a6238a8e59785aac0090266328e4a4b1a5eaa12901a6224197a5b86b628885b24a840170fe8f6e11080167409b9a5119ad67218b161ca832a0d99cfe301a5ae0a880726ab81965f3a84a4b188e663290de0cfb0021e986b617a803a0b19ada497824a91041977f78a9e1ca8f4a40684923108e4a1e992a2455916a1b9a7e23f08eb213f851e1eca385005c44236d8ec22c58f4a12f9aba50494ca6f0a96a0ca92c64b388e663290de9bfb0021b987a63e1848a3928cd20059c5a2a78c0696b82a20cf818e0659c563559166707848e587af7ea6ba90d123c24a08a8532187a441065d01a51c84e9005cb166f08ec26aea96a4b190de1e98e4a3d294ca0ca98ca1b9848e122b00216f85ba3e18f0a4b291f62398b32a7f8a92065961e0059c564598e8215f9c1d065d6fea2a9c02a318865005e9fe2a4940a6f0940e36e8b9a334832a2c5831a0c882a20cf818e092819606684ea339a442676924e3bf8efa7e5801512fcf4a2c5aa5651b9afe1cba89e4b192ce43791c649987a63e18e4a3998e7675f803a301a5ae7f782c60b29ada497849275e8cde754a02e751844e2629d5aa5ea9223098042040996d124d01aa3386ee0bf44437be9d86) (ReplayFast.packedGroup 5 0xa0c9b121caa96abbfa7f64b18c1e77588e677d82060cf89a6b9641b72c780ae34a81bab989dd674a81b676887ae33d41b73ae8a8602b836e07e886e2b98c7a6c483461ca81b507ed8b64cc88fa77d893e1e582ba307ae29050c0ae0fd410700582f24b640fbbe39d21013c0161bf804e03e873e7179c623d29a026f0832a0418142597a83a16a9aba1ca90261b88e4a63292c6a129c5606bd01aa3341436f0832a1cf9c5e7188f4a2c59412050ab72a0c96ce1df81ea0759aba70d901e044872a3ab852270741070bc83a21cfa83250b40fb7179b9a7188f4a68094126f0832a1c9915a4b192ca63291321b9848a03e810664b814207e81eaa9a82020068112bb641430bc83a1041cec20b982f21a1b0661909aba0f185620e840fb3d28b166f0915a4b190de3e18cd247f8e4a0ca872663286e6122b0024b291322398ec20b9862a1deb06664b80fa1a3861e7168b52a339c564e09c1e041833e0c1818e13a846e676a035041c2a20aba04600e40fb19084f2910404f00586fe041804e7be834e3b5873e19685aa0aa9d820ca8f5603ea83a6de872a1b898ca4b1a84a7ba901a89da64ea3340fb0d380faa0c835a5b940fb1cf942d013c10600586fe0138f4a4b7803a03e835a57281ae1cf8ed6196a8325b3aa6a98a8d7e50b40fb0138f4a4b7803a0d680fa3b5873e1968a8e0bc873e0bb40fb4978f4a4b7803a2a382f203eaa6a05081faae78ad248a802603782e20b3a7c2bb141fb0d0815b2aa81e9050ea6a173aeb62a389d60aa82f2056863e050881a0b3807e01c828209b8202981828eb618d56915a006140a3b1050ea6a1738a8e888a23a219857a0a3ab9e2b4922a1e2ac4503ed25e3d292de00e8a8e27582f21c1862a1d1877a0d080fa2f590ca07e823e19c9c8605097cea1292c663290de96a85ea47f41433108c76050840e0e29cbd08fc77a1c1925e910841e18f8d56944823e36c9645107c41236e8c4231d8d6a103a50612082668ee8be2aeaa1b507ec15ab61a4428ee850613c850a07e40fb18a87060aa82f2899a23619c83060569c867ff832a04b80fa72f81425f38d56a12a2a24b1823e632aa8e88241430508d6a73389a629a9cdd0bbd25a634aa6a118aa990a3d12e6bf415b1a78672653404f0aa82f20d696ea7618f4e4b7803a2758a8e16282ee7bb804e74180d31cf8ed6634aa6a2818659013cf4e0ca952e54a8b160aa82e619c85ae1c890d2a45a6c663699c23928e5639c915e4589156))) (q (q (ReplayFast.packedGroup 3 0x8999f364039d2a77daba272a8ed606dae6276f81d2b7e9da1074c0aea7191d2a0c916aa129b1106dced602b9df677f9dd6354a25e36b875231e897e19681d236841430bc80ae2758b1e050869e1a986726639dfa72a8a8e96fab8a3a48ed6aa7a612197ab5e07e8659050cb1e27582f205081b62a3a5beae28e923b5aa9e2978f3a197865a20b8b4a07ecd06b98926906dc0ae77f8b320aa9dfa2a18eba06d9dbe2c49d2a0ca8f5607e9da208fa8326c4a96a4b192ca2399086424833e28c9fc6063830a40a80cea99423f21b88728159dd507ecf560ca8b123ae8a860aa80ae) (ReplayFast.packedGroup 2 0x1bd804e005810602b9dfe0aa82f205082d6778856677e81b61a786726639caa07e9dd6b98a7c276fada67689d2a1e681d28a0900e77d41fb02b867272a9dfe778856677e869e663a83a6c49d2a0ca8f561caab9a4b198ca30f86e217a8e9d06dc0ae77f8142778856677e82f20b582aa)) (ReplayFast.packedGroup 0 0x50c04e077810702b9be6))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(3,55399466),(5,66633752),(14,55673428),(19,66713696),(24,1722263979373793930942504),(30,3736206640161297542),(32,55652436),(33,31327619725),(38,34020360849),(43,65),(49,4439156313402465448),(50,2292126543291643439),(52,8775780696157848),(53,9024618900855469),(55,105667),(57,20493315102218),(58,55388813),(59,15828877396617),(60,3500186778604999812),(62,4584115652720885818),(65,66682976),(66,13216728019513),(69,8494580599431813),(72,11840188891672),(80,66677856),(82,28479629388),(83,8425104672366735),(86,3501490871880471185),(87,20493046666767),(91,9023993152580144),(101,4477016614663733),(106,7226147490568838),(107,17143962108585),(112,28642194053),(114,8810965062721677),(115,22722979975),(118,4258763493333869193),(120,16731107859630),(121,14252833943327750),(124,4475091667938863),(127,27835835015),(140,20217631886863),(142,31054196393),(145,12674429056479793),(149,1774171966985063916071),(162,978832084612323219978),(169,17693038444175),(172,8595173534886425),(173,8744182540350),(174,14786179920862793),(176,17626471433391),(180,31183686820),(182,8424893404237449),(186,33349019732),(189,8777914769573037),(190,11702210941977),(191,17624981915701),(197,2356525126708572806804),(199,471177238827453140713796809741),(208,34142510225),(215,4477021460655663),(217,8744182512693),(220,32252174448),(221,9024756734330031),(223,6561154026616152589),(224,28325467697232),(225,66952879),(228,5851894027407911),(229,108211),(231,12814753950097933),(232,39919668),(235,28369841842),(236,7191378371307560),(237,17075106320552),(243,2337862103750819787396),(244,2292234641045760532),(249,17623506569257),(254,6867962852490124814),(256,17074682662996),(262,17065018688057),(264,31182112809),(268,31182098473),(270,33860679705),(272,4548369295581459087),(275,2787497856710645404174),(276,8989089587626167),(279,16455553885363),(280,64317083),(291,33470901913),(292,4584540742547188277),(298,1116160266116333684199558),(300,34402799657),(301,16036109568655),(303,14663334846105),(306,9023991281698869),(309,32122162831),(312,32408968849),(324,14663336669841),(328,600867454822469225690126),(329,3529349403374287360567),(330,62740111),(331,4401786243312019976),(332,17488065918584),(337,4546041892792461840),(340,4403688262599757877),(342,15966182641797),(343,63276719),(345,8743636199961),(346,7507627441205909),(347,8777501773238977),(348,34288795831),(351,13287466816146),(356,8601768064565),(365,1774171126890402441744),(368,4204969135871987334),(375,31316855445),(379,9024550047436457),(385,17624978237493),(387,2226984009241102484663),(392,7472301440264213),(396,62749867),(405,17075108172456),(409,15899748551826),(414,7613176523859089),(421,3465179634828864040),(426,8597238735465008),(428,14539888238304782),(429,26130200688181),(430,4476191179568687),(432,4493727689787934865),(434,19230167629),(436,8742455384329416),(442,8917891906082891),(443,9024332996356745),(454,2226676954537881318020),(469,4259153482138080389),(481,283390154954858011123008516),(487,4602587862150508177),(498,8424898512916102),(499,2273370662984260611733),(515,17550362377399),(521,34291970773),(531,9023791439108777),(538,4439156108712022660),(543,1034857392292956229671),(553,2347209142995315878416),(555,9023445019990093),(562,16589215046794),(566,3212413726655277606),(568,8810552217646221),(576,4402843837669613621),(577,6020791612624900655),(597,2328765960813729651886),(609,4330647011117537297),(622,2374900870095950155943),(623,1116511404076521682444428),(630,7048439057683078),(634,130811),(635,4602590479408771729),(636,2237627806217439757),(641,7755433901895826),(644,27836910737),(645,17418832677012),(647,4620180048189923977),(649,8775570500690570),(654,4476813820862029),(655,2365677498542818693288),(656,7473266488057999),(668,33341648985),(671,108174),(682,6415536173163141),(684,17999170370864136937159026613852957728838660),(686,22588497960),(687,6767925744923152),(688,2365749697146938036377),(690,605617366651361624988160170),(702,4406376759859771),(704,2183901960995908116),(729,2309813791375638995085),(740,4458051561527805111),(741,3429006858427067957),(745,1580335181673888581194308),(746,17557489052401),(747,2198591551082390381615),(752,22279759104525),(754,9023791438842511),(755,19352548377),(757,39922315),(759,7472301440264725),(781,4405824854202939),(798,48062106),(802,6780179700637544503),(806,4439649310559801491),(809,17616119867445),(828,62741675),(830,2365749485905554545346),(832,8494029762540177),(834,34290893495),(835,66936452),(841,8530935485400237),(846,2021451102655881231),(847,13357530555012),(848,16452050296461),(850,34020367043),(851,2346020475817933680656),(855,66940584),(856,2217922835781417509519),(858,4494079533909639849),(859,16589357134481),(861,66940582),(865,2347284903490343759529),(866,7507626361694863),(868,8330916687925),(870,591413534971232147761690),(871,4401786243832358924),(890,8494029767520913),(891,8775503265477265),(895,4406377164338744),(898,4583270403175690897),(902,26088136324),(906,2217325329197302061584),(908,33887742697),(913,2310247085608601717892),(933,8671805038219407),(934,2291836267465186321617),(962,11055254156893722),(963,51207214),(972,8915898636247692),(976,8742152990261),(986,2291727934576021056168),(988,8600134105508498),(994,17137238618670),(1003,34022458039),(1006,28103220877),(1017,54361263),(1023,29031211655),(1070,55406246),(1074,39922311),(1077,2199836282807144986),(1084,34290903744),(1097,65352213),(1103,12815647305127461),(1104,4406374602403381),(1105,2256064895942421033),(1107,4475040379397240372),(1121,17557489050317),(1130,27567399557),(1148,2292234987870929470),(1206,25809723488),(1208,14328575312840780),(1216,17144223212742),(1222,7191375158485576),(1224,4403828994703911461),(1227,17209454072986),(1230,16452051345033),(1236,50409616),(1248,4477020376692279),(1258,13449174320455215),(1262,16791486097968),(1264,4512306620812852378),(1272,50672686),(1273,6837402350986378),(1274,8989434393760450),(1277,27971625612),(1281,54361233),(1289,11970670340647477),(1291,25549429928),(1293,4477021453315637),(1299,24069098133),(1302,17487425035950),(1310,34276208294),(1311,34290893502),(1313,8742248285556901),(1314,2183831385153770039),(1320,17212810302643),(1321,4403828994703649317),(1322,17625670315673),(1323,23129574025),(1324,8071331965388945),(1325,3807312189445138980),(1326,55650955),(1328,11635914781317),(1329,33470115494),(1330,12530331975220),(1331,8597241712372266),(1332,20707613321),(1341,17616657270825),(1359,16791480109621),(1360,2290428042017403842576),(1361,13288408425092),(1363,1118157698477461639736),(1365,8326479098892),(1372,55650951),(1374,8668982564688516),(1425,9018903860634159),(1440,17624594501328),(1456,34290918126),(1461,9019439255154229),(1473,4257567224280194700),(1485,33483489975)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3eb925a5b383822bf977e5eb987262a8d5a2578a7a2cd920a48391ba30fad0e244a72261687de00eac1e60f43832bfa8325b38faeadc81d60e086f25cb973a0b9b0050e0d76a5dd895e1ac8a7a0e047575d597865e597a60b9c95e29d415b0d88bae065aa2a056419733b97cd056cbae0568afe337819662b98025f697ae0ca85ae3d391421d5afe2c0090d662a8e4a458971e486a6962d48c7e33541972eb8cde2bf892e0658ec2a95875649297fe4b18f4a4379a22ad882e63e0803a335aabe5f9419733797b22708195337ccde5d6492f2bf97825d597865ea94ca3b08d5649293823d5ab624b397265e48cd69bf81ba26b8c5609e892e5c04baf056b05529ace6629a415b0d8aa2a05649bb6888039056c77a05641972bf97d65ec97ce5f69782a1281964b192d200e90de486916698ca6965ef8e4a80b97b91d5c72e1c89801056c342407870226e87560568bae33bd7a2628aa565fd4baf337aa6a173940636b8cee60097ae61c872216b8bad33bcd561cb915292b415b056b021337d7565dfaa565d747570d0901e1c089ba2bf97d65ec97ce5f697825d68f4e0ca81eaa129a224b1803a63290de2a386e6459af6612297be3348b1a1d549bb1cfa8323b596ce496aa6a5978adeb6b89f250b84620e9811298489ba1214cd75e3983e5eeaa565f84cc70758206a91980d32dd5ea29d9695326cafe02b981e609981a5d88a7aaa984679a58465317d5fa5bcad2659b4b2f8508efa85a4ab35d697c25ef8d6628e471b1c696f52a5d7d21c897751dbcd469e5471b59a915a592423310b823116fc41216f45633148561074c9e607447131e487190f3cd4a0f3467fb91867d0c2c30a1db45ef08985ed153c54e1c446c32a586c11d9ceca1d9458b3b2858912acb2e2ac40f303c82cd00ac02a12a4acb2d78ac91c6c1c21c643cf07083cd306c9e23264c1701c95792f9ced29d0445f0e5845d2f3cb7e39149f31cf95450f1c8ba27c43930f18391083c21e037820d2d9c9466194b4ba7d8d565fe97b229e872ea7c895e25d89825fa97e698397e1266cd5620f407b220899aa9ca6ea0cd80791b9c72a1b94b4324f9dda081888209c810ea324b332cc89827464b332578976748a60e7474b0b24f8d6d262ea261c1a83276a9d1a76c9cb635b8f562624b07a049a761c18fe659f4467ab384652bdcc1e553468734681ba26c86852b8ea5e62349d302b949126dc0ae72a41ef26d89d207b4acf26993f506bce4a06b4aaf2f397f10d7c36a58c966a5798e620d74a8340d93a929bc36a0d8955d29ac72a0ad4a3753dac0a12c4a331c9872aac64993037822202f899128bc3620da9585288ed56adf985a46a983d274c9b663d49c31c9872a5d6499f02b9d29264dc6e198498b24f92bd261c0ae606497f48e83424de496faa9a695256d01ec15446760284666014943299abdd112e3a28ad844a80a493bba1814924bc1d611344670da8b36558895e983980d036c68aa318c2a03692924368465245eb7e601471f0da88211c3c70e1c7490fa59a631231c36a58d48bf1d087324f98d5d22dcb0e4a9488f58a966e962964d222dbeaa1e9bed219e11e219a48521bc2a296f8bdd219c8ba918485b2fb8e9920fcfc23f18f4a3d58ec272446e73d586e520bd636bbe9599139c8ea13988ed208c0ae595481b02b967519fcc5e19f40cb3d580c9204cb5eaa247fb909825281442e733782e5080c20209b45230ca872a14847ef29b8e620f4cb060f442af30a82ad1fade4e7ad895a5bd47db29b82ad1f1cca233947b325d96791e6c41e5b7437f0df896a2519d991ddc0ae780476f7889e3a79d89427a8430b78283091d9ca8e3a18f2d1d8c0ae775437f7688942775422f2e78516371822e0dfa626168474b0da968d1afcc0215086bd1ced102165471f0d895611c5cfe2be198bd1c4cbee247a5e11c3c36a4b6450708dabc108cc5069a082311c2c076b5246e30da96891abcace9b0468f02b9dc11a1cad2a39468302b9b120da95e9196c0ae664464302b9df518fc3460cc82dd18ec0ae6c4461fad589c517bc98a4c645bf042841a1a7981d16ec9d64c045b32f88c2d162ce861cd45672efa689158c5ee2d441fb07e8485051ca562b68fe104fc13e0518a9e02e42db2fb84720b6453732884f2a6683e109ac0b611c8269142c83e99741e707990e909ac06e09aac110dbc36e140c97a261441f38a96b50fdc4f22f88c320e2d16e0f8436f0db89765a9436f5ad89825a6434f72a9b120f2998d0c7ddbe778879a768430b9d99e1e25b9e590bbc96e5ac42e72c3af650b8c1869b542bb3318f750abceba3d285350a3c32a2c5915a1c992c623998ca437831e0cf423f2fb848107ec06ea1f41df01f8072b9c41d339da6e662941b70a5aadd050dbda1e69bd5041c82a40f404f2758b65005c04e041a002005804e04186f26a281421cf82f23eb98d26a08a861a9856600eb0563ae835268d90163e69a7e1ee9a4e307a6b2bbf91f667782ba0879a61) (ReplayFast.packedGroup 6 0x16b89d619f815a27a980e05b89863fea4aa17384ba00d83329c3416f06b80ae07481165ed80d6607af0e60491426088b1e16b832a3af8a7a4d1934219f8afe1198af6257920a4839806507a9b246b8a8a2e38c123928e5263aaa9eaa6ab761e59fa20a18872bc688c2064819e12a40d70d881ae05690f204581d206b815a02b981229982d602b98122f797b627a97de16b85926088ff69faa24a5d886f617485cebe584ba2d88b7600d802288280d6130a6a688684f205b41170d881fe056875a06b80ae5f781160b9940660342e706b80ae60781d229e8afe056afe660684664838c3e9c8981248291ba27aa8621d68ee625783524d28d460758cc63a58912602885e1f79805045c1ae02b981e4d2815a1d689eaa18a75e0748afe40b98223608f4e9b7980e68892b660481ea9ed8116486891507fc36205693fa1d681d206b80ae60897de3d39a226048a8e07f82060d5a59e5978ad228141ff0568ee606b80ae07493fa6088f4e688981216e832a27aa75e400981aa18980e1ae980a1d6a8760d4ac1e03041d30b981af0568e5e0d8815a1d39406056874eb76947e06b81fea9a85ce074861a2bf83820ee83e619985221b097f65feaadab1f46c306b815a1d3947eb768afe0ca86c2626914262746c32a2874e51faa6ab7686ba62986763afa9b239298d2aa646bb22d8a1a30d46675f397d65f48afa5ec461b056874e07f81ae51faa6ab7685ce07483bab0783490eec1fe06b815a1d3947eb768afe0ee861a626989e45097f5186c15a1d3adda51f81ae2bf861a5feaada52297e1186c1ae056874e51fadda2bf861a9a5920a484915647d86666298676bb5466706b85ae056874e51f9142c00aa2a2a5461b60d914260e45235fa986e45098690eed7ce5f597d25ec97baba0a6dd074cafe00e82d615b8ea20af81d241ca26289ca2464ab861aa969f0e5ec41ff06b815a1d3947eb7689ea2bfa8329d78ee6a1da7b6a41ab725b38ade07f83820ee83e61488a8a1ee8bc625545230758d462bf80c22978a622cd920a48391ba437aa4260c97ea459986d0f9d7e6614985629ea9b69b743bb00e856e9718a010e0c38225d8b650e0d84e257984107fd6ce0378d3eadc81f62b98adea9a81aaab180c22978aa21f088fa37d8caa199aae506bc15a06b8e5e5e841af06b9782056adda5ea874e51f97a629e9336ab4801aa9a89ea2bf978630d979206a81fe00e89d61f08b1a01e97962578b36482921646aaa2a46e92665e3975630787debc441ff29e8c365e48ebe39888d60e041af056adda5ea874e51f97a629e9336ab48afea1da906adc96ce3519786075979630d895e5e48b36ab1920aa57978d056c1ae05682e60d880ae07f98250b9c0ae0d89789056c3620b981ae02b97de6098f560ca815a2bf8686a0c980e5d88d661ca8fc228e92c64b4980a632921a34486e6adf86f6122980606e91a613a8c569aa42e71bf81af0d8aa2a0b9815a1a183420f9809a2bf8cde0ee98ae60097da3d3832a1c89142435afe262a81ae5c743bb02683ba14897b25ff97fa1acca7a50d4687081923a23245234068cde0268afe14883ba5ec97fe3b081f23d29a2272b97e600e8cd626c8c7280b87ae1d986c238843bb33785223598afe2708f563d0883e2ac97d64b192d268890de486803a7c3ab7e39283b9148d7c2a9597e90f9c3420b9815a0268afe5b397360f998ae60098aa61c8d3e29ea6de2d38a210f9d7365b3809a0f985221a197feab697fa2a0af351a1d7361cf98d20268afe3d5872aae692c64b48c3e437921aadf856e1a1811634f468760da6de60e456f2bf803a29c81d2509452302696ce5cd83e61cf98d22bf977a5dd975e34f8f4a688a6de00e92b6045921aadf97650f9d76a61b97ea29a98690b9ea2a0b9438346a978d0b9d7ae2bf815a5d582e65e0809a5ea872ea2792c64378f4a1e98e4a5c983825e9904a00e83e65e582062b381a623243e75eb97823b08afe07c9cae5e483bb80b8cd50e0d7ae2bf815a5d582e65e0809a5ea872ea2792c6437af66334901a0e097962698ace9478e260ee83e65c043835eb97823b08afe07c9cae5e4856e33542e702697aa3d2ab725b3925a5e181d65e585225e486865c9415b0d88159065dbaea129aa5056c15a02b978a60981fea0c80ae05698265e2819607fd7b6a9597dd065c0ae056819675280ae5d8981a6098afe326a84a3b592d248684669a58a666019812be0ad3e60286ba60341971bf815b0d8aa2a0e0819605681fe1bc975107fc3823378afe0b9820607fa9f62d289c23d5ab621d541ff0b982060e08cde0568afe07f86b25ec924a4b4921a9a587576a68cd507fd0123378afe5e097865328ec23d5ab625c98cd6b9889a29f081fe5e483fe5c08976b5642e70e08cde0568afe24b87562d2aa565f082e65f4492f36b8cde404892e1ac86f25c9492f3558afe5fa97b225781f23b0a5465f99cae26b8cd51acea561bc97290e0c36205683821bc97450e0eb72075a832)) (q (ReplayFast.packedGroup 6 0x324aa2a00981feafd94ae0b441ff05b80d25bf8c92a8a80260c4aec207f877a12c8c0907ff0220b441af655994229d995d056cdbe91b412b1c0828e03481ae040a99e009816e407812a0ad80726ab830eb729fde0a8877e1c18746aa581fe11d83560a1815a00e82c6010a92227183b20ee966a59c838259943bb16baa5645087ea93043b359296525f3838339991f10d5d60258896265838c1e68c41ff11fa5960bf962a580962e07f960506bc28e034802605b901e04a81ae0b9c2b60c387020b982bbc1882b90b9c0726ab830e13784da9aa83be2d68b623bb8c1602eabfa20d88ae23c965a5ae963aa9596110aec1d253d42b70c68a9200e96d23a8a2a60af962a580962e58196261c982b50a3c16e04a901e05f427b532962d074ebfe29fad8506bd58e565959256a914256b417f00980d22bf832297283122988a920a8803a5b48ea282689f64748c3e45a920e1c68b36223a9d22c08816056960d04ac16e4078026034817e04a8701064c3320a7834617482062db8e3e306412b049812a324aa2a03d83fe043834248e81920c381ae13683be705a8062d68b6209e8eee0818c1906bdfde0a8812604a8c9203d83fe108897e0b18ea20bf91d5064c77e1c1831a2a4803a3a881924f6829e7054193108860664f991664e95e264d418764f991664d83b229d417f034aa2a0098afe5bf83220c48a622a482a27f7803a05f802e0ccaa6a4f887061c0818667e84da0a0893e2cd920a483916a30fa9ea3df899a124adbe71c41873a8901e32483fe10c91d60bf84da0a0893e9f3939505fcea27f782a240782de006808a0bf99fa12c91d505bc16e00980d206b81d21bc817b56f95baa9595d905bc0d2301a5ae01c81ae6ab80262a781860838286056803a0b18e4e05b83460cd804204080ba1c08ed2064416f034802606b81860838a9e3938c060a1815a00e82c696b80726ab9fde2bf81d602c8d8a010aaca05b817a05f8166b8487022718dae1de8be6162880216e828e13783aa11d8b822d48cce39286de3d186ae22b8f820db96b65ae83fa5ab428f4ff8e320bf416f2a78c0696b80726ab80b2afe816e0838e4e0648701056ca66056428715196f9083d3264baaa564bb41930a8877a1bb8a36565959256c81fe56b4187034a5aea8a819206180d107fcf4e0a341af034802606b81d21bc95b5074ca9e301a5ae01c9aae4048be6a8aaf7e3ff86f210386ee53d8c0906bc0d2301a5ae01c80262bf81ae580962eacc92e6581962a4e08f563b087264568f8a584ab624b192ce355960e437a6feb84a632acb8e4a113a02e075863d06be5aea8a8186064c3460cc897d061ea2a0d0923a46da5ae0978266081aa2a0d0923a5bfaf7e30180722a782de07a9c2e06b81862c9819223c86deb99862d064ca9ebdb81923b4990e3ce41af2a78b6e3b28c19061c25e01c9aae06b81d20ae81862bb41d31c084ea1de86ed06bef6e32b8f762bb88960648ed26754193349870105bced29f140270da80d2009ac364968aeaa18873e357823a171900a03598d21238352b76844200ea99e51e80be3b98ae61ccaa6a176a62a5b481222df8bce0af88bea7aaade0238c3e37d920e0db8a01048ce0e58140d71cf83523589259009c0d2496873e0d498d2a9a848e0358122b6b802669a844200e836a0af8a665b4a9ea474916a05696fa5bc8116a9b83ea1a895ad056c592a5b9671045cc5e5be4027034848e256873ea9a8122b6b80d61cc8352634925a2bf836a0458026b458e4e00e8a4a298ad7a0af85da05683ea1bc95ce574a9e2302415b2b98992516892a24f8b369f3920a5bd96ee57da9de59a412303480d61cf87320d498d2a9a848e4968afe0da812269a844200e962e4b99606589962aba396ca1f6960e0a88c2a4f9ab2d048c0d61cf835207598d21238116009ad16ba3803a58bab325819626583a8d2260961629d821e5774117035925a2b9873e1cc8352a9a848e0838992ab28b721e38b7a3c393264c78da624a893e29d92ed035c73ea9a848ea8a96fe25f89f250bb0520c8831201f808ab5e84861df82821768e121b440d302b80d61c383620358a6e04880d21d3947eb768116035836a560957e4509559048c0d629b80d227a85c64028ee60358116b76874e51f81222758afe0da8372560957e9b78a7a4ad921a2cda6962579566b47956d048c03a15b90724ab836a29b86b656040d30358a6e03580d21bc8121034c11603580d20da8d4d034c0d20da873e04580d6560958655f8e663d38eba48782b6550872aa9a857e55440d30568a8e04580d60da8a2ea9580d2556415b00e80d629b8a6604580d6164836a28b9582a95955a1cf8faea9a957e3aea72236491d2550916a15fa96a55441170e880d70d881ae02b81d204597b6035981ebc398123af8a7a4d2867e0568afe5f791426088b1e05b8206b8d981a1198af6484980647d8a8a1eda5b63228d8e392a83505bc1ae02b81d204597b6035981ebc398125f791426088b1e) (ReplayFast.packedGroup 6 0x7809e063d5812a72c8ec21c9ab62048412b00980ae00f9e0678080d22bfa8326c6a84a4b4921a9a581235bf9da900fc09a034802600f410f0819a9900fc1162a783220c6810e382803e1e2ab8a0b7411748e8a26b108ded026c6fe009c09a39781160268026034812a05b8122061803aa868ad2b6dadda1d384420d441870afaf0e9f397ce2639631048c12a034809a1d383520da812105bc12a045809ab6dab3504ac116034809a1d38352b768afe08180de04a816e3af8186bc3851200e41870d4820603785126f39bba6f1803a257a7d239882a2235a7526ec416f034809a1d3835208180de045adb6b769d8a75885122579bca00e9c660af8a02971a9e904ac0d2026874e0d482060378116b6d80265f39c8e71f85122579b8a00e82be9f34117026874e045ad4e05b4117034809a1d38352383aa1a2b4adb6b76812a045af0e05ec44200e4117034809a1d38352383836aa868ad2b6dadda04596f104ac0d2026874e0d48e0e0daaa1a2b4adb6b76802604a964e1108a7a164803905bc0d2026aa1a0cc8026173874e0d48e0e0cd8aeab6daddaa8a81f6081aaaa037817a05b817e4e58b964508722642417f5bf8c9207f83b2108416f0348026026874eb6daa2a05e835208180dea868aeaaaa96fe0cd8332b76812a29e816d05ec35208180de049828ea2e416f3248ad2110937a00e8432164995904ac0d2026874e0d4aa1a2b4adb6b76802674581173d3844226e40f72a48d9200e409b0da80260348116026812605e80d2045809a04680260da8126083817e040a99e04a80f605b818600e417f1d18e1905bc0d2009820e2bf8a920c68e4e0b1870618a80420cda9220d181d605b81de05f828645086b259c417f583962e2a9961505bd602593964a0d9965103de99e2a78c06406856231d8bea35aa8cec1887024ff8eca1b78bd20bd84da2e08eaa3858cbe27f8d7226f409b045836a04a802603d809a405816ec18abf61bc94ae53d40f7045836a04a802603480f6083816e05f81ae2a48e4e05b877a0b941af03480260da820e2bf803a3a88a660618746386aa6a01c811e01d85ce4c1960e58b96260ab9629061c36a061966e0d79671061c36a06181ae0d5962e58995e258a41870da8a3209e8356594417f05b8a9e301901a1bb82b903dc11604a80260348afea8a923a0d096fe043abf603d827e46d803a07a82d218a8702340832653d9396061af0e0af817e0ee432704399dab5fa80638942d30348116a8a810e0d0877a07a427f0d0870607a40f7a8a810e03d96fe1a183422a78c064068c426ab8702200897e30583320b182f6a018a1e3878b2668741df5bd96aa73a96c506bd64e59295e2594417f4e5995a578995d045c36a04a802603483220c48a9205f8116a8a8746157b062a858382a9a8e1a1c0aade022848611e8e065c1411703483222a4831255c812a00999fa02282de0cc8346045809a4059b922f282d1045c0d20c483222a4802655c99fa02282dea9a870600e82a296b81ae5b483faa7a91d241c916a4aba63204541af03483120c88a92009957267e808a0b783320d181d6a9a87064f8803e52e803a0a88a62291a5ca96b812ab1981ae077840ebb48d0209f83260f9427f1139e4a9ea9e89077cb5a2da8b6e0f08f763408b26a8341af0ee844a0ca81deb9c9ba6745818e555417f03483222a4803a0c482a2298a5ae0da802605faa2a1d1816e0e096d2a7a91d230f916a4a1871a9e9888e1fb965105fc0d20c88a920c4836a55c812a00983fe06b870618a877a05f809a1bc816ebb094f505fc0d20c88a920c4803a0a88a62972a5ae04a80261c0817e340827e112c3ba0779d166e99cc69fe9cd509fc27e0f99d8ebc39bcd0f9c3e6464af0e6f443e76f28532431427f0348afe0d0ac660c983e62cd893e09f81d6112844fbc39c3e71d8aa6703444b792ab7e7ac43272bf85925b29c0a71c9cea70e41df16496ca6e841af03483222a483120da957200983fe00e82a2298a5ca96b812a0d2aa6a1df8326ab782de405844e06b81de05b83fa09e966a59caeb259b41df4058b2a077828224f8e122808432483939665e9966b5c88a106bc77e40581ae0228722119816e0f28449119d0162bf81de0a0893e3848a0210c83e6061ad7243141af2bf81ae0a0816e580964a594aeb259341af24f8e1210c81ad113d01611384666a8af0e6c044670da84660d595dd119d0162ca81de0a0893e3848a0210c920e0f99396b5c88a263e444f6b89a9e1649ac50fed66a59c919259b43e7482921245a91f64569f02673a8c679443bb7239c924649c9504ac36a04a43b301d9c15083c20e4b943830d283261bc95b656f95bac0395d90d5ef0e229416f5639596564aa5656c412b009816e04a817b1bc817a56d41ff48e96fe0c48c9210c82b60ff416f034aa2a0d0923a04a816e00981fea678126a2e82b667e808a6748b5a0b4c6f20f042b7006802e03c428f0d481ea022a6bd07fc1fe1bc812907fc16e03496fe))) (q (q (ReplayFast.packedGroup 6 0xf86860258a7a3bc80262bf80ae032a832a89898a2c29cb604a87069feaa766fc40cb2bf80ae0329d9676d9dce6c2895229d40cb29e8afe02b837e2cd920e30fa7226f59bde6a980ca6fc412b7659c9e76d9dce2549399041cafe02b893a6c38a7677c409703496fe034803e0258686037a8fd025c03e00980d202b810604a813e76a809677a413f034803e1a180de00980ae2508afe2a7813e067819224e9ca6767814a7748b36a95920a77c91baba596c1064c0d22a7803e1a180de00980ae16481927f781ae9ea9c9a76baa5673e9db106bc0ae7279dcaa959cfa773419f0a88193064867904fc0d20098de904ac0d200f868604180262bf80ae6fb93f26e39bd62a7af7e6f7991aadf920a45a915a6fc8eceb7d96c2400b02e6a9812a0f29f5e297411f00980d237a803d041c02602b803e034811676a9dea6fb80970afa7aa37a9dc500fc02602b80961b880d25bf809600980d248e80ae6fa949600f832a1bf91b600980ae7698ef203482ea9fe95560af9dc2063a7ce2c88b41025c36a009832a00f811e06b810607f8afe29e80ae0348ef20758b3648388e648491f6077820e437a6de446920a45a91564bd92f259e8abe58d813e5a485ae3afaefa4268b1e5078e4a39a8e520258c1228382a20cf860a067a56634390ae57a8b561c88f09083ca7a02ba02e392909a23141ff04181ae00f8ef200982ea0da81d302b960abc39635041c11e034a99e2bf803e29e80ae03480263bc811e06b81d20ba81d62cd921247d920e4378a9a2758bc6077a6de07f836a4be959a5a4856a30886a2b8b8b1e57a941e3928f6a7f8857a9198eb204141ff00980d202b836a56696929cdae2d077c0ae00981ae0da9609075c98e07f86d607082c608341d30da81ae047803e00980d202b960a0afa9e2a67959906bc11e5bf80d1065c976257a3c276d418702b9bdebc39ca1047c03e29e8ef200980d22bf80ae047af3a2cd9212061819606b82ea2a486fe2c7ae4a0da8abd06bc03e0478afe29e80ae009af3a2cd920e30fa72270c419702b802607741870748afe00f8a7a02b8026047af3a2cd920e30f8ef203481969c882ea2a4836a06192fa06b4197482916a5829bd606583ea98787526fcadae146a59e0879bdd065d216499920a45a8ef26a9819616182126fc41d32bf803e29e80ae009811ebce8b3648491f6074836a20b41d30478d5e061411f00f8ef2034821a047812610080d200f821a047812600986fe29e8ef22bf80ae27981d22cd920a483921646e916a30f92669c893f26e3888a6f5915a6fcadf63d8a8ba0c89aa60a88a469d387960508b2201e9bde1f78d5aba68de5074c02603480ae24f9ddabb98982081888224c8a125208a4a04a411f034923a29e8ef20098afe02b8c92047827a0ba89d62a4831a3ff9fdeb7581d22cd921247d81d646d41d3074898268c9c9909ec0ae009811e3bc8c922bf8272280a696074ae3e941427302b920e4848c3e47da722ba9421b034802600f86fe3bc8afe02b821aa2aa8ba2928a920a882ea09caee69f39bd69ea9bd909ce8322849dda9f39aa629d879e6fc421b034a83200f8ef209c82a208682ea2a482c609e875ab18851109eca92a0c8342b2e421b0098afe02b821a9a59bd6a78998109cc0d23bc827296382e909cc0ae009811e3bc8c92a0c8afe0868a029a581d26f582be8a4421b3bc802602b920a483921645a8c3e499a7226469bd60659aa66fc857a084c76e114420f25781fe083967e086a5b9083c93e263895e07f878259f8042084a5b907fc98e1ec41df0da9675075d42a9da9389074c93e776aee6081888224ca65a50141872bf803e29e80ae009af3a2cd920a45a91ba0da81865a296962c18819047ee427579da500fc02602b803e1d2803e04781de07580d2b2c8a9e009836a70cae12074875e39341d302b959a58d968a0ca8682074857a43583ca8e18f4e3fd9691077c0ae009af3a07580d23b38a9e0da9c3258d85ae3019fde0268ff6a2d9fba9308a5e24689c5075c0d2b2c8a9e06bc75a393411f00f802605b81d606b40c73b5ac422a78322301a99e393811e30587526ab883a9dd80c5075c0d23b5ac422a7802602b836a0c88c06a678e4e0478c1656687526ab87f620e8162031944e10841af00980d2b108a9e3938752061cafe02b836a1a0968a5a5896e206416f02b836a70c85b65a5413f5a5915a58d404701cabfa04f80b229f403f00980ae026803eb7d8f6205b9e026c6804672c9bee1c8802602b949e034923a0ca8afe5bf91b676a894277aa6960af920a483a7aa45591ba2398c3e771a6c60cfa74e2ad818e1e589063cc9ddd011c0d2b7d802602b9b1a527949a2bf875aa18835207a85126fb8d4607582060119dea7778a660af895e2cd920a48391ba30fab92244aa42a7aa74e21e87de1f9878505bc09a00f8f6227b80d104ad23a2ff80c20d183324de867aab795721f28271048ef7e3b38a9e5bf8f3e2f68a3d00fc0260348afe02b803e) (ReplayFast.packedGroup 6 0x88891e2498bce29783a6298812a1ee803a164914d04acb6232081fa12184eaa1984e6b5940f703e802604a8aae1d3aa6a173aa3e0e885ae050835a62380f619d872290987faabb824a343806e848414355d96e204fce66243412b1d3802627a809a0d2812a2b483320d485ce110803a3a8813e3839bc104fc2be39d813e73f96ca721413fbc39b76abf9d7e1c8a4b104ac746a858386a9a8216037aef6393811a0e98a4e11e84963fc41071d0823aa1a8ee6986aa1aa9aa99e1cc8aea11885da2d88bce320811a15640db01d8421026c0fa35780da2ae8026005adb602680f903dea6a1738b960e8409b1d3ad4e0368026a8f80da0098ae203683721d3aa6a0098aae1a283a217385ae909858e02696e5036c0dab6d80f9036c0da35780f9026c09a1a8961d036c0da4e5802604180474e38e4e2a4804600e40db00980da74081065119c863938a622a4803a1649b99036c0260369ef275f8f4e54880f613baa164f89c2a2988a9271690c600e40f70ca8f4e6dd90d671640db1a28ebe0368746009801603d834aa858ad23838d9205e40f751b9bc203d8e4d036c0da047c026041c74e00540db1a28ebe00980da0d28352043803a22480966de83ca04140db598946e6bf8e4e15d83ca2a680da751410f2b48441041f0228e840fb0098015034ce662438dfeb9f97cd032ca863af835a5b996622c598cd026d66258796de45196e1025dd826de8722740407b10e9891011d92ebc3994d00fc02e2764027032807a00f802602b9d3a0119d2236084e21c7404700f802601e80ae74e89ea6eb804674c80d202680ca2bf836a29e945202596567468512adf875a4849c7a47daea24269d363928ffa9c48ac1026c0ca011803e009809a031afe602b9d327499c7abc39bad032c03e00980ae74b871e00f802602b9452034923a46d8afe011803e00980ae74c8a7a2cc8b364838c3e749a7226eb40c7009807a02b803e74e40470da809a034807a00f802602b965674e8ff63d8804604840975bf965501ec36a00f802602b8fb6034965601e923a51491b501ec07a00f80260348afe02b94522089d327499baebc382be71ea7cea0c8b325bf9d2eb19809501ec0d22a7809a00f80262bf80ae51488227499bae04582bec1e9c7a2b48ade2ba833219e82deab780c6043807a746a7aa74740c73b083322b98a665149d220319d1aab19d1e07cad566ba920aa8981ee45a870603e8fc5031e7aaadf9d1e48298b646e916a1499d2d025daea74c9d1a7389d21011ca9e2eaa73900fc36a034803e02580460318ef203281062a680262bf80ae582967a04796362af91423afaa5616b96925a58b1e27a8ffa01386f6345afae39284baa6ca13222ca4d1047c09600980ae034803e01180c63bc80ca041967a58292fa2758a7a2a68afe2f1811e5a487b6bf9860e5a5967e251ad5632d921215a91f6b8c8a0e5668e4ab4d411f02b8096009960a03289d60318a7a01180d22bfa6de4ad921aa67ad56566967ebac87f23369695041ca9a0f389aa2c687ae80b871223b87be2bc81c9032c0c60258026032836a0749309032c0c6025803e00980ca1bfafe60da832a2bf8b2a02b930a582969659e89ce0afa7225558f569f391d22279089032c0c6011809600f802622689aa05280cabf98d120da89ce0ca8afe2ca80ae58296969c895563d591d206386ea42240cb226814a29e836a02b96921649609031c36a025802602b968e041930a03280d20318045041c09600980ae5a3810629992fa011803e582816e16493ea5a44107299803e0118c720348a9a025802602b8ed6a308f3a4769696392969244983d1011c36a04a8046025803e00980d22bf80ae4be960a58d8abe047aa564508ebe2a496965a489ea3fea5fe1bd8d16beb8e4a4a3a9b229698be24fa82a041412b0da80d204a8a92275813e1d6880eb17413f025802602b812a03492fa12f95ea2068a92275804600f832a2bf969632d8f563ae872a24f896a041a96a1bd967a220a922ae192c60708b1a34688f62e488e6632818e297a5aa0cf87fe16a82a2a98412b011809600f80260da811f29e832a02b960a206930a555a7fa16482be063967a5a4a7ce2c88d122658105011c096009811e011836a032c0ae582968e58daa5643c9695011c36a02b80d200980ca047809600f968e9758ed62a489d6301a5ae39382c60b280461d6886a1f38d85047c09600f8026047816e0da80ae250960a5a3881a4c285920af96929ea918659e411f0da802602b8942025803e034960a5a3930a1648ed65a4900e301a5aea358045041ef42bd240cbb10949d025c03e0348686037a8fe03496fe047803e1a1809629e80262bf80ae032adf615c8106729893a767814a7749be26c385ae19d8b361c8920a44a915646e86361b6851ea364107034868629e80262bf80ae0618106b55920a483827246e91ae30f81269c89bd60508ba5041c0ae727af0e6f640cb025802602b80ca6f89df2041aa56a0c9ca5032c0d2)) (q (ReplayFast.packedGroup 6 0x1dca615001c5fe178808e4c893ba0e181c210f80060398ca254f8ba207c8f7a3388dde376a4de92f81923e38fa2021817292d81c601aa9da08981da09890be816a1a641a8306af940e72e89246493a65298d815ea4ea1a6ab0a059001c08e4c883860708ca24ee843e54f93062e8816e17885fe07c889a1bf8f7a2c8913e491924e994a636057a5660e6a93a869800692da05a3ee80b212880e6234a4be05d84f613ca4d63778aee92ca39a32e8fda3e38f661358c0203183ba08e41cb07481c9077e43636fa42d072e0d217aa0e5064c5e217fa4c5023c192023801d065c39607f40f738fad91023c2c20e083a605f816e3e98f960d78f9e18182fe0e5ad927f78b6e3b781ca023821e29781de03698ea2b083ca478882a07b80f606541df05f8fa63e786060bfad922db9fde3b781ca08783960a581de0b7807212c821247881e24a680f9084ee0a084421f07786062a68a920c3ae0a12c8213121939619680de160821d023c17e3e78fa60bf86060a581de02382d643282ce2a28072b8284b21218212037840659143d30a685cd07bc1ee93f43cf926a3220dbc5f293e42c3009801e0db8f9e0b08015064c16e06486fd0f2c19203143c311782390b1c2c6010417f009817d034c0ae66340972e793a101ec0d201e8dda02542872da88860a141d73fe801d06aea5201081aa02488ed05eca9e075922ea2140c70318355052c17a05243bb21381490ecd4b2052402b00a8149076c1da05243abb7a81490adc2b605243a713781490e8c4da0524387133814906fc1be052438313481490dfc4c6052437712b81490dcc4ea052436f34881490d9c3aa05241a7069814906cc1b2052435f34a814906ec1ba052435b009835705b86410d0c026abf41c3070a2ca8b485ea8b3433f432ab4d0cdccc208e417b05eaf4d0c9c17aab2431705e87150b0c17a0b042f705e83750bbc17aa3f41ab05e81a903cc17a03c42e705e8cf90b8c17aa9f42d305ea8050aec17a31142b705ead010abc17aa25428f05eacb90a1c17aa13417705e817507ac17a07a427f05ea94909ec17a4de427305e89f908fc17a62f423b05e8b81010c17a010408f0b382d602398e9088c4ca0bf421f660998a4779985086c66e1a89cb1085c69619b86921a797b5007c01e1bf42130b385be01c8486042c10a1069995083ef3abe4968507fc1f27d39fc217c9fa507cc1f252d9f5107cc5e217f9fb507be34a17fa549077e2f691785fe92341d72a78f39074c1d284f85f284841d317885fe84b41cb1cdafc60b541c3070a40a178a3f9070c5fe17ca3f106bc1ae070a4a217da509070c1ae18085e693341af8a6a24217aa259067e3068d185ea8c84197067819606b894e2589e7506bc79a067ecde067895e25996b1067ecde5ab898e79641977a8841e25e9e5d064cd16052401f0078701061ccba2b2417f02b816e6f9417b05b8026274416f0078149056c88632b88e9052c70200986f6b76801501ec07a025413f10d85b1036c75a03640f703d810e2528761043c0ae76f40f702b8195036cee603dad3e2a4890abf980da15a8315036cf62be880da2c78daa11787d503dc0f63fd8a92242afe662c8046275ac5e04387fe114875a030a5d9043c9d62a4ac5e03688023b980ba0c841076f986a266340f73d8a75d037c0ae63c40db3ba8b6e2a489d60368a0eb6486ce19740db2a489d61b38eea19780d79938319034c0d2919a476370a479034c0d23758dca92040d3056a469025e5323748dde953407b3738de294f40472c7ad1500ccbbe980401f009801e3978015007c6f2009801601e8032007807a1d3aa6a51f85ce0099c5e7409d827bc8b96a8a8095007c07a00780331d0a86aa9aa8325b3abc9007c9ea00790063b38d35007c07aa8a803201e801e1d38aaa009804650481e9011c1ea1e480de548936651b94468158676034401f00c89ea01e874ec088046009ab02ab480da00780d601d8431036d3965c5994e64b813e65b40d715994862fc8ff1007c07a108add214eaad200781b2b6884e9011c74e01e803250180de009aad246a8c9201193965c5992e65bad460344047036843100cedb627a807a00c8742b0d947abe88c02035403301eaa2a01e8046a2e812603d84da06999fa00c82b5011c74e01e89ea9fc8732a9a835208180de07d817e4e5802601140f701e96fe27a812693daece03d877a3f8849697c8bda12040f73fcaaaa08fa5f1032cb1a41b409b026836e5a882ee5b7407b1bc8079026c50217b9e3a25c9e7501ec09a03d802601e409b03e80ca026ae923428105032c0fac1080ca40280f9032c17a03d814a04380267409ef26248676032410f407816e1deaa1a0438351052c0f6052416f03d816e05ed00603e416f052803a0099d02bc39ef1052c02671741430b884c104acc52bdc411f040832103dc02603d811e51f801503dc0fa00980f602687423b9a61a27a8ff2ba4aa6aa1a8106496a7b6987823a0d48732176a62a0e58aae2b98cf2) (ReplayFast.packedGroup 6 0x7f8ca233a9246493a65298d815e027a17e03789c623882920c940df05f819e02b820d027c39a037405305f89ca02683cd00ac4122d8a56a2d6817e014802a037839a42f99ee529809e070838607287aa02b958a016409f52993ba122809e0dc40df93a85f2925409f0e690ae430a652495815e44f88aa0278262091409f86c85f2867402b089841205f8b6295a93ba2d7a31e8ca802a07083720ec8ca202babc285f8262097819e9af820a0c2402b05f93ba0e181ca02ba32a089841200a81260b58bd627984c21ea84ee67b873900ae32a11e802a130853e150a17e08ba32d014c226104817e4ee81e219f800602b82f2049906e178847a80695728d4a33e014840e13b859643f90f6419a652038800a027ac06860853e07040d3004902e32487b6086401305f8bbe2ed8b6208da56a4ee8bba2d78b5a3848c5a0ae8c6205b81d2004802e102a3b6093803e0e480d20078ffa037837a06a424f0a486fe3fe8141004c16e004825a1bf8fa2093906e52e827a0a0424f0cf8281004c17e05b81d2096826a4088fa2004906e4d4401305f8b6295a81ca4ee8b5a55c94ba102abfa0eaa3b60e480de090824e004426b3fe86fd096d9eaab78a9263a86fd08dcbb62ef8b6208d4253285816e40b42470dba49908dc17e1749305078c5fe17a81e1087c21e18085e690e421f88c85ea88740c7031a12e179a13d031c60217da12101ec07a0314183060a5ed086c17e02b82ea016af0e029412b2a7812907ec0ae21b862107dc8de01341e702b81a9074c1d21a4869a19a9955074c21a6658676651406308594c601840df03795b106ac026663418b6768f3d013c9ea01340b302c8041037c0263ed8015024c4f210a80dd003c9e2275800e02482dea2483a22b58ac602388f605b89d6a24884297381a903fc4fa057823602781e5003c3a200380762948a4667688560df80fe074acea07c40ff2b78ad627880fe099818a01041f305b9351003c16e07483a2201837e00381f20df808e05f81d2b3c8a4629488622ef89de2758ea63138c7eb0c83be00681f6085acf208741f727889de17683ae42e8556afb41f3023816e05f89de27886fe1768f7a07c81f607e8ca20f1421f2759f36084c0ae2f741fb7c59f2217d9f1d07ddf3e7f585f67ec41f37f39f3a17d9fa907bc1324d441ab2b78ada2b58ac64d489ae48e834607d81a900ec03a02b9811074c08a6ab41cb07281d283541e3001a2f9076c64a3bb41932cba15901fc06e01f831105dd23abe282e1044c11207a414f2d78285050c16ec1e410b10b83f5039c41228d40cb884a40290240c32fb833502fc69a19d80a70099ca9021c0265a1406b31e8141018c5be042405b0099df9001c0068c59306023a30e2e6805a07283864ee81c20188dba3778dc6376819e8c4a30a021a30201aa00a01480a643f90f6991a652057a17a098814e247889a18740a78028dc68c4a31a32884561dc8252141859685e84f60a9a2fd01ac0860768852a1589c627280ca247af8aab7406301681ca0e181c24ee953e4c180068c5808e8c38b9a018a30a01a84121098692115a2ae8028bfa09a816206784ee029825a16840a732890f643ea65247e815e33986ca85e406b0e181c24eea316023a30e2e6806a8ab80a613f84fa8c4a17a35084d6125819e11c86168028772096830616990fe43e914a47e8cb21b140a7029925644186f901ac08e8c38ca213c80a649192569aba65244184a2166800a19a83d9018c08e8c38ca22e6845a3be80628c4806a8ab84f204f8be20e2406b303808e8c3806a08980be34ea17902fc25e12184d501acc0e023a30e01a8c3a20180a6491a652057a17a13580be05d8496030848607e8c161948349029c08e8c3816e9688f7a1bf406b328923248da65247e815e339a17a226b049018c45a3288b9a13f824648c923645ba65247e91060578ce6167a17a2268226c12405b023818e0dc8006023a30e8c593ba01a805a8c480628c280a60649256441824a0394193327a3162e69306339839e22688b28c0b08a06740e716985a21048426145a2aebbaa179029c7724ee4063091916e4418772116abe9016c06a4ee80068c5808e8c38b9a05b805a8c2845a3be82fe018819e38080ae664848611f933a1af854285e8fd66c5850e8bf406322c824e01880ae169406343f90fa23f91fa018405b0bf8bee330806a4ee8006023a30e37e805a06788b202b818e05b9dc223c8bba08ea076031405b37e805901ad3ba001808e8c38dba3778dc6376a31a067a3128c2805b0168426115a2ae0b6a009016ccc2153a17a016816e01a854a150a2fe8ab876a0298626af883d901accc2153a17a016a68e8bf876a0099b11016c4ee143a68e8bf400717f85e202393222e88006072805a36e806a8fe93ba10f8dde3718ddaaeda4de92fa4d606490b2330854e43ea1a602b85d613b850e9a3a4b101ac08e1228371016c006072808e4c885e217fa43a0928ba210f805a01a400705b80061bf406b)))) (q (q (q (ReplayFast.packedGroup 6 0x3dad922dd8e423ec8ad22c794ba06d80461308371011c7529f2866214f837100fc0260d3403b0b282c500dc00e05f8606008cbb6003803a99d8e3a3ea8f9217480222f683c2b83402300e84622eda676023800e3ea8e3a1748ea60e585da00880363e4806a528837200f80462a2af1e282a9ee3daa7020f58e1e07693c1011cc8e3248bee5a088ce02881c500fc08e00e8bb699d8faa38e85d21188ea60e585da963803601a83723e494a2008802e00f8a0a2a280460248139011ce3a174846211e86460d2403f234a7daad68846193847900ec00e329817d006c126a9240070268006178819d004e02e013400f00e800e38ea66d003c16e1bf804600e803e0f4801a003816e00485ce174802e2db80d240a8c86320812e67e875ea8c404700e803e006816e0049fde1748b6e03080d2320403f05b806200f8046a679351011c03e003804a05b80623e38fa23e7803a0228b76172804601fc1720274047032807e0118041032c3f211e81024d44047011935101fc0ca4d4807e530ade60dc40cb0b780420739351022c03e003804a05b80623e38fa23e7803a0068012b6485da4d48a0e00d80220a687d20c6932e02280de0328239037cc4a2fb845240a40cb0568cca071837100fc0623e8803a006816e03282964d480de00f8311037c16e00e801a3e880ca0a580c34d480c20c640cb1768b6e0ed80c24d4831a9728072212af9d030ca9a4d440a30308aed018c06203480a1030cb6a2fd893622540a3006816e004902a9a28451018cf8e006800e05b8012012808a0348061027c1820dc409300d829a01a94d20dc406305b8f8e3e88f9e00e801a003801240aa8621d68bee1178112320806209f408b384902a5d2885aa184063b608b7617282b60dc8276b869401015c29295f811e052403b00e80d2007403b007817e0038f9a07f9306006801200e8056a67adc2320830e2fe8479015c012003801a0078f9a0188f9e0dc803a05f93060158c822fe847aa15825e05d4057007817e0038f9a07f80623e7837205b801a40a930667a82d601598ea2118fd2a9a403b05f93063218c920158039018c0fa0078f9a0038f8e3e8801a05b80123fe80623b98fd208f8376027406381d80c205f81fe4c18ff2018ad9e2048cca0158aee0a4a99e3dc406381d817e07f930608e8bf62fe8062305847a3248a9aa7b406305f93062f59295015ca9a2a282d5012c19605f403b05f8b6ea7bad9207f401b0078ff603e400f676800e701808a0c4800e7018022012801a00e8656176403b07c83a267694fd006cf22003a6aa701808a4238f1e3ca81f2006804a0e8837e676816e05f828209b8202081abee00e82160188396b5a8832170403b05f803a084a22287d80927fb403b0be80ca00e400f03e816e06f800d00cc0ae021400f0158fd63f38dfa27a846e01283a2023816e40b80323e8800e028866221183d223c8921028c0120158bee37e80320038fce3a64057075816e012801e3fd89ea015a5d23e6846e0048d760e5801e7f785d22db8c822118a1608640573fcafa2c11404b05b86fe012808a701808e0df99da3e68fa23e380563caa8f231f82ae0c89aae95f81860b5409f02b817e01680a6009899e6c487222e54057012808a701846e10483a20df99da05b80d2015974a197405702b805a02b808e05f802626789b619d85ae928a426814a1228fca38a0908ca205580dd012c0ae05f808e0078f9a06b837e5338ca20e8809e055804a676816e03e8ff6a1a805a02980be16ba426929a05203f824286784b6236842a037404b0e8808e0df99da05f809e06b94ce0558ca212990e643a90ee994a646419907a49580560289fee898a222012824299e81a2893889a22c850a89440a305f808e06b837e5338ca20e8809e05599da08780a217aa67a7faa23e11582429aa846e02b934eaeb40a314b804a09081a222688b222e8902142a27d015c17e0e8809e02381ae676922201581c20878602179a05a92d845609083029aa80e211b80a28e641c305f83a2027805602381ae0df94ce328815667681c214ba45a93a8242068889a22c850a24041c305599da05f85f6909a496814a6aa090841211b88da02b80df13cabad031c21e1aa409f0318d9d004c16e00480de02741bf3fd86fd037c0fa1d6a706007409f004809e037831203e8d7611c8d5d037c09e02b80122ee8bb605f80fa009805a1d689ea605afa20ac8dfa0949de1027c0122d8809e03e40d33fe80f902ec0ae016409fb64a86900ac17e0d597ce1dd99e20ba401305b801205f8bb62ef8b6208da56a4ee8bb22d6802a3ca8f1e31a8c6602780ba07981fe4ee84169dea3b502ec17e4ee809e07fa32a9dea3b6079839202e833e305835a2008dc6377a32eb95a2b9027c1fe07880069de85e202b82568b0402b004817e2ef8bb62d8823695a93ba2ee8bb22e18c0e40a902e27a8f7a3e880d21048c6e00a809e00180be0d0409f05f809e529a329027c17e014af460e181c206f889a) (ReplayFast.packedGroup 6 0x83be2d6a6aa023816e676802a003a41e908a3ee002a412376805e01c808a02b8086099a19208c81528da907a03b910213b85a1022c02a003824a8fb4073003802a8fba41e023a422376816e0638e2623c868d000c18e02399da033802a003817e104846a00e80729079f8a7e4a4228fb80028da400b00a800e023a42222688b222ea416aeca411000cb8a3768be2092877216990fe43e88fe433904630b8c3219d8f023bda786000800a02a87e206891ea22c88ba2074073063803a11a841202399da003809a01ca47e8e1a4862f88ca20228b8a0278ce6493809223f8c3220186de0cea23501ccdba11a800e026a386676a47e2f8841205b808e92180725b68dd6866a472099891e07b89c5026c18e00e8412676800e05b808e02684f202887720298dda378a542092859643d8b46870826602140a713c808e055800e9548ca20a240a302684f20238156063803a10499da003817e028a5522f880ba1288b3e02940bb439a65243390f60f7866a16640a72f880ae166887e43f867623f813d028c09a13c818e00e846a10499da003817e022973243990ee99490ce49590f6166866a0f78b3a0279195026c08e063803a11a8412676800e8f6a3de3768b8a328808a0278ce6495910602640930038091027cca222688b2997abb2201a53a8f5810a91c4093493925623f9106024809b0928772169409391f919a04fa385022d9da003817e104836611a808a918a5268f28b8a5cc84f2439a65223f90f604f869a166408b05b8ca2334815600a800e05f849a2e7805e22e84ee339924e494a64641e87aa2f081a2279880608980ae0af801e0228f920da824a08a80fa0d5831e88da19a0c58d82290408b003817e2d480ba39b919a13ca3e500ec02a003a45e903808e0dca50e01d99da9418dda00e83be9aa8b5a93b849a13c84ee058a3b900ee50e2e28dda328841211aa3ba2f8810a14d8806226a65eb3d402b03e802a14a83521528cf100ac00e0078f62b838fe23b685d23b8814602280060df808e05b817e00d82fe32980e638580723ea82a2196807e00a847e4ff83ee00e408b007816e003817e03e8f6228a808a024a8b20124093024800e03e8a2a022837e05f8db22f58ca5024c01e00380fa28a808a0df817e0bd82d6329408b0df84ba022407301ca5569548dc691f408b003822205f408312e860501cd9329218dbe376a489005c0ae0168026041400700580062a780d5001c072001801600389ea0078baa04840730018a9e01c81420a382920a74073045800796b80160078fa630180163e48faa3a480061c28a9e00380726ab82de2f98292be282722bb814e332b04a0dc407b8598dda856406394a8dda9494053009810d006cad268f4017001800e52a817ebf18b523b2ace6177a56a0bf40073018016bb3801e0058eca3b5a56a003812a05f812604c811a006a8ce2d48c6a11d82e601489ca001401b3b38a560038f1a3a48faa09c8fa60b7829232e814e38589ca01e4017007800e38b8a9e3cd86dea35812aae28faa09c8fa63e494ba005aade03a829296b8126006a6ea22189c623a40172a7800e3cd8f923e9812a09c8faa38b86deae2a5ae046818a6ab82de0dc82923328aed004e79e493400f00780ae004837e05b8f9e3e38fa23e6800e05f80fa0098ff63fe899e77e8356005935201182aa1a9806202280820299fde16b93ba9278dda9284083020a861022ddfa80f8a8a7688c1e8954083a0c8cf1018c2d60208e6eb73401703e8ffa3fd802602b801205b8f8e005821a1d68632a1840173fe835605b899e004837e3e78f8e3e88f9a003817e2758a0e0b280da01f9fde34380620298db218e808616b8586077a431004c16e3e88f9a05f801606380ae02280fa0098ff63fe899e77e83560ca95560ba906e2838a920b280da7f78d0e029863a16b806202181f60048586be4a429018c06207a408b02b8016063816e4d481b206e81ea03e870605b80463fd875a01680a605f80260aa899e043832aa728b1244e401702b808a3e7837205b8fa23e6800e05f801603e8ff63fe80262679dfa0d5809203682ea39badcebb7a869024c32a0e3817e26d8676bc385ae3af9de2182906e448911a42992869ac9da25bf87ae021810e2c4b085005c16e0059d4a26740170228f9e0dc838e05b8fa23e6817e02483620058ff677e86a61849de2aad81f207a817e1a987061d689b616b8c96a72409305b8045022c16e05f808a02480d20a8817e0af8f9a28382e9024cf9a024800e05f900e0d682a205e80c6376855217d860292740930a88f9e3e6800e05f8092026817a06b409b3e68f9e05f809a180833a858409b0248f9a0a88a0e05b817e02680ae0168e6e0099de1026cf9e3e6a509024c16e05f808b02b82aa011406305b8ff63fe806101ae57e0d140630bb902a1d68219011c0266054037003817e00d8046993816e012404f0238371012c0ae03e8026016a86a26789b602f96d5011c01e00d808e003817e0bf9fde)) (q (ReplayFast.packedGroup 4 0x23800201b8f7a3ea94a201f81c622688d233aa55e004400b0e88003000802a003817e7c99f2a840a1420028076676a11e856845a023a16601e801a83f846ab5281922d49395006cb8a328845a13c8be202e83e214dac06127925645b88760cb8ce204f8b0e366401701b816602c4003000818e002c02a013400305b86fe002800e01d808e000ad4a0ef8b8600580320148ca205b803a02b81562d68f7a0068cea491a65212884ee058824a8e1803ea1d80f9014c24a921403305b803100ec0ae0668085005c00a01d80020ef8b869aaad4a063808e676800e089801600e886622b806209988ba0cea29e0b4806900ec0ae055808e05b800e00e806201781a241d907e99192561e880529548c2606a4053003817e3288dda99ea55900ec156023800e921a462328805e068801e41f8f7a4b8401702b80029aa818e023816e676800e01c835a26c80162198051005c00e06399da05b808e000a6aa02b80720998226002801694a803a86e407338988f222b9dc100ec15e13eabf1005c22602b800a01d80020ef8b862d6a6aa063808e05b800e017807222e88ae099833a8a7806a001801600e407305581a241f907a495910216884ee13c81621f1a3dd002c076) (ReplayFast.packedGroup 3 0x5b80020048006003817e0d180160a58049006c002004806e09781a6be280f1004c00a000800e05f86063298462534800e05f800a3298606023800200a801a9039fca8cda45e9438ca298a801e00b8f9200484121118136008a505006c08e002800e05f801a8d585fa8a7401b05b801a1bf800a003a1ea000a2f67d5802a8b5817e1818ca6118808e01b8f7a3ea8f92528807e071889a23888d28a2a3420198b9e0259246493a652991815e1e8a186201880aa17a34e008c006008401b003800a05f860600a85fa88da21a7d0843e328801e3e480132e8800e05f800a3298606))) (q (ReplayFast.packedGroup 2 0x2c0060a8800e05f80fa28a8082329400705f816e00380fa28a80ae001805a02fa2667f78049001c16e02b800e03e8a2a0099caa05f8006011801e19c88266a1400305b801a4d48002002816605a400b05b8002004830e002800600d801a01ba5620058332015804202d84220794017) (ReplayFast.packedGroup 1 0x200182a20c4800e0028a2a03e400b00283a2001816e003801219f833a8504013001816e003801ebfd81f9))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z657:=zu 12 1 [14,8,44] (by decide)
  have Z659:=zu 12 1 [14,4,44] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2600:=zl 50 0 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3068:=zu 59 0 [57,43,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  intro h14 h16 h22 h64 h75 h78 h79 h81 h88 h90 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u15 := (R u79 (m.sepC 14 (by decide)) 79)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u109 (R u107 (R u79 (zu 46 1 [44,42,14] (by decide)) 79) 107) 109)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34507 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 1 [62,59,55] (by decide)),(zp false [3,17,18] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z984 u81 81),(R (zp true [25,41] [32] 0 0 (by decide)) u90 90),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R Z984 u81 81)⟩,⟨Z1833,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z175,(zb 23 4 (by decide)),(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z175⟩,⟨Z1153,(zp true [41,62] [16] 0 0 (by decide)),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z1153⟩,⟨Z1999,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1999,Z1999⟩,⟨Z2770,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z2770,Z2770⟩⟩,⟨⟨(R u79 Z334 79),(zb 44 4 (by decide)),(zp false [9,18,53] [] 0 0 (by decide)),(R u79 Z334 79)⟩,⟨Z1323,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z1323,Z1323⟩,⟨Z2201,(R (R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u90 90) u112 112),Z2201,Z2201⟩,⟨Z2874,(zp true [31,55,59] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨Z579,(zp true [7,37] [32] 0 1 (by decide)),(zp false [17,24,33] [] 0 0 (by decide)),Z579⟩,⟨(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94)⟩,⟨bk45.2.1.2.2.1,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3072,(zp true [59,61,62] [] 0 0 (by decide)),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 0 2 (by decide)),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨Z1001,(R (zp true [26,47] [32] 0 0 (by decide)) u112 112),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z1001⟩,⟨Z1876,(zp true [11,37,38] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2659,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),Z2659,Z2659⟩⟩,⟨⟨Z191,(zb 27 0 (by decide)),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z191⟩,⟨Z1187,(zp true [59,61] [32] 0 1 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z1187⟩,⟨Z2050,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z2050,Z2050⟩,⟨Z2786,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),Z2786,Z2786⟩⟩,⟨⟨Z365,(zb 51 5 (by decide)),(zp false [9,24,53] [] 0 0 (by decide)),Z365⟩,⟨Z1385,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z1385,Z1385⟩,⟨(R u43 Z2225 43),(R (R (zp true [21,28,61] [] 0 0 (by decide)) u22 22) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk113.2.2.2.2.2.2,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u79 Z764 79),(zp true [11,31] [16] 0 0 (by decide)),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R u79 Z764 79)⟩,⟨Z1605,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1605,Z1605⟩,⟨bk49.1.1.1.1.2.1,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨(R Z3104 u92 92),(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 6 4 (by decide)),(zp false [3,39,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [31,35] [32] 0 1 (by decide)),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),(R (R Z1040 u88 88) u92 92)⟩,⟨bk109.1.1.2.1.1,(zp true [11,41,61] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2675,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),Z2675,Z2675⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 31 5 (by decide)),(zp false [6,17,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1210,(zp true [7,11,61] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z2066,(zp true [19,31,35] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2821,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),Z2821,Z2821⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 59 0 (by decide)),(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),(R (R Z405 u80 80) u88 88)⟩,⟨Z1420,(zp true [7,31,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2973,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z2973,Z2973⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [19,26] [32] 0 1 (by decide)),(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1678,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1678,Z1678⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp true [22,59,62] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(zp false [20,54] [40] 1 0 (by decide)),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 17 5 (by decide)),(zp false [5,9,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1965,(R (zp true [19,21,35] [] 0 0 (by decide)) u22 22),Z1965,Z1965⟩,⟨bk113.2.2.1.2.2.1,(zp true [26,35,55] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 38 2 (by decide)),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),(R Z294 u78 78)⟩,⟨Z1278,(R (zp true [7,21,37] [] 0 0 (by decide)) u22 22),Z1278,Z1278⟩,⟨(R Z2099 u112 112),(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2843,(zp true [31,37,55] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z483,(m.conC 6 (by decide)),(zp false [17,18,57] [] 0 0 (by decide)),Z483⟩,⟨Z1437,(zp true [7,38,55] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨(R u45 Z2312 45),(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk43.2.2.2.2.2.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (zp true [21,62] [32] 0 1 (by decide)) u22 22),(zp false [18,30,57] [] 0 0 (by decide)),(R (R Z934 u81 81) u90 90)⟩,⟨Z1775,(zp true [11,26,38] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.1,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u93 93) u112 112),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨(R Z3235 u64 64),(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zu 63 1 [61,59,31] (by decide)),(zp false [3,17,39] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z989,(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z989⟩,⟨Z1853,(zp true [11,31,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2633,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z2633,Z2633⟩⟩,⟨⟨Z179,(zb 24 2 (by decide)),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z179⟩,⟨Z1157,(R (zp true [47,55] [32] 0 0 (by decide)) u112 112),(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u92 92),Z1157⟩,⟨Z2021,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z2021,Z2021⟩,⟨Z2774,(zp true [26,55,62] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z341 79),(zb 47 2 (by decide)),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u79 Z341 79)⟩,⟨(R Z1333 u30 30),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2205,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u22 22) u90 90),Z2205,Z2205⟩,⟨Z2883,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z2883,Z2883⟩⟩,⟨⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R (zp true [7,47] [32] 0 0 (by decide)) u112 112),(zp false [17,24,54] [] 0 0 (by decide)),(R (R (R Z612 u75 75) u80 80) u92 92)⟩,⟨Z1576,(zp true [11,19,41] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3077 u64 64),(zp false [3,39] [46] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 4 (by decide)),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.1⟩,⟨Z1005,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z1005⟩,⟨Z1882,(zp true [11,37,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2663,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z2663,Z2663⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 27 5 (by decide)),(zp false [5,39,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1191,(zp true [7,11,22] [] 0 0 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z1191⟩,⟨Z2054,(zp true [19,26,55] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2795,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z370 16),(zb 53 4 (by decide)),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u16 Z370 16)⟩,⟨Z1404,(zp true [7,26,62] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [21,35,61] [] 0 0 (by decide)) u22 22),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2950,(zp true [35,61,62] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111),(zp true [11,37] [32] 0 1 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),(R (R (R u79 (R Z775 u75 75) 79) u80 80) u111 111)⟩,⟨(R u79 Z1615 79),(R (zp true [11,21,62] [] 0 0 (by decide)) u22 22),(R u79 Z1615 79),(R u79 Z1615 79)⟩,⟨bk49.1.1.2.2.2.2,(zp true [22,38,59] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨bk45.2.2.2.2.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 11 2 (by decide)),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.1⟩,⟨Z1057,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z1057⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2679,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z2679,Z2679⟩⟩,⟨⟨(R u14 Z256 14),(zb 33 4 (by decide)),(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),(R u14 Z256 14)⟩,⟨Z1221,(zp true [7,19,26] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2076,(zp true [19,31,55] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2828,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z2828,Z2828⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 59 3 (by decide)),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.2.2.2⟩,⟨Z1424,(zp true [7,31,61] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk107.2.1.2.1.1,(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2984,(zp true [38,41,55] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R Z904 u22 22),(zp true [19,55] [32] 0 1 (by decide)),(zp false [18,24,39] [] 0 0 (by decide)),(R Z904 u22 22)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨(R u94 Z3191 94),(R (zp false [20,63] [46] 0 0 (by decide)) u64 64),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩,⟨⟨⟨Z150,(zb 18 3 (by decide)),(zp false [5,17,24] [] 0 0 (by decide)),Z150⟩,⟨(R u94 Z1130 94),(zp true [37,62] [32] 0 1 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),(R u94 Z1130 94)⟩,⟨Z1976,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1976,Z1976⟩,⟨Z2734,(zp true [26,37,55] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z299 u78 78),(zb 41 0 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),(R Z299 u78 78)⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R (zp true [7,21,59] [] 0 0 (by decide)) u22 22),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u22 22) u90 90),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2850,(zp true [31,38,41] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R Z507 u78 78),(zb 62 4 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),(R Z507 u78 78)⟩,⟨Z1480,(zp true [7,41,59] [] 0 0 (by decide)),Z1480,Z1480⟩,⟨bk109.1.2.2.1.2,(zp true [22,26,41] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(zp true [41,55,61] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z954,(zp true [22,31] [32] 0 1 (by decide)),(zp false [18,39,54] [] 0 0 (by decide)),Z954⟩,⟨Z1781,(zp true [11,26,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp true [25,28,62] [] 0 0 (by decide)) u90 90) u93 93),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3244,(zp false [51,54] [40] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112),(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.1⟩,⟨Z993,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z993⟩,⟨Z1862,(zp true [11,31,61] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2646,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z2646,Z2646⟩⟩,⟨⟨Z183,(zb 25 4 (by decide)),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z183⟩,⟨Z1162,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z1162⟩,⟨Z2038,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z2038,Z2038⟩,⟨Z2778,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z2778,Z2778⟩⟩,⟨⟨Z349,(zb 48 0 (by decide)),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z349⟩,⟨Z1364,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z1364,Z1364⟩,⟨bk43.2.1.1.1.1,(R (zp true [21,26,62] [] 0 0 (by decide)) u22 22),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2891 u88 88),(zp true [35,38,55] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u92 92),(zp true [7,61] [32] 0 1 (by decide)),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R (R (R Z616 u75 75) u80 80) u92 92)⟩,⟨Z1583,(R (zp true [11,21,22] [] 0 0 (by decide)) u22 22),Z1583,Z1583⟩,⟨bk109.2.1.2.1.2,(zp true [22,35,38] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3089,(zp false [5,57] [40] 1 0 (by decide)),Z3089,Z3089⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 3 0 (by decide)),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.2⟩,⟨Z1009,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),Z1009⟩,⟨Z1887,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z1887,Z1887⟩,⟨Z2667,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112),Z2667,Z2667⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 28 4 (by decide)),(zp false [5,53,57] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨(R Z1195 u88 88),(zp true [7,11,31] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2058,(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),Z2058,Z2058⟩,⟨Z2806,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),Z2806,Z2806⟩⟩,⟨⟨Z383,(zb 55 0 (by decide)),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z383⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨Z2242,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u112 112),Z2242,Z2242⟩,⟨Z2958,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (zp true [11,47] [32] 0 0 (by decide)) u112 112),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R u16 (R u14 Z790 14) 16)⟩,⟨(R Z1620 u93 93),(zp true [11,22,31] [] 0 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk113.1.1.1.2.2.2,(zp true [22,41,55] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 13 3 (by decide)),(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.1⟩,⟨(R Z1065 u22 22),(zp true [31,61] [32] 0 1 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R Z1065 u22 22)⟩,⟨Z1949,(zp true [11,55,62] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk49.2.1.2.2.2.2,(zp true [26,31,38] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z270 u22 22),(zb 35 2 (by decide)),(zp false [6,24,54] [] 0 0 (by decide)),(R Z270 u22 22)⟩,⟨(R Z1225 u22 22),(zp true [7,19,41] [] 0 0 (by decide)),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z2082,(zp true [19,37,59] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2834,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z2834,Z2834⟩⟩,⟨⟨Z459,(zb 61 0 (by decide)),(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),Z459⟩,⟨Z1428,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z1428,Z1428⟩,⟨(R Z2294 u112 112),(R (R (zp true [22,25,28] [] 0 0 (by decide)) u90 90) u93 93),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R Z2995 u90 90),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R Z908 u22 22),(R (R (zp true [21,25] [32] 0 0 (by decide)) u22 22) u90 90),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R Z908 u22 22)⟩,⟨Z1754,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨(R u94 Z3200 94),(R (zp false [24,27] [40] 0 0 (by decide)) u92 92),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨Z162,(zb 20 1 (by decide)),(zp false [5,17,54] [] 0 0 (by decide)),Z162⟩,⟨Z1140,(zp true [38,61] [32] 0 1 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z1140⟩,⟨Z1984,(R (zp true [19,21,62] [] 0 0 (by decide)) u22 22),Z1984,Z1984⟩,⟨(R Z2756 u22 22),(zp true [26,38,55] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z319,(zb 41 4 (by decide)),(zp false [9,17,54] [] 0 0 (by decide)),Z319⟩,⟨Z1309,(zp true [7,22,26] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [21,22,61] [] 0 0 (by decide)) u22 22),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2859,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z2859,Z2859⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [7,22] [32] 0 1 (by decide)),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1489 u30 30),(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk109.1.2.1.2.1,(zp true [22,26,61] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(zp true [41,61,62] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z959,(zp true [22,55] [32] 0 1 (by decide)),(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),Z959⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨(R Z3258 u111 111),(zp false [3,6,39] [] 0 0 (by decide)),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 0 0 (by decide)),(zp false [3,18,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z997,(zp true [26,37] [32] 0 1 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z997⟩,⟨Z1869,(zp true [11,35,55] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2651,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z2651,Z2651⟩⟩,⟨⟨Z187,(zb 26 2 (by decide)),(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),Z187⟩,⟨Z1173,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(zp false [39,51,53] [] 0 0 (by decide)),Z1173⟩,⟨(R Z2046 u111 111),(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2782,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z2782,Z2782⟩⟩,⟨⟨(R u16 Z358 16),(zb 51 0 (by decide)),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R u16 Z358 16)⟩,⟨Z1371,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z1371,Z1371⟩,⟨bk43.1.2.2.1.1,(R (R (zp true [21,28,41] [] 0 0 (by decide)) u22 22) u93 93),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk113.2.2.2.1.2.2,(zp true [35,41,61] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (zp true [11,25] [32] 0 0 (by decide)) u90 90),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u109 (R u79 Z657 79) 109)⟩,⟨(R Z1593 u15 15),(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),(R Z1593 u15 15),(R Z1593 u15 15)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [22,35,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R Z3100 u92 92),(zp false [9,20] [40] 1 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 5 1 (by decide)),(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z1025,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),Z1025⟩,⟨bk45.1.1.2.2.1,(zp true [11,38,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2671,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),Z2671,Z2671⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 31 0 (by decide)),(R (zp false [6,9,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.1.1⟩,⟨Z1206,(zp true [7,11,41] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2062,(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),Z2062,Z2062⟩,⟨Z2816,(R (zp true [28,41,61] [] 0 0 (by decide)) u93 93),Z2816,Z2816⟩⟩,⟨⟨(R Z401 u80 80),(zb 57 0 (by decide)),(zp false [9,30,57] [] 0 0 (by decide)),(R Z401 u80 80)⟩,⟨Z1416,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z1416,Z1416⟩,⟨bk43.2.1.2.1.1,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2964,(zp true [37,41,62] [] 0 0 (by decide)),Z2964,Z2964⟩⟩,⟨⟨(R u16 Z795 16),(zp true [11,61] [32] 0 1 (by decide)),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u16 Z795 16)⟩,⟨(R u16 Z1642 16),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 17 1 (by decide)),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨(R (R Z1089 u81 81) u93 93),(zp true [35,55] [32] 0 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1959,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u22 22) u90 90),Z1959,Z1959⟩,⟨bk113.2.2.1.1.2.1,(zp true [26,31,59] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z285,(zb 37 3 (by decide)),(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),Z285⟩,⟨Z1260,(zp true [7,19,62] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨Z2091,(zp true [19,41,62] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z2838,(zp true [31,35,62] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z475,(zb 61 3 (by decide)),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z475⟩,⟨Z1432,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z1432,Z1432⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z2999,(zp true [38,59,61] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R (zp true [21,47] [32] 0 0 (by decide)) u22 22) u112 112),(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),(R (R Z930 u81 81) u90 90)⟩,⟨Z1770,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1770,Z1770⟩,⟨bk113.1.2.2.1.1,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u90 90) u93 93),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3205,(zp false [24,53] [40] 1 0 (by decide)),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z167,(zb 22 3 (by decide)),(zp false [5,18,30] [] 0 0 (by decide)),Z167⟩,⟨Z1149,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z1149⟩,⟨Z1992,(zp true [19,22,31] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2763,(zp true [26,41,61] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z330,(zb 42 5 (by decide)),(zp false [9,18,24] [] 0 0 (by decide)),Z330⟩,⟨Z1316,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨Z2177,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u22 22) u90 90),Z2177,Z2177⟩,⟨Z2868,(zp true [31,41,62] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨Z565,(zp true [7,31] [16] 0 0 (by decide)),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z565⟩,⟨(R u94 Z1560 94),(zp true [7,59,61] [] 0 0 (by decide)),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [22,28,37] [] 0 0 (by decide)) u93 93),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3052,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z3052,Z3052⟩⟩,⟨⟨Z970,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z970⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨(R Z3263 u111 111),(zp false [3,9,39] [] 0 0 (by decide)),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 63 1 [62,59,31] (by decide)),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk1.1.1.1.2.1⟩,⟨(R Z985 u81 81),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),(R Z985 u81 81)⟩,⟨Z1837,(zp true [11,31,35] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z176,(zb 23 5 (by decide)),(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),Z176⟩,⟨Z1154,(zp true [41,62] [32] 0 0 (by decide)),(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),Z1154⟩,⟨Z2017,(zp true [19,22,59] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2771,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z335 79),(m.conC 4 (by decide)),(zp false [9,18,54] [] 0 0 (by decide)),(R u79 Z335 79)⟩,⟨Z1327,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1327,Z1327⟩,⟨Z2202,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u22 22) u90 90),Z2202,Z2202⟩,⟨Z2877,(zp true [31,59,62] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z582 16),(zp true [7,38] [32] 0 1 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1572,(zp true [11,19,26] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R Z3073 u64 64),(zp false [3,20] [40] 1 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 2 (by decide)),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z35⟩,⟨Z1002,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),Z1002⟩,⟨Z1877,(zp true [11,37,41] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2660,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z2660,Z2660⟩⟩,⟨⟨Z192,(zb 27 1 (by decide)),(zp false [5,30,53] [] 0 0 (by decide)),Z192⟩,⟨Z1188,(zp true [61,62] [32] 0 1 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z1188⟩,⟨Z2051,(zp true [19,26,31] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2787,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),Z2787,Z2787⟩⟩,⟨⟨Z366,(zb 53 0 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),Z366⟩,⟨Z1397,(zp true [7,26,55] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u93 93),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2942,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111),(zp true [11,31] [32] 0 0 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),(R (R (R u79 (R Z772 u75 75) 79) u80 80) u111 111)⟩,⟨(R u79 Z1606 79),(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),(R u79 Z1606 79),(R u79 Z1606 79)⟩,⟨bk49.1.1.2.1.2.1,(zp true [22,38,41] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3105,(zp false [17,20] [40] 1 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 8 1 (by decide)),(zp false [3,39,53] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [31,37] [32] 0 1 (by decide)),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z1041 u88 88) u92 92)⟩,⟨bk109.1.1.2.2.1,(zp true [11,41,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2676,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z2676,Z2676⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 11 (by decide)),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.1.1⟩,⟨Z1211,(zp true [7,11,62] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨Z2067,(zp true [19,31,37] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2822,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z2822,Z2822⟩⟩,⟨⟨Z406,(zb 59 1 (by decide)),(zp false [9,39,57] [] 0 0 (by decide)),Z406⟩,⟨Z1421,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z1421,Z1421⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z2975,(zp true [37,55,62] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [19,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u90 90) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2522,(zp true [22,61,62] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨(R (R Z3182 u30 30) u64 64),(zp false [20,57] [40] 1 0 (by decide)),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 18 0 (by decide)),(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.2⟩,⟨(R u94 Z1126 94),(zp true [37,55] [32] 0 1 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R u94 Z1126 94)⟩,⟨Z1967,(R (zp true [19,21,37] [] 0 0 (by decide)) u22 22),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.2,(zp true [26,35,61] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 38 3 (by decide)),(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),(R Z295 u78 78)⟩,⟨Z1280,(R (zp true [7,21,41] [] 0 0 (by decide)) u22 22),Z1280,Z1280⟩,⟨(R Z2100 u112 112),(zp true [19,59,61] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2844,(zp true [31,37,59] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z489,(zb 62 1 (by decide)),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z489⟩,⟨Z1438,(zp true [7,38,59] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk43.2.2.1.2.2.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z936,(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z936⟩,⟨Z1778,(zp true [11,26,41] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.2.1,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u90 90) u93 93),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨(R Z3236 u64 64),(R (R (zp false [27,63] [40] 0 0 (by decide)) u64 64) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 63 1 [61,55,31] (by decide)),(zp false [3,17,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z990,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z990⟩,⟨Z1856,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z1856,Z1856⟩,⟨Z2635,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),Z2635,Z2635⟩⟩,⟨⟨Z180,(zb 25 0 (by decide)),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z180⟩,⟨Z1158,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),Z1158⟩,⟨Z2022,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z2022,Z2022⟩,⟨Z2775,(zp true [26,59,61] [] 0 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z343 79),(zb 47 3 (by decide)),(zp false [9,20,57] [] 0 0 (by decide)),(R u79 Z343 79)⟩,⟨Z1360,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1360,Z1360⟩,⟨Z2206,(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),Z2206,Z2206⟩,⟨(R Z2888 u88 88),(zp true [35,37,55] [] 0 0 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(zp false [17,24,57] [] 0 0 (by decide)),(R (R Z613 u75 75) u80 80)⟩,⟨Z1577,(R (zp true [11,19,47] [] 0 0 (by decide)) u112 112),Z1577,Z1577⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp true [22,31,55] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3078 u64 64),(zp false [5,9] [40] 1 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 5 (by decide)),(zp false [3,24,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1006,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),Z1006⟩,⟨Z1884,(zp true [11,37,61] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2664,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z2664,Z2664⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 28 0 (by decide)),(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.1.2.2⟩,⟨Z1192,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z1192⟩,⟨Z2055,(zp true [19,26,59] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2796,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),Z2796,Z2796⟩⟩,⟨⟨Z372,(zb 53 5 (by decide)),(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z372⟩,⟨(R (R Z1407 u75 75) u92 92),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [21,35,62] [] 0 0 (by decide)) u22 22),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2953,(zp true [37,38,41] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨(R (R u79 (R Z776 u75 75) 79) u111 111),(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R (R u79 (R Z776 u75 75) 79) u111 111)⟩,⟨Z1616,(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),Z1616,Z1616⟩,⟨(R u49 Z2505 49),(zp true [22,38,61] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z87,(zb 13 0 (by decide)),(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),Z87⟩,⟨Z1062,(zp true [31,55] [32] 0 1 (by decide)),(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z1062⟩,⟨Z1939,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1939,Z1939⟩,⟨Z2680,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z2680,Z2680⟩⟩,⟨⟨(R u14 Z258 14),(zb 33 5 (by decide)),(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),(R u14 Z258 14)⟩,⟨(R Z1222 u22 22),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2078,(zp true [19,31,59] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2830,(zp true [31,35,37] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 59 4 (by decide)),(zp false [9,53,54] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1425,(zp true [7,31,62] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [21,59,62] [] 0 0 (by decide)) u22 22),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z2986,(zp true [38,41,59] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R Z905 u22 22),(zp true [19,59] [32] 0 1 (by decide)),(zp false [18,24,54] [] 0 0 (by decide)),(R Z905 u22 22)⟩,⟨Z1731,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1731,Z1731⟩,⟨bk49.1.2.1.2.1,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨(R u94 Z3193 94),(R (zp false [23,51] [40] 0 0 (by decide)) u88 88),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨Z151,(zb 18 5 (by decide)),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z151⟩,⟨Z1131,(zp true [38,41] [32] 0 1 (by decide)),(zp false [24,54,57] [] 0 0 (by decide)),Z1131⟩,⟨Z1979,(R (zp true [19,21,55] [] 0 0 (by decide)) u22 22),Z1979,Z1979⟩,⟨Z2736,(zp true [26,37,61] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨Z300,(zb 41 1 (by decide)),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z300⟩,⟨(R (R Z1304 u81 81) u90 90),(R (zp true [7,21,61] [] 0 0 (by decide)) u22 22),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u22 22) u93 93),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2852,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z2852,Z2852⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zb 62 5 (by decide)),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R (R Z508 u78 78) u90 90)⟩,⟨Z1481,(zp true [7,41,61] [] 0 0 (by decide)),Z1481,Z1481⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z956,(zp true [22,35] [32] 0 1 (by decide)),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z956⟩,⟨Z1782,(zp true [11,26,61] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.1.2.1,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3246,(zp false [53,57] [40] 1 0 (by decide)),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z994,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),Z994⟩,⟨Z1863,(zp true [11,31,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2647,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z2647,Z2647⟩⟩,⟨⟨Z184,(zb 25 5 (by decide)),(zp false [5,24,53] [] 0 0 (by decide)),Z184⟩,⟨Z1164,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z1164⟩,⟨Z2041,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z2041,Z2041⟩,⟨Z2779,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z2779,Z2779⟩⟩,⟨⟨Z353,(zb 48 2 (by decide)),(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),Z353⟩,⟨Z1365,(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),Z1365,Z1365⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [21,28,35] [] 0 0 (by decide)) u22 22) u93 93),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z2892 u88 88),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z618,(zp true [7,62] [32] 0 1 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z618⟩,⟨Z1585,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u22 22) u90 90),Z1585,Z1585⟩,⟨(R (R Z2381 u78 78) u112 112),(zp true [22,35,41] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3090,(R (zp false [5,63] [40] 0 0 (by decide)) u64 64),Z3090,Z3090⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 3 2 (by decide)),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z1014,(R (R (zp true [28,47] [16] 0 0 (by decide)) u93 93) u112 112),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z1014⟩,⟨Z1888,(zp true [11,38,55] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2668,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z2668,Z2668⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 28 5 (by decide)),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.1.2⟩,⟨(R Z1196 u88 88),(zp true [7,11,35] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2059,(R (zp true [19,28,37] [] 0 0 (by decide)) u93 93),Z2059,Z2059⟩,⟨Z2807,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z2807,Z2807⟩⟩,⟨⟨Z386,(zb 55 3 (by decide)),(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z386⟩,⟨(R Z1412 u75 75),(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2959,(zp true [37,41,55] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(zp false [18,20,54] [] 0 0 (by decide)),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1625,(zp true [11,22,35] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.1.1.2.2,(zp true [22,41,59] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 13 4 (by decide)),(zp false [5,9,18] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R Z1067 u22 22),(zp true [31,62] [32] 0 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z1067 u22 22)⟩,⟨Z1953,(zp true [11,59,61] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨bk49.2.2.1.2.1,(zp true [26,31,41] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z276,(zb 35 3 (by decide)),(zp false [6,24,57] [] 0 0 (by decide)),Z276⟩,⟨(R Z1227 u22 22),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2085,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z2085,Z2085⟩,⟨Z2835,(zp true [31,35,55] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u14 Z466 14),(zb 61 1 (by decide)),(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),(R u14 Z466 14)⟩,⟨Z1429,(zp true [7,35,55] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk45.1.2.2.2.1,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z2996 u90 90),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z921,(R (R (zp true [21,25] [32] 0 1 (by decide)) u22 22) u90 90),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z921⟩,⟨Z1755,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1755,Z1755⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [25,26,61] [] 0 0 (by decide)) u90 90),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨(R u94 Z3202 94),(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨Z164,(zb 20 2 (by decide)),(zp false [5,17,57] [] 0 0 (by decide)),Z164⟩,⟨(R u94 Z1141 94),(zp true [38,62] [32] 0 1 (by decide)),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R u94 Z1141 94)⟩,⟨Z1988,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1988,Z1988⟩,⟨(R Z2757 u22 22),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z321 u15 15),(zb 41 5 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),(R Z321 u15 15)⟩,⟨Z1310,(R (zp true [7,22,28] [] 0 0 (by decide)) u93 93),Z1310,Z1310⟩,⟨Z2155,(R (zp true [21,22,62] [] 0 0 (by decide)) u22 22),Z2155,Z2155⟩,⟨(R Z2861 u64 64),(zp true [31,41,55] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk43.1.1.1.1.2.2⟩,⟨(R Z1490 u30 30),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk109.1.2.1.1.2,(zp true [22,26,62] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z960,(zp true [22,61] [32] 0 1 (by decide)),(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),Z960⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u112 112),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨(R Z3260 u111 111),(zp false [3,9,20] [] 0 0 (by decide)),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 0 (by decide)),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.1⟩,⟨Z998,(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z998⟩,⟨Z1870,(zp true [11,35,59] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2652,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),Z2652,Z2652⟩⟩,⟨⟨Z188,(zb 26 3 (by decide)),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z188⟩,⟨Z1174,(zp true [55,59] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z1174⟩,⟨(R Z2047 u111 111),(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2783,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z2783,Z2783⟩⟩,⟨⟨Z359,(zb 51 1 (by decide)),(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z359⟩,⟨Z1381,(zp true [7,26,31] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk43.2.1.1.2.1.1,(R (R (R (zp true [21,28,47] [] 0 0 (by decide)) u22 22) u93 93) u112 112),bk43.2.1.1.2.1.1,bk43.2.1.1.2.1.1⟩,⟨bk113.2.2.2.2.1.1,(zp true [35,41,62] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R u109 (R u79 Z659 79) 109)⟩,⟨(R Z1597 u15 15),(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),(R Z1597 u15 15),(R Z1597 u15 15)⟩,⟨(R Z2456 u64 64),(zp true [22,35,62] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3101 u92 92),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 5 2 (by decide)),(zp false [3,30,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1031,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z1031⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2672,(R (zp true [25,61,62] [] 0 0 (by decide)) u90 90),Z2672,Z2672⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 31 1 (by decide)),(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.2.1⟩,⟨Z1207,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z1207,Z1207⟩,⟨Z2063,(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),Z2063,Z2063⟩,⟨Z2817,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),Z2817,Z2817⟩⟩,⟨⟨(R Z402 u88 88),(zb 57 4 (by decide)),(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),(R Z402 u88 88)⟩,⟨Z1417,(zp true [7,31,35] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [21,41,61] [] 0 0 (by decide)) u22 22),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2965,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z796 16),(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R u16 Z796 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(zp true [11,22,59] [] 0 0 (by decide)),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨bk113.1.2.1.1.1,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R Z3153 u93 93),(zp false [20,39] [40] 1 0 (by decide)),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 17 2 (by decide)),(zp false [5,9,30] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R (R Z1090 u81 81) u93 93),(zp true [35,61] [32] 0 1 (by decide)),(zp false [24,33,57] [] 0 0 (by decide)),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1960,(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22),Z1960,Z1960⟩,⟨bk113.2.2.1.1.1,(zp true [26,31,62] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z286,(zb 37 4 (by decide)),(R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z286⟩,⟨Z1261,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u22 22) u90 90),Z1261,Z1261⟩,⟨Z2094,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z2094,Z2094⟩,⟨Z2839,(zp true [31,37,38] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u14 Z476 14),(zb 61 4 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),(R u14 Z476 14)⟩,⟨Z1433,(zp true [7,37,55] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.1.1,(zp true [38,59,62] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),(R (R Z931 u81 81) u90 90)⟩,⟨Z1771,(zp true [11,26,31] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u90 90) u93 93),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3211,(zp false [24,57] [40] 1 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z172,(zb 23 0 (by decide)),(zp false [5,18,53] [] 0 0 (by decide)),Z172⟩,⟨Z1150,(zp true [41,55] [32] 0 1 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z1150⟩,⟨Z1993,(zp true [19,22,35] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨Z2764,(zp true [26,41,62] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z331 79),(zb 44 0 (by decide)),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R u79 Z331 79)⟩,⟨Z1317,(zp true [7,22,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2178,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u22 22) u90 90),Z2178,Z2178⟩,⟨Z2869,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z2869,Z2869⟩⟩,⟨⟨Z573,(zp true [7,31] [32] 0 0 (by decide)),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z573⟩,⟨(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(zp true [7,59,62] [] 0 0 (by decide)),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94)⟩,⟨bk45.2.2.1.1.1,(R (zp true [22,28,38] [] 0 0 (by decide)) u93 93),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3061,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z3061,Z3061⟩⟩,⟨⟨Z971,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(zp false [20,24,54] [] 0 0 (by decide)),Z971⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3291,(zp false [3,9,53] [] 0 0 (by decide)),Z3291,Z3291⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 63 1 [62,55,31] (by decide)),(zp false [3,17,24] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R Z986 u81 81),(R (R (zp true [25,47] [16] 0 0 (by decide)) u90 90) u112 112),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R Z986 u81 81)⟩,⟨Z1849,(zp true [11,31,37] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z177,(zb 24 0 (by decide)),(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z177⟩,⟨Z1155,(zp true [41,62] [32] 0 1 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z1155⟩,⟨Z2018,(zp true [19,22,61] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2772,(zp true [26,55,59] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z336,(zb 47 0 (by decide)),(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),Z336⟩,⟨(R Z1328 u30 30),(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2203,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u22 22) u90 90),Z2203,Z2203⟩,⟨Z2878,(zp true [35,37,38] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z589,(zp true [7,41] [32] 0 1 (by decide)),(zp false [17,24,51] [] 0 0 (by decide)),Z589⟩,⟨Z1573,(zp true [11,19,31] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp true [22,31,37] [] 0 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3074 u64 64),(zp false [3,39] [40] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 3 (by decide)),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.2⟩,⟨Z1003,(zp true [26,55] [32] 0 1 (by decide)),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z1003⟩,⟨Z1879,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1879,Z1879⟩,⟨Z2661,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z2661,Z2661⟩⟩,⟨⟨Z193,(zb 27 2 (by decide)),(zp false [5,30,54] [] 0 0 (by decide)),Z193⟩,⟨Z1189,(zp true [7,11,19] [] 0 0 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z1189⟩,⟨Z2052,(zp true [19,26,41] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2790,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z2790,Z2790⟩⟩,⟨⟨(R u16 Z367 16),(zb 53 1 (by decide)),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R u16 Z367 16)⟩,⟨Z1399,(zp true [7,26,59] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2946,(zp true [35,59,61] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111),(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R (R (R u79 (R Z773 u75 75) 79) u80 80) u111 111)⟩,⟨Z1607,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),Z1607,Z1607⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,24] [40] 1 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 8 2 (by decide)),(zp false [3,39,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1042,(zp true [31,38] [32] 0 1 (by decide)),(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z1042⟩,⟨bk109.1.1.2.1.2,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2677,(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),Z2677,Z2677⟩⟩,⟨⟨Z244,(zb 33 0 (by decide)),(zp false [6,18,54] [] 0 0 (by decide)),Z244⟩,⟨Z1219,(R (zp true [7,19,21] [] 0 0 (by decide)) u22 22),Z1219,Z1219⟩,⟨Z2068,(zp true [19,31,41] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z2823,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z2823,Z2823⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 59 2 (by decide)),(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk1.2.2.2.2.1.2⟩,⟨Z1422,(zp true [7,31,55] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2978,(zp true [37,59,61] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [19,31] [32] 0 1 (by decide)),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R (R Z3184 u30 30) u64 64),(R (zp false [20,63] [40] 0 0 (by decide)) u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(zb 18 1 (by decide)),(zp false [5,17,18] [] 0 0 (by decide)),(R Z139 u75 75)⟩,⟨Z1127,(zp true [37,59] [32] 0 1 (by decide)),(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z1127⟩,⟨Z1969,(R (zp true [19,21,38] [] 0 0 (by decide)) u22 22),Z1969,Z1969⟩,⟨bk113.2.1.2.2.2.1,(zp true [26,37,41] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 38 4 (by decide)),(zp false [9,17,18] [] 0 0 (by decide)),(R Z297 u78 78)⟩,⟨Z1296,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1296,Z1296⟩,⟨(R Z2101 u112 112),(zp true [19,59,62] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2846,(zp true [31,37,61] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z500,(zb 62 2 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),Z500⟩,⟨Z1439,(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),Z1439,Z1439⟩,⟨bk109.1.2.2.2.1,(zp true [22,26,35] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z941,(zp true [22,26] [32] 0 1 (by decide)),(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),Z941⟩,⟨Z1779,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u93 93),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3237,(R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u92 92),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 63 1 [59,55,31] (by decide)),(zp false [3,17,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z991,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),(zp false [20,51,54] [] 0 0 (by decide)),Z991⟩,⟨Z1858,(zp true [11,31,55] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2636,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z2636,Z2636⟩⟩,⟨⟨Z181,(zb 25 1 (by decide)),(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z181⟩,⟨Z1160,(R (zp true [47,59] [16] 0 0 (by decide)) u112 112),(zp false [30,39,54] [] 0 0 (by decide)),Z1160⟩,⟨Z2028,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z2028,Z2028⟩,⟨Z2776,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z344 79),(zb 47 4 (by decide)),(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),(R u79 Z344 79)⟩,⟨Z1361,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z1361,Z1361⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z2889 u88 88),(zp true [35,38,41] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u92 92),(zp true [7,55] [32] 0 1 (by decide)),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R (R (R Z614 u75 75) u80 80) u92 92)⟩,⟨Z1579,(zp true [11,19,59] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.2.1.2.2.1,(zp true [22,31,59] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3080,(zp false [5,20] [40] 1 0 (by decide)),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 10 (by decide)),(zp false [3,24,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1007,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z1007⟩,⟨Z1885,(zp true [11,37,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2665,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112),Z2665,Z2665⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 28 1 (by decide)),(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.2.1.1⟩,⟨Z1193,(zp true [7,11,26] [] 0 0 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z1193⟩,⟨Z2056,(zp true [19,26,61] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2797,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z373 16),(zb 54 0 (by decide)),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),(R u16 Z373 16)⟩,⟨(R (R Z1409 u75 75) u92 92),(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2956,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z2956,Z2956⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u79 Z1617 79),(zp true [11,22,26] [] 0 0 (by decide)),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨bk113.1.1.1.2.1,(zp true [22,38,62] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨bk45.2.2.1.2.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z88,(zb 13 1 (by decide)),(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z88⟩,⟨(R Z1063 u22 22),(zp true [31,59] [16] 0 0 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R Z1063 u22 22)⟩,⟨Z1943,(zp true [11,55,59] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2681,(zp true [26,31,35] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u14 Z262 14),(zb 35 0 (by decide)),(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u14 Z262 14)⟩,⟨(R Z1223 u22 22),(zp true [7,19,31] [] 0 0 (by decide)),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2079,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z2079,Z2079⟩,⟨Z2831,(zp true [31,35,38] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 0 (by decide)),(zp false [9,53,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1426,(zp true [7,35,37] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [21,61,62] [] 0 0 (by decide)) u22 22),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z2989,(zp true [38,41,61] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R Z906 u22 22),(zp true [19,61] [32] 0 1 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),(R Z906 u22 22)⟩,⟨Z1742,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1742,Z1742⟩,⟨bk49.1.2.2.2.1,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨(R u94 Z3197 94),(R (zp false [23,57] [40] 0 0 (by decide)) u88 88),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨Z160,(zb 19 3 (by decide)),(zp false [5,17,30] [] 0 0 (by decide)),Z160⟩,⟨(R u94 Z1138 94),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),(R u94 Z1138 94)⟩,⟨Z1981,(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),Z1981,Z1981⟩,⟨Z2745,(zp true [26,38,41] [] 0 0 (by decide)),Z2745,Z2745⟩⟩,⟨⟨Z307,(zb 41 2 (by decide)),(zp false [9,17,30] [] 0 0 (by decide)),Z307⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R (zp true [7,21,62] [] 0 0 (by decide)) u22 22),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [21,22,35] [] 0 0 (by decide)) u22 22),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2853,(zp true [31,38,55] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [47] [16,32] 0 1 (by decide)) u112 112),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),(R Z509 u90 90)⟩,⟨(R Z1487 u30 30),(zp true [7,41,62] [] 0 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk109.1.2.2.1.1,(zp true [22,26,55] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp true [41,59,61] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z957,(zp true [22,38] [32] 0 1 (by decide)),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z957⟩,⟨Z1784,(zp true [11,26,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2575,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z2575,Z2575⟩,⟨Z3252,(R (zp false [57,63] [40] 0 0 (by decide)) u64 64),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112),(zp false [3,18,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z995,(zp true [26,31] [32] 0 1 (by decide)),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Z995⟩,⟨Z1864,(zp true [11,35,41] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2648,(R (zp true [25,37,61] [] 0 0 (by decide)) u90 90),Z2648,Z2648⟩⟩,⟨⟨Z185,(zb 26 0 (by decide)),(zp false [5,24,54] [] 0 0 (by decide)),Z185⟩,⟨Z1166,(R (zp true [47,62] [16] 0 0 (by decide)) u112 112),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z1166⟩,⟨(R Z2043 u111 111),(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2780,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z355 16),(zb 48 4 (by decide)),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u16 Z355 16)⟩,⟨Z1368,(R (zp true [7,25,61] [] 0 0 (by decide)) u90 90),Z1368,Z1368⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u22 22) u93 93),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2893,(zp true [35,41,55] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (zp true [11,21] [32] 0 1 (by decide)) u22 22),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1587,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3095,(R (zp false [5,63] [46] 0 0 (by decide)) u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 3 4 (by decide)),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.1⟩,⟨Z1018,(R (R (zp true [28,47] [32] 0 0 (by decide)) u93 93) u112 112),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z1018⟩,⟨Z1889,(zp true [11,38,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2669,(R (zp true [25,55,61] [] 0 0 (by decide)) u90 90),Z2669,Z2669⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 30 0 (by decide)),(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.1.2.1⟩,⟨(R Z1197 u88 88),(zp true [7,11,37] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2060,(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),Z2060,Z2060⟩,⟨Z2809,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),Z2809,Z2809⟩⟩,⟨⟨Z392,(m.conC 9 (by decide)),(zp false [9,30,53] [] 0 0 (by decide)),Z392⟩,⟨Z1414,(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),Z1414,Z1414⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [21,38,62] [] 0 0 (by decide)) u22 22),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2961,(zp true [37,41,59] [] 0 0 (by decide)),Z2961,Z2961⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(zp true [11,55] [32] 0 1 (by decide)),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1630,(zp true [11,22,38] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.2.1.2.2,(zp true [22,41,61] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 13 5 (by decide)),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk1.2.1.1.1.2.1⟩,⟨Z1071,(zp true [35,41] [32] 0 1 (by decide)),(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z1071⟩,⟨Z1955,(zp true [11,59,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.2.1,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z277,(zb 35 4 (by decide)),(R (zp false [6,24,63] [] 0 0 (by decide)) u64 64),Z277⟩,⟨Z1254,(zp true [7,19,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2087,(zp true [19,41,59] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2836,(zp true [31,35,59] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u14 Z471 14),(m.conC 7 (by decide)),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u14 Z471 14)⟩,⟨Z1430,(zp true [7,35,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.2.1.1.1.1,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z2997 u90 90),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z922,(R (R (zp true [21,28] [32] 0 1 (by decide)) u22 22) u93 93),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z922⟩,⟨Z1756,(R (zp true [11,25,61] [] 0 0 (by decide)) u90 90),Z1756,Z1756⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨(R u94 Z3203 94),(zp false [24,33] [40] 1 0 (by decide)),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨Z165,(zb 20 4 (by decide)),(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z165⟩,⟨(R Z1144 u88 88),(R (zp true [41,47] [16] 0 0 (by decide)) u112 112),(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),(R Z1144 u88 88)⟩,⟨Z1990,(zp true [19,22,26] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R Z2759 u22 22),(zp true [26,41,55] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),(zb 42 0 (by decide)),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),(R u79 Z328 79)⟩,⟨Z1311,(zp true [7,22,31] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2175,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u22 22) u90 90),Z2175,Z2175⟩,⟨(R Z2865 u64 64),(zp true [31,41,59] [] 0 0 (by decide)),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,26] [32] 0 1 (by decide)),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk43.1.1.2.1.2.1⟩,⟨(R Z1491 u30 30),(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk109.2.1.2.1.1,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z967,(zp true [22,62] [32] 0 1 (by decide)),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z967⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2600,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z2600,Z2600⟩,⟨(R Z3261 u111 111),(zp false [3,9,24] [] 0 0 (by decide)),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 0 1 (by decide)),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z999,(zp true [26,41] [32] 0 1 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z999⟩,⟨Z1873,(zp true [11,35,61] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2653,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z2653,Z2653⟩⟩,⟨⟨Z189,(zb 26 4 (by decide)),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z189⟩,⟨Z1185,(zp true [55,61] [32] 0 1 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z1185⟩,⟨(R Z2048 u111 111),(R (zp true [19,25,61] [] 0 0 (by decide)) u90 90),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2784,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z361 16),(zb 51 2 (by decide)),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u16 Z361 16)⟩,⟨Z1382,(zp true [7,26,37] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u22 22) u93 93),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk113.2.2.2.1.2.1,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [11,26] [32] 0 1 (by decide)),(zp false [17,30,54] [] 0 0 (by decide)),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1603,(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),Z1603,Z1603⟩,⟨bk49.1.1.1.1.2.2,(zp true [22,37,38] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3102 u92 92),(zp false [9,33] [40] 1 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 5 4 (by decide)),(zp false [3,33,39] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [28,61] [32] 0 1 (by decide)) u93 93),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),(R (R Z1036 u88 88) u92 92)⟩,⟨bk45.1.2.1.1.2.1,(zp true [11,41,55] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2673,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z2673,Z2673⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 31 2 (by decide)),(zp false [6,17,24] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1208,(zp true [7,11,55] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2064,(R (zp true [19,28,61] [] 0 0 (by decide)) u93 93),Z2064,Z2064⟩,⟨Z2818,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z2818,Z2818⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 57 5 (by decide)),(zp false [9,33,39] [] 0 0 (by decide)),(R (R Z403 u80 80) u88 88)⟩,⟨Z1418,(zp true [7,31,37] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [21,41,62] [] 0 0 (by decide)) u22 22),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2966,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z2966,Z2966⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [19,21] [32] 0 1 (by decide)) u22 22),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R u16 Z797 16)⟩,⟨(R u94 Z1655 94),(zp true [11,22,61] [] 0 0 (by decide)),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3158,(zp false [20,51] [40] 1 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 17 3 (by decide)),(zp false [5,9,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R Z1091 u81 81),(zp true [35,62] [32] 0 1 (by decide)),(R (zp false [24,33,63] [] 0 0 (by decide)) u64 64),(R Z1091 u81 81)⟩,⟨Z1962,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z1962,Z1962⟩,⟨bk113.2.2.2.1.1,(zp true [26,35,41] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z289,(zb 38 0 (by decide)),(R (zp false [6,33,63] [] 0 0 (by decide)) u64 64),Z289⟩,⟨Z1266,(R (zp true [7,21,26] [] 0 0 (by decide)) u22 22),Z1266,Z1266⟩,⟨(R Z2096 u112 112),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2840,(zp true [31,37,41] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u14 Z477 14),(zb 61 5 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),(R u14 Z477 14)⟩,⟨Z1434,(zp true [7,37,62] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk45.1.2.1.2.1,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u90 90) u112 112),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk43.2.2.2.2.1.2,(zp true [38,61,62] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z932 u81 81),(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z932 u81 81)⟩,⟨Z1772,(zp true [11,26,35] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u90 90) u93 93),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨(R Z3232 u64 64),(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z173,(zb 23 1 (by decide)),(zp false [5,18,54] [] 0 0 (by decide)),Z173⟩,⟨Z1151,(zp true [41,59] [32] 0 1 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z1151⟩,⟨Z1994,(zp true [19,22,37] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2768,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z2768,Z2768⟩⟩,⟨⟨Z332,(zb 44 1 (by decide)),(zp false [9,18,30] [] 0 0 (by decide)),Z332⟩,⟨Z1321,(zp true [7,22,61] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2197,(R (R (zp true [21,25,38] [] 0 0 (by decide)) u22 22) u90 90),Z2197,Z2197⟩,⟨Z2871,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z576 16),(zp true [7,31] [32] 0 1 (by decide)),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u16 Z576 16)⟩,⟨(R u94 (R (R Z1567 u90 90) u93 93) 94),(zp true [7,61,62] [] 0 0 (by decide)),(R u94 (R (R Z1567 u90 90) u93 93) 94),(R u94 (R (R Z1567 u90 90) u93 93) 94)⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3067,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z3067,Z3067⟩⟩,⟨⟨Z979,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(zp false [20,24,57] [] 0 0 (by decide)),Z979⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.1,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3292,(zp false [3,9,57] [] 0 0 (by decide)),Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 63 1 [61,59,55] (by decide)),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨(R Z988 u81 81),(R (R (zp true [25,47] [32] 0 0 (by decide)) u90 90) u112 112),(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z988 u81 81)⟩,⟨Z1850,(zp true [11,31,38] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2628,(R (zp true [25,35,61] [] 0 0 (by decide)) u90 90),Z2628,Z2628⟩⟩,⟨⟨Z178,(zb 24 1 (by decide)),(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z178⟩,⟨Z1156,(R (zp true [47,55] [16] 0 0 (by decide)) u112 112),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),Z1156⟩,⟨Z2020,(zp true [19,22,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2773,(zp true [26,55,61] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z340 79),(zb 47 1 (by decide)),(zp false [9,20,24] [] 0 0 (by decide)),(R u79 Z340 79)⟩,⟨(R Z1330 u30 30),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2204,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u22 22) u90 90),Z2204,Z2204⟩,⟨Z2880,(zp true [35,37,41] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨Z606,(R (zp true [7,47] [16] 0 0 (by decide)) u112 112),(zp false [17,24,53] [] 0 0 (by decide)),Z606⟩,⟨Z1574,(zp true [11,19,37] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.2.1.2.1.2.1,(zp true [22,31,41] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3075 u64 64),(zp false [3,39] [40] 1 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 0 4 (by decide)),(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk1.1.2.1.1.2.2⟩,⟨Z1004,(zp true [26,62] [32] 0 1 (by decide)),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z1004⟩,⟨Z1880,(zp true [11,37,55] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2662,(R (zp true [25,41,61] [] 0 0 (by decide)) u90 90),Z2662,Z2662⟩⟩,⟨⟨Z194,(zb 27 3 (by decide)),(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z194⟩,⟨Z1190,(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),(zp false [51,53,54] [] 0 0 (by decide)),Z1190⟩,⟨Z2053,(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),Z2053,Z2053⟩,⟨Z2793,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),Z2793,Z2793⟩⟩,⟨⟨Z369,(zb 53 2 (by decide)),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z369⟩,⟨Z1401,(zp true [7,26,61] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2947,(zp true [35,59,62] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),(zp true [11,35] [32] 0 1 (by decide)),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨(R u79 Z1608 79),(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨bk49.1.1.2.1.1,(zp true [22,38,55] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 9 4 (by decide)),(zp false [3,39,57] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1056,(zp true [31,41] [32] 0 1 (by decide)),(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),Z1056⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2678,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z2678,Z2678⟩⟩,⟨⟨Z247,(zb 33 2 (by decide)),(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),Z247⟩,⟨Z1220,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z1220,Z1220⟩,⟨Z2069,(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),Z2069,Z2069⟩,⟨Z2827,(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),Z2827,Z2827⟩⟩,⟨⟨Z429,(m.conC 8 (by decide)),(zp false [9,51,57] [] 0 0 (by decide)),Z429⟩,⟨Z1423,(zp true [7,31,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [21,55,62] [] 0 0 (by decide)) u22 22),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z2983,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z2983,Z2983⟩⟩,⟨⟨Z883,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(zp false [18,24,30] [] 0 0 (by decide)),Z883⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.1,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R u94 Z3188 94),(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨Z141,(zb 18 2 (by decide)),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z141⟩,⟨(R u94 Z1129 94),(zp true [37,61] [32] 0 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),(R u94 Z1129 94)⟩,⟨Z1973,(R (zp true [19,21,41] [] 0 0 (by decide)) u22 22),Z1973,Z1973⟩,⟨Z2731,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),(zb 38 5 (by decide)),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R Z298 u78 78)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R (zp true [7,21,55] [] 0 0 (by decide)) u22 22),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [19,61,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2847,(zp true [31,37,62] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zb 62 3 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R (R Z506 u78 78) u90 90)⟩,⟨Z1477,(zp true [7,41,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.1.1.1,(zp true [22,26,38] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk107.2.2.2.2.1.2,(zp true [41,55,59] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z953,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),(zp false [18,39,51] [] 0 0 (by decide)),Z953⟩,⟨Z1780,(zp true [11,26,55] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.1.1,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u93 93),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3242,(zp false [33,57] [40] 1 0 (by decide)),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.1⟩,⟨Z992,(R (zp true [25,61] [32] 0 1 (by decide)) u90 90),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z992⟩,⟨Z1859,(zp true [11,31,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2645,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),Z2645,Z2645⟩⟩,⟨⟨Z182,(zb 25 2 (by decide)),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z182⟩,⟨Z1161,(R (zp true [47,59] [32] 0 0 (by decide)) u112 112),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z1161⟩,⟨Z2032,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z2032,Z2032⟩,⟨Z2777,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z2777,Z2777⟩⟩,⟨⟨(R u79 Z346 79),(m.conC 10 (by decide)),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R u79 Z346 79)⟩,⟨Z1362,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1362,Z1362⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [21,26,61] [] 0 0 (by decide)) u22 22),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2890 u88 88),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z615 u75 75) u92 92),(zp true [7,59] [32] 0 1 (by decide)),(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),(R (R Z615 u75 75) u92 92)⟩,⟨Z1581,(zp true [11,19,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.2.1.2.2.2.1,(zp true [22,35,37] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3083,(zp false [5,24] [40] 1 0 (by decide)),Z3083,Z3083⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 2 0 (by decide)),(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.1⟩,⟨Z1008,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88) u92 92),Z1008⟩,⟨Z1886,(zp true [11,38,41] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2666,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112),Z2666,Z2666⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 28 2 (by decide)),(zp false [5,53,54] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1194,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z1194⟩,⟨Z2057,(zp true [19,26,62] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2804,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z2804,Z2804⟩⟩,⟨⟨Z380,(m.conC 3 (by decide)),(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z380⟩,⟨(R (R Z1410 u75 75) u92 92),(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,⟨Z2957,(zp true [37,38,55] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (zp true [11,47] [16] 0 0 (by decide)) u112 112),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u79 Z1618 79),(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),(R u79 Z1618 79),(R u79 Z1618 79)⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 13 2 (by decide)),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.2⟩,⟨(R Z1064 u22 22),(zp true [31,59] [32] 0 1 (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R Z1064 u22 22)⟩,⟨Z1947,(zp true [11,55,61] [] 0 0 (by decide)),Z1947,Z1947⟩,⟨bk49.2.2.1.1.2.2,(zp true [26,31,37] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u14 Z265 14),(zb 35 1 (by decide)),(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),(R u14 Z265 14)⟩,⟨(R Z1224 u22 22),(zp true [7,19,35] [] 0 0 (by decide)),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2081,(zp true [19,37,41] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2833,(zp true [31,35,41] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R Z455 u75 75),(m.conC 1 (by decide)),(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),(R Z455 u75 75)⟩,⟨Z1427,(zp true [7,35,41] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk107.2.2.1.1.1,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z2994 u90 90),(zp true [38,41,62] [] 0 0 (by decide)),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z907,(zp true [19,62] [32] 0 1 (by decide)),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),Z907⟩,⟨Z1745,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1745,Z1745⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨(R u94 Z3199 94),(R (zp false [23,57] [46] 0 0 (by decide)) u88 88),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨Z161,(zb 20 0 (by decide)),(zp false [5,17,53] [] 0 0 (by decide)),Z161⟩,⟨(R u94 Z1139 94),(zp true [38,59] [32] 0 1 (by decide)),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),(R u94 Z1139 94)⟩,⟨Z1982,(R (zp true [19,21,61] [] 0 0 (by decide)) u22 22),Z1982,Z1982⟩,⟨Z2748,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z2748,Z2748⟩⟩,⟨⟨Z310,(zb 41 3 (by decide)),(zp false [9,17,53] [] 0 0 (by decide)),Z310⟩,⟨(R (R Z1306 u81 81) u93 93),(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2856,(zp true [31,38,59] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [7,11] [32] 0 1 (by decide)),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1488 u30 30),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk109.1.2.1.2.2.1,(zp true [22,26,59] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp true [41,59,62] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z958,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z958⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3255,(zp false [3,5,39] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112),(zp false [3,18,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z996,(zp true [26,35] [32] 0 1 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z996⟩,⟨Z1866,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1866,Z1866⟩,⟨Z2650,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z2650,Z2650⟩⟩,⟨⟨Z186,(zb 26 1 (by decide)),(zp false [5,24,57] [] 0 0 (by decide)),Z186⟩,⟨Z1167,(R (zp true [47,62] [32] 0 0 (by decide)) u112 112),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z1167⟩,⟨(R Z2044 u111 111),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2781,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z2781,Z2781⟩⟩,⟨⟨Z356,(zb 50 3 (by decide)),(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),Z356⟩,⟨Z1369,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z1369,Z1369⟩,⟨bk43.1.2.2.1.2.2,(R (R (zp true [21,28,38] [] 0 0 (by decide)) u22 22) u93 93),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk49.2.2.2.1.1,(zp true [35,41,59] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [11,22] [32] 0 1 (by decide)),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk45.1.1.2.1.2.1⟩,⟨Z1590,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [22,35,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3099,(zp false [6,20] [40] 1 0 (by decide)),Z3099,Z3099⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 3 5 (by decide)),(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.1.2⟩,⟨Z1019,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z1019⟩,⟨Z1890,(zp true [11,38,61] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2670,(R (zp true [25,59,61] [] 0 0 (by decide)) u90 90),Z2670,Z2670⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 5 (by decide)),(zp false [6,9,18] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R Z1199 u88 88),(zp true [7,11,38] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2061,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z2061,Z2061⟩,⟨Z2815,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),Z2815,Z2815⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 55 4 (by decide)),(zp false [9,30,54] [] 0 0 (by decide)),(R (R Z400 u80 80) u88 88)⟩,⟨Z1415,(R (zp true [7,28,61] [] 0 0 (by decide)) u93 93),Z1415,Z1415⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2962,(zp true [37,41,61] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(zp true [11,59] [32] 0 1 (by decide)),(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u16 Z1631 16),(zp true [11,22,41] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.2.1,(zp true [22,41,62] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z113,(zb 17 0 (by decide)),(zp false [5,9,24] [] 0 0 (by decide)),Z113⟩,⟨Z1072,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(zp false [24,30,54] [] 0 0 (by decide)),Z1072⟩,⟨Z1956,(zp true [11,61,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.1.2.2,(zp true [26,31,55] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z283,(zb 37 1 (by decide)),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z283⟩,⟨Z1255,(zp true [7,19,61] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2088,(zp true [19,41,61] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2837,(zp true [31,35,61] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R u14 Z472 14),(zb 61 2 (by decide)),(zp false [17,18,24] [] 0 0 (by decide)),(R u14 Z472 14)⟩,⟨Z1431,(zp true [7,37,38] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z2998 u90 90),(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z928,(R (R (zp true [21,47] [16] 0 0 (by decide)) u22 22) u112 112),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z928⟩,⟨Z1768,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1768,Z1768⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨(R u94 Z3204 94),(zp false [24,39] [46] 0 0 (by decide)),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z166,(zb 20 5 (by decide)),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z166⟩,⟨Z1148,(R (zp true [41,47] [32] 0 0 (by decide)) u112 112),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),Z1148⟩,⟨Z1991,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z1991,Z1991⟩,⟨Z2762,(zp true [26,41,59] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z329,(zb 42 2 (by decide)),(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),Z329⟩,⟨Z1315,(zp true [7,22,41] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2176,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u90 90),Z2176,Z2176⟩,⟨(R Z2866 u64 64),(zp true [31,41,61] [] 0 0 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk43.1.1.1.2.2.2⟩,⟨Z1492,(zp true [7,55,59] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp true [22,28,35] [] 0 0 (by decide)) u93 93),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3047,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z3047,Z3047⟩⟩,⟨⟨Z968,(R (R (zp true [25,28] [32] 0 1 (by decide)) u90 90) u93 93),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z968⟩,⟨bk43.1.2.1.1.1,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨(R Z3262 u111 111),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(m.conC 1 (by decide)),(zp false [3,20,39] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1000,(R (zp true [26,47] [16] 0 0 (by decide)) u112 112),(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),Z1000⟩,⟨Z1875,(zp true [11,35,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2654,(R (zp true [25,38,61] [] 0 0 (by decide)) u90 90),Z2654,Z2654⟩⟩,⟨⟨Z190,(zb 26 5 (by decide)),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z190⟩,⟨Z1186,(zp true [55,62] [32] 0 1 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z1186⟩,⟨Z2049,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z2049,Z2049⟩,⟨Z2785,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z364 16),(zb 51 3 (by decide)),(zp false [9,24,33] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨Z1383,(zp true [7,26,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u93 93),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk113.2.2.2.2.1.2,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(zp false [17,33,57] [] 0 0 (by decide)),(R (R u14 Z696 14) u30 30)⟩,⟨(R u79 Z1604 79),(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨bk49.1.1.1.2.1,(zp true [22,37,41] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R Z3103 u92 92),(zp false [9,53] [40] 1 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 5 5 (by decide)),(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.1.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z1037 u88 88) u92 92)⟩,⟨bk45.1.2.1.1.1,(zp true [11,41,59] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2674,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Z2674,Z2674⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 31 3 (by decide)),(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),bk65.2.2.2.1.1⟩,⟨Z1209,(zp true [7,11,59] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2065,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z2065,Z2065⟩,⟨Z2820,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z2820,Z2820⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(m.conC 2 (by decide)),(zp false [9,33,57] [] 0 0 (by decide)),(R (R Z404 u80 80) u88 88)⟩,⟨Z1419,(zp true [7,31,38] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u112 112),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2970,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z2970,Z2970⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(zp true [11,22,62] [] 0 0 (by decide)),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R Z3179 u64 64),(zp false [20,53] [40] 1 0 (by decide)),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 17 4 (by decide)),(zp false [5,9,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R (R Z1093 u81 81) u93 93),(zp true [37,41] [32] 0 1 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1964,(R (zp true [19,21,31] [] 0 0 (by decide)) u22 22),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.2,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z292,(zb 38 1 (by decide)),(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z292⟩,⟨Z1267,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z1267,Z1267⟩,⟨(R Z2097 u112 112),(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2841,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z478 14),(zb 62 0 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),(R u14 Z478 14)⟩,⟨Z1435,(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),Z1435,Z1435⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),(zp false [18,30,54] [] 0 0 (by decide)),(R (R Z933 u81 81) u90 90)⟩,⟨Z1774,(zp true [11,26,37] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u90 90) u93 93),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R Z3234 u64 64),(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z174,(zb 23 2 (by decide)),(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),Z174⟩,⟨Z1152,(zp true [41,61] [32] 0 1 (by decide)),(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92),Z1152⟩,⟨Z1995,(zp true [19,22,38] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨Z2769,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z2769,Z2769⟩⟩,⟨⟨Z333,(zb 44 2 (by decide)),(zp false [9,18,51] [] 0 0 (by decide)),Z333⟩,⟨Z1322,(zp true [7,22,62] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2200,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u22 22) u90 90),Z2200,Z2200⟩,⟨Z2872,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z577 16),(zp true [7,35] [32] 0 1 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3068,(zp true [55,59,61] [] 0 0 (by decide)),Z3068,Z3068⟩⟩,⟨⟨(R Z983 u81 81),(R (zp true [25,41] [16] 0 0 (by decide)) u90 90),(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),(R Z983 u81 81)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.1,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3294,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),Z3294,Z3294⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
