import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s35043 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 134152364916786) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 12080021532) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285399777292) (lf 8265042170506912530496) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040943787) (lf 6789167508031340363788) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 10938974224) (lf 2885787659) (lf 2885787659)) (node (lf 101716973740197) (lf 138551887888456) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 1071979316256817164) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 114358739402766) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156100) (lf 756694358199435294) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1126004373065187482) (lf 954868679756480540) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 9224371956932425629850) (lf 14161428530) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521802424) (lf 1098969579281874982) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88255274414894044026257412) (lf 98959536390160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 9298113863140357341214) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 8560118002699601379364) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3162467) (lf 134152767569976) (lf 1089541)) (node (lf 4228210703) (lf 116558836432926) (lf 4228210703) (lf 4228210703)) (node (lf 8191291231262545068174) (lf 8265069196502723313736) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399416036) (lf 8707709956493916209164) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944059559941) (lf 10940039198) (lf 15944059559941) (lf 15944059559941)) (node (lf 6936804533563976614036) (lf 139653010145376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777863) (lf 950360686377500692) (lf 1777863) (lf 1777863)) (node (lf 112434676557187076642734132) (lf 6789140490831622602772) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 1135020364117164060) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 12617146428) (lf 794719) (lf 794719)) (node (lf 2056427) (lf 1098976176351641650) (lf 2056427) (lf 2056427))) (node (node (lf 126455045701766) (lf 1144001175226662928) (lf 126455045701766) (lf 126455045701766)) (node (lf 15503794375) (lf 7379562412976084877352) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 8707745983091911983112) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 127554355527716) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 130854501072956) (lf 11074183301)) (node (lf 16107700392) (lf 139649252048936) (lf 16107700392) (lf 16107700392)) (node (lf 5436416017) (lf 9298276029010826690656) (lf 5436416017) (lf 5436416017)) (node (lf 132507192058063) (lf 130851279847436) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 43432789811215) (lf 14228676692) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362543157) (lf 1116979577059786780) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 1310803) (lf 6510288969) (lf 6510288969)) (node (lf 134705544077493) (lf 101165002326036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960965571011592206) (lf 1135017070347386952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 6641584558137745408030) (lf 8523358271) (lf 8523358271)) (node (lf 8302034753247350751392) (lf 1099008065611399276) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9335178535360133824700) (lf 1071961175657136190) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766217) (lf 927840484519739408) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 7822230229749414133804) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 6124985642184786214924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 103365233573926) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 129756331606096) (lf 7305658333200028598407)) (node (lf 29140480991253) (lf 131953475846196) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 14966390792) (lf 696403) (lf 696403)) (node (lf 1657386792662171752) (lf 6936723447322287325198) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10035389073414974177288) (lf 89620801110044) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 136351858458792) (lf 1008900880973791260) (lf 136351858458792) (lf 136351858458792)) (node (lf 1007643) (lf 1004403883113906214) (lf 1007643) (lf 1007643)) (node (lf 1144050661371822310) (lf 828752502127525924) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 123708011454623) (lf 10603446288) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028280) (lf 8264952079822667284510) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 738678308946083848) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 7674593222366639472676) (lf 3293443) (lf 3293443))) (node (node (lf 1417261) (lf 1008919572671741968) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 7600959377255090946100) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 1062937482385784844) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342661) (lf 7674692304856976687146) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 8781496956978144444472) (lf 1335429)) (node (lf 11611185293) (lf 14227767324) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465414) (lf 9371846814931498893376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 8560054939110678544396) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 98966985670672) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460787) (lf 131955220676686) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002017000365523092) (lf 122606285078542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 134149948997646) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 927831144039825438) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 1135012667535654940) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1004417078461595704) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 846770199171924010) (lf 2056315) (lf 2056315))) (node (node (lf 125906229502117) (lf 123151744991248) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9371954882630858309662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 97865662087176) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 7010609514903689986084) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 7674728343549600366652) (lf 4630585349)) (node (lf 7449600039) (lf 138549069316126) (lf 7449600039) (lf 7449600039)) (node (lf 1712209) (lf 9371954905720602493000) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 7674728317161321299980) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3020038157) (lf 13087637548) (lf 3020038157) (lf 3020038157)) (node (lf 9002857884217955877012) (lf 138555109113976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023635) (lf 14161182740) (lf 2023635) (lf 2023635)) (node (lf 139104664576213) (lf 7231871355800711905300) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671579275) (lf 1116999922052169780) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 1117009263874179100) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 1071979319612260414) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 1044936279357980728) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727112241189) (lf 927833887449874448) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 9150485872852442087464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 8781695088973470040072) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 8560054953404329705510) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3195253) (lf 127556100358206) (lf 1105927)) (node (lf 12148170899) (lf 113261241024556) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 9372081028500401651824) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 747685508603494414) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124955783) (lf 15033983072) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120705081) (lf 864783491727163420) (lf 8120705081) (lf 8120705081)) (node (lf 14564368585) (lf 1004393987374891044) (lf 14564368585) (lf 14564368585)) (node (lf 9150688575524852891828) (lf 9002857866071852417044) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 86441664369572064459407374) (lf 1135023667417153620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 8855193846986918133790) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 15973736558) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 13154648132) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11342749833) (lf 1144013269854748688) (lf 11342749833) (lf 11342749833)) (node (lf 128107132035269) (lf 9371756731943835041836) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 8707529812508821061644) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277117) (lf 8560172046994641551398) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9740205152082650513412) (lf 3441021) (lf 134155988795496) (lf 9740205152082650513412)) (node (lf 33538930286613) (lf 109964048269376) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 950350790235832332) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 93468018163726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 107215269134364) (lf 3422724115) (lf 3422724115)) (node (lf 12819341483) (lf 1144008871808172060) (lf 12819341483) (lf 12819341483)) (node (lf 1810635) (lf 1062965521677123622) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164280) (lf 936838893184614436) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 123158188531870) (lf 12885426192) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691421857) (lf 7600923336363444011038) (lf 106115691421857) (lf 106115691421857)) (node (lf 1597603) (lf 855771899257929736) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 6789167521225479897124) (lf 3178761) (lf 3178761))) (node (node (lf 33538124898317) (lf 1080980466318344208) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772278987) (lf 8855364995867386429492) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 6125057699778824273932) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375437) (lf 8707800044979138199594) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 104465953177656) (lf 1335431)) (node (lf 15906218125) (lf 16912449564) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644899552838074382) (lf 9371873836529263165504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389500973) (lf 97865930522636) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 123158389325840) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (node (lf 974931) (lf 1004403881503293454) (lf 974931) (lf 974931)) (node (lf 64329148440629) (lf 801728704534691860) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 116560313360516) (lf 1135014319085289502) (lf 116560313360516) (lf 116560313360516)) (node (lf 35738221912093) (lf 1008916274136809500) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241820701) (lf 1071979319209607224) (lf 6241820701) (lf 6241820701)) (node (lf 17114833147) (lf 1071950180540858410) (lf 17114833147) (lf 17114833147))) (node (node (lf 8412526037914533249156) (lf 139646432673808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276696404162) (lf 9298275992726942973982) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 7231970428395444469768) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 9002857874867945439268) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3244397) (lf 8707800054874742849596) (lf 4630814725)) (node (lf 1360147564766478350) (lf 105564391079976) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 5436465169) (lf 9372062995410194464846) (lf 5436465169) (lf 5436465169)) (node (lf 8523751535) (lf 8707800028486463782924) (lf 8523751535) (lf 8523751535))) (node (node (lf 9463480452) (lf 12886237248) (lf 9463480452) (lf 9463480452)) (node (lf 4228325415) (lf 774706000279355420) (lf 4228325415) (lf 4228325415)) (node (lf 2023623) (lf 122607493185586) (lf 2023623) (lf 2023623)) (node (lf 139104933028053) (lf 6789203541226405904404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 33537050976269) (lf 900827140743299136) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472877) (lf 1135030259721961500) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 1098994320709419076) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 882808891795603516) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31338833158153) (lf 1134999473395925008) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 8855392010868080934952) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 134149546344456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457321) (lf 7010591501604692099110) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 8707800059272789360708) (lf 10134560903)) (node (lf 1482805) (lf 136350985551916) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 1004392885984198664) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788341966) (lf 936836692953399310) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113260302033034) (lf 16644333688) (lf 113260302033034) (lf 113260302033034)) (node (lf 66524816023593) (lf 1080956277062172700) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 1004407181514620964) (lf 16711885001) (lf 16711885001)) (node (lf 8523817079) (lf 107762072190996) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014166282391) (lf 1135030264486920288) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117023) (lf 6641602572536254922782) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 6936606350433440595976) (lf 1925349) (lf 1925349)) (node (lf 1148555360443678942) (lf 1062977066146562152) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15637881001) (lf 1080969471201902608) (lf 15637881001) (lf 15637881001)) (node (lf 128106595131529) (lf 9150593961442522431532) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 765699906978791436) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440961) (lf 8781695105466144456742) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109960357789828) (lf 3359103) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 131954281152576) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 1004403881369075724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194345) (lf 8707709957593427836942) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403094675) (lf 116561319460892) (lf 10403094675) (lf 10403094675)) (node (lf 16845873323) (lf 954862082686615580) (lf 16845873323) (lf 16845873323)) (node (lf 2056415) (lf 1004407181917274154) (lf 2056415) (lf 2056415)) (node (lf 13872496542763149099064) (lf 11007164452) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1351843) (lf 15033171984) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 9371810767442782191646) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 10738532360) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 8707628904894762926116) (lf 3326217) (lf 3326217))) (node (node (lf 59927477723173) (lf 1144037459110920208) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315529797) (lf 9150593965840568942644) (lf 7315529797) (lf 7315529797)) (node (lf 7315742763) (lf 7674584201973245181964) (lf 7315742763) (lf 7315742763)) (node (lf 3490125) (lf 129753781469226) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 8781587028970692018232) (lf 1597579)) (node (lf 8707709974640019669132) (lf 98966650126366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 9298167925027583557696) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 7010609501709550452748) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7453250302387237781643) (lf 139648916504592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 139652204838996) (lf 134702591025317) (lf 134702591025317)) (node (lf 974871) (lf 14161133582) (lf 974871) (lf 974871)) (node (lf 66528305913909) (lf 1062937482922655764) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 188423) (lf 1080971124227833896) (lf 188423) (lf 188423)) (node (lf 68723570810925) (lf 1144024264971190300) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305045) (lf 950367286131720252) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 846774597218435122) (lf 17114816755) (lf 17114816755))) (node (node (lf 92370185240710) (lf 1008893184392282128) (lf 92370185240710) (lf 92370185240710)) (node (lf 1026937276495052932) (lf 8855247895680004816936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 103363220307976) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 8560226089090658467876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 8781695117560772362300) (lf 13221568645)) (node (lf 16174817449) (lf 123156577386536) (lf 16174817449) (lf 16174817449)) (node (lf 53331750412305) (lf 9372081013107238862932) (lf 53331750412305) (lf 53331750412305)) (node (lf 110621361578709332567834702) (lf 8707908114877520871436) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11543879812) (lf 13423370312) (lf 11543879812) (lf 11543879812)) (node (lf 11437512784544570687510) (lf 927828389891653660) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1777753) (lf 116012436684880) (lf 1777753) (lf 1777753)) (node (lf 136905641074869) (lf 7231952420594004721684) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020038606860) (lf 1116999922857476160) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 532543) (lf 1144046255204073500) (lf 532543) (lf 532543)) (node (lf 1585320401457315920) (lf 1071984269629177960) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139548161054703836) (lf 1098981673909780540) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10920940896786378440712) (lf 1116987273641295888) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333745161) (lf 9150593959243499175976) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642281) (lf 8707502790911056789516) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 7010609516003201613862) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3473785) (lf 130855037943876) (lf 11208351879)) (node (lf 64325255864371) (lf 109963242962996) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329751240) (lf 1044957718224109576) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856946257) (lf 6936714440123032567822) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898509) (lf 16912449603) (lf 44531361898509) (lf 44531361898509)) (node (lf 136902151184553) (lf 810742494416699420) (lf 136902151184553) (lf 136902151184553)) (node (lf 680011) (lf 1071979317867429924) (lf 680011) (lf 680011)) (node (lf 17114800375) (lf 134150351650836) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140627843104918) (lf 1144046259834699888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047702584) (lf 9150359766565317345310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 720654014831771656) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 15839002732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10994736873683535806474) (lf 1008916274136809488) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443769540) (lf 7822284277342989189172) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 855771899526365196) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 97867943788586) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438189188) (lf 3473791) (lf 109962438189188) (lf 109962438189188)) (node (lf 64324987297813) (lf 116561655005256) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 950373879980359692) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175145169) (lf 7674728318260832927758) (lf 16175145169) (lf 16175145169))) (node (node (lf 1220629) (lf 131954482479132) (lf 1220629) (lf 1220629)) (node (lf 12013887643) (lf 1135006070465789980) (lf 12013887643) (lf 12013887643)) (node (lf 1728667) (lf 14966669354) (lf 1728667) (lf 1728667)) (node (lf 136905641107641) (lf 936839992696242214) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351717) (lf 17046683664) (lf 1351717) (lf 1351717)) (node (lf 869299194305118368) (lf 9298086841542593069086) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 8781388844198808289288) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 8707664933691781955620) (lf 3244301) (lf 3244301))) (node (node (lf 12684992683) (lf 1144052852273938448) (lf 12684992683) (lf 12684992683)) (node (lf 12249124504285802479684) (lf 9372026952319524274228) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15906726091) (lf 6789149493632830849036) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 8707691962986127622194) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1106053) (lf 3424597) (lf 7010609525898806263864) (lf 1106053)) (node (lf 130303739125925) (lf 12885426204) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802430476) (lf 8855337980866691924032) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846250155) (lf 6936741460621285212172) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 4496523280) (lf 2885804043) (lf 2885804043)) (node (lf 101716973740181) (lf 139651399532616) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 1098994316951322636) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846348531) (lf 127552879132686) (lf 16846348531) (lf 16846348531))) (node (node (lf 117110136283283) (lf 810737553727979550) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004373065121946) (lf 1008911876090232860) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810525) (lf 14966734898) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 11141382182) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 99517413531813) (lf 105557411463184) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 9371900839435329765406) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 8781397851398063046664) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 8707691955289546227748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3195235) (lf 7231979464182001549372) (lf 872488965)) (node (lf 7449600043) (lf 123155906297886) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092566125297806) (lf 8855365006862502707272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007368016167084) (lf 9002857861673805905932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140957189) (lf 13087522846) (lf 1140957189) (lf 1140957189)) (node (lf 9002857885867424759972) (lf 136355548954736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023641) (lf 950362885400789012) (lf 2023641) (lf 2023641)) (node (lf 139104933028083) (lf 6936714443421567451156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080612379) (lf 954870335466537012) (lf 2080612379) (lf 2080612379)) (node (lf 12953559213) (lf 1144027563506122780) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 14161510460) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 11946688562) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 810740295393411088) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 8265006128515753967656) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 8560226073697495678984) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 129753378816036) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 134153036005436) (lf 13221666949)) (node (lf 131954281644200) (lf 98967589650476) (lf 131954281644200) (lf 131954281644200)) (node (lf 7584096337) (lf 9372063005305799114848) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735759) (lf 134149814779916) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5301739535) (lf 15033172003) (lf 5301739535) (lf 5301739535)) (node (lf 3825639465) (lf 1134993975837704220) (lf 3825639465) (lf 3825639465)) (node (lf 8120967257) (lf 1728672) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513108) (lf 7010609506107596963860) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 7379454321087469649950) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764448) (lf 15839420524) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139544861982818492) (lf 12751994942) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 15637749927) (lf 1008905279020367888) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035271) (lf 8264952087519248678956) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 6789068428839538032652) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 7674701309857208188966) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3375485) (lf 130855843250256) (lf 1122313)) (node (lf 64324987412517) (lf 136351522422836) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 1004380791624548364) (lf 1745107) (lf 1745107)) (node (lf 1657386792662171728) (lf 8781397854696597929998) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1225023080250851340) (lf 107212987154460) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 136352328261800) (lf 1080958476085461020) (lf 136352328261800) (lf 136352328261800)) (node (lf 104576584825608356753915930) (lf 950362886608748582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 846766900637040676) (lf 2039929) (lf 2039929))) (node (node (lf 12886220958) (lf 11274616848) (lf 12886220958) (lf 12886220958)) (node (lf 175926223011896) (lf 9150395795362336374814) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925315) (lf 747685508200841224) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 8560036937906308562980) (lf 3318163) (lf 3318163))) (node (node (lf 33538124898341) (lf 1080977167783411728) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 8855337974269622157364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 1071944681640542220) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408201) (lf 8707709972986590625834) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 9002857885863061717048) (lf 1597573)) (node (lf 15906218149) (lf 15033171996) (lf 15906218149) (lf 15906218149)) (node (lf 100948774286038799349235726) (lf 8265069192104676802624) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389533805) (lf 8707628891700623392780) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 107215269134352) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 136353267253326) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 1004392886386851854) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 738678309751390228) (lf 2007157) (lf 2007157))) (node (node (lf 116560313360530) (lf 954870333990141982) (lf 116560313360530) (lf 116560313360530)) (node (lf 35738221977645) (lf 1144019866924613660) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321693) (lf 1044957721445335096) (lf 6510321693) (lf 6510321693)) (node (lf 8523849851) (lf 882798996190953514) (lf 8523849851) (lf 8523849851))) (node (node (lf 6641602578041397330052) (lf 131948911755280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 9150666011339979096094) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 6936804508817045258248) (lf 16443613413) (lf 16443613413)) (node (lf 3293467) (lf 7674692301558441803812) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 8560172059089269456956) (lf 2483134469)) (node (lf 7449403407) (lf 139648580960286) (lf 7449403407) (lf 7449403407)) (node (lf 5436465225) (lf 9372062992111659581512) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399366828) (lf 8560172032700990390284) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3020136461) (lf 12080930868) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424645268) (lf 139654620758136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728663) (lf 14966489108) (lf 1728663) (lf 1728663)) (node (lf 139104664576181) (lf 8707610881700160389140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 1135023662652096540) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 14161526846) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675216444) (lf 1062950677867495480) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174537) (lf 1008898681950502928) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 9298059825442386935848) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 127552476479496) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 93469628776486) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3277173) (lf 129755123646526) (lf 1006706695)) (node (lf 16308936883) (lf 116559775957036) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 9372081032898448162936) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374758) (lf 765699907113009166) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 86871016292486) (lf 16107044899) (lf 86871016292486) (lf 86871016292486)) (node (lf 8120639529) (lf 900812289282998300) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 950357388916310052) (lf 16711885013) (lf 16711885013)) (node (lf 9298262528114529304756) (lf 103364025614356) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88521357615247) (lf 1144030866671910996) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 9150341752166807830558) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 16376291444) (lf 942183) (lf 942183)) (node (lf 14093884496544365527102) (lf 1044949473497514064) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637749925) (lf 900825483422728208) (lf 15637749925) (lf 15637749925)) (node (lf 114912455598217) (lf 8855392013067104190508) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 81373255860236) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 8560226090190170095654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111943) (lf 3473789) (lf 130857722298476) (lf 110512261111943)) (node (lf 64325524332597) (lf 113262583201856) (lf 64325524332597) (lf 64325524332597)) (node (lf 1744981) (lf 1004393985764278284) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 8781451897892126474254) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1812127763) (lf 109964249595932) (lf 1812127763) (lf 1812127763)) (node (lf 12685041835) (lf 864790088797028380) (lf 12685041835) (lf 12685041835)) (node (lf 2056413) (lf 1071979318001647654) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466033208) (lf 1044925284241702948) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15033958561) (lf 13422362640) (lf 15033958561) (lf 15033958561)) (node (lf 12953575609) (lf 7822284265248361283614) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 1044923083607834632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 6936741473815424745508) (lf 3211529) (lf 3211529))) (node (node (lf 59927477723179) (lf 1117009263874179088) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893197963) (lf 8265096207105371308084) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 6272631652368769122316) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391821) (lf 114360618450986) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 107764488110136) (lf 1597575)) (node (lf 103915460010125) (lf 17046683676) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967755) (lf 9150539929242110165056) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630956) (lf 7674674273965792755724) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 131954482479120) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 131955623329876) (lf 103916265447573) (lf 103916265447573)) (node (lf 778263) (lf 1004407180038225934) (lf 778263) (lf 778263)) (node (lf 68727597867093) (lf 828750302298963988) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237015) (lf 1144021518340046878) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 1080973869248479260) (lf 68723839311917) (lf 68723839311917)) (node (lf 1024093) (lf 1098994319904112696) (lf 1024093) (lf 1024093)) (node (lf 16980599027) (lf 1098971778305130538) (lf 16980599027) (lf 16980599027))) (node (node (lf 8412526040113556504708) (lf 756691601501437968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954873085387358340) (lf 9372062969021915398174) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 7674692286165279014920) (lf 16443547813) (lf 16443547813)) (node (lf 3473693) (lf 103365099356196) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 8781587031169715273788) (lf 9463472261)) (node (lf 12953428137) (lf 109962437656616) (lf 12953428137) (lf 12953428137)) (node (lf 53331750412361) (lf 9372081009808703979598) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 8781587004781436207116) (lf 7584211023) (lf 7584211023))) (node (node (lf 94567463469188) (lf 12885450816) (lf 94567463469188) (lf 94567463469188)) (node (lf 4228276263) (lf 810734797835190300) (lf 4228276263) (lf 4228276263)) (node (lf 1630359) (lf 122607895838776) (lf 1630359) (lf 1630359)) (node (lf 139104933028021) (lf 6936777493816350752788) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478020865789331144716) (lf 954870336271843392) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139100905971885) (lf 1144037459110920220) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738600517712) (lf 14161576004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527069) (lf 936852087324147772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57728185999397) (lf 1144006672784883728) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 9150539916047970631720) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 720654015100207116) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 7674674288259443916838) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3408249) (lf 114362363281476) (lf 11208302727)) (node (lf 33538930286643) (lf 138550008840236) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178595529) (lf 1004396184519131144) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 1071944681774759950) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113260302033030) (lf 16644595832) (lf 113260302033030) (lf 113260302033030)) (node (lf 106115288703145) (lf 1116985074618007580) (lf 106115288703145) (lf 106115288703145)) (node (lf 761931) (lf 950373881590972452) (lf 761931) (lf 761931)) (node (lf 991351) (lf 114359142055956) (lf 991351) (lf 991351))) (node (node (lf 105014166282383) (lf 1144037461594194016) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 7379472335485979164702) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 7231754255613330292744) (lf 1990885) (lf 1990885)) (node (lf 1148555360443547838) (lf 1099005863165591656) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15637749897) (lf 1116998268757737488) (lf 15637749897) (lf 15637749897)) (node (lf 128107668971721) (lf 9371954890327439704108) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803301) (lf 801728703997820940) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473729) (lf 127554489745446) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538661720085) (lf 136352327729216) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 950362884863918092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194321) (lf 103363622961166) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013707411) (lf 123151745048604) (lf 12013707411) (lf 12013707411)) (node (lf 12819259563) (lf 1008905279020367900) (lf 12819259563) (lf 12819259563)) (node (lf 1826971) (lf 1044957720505810986) (lf 1826971) (lf 1826971)) (node (lf 136905775554745) (lf 765703206855852070) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1368227) (lf 16107044880) (lf 1368227) (lf 1368227)) (node (lf 106115557171361) (lf 8855337962174994251806) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258181) (lf 6936714436824497684488) (lf 7047258181) (lf 7047258181)) (node (lf 3391755) (lf 93469494558756) (lf 3391755) (lf 3391755))) (node (node (lf 59926403915789) (lf 1117024657037197328) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436383245) (lf 9298167918430513791028) (lf 5436383245) (lf 5436383245)) (node (lf 7449960491) (lf 8560027917512914272268) (lf 7449960491) (lf 7449960491)) (node (lf 3359055) (lf 130853293113386) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 114361557975096) (lf 1335443)) (node (lf 4228210727) (lf 105563719991326) (lf 4228210727) (lf 4228210727)) (node (lf 131405532717199) (lf 9371954901322555981888) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 7231970430594467725324) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 139651063988240) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038938879508502) (lf 950349691261059092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329169461) (lf 1098966279941685268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671546515) (lf 1116999921246863400) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810909) (lf 1008919572671741980) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980386013) (lf 1062965523153518652) (lf 16980386013) (lf 16980386013)) (node (lf 17114816747) (lf 936846589766008882) (lf 17114816747) (lf 17114816747))) (node (node (lf 126455112851618) (lf 1080950779503951888) (lf 126455112851618) (lf 126455112851618)) (node (lf 1630279) (lf 9150395800859894513704) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 104462731952136) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 114360215797796) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 127555966140476) (lf 10000375941)) (node (lf 12886311080) (lf 131952670539816) (lf 12886311080) (lf 12886311080)) (node (lf 62127843434513) (lf 9150666047623862812768) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735787) (lf 127552744914956) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 13825761358) (lf 1171471) (lf 1171471)) (node (lf 11437512781245633052694) (lf 954849988058529820) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 6510288981) (lf 122609506451536) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 7674674278363839266836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663780156267462668) (lf 1135014321366990912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 1135043453861691420) (lf 4362592287) (lf 4362592287)) (node (lf 123709890896033) (lf 15570985064) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054703804) (lf 12617777212) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11342766245) (lf 1135001672419213328) (lf 11342766245) (lf 11342766245)) (node (lf 99135754527527676485877828) (lf 9298167911833444024360) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 8781289767206029213708) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 7674692302657953431590) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 134153572876356) (lf 13355835527)) (node (lf 33538661834789) (lf 113261777895476) (lf 33538661834789) (lf 33538661834789)) (node (lf 131955422773448) (lf 1062972116733624328) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856913489) (lf 7010501416418004992014) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898505) (lf 16913031292) (lf 44531361898505) (lf 44531361898505)) (node (lf 105565532881064) (lf 900814488306286620) (lf 105565532881064) (lf 105565532881064)) (node (lf 679963) (lf 14161313828) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 747687708834709540) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191210140627843104910) (lf 1135043458626453624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047702584) (lf 9371720695450234617886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 15973220462) (lf 3162371) (lf 3162371))) (node (node (lf 11611234443) (lf 1080973869248479248) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 8265006135112823734324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 882793497290637324) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195205) (lf 8707691958588081111082) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 123158724870216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 1004417075508805644) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 8560226076996030562318) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46731190509573) (lf 136352529055772) (lf 46731190509573) (lf 46731190509573)) (node (lf 16845791403) (lf 1144013269854748700) (lf 16845791403) (lf 16845791403)) (node (lf 2056395) (lf 950362887414054962) (lf 2056395) (lf 2056395)) (node (lf 136904835801273) (lf 1044926383753330726) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88253503491431971867082756) (lf 86863432089616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 8265096195010743402526) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 90169080578056) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 97867541135396) (lf 3293453) (lf 3293453))) (node (node (lf 11611234445) (lf 10603446300) (lf 11611234445) (lf 11611234445)) (node (lf 12249052440094292082700) (lf 9298276004821570879540) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 15906726059) (lf 6936723446222775697420) (lf 15906726059) (lf 15906726059)) (node (lf 3490127) (lf 101167015591986) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 1138821) (lf 3473749) (lf 7674692312553558081592) (lf 1138821)) (node (lf 130303739125901) (lf 13422362652) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 9150485886046581620800) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 7010528436916257636364) (lf 15772246187) (lf 15772246187))) (node (node (lf 80396297311661228071944203) (lf 13086457872) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702591025331) (lf 116562057658446) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 14161117196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 129751902421006) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 878307491057238046) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126003272882405530) (lf 1080969471201902620) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321749) (lf 950362887816708152) (lf 6510321749) (lf 6510321749)) (node (lf 1121531562716496056) (lf 801734202898137130) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 99517145063557) (lf 109955994845200) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 9150593953745941037086) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 91268592222216) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 9002839860469435924516) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 9002866895261339729980) (lf 1409359877)) (node (lf 7449436175) (lf 131951999451166) (lf 7449436175) (lf 7449436175)) (node (lf 8781650092566125265038) (lf 8855392028460266979400) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152620) (lf 103363488743436) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 24740957921293) (lf 13087604776) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424759956) (lf 138554572243056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777815) (lf 1062965520469164052) (lf 1777815) (lf 1777815)) (node (lf 136905641320661) (lf 9002749779680795328532) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10404098780955983101962) (lf 1008913530995081268) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16980123837) (lf 1008922871206674460) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 12617244732) (lf 1040479) (lf 1040479)) (node (lf 68727329366077) (lf 846777895753318456) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338833174565) (lf 864783491727163408) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 9150449844055423057960) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 8707800026287440527368) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 130852890460196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3539313) (lf 107764890763326) (lf 13221798021)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 9372081019704308629600) (lf 6510223377) (lf 6510223377)) (node (lf 140203773485263) (lf 9002677718788222386190) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5301854223) (lf 15033720928) (lf 5301854223) (lf 5301854223)) (node (lf 8120639541) (lf 1144001175226662940) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 1310815) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618513076) (lf 8707709960891962720276) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551960982613777399822) (lf 1008922877850550356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 7600815249972386922526) (lf 516127) (lf 516127)) (node (lf 1013431976714698912) (lf 15839518828) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2089087) (lf 936856485370658884) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160359) (lf 1080962874132037648) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 9150395803058917769260) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487591464) (lf 6936642381429482881036) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506487) (lf 8781505954281794551846) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 134154378182736) (lf 40134926016521)) (node (lf 64324987412501) (lf 138550545711156) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 950340894631034892) (lf 1728707) (lf 1728707)) (node (lf 1657386792662138960) (lf 91268994875406) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1225023080250851336) (lf 107213658325020) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1116998273120764072) (lf 1116987273641295900) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827037) (lf 1004407181648838694) (lf 1827037) (lf 1827037)) (node (lf 66528306077753) (lf 855774099891798052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15033704606) (lf 11543085072) (lf 15033704606) (lf 15033704606)) (node (lf 106115691421881) (lf 9297969747952281223198) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925283) (lf 765699906710355976) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8781397866791225835556) (lf 3350935) (lf 3350935))) (node (node (lf 24741897609229) (lf 1117005965339246608) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9150485879449511854132) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 1098966279404814348) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424585) (lf 103365502009386) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 103366441533496) (lf 1138823)) (node (lf 12684992653) (lf 16107044892) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929465358) (lf 8855365002464456196160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 93467883945996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 109964249595920) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 138552290541646) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 1004393985898496014) (lf 974937) (lf 974937)) (node (lf 68727597867123) (lf 747685509006147604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954862087049461892) (lf 1080971123556745246) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738221977629) (lf 927851479636181020) (lf 35738221977629) (lf 35738221977629)) (node (lf 761941) (lf 1062965522885083192) (lf 761941) (lf 761941)) (node (lf 8523833459) (lf 1044928582776586282) (lf 8523833459) (lf 8523833459))) (node (node (lf 8412526040113757855906) (lf 136347495137296) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 9298239963929923944478) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 8560117987306438590472) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 8560136017098110894116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 107764756545596) (lf 2483200005)) (node (lf 7449600015) (lf 94569274638376) (lf 7449600015) (lf 7449600015)) (node (lf 6510223439) (lf 8855446074954330406990) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 13087703092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228325427) (lf 139654889193596) (lf 4228325427) (lf 4228325427)) (node (lf 1827015) (lf 122606553661476) (lf 1827015) (lf 1827015)) (node (lf 134706483601589) (lf 91269397528596) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269907) (lf 1135014320561684532) (lf 1269907) (lf 1269907)) (node (lf 106115557138605) (lf 1080987063388209180) (lf 106115557138605) (lf 106115557138605)) (node (lf 2089183) (lf 14966833214) (lf 2089183) (lf 2089183)) (node (lf 14020088513050138345532) (lf 1098979474886524984) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57728185999399) (lf 1080956277062172688) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 9371846801737359360040) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 129751499767816) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 97867675353126) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 130854635290686) (lf 2617319431)) (node (lf 16308920467) (lf 123156845821996) (lf 16308920467) (lf 16308920467)) (node (lf 62127843385361) (lf 1004379691844468744) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796814) (lf 846764700405825550) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394254614662) (lf 16107044931) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023605) (lf 927833887449874460) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272265) (lf 1004403882979688484) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040562678857908) (lf 9002866873271107174420) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014166282395) (lf 1080987068958376032) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575583) (lf 9297915704756752678942) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 5239505895649074839560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884494345342271550) (lf 1062963872007028816) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 128104447385737) (lf 927847081589604368) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 9150539918246993887276) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 738678309214519308) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375425) (lf 114360350015526) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261111941) (lf 3506557) (lf 134156257230956) (lf 110512261111941)) (node (lf 31339638464533) (lf 116561118134336) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 950357387305697292) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194349) (lf 8781478919489890746382) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422740499) (lf 113260637044764) (lf 3422740499) (lf 3422740499)) (node (lf 12685041819) (lf 900818886352863260) (lf 12685041819) (lf 12685041819)) (node (lf 1810587) (lf 14966636582) (lf 1810587) (lf 1810587)) (node (lf 113643491687329514818043960) (lf 1062939682751217700) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 303139) (lf 13825064976) (lf 303139) (lf 303139)) (node (lf 106115691389089) (lf 8265006123018195828766) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 1062937482117349384) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 7010528450110397169700) (lf 3227913) (lf 3227913))) (node (node (lf 59926403964941) (lf 1135023662652096528) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053955576127045770) (lf 8855392017465150701620) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052578913616040) (lf 6789140486433576091660) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440973) (lf 8707908131370195288106) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 8560226100085774745656) (lf 1204363)) (node (lf 130304812884133) (lf 92369580261406) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 9298113881832055013440) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091627) (lf 8707691942095406694412) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 136352529055760) (lf 11476885643) (lf 11476885643)) (node (lf 134702859493557) (lf 136353669906516) (lf 134702859493557) (lf 134702859493557)) (node (lf 974919) (lf 1044957718626762766) (lf 974919) (lf 974919)) (node (lf 68727597867061) (lf 846764700808478740) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 188435) (lf 810740302842593320) (lf 188435) (lf 188435)) (node (lf 68723839311901) (lf 1117002666804314140) (lf 68723839311901) (lf 68723839311901)) (node (lf 761885) (lf 14161477688) (lf 761885) (lf 761885)) (node (lf 16980599019) (lf 11409817642) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368103) (lf 864777994168942608) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 9372080983420424912926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 8560136001704948105224) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 8781505953182282924068) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 114361826410556) (lf 10000343173)) (node (lf 16174653609) (lf 113260972589096) (lf 16174653609) (lf 16174653609)) (node (lf 44535523123217) (lf 9298167936022699835476) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523735143) (lf 9002947933666353479692) (lf 8523735143) (lf 8523735143))) (node (node (lf 11543879818) (lf 13087801408) (lf 11543879818) (lf 11543879818)) (node (lf 11437260579666500304918) (lf 864777994168942620) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 2023575) (lf 122608298491966) (lf 2023575) (lf 2023575)) (node (lf 136905641205973) (lf 97866467393556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164980977407000588) (lf 1008913531800387648) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1135012671898681516) (lf 1117024657037197340) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348696) (lf 1044957723055947856) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527037) (lf 1044938478381236284) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112224777) (lf 810742494416699408) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9371900844932887904296) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243881) (lf 6051171644292049518604) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244331) (lf 8560118003799113007142) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 127556503011396) (lf 13355786375)) (node (lf 31339638579237) (lf 139649520484396) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353743) (lf 1004403881100640264) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 10738581518) (lf 1974385) (lf 1974385))) (node (node (lf 927828394254614662) (lf 16912449571) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136902151184565) (lf 1134999473395925020) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007709) (lf 1004417077119418404) (lf 1007709) (lf 1007709)) (node (lf 1040503) (lf 9003074038853966594068) (lf 1040503) (lf 1040503))) (node (node (lf 105014031999119) (lf 1144037463741677664) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650863194270) (lf 8264916051025648255006) (lf 139650863194270) (lf 139650863194270)) (node (lf 1876163) (lf 7674476113383164837896) (lf 1876163) (lf 1876163)) (node (lf 1148555359906676926) (lf 15570567272) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8560118005452542083208) (lf 1135012667535654928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311039013001) (lf 9372062976718496792620) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 828750301762093068) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506497) (lf 129753513033766) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900812293645844612) (lf 3408255) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64325524299813) (lf 138551351017536) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 1004407179904008204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177961) (lf 8781505941087655018510) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 123151745310748) (lf 12013723795) (lf 12013723795)) (node (lf 12819194011) (lf 1080962874132037660) (lf 12819194011) (lf 12819194011)) (node (lf 1728715) (lf 1071979318270083114) (lf 1728715) (lf 1728715)) (node (lf 136905775456441) (lf 801732003874881574) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400995) (lf 16643981328) (lf 1400995) (lf 1400995)) (node (lf 12953559201) (lf 9150485867354883948574) (lf 12953559201) (lf 12953559201)) (node (lf 7047258149) (lf 7231862342004387381256) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 6789203550022498926628) (lf 3178765) (lf 3178765))) (node (node (lf 59927477723149) (lf 1144046255204073488) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315529741) (lf 9371954894725486215220) (lf 7315529741) (lf 7315529741)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235)) (node (lf 3408207) (lf 134151828045866) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 127555697705016) (lf 1597587)) (node (lf 2886000655) (lf 109961766567966) (lf 2886000655) (lf 2886000655)) (node (lf 131405532684431) (lf 9298239982621621616704) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091565) (lf 7674692288364302270476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15944059559947) (lf 1335324) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702859460773) (lf 136354475212896) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777875) (lf 950350790772703252) (lf 1777875) (lf 1777875)) (node (lf 112434676557187077582389300) (lf 10738630676) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671546503) (lf 1144006675268616232) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 1080977167783411740) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353237) (lf 1071979319478042684) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 1044932980823097394) (lf 2089211) (lf 2089211))) (node (node (lf 1035920284480454790) (lf 1116979577059786768) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302198343) (lf 9297969753449839362088) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 8707908128071660404772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3441009) (lf 8781713131959281877052) (lf 11074117765)) (node (lf 16107536552) (lf 136350717116456) (lf 16107536552) (lf 16107536552)) (node (lf 6510223433) (lf 9298240000213807661152) (lf 6510223433) (lf 6510223433)) (node (lf 132507192090831) (lf 9003074034455920082956) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1140973579) (lf 13826023502) (lf 1140973579) (lf 1140973579)) (node (lf 11437512784544570589206) (lf 1008893184392282140) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 5973385289) (lf 129756533358700) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461493) (lf 8707691946493453205524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038557708) (lf 1144021520621748288) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8523358271) (lf 1144050653250650140) (lf 8523358271) (lf 8523358271)) (node (lf 123709622460577) (lf 15571083368) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054572732) (lf 1044939577892864062) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 101716168335525) (lf 1144008871808172048) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 9371954888128416448552) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 78074720927756) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506485) (lf 8560136018197622521894) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 8707908152260916215888) (lf 11208417415)) (node (lf 33538661834773) (lf 116560312827956) (lf 33538661834773) (lf 33538661834773)) (node (lf 131956429430990) (lf 1071979315988381704) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695761) (lf 8707601871202370748430) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 17046986878) (lf 44531361882121) (lf 44531361882121)) (node (lf 1116998273120764072) (lf 927836086473162780) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1007691) (lf 14966620196) (lf 1007691) (lf 1007691)) (node (lf 17114783987) (lf 765702107344224292) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140627843072142) (lf 1144052856904466556) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047702584) (lf 7600869293167915466782) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 78074452492296) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 16375873652) (lf 3252619) (lf 3252619))) (node (node (lf 15772000427) (lf 1117002666804314128) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 9150449850652492824628) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 936836692819181580) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227973) (lf 101166478721066) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593222676) (lf 131954818023496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206549) (lf 1044957718492545036) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 8707800029585975410702) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 138551552344092) (lf 46732801187861) (lf 46732801187861)) (node (lf 855787295240175770) (lf 900825483422728220) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1663131) (lf 950367285460631602) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933528) (lf 1062940782262845478) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274378863047984037892) (lf 92361661317136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 8855392005370522796062) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 6789149491433807593480) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 6936804524210208047140) (lf 3375377) (lf 3375377))) (node (node (lf 15906218155) (lf 11274616860) (lf 15906218155) (lf 15906218155)) (node (lf 12249124497688330010636) (lf 9372062981116543303732) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16846282987) (lf 8560036924712169029644) (lf 16846282987) (lf 16846282987)) (node (lf 3539279) (lf 103366038880306) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 1204357) (lf 3490133) (lf 8560136028093227171896) (lf 1204357)) (node (lf 12684992677) (lf 13825064988) (lf 12684992677) (lf 12684992677)) (node (lf 61028331806735) (lf 9298059838636526469184) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 7674611223571009454092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 107213658325008) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995749) (lf 123159127523406) (lf 103915996995749) (lf 103915996995749)) (node (lf 9002984002601856041108) (lf 14966423564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 130851414065166) (lf 16846315699) (lf 16846315699))) (node (node (lf 98966046916740) (lf 900827138461597726) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004372394033306) (lf 1116998268757737500) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 794717) (lf 950367285863284792) (lf 794717) (lf 794717)) (node (lf 1121530463204868280) (lf 828755800662409258) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 125906229469349) (lf 113254932381712) (lf 125906229469349) (lf 125906229469349)) (node (lf 5704851525) (lf 9298167906335885885470) (lf 5704851525) (lf 5704851525)) (node (lf 15638241477) (lf 7231889363602151653384) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 101166076067876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 104466221613116) (lf 2483101701)) (node (lf 4228177935) (lf 136350046027806) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092016033906830) (lf 8855446071655795523656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399415980) (lf 104463000387596) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1946296333) (lf 11544059948) (lf 1946296333) (lf 1946296333)) (node (lf 9002839869819446395028) (lf 139654083887216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728711) (lf 1098994317488193556) (lf 1728711) (lf 1728711)) (node (lf 136905641320629) (lf 90169885884436) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671579283) (lf 1116991674574110772) (lf 10671579283) (lf 10671579283)) (node (lf 12685058221) (lf 1080980466318344220) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 14966816828) (lf 778271) (lf 778271)) (node (lf 14020088513050675347548) (lf 936849888300892216) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 22542605918217) (lf 900812289282998288) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 9298023796645367906344) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 114358336749576) (lf 16577847527) (lf 16577847527)) (node (lf 3195173) (lf 134151425392676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3178869) (lf 114361960628286) (lf 7231862348606289805445)) (node (lf 11289920812058490978322) (lf 109962706092076) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 7583965201) (lf 9372063014101892137072) (lf 7583965201) (lf 7583965201)) (node (lf 140203773452495) (lf 738678309348737038) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113810124955787) (lf 15033172035) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362543145) (lf 810740295393411100) (lf 4362543145) (lf 4362543145)) (node (lf 15101272277) (lf 1826976) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618382004) (lf 8781496937186935144468) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551960982613777367054) (lf 1117009268907638868) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1040447) (lf 8264898036627138740254) (lf 1040447) (lf 1040447)) (node (lf 1013431976446263456) (lf 15973638254) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884496544902529118) (lf 1062957274937262148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416524453) (lf 1116991671687872528) (lf 12416524453) (lf 12416524453)) (node (lf 119311039013061) (lf 9297969755648862617644) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205353373736) (lf 8559955859918876213260) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522871) (lf 104464745218086) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 129757942218856) (lf 79791760605864921497911300)) (node (lf 33538930286629) (lf 139650057355316) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990867) (lf 116009215295500) (lf 1990867) (lf 1990867)) (node (lf 1657386792527921232) (lf 8707628892800135020558) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1225023080250834952) (lf 105564055535644) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819341491) (lf 1135001672419213340) (lf 12819341491) (lf 12819341491)) (node (lf 1810643) (lf 1044957720237375526) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 882795697656070180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123158188531870) (lf 12080021520) (lf 123158188531870) (lf 123158188531870)) (node (lf 12953575613) (lf 7379562407478526738462) (lf 12953575613) (lf 12953575613)) (node (lf 1990851) (lf 846764700003172360) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795))) (node (node (lf 59926403964965) (lf 1135020364117164048) (lf 59926403964965) (lf 59926403964965)) (node (lf 647243) (lf 8265069185507607035956) (lf 647243) (lf 647243)) (node (lf 8855486620552901755048) (lf 10738565132) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457353) (lf 107763548586026) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 7674701319752812838968) (lf 1204359)) (node (lf 15906349229) (lf 16643981340) (lf 15906349229) (lf 15906349229)) (node (lf 100949364644900102929432590) (lf 9298086860234290741312) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194605) (lf 8560090967907697573900) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403045515) (lf 123156241842192) (lf 10403045515) (lf 10403045515)) (node (lf 134702322573461) (lf 139651802185806) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 1004396184921784334) (lf 729111) (lf 729111)) (node (lf 66528306159701) (lf 765699907515662356) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954862087049461892) (lf 1134996726899245086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723839311925) (lf 954873077803057180) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369941) (lf 1062972119954849848) (lf 8389369941) (lf 8389369941)) (node (lf 8523833451) (lf 1062942981286101034) (lf 8523833451) (lf 8523833451))) (node (node (lf 8412490009117514285188) (lf 138546786828304) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907571875973) (lf 9372026940224896368670) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 101164197019656) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 8707709969688055742500) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3178861) (lf 8560226102284798001212) (lf 4630683653)) (node (lf 1360147564766511118) (lf 98967321215016) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 7583965263) (lf 9371954909019137376334) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 8560226075896518934540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 94567463469188) (lf 12885426211) (lf 94567463469188) (lf 94567463469188)) (node (lf 3825623079) (lf 756691601501437980) (lf 3825623079) (lf 3825623079)) (node (lf 2023647) (lf 122606956314666) (lf 2023647) (lf 2023647)) (node (lf 139104933028069) (lf 93468420816916) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269899) (lf 1144013272338382900) (lf 1269899) (lf 1269899)) (node (lf 139101174472885) (lf 1117015860944044060) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826975) (lf 1062965523690389572) (lf 1826975) (lf 1826975)) (node (lf 14020088509751603462204) (lf 12349341752) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 57727112241161) (lf 1116985074618007568) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8265096200508301541416) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 130851011411976) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 6936804525309719674918) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 134153170223166) (lf 9597689991)) (node (lf 1089970077883973778) (lf 131952938975276) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62128917192721) (lf 1004380791356112904) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374734) (lf 855771899660582926) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113259295359110) (lf 16107724912) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279119913) (lf 1008898681950502940) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711950553) (lf 950362886474530852) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 7674728321559367811092) (lf 2023543) (lf 2023543))) (node (node (lf 88521357582479) (lf 1117015865977405536) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 9371702681051725103134) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 720652915320127496) (lf 1892581) (lf 1892581)) (node (lf 115457101795695841518534718) (lf 13959954512) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416524425) (lf 1008911876090232848) (lf 12416524425) (lf 12416524425)) (node (lf 119310502109321) (lf 8855446056262632734764) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915945) (lf 747685508469276684) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408193) (lf 8707908129171172032550) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368171745412) (lf 3539325) (lf 134156391448686) (lf 92368171745412)) (node (lf 64325255864357) (lf 123158187999296) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 950360685840629772) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 101164599672846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 116559171977244) (lf 10134659219) (lf 10134659219)) (node (lf 12684976283) (lf 927840484519739420) (lf 12684976283) (lf 12684976283)) (node (lf 1827019) (lf 1004403883382341674) (lf 1827019) (lf 1827019)) (node (lf 13872496543862660726840) (lf 1098968479770247204) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 352291) (lf 14227767312) (lf 352291) (lf 352291)) (node (lf 12953575585) (lf 9298023791147809767454) (lf 12953575585) (lf 12953575585)) (node (lf 7315726437) (lf 1098966279136378888) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 7674611236765148987428) (lf 3293449) (lf 3293449))) (node (node (lf 33538124849165) (lf 1080987063388209168) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315480589) (lf 9298113875234985246772) (lf 7315480589) (lf 7315480589)) (node (lf 7449976939) (lf 6936714439023520940044) (lf 7449976939) (lf 7449976939)) (node (lf 3457357) (lf 9003074050948594499626) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 8707800052675719594040) (lf 1335435)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967751) (lf 8855446067257749012544) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873069) (lf 101164465455116) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 138551552344080) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 138552693194836) (lf 101716973625493) (lf 101716973625493)) (node (lf 581655) (lf 1071979316391034894) (lf 581655) (lf 581655)) (node (lf 66528306045013) (lf 1044923084413141012) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 253975) (lf 1008913530189774888) (lf 253975) (lf 253975)) (node (lf 33538661785629) (lf 1135017065582231580) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389369885) (lf 1004407183125233724) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 828760198708920370) (lf 2072827) (lf 2072827))) (node (node (lf 335911) (lf 900806791724777488) (lf 335911) (lf 335911)) (node (lf 8412670170696942895236) (lf 8264952085320225423400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 9002857859474782650376) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522845) (lf 104464611000356) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 8707908141265799938108) (lf 11074084997)) (node (lf 16174817453) (lf 116559507521576) (lf 16174817453) (lf 16174817453)) (node (lf 62128917192783) (lf 9371954912317672259668) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 114358605185036) (lf 8523735119) (lf 8523735119))) (node (node (lf 94567463469188) (lf 13423108168) (lf 94567463469188) (lf 94567463469188)) (node (lf 11437512784544570687526) (lf 900806791724777500) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 9076798002143725928598) (lf 116011631378500) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641205941) (lf 6936804515414115024916) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164998020038606868) (lf 1080971125838446656) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 1135039055815114780) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1062977070374420584) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664395965) (lf 1062952876890751036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57728185999369) (lf 1080958476085461008) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 8855446054063609479208) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 6936615359831718608908) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 101166210285606) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134610055) (lf 3449251) (lf 129755526299716) (lf 10134610055)) (node (lf 31339638579221) (lf 105565196386356) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353737) (lf 1004417075240370184) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 6125057700878335901710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 16912769148) (lf 9346855575561) (lf 9346855575561)) (node (lf 136901614280873) (lf 1144006672784883740) (lf 136901614280873) (lf 136901614280873)) (node (lf 761883) (lf 1044957720103157796) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 130851816718356) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191075032088930599054) (lf 1135039060579942512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 8855211861385427648542) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 76974940848136) (lf 1876131) (lf 1876131)) (node (lf 1148553160883421374) (lf 1099008062188847212) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1400875) (lf 927851479636181008) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 7379562419573154644020) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 846764700271607820) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522881) (lf 134151559610406) (lf 3522881) (lf 3522881)))) (node (node (node (lf 109962438189190) (lf 3441023) (lf 109962438189190) (lf 109962438189190)) (node (lf 64325524299797) (lf 139650862661696) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726246480931749908) (lf 950367282910494732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177937) (lf 104463134605326) (lf 16175177937) (lf 16175177937))) (node (node (lf 7748434236364146507923) (lf 123158389325852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845889707) (lf 1116991671687872540) (lf 16845889707) (lf 16845889707)) (node (lf 2056403) (lf 14161362986) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 828753601639153702) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1466531) (lf 16912449552) (lf 1466531) (lf 1466531)) (node (lf 12953526433) (lf 9150512888952648220702) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 6936777502612443775012) (lf 3195149) (lf 3195149))) (node (node (lf 11611234469) (lf 1144050653250650128) (lf 11611234469) (lf 11611234469)) (node (lf 7315431437) (lf 9150666023434607001652) (lf 7315431437) (lf 7315431437)) (node (lf 16846266603) (lf 90169349013516) (lf 16846266603) (lf 16846266603)) (node (lf 3440975) (lf 6936804531906789441586) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 129754720993336) (lf 7158066364012550996100)) (node (lf 7449436199) (lf 113260301500446) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092566125297862) (lf 9298276011418640646208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 8560136003903971360780) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957195) (lf 1597468) (lf 1140957195) (lf 1140957195)) (node (lf 134702322458773) (lf 138553498501216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 950357387842568212) (lf 1827033) (lf 1827033)) (node (lf 112434676543674628493180980) (lf 6567779561946705330196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86871553228934) (lf 1080971124496269356) (lf 86871553228934) (lf 86871553228934)) (node (lf 11658900736126696718380) (lf 1117005965339246620) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 138553499295956) (lf 1098994320172548156) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056435) (lf 1062947379332612146) (lf 2056435) (lf 2056435))) (node (node (lf 1035920284480454790) (lf 1134993975837704208) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893181639) (lf 9371756729744811786280) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 8560172030501967134728) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 8781695104366632828964) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 129754989428796) (lf 13221601413)) (node (lf 16107700396) (lf 138549740404776) (lf 16107700396) (lf 16107700396)) (node (lf 7583965257) (lf 9372026976508780085344) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735783) (lf 129751768203276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080514063) (lf 14228414548) (lf 2080514063) (lf 2080514063)) (node (lf 1515577) (lf 1080950779503951900) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 130856850292846) (lf 8120901717) (lf 8120901717)) (node (lf 139104664330421) (lf 9002839851673342902292) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1144052852273938460) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 1071986468652433516) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548160517701820) (lf 1062953976402378814) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416524455) (lf 864790088797028368) (lf 12416524455) (lf 12416524455)) (node (lf 114912455614661) (lf 9372026945722454507560) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820840) (lf 720657313635139596) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522869) (lf 8781496947082539794470) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 127557308317776) (lf 13356032135)) (node (lf 64325524299827) (lf 123157382692916) (lf 64325524299827) (lf 64325524299827)) (node (lf 131956429430984) (lf 14161084424) (lf 131956429430984) (lf 131956429430984)) (node (lf 13577312605488510992464) (lf 6272640660667535507470) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1224988445433233416) (lf 17047249022) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136352328261812) (lf 954857684640038940) (lf 136352328261812) (lf 136352328261812)) (node (lf 614427) (lf 1004396186532397094) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 801730904363253796) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140077751713934) (lf 229392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 7822230222052832739358) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 81372987424776) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 7010510435711887654948) (lf 3285391) (lf 3285391))) (node (node (lf 1053936882281627786) (lf 1135017065582231568) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 9298023803242437673012) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 1044923083876270092) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260741) (lf 7010609518202224869418) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1812045835) (lf 1597456) (lf 1812045835) (lf 1812045835)) (node (lf 103916265447603) (lf 136352864600136) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704470204565) (lf 1062965519932293132) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 9002947934765865107470) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645083369476) (lf 139651063988252) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126004373065187498) (lf 927847081589604380) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056347) (lf 1062965522482430002) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933496) (lf 1071947981517602854) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274414891845003001860) (lf 94560953008144) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 9150539910550412492830) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 6936723444023752441864) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 7674674287159932289060) (lf 3408145) (lf 3408145))) (node (node (lf 103915460059301) (lf 11543085084) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285802479628) (lf 9372080995515052818484) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040943819) (lf 91268860657676) (lf 16040943819) (lf 16040943819)) (node (lf 3375445) (lf 129754318340146) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p35043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47667928f3904de3b8a8ebc3470e91475627f873ca3a709d47bd51d190ae1f0a8e7c60b20d9473636d86d70ad5472e8489180a26f44dc0a151c990ce219439651c78e160c548bd51c58a36470e38b873ca3831f343ea8873103a1e6440d814309ae14d28bdc33d22f64612899d13310e146fe321841ea37b14b41a8815909fe1d4a8ccd1990f3146ee20c864c8e331c6c38c856aa323119c38c86888f13118c3c447a18f4246441af51b98a5a1c741a98758a36f118c24251b58faa450c0a251b388c612028d8c81d103546be2fa8669222d46b6288912c80f304741d184b680ef01dc0018078a357146c39e514b8ba6452a8d4c527017e051a8d3c0b5014e38928d2c48f0a69468e35386b70ad5467e36c852d0d461abc388919ea2a311848a851a1862a3cea8cfc751233b18ec31f856aa337148483f881310e61e6483d515b8a4a456a8ccc8731025456e29a881310e61e64438915aa2ff14a48bf47c78fb21f1a8cbd07f232b0d748c9c81b232320743ea518f89a2176c382515da2ba20028c6c813231721cc4385189862a44ba8c3c70b230b149436a833d0e91460e095852f21060c0408d824ea303149436a83490e9145fe26585190a8545f63a4917b90e221cc8bcc7cd06b945de318874aa2eb1b5419e915ea2e71b548af51718a52454a8b7c39f07c145b6852872aa2d7219c432516990d2200c23a516790021f8e43387e29007215c40151658a2245828b1c0a70279458623084bb08ea171c83f515f8a4a1c2c897874910ca45764338874a2b7050c24c8748a2b31e6443988130a69455e38e86d922ab14b41a78752a2a7133c8a0515188ea200c42b8791026d453e2cf8750a29b1cac29a90a5a14a21928a5c6d90a5a17242b5871b0c761d428a4c4e10e55451e345872aa28b1a8c357856aa28720743d0478f90ce1e3a8a0c51b0a8544fe25a8700a27b1bac89dc81b103a216a89cc33b210e44de1ae91358f3244ce43987cca26314b436c8752a25f1c2c395512d8246421c09b912b8f3221cc3c6462b8a5218aa894c6d9224f1ae4892c4cb0e0105f6018817ca2470fac84b51218116432a2d7c5af0b5a12da88fc6010c9544768808681003a15aa0cfc1730b5e067a88dc03b016d44662c285e4a22f160c31251158e6a162c31440b98b161cf205ac0b5000a02e2866c5ab0c0243340d051138cea160c2d281c30bc944462c886c4a21f17d410c510d8b4a070c4194b438196015c25b47c98942128c5a1431f8f560c7c41b87c8a217167c32551098a321212883c4d10bc21c0a882c09103bd440e00180caa20305dc1428681049d43fe1d083e0a1fb1cd419a50fb8b3a170a87cc36b048143d632b90f4905f195c41750f786f611bc1c450f58bde184a879c4c9096d1c1e021847f021d067e02f819e8bff010c2ff46ff8dfe128c38350f18bea188a877c12f025a007a3bbc8610eed43b62b0864a8eb71d6c00050eb825a0c02874c58f0c45439e4248861105121360b880410536064a3b1c763109920be2f785990c261534417885f10411cee39d84eb0e850e661bf8398a1cb167c2f250e38fbe212e41b884a8ebf03a43ef875f0f0e03fa870c171007a084c0c5483380b206723b2c7651065437e0b880450b2a064286ec62121b717dc2fc8500a1b305c42c986810326001c12750cf837605c486c818f0a9e154486750d9800600140ce855903bd435e2fd81dea1ab0dfc02285950729434e1bf80450b2a0e5a3c4c4cb090d1d8e3b187888f67217c3d950d18bf61892867c19d219b00340ef477b90221dea3eec84f0fb920c60b880450b2a063a412c8310f53213c3d4475d8eba20942a650cb8c02077a315c519098e1502313c6270aa218aa864c77d218f21cc3cc50c58b1a1ce2069c49b0f3a215c40540d181a2003406950c38d020a3436449d793ae110421f842b13c5275e86189db085e275a861c4470862308a860d06920da195c83750bf812e140285ec56b0c82189285dc6d10dde2dd61b0885510ae1f425a1c5290a7a1d4427d841e8bdb17b45a18b750b722dca3f3c8410fcd42e650e8a250b6e289a2f6c5ed169616dc5a445ed8b7616f45c545eb8bda153c2f550b78a52118c26384b6a16b14a42678542a13314ac84c50b3811607ec05750b18c021932301c60303bd1a0e25b85010d0615ac38d86e08e3f1c8438f856a87c7423c0af81298252007a1eec3e309420f722ffc37f08fe16441cc45fd8bfe17f428050af87d214042fe8426a15b030c50f45c7902a171643388008a93171c2a485c4a157200c42b8790a153142c09a8533214f1e3c852c8671029428e18682cd06b142861f383fa9dcf071c773509f838e37323fdc17102e607523b3c7670ff54276266852908a2425c274853ea1371334228839f212e426c1f083e90b3e177c32544938932124c3a4509b8a52114484cc39f0849425e1cf852908a2108284ac71d0ea9194638b87408c9f19442ac864ea1271d24848c7a1103a21ea17fc6050a010bf617f84ff05f9423e08d812702bd42362c285e2a117111c844c0a701c5421e29381232101421630c861f0ad5420e0958158a1030cec83d46598cb6196481b507f8a4212ec2828534a0fb29cc1608a62a0f7045c0a150798a0e11141fd40898112023428050778aca15440208192a0eb03cc127507382da05f2838c03b0161) (ReplayFast.packedGroup 6 0x1fbe42087ee8f0321043c047b190821ec224dc8570935203642b88548ee7219c3b9408590ce02123f5c8670fd5138e43984e28f6f21cc3db47cb8f9620b23f0c7cb0fc1049640881248edf20443b74787906e1e1a2a6c85f0a991d6e42f875a9017217c41a454d904215323c5c8230a99138e40684e28ee7203c271449b9016126a092c78b024902163b98084a5cb045c0a1c527028514ce2908532a5c70a1434092e181ea093a3a6c5250e99492628e9248a29f14b48a751418a5a4502882c175220920ce0b98832a24305d489050c38b26430a86cc28d21b1180e0ba8602a12b14b484a419382e2064a0c8c17103210e461bf8390872f0dfc1cb468988ce1a2207bc46901ed06360b8818c831f05c40c7418b82e2062a0d0c1730341151629485448a8714a42a145418a52150229fc5290a7d06760b9819c833705cc0cd419982e60662244c4630911120e2318482890f118c24343ed87060fb21c9c37f07250e561bf8394884314ac21045478a52151a1d4c3810751077e0ba81de884714ac211441f8a56107a212c52b0849109e29584268eb314b43ac47518a5a1d423aac52d0ea9093e0bb824ea0eb05dc83a415d8a5e05720abc52f02ad420e297908282b314bc0ac415b8a5e056a3a9c52d0ea51d5e2968756a5bf1c4489851918dba4642886c1732219433e0fb90cea11f14bc84752dd807201ba0afc52f02bd4b6e1d084b6a5b3110c3059060a5af050426f840aa5ab189c969c60b1eb14b46007810ca59f1344966c5db0df94b2e90b86eaa59300cc0374d7d832e35f2963c55b0bc9492623186bb2491453e36f914ea58b1aec354919ca587185490a47438c361af43a152c18a560e7c25b52bf84e209e47be51698d3645a295ec52909a2115c2a352b38d364aca95dc86d0fe320743f8516988c2145c18d9168a573201c43648018d161bfa3f1c39d21420ef43f187ea8a6b12f42908535102a219c4009218a2d31cac07e9168a56f065c7e046a78e021c14353914aa56b16e493552b38a2e0c6c8a852b18a4214d2957c12323e94ab616592ab8da61baa954c34b21254a9e3058726a54b048c8e5522d8da21c2c28b831b0d2a48b439552a390a61b9a950c347048d4a7e14982daa3c705c48f1529d8d661c0294dd13306c14a6638a87130ad51f9642b87e4a4df49bc37f52978c364a5a3cbc7d90f2d4a5e30a856aa52b0ce41b052938a364832948c6ef10a221c6439852510e21d22947c52922814a361638362a51744ec377515ba2b6123c2469092a513029c6ee447388c211ca943c0a702714a1609f91538a52058c8a9448189020e2c31252838a52058c2a152258a4e4892940c78f0f9d1f0e3ce88570f86491293fc5f5242949f605380e6a0ab0e1c82a527b8fe61df2919c515246549e6333885510ae20f293bc0f9090b132c242527582e20a8a8a8c0fd22a1420628581232101456636c8700a103149c8ac9080a4e703f409b526d854649b4152476184ca097c09b4001800220443b05271858e0d823ccc81310e61e6484350cb82ea432a937c6690e7541ee293834920f549b6020818ea4d71b4c16586eea4cb142c091852724ca49a6409926790e61e648fac52723e949962618534a37f0e7c8df51638f1e1dfa6c1c51522c5201e40e88068f0b1f643c24d799b5235e40d48d828fe721cc3f952638e2e0ca4359873ca4c300d4037525d8a4a1b4492e50d782ea435a92fc3472489497631886650e9a496e8c58838a4b31bf48c8914aa4af1f043e6525589c2135409b448588c6121215ec48f091a0af2929c461097e03f434c851108e94946053843101c5493e29091f12326428a40dc81b103a1f541b1483f908220fa89fc4a5227d493636d85c90df9492e25b86fd0bb60ea2909c521242549261c58480a48f0d041b044858d621212922c1970579490e2299098a427484c8f8524190f21ee642087b8a47f075c18251378a4e44da916c6eb10cb48b443251b58a4e02fc8da835ea47b45ac3e750938a4a424a91dd21d0dd545f6292917ca4731a2c39e514d8e16453291bc1050206007a8a6c31b0d2a453291ac51d0e8148ce0538134a4631aa42b5513d898641fc34c913ca45f0c341ae42478a4214243858246a45b219c429522b8f2a20744365093a126050a901c52d240548a627584ed0601489e230869308e948960a19223a26a0d82910c41901a1487e899835ea43b1714429521b8da2457a8a6c521098614248a6521988c20e1c23847c190e61f0290bd18b10a1485636e86df0ad5484e8c98360a42313848c0520f8d161baa906c52908ae133429f520b84b63b823ebc7d90fad482643c87f990821fe2903c68b2385481630580a707fd480e3888752a4031afc28e873ca3ff0ce41ae51fd8a36470a8fdc12323ef149c8fb51f9814e379a8e5c5270692472a8fbc50b0a6a204c439879923eb0d1483d51f3814e37828f8c4c30a1614d2123c749231a14d2076c2b7057a03b412351ef8a5e0d4c84151ed898a47ae2db86eea2ef14941a59176a3d316942f34cbf8c9e32fa8e1c3252385475e29286d523ad479e25291dea3cb185438a8738a3c716240c651df8a5e477a8e5c70b239641ea8f0c4af096a477e1a69082890b147424251dd90e621c48c251a58f9a1f54439881d0f32206c8d28142a3b718c4332510988c644223d1c7d90f45)) (q (ReplayFast.packedGroup 6 0x434490289ff148a504c5268a5112ca41fc369844f1026205440f8819231617143c2883f24a6290c1a6941722a22952a0bc32f1152229c3889203282e1d5436e86bd279e29240619250a837024400f54178e220d443aa862d282d5066035801ea82f4c9439d5413949a41fc40990c7255e285a9f5c6b30dfd48462c1873aa1a3291490289ff27a2484452685110caa41fc40a85c527d611d407c80fd14860cbc35982d505561cec2c790d0a7d719543458965064a434439d858f0b0602d437f80a705aa38946fb827514854a9e2d98666a1a31c5c192812b069a0c0c868873aa423293450b907f1026462c863921127d61b6452a520593fe504c5258a4d14a641fc40a916b0fd61444528869312ca113c95384dd24095056053884ea8274f445228a4d14a6455c9508a54a8231c2c8b450e98bf643a2a07c6770a7d5036274853ea8170cbc35994050e7549be388919f0db24b7c3a8836d06d249baa04c08b03bd501e99e8812a593014c96454058cea1bfaa01c039073150061c18500a7ff164c36153fda36241fa9fdd13b20fd4fe63459218a3530d2c8d4467f8cfe1a0418053f78a0a14ca9fad19920fd4fce848874ca7bb1c4436c92df0ea20db41b491590e0a1cfc35786a30b3e4f72950c6d525414fc62d98664a3af1c2c8eb53ef896a057a9f6c34523514fae9088a55069e480a9f4c605012e077a9f3c7c523a2450c9f2c87724214f8e01e81928bb31b4437545d18ba217642b553e18e7e162c901927f0ea94f7e2c586c8a7bb17d42b553db8e3a0c029c0c0c1270210329ecc5e10e094f5e09f8164a7ab030407053d3818205029e8ca4b097629323f0c7e10f5d4f3e32386450ad541ee091907aa79b048c0a153cb870e415a9e4c0fd1d954f1e0609318a78b11c49828402a7871434850930508e14f06238921da43a1b9a9dfc78d218e1fcc9ded38502814eee28d9262a77302fc0a253b78b220e429dac7a310b94ece09b90a725614ec68d892b0a75f0e7c20f53ada6922052955c2c525554be63c7916b25f14eae26e83fea75320343f2925ea6d7182c9b583f8826f048c09b53a7a36214da961c61b25854e9601f8392a7470e748df53a180b206829cfc6e51e5549ae2de926aa73b030c205539b814e385a9ccc71706521d029cbc6d90e091a9e36c86a6a72b466429953938e224e4636c8750a71f0e1c239538d814e38a29c5c6d525f5175e2eb856aa71316541cc4f4b8da644f277ccf4b1df206a477453878ff220629c2c49708154e0e21691bea703137c0a0537f873e11729bec5f50c4942f626390bca6f7133422b8546a6f30e1434591b2a6ef1e3c09a5349814e4d229bac5dd0dfd4dce91d8474a6e300fc1ca536f896a056298fc453263d4db62ee82d70dfd4dae26e8726a6d30e1407c8482a6cf030c070536587fe4d8e3f78792a6c31c5c39c53578c4e02d43059356a6bf0d4c9ac535d801e041a9adc6b905ae1c029acc71d0ea54d5e0538e3ea6ab1d4c3a883370c5a051c20693538ff21e7a9a8c7170a014d3e3858746a69b12643755189a3120f7a9a5c51b0a7d4d2628a878f0fd604d49a3c4df07f54d0e3f9918b26854d16929869924754d0e204934189ba1d1a99fc4e10e914cf6863918b2423484483d533b8ad64ce61f4863d083d4cde38586d10e8d4cd617d8500a66702fc1a5814721221d22998d18b068e1d22997c015020d4cb62ad86c2a2cf459c238532b8122432a430c79d0fee2182994c03301660034038532788de1b9a992c6090cc54c8e3688748a64318dc3a6441b8bfa106c1f6531f873e108298ed24d25321cf298dc6d1048d4c661ce840a8f171e2c414531780720e4a98ac087016d4c4e267853ea623128429f530f8256057a986c70b0e4d4c2e28592b102464c2640990c702814c1e9048408a60b1fbc4025303881e48243a553018ece210a97fc11b003d4bf636892fb8e161d220abc12b02ad4be692a872aa5ef182c33151a589a217848d283dea5eb16441ca46cd8a361512363c6cd0aa61b1a979c4cf0a8d4bc626f840a8b8f14cc2e3847481ef046c07b52ef8c121cea976c6310e994bae266853ea5d3161c1ca525fa4be1b9a973c519098e14fa954c6d10e164aa296bc60b0cbd4b161f3840aa57f01142ca8192a4bf12541dd51f18e221d428e0d2c50ea146fe1f38408a34b12c4381518989621c128b0c0430729454631883470e9944763859176a1eb161c1c850cd873e0f6285ec5190a8542be01c90a98b1a0e52439c0350072120a433c0f9090d218629192d68903118c240485f8bea42f242bc51122a1148629091c090ab14848d2475f84b21d7a1f1c52f07c5213e29090a890931b5492f48418a0a458241bc177223920d629590ae905b09dc95f482388a646fa0bec58102f9208628b9188903b14848f840798a5e01e2408c56f21e91f660ba90cc828b149c0a245398a4214e20ecc16f03b10e261bd8388830305b40c0440b8a46102a23ac46108e911c6230847088ef118423b45378a4214da3a4c5250e91052629381488283149c0a041478a4e051a3a5c5250e951d1e29287468e9f14943a744118a461042207c523081d10262918408881b148c206417f82da05fa0bdc16d02f51efe3ec87be8f0720743c14795903a1e523b6c84f0ed91e2e430878a901f218442447db90c21f6a3d3c8610f4d) (q (ReplayFast.packedGroup 6 0x512c0919269256148b691692d785b22a54a1c946705a64b5c19282d905762a7454a943912ea213e25d8511088a029c299884f102a137c3f585c507fe4bbc23a52d78d8e2aa434d8ed8a45b0afc15d922d28961b4c1a68a231442142c34c9470a45b4b5c15f82bb06e650dc91654838b82019ca40c76f105551fe38e91e10ea548b6a3f944b064a48b2a3fc71d0ea6478451052d786ee4b5aa3ec41908b94d161f3840ca5af4b5c1199344a8f706840079479849e0c0296bd2d70576519c16c82d3057e512c34c851101fa4dcc76c86cf24061b1aa3bc0fd1d394b5e15d82d325ad4d1652583171e754b5e369944b057e4d1496b922d952e48b454c53458da6512c15f93451522142c958896f102a205c3c787eb101a1bac345873b0c12111405383ff09be213c13b8138a68b1b4ca2582bf26890aee1bb82baa8e712fc9a2547181fa4dcaa35c61d0e7d517e38b8300a887146c9ef5441825a093a9efd2030e221b7439e93df0e7d50e650780fd15294f86343824ea5ff047497f42bb85a60b64a3382bb152a298c9f0868b0d3647f455453e1941e298c54a80fd0a22234446994390a364a3c90284a509722aac8ef847527c2289aa1cca0f14c62a5407e9472a86f03f428884bf057e510a96bc51101fa50e215dc2390576517c16c82d3057e4b5ca1b8a930da651049b78a790b6e1bb4429916b152651ac28d832528e2470aa35c6c7152e145c18d872f208618341918a4aa883133494787bca86f0aeca2f80fd0a2212fc96b82bf28814dbe25f84c514f14b5e34591fd284d0aeea2f82bf141212fc34c86d305764dec502850d28d50aee15d8113022e477c4fd42bb941a1b4ca2f8a090d3212fc16c82d3057e4b5c50986eb10a2214c3e0918b22d64dbc4fd91df094a4a3c508850f286e44bc385825d0e8e1d2411482baa6df0d2497652d7941a282434c84bf237a27ec96b85b7140a133494785470d8e11444af8a070182034474452d78da61bb442c883f0e3a0d3c84a87530c5a128c947854725ae28428ded36f0a86128c25291bca6df13b4275835126de51d61a88752a8e71b1c74d545f8472517a91dc6932475517ea3982d905a6517c3638a650d263d72a2fc51b28520b6416983252386517c5308a590b6e3d52a39c2d314b94b5e21492d6a8e3517c7aa546f8c3a1ceaa36c3871e9151ae1c3923ba47611c28a1c5610c491f168a187c49d9b1a6c76653c58a1a0e1c9e254699d2a096c745546785a6042a3dec6c71eb909ee23a87bd04f551963d48778a8c718443965461894a150aa2fd2110bc6156c36452d180064b42a2ec04128b7164c0c9504d8c624132a2cc5b724b9512e261944aa8af1c4c39f545580860e62a29c4d52561514636a944f8e9a46368c68532a89b045c513544b897e2a421e1c3d3078612da2d1c5a30b4212daa24c4bb097a29eaa17c7eb07fd48462c29210a3a750bca2491d31ff9512612f82631f2550be7d3942f2085511e2c782170325511634c850d26e5510e34c94418da64dcaa1fd2b9225d4b2e38592cb0e9150f6375943ba27614caa1cd373286e1a6453254378d264dcaa1ac00503bd50ce22a8544840b081486b543189ae1354849542f84b64002a16c1dd0ad51f1e3e3887c8f7b201c3de5429899a150aa13c6990d2a2a5aa12c39f08a60f829fcc44f0a6d49be19d81170a420d72088c11114954346a0183d891531d4c3aa86dd258646741cdc6bd0e75044686889ff148a14440888161149e285ca128a5324de0e6c52a48a7814e0e1c716439ba526291c25e851b0a4e22a4453851108c2045c83d86d50f361e742e2849b07360e745248455262629449298a43065e1d0c9fc873d0e7613ec3899428a4df146c0b08a1712ca22a4453871124de2944a13868b0d321cf41978a42a84b50944b2542b8b7a36aaa12c511284a294434994278da612fc08b852708c24fb43cd879d0b8a203424d847107360e141c38a47099a115c1ec85b30bbe1bb41658a2ca7db045c9f65425822e048c293851108c2455c52a870b069241ec36a879b0f3a450c3b9887b07ca0f9c3a78a490c5a115420f839b073e126c25e8a46a83f1e3c09c53e1a84e1ffa9e8c345017e39da088c9ff21a22914a0f8a4f27a204445264e358b921bfa088c32502221a2c4b28e3514861acc9f08a509c6b144407e94248223144439d860920fe20543c787eb12ca02d422280a708060ffc1c384df07ce291c09a8a4908de114c71a410b8222001c085542990be107aa0ac4452829509e863907aa84b11d42e28815088a14caa0fd3d1283e29349508a52a8471a4c375542189a2176c1ec541fa7a243445228a4d14a6293c52a915714a21a4c9f0d07f102e203495693e0a83b452c37f5417857e4dd2a09d37514594f8611c8a2ca553048c95443ad8a9a0eb441385c0a1a3434452552058e220c941a793e12385434652290d113fe058450b920514aa4f7683d914310f64f72977c68b25dd4f761a486d525d948160b09205142e22a445393dd14a21b4c25f85112826290c07e8699058a4dcaa09c6d30e22048c4b2851b065e1cf439f868b0d7a1824a098a47089a16dc373885110b2431c41f92e50cbe0cdc3168754a827259432a84cd0a7e02d43128451014e17d452486331c814f7628d84cf27b948164b2920514a54d5e8b5872aa40b19549ab50d19496) (ReplayFast.packedGroup 6 0x37fc1588e269d8b171c5d78bb301fa3a9c7628ed107ee372a762cec504ce3af41bb8e9897672b4ca3d8ace975f2ecc5d7947b858a50f22e3c9ad15a22edc5d8844501fa171a93fc1df294148169028e03064a51eca50927ea8f71c4419294fca40b380c70587112406128c35d83250aa212d45f0910505f208f4902815f2916146ca1bc16506f1382e3889203064a154436e87550cda08dc7054fe3846e02d27c7ce031f1e02d40fd83250e2251ea7c7c61f01693dc67b88f731c1a07bc7f24f719ede07a40f18df69edf53947c94df19be23e2c0f28e1c9be307a40f18df09ed73f8470381ef1edd382e39f873b0d7a50da701c32524061c443aa94ff242937be7058f6b1c06079c6f74f6b83da3daa705ce211f1e07947f14df59bea07a40f78f709beb382c0f18df4aa0307b48185443864a1c443aa944329ff17d4300947ba9421cfaa21c32524061b7c36e8711242a510c842873f0e7613b435e947aa8871c4490184a30d761d5409e83250dbe1f640cd948b288653f635e94fba9421cf2a21c32506f2480c25a92df24fe510c276815f02c953e60028015021153de001800f021150f62618443287953d60a5808f019553ce00c800b016d53a612283250e2253a4a78d2290e7d53a638887550bea0c9412294e917c153be2c7818ea9d30c9438894ef0e7e07f4a7454ef864a091491445c78976171aa76c785103d53ae16594d0a9d3091419282fca9cf142ca6854e59c4a07947f254e38b26063213ec69904f9538690885e4a9bf37440f18dcc9ed707cc7b554dd807a062a9efc2bb05c149fe192920309461c443aa92df27be1cfc35d927ea9b71bb4170541fa83e1e6a862d39502811efe044911a8d77147435d90c5236509f692980fd10121efc13e54d984c63b62a6bcde71eb207b478a54d584aa3bc2a1dd43b0ddd534e0cb8fb6a9a3130c2dc928b2561533e0e4818aa9870054087549f8112525405753a18b1e0632998c00900164852907c515015604ea09ec5ab274104ce09984d702792f8e222844312e51bb6376949f05a60b6453184c317c628649078a650a124cc45338351298613ac2769475140212d4958896702be207c22280a701761e1407154c385a61bb4a4f920f14ca0b6453186d305760afca61823914c1530e28484c32986205440b87eb101a1bac8f6868b14b213248d983850886182c2018967014e2802998c2d305b2298c9078a650da61c2ca6793311025533e169920f14ca1bb4a4f850905b2298c26192b0a41f0aec28e86ed293e0b4c16c8a6309860afc500850b241e4ac2a66c51d0c361aec39c54cb881a134c29954c98eaa1d5c36f8718a98f177ca1254c58a0e530e2218532818f0324063801ea98302d46f354bf807e52f604380b08f171e2c2e054bb80821222a5cc041008a120aa5bc55d0ac61932a58c5510c9952be0d086df0b561d625f1c2d30dda527ca57850917c6130c9588813218e52c48fa54b5818a051aa57c2d314ca52bca5a5431822e1b4c2618349286252caa5ac2bb0a3a045c5f186d30dda527c26182d3057e299c1a4920f28624ac2907c6d3241d52cea0392b0a95f0aec28e82d3115622b490251c18e7e470439e520f902e470c406920e978f182c3078bc697d30c7409c4be385a60b645314be185fa0c0409781de936b142429946ed85b20b4c53194af02c20b4c50c82d329620aec28c84c7296603e48db868b09060e1497382d3057e1b4c4da896714024fb43cd879d0fd620345f08a59098a16dc3764be188521144a5a8a5a938305dc0ba82fc936b0b4c15d8519098e52cc07c8483070a4b9c21491f50f361fac5f08981138a11544e0851507ce0fec055823313692f863cd87eb022e1b4c2148be317c2131426c8a6108aa296a26cc79f0ff21e7429384d897c710a4906845115ea52d45f44be188522f8c576845517c252d60538515214152cea57816105a652ca26cc0c1073a126c26c840aa96728644b38a0102464fb49bbc79b014e14549bb54b182462802a57d0bd057552b626e8408a94f131c28c94a50d0241d4a5354a3a366528c8db54ab86e6150aa54c12b02c9529e3628591090552968db91b301e6528e0218106a94313ac2768302a7e70d249f9907aa93f0b4c52f549d800602c2a4dc5af034152663f487f326890fae1f5801ea92f13241f05495807600fc24153078c6e0e741f393070e9d470638892c3238104a608d815d02b604740945447807a511aa49c087019d524639380a92755455638e9154a7f717047a5c7cb0f5d0aee16982d929163d2c15d82bf14c6297c52e8a6528961b4c34993fb0dd5523e091948da4d241faa45c2d305b23d2c53182bb14be08e45008a5d28960b4c16c8a6314c20afc4b386d30a0a113c83f8815102e1fac40683250dd61a2c39d8609014e213c2378402a7eb045c091834927ea050aa44c34d02560c02a33c12b02b5499e86392aea45b129425983de9e97499c9169467057e3d2aa43c5610d9151a6a43946904c2097477154879d223c641398edea45b48b45045485868a409aa38c6d5048d519e91694668237049c08d8158a8cf0b64507543984be0ae207bc12701ed4bbe1a6815aa5af046c8ef48658dd621943975267a45a0aec505522da5de4b5c91682bb02462a4492992670ffd50de27692290606093c00a81dea5df48b428582bb25ae)))) (q (q (ReplayFast.packedGroup 6 0xc7a5adc22d1a4e339c5ad8b45242217ec2788be10496077c0028019095a022c6388c86895b163c25681cb031d08b66938d451ff234245ad8b4503ea07c41168c8b18c6433c8908c8d0452325a116c22d044e342c8908c6a9a1733648678cea9a13339c6964b5b968a0d14296852f068e2d6a256c5fb02ea12b425790cf0b1e16c42b54ce78a5a14bc663836f06a92de605f80c316f133860bb817506090816045820499bf0d5ca1e4cd78ab2077a666c36122661d32664cd2719f207ac6a24cbf997e332466b81a519cd33260d681b3199132fe6708d0b0352333265ac03d29dd32be2a8818e992b1624648c03d031d323e40d907e98fb00340ef4c7183de337262ec1f31a89316e2c481cd18ab00dc0c74c5198a2333462a81b51a15315e3b787ac989b15643124b45a87a14ac2968b45189a08dc1bb8cbe989f16ac0cd4c4d968a14ac297836b06ee0344644822d19692d1666f8ff9168a068c295852d046e193c6268c4f18ae344466c8c5b1a7206dca728c5c98b72d140d185a5033a004c295852d0c9e05cc27884ef0312082c2f28607234653f49fd4c579ff2337c5a28c4d0a5614b411b864f18ae323ca3d94fe98af2d1466f8c4d045a08946788c5386de32ba627cb45189a14ac29682370c9e05e46278c5718a6316c0d9822519e5314e5a2852b0a5a08dc3278c57034616940ce805318a606c462dc22519dd314e1128c5298af068c62b8d10989b08dc0fb81fd03f6313262bc1b3036234e4a688c5c989b33742958529189a343c63883f508ba3422626c1a30a5614a40d981b1189a014c0ce85a518fa34dc1fa845d1a6931362958529189a316c1fa845d18ad313e0d18c91191606cc0d88c9529a2313a66fcff9168a14ac29682370c9e337aa7fcc8906de324a66fd4ff19be325c675821d19e9337e66f822b043e323a66fcc8d044a337aa7fc1f729fe33b41158c91034a322aa7fcceb1a22069466c54fd89e212bc1258688a9d316940cd4c5980b20662628cc51036e06c466b4c5198b206cc62854e580a60662a68c0530b4a06725a2d4e529a250f4295852f046e0dbc06894e9168a3222a74c52b0a5a193c29780d11366264c4d489ad0c62031464b54e5846650f2a68d43d046614b42978d2d297b0d1c1a28b4ea91742443a74b458a5614bc06180bf168951ee1118221192d4a7616a929c9f9304c47e4543da87a331aa32c67d0d39510ea3280aca87b14a42978168a7f70674009856aa7ef1c2c8ad53d583824f1602993a98b5606727fcc52b0a5e0342635cff918d54d0e2cc85c0a4ff14b42978354a42314ac296866d0c9d3fe6295852d0c023fe2902c337060546ee38287010b92468a881c4bb27ed091e36a84bb048d3fe62d586529f931c9456a4fb58b5620ca7c8c02b02f53b36134826d1f210ade07e8ecc856b0adc24c82b49f63009c8394f8f8bf607f48824f818b3215d49fd8f749ef317d42d5866b23753dd601590729ec70f2c86a4eb19ec63ac41398f749ec7097412d8ea09d8b18dc3a54eab8d02093a754c0332979383e707826d04ae3de2707cf8304c23fe2611c42d087a308a705c5f50c41380e74e8ef104da3cba6fdc4cb0a3a1ac48d94df98c820e9420f4de988624f526e3c4bd278937062c1858b0df935de26084330a6526d626089b4975f130429c482f8ade20ba4f4c4c1073a10cc31b85392686204a4a6c059295d246e26285b72751102648c8747091a125429993870811246643c887b0ff246c4204848b0a65239601c858707a20e5244ac5fb0b1e080c3124201840200f405b488791f216dc4754837832e0d1c7d845c78e220c944f485c70032158c41b873f110e08dc93f4887a4064b7c19288370e7627a42e387110e7e1a2c28d850300261b7c3678dc1033a538444382bf11a6233c6bb88c8910f140c00580190162245c44388fb12363b1444a48878032002c058894d12322394a1e8886929b006400580b129d60b2c47c8baf1125245e4a6894f122e16e416581971f693706192883713d2171c388873f0ac60064119927e9b0319b43124d77a9a2229241bc83713d2171c2b18555064a1c443aa866d0c4a2ece0fe94a0975f029c0cb8df8906f2ebc4f485c7106e233a5d7c7110cda1d5241bc32525be27a42e392030e221cf400585630aaa004c36f86550c4a082c119819d29c2234c41b806f114a16e40d5cbaf1f023d8c0d58d76975f2ebc0d281b11b012ebe6c681a71f6920de2b18555106e07f417e4b9b907e20624f5c51d073127a60ba832502ee0bf24e2c58d0b221cea4d5d1030161171ea2194e9064a480c36f86dd0d9e128c38892df1c06484435d8f8f1c16481484282330e7e1cec281851b0d161af42c88593138a27a40cb89eb0b8e2ebc5d980fd1736029c4d5947b135d2e6e70790751b8d27ae4d18ac7014e38ea4f4cdfd1f9e0fdc7e449c5864a1cec34587110e7e146c28184ed24061b7436784b109464b7c180824f20ea003c0038b9b138a27a42dd85b9032e37046f480a713d603f47564de99bd22c524f4c325240612c425192df13d22cd42de8b131bd301bc1ef49e99bd2065c05389e901fa3aac1fb8ea89bd3065c6e0cde91b8209cc6fd49c5a91627145fb8af5014e0b2c0cb8df906ee373aa45c5b915ee271c762c0a7032e37fa5cdcec51732268c5cd8ac7172e50f6053943d1da3) (ReplayFast.packedGroup 6 0xaac2c58d28aae71a4c395557186ba44dc8e4c7cf09c24722ab7c6df0eb155b61a592fca833144ca0c556b8fe61042805c71128d53fde01e95169f0b402c1398f849d633ac47be8ff704c23adaab4c5af0339559e2aa855d0bc954fe2a7953eaacb15742b386e124fd34262ae83810ac60e0c6845373897e4dcaab1c1c92a5d340e02780ca9957337465582611a05558651b806512dd4e260229388a0ab16dc82a555f8b7a01946d5555d8cd61d42aadc9c5072153868a794e0aab301040c855578b16325aaaac0412a39554e0c182aaaaa3155c2b28624aa9f06640cd805d0b5d5536263910925ea1cbaaa5c3cb10e60e52428c8512a93462c8a8514386d63d0a20dc3a30835100e2a9914287fb0ff42698402aa8f16dc82f54eb869e53ac2a15545aa82163428087210c414ba61e492e8aa8703cc141824ea44f12fc91355418b1a17e4310553f8ab21882a9ec72520cd54ee2a885610d8954e6060840aaa6f013c03755278e16549aa9aca99070e2a0aa99c5510ac21b0aa98c4bf152554be2c98209192154b61058626859f297c1678a38aa571644a94c03f0731548ea919510aa4f344497e5525893e1402a67c681299d548e2a985610c4124661f3842d0c6e24643a6552187460f82a63c4c9298d547e2168538aa3b163c0c9551b83b60c0aa8cc61106321ca29aac43126a9545e2c98190aa2b0d1473b5513a18e4fb2a88c58b0d854f963ce93e4aa1f0db479d550d8e221cfaa85c39d27ed542638592fd0c223442a83c43d088a25aaa82c34f2129540ea138a64a9ff0d3c1bc4fef9fde3fb2a48c693292153f605f80e2a61b1a4c308930ca9df184405483fea6ff0f7c9bf83dca9d7128c9ac54cf8b261b12a56c423084e0e7c22f50bf8a5a1c7485f8302a92345ac3f585130c225242a43c551290d276e21e89da89031324240547f830e0aaaa3dc4e10289518641f87d2a8bb16dc2dc89a6a8330c3c1ae91370f9e13848b5830f0d2a1caa94dc34125364bf2911c117244548f61ad923d0e514c0631994192602198aa1ec6d10c6233361a08ccca843111c3199419260231d2a0cc6332689502e91e835ea80f000c00280caa7f71334228916ea44702fc19f9223028d21c61a18871091e42ea9fbc3e7018205049a9840aa4f349e437753c581f21a2c155525786c2495c15c53b3868644dc9d5c4e122f94e3e9ad872c907720e441d918b0fd61d249adc4d5275521c6368834306c248943e684e110e117462e892f7899a11441cf83d907c200e4a0c52c98c161ca2943d2870d2a1a4c5ec528797be1a6460a4e679ce239740f18e669fdf3f6c3728feea4ff0e0423284b6a04b183c33150238aa215642f44ec39d86408c2379024a4934084760846f202548461f083db0b0e0e624f0c04f006601ca478c447088610bc4f0477388c214343b948ef91de23c400f5167a2ce0eea374c6e9091a1bc2902c6d10c5e243e3a69209268905764878911003d056e0ad815d09da51828f5c6dd049d46f626684510a8146d6286938ea35b1b4ca7551918a2a4a1a8b4c4c123d5456e19f91b4992f17ec64b51518daa4542611c44318453b361388ecca2430d4ca3f50f3a8962a52866c2d528153fe6265935a826f142c09b4fd1865e24b21cbc591072d3e7e0e092c88403022c1004f91806e533a7b5c4cf22b1208e296882282fb05b40be472f898e1cba7b2c161237937c614f945c9b53146c9894d79899249226a4c717065248026a2c24b232134fe16491389a3b12fc68e4d398c5e52b43a54d1781fa345a69bc70b0686456a1f5c42508460e9c1f54d35903220fc33347198dbe1b7438c919d0ea9106e23190f281271404049841a9a530aac15086810d85347695984e122d1345e28284bb276524b6359873a9243247c490860f12ad248e68b89230d2624b268bc6990d2a252248fc60b0c22247a688c87522d61c9a687c4c70a3246ca685c88511e223ac0548dc699e733cc6bc81af036a3d92684c64b084d33e6005855519eb07240c744ff89fe1cfa679cda91fa2069c7cf4cf19be23daa677c7490932050a676c1791bde07c46fa4ceb85ea1402673c7970275339638b873e99b30dfc1c0942099a3072c9364cc98396325265fc4cb0905324e1868c92992f07f43124c9381fa46b2646c3871265250e4a183871295322e1938c8983060a8a640ce0b0c4217dc3a84c75888e4bda638c45321991cbe28c8482872f11fc1cb45d78b9e175a394c72909aa1cba635c60d0cc5318e294852f02c9314e28594b298a3048c9fb4be18a6e46640a24b5ba80e14da5a2c03f095b16341cc431f939e1104600422d89e613c41169205063e12b493f836f0a5614bc0688c88895b14ac29780d119250c7e18f822d168a2d6c256822519e2314c93f4b5b863e08b49088cc8895b33d468e821d03d2078c0f58ceb1902336469f81bb19690c7e1168cdf168a291418f836b095a35241128cf8895b14ac296864f047219c45168b5b095a087467781ad19e52d6e65f93c518a112b6676852b0a5a16ac256431f845a0c7c67844ad833a194c0018cae863f2d1466f8a450a5614b4112821d1a5233943278239189d08b666f8b4504a213c4673943d045a3e3c2fd921117c2077c125800d000a006404584ad16b6334468b8c931a5231d40f7822b19ca06840cc854f034608e43118f910e46)) (q (ReplayFast.packedGroup 6 0x48243a74fcb8872599c24588131f951e7e060812302821e7c3c092509f8b0d1c0cb8fc4aceb1c743a85673840654720dec1bd0331593eb2791509803300c600844d182d3a8675b8ebf04ea3a82b38c0fd062e3712b37c51d0d62470ab36c33d243e461ab35c33b022e048c3d0481b90364fe2b1bc5fb22094ffe9ff82a4ac5f142c958538185820d627e5c147028a123cb1747f98fe6431cb1b448b8f3e3f2c3fc848b081d134e29b853909a64e02b31c5090a6d4d4e978881326a54f7e9ef82dea36b12f48da524ba49a492a48bd567122d527e231949e9a6f142469b44d9886a1362983c42b260d1f8e21587e2a30727048c15653851a1a0436555399026514e1a59452a8f7045cb295453a18e51ecb315353818210e4a29853909ae134c245814526a654e2ae6c0912b994e062479380a8f702fca3d55f389ae14da9c0c0c12be610323acc0c10872514c29b833710261d6486387f30c5a4e02b34c1c30481599e21c92f0a8a710e429b92f1102549be160926ea6af44dc1ae84e126ae1f3a290c5dd0e09124e1a187cd0faa14848c591b128a6124ab32c70b061e0b048bd5663a316431c1a584932351598636d8704acbf4fb48ccd1990a6d5976393826b0e59596e385872cacb311a4233824eacaf0c4c1af4847908e1a7269cc74d092a34e2b2ac6d922b21bf42ee82daa8ff0b4ca3f56538daa424ab28c60d0e59593e9d3887aac9b004c00c838101961082978c7f3218e03040a38145092e4bc2b25c0bf045d563e216958eac930b1452b5013a0260ed480e56478b4e1b822e5c5d50b9615aaa00c46528014ffe9ff82a0ac87113c29c4c03ac86272c2278c02ac8b3dcc7d181ed1bed590e225844913a15906062896cac7f177c1ec53bd8fe6431c27084dd277958f611b81deac7703144f35635817e0d2c318822ea70358d49c056398fb620a29c0c439270158de06093812c6b125c20756338d261b9aa89d513102558c621c85070a66204c86387f3299558be26b8532a9970f9c934c0c127793f2e3cf90c70ff2204ca654f998246142c93485329b47368c7cc81a71f95487690e8474a8e70b143699472a88b12fc07e82c5288958b602183da9233141c48c562b885a4d149c38532ac531b4c16595f6ac4f142c8d656258012006c0834c538986314aaa9c3332aa5176634585d8ac4746dc24484c921a91c6638c8752ac43079c78453838da60b249c1561fa2fa58441ae55798082043a846d14f2af2423439c439780860e5ab0ec2cd1401586e2508420a707421c9da91ec975f0e745d788130fe64e0ab0cc5bd1ea94ec69d887d4a5231b4494856178082062ab0acd711de2069c78155df8986577ab09c1170676051aaefc7cd0faa462c8d895deac231f3c3c79254ac1f0b24a1e55c18246045c16495c0ac1b0b7c797560b8d7e4422901d1410946480ab04caf306162b82b03c9c5073148d635f9234ac0b0c2c1b1560386225762b00c4eb0ea557fe0988de6abfb0d2c0a255fb873a10ac1de55f98ea235148ce55f7822e0d1492251f58b1a162c8d947c3822e0d143e191f4abeb00ec08455f38ffa1e8c0a055f1abde57649b1935aabdf145c18e86112bb257b6915872ca4cf130cae19267102557a6af4885aabd721dc40686e6abd346c4ae35423897e508aaf3c69324bd4dae289936aa4d7131493555e586be578e9408138abc32cac1c38b1693db27b41c389deabbf514c99155dd89a604e2aedc123244b0cec08b9224908f153442355d98a2a02ac09c55d78f322072ac0d581028906062ba8180abab0c9c79d55d381a23952ae8c5810301573e0528138ab9b01640654873a92a02c2023c38d10e65254a5c8046a4470b24adb922312bd1e863d08142ab971f24321845509d213ac20f84b10ea157263058517014e111c09c938f8f261e5c3f7886f271d4e8e21593a287f70f9c9b183faab8f130cae152278a1e489aae2c85506bd570e28492b0ab830cfc91255bf89ae44daac8c6f12b2156f620b84b6a223120c88891b6ab4f1844054935b2b4d56ee289872d09ba0fe2ac5c3852b154efe06083e7277e04e2a0cc33f269b0c3c34a82cd28320d743e8848f26991bc62db84c5101a1bc424a91eca2b7048c8ad47678ece1f52adac4c30a0e4ac440f87d7059256d292fc43f24bd4d960539365232156e63058b2cab6f0c5469f55b586760d82ad9c4c3059249baad7c3872b5d56c63c28808a4bf14341c385b724bd56be25f850d08e15676ace850090e316f443855ad8b1a0e4292fc4c524bd56ae062840aab531b4c43255a78a260c4ca3155a588aa4b9a9bcc39f08a2133486883d90b224de43a053c1897e4f02ad1c60f1bc15686266959f88a214fa92fc471100a17143f3885324bd2dd65ba86eaab3b1c7485f83030c0b18141f6559b88624282accc2c924454d36406934cab2f18b43ab55958d26549aac9d2bb080155f6abe8400a78f11041f393c6ab231f441b15109898e4422ac7c495237d5636266839f08a20f6a980c4472601562e07c872eab13131ca4a954cab0f02a471f50d188a20e7c26690d127f54de62c6858307b11bc640687e50de24de41dd55858b660752ac1c4470152183c1ff5581a192038a3e4c64308aa50cc3e4853eaaff46743a8557d870a1a2c687557b8da60b2437555798b06178aabbc117226d1dce1f38772aaeb) (q (ReplayFast.packedGroup 6 0x5cd602c80cea7474e8c8da54bb808a52eab99c33128d55cc697f84b6a60718dc98154ef87ce53ba92cc6d924b15cbe8e882bc9003176c40055df8592577c1b0572d897e4b2e34986d12595518e28b831d28c55cae164833924255ca6188835aae4f147424286b11bf61ce402190a8a4070d4c90153a38ffe1fcc9d157258db24d6295dd2bb0e5955f63c987970fde21bc396872909ba55f26f4c2f926691d8e05387630efa37a2acfc519098e567ab91c105008d2d960528b64ae4305ac79d571f806601c4b8ec00d01615c6e26781610a8d5c6636c9106ae2f058494757158a2a029cacd57138e16563a91bd237236d5c4628e85009a6f048c69b570fa18e4f32b86d0852be5103e061840eabfb02fcafe529d896a4a72b85c2fd060604b47555709a9da14da864d3b9219253f29dfc123014e10c49df57078ec61e325f4c0a517d14ee619f93b8ae0b0d0448c570380f2007a3c1c7830fa95c0624795c2adff161c37e56fd89a20f82b45c4190c9d32fe2c9968b05fa5284146868121be32fab7dc5932d15580636c9601216949ee095871d06a60c0a7b0c1d10bcd368e93d8f61035e368a93dc179036a368a73dc3e724f6102a6adcd5b1cf55be6368874c9ab7356c1da8e78aadf066c627956eadef41047f296f5843e3f02b79c50f0d26486a38ad6590a010cbe19786bf0a3a582c687873b0e7a04142c68715072a483431256f18b721992953c6b326d94a1e7e886ff0c124a9a8e2c32923892dfe164917a96cb452409c492996fe24a21fcc17702ea0c1a1ddc3f90cae0eea3b3c76706b527765bf8b62925327745b24923924624a25c8c7250ccd2dfe9438b910d362dfa943c6950d322e025eecc8d126127763498b5e92b716ec4ee4947a50e307c609869b17b924a64a389290d36256a1f6c5fd08260fb2b77c34302461c2c18a917d093244da81ec70b062a45f281cc0a71b7940ce2208d54a0630ca43a14659a06619648178657206140ce81990390cba40f2b76d12b24e55bae8068f93034a3f02a9ed53d20d15ba6aa78fc0a9c301dcb0a4f85a0861b9481d4ea18e225382416cea1105a3e128f1c1cb23c55b9e1a785c6aa37007c877951a8737186c1cd56b58c7a4eba89cc30d058244e2939c51124e558e6186850b225915c60128571076a11bc1c496390b8555fe0e396b4a5df081c7c852c38af607cc7ba51bf82c24bba3fbc51b0fed1d0e388851b2cee1cfc3a186ab258655fa3a3c7f3231646fc24a8746979718443058bcaaca3145c18e9650adcb5b7495856e3888614dab70c2c32bed5b7e18e95d89a5734acaa78fc6a45f0b0491756ddaa92204ab6dc35325bd5b6618491feadaf1874af9531b89864c6a9d8d3b106bd20863458820aabb03140b48e548ffb048c18a87a08fef55746d444d38a4e1fdc3fe849b0f46134ab6ac2df1c2d47fe16491feada70b2494a56d18daa0cf4b0f405f80be0672b67c6d926bd557638886d92aba467c39c56ad86720d6489a96aca67f1b64b3a44938f9a124c42a918b091a4cfa2d0c73d0dfe1c042d09298ad9b40fc7c981e71fc95b2e28d96c98c3a5b1e38b832b0e7d56ae3c687f32b5555de1609576ad8b46c440e56c38d6e5b062c186fead7f5afc74a8f3904e23c92b5fd6bf1d2609ac74d56bf84d209dc79650e38afa438aab0d56114f15af61e48390ad7717ac2c292e3050a1a042f285a309921b22b5cc1e10c49438e23790f721c61a82b5bc4a51be95ad6103829103195ace04085f18be207626fac19f033a017425b4def82461f0a6f5cdbf01fe374a37dc00d000a01ca2bfc00d000a01ba1e9cdef1bea07d40f58dea82ff1bec1e985ea805b15fc13c802d02fd5ac62ba817ead5f3cec1b38f42ad5b031408b8146a9970d442e347638fe6431c09194ca87f714548848d0f01f20e141fd813281ff03a4237867d01fe1d8c34f56abad5609b41308ffaad573b0412a8eb4ad533a741308f22ad4f5a849bf845ead4b5a94b538ea704ba3deab53c27304b63ad2b52cf931d9609847fe56a39b320ed4816428f851e41d2b50c4d1099e117ab4fc3e9084d5a760078015019d4816217920499cf339c404530982464c2429b569b8246466ab4cc6d30f8550ee261943aad2f1e3c40a8536a18b048c261850b21894c2e261930a97c3048c5f056958a0e593ab49d4db29db53b40715147a28e4422b48c35302564d6484a84b52656057ab47c1971f8d5a3601b81918b120642a66c46908c6043a918c51d299a48c439c568b853e5562b44c04b0046035c03356878ade16741db865d0b815a160e7806ead0710e4b315681a4a603f44048797026556760278071000a033aa57c35302561c74296959ca7df024c9f74cbb80ca11046d3494da95e253408e815e808f13240234cb9997232ec280567f898614e2207c7f32316103ab3ec1970461563e8c587f30c6e563c3a3567b8bf617dc1815679883e108c1d380ca997f1b2c65f86c4acef1c448d5566786ae0b2483e55f3866624b2934c7f3218e49a2a6dc507088a14da206c3e70862030c206927ba4f649429a0c51d0e221ce2904ced9204209b47d340f181e2041a666c46308ce1b2a3fcd4db05bd103e207840d092a4d023a7c6d9216a4bcc27586730ea1134e26d8148892f18dc666441188721fe440995f309a505160a38145092e126426f84e10822) (ReplayFast.packedGroup 6 0x863b48ef100423d243af80ff06f601140f0859503260a1c41881ed037602d46ea8dd3055e373a012c02500d103fe010837b03da07ac3b4860903c203fcbae86a11e6103fe77880ff1bb6427c41840ff85224f8c87085951dcd00861bd81ed0ed207843af802101fe3bc414881c723c643846ef40ff8ed203fc778416f82de020c025875a81ff15c4010875f06f607b40f0854b1bbe3ca407f884d0536154c87081bb1df641d41578f1c81ff078401e92691ea63ca401483851d2e09c423780ff1e3a0a1cba2856c81ff15e407f454b8ae200a43af857906f607b40f08589109a15dc8f18251053a0a1c2a58de48aef078466440ff8c2203fa2b8c02106f607b40f087710ae2353c6648d6a8ae3078462d95dd1bbd00863b480211de115b6531878914b9008601083b507560dec0f695dd1a9e072403b454b8c2237aa010c0210ebe0dec0f681e12bba152c6ec83670475152e10d82230442373c6f18fb51b6500861bd81ed0ed207842a5802100521a742b68dcd262a0874723456d8d3a07b40e4821d0cf9152e2b8859d0a961d7c1bd81ed0ed2078434e8771038e06ec77b8dcf007a49a4780856d04a209c412c93e31d1a3bd42a990748ae31a7c2b8837b03da07843b881bb1b9e15dc72447718ed23bc234fc37b03da1da40f0821d0d3e06ec05a8dcc8d3f02d46e7469d8d3a358c0dd8d608d3b07040e48eda8ae3068c1bd81ed0ed208742b8867d03923bc233ec1e11ac2353c6ac8577807a4c522b8c04d1e6a15e4baf456d8dca15e40db86110c1e1a74873854886f71da430481e11dba15b41d585771e160dec78385712e9200f40e3867d03160a5c747457186f63c1c2bb8f0b0ed23b740e3829121c23d1a1bdc5771e1615e42b683ab0ed23b7430481e10ae20dec789875f0d3e062c0c68041006e16247478d651e1a09c40db8a2e8ebf18240f080b52e9119f664a8f0d005e19f21bdc1e106f6164c34f818f007a5d222b8c7691dba18240dd8ef30ae2212c1bd45718ed23b742b88f0903963c340dd8ef30b3a15dc78581c91aca15b40d182bf0c123c4c8d2826b0fbe1c94372873b17f515c60d185771e1615e42b683ab0ed23b7430481e10d3e0dec8f192ef03763c4c7868d651de61b942ce974b0b8615c46e888291d1e00f43ed469f8d3e0a6c0178e8e8aef1da476e81e10b2a15dc67a8d648aef1d7c78387691dba01140f08595032620c42bb8f13051a3c140dd974c8ebf1da476e81e10d43071c41845778ed23b740f088310aee06ec77945778aee1da476e81e11062068c2b683ab009a1a84747802500d21dc43e581cb1e1a1b9487d46a18ed23b740f080450b2a1a840c9456d8ed23b742b68f568d430a2c407456d8ed23b743af81cb1e1a06ec779859d1dfa35942b781c71e0e068c304856d1e121a843ef8f1310970a34407c2af1e091f7e12883b50ade1b9439285710b863a3c414828b101e519478246a18c121da476e8efd0ebe068c0e381cb1e1a15bc0dd8ef30b3a15b47848d65076a3c1c1bd8f1304d61b9437f8be48adb35941da8029070a3c1c0f0869f06f63c4c35086e5008215b42e18dd110521f6e3ed911a8d3f0a6c14e8e8f1e261a7c87b475f8ed23b740f088311e161d7c7868c951e8d1d7e77e8d650ed23b740f088311e1618241da875f008237c40c58f1305360a5c7848f070e4a06dc39d8baa8ebf3bf46b287691dba07844188f0b076a00a4747867d1e8d1a867478f0704e2296234fc29d1e2611bc3af467d90623c2c2bc803d2a5e062c789825108de43dc3ef884b0ebe3c2439286a10d3e1b9433e8f0705023c123afc28705223c143af8f06a23700a41da838908d6043c00a911a9eaf43547854efd8ed23b740f0803719ea07242ca8f0b1dfa3d1e1fb8dd09e3f01440374efd8df602ba74cc1c323d11da60f38f1486f70784a718df10b26516c9f181a30042011401b97632eae478c0dd97471e1e3a647a38f571dfa05bc040837b009a01a43b4875b01d2436478f5763834607846f08ddb1a9e478c0dd85791bbe373c1da97618b3a013403487710f965d7e30785c0ae935d246eb8dd103d63782baecedd1dda07ac771575b88de3d22b10d75b03e25882badcf0f03c63cda88bc675222d5d660e782e4ae8f07b4ba357579ada07b46b24cf5806e33d2baac4b10df95d4e37e86d7049d5d46ba88edd03de3c22ba8c1e903ca3b8aba7c5610d953cd6a4080688adb07846f8884d053615b42c78f34ae9b0abc7794f51815202ac4af4f3583c2478c01180411e6a062c0d181bb2e9607b47a88f571dfa167402685c310561dbc0548066ae973c3cba3c3f71e1554ee39a953b0c515d0e0549742a73f071c37f4f579ea20ed47a34f3583c201049cf8f572e92163caaa818f052e072cba38f350dca3c4c0f48f389e6b3c340f48f34ae8f3c1c0f48f249eaf0104426829b0b12163c0c581c71ead4e7e02081e103da5d1c789884d053616240c58f0d038e1b947834f579eae4e7c7a85749ae8e3c3c0f48f36ae8f07d40f68f08ae8b3d747aa86e51e5d5d0e055898cae831584314573f815225baaeec1e1016949a614e945a8eff030409180a501c61df43bf92690f1e5772b9ec1232771571609183150a165712b9dc831090d45deafe909122ed5ce62668451281a4eba8c4c4d123111f862c083890fc205f2b9bc4c900ed))))) (q (q (q (ReplayFast.packedGroup 6 0x14dcb89881289175b3c28488bd11be1c2c6bb958f1025051606286370696122c0a2545988720d149a95321867a4c82951c12b237d39d631b83471ce9251634989449c9703147434e499c92392c10f8e5292831a4c4a04baf8d264a8a1ddc4372206205c3f288150fd61414260839d07ce0e1c1dd8baea8770dfc005801d0e5e343c35f8106a84b3e8c71f81e51fe1500e0608e88a73b0f9c1ce939ca8031cbc6f88d0ea5471cac8b592a2a7fb0dfc1c084cd08ae58fa9e6c8bd0ac6157432a862f0c9211748314e6da96e4e4a731ce7506d6398a735c6371179398e7358e6d055e398a676c4331f310f4e67683d2a72b4e549e653d384da3c5a485c37f0016007400c8013121637ec0ae4d779aee14dc45c8429086e336446753bf8f1e580a9cdc7e72bf54e0e22b8cd8a6ef133c941494b86fe252c6fd895ca6770dfc005801d0032004c4778dfb11f94c761bf800b003a1cbc68786b9020d4c1e28d92d58e2e4a1a959c33d28e14a1e297812b280149d60e6968c9c2b5884bae4c5186963142700c12326ee4f32412c4f709e212da2d1c4e509ce168a309c5ef0af6184c4128fb09bdb37b470081e71c2949b6a76853289ff13b427f520b8e2e53c2901c633182147e6103829ca38314748d95089864a0c8c313429b80820a6c0c54efb899e1bf2779c5932ca53af60fb8cf49c1f02ec8444d1585aa1acc9434be5897a16dcb194bd5810e5274a4949c5938a0dfc6fd4a49ab86123497d49c5899627124ded27524d921467078ebc908f1b4c165943a8ebf214495a47478c5e1d1a2fed3fd10f5125e0788a5313fe17f47808a4517ca17f452882c917ca480c5ea851b14aa211c24b9433149117f65f28a510e2e25945f28161148a391c28d85291de62f940b08a451c8e292c3af85fd05be290c08589bc8bfb292c25f86d30e2e146c29491c50d161af437585fd10ba29543eb92468ebf1444369812b0e2e2914723851b08d2345416f875f238a0ca434591011a464dcc1828131040a3212779c4c71a92527c16f939a8bfb04aca00835326be1d541fc85fd2429211e3c5896514a229544238a4e9c8f0b245284bd58daa1b4c5ea4cc1a8c2198a5f2d17102c22f94949823e97cb45c40b08a450a3627fc11d86f114962f9415f82d714860c3407e96db2da229525f2ca4b13fe29149318a4302160b044dec0fd1d811bc638b972681e3294c4de8a17198225940788a4f0a364704214811713fe4a4c22a81231492542c52340f186ae0444779851b2382195407886f113fd03c6779851b06ae04442948efb1bf61ac4078804306e62f94854873a8de310a4263851b1486391c2288a51058a291cb7386f127ca2952723c1170f3e2922662c4471c8d33060b189bc96a704c470b49bd94a64a3c251851b0a8a1e2c1d59171137a2d4c52a8a1713fe41ec3d1887d22a2293a5a9d08d23e23d549108b531caa02fc4b249bda3f24a3c25c878b0a3650cc05a8de7198253ac4de80a715d133066608cc5142e4f9436a811709360e7452451f98f1645c428d8a4524161d6c2a291f90e2e0ca493fc6770e7d482e50b89ff14a24e0c52751f9a7be599c797508d8e2242328f4c10b1d813bce0b1832f1de547062a292e71de5446e36882cd2235469684895fc908f11348b3457d8afa211a20bc4170c9d459e1a09458a24b5a2c7ad511b861a587a87bc1612179439ea8994da9bb33764a6d481b8582206a853c0a729b6429c099509f8daa5c127abd1b129b5148626785209ea71f3c3c78d829e8f1ae48844d39a3161fcc317843b1a713cd6091830d226d1d8e21887629e3b13848c84f0d8e162dfa3c5c78b148d2b9e25f86932b5126ee90f874a8f1750a43c5851b15ce3c3405a91f913753c3632a851b25a92b9e32a851b0c4e4b4c573478b9e1a4dec57146978d2e1a3c3c54f0da6f602d48fc89b69e13042c74e4f0788aa151a782c60b20d53c068f3928e9dfb11cc982971489b71b541a3930689b3136424d84db27a5377e6ef86fe9df745c42428ef29deb5c1c9194ef382c60d5c0884ee7899e483422b85db231e146437f84b11dcd2d5ea5c945a96a72d5c5ac85b716a53b9e1ec96fd0b22500a76ec4b10dae4cea74bc4bd070e10ac1ce91669d1b1bfc08292e89cf756c493e4e47824602fc6b54deb80125894aa64ddfa5ce4424687804325d104de09181372256050a6ecd0a723210bfe17f8306851f1a041474dd389d6181a6e8cefb03663b6a2b6c6db0b921c1214ec29d29c503c628e84631bf61ac424286ff224a0dfc2c380432c4a12bc36d86d701e215ac94c856c99a333441514d9f9e2e482c7924d81810e41c26b5c0a72b01359631d86069ac7004c00e811f24fd35862478532821b00d40864d5980860e4a5f2c4631bf61ac4242838d0e7603c486d84809757176ca1249c59bf61ac428e89c526391f16afb87c527d9212e0cd8c4f0b5a1d5a407c19b189e1b7c8f847df833631640cc855d000604a23edc453275d1f2609192b28bd31614361855b0bd11e261c38d9e8ee3538ca5d818a8ed314549df475f8e7e0a5439c475b82c642f2350c51d0e22470234fc45725cd1a76061839d1cf519f6352919c8aef1f2432184eb272115c631b840c8adb436c39c454b8b0619a431145498bea36021bdd67901a10a463088a64850f161c9b840ff8cba1b941db81b70a91) (ReplayFast.packedGroup 6 0x1dfc44f88bd06fe1cbc07c92e70852048c77a887e819b227c06a877f117a03340a28896819b22f4070877f01aa227c07883bb002604fc00c8759019a1554349848b2a0a382ca0191cf1125122e070877f01e204fc37184cd0a52159c2ae86e11ac50eee1bf8d0f12de051608b879e81e3227c06a80e1117a22e41bf8d0f26de03c4460842b070e4f0c053887e81e3230434988da81ab1dfc45e80d501e205141dd441189860f9c216951f10261fcc0629385218905163bf812301e2035407088bd08221dfc09180e1117a122c2619631085a5b9c0a2889a8917002c00c80b12dce004c3bf813f019a03c445e85630aba22444aa80c1014e194c31b8dba882324d444584c32c610eee47496e711ee0eec47f40f18efe04fc391862f2d9603c494987170a36035445e80190026033420888e9064a470c3b1873f28761a2c3048d0a88235b2ca79813f0e4603c4055887f018236f206ac62f0e461dfc09f88bd06ae03542459293024224fc4f484292d9603c4208888d07ce580c1ce95aa93d3146c4aec1630a8924fe94988eb110a10ac1ce848b0242045c9fb40d580321dfc09f801301aa22f41ab813f2ab9192625191f08c5f03843bf862f0c9224fc164848b0242489249fd5c111ed18be31788b48c931dfc070862f0c9224dcaeb88f88c9318bc3bf80e1098622f421b95b51f3223a2317c5630aba5b9c32488cf11be22f4317877f027e006400980cd1c951dfe49f877f1191252e0618e72927f228c09580190026252c49f88b49297033c8df493f81c2228c49f812b0916252a4acc6770a8d24fe451893f12af12d49af494b91b6237c369889f05920cf481e493f91460064009893f06a6033c987493f914624fc4a591df1169252e0b088b4927f038437188a30a5e559426384cd129614f4005801300e2228c095848b01c2237c2b386e30aaa1b0c45e837f0ac6157432986371b5e41bc8319059076624fa4a5c0e10dc6228c2979565098e12e4095848b2106236c19b88df05924b2c46049118e160c545bf477f914624441a6877f01c222f400c8013019e4c3c25a935f11721b4c4f488de915b46cc14f84828eff1dfc07084c3117a002c00e801910fe10e445688c1220620543f580b10212227cb8a80a7128711bc6e548ad88721a2c1bf89410992236c243889f0a1203e41f3951f014e429c40a8725285d1dfe07084c3117a0dfc1c0877f099221fc21c85390da6205c40f880d0f0a1b9c2d983df00c6030c072477f869a04ac07084c3117a0f9c216951f102a205c406894310fe227c46085c524a622b419087eb0a160d5c26192ad114a08cc08894912b06236c46787170efd250e1a680190026033ca3349119222228a4a0c51d25a9244648888df01c222f445a86d12e0924fe4a0893e922705aca3349118e3a4a1c28183530256038426188bd26be1d5425a862d02be02ecb15490d864a1cea485c3412de51d66266837f00160e0400993fd08ae01bc1ed40e181c21d644514907862a45d23bfc563003258f41814763886210ac4464759913e21fc005801301c2006406688bd018202c481c448b8a520e0c232851b26a11046188877e88131c2c1a486d5291641ea070c0e11192234c204887f263a0dfc0058019113e233c46093830162229c45c440991a64c7420488bd0ac6157432a96cf0c92237c43f862f00160074084843b1dae227c19e8d390f9a1df41af80c30262038a204c409116a006400980cf2545103e00580190161102607088c8877710b40a240e191a622f443f840f01c2030c204862d117a10e41dd86d926b20cdc7e58911268a4e1cb4143bb8c5a22f421c84111222244c38583ba881310e42048911267e05144ae44099aee516499f89128777141c1f3840881c30eec0098019019a21fc29888bd06fe0e04245845909a2176c1ef806301861c8c21c87591216141c25d88e30a66029c40f878501c11d6639187590ec64cea3acc4392206207c3c280e489170dfc21c8cd90916030473c8e5106fe37ec298816922ae05144a1448b8e460dfc00580191216241c1c380b1271a238a1ddc8bd10fe10e4298837f070211743ac872309160304486890b1cda0eec8818913120e206431784d107b220fc9f8448b8a6211740098019019a22f4245887e8eb314c422e80130032033445e887f0872158c2aa862112961b6438e80c31cfa255c48685070eb1255e21c895726a6104419b959692af182c488494b8aaa158c310853108ba004c00c80cd117a10e44ab92d91d020304486448b88723a02207c8d30ace007400c8013091604ac207834d11b61c5c1928301019e057c12784a52539103e46996cf091622f443f84390a620dfc00583810032103c49d85071bf624cc05888e90976029c2998815103e1fac3c29715191a24c4268894b0bb60f7c0319366929724f445e85630aba117432489370c5e38ca207c8d32d9e22f443f85310016158c00c855d0a0e02c4207845d0c92252c21c949d2c9e23e24a5c00b003202c421c895911fe029c3198e32881f234c9e6837f1bf621fcb67848b117a10e41c0840f129623fc8818815103e1fac3c29715128613442ed83df00c649f2207c50710fe22f421c8537102639ac20753cd91a65b3c24588bd213e25724abc95d279a255a427c84f014e0c24099549d814e18dc719546587ee38da6bbc4390a12)) (q (ReplayFast.packedGroup 6 0x10262048b4d17322d045cf8ac722ee2e725a6d0bd169910264d68993136626c44be863108112d365d88e01155e2d3418d96ae9c03331456b8ad51b3f1b54385811726652ec65a48bb115a2045c07e8e00923b18c448e425f84be367c78c8fc904ce09ac76f96fb1e41367e12a825904a6095c79c8ee32df63a5212fcf251e2e367c12e825f1d265bec79650ed869a0aca7e4cf171e3209a47484f27ad7e545c7744f1b8ab643b2777c2fd27c20c0a774cee91e4a3b8c1368e949dd33ba477082731d253ba613382691d151f7e8ec87df04ea09ac77047df9e5a099c77745e79dd23c9c12a8f1a8567046c1918378823708dc119837106d60acc8a187df1f92580485a94bd09da056408e815b023613ac26792f3294248a48c1951f1d565d4c2a9855b08a2179a7e4c7df217a0acc9ef47dfa2860acc11987df297a455c17047dfa2860dac1b882370466270489094670fbe0d1c5df8bbd1366113c7818f4f0452449248ed25b18e90ace1b582332bd20acca5e8f4285670dacaf4823306e23d0c79d8347123a1f7c781821b05663c5479181fd03f60a0c1428f591bce3a747ae873b1f9157a61b582331e860d148908a14abc718c47ad55d7870e28daae7c2510dda01da981c0c3260534e669c907aa6370d1c98d47198e3a1c62adac4470c164aea427c445220603f440a878f109d358640a94da82831df43c090c7103235840a055b1a4b6197a9a3c0a70f2a1fc49a39190ab5f0d7c3e687d51493462c8d88a48a4af0ce492b55ab8a2e111c053860b25764642ad4c5b7089a1992acbd5e306b1563e12a82591f4d56260ef93e9025e1402ac0c2c72a253da66f681ed03e63da29f7c4a927dd4b3626886d9259955961a6832106f1175e16c85d70dfd4be628b92f8a2c3343c8b09108aabb115497950aba15646d28c6c353231954be02784192a3d54961469516aa3f0244067551394620b2451e550ba31e134416d82950df9541e338867307c141ce2ba81b520e553c65058443141953be02681a700cd31362a78c4ca9db4c242a446898d461a22787c0211bc23c3c0f28eeca9b3132c25b4ddd8b12072c2f3484d8b12072c2f2479f8f3e377210ac58f042a2132a25c50b2d2e04ca95dc4df09c24aec1ff50f3a1e6512c25d8a9ca99b51647a154bba62a000ca4954b78f1a123cb87535d80064d72a4fcf8704ae3deaa4ec0fd14d94cbe002932ea923132ca4854978702033496c8643084d5246a1786b50df9522e10d8f02a8fb13ac2a1546b89861a54af492aaa8cb0ddc7815459a0220dcc813542f8b0e16148d95421a18e204cb174b7f8a162dfc1af540ba8161cb2a07c6c7208544462639110a8070164a4d4191808206427dfc21d044a3efa9fec58f0b1620b29e4c10b27914fde135826910814fc60a98168a7b7161cb5e53d387964c5a697cca51a8211bc69753cd87ee3462232c17508ce11942fd858f0ad54e561938a44a71b118c9c44c9d855e3272674c2af19d14e1e01c84aca70b15d40d4859d0b814e0e1d58076a6f3139c24e940e979b1a6c34a8bcc97832f143498bc0a6df19b42fa864ca6cf19e438253658382534201dc03b29994c3639a930ca6a71274a925351a1aa5bec8d9533b898a2dd28afc31522bd45de091870b22ed4c362c58ccca613153c2a8864aa6033f5c83481af1b614b6600980190195486625e9218a59754e483f52c7888e110c4ec529d89d2107a943d2871c5a414c1fa9056a50f4a1c83083f31c7d4a1e1f89464a47702440654ecd88823672764c36122661d2a416c82d24763b34751826f1d91492e60383871829443e325911f221d48ee4168ecd04ce09ac752522586de054c0b1417b804e05ec62b8068a1bb140438b90dc9c170eac8544ceb8a36382a17bc2f719d5487601180dd00cd46fe0798108a31b04ac9ed5175817e58ea895c391276e5bfa874c5090986463499b50e38d2656ba6d2c3b51b49431604384192e6942fe339947c89270d0c249402f805e438a81ec4b52d6d3a5e28593089cd7143c73547598a261d626b2c50d1d2d1c6e38d8d648fc300c43f045358a0e14d281cc20321d13c060b08f009df71b6477d454b8bea152a7e5c3e92d6907160e294e89b77146ca194d09870636ea664cd09019932d61048cc8842f085c65a4605812e18127a6c0cd24953d1638e95f89deb146c9bc4e7d897e487273cc513261939b606194209cd712fc91d4e51888e4092725c0c3260138ce09790be9b7759340664daf8a3651aa6bbc5192b1134e689591909a17142c9ca4cd9888a5a4a435c51510d6137c26e95ed232121ae28a80a707fe4d943f784e110d61cb2646c0a70a261e3c8b591910266138407c914697c3048c5f44b7f8faa25568d893f8928b0c44ae74137822e04da49fc041052e062a45ec03f168a525c854489b84c209947d348978aa25d3a448d4d91d4d223621689e290ff2f8c4b88447153504a60ba800500320244094479f9e9a0fdc7a2477faa0e25c42208a7a8ec715ec7d84759886253ba370ce3720c207cc7cd462f84c24f4a245c197158d10462a992c68777142c5f040fba3de12d48dc40e186220d7a06ac3f72059028628880a101f604d2066c0d511b6033445a80e10efe56dc44f41458e1657ba066c8bd01c21dfc44f80cd08222322078c94512a103362b380d50aaa038437180cd0d86) (q (ReplayFast.packedGroup 6 0x5b2c24b4911862a44da454ca9529fa54e445f88c112222a4440e881f0fae577c54c871d06a60ce48ff924f06120c5452e88a9152d577e1a095de9223244454c83532b964254542862d081a25ba488c34112222a5cb65896f14960c4405280e10f9a1f3c8c5878f2646138426a8138a47b0ce4305869524793306660835aa34b0d2c8d255fd86a6244aa9cd539152555860b19428aa7354e4ab094fd152a0b24ae08a212b5650f454c55ab8e2e146c96755a3859a50f2ab0d4fd152a5cac5485539952a53f45498a97059225bc18a83630f9e1e3cad555178a2e545c4a254fd89b629b2303c3e90c0d0506a7e80bf02814fae28a93eb09be560a92ec5b924b93096221843d18491c9e3058726a7df3d641088de6a067183c5294fe39eae21ea68ac83f1a292f2e9c7813a94f354e4a6d44db94123f8c5e590331eca04ac1a681611e022a640ac937b152e1c2c2528a790a8e115426d8a84a0673f8c5e58a2112de029c11c8237149602d49f78a970e2e0c9428d92930e7e29e4ab080770cee40ca9f7c1230a2a0c745f487690f1a2a1486395cb2bfa2a628f9c0032e392f2e5e58a929b8318c41a3883b9076198a5e5c96f014e4fbc7f18161069a420c2528f0117960c8c2a194a103f6379a5e5c96f014e189c05a8dc1179647ca9f7ca21152643cc4b7532d88a2151a879c3451989370631380b52b46125a640c6d91b8232027f1ca0921e64fbcb5a896f014e4cb41a68fe2a65b2a44879896f29b6204c86393ef265a2882b5ad0f327de2a4428a8a932d57110cb275697814e3362b4ac3471c4d3f8e1a38fe31c4d5a4e16a8fd12d86325ab46d4ad08b943ce28f90f315222a5c9f08a9912de475ea6d88132316475a8fbc31b10d7182c223886aa1e72a4454b8a2102464a9454c915721e647dab41c4fb09fa0c02b2fd16b0f1e5b7c2709462acbb109cb29c4e909f61cf2b28c6ff0dae1b2ab26c863231655b2848c1232bfa4244ab651a5a34a4bb2b1fc3472c79458e099916301cd58f61b79026ac77113cb2f56338a164fe2b18c0a52bc944ee89d957aac5f0c9c11d562ba2664542b10c3412c3d0af619c8197058e49c43e687d50f8246c415e92b0ac3f0c54ad753a7a74e1f52afcd13917d92fbe186831517dd57b60b48f3aabd3109c06655d7832e0b2c7db54539026514c4b74c518a163142ac7c42709664c3aaaccbe92a2f1384b2854c3aa92218aa5cc34d068e409aa5ac4ab261d527e227964ea93b0c8cb485483ad2249eaa1cc0a502654fbeb738a98a7d7029418b813887770d141dd495792ae47ba9f0c71d259d4d9e0ac84b526cd4d463068f58a65b048cafe52cf825614bc1a9935f27de42528ecc0b5014a389281bc68b0b663bea7ced5d71465387e45691d89be73e7470f8f8d03ea37ca70fc1f103e6387a7cece391f3a07bc81b48ada1aa22b2393c70b0daa045c1a4918110ea21dc8b591d10e4e1cb4b2e9438986718c43198c32a4130bbc3028500a3b352e49a895172c452f36521861d14c92f065e68bc0a383299418a8a00a367527450151459b323e4c0da903aa24b389481f81ed1fc93f6e8a2873a9f0706a47e04f69858228c26f6cf691fb637b40f28f829ff744947fd8f7b04de40028a1cf5d04f23a72892d58f1f0e098c81051218c3637ec8e68043259e42a2885c003001a02da876c04d0b3a520a875c4a1094616c2872c71706093f2627683049e530e041c1841f01993c9e12593de9e3309248754f119dee107a77fc4a12ea93bde99593e908413bae16a93ea9dd32b04a5a8b1e9ca750d40c74e359c6a15aa724c50d243138d628e87130d521cf2700c32519c910b62168b1e8ee70d2c55045238a461dca6e8c6b31c69339e2a88652977f118cb884bb581fa1444673925296af147495f8b572381122628e8488976303f454c4bad96ae46ca5d4c5f50cd2442a5cfd6ab293e3a9a5cec0a514592e6600a8007015d011e28e8046969f0014a614107806a041a5a6c5c922892d269048b4904de09c47534b499d8209e47c34b418b264f8a4d9c0370315264e2a7932c8c930dd47ac45e58532538a204d157069e179487286df0ead0eee1a78f42834b06946e88ef6834b0eec79481a51dd50eee0d481ad1dc10ace324928e8237046c159832d06f20d3c1dd90bd046e08cc20489b3177e2ed44c990ed169e02fc72a80d1280e5a2cb9c839328da2eb24c9c4471e9d102608d8f2f05660cb41bc8237046610244d68b41069a2d22204c11b07760acc1968379046e08cc3188f5b26123c6c20489932d160d3472a80bf1429264e85e85450a8e4bcc7a7851b099a4394361844d2e8a2ea2204c63104661b54876899287771024159832d02360de419b823704662d345df8bbd089e43b45a780bf07762b5a5cbc34d06f12d3611982b3065a046c1bc8f2f168208dc1a68b49168e113cb4a4b418daa0cdc05f93ed1caa1e8c62c887d1e061d34157821f1e460bcc78a499392fa26cc9f98992958f2b1c1158e48958f3c4477f821d1ca5268e09583028fbf193c98490d0881308cc4b142b388120acc8768367023608dc119825f1732268c5a08ac7172e111c05f81171d2d097e12f87df1e4e5afc0038eaa8fbf097c83a828f0aa655643ef4409846608dc08d82b3066e0d9c876834f217a102438b851b02161cfc1058ee91732268c5a08cc5158d) (ReplayFast.packedGroup 6 0x5a9c3cf417b86ae05ac35982510a2211ac5508979067241fc22782bd16fe205440f8a41062217143c282d714aa060c1999553049203e4afa80a724fa46d48458dcd009605eaa4bc2d72aa551de8a89133210150e61868e950f1e1f3ca1c545381fa2982a1cc33d27014efe9df879a99131c5c36b824b0d110cce1998c889a7f34fc515541da36241fc52653c5a4aa461291fc4f709f248fa83dc33b1989322e07e8c8a80bf12dc2d7805e99170c3483d424399162a946458243054e14445568977067a51c453292f9064e18c48a8887510f221f42e287810f7220fc3eb929524e20afc51f818301ca2a34053844701ce476c03185b327f62a0490c93c523694be619e86ab092e0d7cb1891dd8f9a13848ee4e958d5650e424b4c8b854e0c54645966d154d322e18a941d054e0ce418a897906be1f3c8058e950a220d5c52a8a67064e090416b902703060c9c18a835f0f9e45ac64580f905560a8434582f30e521cac30484e10432026caf24c8b83060c9c8b5878f25f24954099868b0e5a026c645860905e60862805c0fd201515f683f88150b8a12ec420857d08e54aceb6e907ea3d303f45334243854e090a8cdc33d1452048c8cd8a9e848f4a94a2992b28487090c5528243155a144454f949f12ed090e1ab816b062a3cec8f48247064e51dc16b8242a8ef0c54a0e9496848f11ac0859477048d525e1ab816b062a3cec2888f2f058225e45508a6727f20c9c40a8e9514a93b16163917a8a473b142918874a0f70d04962961106bd11d6a1f847481a71b54292907b022e034aa38c0fd28930c34a24546f8e160c54962544d862a59b2a24c2c12da14ace5118a2b256628a2a0ec63106821c2c4dd424794ce299452f833d048d4e5e1938a52a3d30ce455291e915354b163188341137547a625d9471154d467e195946ea29747ac8c65031873a10ac3f992c4a0171a6c97c4d65a71240b2468c64324851c6e23784008d570c4418a84968cc31aac199871122da402c30e839b09d219848ce871b2ce91ff619c92708d571aac6a2440d814a0d4c42b96910c8652ec7138e0d043637fa153c2a7081a298c07e835705be599c23591e8881b359415388d311a21ff42069031155110361538d650ffa103418a8a272b963ce6545876912e910361538d652b962a2c42b862d081a25d23fec2a71aca0d5c2888f39144e513419d90870f3617143fe8aa90a364714ab0868b243229fa79ccaa306a656ac554897506720c5484087cf1d2a2944798c327204d3a563c7916b2a2d342e9af8d0b10ad35961538bcd06722a74b4d8a269a171b7c8584bcd86ae22ea50fce951e6211bc79c48bb82d6255a353c6a7237122de193927a90af0d4c84a46fba6be1a9e1a984b5261d0c1e1a9812b060d199601986fb0161198627f8ce08aef451451642a78cc20a9c26785770d4e215c5e683572e4a0cdcb2a868b0cca228652d876912cd215e35383570e3a4e4431685770db24d7c42b81632579215e50c8a1d10ae287a353c577019a133c1ab88a1027e4a0c27384eb09da4e4431d863f22961a9a450c3570aee033426786d9267e4d7c31d863f250622848d184e71a151a9e2bb80cd099e3b9c7b593970d4e1a2c2d988bb1aca22da8a5cd0b052a33848d14d0b8db24d7c2bb80cd099e14b477d8d452296004400d811f1e9933b60b58f2e854f1984153941d19da2f3638e93910c8603341848311061a0c544548bcd1156467c39d4ced86ae04fc0b3846b021651dc67682bf2e4a0cdc6854ced8e3a4e4432186d9231e51246498a5f14b633b452c541d854e11ac08586d906ae4d7c0b38e9d01fa2862915c2c114bd342e8cb8a5e886711ac085835702ce286407e82c11d250a9e330922b054e1acc09f86d9267e4d6431d863f22da0cdc8d188c52b8a235a153d2cd289204fc36c846b267e4d64a5b8d450c8645b419b82a7057e507418a8117153e2a0454684331a1550768cb96ad150d0a9e153941ca45748ac330516d8706525a3fdd16d2b8501c6008800900e21feaa7ec2c714710a9e0bb8009003605c408482a6a4571b649af94b724564e8e18a8a28a4571b649af9359066e48ac15f93a2a96f4cfc32180cd0e3a1b6419486b324c60e6c2768ce11e89514e25d8a22a747465c511522ba67e190c06686d926be18fc31d922b0dfe22848d1522b8ce24cfa42bc0fd274519960919273296e215a21dc55b29f908c6163835881cb030c21d823101ca19940ca80632b0935ae91587288cc30d5ca29866112e65b3c0b18a2525e6048c05f833f085235aa330c4cf06ae5b3c0b191412c0242d419b84eb272218b4aef83150cc1577e5148cc512ed514eb6785112bbe12ec9588813103e206486387d7107e56dcb9e8a25089e514c840939306220c343168a171432198c30495f2a8a7514c51455df92e2288c8798a9aab6f421c4b054fd8ac21932a29c3152101024e28f8092a81712ec95891c1903e1f5c840c33906bd40de89c8a5e9a7f12ec8404a95861a0c545f948c18886198a330c35f0c161f3c3e9916b107e4b2481b8660917f182ca0548a9861a47023a1ca95115253f4a9c94531532288419f81230e862a444b780bf088a35aa3a1c8c1117e34fcadb913906122a5c3a18a5ca8a728849528a972bbe2a44a29881cabbf2884b658a4b0622456c4b7471ba42a077438d524f8e46)))) (q (q (ReplayFast.packedGroup 6 0x2eda153d2c90d16182c153872c8867108406642a7ab7649541c28866848f0e2c243411988864e9c84041158c162302072d193245d01c6123872301ca10cc08a811900e21e743dc834119161eec15347b981ca01c4531470981f204ca153c4971d2a4a0407040e580e210cc3fe81190d56091cb658309022a0a9c288833d0e122a8c0c1863122a221d443c887d0b8a1e043dc883f0fae4a5415f80e51516237407c82ab0d16111c8459219109249f246ec11900e20a9c0538447211646d40738849817629fc031909a848f091c3fec7fd0e4610cc08a811900e21444a3b87bb25f11ff608a80712cda2aa23ddd6cb15451e7607e8a628e13045403883572b022a8cb1592468afb03e48964521870e40b2219c07112e908c627691d4823308c42198521023241fc40f87d700e21ff411a8a3c8a43045408c907f1026462c0389151154510ce188807114a1091e18a8071155108c608c81150976144419e93b082f7029c483411980e22a7208ac2a700e22aaa076c341232d02f629093750d9e1a2c8af40a182464efc843407182f608c41538071014203b41ab915323b602f2076c35728e23d4c50c40a194560d5c6498f5314cd01c60388231054e028407682bf2dde045c649908714ca1e7416b91d1109228fa076c2bf238e28a2050ca2b155a0c54649908714ce431c16b87cd251a2902038c17b04620a9c1ab80710142454c8ed8433017b4fd46498a5e814328ac46e88df1926299c3598dd10652322494b873a80e30a9c1188071014202f49528a3f058e576a05eca29238e0b1c50a40a19456048c556833b0afa045c4884071854e05ec11880711a7e0d5c0b1846b26ea2a8477393b708d654d47a4407182f608c40508ee700e102861538247233502760f98dd6810b12ec9d84001832e0b1c19e86d504a214443fe87cd0f9e1f048c5878f10920ad48c281150232091427084dd0e121c344a280a101da294c3dd832700020c1405e809d03ae0212483c33d2bca47741af479386820d7a23bc33d0daa11ce90f9320846305ec1538b7f08ee36a422a842925261c8cb6593bb092e3d443558473120e08c43c98a588463144425e8387268e1f5473d80fd14b60cf411893c306b228bc3459416920f14442358a832a6a2a3c8f484bd1df911ce288896b12da259c25e838701fa428498284728f2703f4a1c407180e2241a3c8c4bd282111de0bd8b7f099e0a9c1ab84770f2622a448382db1dce1e444bb8a81147e2994053844100ca03f48b1479186ae0b6c454870b0f221a2c34d8701145e1b3c19e82c722f9241e45489071dce0afc762897714ca03f411a94389d8b1c2c8bd49079152241c4bb8a8114ca029c07e8e7ba15604ca483c7910d16241c9ba4793899e11ac3c98ee708ae48342ed82d709d239ec4bb8ec50d6e43447c5c57115193b162ed924d264939ee7738907857e471a3c9c51100e21e4c345879112ee2a0451f84412432019473d479380e201dc288879312ee2a0451f80a7097a0e1c22080650fc62a3422a8da68f271c2c18a846b0f26029c8e382bf0dfe174c1c88907058e3e72483d02d1c5a0c9c05a47939d8a258a2b6c3150e163b12038c4cf0bba4db416b868b0d6e1c142b680710f2225dc46d8a81014e12f41c3844127864fcc54647918a22241a23bc17b16fe133c1538511155a25e418a80a71f1647a453381330d361e443c988030f0246d423b8a83070a115c2ed8c7107ba2a3c031843124f93e2e4bc812b099e14bc23593c50d161adc8b28ee7257a115c90685db21a20a1437982d705320a5427384eb151e2904180807908620544ab4902f1f1606a47dd516592f2029c46f88dd099e11ac541953522ca12f422085dd05ae4f0c382856d151e4fce22a8edca78b133c235924d26da459422b920d0bb613a4992c6fd09625bf41ec8039270e0e64a9b867b0aa24c7c3295165948225e4288846b150654d422093470faa4a3284fc5db09a231c25bfc17b16fe0a9c99293f320fe204c8c588150f1e476c2e2851122ca03f436a833d230a1d34270862d2c06290cb64919f09d21a2c84f921914b61f6c52c5165a0fe20543c7881323164594345919f278a0c341888a42a7e70cf48ed922b14be0c3407e846b02160d5c9f98a4d015604cc3c787cf2e514fce1958eb7046a0b6a992d1db1542299c4278978a3b70d5c7a9c6b32dae4db411d4b7f82f60a9c2888f53067a513454f84bb057a4ec451f823516fd3d4e2888aad062a502c5504b7f86220c54529457d858e29020bdc17b0afa514c19c8a61061a0b044b98f5306b1090e1ab816282f7090c0bd8da9054e15f45bf842923b53b5e6548ed70a02104c32751db8c62146c391851128e245444b3887925f220fc99296c696ff47a4235810b0a360d5c11f832b2d8e3b2c108830d1b96029c4e4457d82f64eec121417b96fe0a9c121817b154e41fc40f87d71026462c25d83410e46144436a94710ffa46143a688cd1196298451d870f0e1a18d435982d70afa03e4aa98a4f06224ec25bfc17b153517f609880e686671b549f9417b82f60a9c19994710daa0cf452f85fd25d90cce2888a6715420c34a05417b84861acc153846b06ae05ac0bd9477062218c48a8887910f621f43c0883f236250743eb907f252a25c443f82bf29fa476c331927d0666554c2d9860900c609248df95f50086) (q (ReplayFast.packedGroup 6 0x14748f284851a925894890871724610a9e00d80e5017a01c48ed870281cb02f400d8071054e03943448481090a03e43dd8901103658e453047bb9456512450c46898902121407c903716c251245c444819bf60dfc24286b10a3a132c36c92df27261c449a094910dfa1cf42fa914f05ce1a24b12856a81cb0a9c3dd84810a1620845c1833d01c91eee15392df066e1eec072850b1043037cafc40e58a162df45af844301c91eee15392df066e2fac5bd830d024655da153c2a70f76208240dc50b10352086410850b107621fc5ad483b8a16037c55348219456289428596aa9037110c5ad47bb8db21c443dd8485224e0a4c90047bba5be0cdc15387bb1442048c285885524e228da3ddc50b0d660b5cb8c9159184a12e42998813218e421c51042a7854e2a84511867da7ba2a6a153c7111522121490082932251046636c933f0cfa4b3200dc071017a006c08c82a70f76206c285812306ae254cb928821066e215491788aa9037206c4b84821899614b436c933f2caa358c33e481b952a456a3ddc2a702320d5c0b4835712c22304265852d0db24cfcb2a8d630ba6190c35280d1233a395406189088cfb174c33e42a797de24445104119915259ac51189610a16289440d8a18803702f4038801b0231050e0918dd88037006c18a82a72746048c1a181170286431c40988490a16208429b42a780360c541ab8169054e1eec55686b909960c5466f86d91ac6174c46b8f448f77048c18a896f186a029c22290c8854f2e543dd8b808037006c153857d0a1634dc5ad8821888a25da2bec74510750a9e00d8a291442132c51182a712c1006e4108911118a142c00d81231bb225e200dc6b90996118c66f86d91ac6174c7a280110036047c7a68643272213ac2be91b6918b23148ad89f0918b1ae42658cdf0db2358c2e988c51e892446091896f1bb22a42410c35702d2288451187bb122226823ddc6b90996118c66f86d9259a358c2e98ff9249a01dc6fa88211e89046608c966b062a2a7c28589772c762a9208cc0bd02321eea2e9c4cb0d6a174c37e496d88564c624a9d037120234dc89c8a64920344e453348c1945628a4b328a18915b184405595ef28c6137cac94899acbe205241dca9f0246472c550482182e2585448040e581ca14da3fec2fd28820c0a3e9d2a517e90466514850b062a046451247bb817a288a381ca210ca744e452e448196f644e45f54157862a2a5a06fc4432332421a05ec07101be02f40ab83e5890a50ec9dd848082af25bc6d496cf2776055c22a8a990ae22a120abc71712de10a428d8a990682055c184830d0e7e2fb430486d50c62029c41d4157a8ee2a4a05ec07101be02f428c815707ca194c98984551f1625da329c653154a22a4a3b46538a325b3c26786b92212343c08287032626483492692e926da11548b090d500ee15440cd86531f1626c44f3863719e51c0e35c8d0f070a442407c8aa512ee1bc68a88875088e4d222b6d69d211d0feeac5813287cb51340ab40bd82ae0f9454b8515067a471c2b682bf017a28da1f2ca9702ae51bc54941578e061f4c28c96cf02ae2ab4454851710d62a9c989920d0852115454180a7151e0fec345939d0fea1e3c8b591492321055e28c96cf099e1ae48848d0f020a055c989920d26da4ba445680770dfe0a4c5568a41062a45120abc7d32d9e2ab45538517062a219a070c4cb0d7248da06fc0df00e2055c378833d12de2a44a6d8813102a207c8c5878f0fae4614938922f01c2138452e8a4b246628dc35980f9292d0a9e18a94db07ca429c40a838501f245ac410848682af0d5c0b5807101be1ff444c88c112ee055c454833d14ca0b0415341578a160af451f87bb02ae244e05d96969183513406f489992de2a44a6d88132316461c54b43e5814e536c6ec881509be1fac83c42a7a32a536a06fc0710256230406f96db0e2e12146fd807901f20e141538309061a33845fa89c9138a142c5fc844f275a4fe2153c2a7090a14bc23187170256147428083e51bf60e1407c8899014e41e49b1813291332504b6d889902050a9e4a096db12a6040a06fc0df062a5b3c55640df80e2230415380df2d9e1f4c488c0a70a2a132ca6d90a7102a03e43c787eb22d6464426f84e120f20e14243868b0e562ab23e9d6cf12f1037eb6788c1188a5b3c4f880a70996244405d833906be1f4c3c0925101c6037c617844100c62eac614491193e2029c28a835712260cdcaf2835f09c21f3c3ea878f0fd645ac099872b01f21a2c24391b7070a13a4b8a9347185e110498f8c28854f01c446084cb0a2a5b3c48882a7014e536c853881501f21e3c3f5916b2322137c2709079070a121c34586b90e562ffc40d8c48854f14544fc82a713e9244628a89f1187e219c62248dd871a121a460c8c12db62a62460c8c1062a5b3c61c48c192de5b3c61b91c129b5219e05395b52b911ff63fe8849862a2a7a3fed66d153d1bc64a086f080f3250403c47bb896a3fe2381d6cf15311bc6242807909035894081c4850d621474231852f02561c5c378873d0e720cac86d9121090101e638b812b06523384297851d0256118c38b8501090a37ec02186b109960ca46449399020642a486d91f5239a15ac03c85cd003e1c0c04b828321c90a9e2218537102a1e3c3f5916b054d1ee610e8fe48f3b08747e0472d832e) (ReplayFast.packedGroup 6 0x25dc0bc8a65025604d400d874304fa04d400d874300e21a3c11783410caa144425f82c906c242ec46c88d50f9a1f3c000918b0fd64c8cb7c84dd0e1e18d44178697014e0e1c200417b859a25dc09a801b0e8614440bd822e859b08bc18a8071026a006c4858742845f0b344bb8855045d0d8e3068d6b11ad08be13d8363059a28a4206812b0e3a0d4c1fc86f1061249ec8c68aa5048a1aac0ed81d700e212fc454824905921b4c46d8339252a495c3e687d102261edc406930f0dde4ad48f680bb0b6628fc540822f25ee18cc546427d80e212fc13e46f186a610340bc835714ca0ce4798823e881b05e4532835302561c741fc95cb019a1c6437d813500360d5c378868b081a0c24355927b046a0624a8f82e329ee0aaa206c71d06a604ac4a686fb00e2006c3848235081a294a384c35705c60b24b17900c8de34d7c36795cb0df6144403884bf00360d5c42483090d5649ec11a81db2a3e0b8c164800326e602c45a942cd859a09ea1b1c27b155a0b3603884bf0d2609f636982c9103509ee09a801b0e8505e61b1872300e204d400d8743097e144407e8699061a0b3413d824504fa05e4128810b2d024f7c75b8ebf06561cd424b81f310a10d8e038813500361d0c07e8699059a094408583570d8e0b7c75f414d8e2e38946fb87351c7e079c9048e0c826b05346a48134829b0d5c28c814d06c655822ecd42d06050d8e03882c906c614649f08a6700e21c24a1e8a6086c7053428c83572ac217640388519098e4f84ad18071059a0c341b189788bb31c244b980a70a2a14649f08aa700e21b44166830d10b905363848135098e01c40a685d914c2296421f871106ae058c8a045d9829a01c41668135098e0d5c0b1914110e617620a6c0710e1205345308a590b6e10fc09a851900362a444b380a70de21c468b38a668de3423471d414d9bd61c2409a943b098e146423186f10e22450429f86bb08b6458435493cf0ea21d542589215029a054c41a46f18de201c4ad188208de3208438484c70a3225cc53e844112e601c4166830d06821bc2410c071059a0c343848a83104225e22ecc9610bb225e2439c35702c618ac2148709061a21cc2ec8a8310432a9c22688208e1301c4164813506ae006c3844a9580ca2902548c4c70a325254058932f1aed1c2626385190a7e56943ad872308c614a409587171a925b2c28082df016a125c5ab86050e110fb627a83ec93bb24044ee43eb9e520faa545c3572b012a16b958070949712ac81e4a37835e5a1a510d21300e10c1e38e830693f3009c83949e7851a533a0dec0590379272626d8b00938b114c7e5463f903a01c200dc6e3003518ee31f863b0c8603342b5496d8a2655f24a9cd2d1a552516289938e9253143c57349278db63b72488c6f72d750fb627483ec9213162ca9d490780c6368a480c6e31251235e28b8be0918b1b8c1ab82df05923c92455c51710ce2892439ca251042287242ad5c100e11cbe04488728dd30cf403882c90da21aac97c84d522f904d603882c910aa22ac556834112ee01c436888d511b20d843e687cf0fa2462c3c787eb101a1d243a68515014e138426e870d026a251407c872f22120e143458401105e1ba2460c78f17d122ae42a8071062a3c34038831512f232343e791fe90bb0d049d5959690ab1c7428c8357259e1d6a2ecc34300e20b3488d90a31e6a03e43e8848f221220342ec4849aaf6217441dc7d723fd20860388519098e564240dc33916e91eeea1e807081bf4afca00407180e2006c06f874287171b041c58d0e8e1319dc6f646f1814e145441083588d3b02fc0abc0c316ed037e0ab884901be215437892932b4a4b9c214881b0d391bc642a81571092037c00d8709061a1eec35f960b1a1e03e41c2883b0de22a8a41dc01b15551eee00d835717ee2ff48a8887d0fae41f494a4709867221240ab80df06be1f3c3c78d8301f2582c00d884906ae41f43dd88551092037c28c84c700360d8c623415782ae0c5441d415782ae212406f851900361c2428a80a7120e4f8462547099092006c42a8709155521560ab80df0a324f820abc15701bd212600d89749077006c554429385260a548844363814e111c28a836310431f3c3ea878f268e4da409944738c6e0d043c9847313761f3424a84dd2ad51a7600d8c310d3a30aa384c70b0a2a037c05387930f9e1e3c8b58709228d1eee00d8aa30f761e4a40dc0df00365694545857112e91eee3e7878f1e3a4b12303c63d03ba181a381c51501565792344c3e712d9194e26095c281bf1a2400d80df153a194c555850b0e06298c18687bb14a20cac1ab907d05be05ac79247bb8682142c1af93b10f9a1f3c246918b0f1e1d2427095d88e0701c400d87430a3a1afc9cc861d14a202ac18889068d13006c3298aab06822a74b0f8aa88ca7037c5e6916d0d1201c400d874306120c3418a8aa91a92194a350c2df20211a2600d966b144d194e49386a0854f0e041c195e881bf0a9c28586530036289c06f8aa28ca7006c1ab816b0ca641f4b064653979a0a9c00d80712a72352400d8aab2c422aa2153c01b153902f636c85d30d4a02f2072c1231a7102f68ce933e8037039400d80bd02af0d5c3ad40e580e202f400d80e514424eec32940e580e203940ab966a81cb02f40388a208037006c07282a71bf60dfc26586b1249a))) (q (ReplayFast.packedGroup 6 0x51145364121824207842638b57000225a405284c708c6146c29481e102561c5c35d80b5029a29c43078e3f21b618920a6c4c70e2e1aec231851b0a524a4cad2814d22c104860008a5714e629d428b870b04fa1a54395833710da1e54403925314da14640008a750a2e078419a8969014a2fa4099812101f2442433f9110861b0394209830d15410d6e3088e3e861b1c0c5338709061a0d6c556430d8e0602ac53381230a2e0c3426d8bb10af90c363818709099e299c0f0851906c61a2c68794a5257e0c32384c7030e1207844bc832523b11c265558a67155a1a541b186c71762042c76c43638e2225e41b18aa68afb1a6c2be813a8cfb18444b6457d8f2e21bca8c441394ce039455087030afa2ab4209867d09b603f428b8a2b2e3610a40558611128a4aec907467da2fe058451544138e06104c26d9473155515f67808a2a88271c0c87b8a2a86b70c94209430da3a652ac7fd427b8a3a5cca072c27b01ca0c34550835b0af90c3618680e504f619f45e98bd117860d24162827d14a60c94378c6f1201919f6186867d09b6039413d87090da61cba384cbf10e12310a397d44514bd1bc6a8790268cfb0c34072827b15421bc428e87172e6619f2378ca9d14be1bc454f436d8daa45443e396e0861b18d4072c27b024603943918497061a0cc41b684130e5d1da61a4947a86db0cc4091871706da1cbe5338d3912cd0db628d852908ea131c85e871b1c4a029c4bc897506920b14a2c836d20190c36391830d092d1c6e231872e861b4a14186470982461984939430d8e0604fc0008a5714e60b7c162832b06920d5480140e584f603941864661a67a1e320d2c0530349039695280e512ed0c36533827b0e122954330830d0e2325e497384550ed22a3a384c703024600048e58a748e07000453b46f1869209f2374c6310c6e30322ecc71f0bb11aae9ae92608d2f4034347c3771e751986191847481df03bca51435b800229bc52f8a4d0662104a188c6370862030c487427b84f60c445118a4d15420004537833114be11d41a68717066204ac180851d2c7e477c96b84a51d565292188c723092e0c44267835b06625c5c50c8413acde11d21adc001143600044588a7714ae22d46d4851b0a525b2c38b812b020629c408591b30c623b5a188c723092e00041888a1b066228ac28d96cb2d8e289431890410c9e2ea4ad090b920750c461ad833106210d6e0008a7714e61b4452b96cb0e2e0cac538863106b629b408591b30a221a6473e8ec70b6616dc3278ef514d10d6e195812b0e2e5b2c0008529177e29dc538863114ae29cc16f82c52012193c2099005088e25a213dc35b149a0d6c529827b0002291452a8a17148605848bf878b0f22136a13dca5314a2295413d8a428ca3111cada8bca8c7f145c897435b8c7e0d6c1918aa12972288a31fc35b0c6b000453744df8c16305a206c6d5081911d69e484da881b182c22380a71b810ffe28b921a86b70d6c19183ff14560d1c200d63d1e750ffe191831086b7000453a8a5714ee1b541a392fb10ea402c5368c8d12d10c460b08f3a861b2ab44bc886b154d09f628b869522e509ee28b8695068e45ca117d2bb2dbd05e636982c90ddd044e36892ed242e4ad2034c02700d2315c4fc40a1870e41e2038c32b0c3a194200dc23505b90006050817900020c440bc834100e20b241ad87cd23164c8c270870280030d040898001003629347238a2082f301c4000822f062209ec0bc422f822600045428a4c81432a140898001149a0284511417986ae22ec5504113822605e4b07807082f32a140008a9b02260d0400088c3118e01c40f0801b12e20b241b0929b0f9a1f3c54f918b0f1e1c5c195861d264613848c8822f061a1d0c91a8a5e822709f4200817907fe048c08984750c7e204c863840c88eb000483d897087ff000408980712e56288a089c32b231a0914038800106ae0b2436996d306721f343e082b9022605ac8f7417980020d5c1ff840102f20c9c45d8167234228a20bcc8a902f110060008a85154109f613e84010f3218fa206d3b92b6d100613e83ff065600041ab813f02ce01c45508a9b0cc2297c18688c487ff01c4000922302462a7c31f8813218e4ee44bb42cd87ee40fa13eca8500022a845118001179909ee40e883b103d05e6000835702d65754000835702d601c400d835705925832000c855000104d622a89e8800309ec03882c90f7605e40008973026a006c3a187230dd2078403888cd11960b24117417984fa0b34000929302f229621fcd053274a38da166c0010e465b2c24b86ab1ea20fe213ec001026a006c3a183872526146c39187172d96125c05a80ab1c5a4edcad6873884f70ce413d800112f256ac4b0427b800209ec13e8723059a125c35580a507f30ca418ac0b51c490b362888071097e0b241b082cd0f9e1f4426f87eb101a0004b6583290a3601c4abd868b273259dc3048aa7014e111c1ff42cd86c21f4440687cf0fd61e3c00096cb065201c425f851b2af61a2c9cc96770c122a9c0539233088e11bc1fe427d82f201c400d835705921fe45338f2f20220d4c0b1400190aa0002117c0a7067a144403884bf0da22dd485d83610d1e1f343e7918b0f1e1fac8c296f909c21374417871b246505ee25f869308e90006166822f000201c4b078aa4800305ec18882cd1452) (q (ReplayFast.packedGroup 6 0x40b49c48f6325cd040617a807b0d76389410486651f26366481f82410202528487c836f201a06c408d46bba07e026c10c90d501a90bd681f807b03f6090471282f507ea40d422887991eca4a8c42488508be30fdc81683cb06bf0fd481a42f583f6389403d824103ee40fc03b8d9907ea40d41fb902d0202146429d93db228a046a080ce01141a182c4c78ad500ca2c5a03dc1e1034608cc03d81fd0422082c7f28e251f260204080852109d613b428d8519060a54fc17a835f095a16340018ceb2082087c0d08fc086bf40b4ac6817d26de1e9482087b30be6076217ac3ab0346074c0e0806d270e46fc81d8fc1205a3b2c2ba859d02fa1f8423787af20861f2ca9186e30b8504067f286090346348c69387030202366417a902d215256b400190bd25ce10a41af85190be239ca1afc0d706be262a2f8d22529ea0c0c38b954486bf035c11289830cc608841af42f5805602040be87a50f5a1ecc3bd81d905ee17cc73983f32082106481a41019fca07047e0821d1ce65bdc20c8083a5ce1aec81a407ba07e040417a85210a3201ec1049389139901ee3d58d991fca40fc0d181e11f2608643b187a50f6617c403d8083016239cc001803f2b1a524a290d5a10f324f84327884920822c7431b8b3885eb04041d5903f034607840fb81fb1f26389496187ad0f5e1dbc3e583f7205a0bd46cc96891ce614841fa8a208a4313341d595a10a7e1e64a8f83c927c201640ea884910690bd61d581d303820f2c81d8fc1206a19749c24101a07e1c0c50e81010a320bd410c883b274a2c4c2908b2685eb14640fd8e2505ea366442e898b01ba288242ec85d144340d429d8f3a820340fc50e8703020220ec5064a1d841243544e6c0d51c4920ee3d58d991fca40fc11981a303c23e4c10c876310761e9482087b30be201ec04180b11ce600fc20c896c8f573f940e481c104323f047548787843a39ca080c1e103ee076c0fd8f93020238921f6c229204d0bd698b80d48203068c96187ad0ef600ac38182f51b320fdc81682f71ce628340d192c30f561e1c015885d206a040420c903b0cae410217bc07d01ae02b2080c1d125d24f6c806804308d63b2c136810085eb073c0e981c1201a40ec7e08a0d0cba195c17b903520820bd4a979027044e39ca17bcd231a4e197432b903520820fb417b82b1204d25b681a83f12059021e0438e7292971e747394945a1961f6a487d0351c4a1aee1fa83f30d75242e7c78e7291b71b549d948d9883242c246ac4b30962017c7e048c79b32030c06b80db1c4a40d410484550cf2451456648c5846a02d2461ca0500ca27f23e7c07714721f3c6cc48ab84564102454c0c315fd21ceb51903a90df146ca8642cda05a0b34712485d888e10fc4c24855899a4cb2428cad118b24ada424c64f208218ce31886329077084481f8657207659a4b7a442f885e10fc6104835834607440e781c7037e40ec6cc8f931f8215d47d88f4b2709208622e9035104227bc2188c2c904311744789034903710c49789178901325a4534806514611fe650e806514291f4685689608f8f1f1c05f80c513991f1e4ca80c316d11e663e387988f9f25c40328a7a8f8f034473987bb817e03144c34799957225ec068894a86bf51841af4797a44a39ca3cac2251ce518ce59c863316451e460f28e248f1b4f547e0477f95c2262405a872f8152389226fc4df18311c46583869313911c263138635207d1c0e4eb845b20691aee81f95ad205919fe289965a8cc318c44c846518c62284a31ac63515c6184459b46358c16183c24b448382ca3cea186c30d206630f21b1d5b916610c36308860b179d09f66df8ddb08de3792117c6d10e162eba09dc511244e2024401879710d204ec270957282f7145c30580a70ca1027679b809d1dc505160f0823e827302ac71041338aa65d02090c34b1c4d039607281e1016a04844b880a5027208bc0908a5f02720c340728a9f0e1604cc54e897128c621b43f88759150e184428a80a5115a219caf7838515364aec84f877e826725c4385946310da1fc43ac8a87100e218c8c580a5266e494c31684db28c621b43ca86110a2a22b4af78133070a4aec07c84290efe4ebc26484e9090504e631a8121861a03940f0812102720c940558314827304e40a292a514c905160a281e1016a3d44712827d09b6042c07e817a84fb0dd48bf4145824609f40a28a6484fb19840f080b51ea242f41ba8e24827304e40f08f51016a08be1928e2482f707847a883628273078409c84db021605ec13e8627045e3d64209c60f0c222a9213ec1e1016a3d446e580fd14ca286438581612546518c9bd955d0176218c52c903114b505ee26d810b03c21b1c13e867f0c4e05ec5328a6314c22f1c34980ab016a38f20bdc1e10c4e144407e841302f6183c76a467f8d8e042c26d937b0afa29945318a591cf24ae4871466189b61b1c085857d81fa3b64209c69b284e2aa20bdcaa502f62a8a13ec161143228a468e8a26845f058451488ab12c104e67a890bd25ce05842148a290a2e184433e822e82430c34072812102461454055866102710486072827d02410f963078611183909f60008a1b14ae09f408591b3000207844b480a506c702d46e5427d87ca00044b480a503c20cd418a412181ca0484186414d870e2f5a090c001143629cc52b86d10242) (ReplayFast.packedGroup 6 0x3fe0298e25207e01ec33c852107a9021e0298e25207e01ec043807f07a9021e0298e25207e101406a4053a07e01ec29880b503f608247f28f9300923aa43d58053206a021c07f903b03521e3427140ff879a40d2043c44512f9014e0438052809302d410481fb1fca07842988d99009240d40bf80ff1ce6088479d963d02d503fe05a81e104123e4c3b187af0f9615ec0fd8fe5297e42fc816904101fe087c22f8fc1075644340c0903a89c7020c73943d7973653120bec66b26f9021e143903b03523e7c7e04053806642cc7f281e70af60a1c81d805307560f2c816812502fa41043d787cb0301014e01990b31fca117c04389e100e639cc029879c810f00cc8598fe5038208d47e080b3043a021a143c67907ae117a040c445010105fe7c98d991a46349c0d19145034e06c433c8fc1201a05fcaa741818cae4d0a07fc6550cf219cc81d9041076a4d0a024cf931b32348c69383f1205a01240d19145034e060414340498852366401387630f5a1ebc3b787cb088a138c2a785870b2240ec82183b70cba28dc07f80671f82403402488350339138e01f8d9926e20e641d584c900ce0124025804d1ce63f04886916f292502b622280ac87133e4c7128d99004616341d584730712037481a80eb079215d481d44739f2636640f081e50a923f9482085fb1f1e325c88b8e730caa40ec8a285750b325a24a4085c08713389403e8f93004602b43bc87a90eda27e481d83891ce64434a778fc0871319d464b8fe51f263894b4482250346069c1c4904088b306a49c28f4b258510167c981f31b32008c1d5807b0a620fd481a83c9207645144fc87ad0ef60bdc73990bf2082195c7c043ef8b1e082c67a43c383ee4caa1d7c21f1f82070462c4125a17e4f544a5410187e640d2075c07b0a6203ac81d89f90f5a1dec17b8e73217e3e3c79d90411fca489408040eb8cee01f403d85311a46349c2c18c971fca03ac05687790f523ec40d181a703623f0480691130b4a292c37a83c281d7035c22e8e730832443442440818886276a03fc65500f614c41fa90350cf219cc820807f080a116203fc5ef207616642b78d9900f6348469283f7205a43547c9914503e61d8c3098f810f4a1eb43d7850707de26d426083af10161f2c40988170c7216fc8c586d10e1655b424d84e301d601fc092407d810201f44858fe487ab14c422f835e879b0fc4472902c8713313c7e041d98b1a4dc20c0c3cd2dd1028e1fa83f3207e42bc816409fa1aa5a8a046c3f32059020e112904080f701ec046877f016a3894041809f0146483427684eb09d24dec11d816106de15fc3cc89450605028e906851925260eac32a81a30bbe073c0e481c1207640347738f931f8200ac9c288290f4e5ac4128826f281d027e041807b011a02d4712877f013e115433990410cee40fc03b81c90f323e4ca4181f315ba18dc574409f816a028a041c08d016a38943bf807b1b32020c2668457206a0fd406e903f0cda19d4820973907c212c4b3a81808107023405a8e250efe01ec04f903f0cee020a04fcd99011a02d4712877f00f60fd481a84550ce641043cc812b2906060406b8f3b1ce64894813809f04463f9204fd3e9013d06064c386371321027e6918d2701ae3cec739853b220a1c84280408d80f6027c4c4818103b20e247128ea9006639cc05880c3011a4c7c58d4389846a17c481f866d03fa5394b7b41d980f6027c11a87ce830308d45678d9900ca2c440ec8e2501ba060481a8677207d07666cc82091f2645140d881a7201a07147e041819b3208dc1fa80d7206a3cec73986730e064fc48208fe50203088c813409f80f608d40f086551a46349c04f81010756133490684570a32060433686750422082c9c3904120760f647128f931f0206a446a418180f6040422b9035013e08d481f866503f60fd47124101813e01ec11a8076813f01ec11a8d99013e48349bd8457206a040471283f501ba40fc4be867504164512080cd9903f608247f294a1244a39cc06d897d043a4514a748fc0813f01ec04f86770422028e973890e813f01ec81f809f1c4a082405191450cf20a1c4b640a3846a25f456588c7088239cc81a94bf0cf221ca04fd03f1b3201ec11b82350d760fd40fb903508aa19cc33c8799228a215c4be8ac915ae2b3406b847280f7348c03d8b2d11e623d44c4877f1042111c0f0903508be0eac0808acf09fe0f2c1eb83d5205a40ec2b985b50b722cbc38481fd0422082c7f28e251f26027c05181a903663f0480693d5208217cc0ec87b50f521f743ae818107120944348846b20861bcc96092e302165a92384cb2d159e16e4597903f06c60fdc32b873b0d6638948208ff727aa3e0c7c944ff959e2cb422390351b3213fc108820b1c4a3e4c8a280d7034e39cc8868fc089ff36645678d231a4e40fc1b187170e7613fcb63851d0e060c143848e2504123e4c8a281b112224032384d03f01360fdc6b282188e0707dc0fd91451c4a14861e480d4820301ec3bf82332e4101ee03d8709016a1c8c7128f51092d01ee381810103fa01ec41d85210e070404105807b00ee1c0c4fe4849adea4102381cd991f2645140d385831d323f0217ac24121f20dbcb75811a820301ec17a81010e0620eea50824106de0d3442a87988e07148408046658cca00cc2bf80b08ccb40fc712821907ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f84a808e1c87730dbc1a6834f0c7216644f7898b21da266c21483b91f311a4617a96888cd71d8c7a58a368ccb167c46c46399bae035c72642f58756117a074c98b0002274203dc9d500ca301a013c027256e01ec7128fc1004a18e401392b700f638947e0903f1f2607cc0748a2c804f009c95b8025000201ec7128fc1207e0bd47c987030cca269411b866b0c251996053802485eb19543718025000207cc2028a2d207608dc33c85db1746269481a844b1741009e95b807b004e0bd47128fc1004a18e631c81f71fca0904348811a8c7302ac5164067809a019a17ad2b700f6389481f8f9303e6009c5168fc101d3090417a811b204e0ddc0744027a07e01ec71292b70dea3e4c01287090e06199431c80371f8240347c29525004d1c0e32a8e251f8240fc0128d9900461c0c81d856f0e2208dc5168831014a5a8c8764711804a00044d280a501ba28b481a81f70ce65bda381ce250cf21c0c81a804501191c260008ba5135e08dc5ce4703804a000433c8589206a063c06e823713491bd6012800103e628b411b86bb814e2692348c21b2c791a361bb82408cd70b544d946658ce2162475e96f68c733cec1bb816a8c2733d462d85930dfd17ce97184b68be3359c6eb80dd1e6517be86f86bf271116669f4864f223e4cac2cc45df831a062c2a894348b8346cc52b45a98002283209cc611027101ee2d4807b03f608f22dfcc1700022cb203dc5a91f823f9411e820905ea01ea2d4c5a90b6b07ec05a45af86d60b54a3c45a9adee19cc81f8fc11fca40d41f8821d205a52fc73945a580a654121d9c3b3258d16662d484208b030d7c5a1457b889a4b1a2a6c54d20560edc6c8454d87620ecc6ca45398a423ddc12b8ea28a4309541368eb289ff13fc7c68d73036e3df227fc4ff036206cc6ca44ffa00e06d46c544e3a20a501c6574473833606642a78003031d10162ce85750b7e3d2c7ba43ed9ce236dc0f98e58879b06640cd800d19ad0f1623194d8877b131c70f43af817e1fe21c4c71116110df664a818b031e0b5435b86fe86bf14bcb9842f7a5fe057a143c4a909ee1d420ded2d100dd019e011806682ff4e241e492e682df347c68c846f194505b61d5845a824b0eac1ca4101843a01f473940ff8f7239ca075c1f7047903a6158900c815b19cc91088d92d16169c9af40a383ee1804729407f80a63f943c380531fca01f679d922500f7086c81340538c0200b2017c22b1ce63e3cb7b402d83f65022015d02705e6009e1578ffc804b009401383ef004a021c7128f93005a40d4017802b00a607947f28f8f1ce603641f9902d0b1a15248209099080e261a029c02b005a40d403d844512fd00ae0169035005e3e4c0128027010e3894015807d00f6348c69381e103fa02b47f287790f520fcc81688e500720f3c81d85751eea068c0d48fc127aa41041128e7310663c7c2d7402f804a009c04380a31c4900b67c98025004e021c712807b0a6210a433b845f08ba0f140168627005e262c4bf81e51fca3e3c64b858b1af225bc8818819107e4094316965c805f00940438e25015200b4013807b0a62009433b845f078a1174214860915c600bc31686631eae210a017c627208200bc213969f09d213ec05c8624805f3e3c1d78fe4805b009c03d8531004a07f47f2812520820ebc3ca4027804a009c2c7820b0a9241040168e25005e40d4794807f020240b49c488310992072c0dd83e11f820e8410f80530bf63f92017c025004e163c10586772a5a18942fb802f01ab4e2490092be805f009433b80270b1e082c2a4807b0a6203a4a968c4d005e41049bf84a323e203540758661131503ae0128027005a1cba06ac027004a163c105854920822b8c3188ae8805f1c8c0e58ddd23c621340c788310756094437186b3008240b4821802f1d9500b62c7820b0a92080401e82171fca4c540dd8fbf1ce5009e012807b004e40d40168e2501aa40ec0758389011903566cc8027206a00b471280dd004a01f47c983b707e60354816858d08e503ae33a8080805b021c01240279b323e4c01380250cee021c71280e907560e24816858101d607840f2847308063f942c585831f1e410c81d91451ce65a243b587a72d6200b412891d320ea3b2a074c0250cee01ec298845e81ab009ca2189f8810f084405a407fa1aa0232029c58f02e238d43144025a07e014c712835f00a6389481f802500fe3e4c7b180d480ff01ec01280531c4a40fc2f88531050e40ec214845f0caa19cc820807f034601da03fc5990bde07cc0b6856f00c64b0c7c083f70f4a1ebc260902d0eca1f2c29c803925ea20442df881720861f9434683bd06fa1532012c08700a638946cc8023207e01fc1d580251ce6035c44183f7205a0f2481d80ff034606dc41890df201a07840fb829705020bdc7f28ecb1ffa1dd4074816e81ff15bc06b80232d1225f43b581bb0eee3f0417b860f21d900960438d9901fe40ec01281b7035e40340de8fc0804b01ec29890bf208203fc81d903f0ade01fc1d580871b32014c712818110561dbc1fb902d0b2a01140bf81e10326063c0dd81c71f8240340268025055e3b2c1458ffc82ff01fc07f807b0a6242fc8208087207640fc2b783ab0302209c3d9817f145a06ec79d8fc1244a0fb20bfc0531c4a40fc0fb96b31fc901fe0298e25207e01ec298807f08bd) (ReplayFast.packedGroup 6 0x5934395467d858a299232dd64920f916fe1628ab28b6b1ba49014473928e1b1c0858ebe880f4caca3343158676045c18a43fb80022bdc56085130c160cec08b82c12ae10c5630696570f42135c8e4421d867233020d9c513067e22fc27087a0827b182c33f4101907a199a05cc969014e145c3858309064e2914456867d07f5023600089fa810f0b2ca8940838e86272203ec00112bd01360008a111e1a284a019c9d308823012017c97500ca29fa015d72100473664011802f005619b433b82390cea08dc81a903b076e013451680331f1e16d47f28f9303ca0c52019d0411ce6036c2038032809b008c0158675046e08e40178473228900ce4d39243135100ae0178023005600cc7f2804d1f6a44342da9041228a06cc11e404d804600bc0158033009a3f92019c1fd0066325a026ce73010600ac627802e805700bc011802b1f1e3f9409e904102023cea015cd99004639cc01580d7010e3892015ce73005e070c81d8233009a41041128fe527d2541403e90350846196c015407d8172008a026ce73005e070c81d81bb1f2615d411981a31b321f647f2808d0046021c71281e51eea1eb43b78690805f008c7e0804d0cda00ba026cfc1004601f481d804d005f00bc820404d804608747c7804d1fc908767398d99035e008c11390272c7a046c1a794ec80fb01f4011821d1f1e16fcb7b4703841608f210ece731f82008c2c1821d192e3f922dfc0230b0610245d4407d8b7e008c7c7807d1fc91aee0f0937c8b7f3f0473982330b7e1aec113821d204e3f941a78598811b40d40118549016a16340468e248d7722ac73945bf9ce63f042df88aa817302e431345bf9f8208cc35d80230466152431385bf0b1e0aec0ea46bb9ce6008c8d788aa8b6b06ec10584728a9b15342da4697a10a02d2332c88d13dd080e2fd82030b1e394a31ccc23184e10ac61645bfa6fa35e422f45b5a05e364c1da9028885f110c2174433a95214021eac0772a6e134401c83d880ab01541ec43b987020e0c219421b8bf6086a11dc5fb1ca5086e38b9588837b371470d846f1c4502e6b4681bd09d213ec05c41bd8c4a17e4b4640ff8b165b0204fcf891fbe079470c4049aea2375a012c0350379008e0118049219e3e4c0248023013e009407f82330fb103fe81f8049004a014c7128023038236640d180ff0435009601181c3207640fc8208657004a18e411983b8804b008c0e1903b207e410432b81a30092009400080ff182e16d471281f31f020eac1ea40ff804a000411a80b5038a291204fc023189e01247c9903f004a410404f80ff047640ec32b85bf0b6a389405389ac8b7f08dc51683b9816a071211dd4e9004507160f98e24813f012404f8025000203a452281fb0d763892074c1e10475027e0118f9301d240340e294e52289012604f80490caa3f9481f8023037616fc82085ab27aa3ed46cc94e9033a39cc81d866507721a5c516811b044258f234bc1b70d2d19960dd82408b7f06ec32b94e92075027e7c980490caa40fc011809f0346070c0e0903b1b32195c8209721046602d4712821b8b7e199207fcf9301fe008a024c023043606ec10d8049207e3f947c981e70c71199609e8e728c7300941198239234e26da10dc023189e086a1dcc1e103da442c712421b80463f9402483b9208218e410d868f201a53a481d81b729ca366231cd041207e3f940f081ed1c4a00f498a879487733f947c9804900460ee46279040877340fc0f3802301fe086e51681b382360406111963c81ff1a5c074c1b1036603a2024c023013e06ec04f903f1fca009400080231f26079c5228219038208d40248c1681d340eca688d98813f008c6278fe520823cec11182250f2e409a03fc6391acd00ce2a7855118fa0672015c9e30c6e27d2013c1e103bd008e0198fc1207e009c015903b00fa3f9401186570cba410481a80ad1ce6089c2004023834608cc05a8e250ade08e403f8f930392008c1e1904104521002011ce251b32008c739822b044e41041dc902680ff00940f980a7136d01f67e0804d84361002015c033004e08cc11c8fc1207e068c0e581d303a23e4c6cc900d02023f9405a8e250b7e39cc9959041045200aa019d03f009a40ec7e080250002009c0198e2500fa07240e78f93201a07cc5228235043203a432b865d208240d4a978e73044e00aa03ec0331c4a3f04026903b207e009c6cc807d00fe195432b865d208240d404f8fe5043a39cc910927b2d15027e32a81f7047d01fe6cc80230ade009400081a300fe3f940fb8a45014a43b41d5809e80ff0874739821b0e2101f60198e25009a40ec01280011f8240fc01381a31f2607cc9618a450f5e08d410c87cb0b7e28dc7399035015a410432b80e8806701340128001207e009c03e81c9006642cc7c98fe503ce1eac522407d9f8201f4104803d262a01fa03ed03b1f823e4c0ea807d0cae1974820903500a642fc07f407d918a1c0c0f3821d106a39cca5f96a2809b3f040128001207e009c0d181cb03a63e4c6cc804d00fa38940f992c3148a1eb411a82190ede03a42df8e730e1240d4332904104521c4681393f11e751c2606e921d0892273a2dfd2c30f5a1dbc1fa8691206903a605380e880fb16fc32a807d0e073f940fd823e80fb3f0403e807f80fe39ca2dfc02703a640fc46280490b7d01fe03f88aa8deb)) (q (ReplayFast.packedGroup 6 0xb1436985130d2a182c725886512522bfc26289c92b3e2bf211fd59905922b0c55f923d1565038e371895727c20b7c28c853b141a111c07182c92035038e37182df15d659248d98472803704f419a804d0dc60c24ae580e301a2006c05f823f15d62c2457f86d3022e1a542188345052a2bf4262839d09a64f1a14ac4570d3e1b1c73f423f85920cfc40d878d269a2bba00dc6e30b7e2ae4061801b1cdd038e02695cb027a4d7c1a9856d23d607e418340c186a61a8205cc0e30182078405a895f009a0784b7380b881c7078411f80c181c60134ae580c122ae5b9ca82898d163e2cec316843101861ef2060c04d01c6572c06681e1027a0cd428d93e113d210a414a832d06b2030458388e70fed030619f80c086b3572c06688810fee2632196d5cb019a2c7c47687f6852b572c06688e10fee2b02071c04d01c64554251950506ea19cc2a340e3809a038cae581e1027a0cd44c18aff0a364a4c3d583e70da6030c9f08afd26322ad4262839d022e0d1426940e3809a572c0f0813d06120d5c19a851b25264f8416489e90852038c4bd96ad130d038e1ab80e30dd22ae41ce83e70672030c3b3840a81c70cfc3dd80e28527149c9f6413d827a0c9c190823e827b0134ae58293027a04fc3dd95d2852704f409f832102c50a267a483f71eb104f6194813c843b18b410e40e386b21e0c071413d809a1c7419380b5027a1dfcb6793910a962b0c558835b12f504f61908a03064e02d409e832106120a24558897b1582184405482c91252385c149871085130c9c05a804d2d224f84183851904fe0a2450782c91c2e4084349872e827b0c9c02683210f2a263c3c38a5316125a4405482c9060e09fc70b404d8f72284c3dc895f027a0d9c0268295061219fc85e90b509b6140c1f287a5065a1ebc55b8b130e4e2bb2196c3e5052a013433f90bd09b645c409e82d5065a11dc05a86b68cff0dd414a43e5852a1e9409e8a0506ce27ec33f8a072b4a0f9233fd3c70fea1fac3ac832313fd0f9614a83e5140204f450287a5061219fc26d413d8e8e04f43bd82950a620c2419287770ee91d1e4af813d8f721e94385877b052a0c245068447027a182c4318747140e114484490608f4b1e9414a477b852a01349bd83731dcd0d9e3e5877b052a058402690bd09b65c6c21484cf0f4e0d9c78387cf07ca25e45418a67154e029c34d860b1b8d0d9e3d387cb0ef60a540268161217a136cb8d842908b61f3c1b38979150654d45478a67014e12f434d93c286cf013414a8161216a13b4b8d84cf05aa0d9c9b347cf809a133c14a877b2e2e2ab23d3c7cb0ef60a540268161217a136c267971707564dec4bc80a706460c848f4810b0f4d1f2e3bd8a128f7b52643ac477b8ef61ee6298830907ca03923d3c0b50c4e1e2c2098dc88ef70a541f2804d02c242f4267877b2e2e0c2426d8a11140219fc502477b92be0a541918295009a05849bd83ab099e5c5c05a80b90f151ade313863527962c5c4c2835b15b511de9db90f50dfd0f96190829588ee013414a93bb0ef50a5623b85310612039414a8477000225a419380b507c90a5623b85150002013426787a7052a29a445888b514da25a41c384bd014e11043dc85dd26da0b5c34586b70e0a4f0c5358455124d1ee65348969088229b425e838700ee28c403287e314d611546aa93a51b390a5602687a7099e115c77385db05ae0a54a85924d09620f641f08039270e0f541cc867b213a339a3d9c2c114011ebe33f8a008efb03e424291b288ef1eb423b832b047d11de50984771405030606092f10efa038a23bc04d0f5a36a422a847681c702a407147ad9406284c50883092cd919fe289867e8f5711042188b0c88ef0c2423b8a068f4f0a4c3d0c6b91bbd0f96522862707ca561a1adc0a906b51e660d48d848b830004539422f88d600042e0404d8a620c2411780e5064201323bac627016a25942098f511c7d01361178001009a25a233fc387097a1a6ca1f8470845f257c026c775009a0c8c026822f016a19fc3d283250a32131c973879908ae27fc30880a91c7e47d448491608f3302d43cc87a08f4b0c94508422f8eea08ba395ce9d2eb63d72117c22f141d19fe190804c845f013419287751426013426d83090a1a08bc508870b0d2619fa117c04d045e284434987bd02c227ea117c50d06ae0c2419680b514221c2c349872b10da201c871822f02221e2a117c0a9045d1e8631386351c7d1dd63ba804c845f18447218e3f2a66445205cc6350f4101360268a73009a14c41848a771406039428a8329064e29d4522886714e202e411747a18c4e561a026c001141e0c243d0872300991e8600087a514220cac3d080b5092e02a4b6a47a586521e723d0c0012c391e760008a108f3302a44ff479780022812293d13527011366060839d098a149c08b86d309b221823cacb3b0002307a3c6cb210002303a3c3cb6f00022b0a3bfc6d9099e3bec14a87048ef70c2429880e48ef34f7c3638a652a0619f407e8ebe8eef0cb407247758a620c2419080e48edb479c2a1476b8b6619ea3b2c00114251d8e0008a08845f1b8c28b8083097e1a4c53b822f0c7e16cc43687f1100e11c41c2838714d213346388a6b0eb225a23aec32b092d1cbeb9f8ade8e232dac0008aba8e132654000897a8dd32d9c0008ab68d23272c00089848cff) (q (ReplayFast.packedGroup 6 0xb541a685d312f22954119844f2c6629042df881f1032065c3c2883f1f6e3f1c7e082ad1f5a18d435c8ef3051e3d9c75681b10bf918d637f8fd70b662e422e9c50b17c6593a2e0d2412cf916fe62c8199023a4c3a089c4c3022515f60f083290b7e15f42a5cf3b047a0ddc2a545bf8a2a0784194831d047a3cec169854a8afb0c74552454b80564034b1e81c105623f02293c347154d145e28580a5089e49b228ac50b07f725dca4f8aac86530ca4042432186860fea042c321000202145084321810a0c8453a4293868e4e2cb2f887484ff23dc0008934810b0a4c042827e85270c840428292864f2b140008b70810b0c9c0428765010a0c9c1908a76864f0c9c18483412b5d0c9e2848309064e0c8452286112cb60d1c249c863149221b2239ce0d03e63dca205cb6d00022af21fdc7cd0926431c8c584d709aa33ba1f2c5a914e10cb625d92a0862b059c7a14295a986596a123c00104fd02161238001010a09fe00d8a0a810b0a54123800106ae0c54b92827f066e284400083090a1202145044315848e00045088247065a00045068001061227ec18a83fa865b5b3c14a427f8db23fe413f4295848e000414a832d064e2b921f1c17528360f8a123c321048d0da628487fa848f091c1f2836908e629d45018a1b0246102c538827f291a29b2205c12306120c9c522860d0156110caf8427f8db21ae426585d322524b3494f827f0815134e26586fc88e75b3c1f2440b890e0dfc1ca800924b10f9614a939486d30c84123832114ea0c9c522829514060da435c8a6d2d9e523c50d436994061b6416b910706d229a44da88131032431c41f83e5255e286a1f2d36d14e21b648dc862d18d50da636c82d7220e4db4601432d86d2006c1f280010dc60cb41938ae083730b2c93585bd00ca21643d881b887cb1b8c19683e5272d0fee19389fe87cb571c40f87d72db20da63718321065a4e5214ac321052a1e54196c32d052a1e721b3c507015249b2196c2950642006c1968c19161257f44ea80bb014a3362196c29500360c8460c8b0924ca2dba14ac32d052a283a1b2d4db214a536c22288150fd6569a1acc01b02cd0cb61968321003622ea196c32d052a488c4fd432d865a0a54190801b02d6260cae38813218e4fb44ab8ab4865b0a54190801b16050adeb2f8d60852b000414a832114e50a56060832105270004123c01b14dd013628b804c847f145cae388c1102906ce165901c82f7132446e40e380423d62060c8992b8d02e62648246809b58cc40a878f22d6556200dc0b9009a455c05c832501720adc02680b91eca030400d830909b6038c363810b02f615f453090f312cd05ee50c8a29144a258407e817a81c70c8405cc04d0172038c0abd171027b5b3c0b140e38172146c09e801b00020134071832b27c2196c16f80ab016a058c6ea40b9809a006c06080b90dc65b3c0ab821c8173006c09e80c1009a000432d82df036602e4a9c41b3800211ac117847282af04fc0b180010b82580419b8a71198a25a209ec01b00024e540a280c185260adc00d813d02160a4c26d829503660134060823f1eca572c1848f3916c603f40ab41b38526013426786d92e4a06cc99f415781a21b1c4ce89dd02ae391214ac04d003604f414980c1047e0c2414a82b786ea42f214acf652b96136c25f86e302160a543bc87c911410a5606886e30d8e042c48087d1143203f472242938036000415b875b14da006c15b8293027a0134ae5800106121704b92833714360a545358123022e0314b768148856f0a4c00d800114e65b3c02642938036000402686e3052602e40414293809a006c09e800101822914371846b021608bc38e800105be196c239851b2526187439c93b71d720e1c534413d8642030400d800127290306026813d22ae04f4060804d00360c241ac832d06ca0d3c14984db0d8e042c5548a63068a0ada1b2c1230156572c14984db176a2282149c2932a090cb6026813d1eca0cb45134359864a04f2196c01b009a04f406083092a0a02ac7b28a192d02136c149c67325cd04f602680c103c20cd428d93e126ee006c0008a7300360c2402680c103c20cd405582930246000414a8bb502790a560008a568527146c9f0821d8002286a060c3210652030209ec0b914d90306026801b0156572c00083090182048c28a800114d603141a28117283e0522060d5cb14ea286c37d885714d625a405d862d08621ef205cc51927c21d6a00dc04d0172006c09e80c083670da41b292f30cde1c1209ec32322ae2b92060c0b901c6257c026813d0036030438e8309052a06cc10e832d2e4a0cdc1498a02865b2c1c59d83fb1669087655a8ac315822afc1609391088e182c10e41b395d62bd45598af9022e06ca14ac01b009a04f4060871d0612572c19683590f76045c1a293ed218e1f349c08b0715fe1b6414a4359809a572c060871d06122ad45608ab905824e442188339018618b43b39344865b1c7457b8ab315de1b6408b87bb052b0f9c9aa40c1ad9e283a00dc0b90036030411fc7230662125a060c13d009a006c7b286e301720c8c1a78ad9092e1a5416280c10c4e18d4836901f0d8e0dcc85e40c19562572c3dd80d12a29006e05c813d009a038c00d898f1306260416486e328320ce4060870881c71c8c3ae401b809a04f4184801b01c608fc5828aeb1612) (ReplayFast.packedGroup 6 0x25d213ac12b00c614bc13a8293064a1c5c13d8a67155651cc261881d09b6205c5df880d25561a2cb29427b852a09d41a6829300c604a413d84c3103a204c40a881723161714406837324a6136c28e9207255509ee38b832514c62a8c1a39027109e0c5c26d827b14a10a5613a86d5069a04ac14983250e2e0c0c031852f0a16259c4ba84c328e6136c28e8295177d0ad67a88e24852b14c49f483472e6625cc318887f289d0a4e13a8293052a2ab4a358aaa852b0a4c13a80630daa0a544bb8aa90cfa2aa4261881d102e203495588150f1e204c8c587c10a160d1c991874d09c21d8415a822b2d2d0a568eb914d12e909d61a6812b00c6000414a83252cde1c5c26d810b06060e3c23a80fd062e210474e868b04ea044439d8ea7233e22521c7c2952cde136c0318a6720fe204c8c58373869a0d1c8a88a610472145c517429585260a545568515154a0dcc18b823714a50dce1a683471e860dd4813429585260c6c14a886b0a4e08dc1b982b714a90dce18d834d071e0d1c24990271e86533431f837305861a2ca09438f814a02d4b4a429585260c6c1a68979052a25cc95083470982124ca66896b0c7e0afc400429592f2142c30582948527018c142c96714ce475c53241298a16527a050c60b17bd01e61a3904c80c7018c298800112d201e448995fc80f3000403180a102521c8c03c8a73103a205c40688150fd6204c8c586d312d2130c45988af03c2352453b8743068e1d243a684e109ba1c340538445282a4d6c83c882f264d04a6031800100f214c40b5895714ea29cc261828480f3018c000807914ea25a4b6791d714ed01e605080632dae01e4b6d8128850b4a8453b417b85ae0aaa050c759052600040318a7314ee0a140508d4914d902860008063068e1b440bd8a450a622074409881523161fac991874d09ba18b431b8a6b015602849f4838f02d60082050c7db12d20284534438fa6b611144b44293825605ec031832900020a1495386b30e2e32241cd96530e76338430a88b514ee4a5c8e683470daa24642e4924d14d6128442f85b118b2109a142c00100c6291453b829314e905ee0bd8063065214c4142835302d6101a142c0631a9204a6000812914e105ee0008063148a29c453a804d12d104a653692b314ed018e031823900c608dc142838f02f60ca4095834d290604a45564285871e0ca4236812b069a04a638b830106060a1439d90d706ee04a2236c17b069a16fc51f8439832e0d1c7e3438f82f600041c78a531a920444ab2438f869a16fc05a8f511da2385a1b3c44506cd0bde1658836855b38ec70b86e51c8506e67c2900c82f70d340318329047208dc2df948302f606e45208a550596065c18e868f1f5d06e6031834d047216fc194823729064c6c0bdc329046e08e40bd8a4114aa065c18e8fc082f70ca411b8239254212ec26084db02f628f45288347032e0c747dc417b846e0b5435c86ff016a176c33a8a4706b625aa082c0c30872142c052970880c70ab41a885c700c62a9403182ad06520944082918d04920bdc376828505060afc93d83511382455c4678aa31476571c3698197102e1a3c0dc880d063a29f4a118a4f152607740ed817a85ef018c156812b0e3a455c1a8894d05ee0ca4119948285ef2a8caeb8a3a820b25cc031c2ad06a2171c3ae854b00c608cc285857c81cf1b0408282aa80c71d7411982ad08da1d742a580e705ee130c15f844f2cc6207c3c28817101a0d44194850b138222dc8c681db235a092c36991690dde28cc2d9806285ef0d4451e81970b7e5192073c46d089e1d741568351116e16fc37d9095015a3f3480d82b1208d018e05388a502565c2407380bb0186018c0af82f70d4e28d4916838f279d1d9e528804d155105ee23180b902f6132490a97028ebb0ab43acc3292905152e3ac82ac88db152c11982ad0eb2142c236454b855a0d442e383290a6225dc4b2831d0a95101e07d840724f51d661a89724855b14c415645b58caa16d2202c1a908090df601e837c8e8f006c81d4739865243f2397c0012c111c9eaa593d28e430ca44de465b80021eca31cd6670cb510be2178638877b14641de452184ce14822b7c32901c906062b7818082ff05fc86a46078e42181a388c32928fd1c2600d94fe8d6f136c388439b86520e6a350c01b1b5d0aa619482a8854b0ca415242ab86520aaa151c32905450a8619482a0866b0ca419a469f86524c3201dc32900751a5619492ee8cff006cb3b466f86524382116c3290459197e51682391489097e128825e8c6b0ca466842ff8e420bfa042c08527fd17f619495748ba7021469441039282040a2becaa9235a28fa236c975235a258a156c2ad154e0d1c236834d046628ec28bc5bf2d1d11b64b98a4f014a0d3405a8e26855b0ab4285832908da130c2be8979235a29041199633103220fc52a8517069a04ac38b83030176030c9f48a8f2b1e18b4728457d89861b44285857c88db0ab42368aab12f23bac7e8844f2c6616cc3048d3488db142c2e986310d663bac7e885b317521824837887f20c6197c22f83c9108637ec82c91b109b611b429945d38a16527c4ba457d8c620d1c5f1944e855b0ab455282ad0a4f2a9c4b985271fc64e2a156c5150afa142c15685d3155629548d682331481174e31886d5269e21ec8d895c72c6625d2156c57d0652)))) (q (q (ReplayFast.packedGroup 6 0x1e22d6c02f1ae101e62f58079228a16b41498a108ab71bf42d785530ab63d8203ccaab00f22a8a2d6c6e30d2617ac980419f899a484202ec37700b906664b18a3b21e6285202ec0b900ba45fc85a915705aa0dac08583232942075c0fd82370d820662069c97901a625da0ccc1991e85066e4bd8991130e1eec73a4199833228443a48a12833325ec1a4899080bb0dac05c823306461dec08d819b03320a0c02e9229285253820cdc28103ee0bf20ccc0b9217a136c119819f0332000c85e819b1326153c1cc872a833f067cb0a811a833f02e485e84db0ef60c8cae79429099a13ac91485470c7e44049e9872a80bb066c0cc819f0b5a53dc02e90b683b704bc00a81da8de3154c12746858d0a550a248c19b0332156c007824e881338fc3928e4281a710244b040b98466034c24880b9069a16fc21c8a388173124405c8aa08923034c248834d046616fc1bb84390235044e1a381128923034c05c80631425034e05c823309221e343b382bf0de20b540694491817208cc191878d0efe0b543b094bd057e12423b0c78d009a1dfc26582d5017208cc191804d08c60afc3c2876114511e1615f87a518a228640cb87848f4b1d84515477f8f1a02e4119877f0f1a02e415f87a50f4e28a4a188aa88f4f1d845ca47a58ef61e3405c848314564c6c513478d817208cc15f89fd13f628442048a128eb31d6456747858636349cb74476182461f0c957848d28411bc615f8a230de24a9462093e72c511bc609196991885125654f831b14bd12463788a2f063628fa204c70b23021b5443b91d12bed034e072840901ca37bc3b0848d092a12440698c448f072894a4f89608eff285451f8c5114811d663ac8b2e8ef30c6c0724767977a2d1c56792a517751d8618d87d28eb32af459887611666474443b956c8823130c95895c709ae13543b48b3e87772cf44c68ac10daa1f1205cc411046e08cc3ac877f02ca0eec1a7832322ae1d9c05c871d2ade4d6436782bf0ef23d5478181a91de20a5c10486c08ecf08cc11b834f0e3a1d9a3bfd1570ef708cc1704779931a1f145604767aade1d648ab87668eeb110c59a47678ece1dd23bbc019001a001400a867c8777455c1dd8b4a8173455c2f584c901711dd65dc86ed17091d9e26d854b0a0a263459a963b15811d86b148abc8ebb44f455987c513011d663ac841186ee255a204cb6106362e1a05cd157069e104405c84092a8648a4a174759846e08cc15f875d0da61d623aec16507751d6651189fb144a539c50a474993f6283488e92412c691c0e5998079165909d638e82748ddf4b6466446db846e1b6c191834f0a62018ca1b45c98556172415246ed832e0d147e340b98bd610242a780b88d1f311cb1d89f68907048c24182bf05a60b54376834f26b21b3c933868e8ddb048c6288a412d322aaa241c32900c614c4376848302ca53fa241c53100c61ab418e84828ddb08dc375c53100c605941dd86db8a1631444bc963b154d1b061498f3a8d5b4a9452a46a79ace35bc3928d6c8cfb2704a8d40b98812446405c44878516435424346378d5a35122e4c28b2e7515f676f82571dc1152e2be854b009a018cb738a2a8a97152c11b867d014e02d46f3834706de389a2a5c67d09b612ec28592b11026431c9f68063009a5b9c26d84bb0a16152a2e3c1a30596065c4078fb68a4f1acc7758fd105aa0aac0e58702809b018c26d804d01fa0944293404d8afa018c50c84db0cfa171c2e4804d046e12ec28592b1102a45ac3c78063144e285c349831d16c9013633e85c70b9201340318a25046618da2e3c4db0a62018c0b2832922ae0b542e38378809b018c512804d142d149e29885268cfb19f426d468f8f8628f233ed48f00c6258231bc67d00c6142c31b467d80c6289a31fc3291e3118de8d68a148b93018c51445c7866e5a6c0318a2b00c628a425d850b2562204c8c5938a8b8352cc4fa457da91e136a2a5ca252dca28aa293c10b02ca3a7228bc4431f3106ce2dc81b28a2b114c71b44dd8aba158c3258f28892717048a844758da62f92236c17702e20a8a1cdd4d51e450dce7818c591ca90c1e1658f2e856f3cbc79182af1e050a56a2e895a852757fc74e41059aae385c0db8e3a80e31b6c96d406380c601c408282df0c7214c46764071ad9e0adc14a82930a620004082816b00c625a453b8a730986453440e86d114ea205440b85c5101a494c536851d0c720b7c375868b00e2291405280b51ba90ade1498531000204140b58063116229dc15b8a750efa040c78442b7820a00048eb8968852b0004082896914ee04a45384293820a00040318a5684eb0d44a3a87550c8615b48f5827483b7076c7774275860e52748c6410580c60d3413a94cb0e3a0a540828293056e463493d837328ea1d5437d91eb0c86003ca8f4373a8d62a9215bc27506ea255a149c06304ea0d34b9282950526532c38e8aa9154651d43aa82b70c8629442b68323229504160318275069a5c9414a82930e3a2984a3a87550c86296c2b6810523d6290c191918c852b09d41a697252996142c14a8373073611b423a946b046615f223ad48304e911b68fb8aa8873758cc40a87eb0f1e0c8c3b393eb071f51ac5294373852a018c13a834d2e4a532c2858a6514c601348d68a43046628ba14ac34d00c609d4b928293a99625dc4b3827ba8d6) (ReplayFast.packedGroup 6 0x2a6c28d9429023608cc03b82cb1b1e019453e40c781260cc402e811d033208dc089811d018e046a08ec093023a532c089805d046e2a8428d9429023608cc2f581b28253146ca14811b046601dc2d6411d80e20174049823706621c5c08e851b28521cfc08d823300ee17ac2f6820b0361047608980711445044e08e811300c608dc5064113823a018c50781290226046a094c11d00c6024c11b94cb0a62046c59e82cb07750476038811d046e289208ec11d052a01c4183812915810c1e22786312cfe206441f96f102350476038805d012608dc1838b8b023a2e3a183c07101260c1cb738b92860f01c40498237066228ac08d82330b723a847aa429580e20a54183835101260dce780897086a301740498237066226744cc899b0333066419b8378860f14c4049833100ba0de408d8071046e0d344ce86f312f50a564bc807101260174a65899d023b171c08d4071823a024c37e80712cde0a5424a9171017e08cc08d823709261cb41b94295866201741bc966f066e45c411b829506a22cca14ac4db06f20cdc2a584011e5e41fc59c93f71032113c68a8afa823b0174049823700e245c418389ef111e1bf409f83312cde0a54377823302360ecc08e86b324c63224775913f0b465c32183c6fd012601c48b8966f052a25bc11b854b097614144c5866100ba024c11b898b06620de419b844328a10a564c8854b13e10666366842924ba046a038c05d012608dc198819900e2146c85e9429023608cc2f580772d8e556c10581b1052a10bc55142958b7216b2038c1990dfa08dc0388295188e29e461d429580ba16ba038c11b03321bf411b8307027e145c14a80710692142c347451789262cf214ac12325ca431c3d1881310fa58cc8a886f88333017404982370332146ca14811b046617ac03b96c7041606c414a897283331bf411b8199131627bc4f9850b098617020ccc6fd0e061d2409f84c30a2e06623a4c9f127ba2622381c9f727ba263237ed6e7012515ee222857a8767132c26896a12ab601dc7a78f49076635c2270c4e1234915ee2bd8441184d1bb605f834b1ced1bae1a383108d830fc4a934495a596136a21cc5cf2cc11046b28870487f7352c699846f19510936035952083b7076c38f90ef003e0c0412685d886a3331461f4323868a2682167c34516c10a8e57d94b3156506664bd899128622632069c2ab01e60a8a049c233046e024c1fd80d302c20662069c09301a61b040318a3881a727f4049c32307f6024c0b080d3099e455c1b782ce85ef553ca6942cf832e254c1a383451455034e1fd809302c2104411b80d307f60174049836f02c2212ca6982cb0dda289a069c0d30df9024e360841100c6024c8ab834d0b7e2a841a6843881271044360809300c62a72049c0930d821044031805d069a16fc073c2f71541031e36d8a9a81271b0411b841100c60d441fd805d059e212c48b823706a214bc02e94a924f61c748aa89c10c7e215c37d81dd1a1607dc2549215018e039c04942cf80c60b3c24a900c8d8305941fd441188221b041fd81610dd51b062088a0b046e2844509895f0a12527c5064493817e124a0d8cfa1203a06c46d5441187f6017420886bd86de5c92208c34f0e3a55bcaeb8a0e87f7046c02e83fb046e1044360801b06f20cdc1a687030e921af451292a515491af635e95de8e9328ac6628aa68e0725e44b092a512ed1bf65548aa5155a1b6e16586fc81a7034c36d8aa7254a289236dc70305961b6a381caab22ee289a36dc6d30db61bf60cb9151068e1d7cb9788768db737bc51540d381a60b2c4ba46c188220fec11b895f1426283424980bb017e4a8c4fd441180ba1c241fdc11b07f6104411b8a0b15362a844b88a9f22ee124c51180bb069a519a249c3470c62124a1fdc411046e1b04285806300ba1bf436d83fb15491bf63c18a2a8d831bac1a685bf28ce284c3608a0c8dd7257c50889fb1b3e284a360c95f0ca2113c1a381971f8a5a2c7e14411a2ae01741918b97082208dc02e8f2f05962aa451386eb1539104602e8323046e53fc5078379066e0d3420886c08df327c48798c3e8adf0c242b744118eb2104440987c10da6045c16592448de72664b13899a8d832b0c55e8509157e25ec55e85b9089e211a35ec91d27150c1e02e83068be74ab49da92e48b5f0c1c08d455b8e3a43bc18144e58da21a4caf592fc885f2a4c53e80650b7a1e221ddcb3313222cf459c86d3077502e626180b925550eee26185b92516590a141ce89209e089c7eb40718ee6288a02ec05d0e2e0c8c038836b046e18fc1b691010d7a0bf464b920a80f30a5cb11407180ba1c5c191836b06ee0db4b8581fd24161a048c1805d06d60db419187172e1607f49059101000e003c9718233046e1cfc27384e51222124428d81f703ba27041bb811b2dce0afc37780791fb61abc37c86f300de01c44f582832d4e0e942178ef880f30db408d82370e2e5b9c191873f24161474a508681051e136c0fd86c9261201e42a5829301c901e603c83ba86db0c8c8e18bb30e7506660cc89fc850759642f9411d933227bc1b689c281735b1442d40798da61d74381405d80ba02e40b0811b00ba02e40b091df023a129495192d723c20d3411985bf1eca04ac1918237217a150c2a384db09d648a4a50968b25c607ec0fb951f08a201dc2ad82e10506)) (q (ReplayFast.packedGroup 6 0x4540668643071e02bc31681f3000202cc09d85670aaa1b0c1bf80fd11fe416c87483410d81045605981f30986000413f862d01e223e41eb811481e30004078427f80020e3c47e80af071e02cc09d81f30aaa158c31080010ace1b0c005801d0032004c477837f0d26416c83682a701763ca4214860b07ee5c2444941f3815e234a09dc38f0a0a14244a440fd871e02bc005801d0032004c47e88fb0d2623ba059c27f009b013447b813b00ba158c2aa838f0c46006400580b301fa247c0efc05d0172159c0578555071e1b0c2b180191c7e41b44918329207e07a40ef8ff0827703f402685670aaa15a409d863b2a0904ee26d832d11fd03f602680f1871e23f2026c05d01720e3c0268951063a02bc4a780f109b6159c2aa86c3001600741dd8329021e24940c9925301fa200c752813b10d207cc39443bb80ba02e41c7804d12a20c74057894f01e2159c2aa86c320850e3e207838f07761bba207c40f00ba00642b183250e2e11da207c40f260e09fa207c063113d0e3e207838f11ee0074009800b003223bcb7388e920fe207c3eb80af2da623ea207c0cd2b9602bc241867f0d160e3c005801d0032004c47c88fb11de497c475438fadce0004499838f126e02bc49c84bf019a103c241827f088600040318f991209120e28d95a0881f24dc057893906fe15742aa85e320aa24c21c7c001019a0dfc1c18823081e0e3c453893088ef077c1a689a2877703341c18381077511d649e88e91276018c6288904887f5b5c05c40af815e0ece45a8001113d0e3e4428001111502be1bf85630032155402e9157071e077c26e83b3263a37ec310845f047a1784b538cf9015d0ece1c7805d001600742aa81090766064c293855500ba002c1d9819305aa063c26d9157071e137421486ef017203340e5843f02c2215437f89210d1622e47a88dc6887f0ecc2aa805d001633d40c781cb22ae0e3c26e837f2d4d10061a694a087670e3c2b1805d0032077c2aa8625015f01740058019015e0ecc05c43bb9a124b643398426871f158c02e801903be002c05780b90aaa0e3c11c818f07670d441ba8f0e871f19dc3368f2886db152c07243518ac600640ef821984320f4c05c434386764d5a190c32106860d7216cd6a91de10446187900c817304444ff8001148a02e42a5966f14a6455c0318a55254a285a088ca4d017227fc0008a45022245fc16c836d0d7a0d421b6d2e705aa3d1c35c8e8c86a30eec4ff42d993fe02e40888d0f0d720eec4ff8001148a455c05c411193fe00041a8811105b251b43c542d993fe0004088878b075602e4522801b08ee434c98b90f5274a356416c82930aed02e64ff848301720e3c2008a5306da1de45e2848717910db6200838f090627fc000843f08ea11ac1d9836d137111d60008a5302221b1c5e08f5c887f02e4526440181721c8c24b8a4c871f02e424189ff000229141c7840108ea10fc5e84475871e27fc0008a45090602e4200847528e60ecc526447597863d945a8440194a61de45e1847517890e3e05c8723092e10045aa40b9890627fc0008a4500c6152c528849316a20e3c28e8717064a48e405c449393fe49945284483892629344ff8063092a120c50b4495800229146a4854a89070004522848314a5124e4ff847514a1121e08b92a888eb00041d9846b02221e2c24b8693097e121c95684750cbe293a243c001076611ac088878b092e214c2e290e2887f3d945ac442f86821c2c981440193fe018c52643b386a225941d98a17080243dc5224401800227fa1ddc4970a621de452143b393fe0ecc3568496876756641b6ca45069e541426385190a7e04fc91093d086a3136c522800115bd0d1eb6683471f4607ac7b9434783c607c47f8433382ea50b20d3cdab034e3f4a198ccdd1a7a06d46304323920e369a183c06301c90b2e66e8c5d190d0a5614a8db503ea397214ac1f103de36e212fc25f03e207bc6f0425f9b9a07d4776423783de07a47b9423384de3d720edc09127d2180c28041b3851a121a0ccd2bf17590126ba894df0091044e7788f5903e6379a063c063140102062bd808113b210fc4f740939d62148413482531d3d01c605f80c315710176049871700ba01c419881130a364eec70091c30d460dbc0634129868e0c8a089c0930e2e0cc403894a919c20174b378165046e0d34a44877706da0c0c35786b303ba07ec0fe8e0109ce14bc755800f000e00742b6908f03b60e648e683a50b025a8494340e7953a039c513405d8dfa044c038805d02c2289c049807102c2146cb648a2b144a1b6c1198a1480bb01c40b2805d153a039e0318a0e80bb044c09486fd00e2059402e834d046e08cc0d885bf0332039c51c41b19536018c50641998986590c03188132a92284a094c961023b25c408dc06312bd044e08980932dce1c5c08e851b0d425b1c304897515561b5408d41138dfa1b4c04987170226047428d86a12d8e182408dc1170236048c094834906664cf484987e90c621bac0538a8926b656842208a7c825343cc553411b9426046c506411d827e0594038411b89c24cca089c0930e2e01c49eb86a112f2257c9ee8972818f07f43fe4071812601c402e8331172d01c602e80930662031c119811b00e2097c0cb8a191e0653a477540c7818e044c54e80c70252024a063c0c70126044c14a805d046e) (q (ReplayFast.packedGroup 6 0x78420145a383c255422d0c1e118b5166e0f0932a8b030784865457d83c24c522bdc1e11f2115de0f08bc68adb07849d0456b83c237c22b4c1e12651159e0f087208acb0784882456383c220c2292c1e121b114460f086028937186405c447183c241da105c20b0171064e0f08192841f083c05c4207840e02e2109c21301710cae19580b88413082405c420d841a02e2108c211017107fe0ff80b883ef07dc05c41fd83fa02e20fdc1fb017107760ee80b883f307e405c4183830602e20c6c1e10319063e0f0818e831707840c5423d83c208f2230c617017108d611a80b8875b0784313433583c218a205bc1e1016d0cbe30f80b88313062405c412183c2188a05ac1e10669004e05c831d00250066506805d01722a6c00c856300ba02e44b980a514c20cbc62483ad171a118405a836f0241118602e94c0875b01740b094c0865f01749dd832f1e0247143a1868b08c2144446688cb154e289455186d50a4a048c3b4811706924f94a98870f0e1a17cc4068803093611c4373859b0ae60eb22b1ca9b12e6006c02e80b9063a1c8c00943b3815627f211dc05d064a08ec2c98c9104fa538c35f86b321860ccc6f3836f05f90cce02e8f51017109f602e823b0b26063c002827d0a36435c700427d864a017411d94e30d7e1acc861859318aa008c0c780051922435c02e80b924160dbc6f381f51eb100be0178a3c84430ecc6de82211c4d08ee02e8831121a163c0c780410912085c19280b90e2e136c11d827d06de53ea11dc05d121a163c11d427d943e09f40f48f0b1d1e11bc789400b80160cca2afc00b0cf90f8e00583e28abb002c34b455b801653221afc00b06bd155600585d88233002c08c40bd801602f2070c00b01c114e600591ba8a67002c5a6452780164732290c00b0bad145e00587188a1f002c94b44e18016496226fc00b0b95137600585d0898f002c87744c380164f3a25fc00b253112be00591a2893f002c90a449780161c7a24ac00b0d0511ce005856a803f002c00f41e7a84a59140f3847289272c54b968b16890f143caca43ff863a0ffa23bcfbd1f9e07d40f58dfd005a3ea223ad02f03ea38ba221c00b0ab5103e02e940886db017405c831d06d90066128801887e30c641858b0887af432c10c42c385863da2186c30d06c6017400084de87a70f4c317857c87a73a4474982551d150eee6018c01139d08ce79782331de10ee672189431c590ece7fa8eaf08de3f9a1c7c37500ba051c05c4383893e12bc3804381841206ec648437f80ba0dfc05c425f84be078c3c8425f9f2607a46fb41c5838a3e4c6fb81f51f45071612f81c5207d097e0f8825e86ff5abc77881e31e29097e0f78e3e813b097c04e435184ca3cb2196d0890c920c9402e841301710ade6698cd50a010a9e1b88ffa84ff23c413f843111e2199213fcc2d088a22320f9c01b2355077e7ee901f03da385a0cbc0352c59004609c80111161057630e80b8828f3c5477881e51bcd04ee7788f2304c63d7209cc0011139045633b8218822702c410c409391362242026c0930a710046008837106ea05cc0bb82b680232704008817502e205dc1b58113009a099c1298f7a822705c40bb8f931ffa09541b5900c802300441a689c08023044c44480170022240c06580bf138204540898a6100ba02e42b2817502e2155c49586230c1a399a08ac33714c215940b9855f02ee5b9c497864b0c62398a089c05d0172005c008888913820d3448180cb017e044c0cb82391229044e0ba817102e6397c73081e31cad03f636a86ea81e3153ca5840cd8f9a1f5486391b12e02051a059c00b02ea506a057cbdb00022bca026c05d01723e1c80681e31fb90076005873b01fe146c26785a0802702a43088627016a3882005c04d0016147400e8013003a0ecc00580af11ee5b9c47f943103e5007600583b32dce007405988de803b007403188a28167007462981f2803b002c05788c880330c5c0724013a5aa238a005c3b30016017405c85630aaa18a4a79801312a223dc30880ab1c7d004e026837f003650041a8400b83e6130c005801d0032004c05988fd00c647ec0ae40b3913e0174a79805d01720c7400585630aaa18a40598193065204e2059c05d06a2017405c8375022502bea1d804d816604540008567015e15541c786c30aba03f447d804d0bc6221c834404d809a1554066837f00160e0cac6909721a2074ca9b40b38166033402684551e5218b4ae580f1022a0004057800b003a006400988fb11d623fc09d88ee81e303c408ac38f022a24ec02e80b9009a006c066800b0706158c1c0855503be1154788862929e60f4c11c818e83bf04541c7893b00ba158c2aa8623124253cc0ef4115822a02bc041869311a504562aa8115009a02bc066837f054e09fcac690d103a6559a153c555071e158c3108567015e1b0c02e891f20d909fe0578939126624c4af3893682774cdc8ae90e2822b02cc066804d08aa159c0578555071e1b0c1bf856320b641941f8906d0c5201745ee40b3819a013422a8f2907720dfc2aa958d21a23aa43349286809b0e3c05780cd070601340598115127624e449986930a6a24c409d882308e904ee1c7804d022a24ec057893912661a4c2b385550d86158c31091cf126d0456000838f11fa07cc000811501fa02cc09d84c31e5210a489d8532822b) (ReplayFast.packedGroup 6 0x324065805b2672009c0fe41fb85a2283a0edc05f019202444d5405f83b61e74064805f08aa172c21181fb2b960cfc316870b062626ea0fdc0012b96284a02fc243096612842588529094e08d402f81fb03ee0e7c0ed80c906ae572c32a83bb0ce20c9c371835506720a12193c62d03ae2a2c19f800106ae0d841b4839b0f9a0c9c3db964a877711541a4439b86ae0e6c000836106d21f34863918b25f64bf424c91a91581090e22a842109d203241219432867f0d5c19f8341064d076e22a934b0692128432f924e8193115406481a1a69636ec24e84a10342108427d85cb0b7d068628d85290296076c92740c988aa572c00d86550776557498992e709d237e43ce84070192054c1ea81a10672000400d9027062608d403b88c31b350686371800106ae26444b7869106820e1c813904506264e2487a93a503420a12203c79d08aa0eec98984e909da4b9c26795cb02ea108c84b84210c5a180425984b102be0cdc0008a130e161d2c43e87d710ea171400087931d920c3c15f87010a721a2c5788e4915d90f5622a931309d21f6c2ed839f27f6166c11a83d487770eec202c001141d0eee3ce95cb05924a6c3b2439b80021e1c3ca8b3f15aa21c458b43698d2225f44c68991131e13142de870b25210d8e2498b1886bb411c82283f31c4d0d664c7898d1322121c4b74349884a108c250940c8687131c182433b86a6101a195c42b20a50b3e00d816a85730bbc1a4414385da006c02e8a6f00ba286c11a80130676050c167820f015e0c247aa8f591a2e195c5368f5b0d4a1ac419582b886770174501432b803629bc3458329002202bc184850b0026286c53a8d1714da1ad42618a6b086e031429b8e971026123c9de8368862b286c15cc2b914ed070e6568cb304aa32c20a1c05d0bc217740a1801b0b9e377416786f7015e070c22f85e68387006c16781c303f201741738f1529160c52190c39b1e5d0bb600080bd13f50b3e02e83588573314453a42859f2e41247e384051c4d09e67b98eaf04f23fd213ad2e305da0b9c0ac414380360eec05e81430815098e10f8f66848f14acade41499eb63c5410f8f028127024c7bd8149200109168a18ef0829309e475a41438286113c2258b728287265c224899a804308341948021005a0bac2a885d9019b0b6405740c19fb2098c7fa40bd861202bc16080c1064202f43b240c1817a02bc16081170002006c18488db166502f60608001015e006c05e80cd165e50641958b30819b030419583092b6602f405782c1067600041ab87950a120d7493787d5019a13048d880bb162a14dc3ba88d1085902f6194871d018202bc160811706760004008801b061244dc26b832b017a2cc4ab883430d161a6c59284cb06c6172489840bd867602bc160811706120d743ea91b10f9a1f0489b84d700020ca4008801b24de14dc25c848d057209140a180bd29e1050e19d80af05820c248cb87628183091c05782c106760c240a191970181050e18480af0582091c19087648183050c00080c114120ca42404143815e0b0412383092b66050c000830906422cf20a1c1430612091cad980af0582045c19d813f000249bc1ae84c10f9a431cb0980bb162a2344774414382860c2412395b3015e0b0400096050faa46c43ba853682870c2405782c1022e0cecadf40c186ae02d2057c3290036030405780c10652006c1848af301ca0cb40a4814316c105261948274828704fc00d80c1065201741928bf32a0a2bcc32182cf0246045c5f380c502921e6c3c788d713850306060865b06520a1406083290cb62bac06083290cb626fc1848142850b1a842d440bd817a1382060c32914020a148ab805d064a0ca453180c114c90a16192832905091a860318aea8cb70ca42e8c0011401172617384e08b530ca450c41218b1e04821f2c5d124f50f1632d8a0286930bfc313402b8c0600aa11fc0011415078629383c4836338446e582651c85004e0098a2503c22a9c1f28f650361004e4b9823f15360f9402e801b06922a940098a0c847f0d2455281e1154e28341f291570246017411f8aa28693078455385a92dce29c20f0c745026f28341f2801900c604dc51241b389961ae42e482a5055617840d9413787ca006402e8137063a152c5539431154a59bc551413787ca00642a581e1154e0d249529431026e2a9493b8aa283c30f9400c80631449004e0f080128bcb07842f243d783c20f5a34bc1e121e104ce0f081328d1f0784a6e41db83c2076a05cc1e10ee1002e00580b8833307840cc45c983c21722341c7770171157e2af80b880bb017405c440783c2101a2ccc1e10b31177e0f085de89c70784271461383c2184a10dc1e104350f360f083cc81ab078406a467d83c2585a1bec1e106f905f60f0817c8c0f181c05c40df83c2037a2aac555017119a69f780b88ccb078486b466183c2394a32fc1e11ded19260f08f108c770784626463583c21efa317c1e1280118a60f08b408c4f0784ac4462583c22e62311d10f0171187e0f0893e8537078414d461d83c258da30cc1e124d10a760f0829c8c2f078439c454983c21522301c1e119e917ce0f092be8bdb078431a45eb83c2478a2f1c1e129c517660f093e28baf5b1c05c45d183c25a422e5c1e127d1171e0f0945a8b83078439745bf8d4202e22d7c1e12a3916b60f095548807))))) (q (q (q (ReplayFast.packedGroup 6 0x2162b1862f0bbe433c10180d10b9605d43718529044e063c05186610006001c33d85590ac254cc08f853b08ae14f4042828307520be469d8494844f158c31785df219e080c2e586e3003614a42a885530b26009c042809505f60a0c69d84770a0214ec1ae82271d050a0e92486e5050508a60ad81f106ee0174aee86e3003608a40e285fb0cca0cd4a7c93fd0bfa0122114c05d2bba006c1ea92e68443164c1de95330cc1056e0ad81f106ee0dbc11c805d2bba058437183570452158c31780831ea20a14099856d0b1e54442b3818f0516501c11042859c1a097e0f58e3e84530174aee801b045107c61bb823900ba577400d9293047606540f88229845208de12f8e0c845308dc02e41f180ee577427f83b31c49065628d805d0a5238049bc821a82b70174aee801b0569027e2e88aea809302bc243805d02b6012411c856d0316063434780050aa21094ba44049890e0174aee80af090e01740ad809d090e027c1b5804902b642f419b805d12b219dc26787090d9a0a420adc09f06de121a063c5fb0849027e04f8487009201740578239018e05840ad848f0bbe0bf20adc9670092121c02e95dd015e086401980d102b60a541f6415b817e030c5ae40c7890e0124057837900ba08e417090b5018e123c91440c7890e02bc02e95dd013e027202bc15b23be015ca8f409f890e012402e80af2bba08e433681950ada1244063825f1f56027c1148ff2832b121c024805d032a02bc3329229000a0254997920d2a9a517c50082850cee4c4a0cac0af05f9027e02e82390cda15b4245809f03de078c70240c7acb214a42fd82fb0cca189c00a851b0266093a024c1f1018e121c02e80af04720dfc17e8491091e0124343830309fa04bc2498e150cee19b41bd81951e0501260248493818e0592024c0af03e20dfc17e824f090e017411c848f0c4a0122247c18b031a001c378437f890e08e40f8805d015e0dbc1bf856d0d1e5d221bfc48706de0cdc0f8837e89173db47ca8225043e396c62c8f5e879b1994002967283e3031c0b2848700ba0f34102808b004e15442ec848700ba02bc0f843cd890e0174057848f0cca001404885af047219b41e6857f0046122c6e78db30456378a245c48700ba259c05281ef09163b6a247c05d013a08e42ef40c7818e297a246c7170e2a517a142c48700ba02bc36384db04720a12243c5d114ad0fe622083f88523299c5328a630522121c52e4481836a336a0f8cf3b1eb207c4778446d8116009a230d0c708bf204c28396e2832b06545634435886a1362224c4e303ed10de866969287e30c5c1f8437d86fa0172217c617041d00c601895d0885b11843034425804e0172211c46d002105de0bb868108e5101e4e08554873b11b42f6432b8c6604da0a9c15300fa00041958407141222745028a070882108c1ce842f1421101e00d800100fa054c203432b82a601f4000801b0656101e22a805b141228141c3844107f2414c04d95ad08590cae0a9807d00020c441958a09140a283c1c384bd084a438a195c00114120c440a9800100362814508851b2ab61c5c203832a86230004503415380020c440a98a06885b4e2410c431180fa0d0436a831082a74dec1ab8163241a13a484b805b09da13ac9bd801b02a60c0a212c805084a4e6a215c6770e75108e25e8387099e4d2c21184550d16392440287e7085657ec503442b940e109640287ef0ffe1fcc1c3850d2b36035c344432b870e0caa211c4cf003607cc39d924d0e26143a203c01b24fd0fce25f873e87ab19dc0e240c58d3a2794062899c873713ac7e44369a54a2582043c087151629ca1b1c8090002230a124c24905bd0d5657f843515f90cfe000831d062e2f7a18dc96101a259041898e728587018400f428580ee299418e8a6312ce28bc52c869300ca365a0d0cd991b621c946d6414d8882302209ac033034201ecad2805b08aa572c09a84cf02160a14258839f225605348d9839f1da60c6c4ea82c313050c6e11782c308822bf2161c31b060d08be2208c06829b042c57589bf17b22f5c0a6822f08823b3a142d5a50066068409a955d0216115498984e909ce133c03d805b003614a499c86490842053c0a983d5096e48a436b824f046a001c16d802d0726295c8d982c31d763ae41f98dc2834311540d04135806601ecad2805b026901ee22a805d02c2172c03d8f06826b042c04186c7128e04d48d98ed8826b2bac1178ed88193107c21281532d0501ee25086488067032402d81db02c6557422a813500f6572c11a803312ba151c274961a8067058c31589690122501c4d58d0327f60e4c02f81fd00661e7a064c4550191090e2e585812cf1076e22a805d0193172caee92e70c920e9c1cf923b0846160400283930cda4a1a03dc45500f601742e58649074e48ec338842280f71154338834912ba0244274837a806700cc2208afd0dd24244604405f980e492c4ea8ba700f63b3202dc45506ae03244ae805b00be1154064809109d219c4b3c405b8486017c0648091280e340c0ed93fb00b614641c98455250d016e22a931300be02440648d0327f6032c02d9339004e57341ab81352b96000411a81f7050a0cfc56a8aaf24462b4a19fc33f06460d542208001162a2c3c168836286ab00041ab898d05a20da2193c44106450a161ab81630c55090e02f809108aa) (ReplayFast.packedGroup 6 0xa5c1408299053e080c182429f89f2118c09890d309ee0a5415a4131a71a04c211bc3f718dd04c611b829f02620a2c19484f909ee0ad60fb8304853f08dc098828b053e0a5c253849d05f60f7c1f7823706520ad416181f527990b0e11b95dd0652346c17082c3219e33da17dc58907390b8611b8131052e34341458ce919fd0ad611b813106525774145829718e631b463782c319ee433c1578c6882631274253813107b60f7c33c81cb047a0ad2161c1eb03d231fa098c1310b26180c15ac2b503ee33da15ac237065204c4146923e826304c4148d5dd041104c6148846309b61274253813107b60f7c33c81cb04810a4624e84a702620f7c2c483db046e19e416182b5046e1274253813107be16241ed867903960ca40b78291052a09f2161c32902de320c14882c31a5d0a4664b820b03d233da098c3ef046e0ca427b846309ce1d0414a805d05f60004148813105c2305415a84f709ce0ca43a08001014e2752098cc7f1a3604c465242fb846e0ca427b84e70e82118c1fd8b2b1a860b8617083f71a621c9468c42e198e61c9464142c39a620fdc641429589ee139c3a0829505c205bc69782c303ea320a170c4631656272430883131a350a5627b84e70e82118c14882c309b60a52161c16f1a5e07d415acc6508de31da14ac463000202ac60a831d18e50a466538c830262347a13bc277194e09a4689427784d609dc650426598ca320c1328c6c84ff32946a0826519fd08de253849d046e0f7c1ed86790bd6072c13ec05d048108de11b84a7093a49d41f7857b03920f6402e827d02d6115c120427d98ce32f41fb8cb6846f129c24e8cb5041215ec1ef42318e7e33320cac4db0ec629b207fc1cb0e090206199808081cf02a44c040c7815602a44c4408181fe19b402e82830102031c07f829106ea0ddc1b7823901ce08ec19a818f000600140ca85f90cea19dc17e89e7055a59ec09594f52cf203146de4195997e501207fc29106de017407386bb01020a0c7068e410446389a063c08105220a0c063805c81cf01742c7808105220a0c063c375046d0206148828300ba17ec063813f02c203fc0ca8081075a0cd42c18377280a0ab4073408185220c940ca965304625b9c07f80c7069a0584297828300ba0ddc7c7815f09560204161827c81033e3c31d808084fb017411c827d0cca53e413f4195818e0d3429785fb00ba162c19a87331f1e52d410d40ff85220ddc2fd805d032a0cd42c585830b1e0a4414180ff2e860dd415a41958522031c2fd828300ba0c940ca9743052a2254b5c85830b160ddc15a42958522031c02e81952e860a0c1bb82948587147410d4295864a0d340b0852f00ba172c30e8717047219d4987827d09560ad43998432832b0c941a681610a5e017421b819506ee50142e58733295212320cac5fb052a0172063c5fb0522017416180c705c25d0c0ca8295852a5ae20cac2c3018e017417097430bf60654148805d052a0cd2170c2c305c2146c02e85290506321410d42e18586006c2fd829100ba0eb419a858f0b160b841bb827e85c30b0c2fd805d066a162c2c68d0f29f21992161c1650521020688f968d010238da15ac1b9055a07bc7c38fa70dca3e8214ac37701fd0a4602e82831ea2379a142c34f05f90a0eaee805c84ff0aac41680488453131c280422796f245d44cf4081885209fc84c808084431c9479641f18956129c23482c283b712842528060833738c40f48fe882ff09fc65c41598b1e01040c74133826638240fa8fec826707ac0f48e3882531d5c3aa84a328f9031e02e8057075a146caab91c2814702ac054898e813b42543a98581095238ca042c01b0a36339202bc0850036015c02e95dd0146031cba286750139031e051808500ae031c33a9744818f021400d805701460174aee937b04721b8cba290230b121984ba440a3810a006c02e95dd04724dec85e86e3014608ec11081332e91028e042801b00ba577485e86e3018e04cc0e2407b83720a140fa81e91fdd015e02b807b0146021485e86e302b2066c304866d2a0a04a44bd899106960d62094c085217a066c02e801b06d619dc2a294a10cca53e433695050cea4dec15d817f01460564aee805700f6136c0948ec3063a076c4d8419b8036021402e95dd2e92006c04290bd26f60aec0bf80a306d60174aee805700f6136c01980d103e2187c2ef828124521514a7586730252066c1498ec283e3021402e95dd003602720bfc05d0ac60e44ad683930aa205fc002802682b3006c21586cc80af021402e801b2bba0dac02b8159094a2564ba44159810a0174aee836b00ae006c0ac84ed0a8a19dcba441db93be27b405585bd1c5501ee04281db06d6015c00d84010ed9015e03d805683b7021400d81f103b650cc27584ed06d60c0a0f8c08526f642f415d807700ba577406881f1044e01c40528d4e844f03446ae41f1abba0ebc7a88db28147021485e80a30dc6017400d80c72a6604cc0bf840f013905fe1a3805c826704cca8840c780ba006c36695dd022a4a3c6dd851b0c0a38040638731012a4d4a0adc5fb0b1e0cd2051c05d0532179406f82ba810b021433a805d2bba006c0e280850cf219d402e95dd02fe4a1a042c37706de08e402e95dd02c21b8c1ab801b03e2056c0ba80330452158c2ef862f01060214a7b94f90516010426385110601)) (q (ReplayFast.packedGroup 6 0xdb457b41eb8aa2017400d81eb08da0d1a0f5c05d003607120cdc6f5033607d40f58e0684b7072c9cf413b88fe11eca52813a84b30d3417e425784b6096474d82571e41096612c82711d2109ee32e8657203107b66c381ed1aa505be2b9816e84ef0c2419483070f5909ce28482bc840711c4101426585da46ca12dcf1706a23a4a123c1cf01d104be501806314dd022609780890a02025c0f3423782ce0c82118c2c1058a2c1a10acb290002304a101d32f004d07c60248a6083a30cfc1f8809e83175414860813682df0ed42ce80610b85056617482eb0571055ea4386c92d72515a0a8d5b10e990476055811c80ab158c2d08054827b0d8c01d412982522a0a098cb0907122c2c58385132a1100f601e857c809b0134150804882532a5401d40d99caa03646f3411d8152260a08dcf9b03de38da02ac03700ee01bc22b84cd00a9044e0248eab0099042680f81f51c2d03fe2ed9188818b13a46e940bd888a0c7a04ecfa11ece06bc6bd40679f4a3fcc0f28e4080c30ed4415876f0152019a017c02f00ba0dac1bb8129217a0aec8aa84a30a8e19cc11e402f810200bc02e801700361c741a796e700c2169404e922913ce0712030c01b069e270403080bc805f455436e84a900ba006c296802f0e3a0d3ca8280c5043252843fe86350555031638e801b013a160428c9229002a53e4155824e805f108c8aa84a30dbe1b742588f6500ba005c00d95dd0e3a0d3ca82870900c2180401385650b96027424f8005002a146429d92290b2a1624084842107b2093c388864d00ee015cba180c5005d018600d834f2a0a1c748aa86dd096212d42518f6500ba1ff4a50853f0ce6488411e81bb039206140308442805f00bc6a640bd80ba006c1a340a183d23c5204cd06d0dca419a00bd157017a005c08d871d2722191432384af0142026424340a1817a005c36c851929221a942614099802e046c267871d2722191405e8647095e1b6408e80992cb21a0497082468133047404c8241002e046c267871d2722191405e8647095e042c36c80ff00360284123811328d1047609e92f2809b013475840ff838e03fa08dc15702350286050811d193e09cc665411d84ba096c64d411b8db2026405e82410e3a4e44078843b027a133c85e85470d96116c16b93d882275c940a88162821f006c43740bd9ed63bec04c81d1017a13ac34690b4817b43e489840178132133c00d8011002e1acc33f401782ea05c400480171902044a050ccfb199e09846514099ad9e455c0b1874e8077026402e810f12ee02844bc895f063a017401d810f12ee0204308903e8143028403e89691eca0472050c0a112c2043c4bb80bd12d2046c00d834f068a257c18e9026823702f44b4811b015e25c4087897722ae09ea08dc10f12ee046c18e895e823702f44b48961069e521205ec961021e25dc1ab80bd062657b41ab8145021e25dc4b080bd2b960c6a087c099021e5b9c4bc410f8262257c0008969021e25d48b8966f0a9625c2087c10f12c2046ca1889708237257c000811b12d104c64af800112d2043c0b2811b8a360204700410f92be0004031837312d1028602e809980fa25a201dc03b01320c944af897700c60da204cc03b0236258405e89688077006c3a2856f1311008601084630329008604c802100761a7c231813121a60fea04cccc30042082c2c785490042082c04c8005007a199401d80210416163c0c584630262434c27c84f708ce12a424e8cf7060a028414686c90bd61c12050c16f03d231dc1188c64813300841f7820b0b1e05c427c84f7094e12a40c781cb037616c42328303244a577404c403b8076008204cc4f909ea026201dc4a9041616b414581590376072c2b5821509f213dc25384e7060a11942d8866d0e7a40e2010c46308d2008401d80a0813302640f840a18042118c09890d301420a341fd40a1846e043c231813121a6028410482030bb205bc2a881eb005a33da050c10f08c604c4869818b046e139c05084f700421cfc77940a189ce13dc3a0829502de017413b80490ba2028453042378042119c2348329049d08c62378c82821f0084231813121a6119c234810f1a5e0a3412742038c520822087c46308d200ee020828b021d00866a1802109f213dc01d81bb219e33dc18280af040e0a6c8fc81ed04c900ee23184690406010401d8329021d00ee27c84f7056a062c010803a8407008427c84f7040607dc10383048407062c231813121a600ec0578203046e341a101c231040631b2118c2571939080e231813121a60fdc67e403b8076080c1578c6f03ea3412101ccfb03ea31b201dcce303ea31a2010c18b02e213e427b803d041200ec118820300420c14867808b0afa07c2101c18b0076118c09890d31a1a33fc6978593070233a201dc209007a05c427c84f708d2129c255803b060a080c867808b0aa2007c301857d00c108c61049563054a15ea010c01b00420dd40b5418b8316071c33782090d1e0a0401e818f0aa2080e27c84f7005a0c120c5c1c704060a5c11880af040e47e433e827f031602bc2338469049e099213fc46708d2093c13f418b8462071c101820703160014abf855103da009c67b4231838e080c14b846308d208c4abc829e846313dc273859304610a7e0e38203052e119c234824f053d0a5e2b6820a8407071c27c84f70652) (q (ReplayFast.packedGroup 6 0x178c14682af1ffd044602e81a3039606ec0e38081021200a40fa8fd5005a0abc2928ffe805338b471f8e3b1aae37fc2bc83b500525d82011c01b0045043600d8d98820f006c6c983f51aa1040e00d8fc081f3006c7c940df8036077406f918c81db006c2d590c511b20862073c66103ed039601f857c81c70eac1cb40df8b0a05da066c01b207d029600d871d014a033409f816301be146c0f989e9056654342c5817c81bf006c066813f02c6000408e95dd1bae0c7453a40cd803600041f28a1a814b006c0b5833b043a000401d8a6f088a0004537850b024600ec0528140818f006c1ab81f105be0442060c01b1f3640d40f18fea816f577403740b587fe04c2057c01b0e75026618b83191661022e37f95dd0bba19e40378563250d02266ff81f51fa901be00d81c480cf00d4028cff103ea383201ac1e904bd00b66d6905720ce38fc7ea809902dd006e00d8375059e006a012c1b720cd006e00d8025005a379c78a8d710076035c72a8035028e3bc41078f592d661ed43d492c313f258548868f54806b081c00d8035005a0ca405a80e30be617ac07487350b5a071c37f84890e565d1410a4035805a0ca402e80e3028e031c14b401b850600b4194801b02d600d40288213288e038a028c0af0652380c16c82e700a20b7a01ac329265e41c2012c025041a5774012c695004a00d470b80af065237dc13682551b9638440798106806b0dc419481cf05b50096194806700ba01bc0e78035059e5d646638024806b00d4033869500de073c02e80af0652006c0b482d905ce014416e403580de073c19486ab00de00d400d806700ba05ac13a8695019901be033805d0d2a02bc03782cf064101be033805d003605ac01a8067041e1a54194806f01e61c1c144406f9c0602ba01ac06700ba0224194806f039e00d4172406f80ce017434a80af059e08ca033c695013600b41c78695005a026c0f3842f01361a5401680e90382079c045866d00ce022403781e504c5022e34a802d0136079c044832d085e01bc0f282cf1de1022634a809b005a02240f381d30cea0cb4074408980ba074c0448671048102260e98089009e022c01c83d100e5022e04d820f011619e4943408b83a609f2044c02d01124d9405b808b1fe608ac7d540b7805a39a4743821f1cc9022e02e81d3048219e41fa822520c50226107802d1fe241ac1128e8480df00b47b980af065203047fa827901e609bc7ee810d2eb21a14269402d83f200b4044861700dd0226040802d815e0bac016806f01be0a9a016c0ed05e20bbc17483290b9600b430c8593000a160401390950ac2039436286c90e6e4d4c0cc402d8b9603b417882ef05d20ca407c873700a24d4c044808b005a521ca4a80b681130ba407680f900a21cdc2e582f105de0bac19482cb177e521c0138b4f015e32ac073808881f302d4076c32d05d60dc41ba8239053a03b401380af06524cbc1e940ed86520c942a88ccd112e08e414e837506e20bc417580af03860f4c23e815881bf01bc1b8806f05d602bc1ba8257065201bc02e867d018f08e4196406f85d20144194806f03fe080c03781ff0652037c2f980b5015602bc00d830909120474b9f80c70462323a06fc06f05d602bc10081b080df0bac0578ffb06520b7a028d72501c900d619480de804b00d402e832900de01dc012805108361b6407240e7815e340466d82611951039607280e704ee0ca4008810281cf0394194801b06120c1c07c80e7057e282c50480ed1425039e194810b01ce0c240728307078a3b0207cc0e5003604ba073c0af23660ca418480e5060e006c5058a0914260f1418480ec81cb02bc194801b02ce039408582651d39039607282ed14050396265846b0036059c05783290612039c07c812d034603940a18ef102763d246fd80b5041e1f847ac843d07ee512a0a1c3290082096c2e38142825b039c194812d03225bec06f412d803602bc194812d051e0b6c11b412d8036059c057832905b608ca073c4850002006c18a8a6e81bf0b6c37f407b80ba01ec06f81ea814700542e58511025a140203dc0e7005e017400d8531021609fc2f9818d031608e400c85eb02ae096c0c9807b0102028c8604193a3fa055e073805d04fe06342f582390576055c36384cf0821062e073805d031a08e4073805d031a062c0ab80e700ba064c00288970849062e01785310032039c02e818d032600142f9801b0bd61604332818b04b6028a0abc51b0576039c02e80110036020439d81bd02ae133c21c407b805e039c02e818d057617642f984db00361a5c2f58f1b0d96096c03d829504e109fe02e81ebabba017400d8081038906f600d851b07e5039e02e81eb01be042c0178531037a006413f801b03d6164c2c7858900ba17cc06f854f0536136caee80e7057603aca6b40a380ba577426d873b01461a6414a40a380ba577426d857704e21a4c0518e3e85370174aee805d03d6037c26d802f0a6206f400c827f0036164c2c785890be6153c1bb80e78e760a6c0738bfb06b6271a073c2ad0372028c18e80e685371cec14a869900f6447c86041bd84fe006c0f585930b1e1cec02e85f301be012402b84db2bba5d0c08581bc852b5d0c0dec1bd2ce20c6459d427f803607ac2c9858900ba154c2a88011099e148437f848f06ee0dac914854283d702040f5427197f6) (ReplayFast.packedGroup 6 0x3fe00c8a7281db1c5c0e940df8246118497240ad8032280a052c0a52b562f3405640a5815a02943ce40c7803204ba056c0a5003229d4ad5812e814b00ec42b80e7015a026405284c50c5a031c2db95a9107a20340bc40c78032039c05680a505921c740958353129a005c0fd80990026572c28b82610df6031c0c4959d046a020417186710b7a06aa056d35f0032005c5398019095212d41a9930f0a5a128ca018017015a020440482e3010e01dc6be40ad8076026442b826106a612d498786df002e0414056823525ce020c3498013089a03b406f906481db1134aa340eb80ca0202073d35f00320d4c25a816b210502e67bc80ec814b5b3c20240a3885a12ba04cc797003229a200ec6b305ae0072048c0190eb5022e00c8144811300640b54081803227f40008a3080f712bc37f405d9b12357c12e810c80af006416d4055803205ac0a14035803229ba017c01914e900a60c1817a804b0d0431883611d921f5426a8954804700640e84021814a00660408019016e017200cc05d003208ec014803500460b5402b802106de08b41be80250132039c0f5802f0116164c33094a905fd00be02a8056804b006401a802906de015c867802305aa058411d805d02b600bc1be86130ac608f4045828d03d64c4c33c807b1b3652f401281b1032206b40db407b8032017411e803b0ac600d401182d50c2603fc02b802902c21124017836f02521bb43fc40578102008c00c837d0281015600c80ea8047017400c8023047900d602e807b0d1e00d2011c0810052006411d802300aa0dbc1074055803201740118593031e001402a823b13ce00a4288825502c9008e02a805d2bba00a41b7837700ba00642b180350172159c15282fb033215448678027001a498401140558052017400c856300f618bc02b84db2e86015404095dd01120ee4033818b06ee0a2c86782fb0049022602e85630c5e01ec11d8593051a54cc0c7800506de009c0cc40298506006411d80890285008e012802280330a0c00c80290392008c090836f011301746f381f503d23d640738f14805703340b78657038900a611c81cb00320dbc85e80812712072401581d7005209e2015c01906de0204a6b805c803308e400c8283006a061c02e82d3005606ec09080b9033240e4044810880330174aee807b05a606340b0805d0032034404080a300ce024412140a380f60b4c0c68161003206140c380d1039607249fd8395010214ec700808103920174088841301990066040807b05a607240e58021031a05840c28187005e14c400c852902e201740d9853d0a76019c02e85cb014604fc20b911f0b0218042d3800d0c4e047c412413f9c0204fc21383a5074e125c114413f80ba04fc30680cd20d60c7419541b3805e0174033859906924b9c9c483dd005e14c400c805d0c9e275c101819b03ae00a209fc22718663a1a090c035047606140c381c90046020470089eb022102e601a828d017202044864089827e0ac404440b9817206cc0904109821205a20d9ca1100c62a7a090c0350502020402e806705e605940c640b98172048401a8281051a017486780e70366072410341b3806a0a0414680e7219e048404c805d04b216840d98169037205bc08181ad1479096602e8207804606ce09f8109081207d41588fd481cf163c81c85fb0472039a05cc0b900b9048602e82f3017302040334099806a0a34140828b00ba1bfc1c181b300ba008404080670a3e0be42e59334806b00d404c848f00b900d601a805d0af6008c2f9811100ba02e42ef826c813301742bd80230be6044201ac05d0af6008c2f98035022208ea01ac05d0af6008c2f980350222123a01ac4db00ba15ec01180990a0a12ec2a580350b5a0a5c11c81c7079a04840cc825904de225c1b78207054500d602e857b004617ac2f9827d00ce00d486780290472009213ec05d06d6071c2ef81988037006c2a6427980360b3208ac01b0229096600d825884ef006c496404d8036013213ac01b1edd066e00d819a84e3006cb0341138036044a137c01b0509068600d81a08193006c064426d80360e6a132c01b068500ae00d802a84c7006c439426180360f9212fc01b07ad095e00d8474803b006c00e42558036522211bc01b0d4d08ce00d86828463006c2af41b9803606e2115c01b0be101fe00d807e81ab006c06a42258036101a10ec01b1be5086600d950c842b006c311421380364632107c01b197d083600d96f6840f006cb5f420380361962100c01b2d4907fe00d94ae83f7006c4e041f9803633c20f9c01b294107ae00d922883cf006c81641e5803636420f1c01b0e81074e00d873e838b006c82041c3803608620dec01b060506de00d8d948363006c6bf41a980363c920ccc01b05f9064e00d8fe48323006c6c5418d80360de20c5c01b1c4905f600d903482df006c81d4169803640320acc01b1ff9055e00d8e72828f006c813409981322fcc18e8af28287006c79d414180ba019e00d8067224904fe82581f51c4d04ee7f581e91c6d04c61d0835e825b006c7b84105803649ea028ca03000207ea016c575035243ea014c11100ba00a48678050805308ec02e80250c3e0ddc149802915a24d4456a4029805207d471d8d57035e37fa014cdad20ce06bc7ea402580ba0424014810503ea00946d6402980ba00a40fa8fd5005a)))) (q (q (ReplayFast.packedGroup 6 0x2d40b44111818a0334307801281bb0cac00081b6818b022c0628677031605f408680dd0075031606281110cee19d445e4111875a18ec20185a30ab903160ec83a3073e0efca4980c4820f0f7c04c40f9830a000458d40f38332044a075c0c702c101e614c80788147036c05140e5a5ce4e2206dc16f021a06bc08140a3819203a401d816f021a040c0be80dd0316082405180f90cd60332064c01b046a032404c90d501b6001401f80e50cca09d2072c0cd0dc208741db810681b7435485480b68193006c11a803b016a0314072822b244a0324a6384c9071a0344b4e824d029e0f8c06d866d0419036e0e181c703bd03260648003000a033c011808881934e2425680b6818b00ec086817d01b6055a05ac0b500760434081817d01b6050c0ab92250562051a05ac6730206071410f819305620abc0a382f302b102ce1d590d504c5028e074821080370f7400d809881370ed404c408380d6026203ec39f013101de00b80fe80eb0b2407f405f8c1a03ca02dc4cd0131014e9758098809b061c0008ab8807b0b5c07f4037964600040c840338a26056a011c03b006e026401186712e71008e0a580230066569401b8099099a0e7c22a83d921a2164405940378066008c0a5845507565c7c03b844100f900ce01984a100bd00ce0268099007a190431e95a5006e016c0ba80230296572c22a805f09660e9c20e80530ce214fc9a584ed00ea026c11a803b006604f404093a902be0c8c19b81e9029a020c25781a0810703fc26285bd09ca020a04dc09904be08743708005076e0ec41c981e51aea07bc6a94075826a00da02fc075007a115401b865f0c82493c026863d2b4a016c0ba814b046a04d409e805f034212bc04d4075807a115401b865f249e0134ad2805b02964edc11a803b03f2369c0d081e8809b00f41cf84cd2a0d00f6ad2803702ea008c22a8135006601349898075007a02644e2839f099a56348b791bd0baa137ca2a85d31e4e032201ec037009a01d4ad284552626016c04180ff0296572c06986d1005e144c349876b007901d60a580ec809b13a43ed809908aa37e428d8503006e04d401d95a500b605d4011814b0cf616cc87a8075009a17740fc80e90146068203ac05f00ea07a403ec6e10469013604180ff0d26020c07f86d3007b0e1c9e0403788aa4b9c011814b0386115401b93a5007e0e7c0cf40378046052c0e18455009a00dc088851b2696128420f95dd0ce200f2026c0230296070caee807d2b1a0264011814b0386115411a803b23e60204032809b262613a46fc819d064e19c42c286f7077603140bb8d810099026e0408723013203fc2f4942a80fb563404c814b015e00dc0d0807d046a03ac01d407d8046052c05b4037ab1a008c0a581c30136115401b8075abba08d402f403781321154000807d2bc20fe2011c14b08aa008c28c9389052204fc04c8037007601d405a823502f502d607481cb026501d601b813f01320a4401185192712146c274814b2b96115402d81f7023e00cc08e86490396071c25084b30962006c33d8705083a03fc98782ad066e1a2c01780ff063a02d40b54037804613a422a807508420e9c01b4075809e00de01b813f039201d209fc0230a324e242748455073e133498f958d07b200dc0e695368047008c11a95a1031100f622a931301fe08d404095a1027e01dca158098804711540a5818d004600f4101867a8267006c0cd813307620edc0f68da084070f0c03340198032091a05ec019017902d600c80b480a30064028413d803204f20fdc019090d047600c811c83f300641b141f3803222a20f5c019049107a600c822e813f006404f414d803205320edc01906a9017e00c805e83af006420541d180320f120dec0190c7106de00c85b4836700643e341b180324a0a074c01901d106b600c824082cf00640b341638032058a0d5c0191161066600c82de832f006457f4191803230420c7c01914d5061e00c8b68830b0064605417180322c0a0b5c0191615021e00c8b04804f00641714023831a1154989920d0132008c11a803b01fe02042de8065003201dc17180871b19008e00c8455031a483486a809901d2072400d81bb0296063c0e981710046061c0c284550a7e0d24250816b03b618f432f802708e5063e27d93110841063690681cb031301dc01d809908aa05ee65d80808297006422a866d06923e3c0bd922503e614fc4ae84a10296107c27d81bc82f7151c2a284a1253905e6252814f0a8d05ae32090ea804f092c13240158bf6009c30e8005002a0faa0b0c0191435056e3858d11269d034e00c8a768167115497380b30b2e434405b823500ed02ce22a92e7262e00e484e8ea9009e070c059968501a604d2050c0a11bcd051687590fe82831afc05740558616015209fc09900ca00ea02bc019087e012411a924f02d6015c02a410b80321df40b5810b1b7d04be08a81f8825300641c385350d1602bc304815d023a0ff2090c0191616018c60d40f386260332020c0191e5e050c0208ef104ce121a020c019028601041348486808300640a180111d3a4d749978041003e03cc7918253090d015e02b8f2f04ce09ac1348ef11eba5bec74e411f803203a40fb411189d213ec0e940ff880a03fa06fc34501bd011e1cf8451099a425c84c912309ea0fa432585a70b3e0d7c3ef8197008d) (q (ReplayFast.packedGroup 6 0x3d3c037844f007501be32a8723000202d4037809125e60c347ac820b042254fc64082152bc62cca037c06f1e9d02d605a8013007602a411a8f4f088a10c401080b5002602dc0b88023032d02de04080ff05a2009c79740a9abba02a46f340b59e9e111c01d405180420142052c2211e55014e0198052801702940058098816708d40094069836a01a2057c049075901ce1d5807281570eac1c840a787560e4a04cc3e1013102961ec809881470e3404c40a188a6026204fc3c9013102761e5809881370efc04c406d80da026204bc3c70131025626480988123134404c408d811a0582045c311031d021e3b280d280d704e40d5401b8626006a02ac0551b4d018e04e81a7036a1e62023c5e1013100ce22b809880430084009804700d600ec00080230066029422b818f018610c40538e3717aa3a02019c063006501ae03180470002039c0904063808e0004063800100c600843a2813700cf008c0c7406381fa00ea030c049249d011e0308047099e008400b81370362146c0178091004600040b080d3031e06541a281230e16148a030c0470042000402b802f002603ac01a81ab068a4a94957969b01a6431c0ca88130232194c04c4057802a004a023c0210026058c0008047004603440d98e54808f00ec03080bf01fe000408b930b00690086010803b000243cc0b040378fda21a49b5402180c600ec010802f006e000402380d3021e120c3048e4b031d011e031803b004200bc01b915110f21e043a2803b0caa00040d58571031e011c2238e0e806f146c0248099089a00dc8a8863110f220fc33186090bad00de05280338002034a010c72300c619540008033006e029400b84cd2a72118c28c81ab00ae0e2cb91812b00420d4c38e8637044a08cc36f813080af005ca5382128067018c01980ff002e00de01d8001081a034a019c6930066497c04c40338d261b8c391803b00c6195401b80571cda00ca02bc4cd08a2568484e973909ce05e402b4033800206dc0194037806e51cc000818f035607ec031865500420d4c10981050e3a08cc31f824b03ba13740d640379cda00ea019c02f006e182c36a803280c701ac031806680d7018406f8067800200d2030c00102c1015e78d964725810046022859513d6012410580ec801f037409b400b807209c4005851d0116015cb9b92dd001e4d74a51848501e606b2005c51d08c6022c008806700ae239401c8049007608d40e781c1012a0eac1e583cf078235e403580610e2e4d84263871b0bfe1aa435885010386025c005801f0136021c43f95ab088e04da04dc09b01ea06f425b9017202a384c7bf8fb30b4e09ec22c409b80762e7c07b809f02c64a2204ac06700724bd49b0408b807209c40a08067a70e3524033408782c6150443f4067a15e0f041e5803900920cbc4f5938700ae019c35892e7010e06f40448f2e810f1ac40cc406780ce13248db801100920574197849b0332018407781e080cf1324a528ffb03f5018629484ef09e213cc2958c6302fd015e024820b039217bc0574055a0be0ed48294049abba03a404381c90036015c024813b0092022c33b80668093022c02a8717009219dc0e940498e2e021c02b80550136078c2c980490be6011435f8398809303a40e580950392006c0308049013207d4081409b80ae03a404381c91b4e1c5c0e58f8f01aa026a043c08b00ae015405087172bba074c33b808702f90286aee812e813700ec03080490132035c6ad409584ae4172043c665012a1c5c2e58055056e036c0f78c7b0435015e02b809900df110401d405780ae01bcaee887f007601540548431088a03e429589c50112319ca6b87170c4d01beaee805500ae01bc0558c850316321c10d8089014101be02b803b00de01d6222817080df015caee803b085201540548445190a062c64385c104363524096938900c1015e949808a80ab147402b938900aa10a401d84410132018607481c903960f7202bc51b0112015405b803b2bba04b47c780d880ab3d44aee851b00aa059c6f3405580ae015428d80630069015e01d80550a36147428184e9139205c488184bb102a20643f5883f00ae021c030851503e60d9a030c05509d2140c28d81710a3a272425d9103102a1fac40c883f00ae021c094809880af05c401d86551ca2560c31683e7032e02eca564055abba01540628e3680ab577403780e9038e0724000801b0616027caee827700ea0422024ce291aaa38bc1ee809a805f2844000802e8033114404c401580ae006400a86b300921ac4aee806f0af6018418580a28033006400a815d0d6601243588055014704740854019802a1acc00886150a661abc29386a30a1e057402486b1022654ac10285490cee00ec0608019231e02642b480bd089648ac05a401981d200ec0df8019019202cc18580bc802b02bc0ae95dd007602bc30d815d01d21524a02825b0cee19d495381cf037e04b477f80a300220124b7e80150236015418b81da8227511c9538216817702ec1b341118b6e03fa081cda520a1036e63c81ef056d02d68098d8e816717340a2401babba022c030806f016a006a030c0b500c2022c00dc6770cea006a030c08b016a044c00d8673019a044408680db0166079c0b7818b0206071403081808227072c0744111837603a2062c677011502d6aee80e9018a044403781bb038e) (ReplayFast.packedGroup 6 0x8e0118000807305440004035817a0002019ce4b0001009e63a8000804b4544000401b8b720002009c60b000100462278000801f16dc000400d8cce0002004c4470001001e000800f00bd0006056800701760004043800d005e004485e851925ce0094009802f0012006c18980512705004e1a08d0f002659940f840138d161ae407f80370da24cea003c03b0a62001c07f8057005e0d9401c400780760016a6d881f0fae5b4a000c00104c202cc04086fb020a0d4c38e885704660f0c0028007004e00ca000c03b0026059405480350002075c01cc507057a02cc0404001802600d401d81650e3a566407f8001272100d601d816121ce00d2009c01701fe00ec05a8013007256640264039802600ec05a80d100e210c4b698e810f9a40c40334013807602d4068807102c2004c0c78e81086a019a00dc049003600ba01bc2c9015900ce6278062804302b4911808c80270084009402b8caa0bd2014c65508b9009602980128047195402a40018002004a008c1530025003e32a80ae801b018400940078ce2004a002c6430025000e003800d0066004c00c809700060014008800f0c9e4504969802e803f022c04380c30682481200ace6d0115003e0038097001a00cc0098003000a004401d8019070a4a3c2a190bd005e13ac00780170ea203fc36780c524460b2473580fb0d6d003e0038097001a000c0028011251e00cc00c800e802300cc00c853b02c600440ff80ed001f003c0098f05005d00460ff864e800b001c00680330076006430480131c96022a001c00d000e00cc231803b00320274002828701e20e64a948002800b003c3278d468007000c00280cf005500360568023000e027404f80150102004400f81d50112003411a8013004a35a479f8f3d1dca195c7a080b91c9e012c0344025802a020401d8235002608fc22f90c723164fb48a8808d06a6021a011c3390159007e056801f067202247a1401f81760cdc15f803b002a02040068235002610a405683610faa46c401296630a6e021c01785030431003600386090076027400684ad0006001400f80cb0051007e00684ad168a001c01180a1013a14ac2c686090076026c04b8011006e022400f81fd0832055478a8f5b04463d0a01bc039096e00dc2fa85a72662085201cc089198500de00184a901123d6c0fe8f15043e526c781400d81120034003803b013a182400f402982ca007e3348d7101ae3952006c007004602840518415001a42fc0fe8089029100360d6852b0b1a00440b981bf00b20034014808f003e049c065400d88f211ec006402988c64372011c67708b90056003809f013a00440318011000e025c04e809f03460cc4aa78d3b0902317a003c00700460222006cb49055607ea003c03b001a010c33c8039000e03fc11a955f01010036021800701fe4ba411a96190101001e0068011000e005401f81150085005670580b10385001e01b8011002a164409280ab000e1ae47558044802b00dc00880290086008c01d8081002a00bc03281fd270608da014c0290079011610081fb0d720aa2006c00d0087008c17a403d848a07ea006c005001900de01e8036801b0034092854f25d2004411a808100e60674031403d808611ec05340378086382c071802300224d8401792e900760bd411a808100ca068405b81a500e500ae6428c5f01ae3262011c023002600242148385005618242c681250156010c242910901fe1a2c01e402b810a0022011d24f00130024009803b004600bc00882350cee19e40408065006e00fc08a8605005500de092859127060682015c175005e14a400180050072010c0d085910156118c28c802b01c250ac07f402b83f637a402e4027809e033a004c655035a009c0048429006e00aa01ec5b71236040201bc59101561a2c021802f070a00f47a380ff123600da01ec07903f500ae0138043000e10a400891090156154c01581fb049e024a015c043005e00441558029057e03fc26285b70c161b4c93c4027824a16442c692e9001202b42ab85510a9e00bc18781fb004e54f403d8110804f00bc18781fb0caa54f42db803d0359002601d865502da009c0228051021a00ac0928009007e062c06b8157083248940e2855b017900ae32a854f0aa216342c3802b0e8e192c2db807680a314f429d88e50e4e073c2c881b900a101160178045007204942c680a4808b00bc32a80a50a521634aa08621024a02ac2fb8003000a00fc23185190a0201fc09580ca804f02042dd8065021a23943a340118b2a0114092809500ea009c008802f03f600cc00c803b0026030418780c59cda063a060c20b014b182c066409581ca01d6013807480f30c3c0564075a1be02240e3804080a31bfc07f4027815a01440088183004e00bc04093890d720b1c044820b03ee01d405281a880eb0a04136807880a3009c9c4851900f21e82013d3890b2a0114092938d004e060c04a808100a208b417b8080804f060c01340678066004a010c0210862019a010c02100e902fe01081d080e3008403840bd8042194205dc021141502b601080ac816f073c9c140b58046004a037c655035901560098107089a0bd402a40018ce60004054803a8003000405a92f3006a00ec2228f4e800302d49798f4f000200bc01d8015088e004a000c001016a4bcc0378013141608d4139808080df))) (q (ReplayFast.packedGroup 3 0x6c02d8081000a00bc01083530e3a084c00a801900fa0264041806d046200dc0f58339201d0016087800b0c120012005c05b0032002a006c003001a004400b80ff2b56566404640118006003428d8009010e0cf436a803501da182401c400d801200bc009800d1072462c0089187010d00460018009005e004c00688450fae005cb6980fe800b00cc0454003811200f405d80111e9e00ac014807d000e000c00f80ff000a02ea00fcf490dc6024402380231eaa073c0e081c900823c0c7788251005a3d2c01840078092001c017400b80fa002a000c01f0001005600a8000805700ac00040298052000201ec06f0001) (q (ReplayFast.packedGroup 1 0x3fc00e80bf252a44cc0124001800e00bc002800d0b66000c007800b0001001e0028087006a009c92d9186800b00342d980090006001c00b80ff001e) (ReplayFast.packedGroup 0 0x3b015a00f4003802f000a021c03580030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35043 : (runProg 6 (evenMask 217) (s35043,get4 s35043 0) p35043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h27 h38 h64 h72 h76 h78 h87 h88 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35043 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R (R Z7732 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1127,(R (R (R Z4908 u12 12) u76 76) u78 78),Z1127,Z1127⟩,⟨(R u38 Z1968 38),Z5756,(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u113 Z2720 113),Z6961,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3978 u72 72) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1335,(R (R Z5027 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2202,Z6092,Z2202,Z2202⟩,⟨(R u113 Z2928 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4190,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1515 93),(R Z5151 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2328 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3101 u128 128),(R Z7318 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z908,(R (R Z4755 u72 72) u78 78),Z908,Z908⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5301,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3395,Z7448,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R (R Z7768 u64 64) u128 128),Z35⟩,⟨(R u23 Z1162 23),(R (R Z4931 u12 12) u76 76),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,⟨(R Z2781 u102 102),Z7005,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z258,(R (R Z4054 u12 12) u76 76),Z258,Z258⟩,⟨Z1354,(R (R Z5050 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u107 Z2228 107),Z6194,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2972,Z7192,Z2972,Z2972⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨(R u93 Z1546 93),(R Z5176 u78 78),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6597 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7351 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z4783 u72 72),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u107 Z1818 107),Z5373,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z6865,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R (R Z7482 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R (R Z7795 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u87 87) 88),(R (R Z4951 u12 12) u76 76),(R u88 (R (R Z1252 u72 72) u87 87) 88),(R u88 (R (R Z1252 u72 72) u87 87) 88)⟩,⟨(R u38 Z2062 38),Z5866,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2819,(R (R Z7035 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z309,(R (R Z4100 u12 12) u76 76),Z309,Z309⟩,⟨(R u27 Z1414 27),(R Z5070 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2247 43),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2992,(R (R Z7256 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R Z746 u16 16),Z4616,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1581 23),Z5195,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2483,Z6694,Z2483,Z2483⟩,⟨Z3209,(R Z7374 u16 16),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z1021 88),(R Z4831 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1867,Z5437,Z1867,Z1867⟩,⟨Z2651,Z6903,Z2651,Z2651⟩,⟨Z3572,(R (R Z7538 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3868,(R (R Z7839 u64 64) u128 128),Z139⟩,⟨Z1315,(R (R Z4987 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6028 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7086,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4122 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1463 u76 76) u91 91),(R Z5097 u78 78),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u45 Z2311 45),Z6364,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3047 u91 91),(R Z7297 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z813,(R (R (R Z4734 u12 12) u72 72) u76 76),Z813,Z813⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5242,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6764 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,Z7405,Z3325,Z3325⟩⟩,⟨⟨Z1095,(R Z4884 u72 72),Z1095,Z1095⟩,⟨Z1888,Z5618,Z1888,Z1888⟩,⟨Z2674,(R Z6928 u16 16),Z2674,Z2674⟩,⟨Z3641,Z7599,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,Z7738,(R u65 Z22 65)⟩,⟨(R u88 Z1133 88),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2017,Z5760,Z2017,Z2017⟩,⟨Z2734,Z6966,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z225 65),(R Z3998 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1340,(R (R Z5038 u12 12) u76 76),Z1340,Z1340⟩,⟨Z2206,(R Z6108 u16 16),Z2206,Z2206⟩,⟨Z2942,(R (R Z7172 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4226,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1519,(R Z5155 u78 78),Z1519,Z1519⟩,⟨(R u45 Z2332 45),Z6548,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R Z7323 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z927,(R (R Z4763 u72 72) u78 78),Z927,Z927⟩,⟨Z1755,Z5306,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3418,Z7453,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,Z7776,(R u1 Z39 1)⟩,⟨(R u23 Z1166 23),(R (R Z4935 u12 12) u76 76),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2049,Z5810,Z2049,Z2049⟩,⟨(R Z2785 u102 102),Z7016,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4064 u12 12) u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1358,(R (R Z5054 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u107 Z2233 107),(R (R Z6230 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2978,Z7208,Z2978,Z2978⟩⟩,⟨⟨(R u109 Z659 109),Z4460,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1552 93),(R Z5180 u78 78),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6620,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3180 u64 64),(R Z7357 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z993,(R Z4792 u72 72),Z993,Z993⟩,⟨Z1833,Z5387,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6875,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3491,Z7496,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3843,(R (R Z7811 u64 64) u128 128),Z88⟩,⟨(R u93 Z1286 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2066,Z5871,Z2066,Z2066⟩,⟨Z2834,(R Z7054 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z344,(R (R Z4104 u12 12) u76 76),Z344,Z344⟩,⟨(R u27 Z1420 27),(R Z5078 u78 78),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2270 107),Z6296,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2996,Z7263,Z2996,Z2996⟩⟩,⟨⟨Z750,Z4688,Z750,Z750⟩,⟨(R u27 Z1591 27),Z5204,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2490 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u88 Z1027 88),(R Z4837 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1875,Z5442,Z1875,Z1875⟩,⟨Z2659,Z6913,Z2659,Z2659⟩,⟨Z3602,Z7547,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3876,(R (R Z7848 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1319,(R (R Z5012 u12 12) u76 76),Z1319,Z1319⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6046,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,(R (R Z7106 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z414 1),(R Z4152 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1494 93),(R Z5101 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6386,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3074 u64 64),(R Z7301 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R (R Z4741 u12 12) u72 72) u76 76),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1654,Z5270,Z1654,Z1654⟩,⟨(R u113 Z2520 113),(R Z6771 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3351,Z7413,Z3351,Z3351⟩⟩,⟨⟨Z1103,(R Z4890 u72 72),Z1103,Z1103⟩,⟨(R u109 Z1930 109),Z5634,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,Z6932,Z2678,Z2678⟩,⟨Z3671,Z7619,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R (R Z7747 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u88 Z1137 88),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2022,Z5773,Z2022,Z2022⟩,⟨(R u38 Z2754 38),(R (R Z6991 u64 64) u128 128),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4032 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R (R Z5042 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u43 Z2217 43),Z6132,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2956,(R Z7177 u16 16),Z2956,Z2956⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4248,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1533,(R Z5160 u78 78),Z1533,Z1533⟩,⟨(R u45 Z2336 45),Z6560,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3134 109),(R Z7329 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z933,(R (R Z4767 u72 72) u78 78),Z933,Z933⟩,⟨(R Z1778 u102 102),Z5310,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2556 113),Z6849,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,Z7459,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,Z7783,(R u1 Z45 1)⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z4942 u12 12) u76 76),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u38 Z2053 38),Z5851,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R u23 Z2796 23),Z7023,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4082 u12 12) u76 76),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u27 Z1365 27),(R Z5058 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2238 107),(R Z6252 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2984,Z7238,Z2984,Z2984⟩⟩,⟨⟨Z688,Z4556,Z688,Z688⟩,⟨Z1560,(R Z5185 u78 78),Z1560,Z1560⟩,⟨Z2435,Z6646,Z2435,Z2435⟩,⟨Z3189,(R Z7363 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z1003,(R Z4797 u72 72),Z1003,Z1003⟩,⟨Z1849,Z5404,Z1849,Z1849⟩,⟨Z2626,(R (R Z6883 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3512,Z7523,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,Z7819,(R u65 Z116 65)⟩,⟨Z1307,(R (R Z4963 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2080,Z5972,Z2080,Z2080⟩,⟨(R Z2838 u87 87),(R Z7062 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4110 u12 12) u76 76),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1431,(R Z5084 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2276 107),Z6320,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3005 43),(R (R Z7277 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z756,Z4704,Z756,Z756⟩,⟨Z1608,Z5209,Z1608,Z1608⟩,⟨(R u113 Z2507 113),Z6722,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3258 u128 128),(R Z7388 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u88 Z1033 88),(R Z4864 u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1879,Z5500,Z1879,Z1879⟩,⟨Z2664,(R Z6919 u16 16),Z2664,Z2664⟩,⟨Z3616,Z7558,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3880,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1323,(R (R Z5017 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2176,Z6064,Z2176,Z2176⟩,⟨(R u88 Z2873 88),Z7141,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4168 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1501 93),(R Z5121 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2320 109),Z6420,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1662 88),Z5276,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2524 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z7419,Z3359,Z3359⟩⟩,⟨⟨Z1113,(R Z4897 u72 72),Z1113,Z1113⟩,⟨(R u38 Z1955 38),Z5644,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u49 Z2688 49),Z6940,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3677,(R (R Z7629 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,Z7756,(R u65 Z30 65)⟩,⟨Z1146,(R (R Z4924 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2032,Z5781,Z2032,Z2032⟩,⟨Z2769,Z7001,Z2769,Z2769⟩⟩,⟨⟨Z244,(R Z4046 u72 72),Z244,Z244⟩,⟨Z1348,(R (R Z5046 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u43 Z2224 43),(R (R Z6166 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2962,(R Z7184 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4300,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1537,(R Z5164 u78 78),Z1537,Z1537⟩,⟨(R u109 Z2356 109),Z6574,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),(R Z7344 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z4779 u72 72),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R Z1782 u102 102),Z5348,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,Z7474,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,Z7788,(R u65 Z65 65)⟩,⟨(R u88 Z1245 88),(R (R Z4947 u12 12) u76 76),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2058,Z5862,Z2058,Z2058⟩,⟨Z2808,Z7027,Z2808,Z2808⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z4088 u12 12) u76 76),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u27 Z1383 27),(R Z5066 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2242,(R Z6270 u16 16),Z2242,Z2242⟩,⟨Z2988,Z7250,Z2988,Z2988⟩⟩,⟨⟨(R Z695 u16 16),Z4580,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z5189 u78 78),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6680,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3205 u128 128),(R Z7368 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4810 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1857,Z5409,Z1857,Z1857⟩,⟨Z2646,Z6897,Z2646,Z2646⟩,⟨Z3540,Z7531,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R (R Z7831 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1311,(R (R Z4982 u12 12) u76 76),Z1311,Z1311⟩,⟨(R (R Z2097 u72 72) u102 102),Z6012,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2843,Z7073,Z2843,Z2843⟩⟩,⟨⟨Z357,(R (R Z4115 u12 12) u76 76),Z357,Z357⟩,⟨Z1457,(R Z5089 u78 78),Z1457,Z1457⟩,⟨(R u45 Z2306 45),Z6340,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3031 107),(R (R Z7292 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z773,Z4720,Z773,Z773⟩,⟨(R (R Z1646 u16 16) u24 24),Z5219,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),(R Z6732 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z1067 u29 29),(R Z4871 u72 72),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1884,Z5611,Z1884,Z1884⟩,⟨Z2670,(R Z6924 u16 16),Z2670,Z2670⟩,⟨Z3620,(R (R Z7587 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3884,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1327,(R (R Z5023 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨(R u88 Z2885 88),Z7152,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z459,(R Z4176 u78 78),Z459,Z459⟩,⟨(R u93 Z1509 93),(R Z5125 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2324 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3094,(R Z7314 u16 16),Z3094,Z3094⟩⟩,⟨⟨Z883,(R (R (R Z4750 u12 12) u72 72) u76 76),Z883,Z883⟩,⟨(R Z1674 u128 128),Z5296,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2528 49),Z6790,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,Z7440,Z3375,Z3375⟩⟩,⟨⟨(R u88 Z1123 88),(R Z4903 u72 72),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u38 Z1964 38),Z5649,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2713 113),Z6949,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3684,Z7693,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z7733,(R u65 Z19 65)⟩,⟨Z1128,(R (R (R Z4911 u12 12) u76 76) u78 78),Z1128,Z1128⟩,⟨(R u38 Z1969 38),Z5757,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u113 Z2725 113),Z6962,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3979 u72 72) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1336,(R (R Z5028 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2203,Z6094,Z2203,Z2203⟩,⟨(R u113 Z2930 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z495,Z4202,Z495,Z495⟩,⟨(R u93 Z1516 93),(R Z5152 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2329,(R (R Z6532 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3102,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z920,(R (R Z4758 u72 72) u78 78),Z920,Z920⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5302,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),Z6803,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3397,Z7449,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,Z7769,(R u1 Z36 1)⟩,⟨(R u23 Z1163 23),(R (R Z4932 u12 12) u76 76),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2046,Z5798,Z2046,Z2046⟩,⟨Z2782,Z7007,Z2782,Z2782⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4056 u12 12) u76 76),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1355,(R (R Z5051 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u107 Z2229 107),Z6198,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2973,Z7193,Z2973,Z2973⟩⟩,⟨⟨(R u45 Z622 45),Z4448,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1547 93),(R Z5177 u78 78),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6598 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3158,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z989,(R Z4786 u72 72),Z989,Z989⟩,⟨(R u107 Z1819 107),Z5377,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z6869,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3467,(R (R Z7485 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R (R Z7796 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R (R Z4953 u12 12) u76 76),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R u38 Z2063 38),Z5867,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2821,(R (R Z7036 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4101 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 Z1415 27),(R Z5071 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 Z2248 43),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2993,Z7257,Z2993,Z2993⟩⟩,⟨⟨(R Z747 u16 16),Z4620,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,Z5199,Z1582,Z1582⟩,⟨(R Z2484 u128 128),(R (R Z6698 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3210 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4833 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1869,Z5438,Z1869,Z1869⟩,⟨Z2652,Z6907,Z2652,Z2652⟩,⟨Z3575,Z7540,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R (R Z7841 u64 64) u128 128),Z141⟩,⟨Z1316,(R (R Z4988 u12 12) u76 76),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6032,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7092,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4124 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1464 u76 76) u91 91),(R Z5098 u78 78),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 Z2312 45),Z6366,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,(R Z7298 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z4735 u12 12) u72 72) u76 76),(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5244,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6765 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,Z7406,Z3326,Z3326⟩⟩,⟨⟨Z1100,(R Z4885 u72 72),Z1100,Z1100⟩,⟨Z1889,Z5621,Z1889,Z1889⟩,⟨Z2675,(R Z6929 u16 16),Z2675,Z2675⟩,⟨Z3653,Z7601,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7739,(R u65 Z23 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2018,Z5769,Z2018,Z2018⟩,⟨(R u38 Z2748 38),Z6967,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4012 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R (R Z5039 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z6112,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R Z7173 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4232,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1530,(R Z5156 u78 78),Z1530,Z1530⟩,⟨(R u45 Z2333 45),Z6552,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3108 45),(R Z7325 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z930,(R (R Z4764 u72 72) u78 78),Z930,Z930⟩,⟨Z1771,Z5307,Z1771,Z1771⟩,⟨(R u113 Z2553 113),Z6839,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3447,Z7455,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7777,(R u1 Z41 1)⟩,⟨(R u23 Z1167 23),(R (R Z4936 u12 12) u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u38 Z2050 38),Z5815,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R Z2786 u102 102),Z7017,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4070 u12 12) u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1359,(R (R Z5055 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u107 Z2234 107),(R (R Z6232 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2979,Z7211,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1554 93),(R Z5181 u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6626 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3181 u64 64),(R Z7358 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z997,(R Z4794 u72 72),Z997,Z997⟩,⟨Z1837,Z5388,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3493,(R (R Z7500 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R (R Z7814 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z5872,Z2067,Z2067⟩,⟨(R Z2835 u87 87),(R Z7055 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4105 u12 12) u76 76),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u27 Z1422 27),(R Z5079 u78 78),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 Z2271 107),Z6306,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2997,(R (R Z7264 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z752,Z4692,Z752,Z752⟩,⟨(R u23 Z1592 23),Z5205,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2496 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3235 u64 64),(R Z7383 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1028 88),(R Z4859 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1876,Z5495,Z1876,Z1876⟩,⟨Z2660,(R (R Z6916 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3613,Z7552,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z177,Z3877,(R (R Z7850 u64 64) u128 128),Z177⟩,⟨Z1320,(R (R Z5014 u12 12) u76 76),Z1320,Z1320⟩,⟨Z2155,Z6048,Z2155,Z2155⟩,⟨Z2869,Z7125,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z417 1),(R Z4156 u78 78),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u93 Z1497 93),(R Z5117 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6392,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3075 u64 64),(R Z7302 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z4742 u12 12) u72 72) u76 76),(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨(R u88 Z1656 88),Z5271,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2521 113),(R Z6774 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,Z7414,Z3352,Z3352⟩⟩,⟨⟨Z1104,(R Z4891 u72 72),Z1104,Z1104⟩,⟨(R u109 Z1931 109),Z5638,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2679,Z6933,Z2679,Z2679⟩,⟨Z3672,(R (R Z7622 u64 64) u128 128),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R (R Z7753 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1138,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1138,Z1138⟩,⟨Z2025,Z5776,Z2025,Z2025⟩,⟨Z2756,Z6995,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),(R Z4036 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,(R (R Z5043 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u43 Z2221 43),Z6140,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2958,(R Z7178 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z512,Z4252,Z512,Z512⟩,⟨Z1534,(R Z5161 u78 78),Z1534,Z1534⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6562,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u109 Z3137 109),(R Z7330 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z934,(R Z4768 u72 72),Z934,Z934⟩,⟨(R Z1779 u102 102),Z5311,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2557 113),Z6850,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3455,(R (R Z7460 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,Z7784,(R u65 Z62 65)⟩,⟨(R u88 Z1238 88),(R (R Z4943 u12 12) u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2054,Z5852,Z2054,Z2054⟩,⟨(R u23 Z2797 23),Z7024,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4083 u12 12) u76 76),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u27 Z1371 27),(R Z5060 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2239 107),(R Z6256 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2985,Z7239,Z2985,Z2985⟩⟩,⟨⟨(R Z692 u16 16),Z4568,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1563,(R Z5186 u78 78),Z1563,Z1563⟩,⟨(R Z2457 u16 16),(R (R Z6650 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3201,(R Z7364 u16 16),Z3201,Z3201⟩⟩,⟨⟨Z1004,(R Z4798 u72 72),Z1004,Z1004⟩,⟨Z1850,Z5405,Z1850,Z1850⟩,⟨Z2628,(R Z6885 u16 16),Z2628,Z2628⟩,⟨Z3517,Z7525,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R (R Z7822 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1308,(R (R Z4964 u12 12) u76 76),Z1308,Z1308⟩,⟨Z2081,Z5980,Z2081,Z2081⟩,⟨(R Z2839 u87 87),(R Z7065 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4112 u12 12) u76 76),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1450,(R Z5085 u78 78),Z1450,Z1450⟩,⟨(R u45 Z2299 45),Z6326,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7282 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z758,Z4706,Z758,Z758⟩,⟨(R u93 Z1614 93),Z5213,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2508 113),Z6724,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3260 u128 128),(R Z7390 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u88 Z1034 88),(R Z4865 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1880,Z5502,Z1880,Z1880⟩,⟨Z2665,(R Z6921 u16 16),Z2665,Z2665⟩,⟨Z3617,(R (R Z7560 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3881,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1324,(R (R Z5018 u12 12) u76 76),Z1324,Z1324⟩,⟨Z2177,Z6066,Z2177,Z2177⟩,⟨(R u88 Z2876 88),(R (R Z7144 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4169 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1503 93),(R Z5122 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2321 109),Z6432,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3082,(R Z7307 u16 16),Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1663,Z5281,Z1663,Z1663⟩,⟨(R u49 Z2525 49),Z6784,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3363,(R (R Z7422 u64 64) u128 128),Z3363,Z3363⟩⟩,⟨⟨Z1114,(R Z4898 u72 72),Z1114,Z1114⟩,⟨(R u38 Z1956 38),Z5645,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u49 Z2694 49),Z6941,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3680,(R (R Z7631 u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R (R Z7758 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u23 Z1159 23),(R (R Z4927 u12 12) u76 76),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2038,Z5782,Z2038,Z2038⟩,⟨Z2771,Z7002,Z2771,Z2771⟩⟩,⟨⟨Z247,(R Z4048 u72 72),Z247,Z247⟩,⟨Z1350,(R (R Z5047 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u43 Z2225 43),Z6174,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2965,(R Z7186 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z551 107),Z4304,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1538,(R Z5173 u78 78),Z1538,Z1538⟩,⟨(R u109 Z2358 109),Z6586,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3145 109),(R Z7347 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z4780 u72 72),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1784,Z5349,Z1784,Z1784⟩,⟨(R u49 Z2578 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3462,(R (R Z7478 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R (R Z7790 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u87 87) 88),(R (R Z4948 u12 12) u76 76),(R u88 (R (R Z1248 u72 72) u87 87) 88),(R u88 (R (R Z1248 u72 72) u87 87) 88)⟩,⟨Z2059,Z5863,Z2059,Z2059⟩,⟨Z2815,(R (R Z7030 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z300,(R (R Z4094 u12 12) u76 76),Z300,Z300⟩,⟨(R u27 Z1384 27),(R Z5067 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2243 43),(R Z6272 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2989,Z7251,Z2989,Z2989⟩⟩,⟨⟨Z696,Z4584,Z696,Z696⟩,⟨(R u27 Z1578 27),(R Z5190 u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2476,(R (R Z6686 u64 64) u128 128),Z2476,Z2476⟩,⟨(R Z3206 u128 128),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4811 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1858,Z5410,Z1858,Z1858⟩,⟨Z2647,Z6898,Z2647,Z2647⟩,⟨Z3560,Z7533,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R (R Z7832 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1312,(R (R Z4984 u12 12) u76 76),Z1312,Z1312⟩,⟨(R (R Z2098 u72 72) u102 102),Z6016,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2846,Z7074,Z2846,Z2846⟩⟩,⟨⟨Z360,(R (R Z4116 u12 12) u76 76),Z360,Z360⟩,⟨(R (R Z1460 u76 76) u91 91),(R Z5093 u78 78),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 Z2308 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),(R Z7293 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z774,Z4724,Z774,Z774⟩,⟨(R (R Z1647 u24 24) u64 64),Z5221,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4872 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1885,Z5612,Z1885,Z1885⟩,⟨Z2671,(R Z6925 u16 16),Z2671,Z2671⟩,⟨Z3633,Z7593,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1330,(R (R Z5024 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2199,Z6080,Z2199,Z2199⟩,⟨(R Z2887 u128 128),Z7158,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z477,(R Z4180 u78 78),Z477,Z477⟩,⟨(R u93 Z1510 93),(R Z5126 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2325 109),Z6498,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3098,(R Z7315 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z904,(R (R Z4751 u72 72) u78 78),Z904,Z904⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3378,(R (R Z7443 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R u88 Z1124 88),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u38 Z1965 38),Z5650,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u113 Z2714 113),Z6950,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3686,(R (R Z7696 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z7735,(R u65 Z20 65)⟩,⟨Z1131,(R (R (R Z4912 u12 12) u76 76) u78 78),Z1131,Z1131⟩,⟨Z1996,Z5758,Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z6963,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z218,(R (R Z3980 u72 72) u78 78),Z218,Z218⟩,⟨Z1337,(R (R Z5036 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2204,(R (R Z6098 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u113 Z2934 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,Z4216,Z505,Z505⟩,⟨(R u93 Z1517 93),(R Z5153 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2330 45),Z6534,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3103 u128 128),(R Z7321 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z923,(R (R Z4759 u72 72) u78 78),Z923,Z923⟩,⟨Z1731,Z5304,Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3399,Z7451,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,Z7774,(R u1 Z37 1)⟩,⟨(R u23 Z1164 23),(R (R Z4933 u12 12) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2047,Z5803,Z2047,Z2047⟩,⟨(R Z2783 u102 102),(R (R Z7008 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z261,(R (R Z4060 u12 12) u76 76),Z261,Z261⟩,⟨Z1356,(R (R Z5052 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u107 Z2230 107),Z6218,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2975,Z7200,Z2975,Z2975⟩⟩,⟨⟨(R Z639 u29 29),Z4452,(R Z639 u29 29),(R Z639 u29 29)⟩,⟨(R u93 Z1549 93),(R Z5178 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6599 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3176,(R Z7353 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z991,(R Z4789 u72 72),Z991,Z991⟩,⟨(R u107 Z1827 107),Z5379,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z6870,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,(R (R Z7487 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R (R Z7802 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1254,(R (R Z4956 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u38 Z2064 38),Z5868,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨Z2827,Z7051,Z2827,Z2827⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4102 u12 12) u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u27 Z1417 27),(R Z5072 u78 78),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u43 Z2250 43),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2994,Z7261,Z2994,Z2994⟩⟩,⟨⟨(R Z748 u16 16),Z4676,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5201,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R Z2485 u128 128),(R (R Z6700 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3211,(R Z7377 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z1024,(R Z4834 u72 72),Z1024,Z1024⟩,⟨Z1870,Z5440,Z1870,Z1870⟩,⟨Z2653,Z6908,Z2653,Z2653⟩,⟨Z3578,Z7543,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z160,Z3874,(R (R Z7842 u64 64) u128 128),Z160⟩,⟨Z1317,(R (R Z4989 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6034,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4128 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1465 u76 76),(R Z5099 u78 78),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2313 109),Z6372,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3067,(R Z7299 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z4736 u12 12) u72 72) u76 76),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1652,Z5245,Z1652,Z1652⟩,⟨(R u113 Z2517 113),(R Z6766 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,Z7408,Z3328,Z3328⟩⟩,⟨⟨Z1101,(R Z4886 u72 72),Z1101,Z1101⟩,⟨Z1890,Z5622,Z1890,Z1890⟩,⟨Z2676,(R Z6930 u16 16),Z2676,Z2676⟩,⟨Z3654,(R (R Z7604 u64 64) u128 128),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7740 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u88 Z1135 88),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2020,Z5770,Z2020,Z2020⟩,⟨Z2749,(R (R Z6970 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z227 65),(R Z4016 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,(R (R Z5040 u12 12) u76 76),Z1342,Z1342⟩,⟨(R u43 Z2213 43),Z6116,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2947,(R Z7174 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z509 u76 76),Z4240,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1531,(R Z5158 u78 78),Z1531,Z1531⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6554,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u45 Z3117 45),(R Z7327 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z931,(R (R Z4765 u72 72) u78 78),Z931,Z931⟩,⟨Z1772,Z5308,Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z6843,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3451,Z7456,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R (R Z7781 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u23 Z1168 23),(R (R Z4937 u12 12) u76 76),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u38 Z2051 38),Z5843,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2787,(R (R Z7021 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z268,(R (R Z4072 u12 12) u76 76),Z268,Z268⟩,⟨(R u27 Z1361 27),(R (R Z5056 u12 12) u76 76),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2235 107),(R Z6236 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2982,(R (R Z7214 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4464,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1556,(R Z5183 u78 78),Z1556,Z1556⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6628 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3182 u64 64),(R Z7360 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z998,(R Z4795 u72 72),Z998,Z998⟩,⟨Z1840,Z5389,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R (R Z7521 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R (R Z7816 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u93 Z1299 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,Z5956,Z2068,Z2068⟩,⟨(R Z2836 u87 87),(R Z7059 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4107 u12 12) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1426,(R Z5081 u78 78),Z1426,Z1426⟩,⟨(R u107 Z2273 107),Z6312,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2998,Z7270,Z2998,Z2998⟩⟩,⟨⟨Z753,Z4696,Z753,Z753⟩,⟨(R u93 Z1601 93),Z5206,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),Z6713,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3236 u64 64),(R Z7384 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1031,(R Z4861 u72 72),Z1031,Z1031⟩,⟨Z1877,Z5496,Z1877,Z1877⟩,⟨Z2662,(R Z6917 u16 16),Z2662,Z2662⟩,⟨Z3614,(R (R Z7556 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z183,Z3878,(R (R Z7851 u64 64) u128 128),Z183⟩,⟨Z1321,(R (R Z5015 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2169,Z6058,Z2169,Z2169⟩,⟨(R u88 Z2870 88),Z7134,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4162 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1498 93),(R Z5118 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3076,(R Z7303 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1657,Z5272,Z1657,Z1657⟩,⟨Z2522,(R Z6775 u16 16),Z2522,Z2522⟩,⟨Z3353,Z7415,Z3353,Z3353⟩⟩,⟨⟨Z1105,(R Z4892 u72 72),Z1105,Z1105⟩,⟨(R Z1939 u102 102),Z5639,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2680,Z6936,Z2680,Z2680⟩,⟨Z3674,Z7623,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,Z7754,(R u65 Z28 65)⟩,⟨Z1139,(R (R Z4921 u12 12) u76 76),Z1139,Z1139⟩,⟨Z2026,Z5777,Z2026,Z2026⟩,⟨Z2762,Z6997,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z237 65),(R Z4040 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1346,(R (R Z5044 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u43 Z2222 43),Z6152,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2959,(R Z7179 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4262,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1535,(R Z5162 u78 78),Z1535,Z1535⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z6566 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z936,(R Z4774 u72 72),Z936,Z936⟩,⟨(R Z1780 u102 102),Z5312,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2558 113),Z6851,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3456,Z7465,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R (R Z7786 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u88 Z1240 88),(R (R Z4945 u12 12) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2056,Z5855,Z2056,Z2056⟩,⟨(R u23 Z2805 23),Z7025,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z4084 u12 12) u76 76),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u27 Z1381 27),(R Z5063 u78 78),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2240 107),(R Z6264 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2986,(R (R Z7247 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z693 u16 16),Z4572,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1571 u78 78),(R Z5187 u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6656,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3202,(R Z7365 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z1005,(R Z4800 u72 72),Z1005,Z1005⟩,⟨Z1853,Z5407,Z1853,Z1853⟩,⟨Z2635,Z6886,Z2635,Z2635⟩,⟨Z3521,Z7526,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R (R Z7826 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1309,(R (R Z4965 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨Z2840,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4113 u12 12) u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1452,(R Z5086 u78 78),Z1452,Z1452⟩,⟨(R u45 Z2300 45),Z6328,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7288,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z767,Z4708,Z767,Z767⟩,⟨(R (R Z1623 u87 87) u91 91),Z5217,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2509 113),Z6725,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3261 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1039,(R Z4866 u72 72),Z1039,Z1039⟩,⟨Z1881,Z5507,Z1881,Z1881⟩,⟨Z2666,(R Z6922 u16 16),Z2666,Z2666⟩,⟨Z3618,(R (R Z7563 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3882,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1325,(R (R Z5019 u12 12) u76 76),Z1325,Z1325⟩,⟨Z2178,Z6072,Z2178,Z2178⟩,⟨(R u88 Z2879 88),Z7149,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4171 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1506 93),(R Z5123 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2322 109),Z6440,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3087,(R Z7309 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1665 88),Z5282,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2526 49),Z6786,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,Z7434,Z3372,Z3372⟩⟩,⟨⟨Z1115,(R Z4900 u72 72),Z1115,Z1115⟩,⟨(R u38 Z1959 38),Z5646,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u113 Z2708 113),Z6942,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3682,(R (R Z7632 u64 64) u128 128),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R (R Z7762 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u23 Z1160 23),(R (R Z4928 u12 12) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2041,Z5784,Z2041,Z2041⟩,⟨Z2775,Z7003,Z2775,Z2775⟩⟩,⟨⟨Z249,(R (R (R Z4050 u12 12) u76 76) u78 78),Z249,Z249⟩,⟨Z1351,(R (R Z5048 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u107 Z2226 107),Z6178,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2968,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u107 Z556 107),Z4310,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1539,(R Z5174 u78 78),Z1539,Z1539⟩,⟨(R u109 Z2361 109),Z6592,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7348 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4781 u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1789 43),Z5350,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,Z7479,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,Z7791,(R u65 Z67 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u87 87) 88),(R (R Z4949 u12 12) u76 76),(R u88 (R (R Z1250 u72 72) u87 87) 88),(R u88 (R (R Z1250 u72 72) u87 87) 88)⟩,⟨(R u38 Z2060 38),Z5864,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2816,Z7032,Z2816,Z2816⟩⟩,⟨⟨(R u23 Z303 23),(R (R Z4096 u12 12) u76 76),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u27 Z1385 27),(R Z5068 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2244 43),(R Z6278 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2990,Z7253,Z2990,Z2990⟩⟩,⟨⟨(R Z697 u16 16),Z4588,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u27 Z1579 27),(R Z5191 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2479,(R (R Z6688 u64 64) u128 128),Z2479,Z2479⟩,⟨(R Z3207 u128 128),(R Z7372 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1017,(R Z4812 u72 72),Z1017,Z1017⟩,⟨Z1859,Z5411,Z1859,Z1859⟩,⟨Z2648,(R (R Z6900 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3569,Z7534,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,Z7833,(R u65 Z128 65)⟩,⟨Z1313,(R (R Z4985 u12 12) u76 76),Z1313,Z1313⟩,⟨(R (R Z2099 u72 72) u102 102),Z6020,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2852,Z7078,Z2852,Z2852⟩⟩,⟨⟨Z366,(R (R Z4118 u12 12) u76 76),Z366,Z366⟩,⟨(R Z1461 u91 91),(R Z5095 u78 78),(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u45 Z2309 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3037 107),(R Z7294 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z775,Z4732,Z775,Z775⟩,⟨(R (R Z1648 u16 16) u64 64),Z5240,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3322,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4873 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1886,Z5614,Z1886,Z1886⟩,⟨Z2672,(R Z6926 u16 16),Z2672,Z2672⟩,⟨Z3635,(R (R Z7596 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1333,(R (R Z5025 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2200,Z6084,Z2200,Z2200⟩,⟨(R u49 Z2902 49),Z7159,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z478,(R Z4184 u78 78),Z478,Z478⟩,⟨(R u93 Z1513 93),(R Z5148 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2326 109),Z6506,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3099 u128 128),(R Z7316 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z906,(R (R Z4752 u72 72) u78 78),Z906,Z906⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5299,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),Z6796,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,Z7444,Z3392,Z3392⟩⟩,⟨⟨(R u88 Z1125 88),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u38 Z1966 38),Z5651,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u113 Z2718 113),Z6954,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3688,(R (R Z7704 u64 64) u128 128),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7736,(R u65 Z21 65)⟩,⟨(R u88 Z1132 88),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2006,Z5759,Z2006,Z2006⟩,⟨Z2731,Z6965,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),(R Z3988 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1338,(R (R Z5037 u12 12) u76 76),Z1338,Z1338⟩,⟨Z2205,(R (R Z6100 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u113 Z2937 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4220,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1518 93),(R Z5154 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6542,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R Z3104 u128 128),(R Z7322 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z924,(R (R Z4761 u72 72) u78 78),Z924,Z924⟩,⟨(R u38 Z1742 38),Z5305,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2551 113),Z6811,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R (R Z7452 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R (R Z7775 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u23 Z1165 23),(R (R Z4934 u12 12) u76 76),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2048,Z5807,Z2048,Z2048⟩,⟨(R Z2784 u102 102),(R (R Z7015 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4062 u12 12) u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1357,(R (R Z5053 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u107 Z2232 107),Z6226,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2976,(R (R Z7201 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u109 Z657 109),Z4458,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1550 93),(R Z5179 u78 78),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6600 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3179 u64 64),(R Z7356 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z992,(R Z4790 u72 72),Z992,Z992⟩,⟨(R u107 Z1828 107),Z5380,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3489,(R (R Z7488 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3842,(R (R Z7807 u64 64) u128 128),Z87⟩,⟨(R Z1279 u29 29),(R (R Z4957 u12 12) u76 76),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u38 Z2065 38),Z5870,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨Z2830,(R Z7053 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z341,(R (R Z4103 u12 12) u76 76),Z341,Z341⟩,⟨(R u27 Z1418 27),(R Z5075 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2269 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2995,Z7262,Z2995,Z2995⟩⟩,⟨⟨(R Z749 u16 16),Z4684,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5203,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R Z2486 u128 128),(R (R Z6706 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3232 u64 64),(R Z7379 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u88 Z1026 88),(R Z4835 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1874,Z5441,Z1874,Z1874⟩,⟨Z2654,Z6912,Z2654,Z2654⟩,⟨Z3579,(R (R Z7545 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3875,(R (R Z7845 u64 64) u128 128),Z164⟩,⟨Z1318,(R (R Z4990 u12 12) u76 76),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7103,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4150 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R Z5100 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6384,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),(R Z7300 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z4738 u12 12) u72 72) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u88 Z1653 88),Z5268,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2518 113),(R Z6770 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,(R (R Z7410 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1102,(R Z4887 u72 72),Z1102,Z1102⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5633,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2677,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2677,Z2677⟩,⟨Z3656,(R (R Z7617 u64 64) u128 128),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7742,(R u65 Z25 65)⟩,⟨(R u88 Z1136 88),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2021,Z5772,Z2021,Z2021⟩,⟨(R u38 Z2750 38),Z6987,(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4030 u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1343,(R (R Z5041 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u43 Z2214 43),Z6120,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2949,(R Z7175 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z510 u78 78),Z4246,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1532,(R Z5159 u78 78),Z1532,Z1532⟩,⟨(R u45 Z2335 45),Z6556,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3119 45),(R Z7328 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z932,(R (R Z4766 u72 72) u78 78),Z932,Z932⟩,⟨Z1773,Z5309,Z1773,Z1773⟩,⟨(R u113 Z2555 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3452,Z7457,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,Z7782,(R u1 Z44 1)⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z4939 u12 12) u76 76),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u38 Z2052 38),Z5846,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2795,Z7022,Z2795,Z2795⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4081 u12 12) u76 76),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u27 Z1362 27),(R Z5057 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2236 107),(R Z6244 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2983,(R (R Z7226 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4466,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1558,(R Z5184 u78 78),Z1558,Z1558⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6638,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3184 u64 64),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z999,(R Z4796 u72 72),Z999,Z999⟩,⟨Z1847,Z5403,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,Z7522,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R Z7817 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R Z1304 u91 91),(R (R Z4962 u12 12) u76 76),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2069,Z5960,Z2069,Z2069⟩,⟨(R Z2837 u87 87),(R Z7060 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4108 u12 12) u76 76),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1428,(R Z5083 u78 78),Z1428,Z1428⟩,⟨(R u107 Z2274 107),Z6314,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2999,Z7272,Z2999,Z2999⟩⟩,⟨⟨Z755,Z4700,Z755,Z755⟩,⟨(R u93 Z1602 93),Z5207,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2506 113),(R Z6715 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3237,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u88 Z1032 88),(R Z4863 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1878,Z5499,Z1878,Z1878⟩,⟨Z2663,(R Z6918 u16 16),Z2663,Z2663⟩,⟨Z3615,Z7557,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3879,(R (R Z7852 u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨Z1322,(R (R Z5016 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2175,Z6062,Z2175,Z2175⟩,⟨Z2872,(R (R Z7136 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),(R Z4166 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1500 93),(R Z5120 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2319 109),Z6412,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3077 u64 64),(R Z7305 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1659 88),Z5275,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2523 49),(R Z6777 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,Z7417,Z3357,Z3357⟩⟩,⟨⟨Z1112,(R Z4894 u72 72),Z1112,Z1112⟩,⟨(R u38 Z1953 38),Z5641,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u49 Z2682 49),Z6937,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3675,Z7628,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,Z7755,(R u65 Z29 65)⟩,⟨Z1140,(R (R Z4922 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2028,Z5779,Z2028,Z2028⟩,⟨Z2764,(R (R Z7000 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),(R Z4044 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,(R (R Z5045 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u43 Z2223 43),Z6160,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2960,(R Z7183 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4296,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1536,(R Z5163 u78 78),Z1536,Z1536⟩,⟨(R u45 Z2339 45),Z6572,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7343 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R Z4775 u72 72),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1781,Z5347,Z1781,Z1781⟩,⟨Z2574,Z6854,Z2574,Z2574⟩,⟨Z3458,(R (R Z7467 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7787,(R u65 Z64 65)⟩,⟨(R u88 Z1242 88),(R (R Z4946 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2057,Z5856,Z2057,Z2057⟩,⟨(R u23 Z2807 23),(R (R Z7026 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4086 u12 12) u76 76),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u27 Z1382 27),(R Z5064 u78 78),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2241 107),(R Z6266 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2987,Z7248,Z2987,Z2987⟩⟩,⟨⟨(R Z694 u16 16),Z4576,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1572,(R Z5188 u78 78),Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),Z6676,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3203,(R Z7366 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z1009,(R Z4809 u72 72),Z1009,Z1009⟩,⟨Z1856,Z5408,Z1856,Z1856⟩,⟨Z2645,Z6892,Z2645,Z2645⟩,⟨Z3536,(R (R Z7530 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R (R Z7829 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1310,(R (R Z4981 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2092,Z6008,Z2092,Z2092⟩,⟨Z2841,Z7068,Z2841,Z2841⟩⟩,⟨⟨Z354,(R (R Z4114 u12 12) u76 76),Z354,Z354⟩,⟨Z1454,(R Z5087 u78 78),Z1454,Z1454⟩,⟨(R u45 Z2301 45),Z6332,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),(R (R Z7291 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z772,Z4716,Z772,Z772⟩,⟨Z1625,Z5218,Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3262 u128 128),(R Z7393 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1042,(R Z4869 u72 72),Z1042,Z1042⟩,⟨Z1882,Z5608,Z1882,Z1882⟩,⟨Z2669,(R Z6923 u16 16),Z2669,Z2669⟩,⟨Z3619,(R (R Z7566 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3883,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1326,(R (R Z5020 u12 12) u76 76),Z1326,Z1326⟩,⟨Z2180,Z6074,Z2180,Z2180⟩,⟨(R u88 Z2882 88),(R (R Z7151 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z455,(R Z4172 u78 78),Z455,Z455⟩,⟨(R u93 Z1507 93),(R Z5124 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2323 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,(R Z7310 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1668 88),Z5295,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2527 49),Z6788,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,Z7435,Z3373,Z3373⟩⟩,⟨⟨(R u88 Z1122 88),(R Z4902 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u38 Z1962 38),Z5647,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2712 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3683,Z7688,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7765 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u23 Z1161 23),(R (R Z4930 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2043,Z5786,Z2043,Z2043⟩,⟨Z2778,Z7004,Z2778,Z2778⟩⟩,⟨⟨(R u38 Z251 38),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1353,(R (R Z5049 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u107 Z2227 107),Z6190,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2971,Z7191,Z2971,Z2971⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4356,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1541 u29 29),(R Z5175 u78 78),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6594,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7349 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z986 u91 91),(R Z4782 u72 72),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u107 Z1815 107),Z5351,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z6864,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3464,Z7480,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R (R Z7793 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u88 (R (R Z1251 u72 72) u87 87) 88),(R (R Z4950 u12 12) u76 76),(R u88 (R (R Z1251 u72 72) u87 87) 88),(R u88 (R (R Z1251 u72 72) u87 87) 88)⟩,⟨(R u38 Z2061 38),Z5865,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2818,(R (R Z7033 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4098 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1413,(R Z5069 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2245 43),(R Z6284 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2991,Z7255,Z2991,Z2991⟩⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨(R u23 Z1580 23),(R Z5192 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2482 u128 128),Z6692,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3208 u128 128),(R Z7373 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u88 Z1020 88),(R Z4828 u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1864,Z5414,Z1864,Z1864⟩,⟨Z2650,(R Z6901 u16 16),Z2650,Z2650⟩,⟨Z3570,Z7536,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R (R Z7836 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1314,(R (R Z4986 u12 12) u76 76),Z1314,Z1314⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z6026 u64 64) u128 128),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2861 u64 64),Z7082,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4120 u12 12) u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1462 u76 76) u91 91),(R Z5096 u78 78),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 Z2310 45),Z6352,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),(R Z7296 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z776,(R (R (R (R Z4733 u12 12) u72 72) u76 76) u78 78),Z776,Z776⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5241,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3324,Z7403,Z3324,Z3324⟩⟩,⟨⟨(R Z1091 u87 87),(R Z4874 u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,Z5615,Z1887,Z1887⟩,⟨Z2673,(R Z6927 u16 16),Z2673,Z2673⟩,⟨Z3637,Z7597,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1334,(R (R Z5026 u12 12) u76 76),Z1334,Z1334⟩,⟨Z2201,Z6086,Z2201,Z2201⟩,⟨(R u113 Z2924 113),Z7161,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4188 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1514 93),(R Z5150 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2327 109),Z6518,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3100 u128 128),(R Z7317 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z907,(R (R Z4753 u72 72) u78 78),Z907,Z907⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5300,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),Z6797,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3393,Z7447,Z3393,Z3393⟩⟩,⟨⟨Z1126,(R (R (R Z4906 u12 12) u76 76) u78 78),Z1126,Z1126⟩,⟨(R u38 Z1967 38),Z5652,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u113 Z2719 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3707,(R (R Z7729 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35043 ok35043)
