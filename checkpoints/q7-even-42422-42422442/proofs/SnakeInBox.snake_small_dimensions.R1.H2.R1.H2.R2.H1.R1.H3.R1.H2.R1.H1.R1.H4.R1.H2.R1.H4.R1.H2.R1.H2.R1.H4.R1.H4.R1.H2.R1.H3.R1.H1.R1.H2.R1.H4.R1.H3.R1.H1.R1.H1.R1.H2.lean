import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s12706 : Store4 := (node (node (node (node (node (lf 90117) (lf 125908377247941) (lf 16712114405) (lf 123158187999296)) (node (lf 1220741) (lf 1728707) (lf 3227907) (lf 1117002670294368328)) (node (lf 2751782921) (lf 1843421) (lf 3506553) (lf 6567806592340562624548)) (node (lf 93696104730989123407757334) (lf 1117020816129425608) (lf 109961766567966) (lf 93696104730989123407757334))) (node (node (lf 4630814725) (lf 8560262138234951729288) (lf 2039929) (lf 136353267253326)) (node (lf 1302683) (lf 581655) (lf 3227955) (lf 17181597856)) (node (lf 130303739076749) (lf 141302345441441) (lf 13087719478) (lf 8560172046994641551398)) (node (lf 33539064487979) (lf 68726792429645) (lf 16107044904) (lf 33539064487979))) (node (node (lf 4899282953) (lf 130306960662733) (lf 2056427) (lf 927828389891735582)) (node (lf 10551960982613777399822) (lf 8120967257) (lf 3457357) (lf 1153049057083326472)) (node (lf 7583834159) (lf 1990891) (lf 100066497314856) (lf 7583834159)) (node (lf 34638576148527) (lf 9298240007367613317292) (lf 12482723886) (lf 34638576148527))) (node (node (lf 5301854223) (lf 1071970524325265550) (lf 137455464202430) (lf 837769590141796392)) (node (lf 1400995) (lf 2056413) (lf 3440987) (lf 97867272781874)) (node (lf 12416606373) (lf 16040927463) (lf 954870335600754742) (lf 12416606373)) (node (lf 106115691389089) (lf 1153054011731837136) (lf 123157516910646) (lf 106115691389089)))) (node (node (node (lf 1138821) (lf 8412670170696942895236) (lf 16980549845) (lf 116561655005256)) (node (lf 2080563219) (lf 102762089264516544363790356) (lf 3359007) (lf 1116994970222805038)) (node (lf 57727112224777) (lf 16980353229) (lf 3375485) (lf 8560145024297365651492)) (node (lf 9076653869361651826838) (lf 7449960491) (lf 123155906297886) (lf 9076653869361651826838))) (node (node (lf 13221601413) (lf 13893214411) (lf 13872496543862660726840) (lf 136353669906516)) (node (lf 12550660251) (lf 2023641) (lf 3359035) (lf 765699906710355976)) (node (lf 1062944631225090188) (lf 1153045214430625952) (lf 13423108168) (lf 8560145027595900534826)) (node (lf 94905178124557991190806554) (lf 139104396091621) (lf 12215222326) (lf 94905178124557991190806554))) (node (node (lf 2885804043) (lf 8707854109071898132620) (lf 14020088513050675347548) (lf 1008893184392413214)) (node (lf 855771900802187406) (lf 16711885013) (lf 3440975) (lf 140748226936846)) (node (lf 925761) (lf 7047258181) (lf 109964249595944) (lf 925761)) (node (lf 106115691405495) (lf 132507192058063) (lf 13825065006) (lf 106115691405495))) (node (node (lf 113810124955783) (lf 132506252353743) (lf 17249050817) (lf 1008908577555300392)) (node (lf 1315106069256880132) (lf 1663131) (lf 3490145) (lf 114361961283646)) (node (lf 16443138213) (lf 15503777959) (lf 1116999922186387510) (lf 16443138213)) (node (lf 1153027620231119008) (lf 16443662515) (lf 105565599039546) (lf 1153027620231119008)))) (node (node (node (lf 1335431) (lf 15503843527) (lf 8121147447) (lf 116561923440716)) (node (lf 12282159251) (lf 9003002017000365523092) (lf 3490079) (lf 9150539923744552026166)) (node (lf 10994736881380117200906) (lf 778319) (lf 3506557) (lf 765703200144965670)) (node (lf 66524816023593) (lf 16846282987) (lf 1409064) (lf 66524816023593))) (node (node (lf 4764852231) (lf 12249124504285601153092) (lf 9445854497302006923448) (lf 138553498501216)) (node (lf 87971266199692) (lf 1630359) (lf 3375425) (lf 140748226887688)) (node (lf 34637770743847) (lf 942187) (lf 15033720928) (lf 1044939574134423612)) (node (lf 1126004372998013082) (lf 139104396091565) (lf 13691617356) (lf 1126004372998013082))) (node (node (lf 1155085) (lf 12322920488879339946054) (lf 1153060609606975708) (lf 8855274911780210950174)) (node (lf 15101075617) (lf 761931) (lf 3391829) (lf 855774099891798052)) (node (lf 12550856883) (lf 16443580645) (lf 138549404860456) (lf 12550856883)) (node (lf 12953575607) (lf 1080995317913796814) (lf 16643981358) (lf 12953575607))) (node (node (lf 122893) (lf 1008921229322191048) (lf 17248952513) (lf 1135019264605519912)) (node (lf 127005875298439) (lf 6510321741) (lf 3285391) (lf 1098982773421408318)) (node (lf 16443187349) (lf 66528037642281) (lf 1080980471888609364) (lf 16443187349)) (node (lf 614467) (lf 2007157) (lf 116560715481146) (lf 614467)))) (node (node (node (lf 1597579) (lf 12101532535098123534404) (lf 16577880247) (lf 138552156323916)) (node (lf 1269787) (lf 680007) (lf 3260709) (lf 9298239979323086733370)) (node (lf 1053944578930204834) (lf 1585320401457348696) (lf 1597480) (lf 8560090982201348735014)) (node (lf 16711688377) (lf 15772246187) (lf 13422362664) (lf 16711688377))) (node (node (lf 11208351879) (lf 12249124504285601103884) (lf 2072827) (lf 86864505929758)) (node (lf 120957017686156) (lf 6510288981) (lf 3424585) (lf 8560036922513145774088)) (node (lf 4362461225) (lf 1990885) (lf 16107044931) (lf 1153049061109858372)) (node (lf 173731159212093) (lf 139104127393965) (lf 16107536496) (lf 173731159212093))) (node (node (lf 112711552835717) (lf 100949364644899552838074382) (lf 140754267586798) (lf 100059182383144)) (node (lf 352291) (lf 614427) (lf 3424599) (lf 140748629737510)) (node (lf 16308986035) (lf 15906676901) (lf 102265520603182) (lf 16308986035)) (node (lf 12819292319) (lf 132507192107241) (lf 109963377180726) (lf 12819292319))) (node (node (lf 7748434236364146507923) (lf 1080987069898653896) (lf 141304224686273) (lf 1135043453861691432)) (node (lf 1035927981061849222) (lf 8389369933) (lf 3375481) (lf 6272640672762163413028)) (node (lf 1499191) (lf 136904835899593) (lf 11544018974) (lf 1499191)) (node (lf 46734412161093) (lf 139104664576213) (lf 138550948364346) (lf 46734412161093))))) (node (node (node (node (lf 155653) (lf 8412670172896167502018) (lf 16712114389) (lf 131954281152576)) (node (lf 14295408773) (lf 1990867) (lf 3252619) (lf 927853684967718988)) (node (lf 7046766631) (lf 14832804045) (lf 3539321) (lf 765702100633337892)) (node (lf 7010591510958326464662) (lf 1117024664621465800) (lf 112160789856286) (lf 7010591510958326464662))) (node (node (lf 9463472261) (lf 5302231115) (lf 13872496543863466164312) (lf 138552290541646)) (node (lf 1269907) (lf 974871) (lf 3359031) (lf 140750239719486)) (node (lf 95119165653132) (lf 1153045214430691536) (lf 12483584058) (lf 1153049059096592422)) (node (lf 34638576115755) (lf 139104396091627) (lf 16643981352) (lf 34638576115755))) (node (node (lf 9195012228) (lf 130306960629901) (lf 2056379) (lf 954849988058611742)) (node (lf 10551960982613777367054) (lf 8120901705) (lf 3490125) (lf 1153055654153191432)) (node (lf 925743) (lf 1925315) (lf 107214597963816) (lf 925743)) (node (lf 34638576148511) (lf 1957999) (lf 12885426222) (lf 34638576148511))) (node (node (lf 5301985295) (lf 123709085573325) (lf 17249050873) (lf 1116992771199516712)) (node (lf 1466531) (lf 1810587) (lf 3375457) (lf 855781796473192498)) (node (lf 12416606357) (lf 15638257831) (lf 1008913531129298998) (lf 12416606357)) (node (lf 141300197695649) (lf 1153054011731804368) (lf 131953610063926) (lf 141300197695649)))) (node (node (node (lf 1335429) (lf 8412670172895966150788) (lf 16443547861) (lf 123158724870216)) (node (lf 2080563207) (lf 102762974726248130400632852) (lf 3408159) (lf 954876376337989678)) (node (lf 7046766601) (lf 1810637) (lf 3391869) (lf 1153025969217847332)) (node (lf 1515577) (lf 16040960235) (lf 131951999451166) (lf 1515577))) (node (node (lf 11074183301) (lf 8634004080183119200394) (lf 13872496542763149099064) (lf 138552693194836)) (node (lf 12550627475) (lf 1777815) (lf 3178813) (lf 801728703729385480)) (node (lf 129753983254668) (lf 1153045214162190496) (lf 13423370312) (lf 1153025969620500522)) (node (lf 855786745484361882) (lf 132507057823949) (lf 12483657786) (lf 855786745484361882))) (node (node (lf 11476770955) (lf 8707854107422429315212) (lf 14020088513050675216444) (lf 7527109338470707314718)) (node (lf 855771350710796430) (lf 15101272265) (lf 3457359) (lf 1153012773601722382)) (node (lf 1466419) (lf 7047258149) (lf 131954482479144) (lf 1466419)) (node (lf 106115691405471) (lf 16175194319) (lf 14227767342) (lf 106115691405471))) (node (node (lf 86871016292486) (lf 123709085556937) (lf 17249018081) (lf 1116994970222805032)) (node (lf 11611185285) (lf 2056347) (lf 3514795) (lf 1044939577892864062)) (node (lf 16443138197) (lf 1908841) (lf 1080973874818842696) (lf 16443138197)) (node (lf 140750441922720) (lf 16577880243) (lf 109963645616186) (lf 140750441922720)))) (node (node (node (lf 1597575) (lf 1646665) (lf 2040055) (lf 123158993305676)) (node (lf 10671546503) (lf 729159) (lf 3522847) (lf 9150503897146556252218)) (node (lf 102815948431499) (lf 778271) (lf 3383707) (lf 7010528451209908797478)) (node (lf 12953526455) (lf 16040943819) (lf 376872) (lf 12953526455))) (node (node (lf 9597689991) (lf 12249052438445024641036) (lf 9445854496202495295672) (lf 136355548954736)) (node (lf 120957017735316) (lf 2023575) (lf 3440961) (lf 6125057697579801018376)) (node (lf 25841409253391) (lf 106994141370981130044981282) (lf 15033983072) (lf 140750239547452)) (node (lf 68723839311931) (lf 132507057627309) (lf 13825835086) (lf 68723839311931))) (node (node (lf 11610988683) (lf 12322848423038629232654) (lf 1153060609606910172) (lf 9297996769550045495326)) (node (lf 123158188531870) (lf 761883) (lf 3473749) (lf 140748495519780)) (node (lf 12282388627) (lf 15638241477) (lf 138551552344104) (lf 12282388627)) (node (lf 12953575583) (lf 1974385) (lf 16912449582) (lf 12953575583))) (node (node (lf 122889) (lf 1080978823360118984) (lf 17248821441) (lf 1080987063388209192)) (node (lf 100066766635142) (lf 8389402717) (lf 3441009) (lf 140750240350270)) (node (lf 101167016476820) (lf 66527500509225) (lf 1117024662070427760) (lf 101167016476820)) (node (lf 1614019) (lf 68727597867123) (lf 123157785346106) (lf 1614019)))) (node (node (node (lf 1597587) (lf 12101460469257547055112) (lf 2023655) (lf 116562057658446)) (node (lf 2080595987) (lf 974931) (lf 3162407) (lf 9298276022413756923988)) (node (lf 1053936882281627786) (lf 193520556818524) (lf 1335342) (lf 1044926379994873894)) (node (lf 1531963) (lf 1941613) (lf 13690830888) (lf 1531963))) (node (node (lf 11208417415) (lf 112713566560397) (lf 16980599019) (lf 819741997224230942)) (node (lf 1302559) (lf 5973385289) (lf 3457353) (lf 1153012773199069192)) (node (lf 385065) (lf 1876163) (lf 16107724912) (lf 1153055658179723332)) (node (lf 1564735) (lf 9298240007368016167116) (lf 16644407416) (lf 1564735))) (node (node (lf 13758734477) (lf 131405666967695) (lf 140754267586750) (lf 102258474074152)) (node (lf 417827) (lf 1007643) (lf 3473751) (lf 801734202898137130)) (node (lf 102816619585683) (lf 16443547845) (lf 837769597188259894) (lf 102816619585683)) (node (lf 864796144299327646) (lf 132507192107217) (lf 112162400469046) (lf 864796144299327646))) (node (node (lf 1220629) (lf 696403) (lf 141304224555201) (lf 1080963977670688822)) (node (lf 2751782949) (lf 15101305045) (lf 3408249) (lf 6567788577942053109796)) (node (lf 34638441930791) (lf 9150666052579048063176) (lf 10603577374) (lf 34638441930791)) (node (lf 42336097181701) (lf 16980549875) (lf 109964048269376) (lf 42336097181701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822338331541218279556) (lf 139104664461525) (lf 138551351017536)) (node (lf 1745045) (lf 1728659) (lf 3260675) (lf 837769590141796398)) (node (lf 2751766537) (lf 16980353237) (lf 3187075) (lf 801730897652367396)) (node (lf 9076653869361651925158) (lf 1117024664621449416) (lf 113260301500446) (lf 9076653869361651925158))) (node (node (lf 10000375941) (lf 7181279307) (lf 13872496543863466164280) (lf 123159530176596)) (node (lf 1269899) (lf 103367511432038938879508502) (lf 3424567) (lf 7231763262812585050120)) (node (lf 129753983303844) (lf 1013430876934635680) (lf 12886237248) (lf 1153019372550635562)) (node (lf 94905178124558541550665754) (lf 139104127639725) (lf 16912449576) (lf 94905178124558541550665754))) (node (node (lf 13422895238) (lf 8117504253868195217548) (lf 2072701) (lf 94568603566110)) (node (lf 86441664369572064459407374) (lf 15101272277) (lf 3359055) (lf 855771899526365196)) (node (lf 532521) (lf 1990851) (lf 102265520603176) (lf 532521)) (node (lf 34638576082975) (lf 16175194347) (lf 13422362670) (lf 34638576082975))) (node (node (lf 43433863667727) (lf 132505178595533) (lf 17249050865) (lf 1135007169977434152)) (node (lf 1315106069458231330) (lf 2056403) (lf 3408225) (lf 104464342564924)) (node (lf 16443187379) (lf 16040911015) (lf 1080963977066709046) (lf 16443187379)) (node (lf 106115624272032) (lf 1153054011597586640) (lf 136351656640566) (lf 106115624272032)))) (node (node (node (lf 1597573) (lf 5302198343) (lf 9298276040563618513108) (lf 131954818023496)) (node (lf 3691241495) (lf 8117540287063797563540) (lf 3440927) (lf 1117009263874179118)) (node (lf 1400875) (lf 2072797) (lf 3416479) (lf 1153049058962374692)) (node (lf 66524816023607) (lf 16846266603) (lf 136350046027806) (lf 66524816023607))) (node (node (lf 13221798021) (lf 1679437) (lf 9445854497302812360888) (lf 131956428636256)) (node (lf 12550627467) (lf 2023635) (lf 3244349) (lf 87970057519112)) (node (lf 3154468879) (lf 876645) (lf 14228414548) (lf 140749434224690)) (node (lf 1126004372998078634) (lf 132507057823917) (lf 12886310976) (lf 1126004372998078634))) (node (node (lf 11476787339) (lf 8707854109071898083468) (lf 14020088513050138345532) (lf 7822257243650597011486)) (node (lf 12953329823) (lf 16711950553) (lf 3539279) (lf 1153025967741452302)) (node (lf 11289920813158002606098) (lf 6778560549) (lf 136350381572136) (lf 11289920813158002606098)) (node (lf 12953575611) (lf 16040943823) (lf 15033172014) (lf 12953575611))) (node (node (lf 113260302033034) (lf 132506252353741) (lf 17249018049) (lf 1135009369000722472)) (node (lf 30239724216359) (lf 1126020867216195738) (lf 3228003) (lf 1062953976402378814)) (node (lf 12416491669) (lf 66527500755017) (lf 927853686511222860) (lf 12416491669)) (node (lf 140750441873568) (lf 16846315699) (lf 112162668904506) (lf 140750441873568)))) (node (node (node (lf 1204363) (lf 57729259987013) (lf 16712130743) (lf 131955086458956)) (node (lf 12282224791) (lf 974937) (lf 3178789) (lf 8855392020763685584954)) (node (lf 129205167038635) (lf 1843297) (lf 10940039198) (lf 7231889380094826070054)) (node (lf 16711622839) (lf 16040943787) (lf 12214255656) (lf 16711622839))) (node (node (lf 10134560903) (lf 12249124496039062568972) (lf 2056315) (lf 138554572243056)) (node (lf 120957017735308) (lf 1108004269683425430) (lf 3547567) (lf 8560027915313891016712)) (node (lf 61026049810471) (lf 1892581) (lf 16107044899) (lf 8560172060188781084734)) (node (lf 173727132655674) (lf 139104127590573) (lf 14228488276) (lf 173727132655674))) (node (node (lf 13758472331) (lf 12322920488879339945998) (lf 1153060609204256988) (lf 9150539910550412492830)) (node (lf 303139) (lf 680011) (lf 3490133) (lf 855775199403425830)) (node (lf 16308953267) (lf 16443613413) (lf 107214867365946) (lf 16308953267)) (node (lf 12819325111) (lf 7584194665) (lf 102266795671606) (lf 12819325111))) (node (node (lf 106505) (lf 1080987069898670284) (lf 141304224751841) (lf 1117024657037197352)) (node (lf 126456052375714) (lf 6241820749) (lf 3482023) (lf 140753327358060)) (node (lf 134152365310100) (lf 108807456308923179341512744) (lf 1135039060579942512) (lf 134152365310100)) (node (lf 1663171) (lf 68727597867093) (lf 131953878499386) (lf 1663171)))) (node (node (node (lf 7158066364012550996100) (lf 12101532535098123534344) (lf 2023607) (lf 123159127523406)) (node (lf 2080595979) (lf 679959) (lf 3162411) (lf 140747018493966)) (node (lf 1053944578863022218) (lf 193520556818520) (lf 1597486) (lf 140748628918310)) (node (lf 34638710399027) (lf 68726792478797) (lf 14227767336) (lf 34638710399027))) (node (node (lf 13356032135) (lf 130305886871693) (lf 16980598971) (lf 900806791724859422)) (node (lf 10551960965571011592206) (lf 8120901717) (lf 3490121) (lf 8560090965708674318344)) (node (lf 7583686697) (lf 1990887) (lf 16913031292) (lf 1153051262549065832)) (node (lf 35738356244511) (lf 9298240007368016167084) (lf 16912842876) (lf 35738356244511))) (node (node (lf 918828891447050372) (lf 1071971074416656582) (lf 140754267521214) (lf 136347495284776)) (node (lf 1351843) (lf 104576584825608356753915930) (lf 3359067) (lf 93469226270762)) (node (lf 133603213631667) (lf 15369543845) (lf 878304194132918326) (lf 133603213631667)) (node (lf 1581121) (lf 132507192074449) (lf 113261912113206) (lf 1581121))) (node (node (lf 151734014066692) (lf 942163) (lf 141303956119745) (lf 918844286689706056)) (node (lf 22542605918217) (lf 15101305037) (lf 3424633) (lf 8560036937906308562980)) (node (lf 34638307680295) (lf 1117024664621465828) (lf 100066161770526) (lf 34638307680295)) (node (lf 97926681079912863791333380) (lf 16443662549) (lf 113262583201856) (lf 97926681079912863791333380))))) (node (node (node (node (lf 1106053) (lf 8412634141899923931268) (lf 16980549861) (lf 113263120072776)) (node (lf 1237015) (lf 102762974726248130400632900) (lf 3277077) (lf 1008908577555300398)) (node (lf 7046766629) (lf 1810645) (lf 3219847) (lf 7010564478907416199204)) (node (lf 9076653869361651925142) (lf 7315742795) (lf 116558836432926) (lf 9076653869361651925142))) (node (node (lf 11074117765) (lf 5167996939) (lf 13872496543863466033208) (lf 131955623329876)) (node (lf 1532059) (lf 1777863) (lf 3506487) (lf 1152999579059339272)) (node (lf 129753983303820) (lf 1153045214430691488) (lf 13087801408) (lf 1044928579018129450)) (node (lf 94905178124558541550600218) (lf 130307900154029) (lf 1409070) (lf 94905178124558541550600218))) (node (node (lf 13422895236) (lf 8707800064226900869260) (lf 68727329366077) (lf 900814494077878302)) (node (lf 855771900802187414) (lf 14564368585) (lf 3408207) (lf 855771899660582926)) (node (lf 925737) (lf 8929278100447367282850) (lf 107214866432040) (lf 925737)) (node (lf 34638307647519) (lf 16175194343) (lf 13690830894) (lf 34638307647519))) (node (node (lf 113810124955787) (lf 132505178595529) (lf 17249050849) (lf 954865381221548072)) (node (lf 10773348921001831055364) (lf 2056395) (lf 3440993) (lf 882809991307231294)) (node (lf 12013838485) (lf 16577781927) (lf 1080971125167358006) (lf 12013838485)) (node (lf 140750441922744) (lf 7852679219) (lf 138550679928886) (lf 140750441922744)))) (node (node (node (lf 1138823) (lf 13893181639) (lf 2023543) (lf 138551887888456)) (node (lf 10671546515) (lf 9003002018649834406036) (lf 3473695) (lf 9150422830154240180278)) (node (lf 10994736874783047434250) (lf 794719) (lf 3441021) (lf 1153055656032239652)) (node (lf 66524279136297) (lf 15906726059) (lf 138549069316126) (lf 66524279136297))) (node (node (lf 2617368583) (lf 59928551710789) (lf 9445854497302812229816) (lf 136354475212896)) (node (lf 10805797005) (lf 2023623) (lf 3277117) (lf 855771899257929736)) (node (lf 3154436111) (lf 876647) (lf 14228676692) (lf 1153025970157371442)) (node (lf 1126004372998078618) (lf 139104396091597) (lf 13423181896) (lf 1126004372998078618))) (node (node (lf 13624500363) (lf 61028197556239) (lf 1153060609606975724) (lf 8264979101420431556638)) (node (lf 123708011454623) (lf 16711885001) (lf 3375445) (lf 855771900063236116)) (node (lf 11289920815357025861650) (lf 15906709733) (lf 136352529055784) (lf 11289920815357025861650)) (node (lf 106115691372703) (lf 16040911055) (lf 16107044910) (lf 106115691372703))) (node (node (lf 113260302033030) (lf 132506252353737) (lf 17248952545) (lf 1080973869248479272)) (node (lf 88859811084653856798556166) (lf 6510321749) (lf 3211625) (lf 1071961175657136190)) (node (lf 16443187365) (lf 66528037642313) (lf 1080976073842098252) (lf 16443187365)) (node (lf 565315) (lf 9224480056519836713138) (lf 113262180548666) (lf 565315)))) (node (node (node (lf 1335435) (lf 57729259970569) (lf 2023667) (lf 136353133035596)) (node (lf 12282159239) (lf 729111) (lf 3227941) (lf 8855446063959214129210)) (node (lf 837764100167843978) (lf 1585320401457348696) (lf 13087522846) (lf 8560054953404329705510)) (node (lf 136902151184567) (lf 16846250155) (lf 12885426216) (lf 136902151184567))) (node (node (lf 11208302727) (lf 12249124504285601153036) (lf 8389615675) (lf 138555109113976)) (node (lf 120956615032972) (lf 1777753) (lf 3195205) (lf 6567788562548890320904)) (node (lf 61026049810447) (lf 1925349) (lf 16107462768) (lf 140751448555582)) (node (lf 1423205656265465914) (lf 130307497500845) (lf 15033794656) (lf 1423205656265465914))) (node (node (lf 11610988677) (lf 12322920488879339913230) (lf 16577847487) (lf 8855446048566051340318)) (node (lf 319523) (lf 1007691) (lf 3359063) (lf 1098969579281874982)) (node (lf 12550824083) (lf 15906676933) (lf 112161730093132) (lf 12550824083)) (node (lf 12819325087) (lf 1657386792662171752) (lf 105565330604086) (lf 12819325087))) (node (node (lf 3422724115) (lf 1080987069898670280) (lf 141304224686305) (lf 1135039055815114792)) (node (lf 126455045701766) (lf 8389369941) (lf 3252619) (lf 140753864228980)) (node (lf 134152767963284) (lf 136904835915977) (lf 10603528222) (lf 134152767963284)) (node (lf 1613893) (lf 16712114419) (lf 136351925076026) (lf 1613893)))) (node (node (node (lf 4630683653) (lf 12101532535098123517960) (lf 16577781943) (lf 131955220676686)) (node (lf 3959676955) (lf 974919) (lf 3244331) (lf 116011228725310)) (node (lf 130303739125925) (lf 123709622460577) (lf 12215148598) (lf 8560145025396877279270)) (node (lf 34638710399019) (lf 68727060930637) (lf 15033172008) (lf 34638710399019))) (node (node (lf 7305658333200028598407) (lf 130306155323589) (lf 2056435) (lf 918821190502776862)) (node (lf 10551960982613777399830) (lf 6510288969) (lf 3391821) (lf 1153025967338799112)) (node (lf 532527) (lf 1892547) (lf 10939121704) (lf 1153055660595642472)) (node (lf 35738356211743) (lf 9298240007368015970476) (lf 12214255662) (lf 35738356211743))) (node (node (lf 3154370575) (lf 936862535504150670) (lf 140753999085758) (lf 138546786975784)) (node (lf 1368227) (lf 1810635) (lf 3391835) (lf 855777398426681386)) (node (lf 8929061901273685835922) (lf 7047274567) (lf 918841538581725238) (lf 8929061901273685835922)) (node (lf 1441187619047702584) (lf 1153054011731837160) (lf 116560447045686) (lf 1441187619047702584))) (node (node (lf 1220755) (lf 1745107) (lf 141303419248833) (lf 927851485944463432)) (node (lf 57727112241189) (lf 16980386013) (lf 3449251) (lf 1153012775078117412)) (node (lf 93696104703966975552176150) (lf 1080992019110461640) (lf 102265185058846) (lf 93696104703966975552176150)) (node (lf 117111747322053) (lf 16980582645) (lf 116561118134336) (lf 117111747322053))))))
set_option maxRecDepth 524288 in
private def p12706 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e1c14542d78376117a137c26f06020b2c1924237846e0b5c224451382e202ca286c39b07bd100e030840288ab075c20cc44308b50e16265848e85070a8c213415588320554141421d858a1152048c2a5070a087203cc09100f10cde02683368a0f0b1c22a44ff841a094a27ec06f09c60c6227bc2ef07ea13d63a2874f050d130626084d285130a2426884e50631054e047801c80f3054c03c420786b6081a278c2d904a5138617783f506321d3c145439187220f420bbc29105be05da10cc21908450a7e26e84e109e207dc1f8829084330a7c10c44f186de10aa275c06f09c60c3a270c4b909ba0dbc10c829f0851137e21c845887f30fe422c425184460942201c311080506b607081ac863b0aec3ce426784ce1dba073c34d01cd04ce06b81328203040435a40c186260302187c30f0639053606d814c829f036c0a7410f81b2043a088c0d9022107f60f781fc81cb035407242538622094a145c27b05150a1e13d828686370c3c18d40c58626031205ec3130179030e18980c284b30c4412c42578622095a128c31104a109561888254897b13ac25e448189ee120225bc507096d130627a84c0890b13fc24244dd89fe13f226cc50d09b112fe28684be89b7144c26d44a98a2612a2243c4f1090d0b7627082dc89b7137416e44d989be0b72152c4db0549121626c82a4800b121400244818902001218bc30f062d0fbe04680bf862602fa1cbc3130e8d04de06c8136850b03841cb420383e6080a104c1f304110a0e14183ee80f30a1403c40f981be03e208bc0e1022d03de06f80f681eb037c07a40f381be03ca148c27f05210a3613f828c845707d4115420583e60812103c1f3040d0476070811c8233038408c411b81c2046a0afc0e302bd09ae165826a818f0334063478b88721e42258c1d10f15118e18082c988de12c2147c2c9060e09fc042828e880702f416c8252851f100c14743ff861a0ffc21c846308a114061a8840d067a0df2202c41b0a010fe620283f9078d1e9615a840708a513b61fd83c688ab0c1c13f808509d9101e1d18782856b0ea42038454841f083c15a426b85fa09ac192432b84de0caa261c4eb0985135626a851086330c3c18c47a3831e1044213475586e610a2262c755098912e627f84b888ef0bfc23b44a189ee12823d0c4e90851076e20e81da8f3f063c20884288f3b0dcc02081f9043d0a2613d82888f370e2c3c1479983f21ce2217c413085d1e5e24684a503010cde07083368e830c4c0e387408edf083c3b744d589d613523cac513098911de23b84b083ff09fc0ff479386e60b0c020820d04391e46231878f8826116a3c6c0ed03010da618983688f0f1e1c21340cb8152032a0c2c22905d9054622180a702a1060e0c182b303091dde3bb84228f1710743c0c4690f011e2613d83f5051513b6204828e83bf06cc0ef41d983aa13b204ac09503b21d0a3c3c4d109f5120e13f84828ed70c043b5847305560c9a251c51309451e1618784fd09fe139c18e44d78a26135c1524783882e106c1a34489819a1dac0e982b308b5011e0df8489008d0f0613f83c0896309bc1658322891312240d984b0899713d426547818872116a3bfc409060a11423bec47b0ef11d260eb87488ef7119c3bcc2ff064d07260e481e4818f02840634777853e087218bc2bf062d12d60e58748892712d424944a589fe12923bac3010ec51dce186843d08a10da61b480be8ee308a43b7c3cb04b91db6066876b83a61d0a0e7c1cf09111da6220843f068d1d9e22181d708c11d9613f8303051d1d8e13f828e808f02343ac404585e60c3c271831a800f0114003804686ff0d841a7837e8ec30b7412984df0a1a131a225c4370366112a3afc30d08a505460a881ae8ebb11641e3c3c5078e0d1a0e7c51309c5031e0e78095018d11f6166847c875f0c241d784528eb7010c110447d81a211f2258c5130962077a285c50d0a151d6618981bd013e02fa23ec30108fa0c9a3abc443082611b40e6845a88eb0b3423a450186c21162248c4eb092111d617f8475064d13a627484eb0a010da60ef84890a2612c2073c02101cd07fe18181ff05190d9e1b48367056913b6221841d08b5125e1a7837c871313b424b4137871204dc024810e863f0a9c154831e895f12640db843389e212ba099c0490266043a121c30d08a103a606a80e8847b08f412182ec847708ec17641b5892e13dc25681b486ff0f641bf442d885a0aa421940ab815a02ac00e47558a2613e2282c359077913b627b84ac893b128427b849e889f113c1708454841707cc105449b86c20df220fc505093503c61a3801d01e20d1c00e841f012e062216fc1f3005a0d74103424d8a0a1272123c24d05be091a25dc751016d120e16383c1860e0a3a1dfc4f7092d0cce24184ed06650cde1ca811a81df0efc19b83c0805f0364017813301dd01be289848880db01b4007806e8643013c176431f86420c7c22c82e704b90e1627a84ba87070e1419a83828ea7052409f85ce8d6b040c07d86b48727017c3a9439187260e4417647538af6018c2c247518146029400e474f89ca134628684d08467088c119474d888611721cbc395023906b608b811b014e0e5c1cc82ec835706b417581aa8e970e941da83468e9302a40634747837e1d023a2c30f05720bbc18c47438142031a3a0c08d017d) (ReplayFast.packedGroup 6 0x33e067876a84bf11c40f3425d8836105c3b483c708b908860378313086e1d6404f829d09b508460f983070417021414641af814e07340d7410386760d1420681f30ae615bc2b585750f0e15c2035c06b04c1040608181010dfa041435c400d801a04920dcc7bd017d008601083bb071a11620a7c2fb0519052e16084e082630f9c0a7411180a60072074c36501e900e601c80f2806f00dc1b180f6807b00f401c825e8097018427580c080430e2c1dd401b8792084412e4013857e0c3a008c30b00b602da006c119023a012c095400188d210e4000875e8017057c0ba4001800210e4234800b0f361e0420d82af05521e2c008801b00261174244800c802711a41d88020801b07cc00681f50686006400980e900860f44035822104f2097a00dc43908d21dfa000c00b0f360d0c00c83b902360ee4005879b0f02006c20b84b100021f040af400180161e6c000846903561554392872d033e1cba008c0d10ef9002e07080dd0f02106c234843908ba1e2c00580e908a60c1409280208017000407080e30356037406f801100161c0438287070df604c408885588023038407181ab096215042a2801101c60004234872e8023070429f400b8016037c07180110086052a085c35706b6113a081c1070206042c359417d879609c41f2414b8296042407f86b682971c6407e86bc82231c1c0cf870081f30b043e640e987b2125a000c46908721dfc000802183ba1ed40f540038022004c3c140018f02106c20b840f055e0aa4234843908ba1e2c258844503ba0c34229845107160ed41dc83b108121fa410587ed092e0004070874b03d6079c0c58003004205f407481030026152c2a7836f0eb61522074c7090e621cd407d834d071100862b0855f05ea15a40688562800712c43c08417083611a421c830d08a603e43c583b1092e11443f683b50772102422e838b0fd2082c22281dd00061c7c390871b0dfa00841a687f30f85000e21c8469061a114422987810836105c25880f90fda11140ee86ff0006126421981b90e39000e1a5810701c900062588781082e106c2348439061a114c07c878b0762125c22887ed076a0ee4204845d07161fa4105844503ba000400187170e261c4437c87f50e29000e0a581ab08a6000c395817d065a067438180ff0a82150c3a54003829606ac3948727066100060a581ab09621e0420b841b08d210e4186845301f21e2c1d8849708a21fb41da83b9081211741c587e9041611140ee80030ab6000407487088003111408881a100021c2c19641118ab61cca001c0030e3a1bfc000c34b0001000e390871b00061bf2074c7310e6a000e1a68001834206dc00184ad09560efc12680e9000204422adc1a3066305f4196c55b0aba1d2a07cc0df01f2004c3a5400386620cb40d081b7095a0efc25080e90006053a3fac19d036e0d2c01087f3895a0efc07447ed82de079a2b4c5430ace1fb42b447278fe6068c0ce87268fe71cc40d087288fe3063c3f647ef80e213f405e470b8e1605f437f47ed85820dc43f5c7a106311fa6005800d0f051e9e1b287a68fcf0bec16283268fc703343f143f987f2114a034c2f10631019e0348067003905fe03986c8805700ac14840d781ae036c0bf448f85e60c6216ac48f099612341898061041a121416a82528fcb029c05a42e385c20b8c0d841ff858e07fa014c47103a607aa012c02500520a323f1c0a101690fe621c840707f10a9612984cb054902e63c1845e816302c417180b88fc3122c3a747df81520322158c2ab056208821f7c7bd07dd1f7604687b90ba51f6e06687d9861a1f623a1c08f0e851f6605080b28faf088c12a47af8762114a253c7af0919054e049815286230af4161860885fb0fd4253426d85fa09b2048c311041a0242195c2cb06551e1e0fc83f50e75129e3c3828689231244253425784ae03123eac0a701651f4e20883248fa30b0415e86248f9f0bd4145438981ca0e240dc47cd884e13a62748318846707e411947cb84d20ca2192c2bd07ea0bdc192426d84da0ca23e4c2cb064d1f1e05381ae8d9b01b40e3805f0d991f161fa84268f8706740db4505871e14123dac5ad01a21ed212bc38504ad13b627684588ebb101c3ae47c189fe0c34234843908a60d5405381cd0e9a06c43c0838b01c20ab43c187bf83ea0bb23dac5ad019a1ed43df81d1083a16e42bc847103b2117c2d583cb0b66169c0368061038a1b323dfc0cd0b6a16dc2bc87bb8b5202343a287bb09c51ef60e787448f7701bc3dc85a686c313f43a74197832e0d821e7c46d079d1056037874e86c31054236842f03a210c422d845f08020d843b447b9838e017c06147b78732013c08d47b58286169a3d9c1c501811e6e27f843908d20c3422983550f021e6c22e44ff88d210e4121442f88da10ba1e7c1d103cd01560048054835f110c0d740558616015425d42d980c20b6412a43cd86160bb21a3c3cf079a0d1a260c06109fd08ce17a823309820a1a3d8c43709b5140e24985028f5f137421347ad888611823b8c2650ee1086626e84b904311eae1e58458880f0ea420347a980520812144c2ef057207e4144424984120d5c12447a7807203e23cec3730f3d1e463a880b288070834201477780820dcc3bb476f882611623a7c1c3013e0fba3a3c25704aa0a8416cc2d901791ad62338450864b)) (q (ReplayFast.packedGroup 6 0xc9c15480b101660bac05281ed031605f420880070432064c116805d004e11641ee80e902010866188859d067a16620bec1dd01760f4c08880d108fe09bc18087e7016207b40c9805106221f2c1f685df0bb208cc2ee4177820216420a5c31306b50446043811100ca16240a5858f061a11e416082f10632138c3ca8392829701ec0a580850b0d0196088808702ee01940be821908e21f040e683ad07961b342e9421982ee0dcc032417d82fa021423881cd075a0b1c1e583f50d9a172a0bec07b058202140a582f106c101960bb8111010e05f43188479061a019421e8453076216da032c08d00f617cc0e1809f061a11e42988533043213fc27087d10c4a0fc430e85cd0f9e0194267806f018905f615183130be6027c21b80850c4a0e243f041778222021c0be8177085601ec0a580850bbd044e08981b082fb0c4c04385e108e2087c0e8841d096217cc22f845b0c62027c2e683c3079610d417c81c50c3a1a8c111806509b2122c26380c505420962088c1110b1205f4088808705160a8e23881cd05460eb216cc06f04e10ac61aa840c85470f2c36685cc85170a2c29985310c6211e4158428b811a0c4c208822d05f214cc29885f30386027c21b84710b9a017c062848b091a142c1c484dd094a1894183828b092e0fc420583fd08920f1c1cd83df06d60d8c0c7859e8517062c0c080ed0b3d08661868479043213fa144c43908a505f608885e102ef13dc043411182fa021c151828b05820bc418c84e30f2a0fe4208858109ce1374144822d02220fc41fa8587060e05da144c18b05110a2e16082f105b211c4046841105820a2c0e6874d09ea0b1c1fa83cb05520fc41e086090b96186c16a8270854705f404382a305820bc418c84e30f2a0f141fcc58f08f20c341c9c5150a2e0e4c24c43c588220fe4088c4e709ba109c0c584e30f2a11c41c98111078a10dc2bf43f987e20fd42418586878b139c26e84e50a16108c224836b0a190eb60e6874c87270f0c1e5857b0b0a0e4c3eb42a385460dcc145c2c105e20b1c1f8828b0632138c03787dc86c30d842f842a385460dce16082f105b30c64271806f05af09c43a785c08547023416082f1058e0fc41fa84830632138c0378795039a09c415142c7858201a427184e700de13743d182710b250a8e238874d07860f2c16c868a85131d542bb425f88e21eaa10fc47103b1086621c83f882fb021c0be84f70af905f6043828904be13dc15182c105e20c6427384b9060e08b4238842b0baa147c29085d90b5205f410c829103ee16541b98041043d086621b82c105e20c6427384dd09ca142c1f883fd08920f1c1cd83df06d60864211829b095505f620583ad05220d4c0be83de85470c1c13f822d014e11c40e684430e9a083c17683c5079608aa12fc4f704bd01e6051807884bf0a2424183fd08160b1c10882f105820c6427384dd09c601bc1f8853b08e2097c0c58427081e0a8c2ea851f013e0f1c16b80be84bf097c0dd85bf084a175229dc1cd0f8e059408841eb88e207340f5428989ee0a2229bc02700b913de0c984d583a2097a144c2890bbe103c215857d09aa11c42ea84f5839a1062270c3cb093310e43d284588513177c144842b88e2147c29085e705630c3427f8439056a0fec3ae8452851711e43b942898512175426a857c85130bc4160831909ce13741fa84270316044623881cd03cd021e0438603022218b4145828905610a2e14480cd01420a2c0594289885601ec144860c88570b0417880cd0fb2183421583f50c69044631684990562126408883f10906189a24cc11107ea0fc427f86348223044414580cd014202cc158c0850c4d0a2e183862682230b0417881110fb601ec14584d109ca01a2088c63505820bc406380cd0632054427281f709a21e2403d876d0126023c17882c10632139c26e80b10582126420884230a6e14ec1b582b10b72008c08844998aca159c33d83e50221021e043860288670aa420c43898a16134417c82bd07ea0a1c24c8388885707e427a40878b16021c316420f88860c840d84087886610ac16082f906321394268808700f602143c48626810f08b417c82c10632139c25c84dd09c601bc0c98313083a039c2fa809f086e1354313827f060e125c1f885a10eee183416384e1010e0a7410784db0446187a270c09f017e07142e744d585f20b0418c827b02a20fd42554497892e1d8a255c4e50a16138c18982f9013e10dc26d8499845e1122219c4330855125e163817689130d1c3d6443385f20b0418c84e300de178c13885ce885710ac31a417381ba05ca212c09f084910ae2c584b10c5a0bc431682c10bc60c643e084e3082a17d2212c05f0181105e1868085081205da1e4c3e50f2108163d483c904090fb61f883f5060a177a1f5c1450b210f9e1118061017a0e14129420b86020b1410543e580ae0f2604080b0877f029402980b4871b07e41b98738868b028c071815f068a1d421c4c27b05ea13621b1c425052a10aa1adc09f0f610d3618380a706870214059433d85f207e417e433187e20c161808304865b0be41fa81f9089613541434305858a02143b142fb86e20dbc2cc42bf88221fc2146c7d10c5109c604687b882a30ae427b4117861a1f92026c04d022d039e0ea815081ab0354073426187d60d0419e83d107da11820a7c2c5029d) (ReplayFast.packedGroup 6 0x9404d846708720c040ed809d08220634121821707e2022c2d9409d817e04fc04e40bf8872147c2908250813b107428e851b0469026e180809b0bf60b24153409b8136009423384390a4a149c18082510bfe084c21c822d0842180c228845302160d540d4840506f5026e10e802584d2009404d86350282174a04dc0250602076c16486230c1e0a9426484b90f261692045c2c3054a13142134073827e174a012c269004a1d4a038c443041e06c41cc822a804b118c134802500e204fc2e24071862201cc04e80710116026a04ec3f50139022e18882f900e211bc04581d9013a07e414384cf00de1e5415285c904e2177204ec13f0b95022e2f885ef03f20a94103828680e30be4038844a80e70c44039808b0137052431385f501ce178c208818d067901ce09f832d0b950096134822d058a084401280730c0e02fc030822305f20c4c04f81bd086e030404e848b053a1362039c073029208b409b407380e60b1405d822d060a021410c829907fa148c0a782eb013501ce16182f9056a01c603881bd013e0be4284851100de088425e8759018208bc1508073043500961348301004a05240ed860c817f0a642f5402584d2052411680250116052a012c2f9060208b404f81bd036610dc038839b01160cc42dc844b0416021428482df004a12a4094810d034d022e18081da80e304fc21b81b3037a027c17c844d0a12144403784a90442130c05f80c101b2069c0f88225044e02240458071021e042424f81fb090104de30f813702970a642fa41378662088c29c853504620e741d08437036606f404f820d04460b0c17c83130896142428784a90f2a052c10184dd034e094c14d827d026e108c24f836d066508c621b81b305f2113428884c3046207dc10542b58662112a134c269054f180c0a185c284d30c0416482690c090a9611184c08533029c0a742698bf60b0c13485e906020c4c05d85c300be11bc0ed81d90bfa01b42eb8223041a1a74208808d054909a618082c9060217ec21b809f05f20c4c05d85c300be11bc0ed85fd00da088c106869d0ec108de25f850b046d053e0428301016e00961628025029d076e23783cb04d21f2c18f8322835b0d1c22c409d8626088c03083e7017a0a6426c848a81370f1c237845903b6117203ec13f0b9900c619081ac800b00c404d809d000a121c03e428b8822063421342898bc2063402385f284b31734005813f0c010946186846508a6101c11a418f85c2063a11cc41b08c108d621c830d08ca0ad427682428433102c1e04217887211943d740a5850a013c05282ec840f132c269420384461e5426d829904a1063e17580b680bb0cec19f837c801708b4210800b04b208640688301031e0f4c101877d08f60aa415b82cb021612c427f843907e2114c22c839b07860bec1c183d709e613741b1842300ba10440d485d88407002c12c8219031e0f4c18080d1045a108431584730f92183c102838303530dbc3cc418f86020344116842103521df423d82a90596042c1018627031e1832101c3290872114c1ed845883530c0406886350c5611fc13787cb0c1e188c1118061041a094c26484b9063a16920c7c5a107060e320bbc48505b9042e085820281b7034423d81ec81b3036406d81a882eb0c1c0428496807703cc07a803b06cd053e1628775040e053a027c04f0239037606e80e10245056e071815b01e104962348452821308d416882388207140c3a7402188d20a22005c00b02ee0424010812481fb11cc0e68433064d00860818021073e034418083d3084211cc0ba87c90705008618080d107ea040c1e98445045a1084163816d032611cc19387c905520e0c0038021066a16741b8870d0d8203f407a872282ff07440f2417780160424092817708e6034437b417786020344081839f07a611141168421051614040bac4730f920bec39e4171857a1e22092c00b02fa040a088c0a7088606c2084c0850015040e042817502e2049404281dd01760444081817506020344116842102da11cc3e4870f0706081439f873b000e1b0c08482170cdd05d60ee80bb02220c04068847f04de1f2c003806d02fe1ac2092c0850206077405d811101a2049423986f702e30fd4313412588fe07b2081c1dd017604440b882c680bb16740c785de807f0aa41558186804f0184129400b888a08b4013821901a20c043ea8177007e0e7c05880b301460b1c0c9812502060174090800a824b034422280ef020500ce0198042820711cc37a403f82ee086406883010faa09640138445045a10841a080b101660bac0c9847306520c9c3e48103054e0aa4155838308b203a409283e504e6001c12d803f07920d1406e8174824b0294222822d01de14dc09241778432034418087d504b2009c222822d08420a2c05982eb014a0d040c9816f0a020c040688473064e1f241548459024b0a140748125000e05da1a0c2c704310ce60e880d108e607a2163c0d1056311cc0f642a3839a0792145c05d0561096610c823381a211cc3f3421983ba02ec032817d828e167a02ec33906820eea013c1dd01760f4c08880d1060211fc13787cb0faa0ca43f3832706220a9c15482ab01660bac05281ed0316064c003817d0822009c22c828507b603a40368125007e03741e4852b067a14ba013c1dd01760f4c08880d104de11fc3f383010652))) (q (q (ReplayFast.packedGroup 6 0xd601a8042805b01dc098402b805a00aa0efc4790f5d076e186821683af066421741b988f60ca20d8c085078106b60cc82cf082610bc218840107ee05c40d64133861606e205ac30b0169038e17187e481bf038c06f8182815302a422181d7036100be20f824d005e0cbc09941d981ea03a411c411389a2043a028c11300a20bd41cf808907ea08dc27d4113864a01ec05840b5814e02d2055c3eb0b59007600e80ab02250186106806104ad075623f832a82bb11fc13640458e9e01bc0224117887a029c08b823d02b906fe209845e83470d4c104419d837a1b940ce81a30db906f60ce81a10dbd06e602d87e2835711fc3e5408183a6000202bc08100ae02da0d4c2cf059a09e20d3c3710ccd064616087ea818b027c04681c3018901c6221807081af0334050c0a101ad061e160830e81930284064417588720bfc35a415d861a10f4229412589fa09c205ec12509c6057405e4173860203441934097812e061a0b8c37906ee1da2092c79500de06a205ec31b061e0b4405e406b85e60c6a013c06b09c6009a027c399009d009e0308125061e0b4c168829301820e1401340bd852e02f20aec2d3063502f603080bd04a9056e07686ca82a30ecc1254125824a0c6a0a7c0a7002105263a2812580d6138a069c271039e0c6a061c15d02b501fe092874480cb02ec18a80d30eae1f0400d80e70bca1744092806480e70bcc177869a80d71e5403780610186030415084f080cb0c6c179863680970a043df40318496091c1148276804b01fc05b401f81c605ca00dc0bb062a034c00d830d062a077405d802507a601943e08149009617b200dc31503ba02ec01283d300ca0b0400d8619091e138c03781a7043e17b40a685c680370094238830b0036029c22181cd0061006e0358025084211c400d82c1003e02140ff8073091e138c037879502a217bc2ea85eb011a100a039c2c10bce17e431180730c1e1044084c2d50e9d007e035802501760c540ee83d300ca0b041898109091e138c27284e700de134426e814f07ea05c42ea808d08221e8c00f842282e30b0424784e300de05463a7814d0b7d053e2ef874f0be104262f38073029d01ae27b8024809700040dd84710582027c025806a806313d43e381b1055a00c41d9805b0022059c09540af800e0e0c080407f86160ba4057824a804b05c42218315004a01fc16081ab091e139c26e80e70bc604243d185a0803f0bcc160827b0f12054426b801f06920d7c10a837503fa12dc277410987e20fd40c88626804b06ac0b880e702ea0094160848f09c601bc0d38109011a06ce0a185be834f176c13885c6804b073407380a7088606c418581a704fe009402d8030834f0b0424784e300de029c0d982c1091e139426882f303ba069a0bac17101ce0b040d5848f09ce138c0378443039a1f1c21083f107ea06e40d9830702ea02140c581e302c20a7c241845d01d2001c1c181010b3106e61fa83f101ce110c0c881b38bbe09c42e541098582123c272850b05e6077418a839f0212112416d87ee834f069c3c441ab82e21f0431a87c10286174a0d4c0610e8d069e03d80110f690696183802483230c2c053827f004a021411d829080ff077405d819080f301fc03c419180ca18520c0c19302e905c61608171061e138c0c0806f029a051c2c94181828617020bcc30b00b60edc095835d049505c62fa82c1061e138c03785cf029b027c0a6412585b2138a035c001037612c4160812500de138c034806a824b027c3a780c100be16fa035c001042e10e41d78125017601ac12f868280d70e8c1d48217055e115c0018557080e00640fa806b0ad9055620e81d108bd006e3b882af04be099417383cb0036099c1f083e307560e020a7c5f9038617e4315809f0371053602f87b2804b0214012414b86e21e7a0a4c43908ca0eba0a0c25d08b504de36980fb0db103ae075812281c3038c07081aa825f02340e3878c825b02340e3874101da1e5a05ec4cd092602f2084c2f3058202ec032839f063208dc27240d987fa055204dc19302fd022615e87c480fb0b0c3ce4073811a179a024c2490489011e275874e800b01cc03e809b008e01242f08005069a1892024c04700fa0d3402482c1091e138c251806f000a0222024c13f0b7d011e03e809b0512011c02485d4808f0b0424784e300de00141cb80470132035e1838342817f102c100829080fb039c0bc809b00fa012409f85c080930b0424784e50a16138c254806f05e6027c0de81b3009102ce02d80b08113177c208818d037e02340c080c3025e172a024c437089608843ac81a70182069422683f3070e0224024812d017e0532002c3f505ee0af413d8313082206340df808d05160bf419284f903de007c03784a309ae0e5c06180d70009026e04d81090ea50276030806d0d91011e2ef80470be1026e04e80d9013606342ed409b8602176c04d8411069a029c30880b300f60c9206cc09d01b206442cd40d981ce027404dc5ed013e06f40d9809b06d212cc26e80d907e20fd4182861082530b04247410f85ee05c2023c18d008d043618580b580b602d2085c2f301f10426237826c81b30a5c14140bf893a043a04ec3150015026e0de81de80e301c4176408b883a07543d64025814e02da005c00b04b2009404d808b0ea610e423b852b0a520942045c09b0ea6) (ReplayFast.packedGroup 6 0xf94332866d0aa2154c32f81c103a61db401a815300a601d2032c02f019e00bc06b8065018e062c2ca859f01261672032c02f019e0156017813303ba051c007404980ce09d2017c193005e17940248233005e008c022c6370bee1634022862e805f00bc028c1b30bc500be0248233031601442c4858b0aee163c1b8802e80a3012404280230316077402880b300360222028c0fb08220b0402382f3021600540c883f10b42120c17d40478582011c2fc4049809218cc02481470b450126024857d0092019400585e30316179c2ef80950bb603cc05984fb00f6044a024c065009210440c585890b1e02542c380550fa601ec0598473040203fa024c08d0822062c04a83e500a201ec04d827b057a1f4c0a086310b4a18d4185805b04d604341b8860f05d20104048804904c6188a04dc627028e167204ac0d1011305f4316405180160144208818b0166050430881030111014620880230316025432786510ca61934068832500f602cc028864a812b002c011818b0bf217c42f985ed0fa6034403d80b280cb008c0328073062a081c18c84e300de17dc2f2874f0b190196011818b062a081c03285e30bce123c27384dd01e6177a032c41100ca0254023858e812b011c2c3809385e610441fa80f880cb019424784e709ba0224071842880cb19b40328698801b05bc006408788f60bfc0cc819300ee07bc0ba87c902de02ba032c2c106e21e84187402f85e600ba011c7c100450176005859a80470254011859f02761732011c0650396031c04980cd096a072c3ef80e108861d5c0d7809b001205841f280b102a6008c02e810080cb064c04385e7010e163c3ab8065016a19e432f81350ce102d63ab818b0ba618dc208812e810f0664043401585e613a400a4087810e168c2bb85930b2a006c05a4087814e06bc0b18011010e04ec2df4087835e05940e682f30316052c0f184190552103c0d88207091e138c273806f09ba021c00d80890b0d052e0ee834d040e07ac18c84e309ce01bc26e8015010f163400cc2710ba100560a5800f810e1852004c019001e002400a801c827b162c2bd813d0aed02d60e3802c80cb019405a401d81c20072090c193024105763448693024a1a3a096c5d10b4604b42f240f38b2a179c1b881f0819705ec07c40a983ea05740544093807203cc04980ca818b023413d809f057608342428177091a093c06240e58616039205fc303017d05c60cc81d101be065a0b4c09702a905060a0863680eb1b1403a86ae82bb0cdc3ef41418c32002c2c7413585820492090c1d103d1047e066818c806705a40034023804600ca08dc581008215da083c0410c1503de07b8612820b195c0a1864881ff160c2c381f90b0103ee309858901ef002c31740f5883a05c2077c46701e9005e007801681d711b40d640e5830a0e42071c1a70d29026e238809a817302e40a040d58f6a07a2056c3090772008202cc05901d5026e3a482b308a9010e17f81b8806f03440ae402f88220642016c1cd005e1bb43e08757005a1b4401b80f70dca079423984710316010c37583d50cee19cc33a844702520b0427384dd084e104404d85e28087073401686d1006e03dc23886e5005e1bb40ee819b015a0d4c1a886e70de2035422384ae806f03ec08381050dd61b5401b86ae805b07340f281cd0dca00bc37681dd033600b40b786f0805b111c0db84ad094205b40b086cf005a1b8a017c1cd005e010c368811f0242038a021c0f708e2073402186eb069e02b63ab81cd06fa126c20d87ac808707343728107069607740cd80e4805f073434f87c108861bcc23880ef005e0e3c05682410dd100be0e681350da21f0437984710dbe046c1c58043077a1bac19a835707a21b9c0b986d501fe035424a86e9005e096c3634173839a110c0c481d882370734221811a826b073437984710f82110c1ac81fb077a1b7c1c5811b81161bbc2d3813503b21b5207bc1cd0de503060e280c081eb05cc3bc40e5836a039204bc18306ca03d407b841d012d04660de819d0406067c36d40c180be027c06081cf030d02c60b180b0815b046c3db8119015a0bb2103c28d0fa20ae43174203833a1b8205cc43f08820f1c05c420186021f2202ac2f700a907f62838416802f006400b41fb823e1412021c38b008503c606f80f0814b0e540524055857a0bf200bc01700a907d63a482b30ecd07c61fa836282e70aa426f4169859605ca0b3c16702d20a420e4c44303ea0a0405383cc8203040428c4151861607cc0fa805b02a106f637281bd0dc506fe23681be8343027c1f7409581a202520c6c1d303d1045e180832882131aa435581a10d5902862c980410b89027604e83eb019e16b204ec09d01a202aa04ec5bd013a15e42d4813108ce0c5423a85bb001616c4208800505860bfc19486a104c6045c2d981090b5502762de84b10155025618080fc800b16bc04e81c904d616c416585ad06021f243bd85bd08d616ec00280950b5206342088051014216d20e4c26f0b7100160028578813b0274165847302e506260c981c8813b02740678646813b11cc18a847d0d02002c33e80bb06020ca4131809d0cfd0496178812482e307440c440e988260b3c0b88430807703a401d82e50edd04be097849104e107be07a80e90836137a098c5a9011a15e203bc1e10001010e1a783d90779)) (q (ReplayFast.packedGroup 6 0xa3c3dd85b48007001c2d68757000a0a3c0cc85b50af2000c2d585a903760682003c19507d616b40e88002800b02ac2db809d000e10dc11985b505ee03442398117000a033c23e81210af204c42dd85a90626002c04f81c3082216c413180610b65001e2db830101a203f42d540038b5a0a3c23680d4800300041ff80028003000c2588003010200040ed813c80030004001800d015a036c07b4001800e006c2f280070036000c00687c1000202b40dd81fd01760c54103802f02ba06840144007800611a400a4003801a001c19c8002800f001c001800d079d001e0048003018e163400780110eae000c00681d108da037c3c785330be61734074859f000e071408386be8023003c004862e801f00240078003001a18dc3ab81d1003e11b40df878f0ba614f42fc82e105d605a40e281710e6e00440d4400f800600340e8800f08da079a008c057051e11b4006805b002205ac217842d059e068c1bf8030801f000c00480e70bee01ac271806f029a1742004c0090c62000c06380130012006c2c740098012108400180c701f6000c00f800900260b04179801b091e13942858017018e077400785830afe0e7c21b844907e20fd40c08586802f039c001400980060064004827f03a2107402d830b001a01e40428017031e02fc23080d9014a048c0938059074e025c07881f302cd0066001801d018e16240018013003a039c210820700b617cc31284370032122c011401987ea0bdc18584d10a16006200ec2c10026123c272850b05e6000c063801d0012012421b80850012007c00681d101be107402d830b002e02dc0c782e90146118414281790246049c1cd83a708920fc43b2802b05220aac01f81f3047e03d425d80f1007a0982004c27f003e074400680a7035e110c0048111029e022c0e481150106039419a80c2803b000c073801c803f003426a401d8006031c009805b0036007421b85870582123c272850b09a20bcc18583f500330064087401d8026108400180c700a90066143844900f607dc1cd8024802700340bf80038006034400682b08007004c2f0800300260034236811f0b12173402f846d0b9a003408f80190c16167c02080ed000e1a9c01c86ba80331734299853108da0b3c075803b0b3e01b40ad40138026179c006800308da047c009857d05e60a3c3ab85df0a3e175429085bf038a05340a4806f0bba138c07583170bb1004e00c800308da003408f858f00060a3c00c862b05de004a00cc00305e611b4147800d023e0084009c7570032070c0d0874f004e14bc296806f0c36138c07580130c11006606985c0802b00340f640038032035c00c8003002a01142f24003810a003400f830704fe029c0d78443039a04440a7805702b2055c0258115092e01c400e840b0006122200ac01901ae00542f080150032162407d805b010a06940ff85f30c161d3c24684dd00fa167a00ac015058200342be85e70036123c2df84e300de053415185d4802b0054010c57b027615da00ac2c10032077400d8085069a00cc0598047002a0bcc069859280330064317800d0042006410386310c4a17842c483f50b9a09c424684dd0f46167a00cc00d0032008606681d303c90066010858d0042081c039831909c601bc00c85e48043008400d858f0042081c24784e709ba006c2be858707ea1e8c2bb40218042163c2f3862b00fe174a010c207091e138c03782f3006600842be858b057e15da010c05100420b5a019c00d08e207b2014c68d0caa034c3484023829a1732010c00d054500260e6844300110036006808100510036014830d0042077c23c843b00460ec4006844e805f0bc41778610804300a41ff8029061a01dc1df802300420e9408e84ff08d205940178035010e080401981090b42050c0504035805212c401a85e1006a00a427f8409040e00bc1f8818b0c5e041420884a70e9d00d60178029061a13fc03b8513013211a425881ef02de02b40c58035006e04dc31d403780ce030409b8658806b00a427f8409040e00bc18680770a26026409e8001037602b43a7806f09c601a41f78610805f00a427f83fb061a00841da83f100ee02b423484b10046062c0178043010e080407782730a8e15141a3402f806a00bc34b81430d0d00be01785f6806b178c0a18684805f10441608785084d00a60178035019a00a201ac199006e00d42d24037806a00bc238804f062a034418081ab03aa00dc0198233040a01b402986410c7a046c31f86430c72018c0fc86a480a701742d1404f8aee064c011804f0b3e064c2d1812909c610542ca404f8cc219ac334812909c60b6432d4035833200d409d85d2806b014c01780750b1a00bc01a805300ea013c0f180d10316027c07d806502aa0f0c1e580bd0c4101d602780d100ea006c07d404f83c2078c011805b02a20ecc06e81270172013c0bc40678c5e019630b85d10bca04b414a812480c303140304053805e01940c9803500a6019c03ac13b0af5019e033800b0276171a033c12909c604ec037874f0b7d019602d80b3076605b409540358326008c0c5803480ab17dc024c01b0afd00d62fb857f0baa104409785c0805f066401780cf006a00bc09980cd018e008c1f280550cd615342a786630cba07040e986e90e8601240644055806a014e09d85d0806b00bc0678065005e0334063802300aa) (q (ReplayFast.packedGroup 2 0x16f2002c00505e6000c06680c70eda074c2d482ab0566023c06480a9009a16ac08c815f087e0fa406b846103ae16d43d385bb07ea1b5c20880cb0de1000e00380e7000616ec2bc8007000a006c1f585ad005a16a40e385a6800f16ac0018579000a16ec06085a68007000c00380090c8a04e42c84009800a) (ReplayFast.packedGroup 1 0x14001800502760002002c145027e164a000c0010b85000e2cb8001800202ac00180050102)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12706 : (runProg 5 (evenMask 217) (s12706,get4 s12706 0) p12706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h24 h40 h64 h76 h78 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u88 := (R u24 Z1201 24)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12706 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1774,(R u90 Z2987 90),(R (R Z5016 u12 12) u76 76)⟩,⟨(R u90 (R u78 Z502 78) 90),(R u109 (R u107 Z2139 107) 109),Z3321,(R Z5478 u22 22)⟩,⟨(R u24 Z995 24),(R u109 (R u78 Z2359 78) 109),Z3863,Z7412⟩,⟨Z1385,(R Z2678 u84 84),(R (R Z4928 u12 12) u76 76),Z1385⟩⟩,⟨⟨(R u1 Z45 1),Z1887,Z3052,(R (R Z5039 u12 12) u76 76)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u43 Z2223 43),Z3557,(R (R Z6290 u16 16) u64 64)⟩,⟨Z1140,Z2480,(R (R Z4076 u12 12) u76 76),Z7547⟩,⟨Z1471,Z2751,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1471⟩⟩,⟨⟨(R u8 Z160 8),Z1983,(R u127 (R u109 Z3145 109) 127),(R Z5201 u84 84)⟩,⟨(R Z748 u16 16),(R u43 Z2248 43),Z3675,(R Z6877 u64 64)⟩,⟨(R u24 Z1210 24),(R u113 Z2515 113),(R Z4266 u84 84),(R u24 Z1210 24)⟩,⟨Z1583,Z2786,(R (R (R Z4968 u12 12) u76 76) u87 87),Z1583⟩⟩,⟨⟨(R u8 Z309 8),(R Z2048 u111 111),(R u127 (R Z3263 u111 111) 127),(R Z5352 u84 84)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2316 109),Z3737,(R (R Z7344 u16 16) u94 94)⟩,⟨(R u90 Z1335 90),(R u113 Z2602 113),Z4492,(R u90 Z1335 90)⟩,⟨Z1657,(R Z2890 u88 88),(R (R Z4997 u12 12) u76 76),Z1657⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1781,(R u90 Z2991 90),(R (R Z5023 u12 12) u76 76)⟩,⟨(R u43 Z525 43),Z2177,Z3460,(R Z5539 u87 87)⟩,⟨Z1005,(R u109 Z2363 109),Z3873,Z7463⟩,⟨Z1411,(R u49 Z2694 49),(R (R Z4932 u12 12) u76 76),Z1411⟩⟩,⟨⟨(R u65 Z68 65),(R u109 Z1918 109),(R Z3077 u64 64),(R (R Z5044 u12 12) u76 76)⟩,⟨(R u109 Z660 109),(R u107 Z2229 107),Z3589,(R Z6766 u16 16)⟩,⟨(R Z1146 u94 94),(R Z2485 u111 111),(R (R Z4086 u12 12) u76 76),Z7607⟩,⟨Z1492,Z2771,(R (R (R Z4954 u12 12) u22 22) u76 76),Z1492⟩⟩,⟨⟨(R u1 Z206 1),Z1993,(R Z3179 u64 64),(R Z5230 u87 87)⟩,⟨(R Z774 u111 111),(R u107 Z2271 107),Z3683,(R (R Z7067 u16 16) u64 64)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R u49 Z2525 49),(R Z4280 u84 84),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1599,Z2819,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1599⟩⟩,⟨⟨Z344,Z2083,(R u127 Z3294 127),(R Z5368 u84 84)⟩,⟨(R (R Z908 u22 22) u26 26),(R u109 Z2326 109),Z3762,(R (R Z7371 u16 16) u40 40)⟩,⟨(R u90 Z1342 90),(R u113 Z2617 113),Z4504,(R u90 Z1342 90)⟩,⟨(R Z1674 u94 94),(R u113 Z2928 113),(R (R Z5002 u12 12) u76 76),(R Z1674 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u107 Z1827 107),(R u43 Z3009 43),(R (R Z5030 u12 12) u76 76)⟩,⟨(R u107 Z554 107),Z2206,Z3465,Z5695⟩,⟨(R Z1067 u22 22),(R u45 (R u43 Z2393 43) 45),Z3878,(R Z7492 u94 94)⟩,⟨Z1431,(R u113 Z2718 113),(R (R (R (R Z4937 u12 12) u22 22) u76 76) u84 84),Z1431⟩⟩,⟨⟨(R u1 Z101 1),(R Z1964 u40 40),Z3103,(R (R Z5049 u12 12) u76 76)⟩,⟨(R (R u78 Z718 78) u94 94),(R u107 Z2239 107),Z3614,(R (R Z6778 u16 16) u64 64)⟩,⟨Z1159,(R u49 Z2499 49),(R (R Z4102 u12 12) u76 76),(R Z7771 u94 94)⟩,⟨(R Z1516 u94 94),Z2775,(R (R (R Z4958 u12 12) u22 22) u76 76),(R Z1516 u94 94)⟩⟩,⟨⟨Z247,(R Z2017 u40 40),(R Z3207 u94 94),Z5264⟩,⟨(R u78 Z819 78),(R u45 Z2299 45),Z3708,(R Z7299 u16 16)⟩,⟨(R u90 Z1281 90),(R u113 Z2550 113),(R Z4306 u84 84),(R u90 Z1281 90)⟩,⟨(R u127 Z1605 127),(R Z2836 u87 87),(R (R (R Z4976 u12 12) u76 76) u87 87),(R u127 Z1605 127)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z2097 u72 72),(R u127 Z3299 127),(R Z5395 u84 84)⟩,⟨Z982,(R u45 Z2331 45),Z3823,(R Z7375 u16 16)⟩,⟨(R u90 Z1349 90),Z2646,Z4680,(R u90 Z1349 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z2946,(R (R Z5006 u12 12) u76 76),(R u49 (R u1 Z1697 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1858 u40 40),(R u107 Z3041 107),(R (R Z5034 u12 12) u76 76)⟩,⟨Z618,(R u43 Z2216 43),Z3493,Z5748⟩,⟨(R Z1090 u87 87),(R (R Z2458 u16 16) u64 64),(R (R (R Z4060 u12 12) u76 76) u84 84),Z7517⟩,⟨(R u90 Z1452 90),(R u113 Z2726 113),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u90 Z1452 90)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1969 u40 40),(R u127 (R u109 Z3134 109) 127),(R (R Z5194 u84 84) u87 87)⟩,⟨(R (R u78 Z723 78) u94 94),(R u43 Z2243 43),Z3654,Z6801⟩,⟨(R u24 Z1206 24),(R u113 Z2508 113),(R (R Z4107 u12 12) u76 76),(R Z7826 u64 64)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z2780,(R (R (R Z4962 u12 12) u22 22) u76 76),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩⟩,⟨⟨Z292,Z2022,(R u127 (R Z3258 u111 111) 127),(R (R Z5328 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2310 45),Z3719,(R (R Z7319 u16 16) u64 64)⟩,⟨(R u90 Z1287 90),(R u113 Z2555 113),(R Z4378 u87 87),(R u90 Z1287 90)⟩,⟨(R u127 Z1617 127),Z2867,(R (R Z4993 u12 12) u76 76),(R u127 Z1617 127)⟩⟩,⟨⟨Z455,(R Z2101 u72 72),Z3305,(R Z5415 u84 84)⟩,⟨(R Z988 u87 87),(R u45 Z2337 45),Z3858,Z7398⟩,⟨Z1360,Z2668,(R (R (R Z4922 u12 12) u22 22) u76 76),Z1360⟩,⟨Z1742,Z2978,(R (R Z5010 u12 12) u76 76),Z1742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1778,(R u90 Z2988 90),(R (R Z5017 u12 12) u76 76)⟩,⟨(R u78 Z503 78),(R u109 (R u107 Z2140 107) 109),Z3322,(R Z5481 u22 22)⟩,⟨(R u24 Z996 24),(R u109 Z2360 109),Z3864,(R Z7414 u94 94)⟩,⟨Z1407,(R Z2679 u84 84),(R (R Z4929 u12 12) u76 76),Z1407⟩⟩,⟨⟨(R u65 Z62 65),(R u45 Z1892 45),(R Z3073 u64 64),(R (R Z5040 u12 12) u76 76)⟩,⟨(R u109 (R u78 Z651 78) 109),(R u43 Z2224 43),Z3572,(R Z6625 u64 64)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z2482 u111 111),(R (R Z4078 u12 12) u76 76),(R Z7560 u64 64)⟩,⟨Z1477,Z2762,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1477⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z1989,(R u127 (R u109 Z3147 109) 127),(R Z5202 u84 84)⟩,⟨(R Z749 u16 16),(R u43 Z2250 43),Z3677,(R Z6883 u64 64)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R u113 Z2516 113),(R Z4268 u84 84),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1584,Z2787,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1584⟩⟩,⟨⟨(R u8 Z310 8),Z2077,(R u127 Z3291 127),(R Z5360 u84 84)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 Z2317 109),Z3758,(R Z7345 u16 16)⟩,⟨(R u90 Z1336 90),(R u113 Z2605 113),Z4496,(R u90 Z1336 90)⟩,⟨Z1670,(R Z2891 u88 88),(R (R Z4998 u12 12) u76 76),Z1670⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1782,(R u90 Z2992 90),(R (R Z5024 u12 12) u76 76)⟩,⟨(R u43 Z530 43),Z2178,Z3462,(R Z5566 u87 87)⟩,⟨(R u24 Z1008 24),(R u109 (R u78 Z2364 78) 109),Z3874,(R Z7467 u64 64)⟩,⟨Z1413,(R u113 Z2708 113),(R (R Z4933 u12 12) u76 76),Z1413⟩⟩,⟨⟨(R u65 Z69 65),Z1939,(R Z3078 u64 64),(R (R Z5045 u12 12) u76 76)⟩,⟨(R u109 Z663 109),(R u107 Z2230 107),Z3598,(R Z6768 u16 16)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z2486 u111 111),(R (R Z4088 u12 12) u76 76),(R Z7611 u64 64)⟩,⟨(R Z1513 u94 94),Z2772,(R (R (R Z4955 u12 12) u22 22) u76 76),(R Z1513 u94 94)⟩⟩,⟨⟨(R u65 Z226 65),Z1994,(R Z3181 u64 64),Z5260⟩,⟨(R Z776 u111 111),(R u107 Z2273 107),Z3684,(R Z7094 u64 64)⟩,⟨Z1254,(R u49 Z2526 49),(R Z4300 u84 84),Z1254⟩,⟨Z1601,(R u127 Z2821 127),(R (R (R Z4973 u12 12) u76 76) u87 87),Z1601⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z2086,(R u127 Z3296 127),(R Z5370 u84 84)⟩,⟨(R u90 Z926 90),(R u109 Z2327 109),Z3763,(R Z7372 u16 16)⟩,⟨(R u90 Z1343 90),Z2628,Z4608,(R u90 Z1343 90)⟩,⟨(R (R Z1675 u88 88) u94 94),(R u113 Z2934 113),(R (R Z5003 u12 12) u76 76),(R (R Z1675 u88 88) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1837,(R u127 (R u107 Z3031 107) 127),(R (R Z5031 u12 12) u76 76)⟩,⟨(R u107 Z556 107),(R u43 Z2212 43),Z3467,Z5729⟩,⟨Z1076,(R u45 (R u43 Z2395 43) 45),Z3881,Z7493⟩,⟨(R u90 Z1440 90),(R u113 Z2719 113),(R (R (R (R Z4938 u12 12) u76 76) u84 84) u87 87),(R u90 Z1440 90)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1965 u40 40),Z3104,(R (R Z5051 u12 12) u76 76)⟩,⟨(R (R u78 Z720 78) u94 94),(R u107 Z2240 107),Z3616,Z6779⟩,⟨Z1160,(R u49 Z2505 49),(R (R Z4104 u12 12) u76 76),(R (R Z7775 u64 64) u94 94)⟩,⟨Z1523,Z2776,(R (R (R Z4959 u12 12) u22 22) u76 76),Z1523⟩⟩,⟨⟨(R u78 Z281 78),(R Z2018 u40 40),(R Z3208 u94 94),Z5266⟩,⟨(R (R Z828 u72 72) u76 76),(R u45 Z2301 45),Z3712,(R (R Z7306 u16 16) u64 64)⟩,⟨(R u90 Z1283 90),(R u113 Z2551 113),(R Z4308 u84 84),(R u90 Z1283 90)⟩,⟨(R u127 Z1608 127),Z2840,(R (R (R Z4977 u12 12) u76 76) u87 87),(R u127 Z1608 127)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z2098 u72 72),(R u127 Z3300 127),(R Z5408 u84 84)⟩,⟨(R (R Z983 u84 84) u87 87),(R u45 Z2332 45),Z3828,(R (R Z7376 u16 16) u64 64)⟩,⟨(R (R u90 Z1354 90) u94 94),Z2648,Z4712,(R (R u90 Z1354 90) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z2947,(R (R Z5007 u12 12) u76 76),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1859 u40 40),(R u127 (R u107 Z3042 107) 127),(R (R Z5036 u12 12) u76 76)⟩,⟨(R u45 Z631 45),(R u43 Z2217 43),Z3498,Z5860⟩,⟨(R Z1091 u87 87),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z4066 u12 12) u76 76) u87 87),(R Z7534 u94 94)⟩,⟨Z1466,Z2734,(R (R (R Z4944 u12 12) u76 76) u84 84),Z1466⟩⟩,⟨⟨(R u65 Z128 65),Z1976,(R u109 Z3139 109),(R Z5196 u84 84)⟩,⟨Z724,(R u43 Z2244 43),Z3656,(R Z6805 u64 64)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R u113 Z2509 113),(R (R Z4108 u12 12) u76 76),(R Z7832 u64 64)⟩,⟨Z1572,Z2781,(R (R (R Z4963 u12 12) u22 22) u76 76),Z1572⟩⟩,⟨⟨(R u78 Z293 78),Z2032,(R u127 (R Z3260 u111 111) 127),(R (R Z5329 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2311 45),Z3721,(R Z7321 u16 16)⟩,⟨Z1292,(R u113 Z2556 113),Z4470,Z1292⟩,⟨(R Z1619 u87 87),Z2869,(R (R Z4994 u12 12) u76 76),(R Z1619 u87 87)⟩⟩,⟨⟨Z459,(R u45 (R u43 Z2103 43) 45),Z3306,(R Z5450 u22 22)⟩,⟨(R u24 Z990 24),(R u109 Z2356 109),Z3859,Z7400⟩,⟨Z1365,Z2675,(R (R (R Z4923 u12 12) u76 76) u87 87),Z1365⟩,⟨Z1744,(R u90 Z2979 90),(R (R Z5012 u12 12) u76 76),Z1744⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1779,Z2989,(R (R Z5019 u12 12) u76 76)⟩,⟨(R u90 (R u78 Z504 78) 90),(R u109 (R u107 Z2141 107) 109),Z3323,(R Z5521 u87 87)⟩,⟨(R u24 Z1001 24),(R u109 Z2361 109),Z3866,(R Z7435 u94 94)⟩,⟨Z1408,(R Z2680 u84 84),(R (R Z4930 u12 12) u76 76),Z1408⟩⟩,⟨⟨(R u65 Z66 65),(R u45 Z1898 45),(R Z3074 u64 64),(R (R Z5042 u12 12) u76 76)⟩,⟨(R u109 (R u78 Z653 78) 109),(R u43 Z2225 43),Z3575,Z6741⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z2483 u111 111),(R (R Z4082 u12 12) u76 76),(R Z7587 u64 64)⟩,⟨Z1489,Z2769,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1489⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z1991,Z3158,(R (R Z5208 u22 22) u87 87)⟩,⟨Z750,(R u107 Z2269 107),Z3680,(R Z6924 u16 16)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R u113 Z2518 113),(R Z4270 u84 84),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1586,(R u127 Z2815 127),(R (R (R Z4970 u12 12) u76 76) u87 87),Z1586⟩⟩,⟨⟨Z320,Z2078,(R u127 Z3292 127),(R Z5361 u84 84)⟩,⟨(R (R Z905 u22 22) u26 26),(R u109 Z2323 109),Z3759,(R (R Z7362 u16 16) u94 94)⟩,⟨(R u90 Z1337 90),(R u113 Z2614 113),Z4498,(R u90 Z1337 90)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z2892 u88 88),(R (R Z4999 u12 12) u76 76),(R (R Z1672 u88 88) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u43 Z1789 43),Z2993,(R (R Z5025 u12 12) u76 76)⟩,⟨(R u43 Z531 43),Z2203,Z3463,(R Z5574 u87 87)⟩,⟨Z1042,(R u109 (R u78 Z2365 78) 109),Z3875,(R Z7482 u64 64)⟩,⟨Z1420,(R u113 Z2712 113),(R (R Z4934 u12 12) u76 76),Z1420⟩⟩,⟨⟨(R u65 Z71 65),Z1943,Z3100,(R (R Z5047 u12 12) u76 76)⟩,⟨(R u109 Z664 109),(R u107 Z2233 107),Z3601,(R (R Z6770 u16 16) u94 94)⟩,⟨(R u24 Z1151 24),(R u49 Z2491 49),(R (R Z4098 u12 12) u76 76),(R (R Z7704 u64 64) u94 94)⟩,⟨(R Z1514 u94 94),Z2773,(R (R (R Z4956 u12 12) u22 22) u76 76),(R Z1514 u94 94)⟩⟩,⟨⟨(R u65 Z232 65),Z1995,(R Z3182 u64 64),Z5262⟩,⟨(R u78 Z806 78),(R u107 Z2274 107),Z3688,(R Z7151 u64 64)⟩,⟨(R Z1278 u26 26),(R u49 Z2532 49),(R Z4302 u84 84),(R Z1278 u26 26)⟩,⟨(R u127 Z1602 127),(R u127 Z2827 127),(R (R (R Z4974 u12 12) u76 76) u87 87),(R u127 Z1602 127)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z2089,(R u127 Z3297 127),(R Z5371 u84 84)⟩,⟨Z941,(R (R u109 Z2328 109) u111 111),Z3769,(R Z7373 u16 16)⟩,⟨(R u90 Z1347 90),Z2636,Z4624,(R u90 Z1347 90)⟩,⟨(R (R Z1677 u88 88) u94 94),(R u113 Z2937 113),(R (R Z5004 u12 12) u76 76),(R (R Z1677 u88 88) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1840,(R u107 Z3035 107),(R (R Z5032 u12 12) u76 76)⟩,⟨(R u107 Z557 107),(R u43 Z2213 43),Z3488,Z5739⟩,⟨Z1077,Z2435,(R (R Z4054 u12 12) u76 76),Z7494⟩,⟨(R u90 Z1443 90),(R u113 Z2720 113),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u90 Z1443 90)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1966 u40 40),Z3105,(R (R Z5052 u12 12) u76 76)⟩,⟨(R (R u78 Z721 78) u94 94),(R (R u107 Z2241 107) u111 111),Z3620,Z6788⟩,⟨Z1161,(R u113 Z2506 113),(R (R Z4105 u12 12) u76 76),Z7798⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z2778,(R (R (R Z4960 u12 12) u22 22) u76 76),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩⟩,⟨⟨(R u78 Z282 78),(R Z2020 u40 40),(R Z3210 u94 94),Z5300⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2306 45),Z3713,(R Z7312 u16 16)⟩,⟨(R u90 Z1284 90),(R u113 Z2553 113),(R Z4328 u22 22),(R u90 Z1284 90)⟩,⟨(R u127 Z1611 127),(R u24 Z2853 24),(R (R Z4991 u12 12) u76 76),(R u127 Z1611 127)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z2099 u72 72),Z3302,(R Z5412 u84 84)⟩,⟨(R (R Z984 u84 84) u87 87),(R u45 Z2334 45),Z3830,(R (R Z7394 u16 16) u64 64)⟩,⟨(R (R u90 Z1358 90) u94 94),Z2651,Z4716,(R (R u90 Z1358 90) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z2958,(R (R Z5008 u12 12) u76 76),(R u113 (R u65 Z1723 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z1862 u40 40),(R u127 (R u107 Z3044 107) 127),(R (R Z5037 u12 12) u76 76)⟩,⟨(R u45 Z633 45),(R u43 Z2218 43),Z3517,(R Z6165 u64 64)⟩,⟨(R Z1094 u87 87),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z4068 u12 12) u76 76) u87 87),(R (R Z7538 u64 64) u94 94)⟩,⟨Z1467,Z2742,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1467⟩⟩,⟨⟨(R u65 Z130 65),Z1979,(R u109 Z3141 109),(R Z5199 u84 84)⟩,⟨(R Z746 u16 16),(R u43 Z2245 43),Z3658,Z6834⟩,⟨(R u24 Z1208 24),(R u113 Z2512 113),(R (R Z4116 u12 12) u76 76),(R Z7845 u64 64)⟩,⟨Z1575,Z2782,(R (R (R Z4964 u12 12) u22 22) u76 76),Z1575⟩⟩,⟨⟨(R Z296 u72 72),(R Z2043 u111 111),(R u127 (R Z3261 u111 111) 127),(R (R Z5337 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2312 45),Z3733,(R (R Z7323 u16 16) u94 94)⟩,⟨Z1293,(R u113 Z2558 113),Z4472,Z1293⟩,⟨Z1625,Z2872,(R (R Z4995 u12 12) u76 76),Z1625⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R u45 (R u43 Z2114 43) 45),Z3309,(R Z5473 u22 22)⟩,⟨Z992,(R u109 Z2357 109),Z3860,Z7406⟩,⟨Z1371,(R Z2676 u84 84),(R (R Z4925 u12 12) u76 76),Z1371⟩,⟨Z1754,(R u90 Z2982 90),(R (R Z5014 u12 12) u76 76),Z1754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1780,(R u90 Z2990 90),(R (R Z5022 u12 12) u76 76)⟩,⟨Z512,Z2176,Z3417,(R Z5537 u87 87)⟩,⟨(R u24 Z1002 24),(R u109 (R u78 Z2362 78) 109),Z3868,Z7436⟩,⟨Z1409,(R u49 Z2687 49),(R (R Z4931 u12 12) u76 76),Z1409⟩⟩,⟨⟨(R u65 Z67 65),(R u45 Z1899 45),(R Z3075 u64 64),(R (R Z5043 u12 12) u76 76)⟩,⟨(R u109 (R u78 Z654 78) 109),(R u107 Z2228 107),Z3578,(R Z6747 u64 64)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z2484 u111 111),(R (R Z4084 u12 12) u76 76),(R Z7600 u94 94)⟩,⟨Z1490,Z2770,(R (R (R (R Z4952 u12 12) u22 22) u76 76) u87 87),Z1490⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z1992,Z3176,(R Z5213 u22 22)⟩,⟨(R Z773 u111 111),(R u107 Z2270 107),Z3682,(R Z7060 u16 16)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R u113 Z2521 113),(R Z4272 u84 84),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1589,(R u127 Z2818 127),(R (R (R Z4971 u12 12) u76 76) u87 87),Z1589⟩⟩,⟨⟨Z341,Z2081,(R u127 Z3293 127),(R Z5367 u84 84)⟩,⟨(R Z906 u22 22),(R u109 Z2325 109),Z3760,(R Z7370 u16 16)⟩,⟨(R u90 Z1341 90),(R u113 Z2616 113),Z4500,(R u90 Z1341 90)⟩,⟨(R (R Z1673 u88 88) u94 94),(R u49 Z2902 49),(R (R Z5000 u12 12) u76 76),(R (R Z1673 u88 88) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u107 Z1815 107),Z2999,(R (R Z5027 u12 12) u76 76)⟩,⟨(R u107 Z551 107),Z2204,Z3464,Z5660⟩,⟨(R Z1065 u22 22),(R u45 (R u43 Z2383 43) 45),Z3876,(R Z7488 u64 64)⟩,⟨Z1422,(R u113 Z2714 113),(R (R Z4935 u12 12) u76 76),Z1422⟩⟩,⟨⟨(R u1 Z100 1),Z1949,Z3101,(R (R Z5048 u12 12) u76 76)⟩,⟨(R u78 Z699 78),(R u107 Z2238 107),Z3602,(R Z6771 u16 16)⟩,⟨(R u24 Z1154 24),(R u49 Z2495 49),(R (R Z4100 u12 12) u76 76),(R Z7711 u64 64)⟩,⟨(R Z1515 u94 94),Z2774,(R (R (R Z4957 u12 12) u22 22) u76 76),(R Z1515 u94 94)⟩⟩,⟨⟨(R u65 Z239 65),Z2012,(R Z3206 u94 94),Z5263⟩,⟨Z813,(R u107 Z2276 107),Z3707,(R Z7180 u16 16)⟩,⟨(R Z1279 u26 26),(R u113 Z2549 113),(R Z4304 u84 84),(R Z1279 u26 26)⟩,⟨Z1604,(R u127 Z2830 127),(R (R (R Z4975 u12 12) u76 76) u87 87),Z1604⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z2092,(R u127 Z3298 127),(R Z5386 u84 84)⟩,⟨Z959,(R u45 Z2330 45),Z3794,(R Z7374 u16 16)⟩,⟨(R u90 Z1348 90),Z2645,Z4636,(R u90 Z1348 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z2942,(R (R Z5005 u12 12) u76 76),(R u49 (R u1 Z1688 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1853,(R u127 (R u107 Z3037 107) 127),(R (R Z5033 u12 12) u76 76)⟩,⟨(R u107 Z558 107),(R u43 Z2214 43),Z3491,Z5743⟩,⟨(R Z1089 u87 87),(R (R Z2457 u16 16) u40 40),(R (R Z4056 u12 12) u76 76),Z7496⟩,⟨Z1446,(R u113 Z2725 113),(R (R (R Z4942 u12 12) u76 76) u84 84),Z1446⟩⟩,⟨⟨(R u65 Z117 65),(R Z1967 u40 40),(R u45 Z3115 45),(R (R Z5054 u12 12) u76 76)⟩,⟨(R (R u78 Z722 78) u94 94),Z2242,Z3633,Z6795⟩,⟨Z1164,(R u113 Z2507 113),(R (R Z4106 u12 12) u76 76),(R (R Z7807 u40 40) u64 64)⟩,⟨(R (R Z1541 u22 22) u26 26),Z2779,(R (R (R Z4961 u12 12) u22 22) u76 76),(R (R Z1541 u22 22) u26 26)⟩⟩,⟨⟨(R u78 Z290 78),(R Z2021 u40 40),(R u127 Z3255 127),Z5303⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2309 45),Z3716,(R Z7318 u16 16)⟩,⟨(R u90 Z1286 90),(R u113 Z2554 113),(R Z4338 u22 22),(R u90 Z1286 90)⟩,⟨(R u127 Z1614 127),(R (R Z2861 u40 40) u64 64),(R (R Z4992 u12 12) u76 76),(R u127 Z1614 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z2100 u72 72),Z3304,(R Z5413 u84 84)⟩,⟨(R (R Z985 u84 84) u87 87),(R u45 Z2335 45),Z3854,(R (R Z7397 u16 16) u64 64)⟩,⟨(R (R u90 Z1359 90) u94 94),Z2662,(R (R (R Z4921 u12 12) u76 76) u84 84),(R (R u90 Z1359 90) u94 94)⟩,⟨Z1731,(R u90 Z2976 90),(R (R Z5009 u12 12) u76 76),Z1731⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1863 u40 40),(R u107 Z3045 107),(R (R Z5038 u12 12) u76 76)⟩,⟨(R u45 Z634 45),(R u43 Z2222 43),Z3521,(R Z6262 u16 16)⟩,⟨Z1128,Z2479,(R (R Z4074 u12 12) u76 76),Z7541⟩,⟨Z1468,Z2748,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1468⟩⟩,⟨⟨Z139,Z1981,(R u127 (R u109 Z3143 109) 127),(R Z5200 u84 84)⟩,⟨(R Z747 u16 16),(R u43 Z2247 43),Z3672,(R Z6862 u64 64)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R u113 Z2513 113),(R (R Z4258 u84 84) u87 87),(R Z7848 u64 64)⟩,⟨Z1578,Z2784,(R (R (R Z4967 u12 12) u76 76) u87 87),Z1578⟩⟩,⟨⟨(R u8 Z308 8),(R Z2044 u111 111),(R u127 (R Z3262 u111 111) 127),(R (R Z5338 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2315 109),Z3735,(R Z7324 u16 16)⟩,⟨Z1306,(R u49 Z2578 49),Z4484,Z1306⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z2888 u88 88),(R (R Z4996 u12 12) u76 76),(R (R Z1648 u16 16) u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R u109 (R u107 Z2129 107) 109),Z3310,(R Z5474 u22 22)⟩,⟨Z993,(R u109 Z2358 109),Z3861,(R Z7410 u64 64)⟩,⟨Z1384,(R Z2677 u84 84),(R (R Z4926 u12 12) u76 76),Z1384⟩,⟨Z1768,(R u90 Z2985 90),(R (R Z5015 u12 12) u76 76),Z1768⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12706 ok12706)
