import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s38743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440913) (lf 747675607495917582) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1335372) (lf 8560118009296671146032) (lf 88859811120682653817520134)) (node (lf 35738356260921) (lf 8855392002071987912728) (lf 35738356260921) (lf 35738356260921)) (node (lf 1585320401457348688) (lf 100064014827574) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605864921497911300) (lf 3211591) (lf 97868346441776) (lf 79791760605864921497911300)) (node (lf 102815948431499) (lf 123158389522528) (lf 1062953972912341052) (lf 102815948431499)) (node (lf 128106595147973) (lf 927828392710619166) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 8855446071655795523656) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3457393) (lf 8707610890496253411364) (lf 1187857)) (node (lf 11216124835161333661712) (lf 7822239221555506102288) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53331750412361) (lf 1080956278002286632) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995278) (lf 950356289538883622) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715094462601) (lf 1080971123154092056) (lf 8560081975002093977638) (lf 101715094462601)) (node (lf 35737953558569) (lf 94568200896536) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 116561118134336) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 747672308961034248) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204363) (lf 3440927) (lf 9003056021156922195982) (lf 1204363)) (node (lf 31339370061863) (lf 1597566) (lf 8781505959779352690736) (lf 31339370061863)) (node (lf 140750441922736) (lf 756691606870229022) (lf 140750441922736) (lf 140750441922736)) (node (lf 1876163) (lf 102262635069498) (lf 1876163) (lf 1876163))) (node (node (lf 110512261243017) (lf 3539279) (lf 129754318340146) (lf 110512261243017)) (node (lf 11879686315) (lf 684626316250775568) (lf 1099008059235991612) (lf 11879686315)) (node (lf 8560226109437932765320) (lf 116559507521576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 1008922872817385556) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14026940553) (lf 3219847) (lf 7674638258362913259556) (lf 14026940553)) (node (lf 106114751733905) (lf 864770301345923088) (lf 106114751733905) (lf 106114751733905)) (node (lf 101553901283135817486237712) (lf 819749698234925100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 116011227922492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302683) (lf 878307491057238046) (lf 1098969576328626214) (lf 1302683)) (node (lf 105565532897432) (lf 113259898847256) (lf 105565532897432) (lf 105565532897432)) (node (lf 8120967257) (lf 983116) (lf 8120967257) (lf 8120967257)) (node (lf 113643491687329514818043960) (lf 8707655911099364409352) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 101166076067876) (lf 13221568645)) (node (lf 89464347826477860678582280) (lf 102265521111098) (lf 1153051258790969392) (lf 89464347826477860678582280)) (node (lf 125908377215173) (lf 116558836432926) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 900825483691229248) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611021451) (lf 3318163) (lf 15972810812) (lf 11611021451)) (node (lf 16040583345) (lf 7084306408210998558736) (lf 8707908152260916215888) (lf 16040583345)) (node (lf 51132727140421) (lf 837761898123837480) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040960235) (lf 14966669354) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 878296495001272336) (lf 1044925280483246116) (lf 14295408787)) (node (lf 1089971177395601554) (lf 8855364976076177129488) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 696403) (lf 94566456328236) (lf 696403) (lf 696403)) (node (lf 141303419363537) (lf 78074452492296) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86441664369572064459407374) (lf 11544059948) (lf 8707655929791062081578) (lf 86441664369572064459407374)) (node (lf 855786745484361882) (lf 7379535382582227583000) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778315) (lf 1032312) (lf 778315) (lf 778315)) (node (lf 17181917428) (lf 140746615652360) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 10134560903) (lf 3178813) (lf 127554489745446) (lf 10134560903)) (node (lf 101716705222793) (lf 109964250038344) (lf 7674701319752812838968) (lf 101716705222793)) (node (lf 15503777927) (lf 7822257243650597011486) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 1080969472141819968) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956875) (lf 3391851) (lf 17181573200) (lf 9731956875)) (node (lf 1071961176731336846) (lf 774698308798349328) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858300615) (lf 927833887450169384) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429734148748914294828) (lf 15839518828) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 12282159251) (lf 107212048416784) (lf 1153035864822644772) (lf 12282159251)) (node (lf 105015777091735) (lf 711652309108768792) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 123157516910646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1990771) (lf 134149546344456) (lf 1990771) (lf 1990771))) (node (node (lf 10773096719422698307588) (lf 94568939716652) (lf 1153025969620500522) (lf 10773096719422698307588)) (node (lf 34638576148511) (lf 7600959361861928157208) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 1008906378532192310) (lf 2056347) (lf 2056347)) (node (lf 3252619) (lf 90169483231246) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 1153014972625010702) (lf 155655)) (node (lf 15503532199) (lf 14228414548) (lf 1153022671488221232) (lf 15503532199)) (node (lf 11806208975238779568176) (lf 1008889887468552216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668568) (lf 8265006138411358617658) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 84122371432583) (lf 3424585) (lf 107763951239216) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 131954482593904) (lf 936856480001851452) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 1008893186406088734) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1008919572671742028) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 3195253) (lf 6789167521225479897124) (lf 44533509398537)) (node (lf 11879686289) (lf 819734305474789392) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412305) (lf 105564659515436) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192058063) (lf 1062965521945559082) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 828746454143238280) (lf 89620399243288) (lf 828753594928267302) (lf 828746454143238280)) (node (lf 66524279136297) (lf 774702703892070424) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023647) (lf 12885934144) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 8781397851398063046664) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597587) (lf 3178789) (lf 9932603412) (lf 1597587)) (node (lf 57728185999399) (lf 107214598144054) (lf 1153029268558086192) (lf 57728185999399)) (node (lf 565315) (lf 7379472335485979164702) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 927843785873408058) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399558) (lf 3424597) (lf 104465953177656) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 86871082516496) (lf 8560226103384309628990) (lf 11879686309)) (node (lf 1663051) (lf 11275321384) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 14161084424) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3422724115) (lf 3408255) (lf 9002803831672416895012) (lf 3422724115)) (node (lf 8855301943827363070096) (lf 7822320286348798918672) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132506252353743) (lf 7600896322462261133356) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 129756532932668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579283) (lf 1008913529518686238) (lf 8707718977986822127654) (lf 10671579283)) (node (lf 1531963) (lf 10201530392) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 131955220676686) (lf 8120901657) (lf 8120901657)) (node (lf 8523833459) (lf 8560090965708674318344) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11074183301) (lf 3326251) (lf 114360215797796) (lf 11074183301)) (node (lf 101716705222823) (lf 1080971125838446656) (lf 1062947375842558002) (lf 101716705222823)) (node (lf 1026930679425286276) (lf 10604232734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 927847081589702720) (lf 7315693605) (lf 7315693605))) (node (node (lf 1417361) (lf 3473761) (lf 114361960628286) (lf 1417361)) (node (lf 16040419495) (lf 7822176171160722800656) (lf 8781713142954398154832) (lf 16040419495)) (node (lf 12249052440094493458500) (lf 7822284270745919422504) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846282987) (lf 14966734898) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408773) (lf 13087408144) (lf 7231979450987862016036) (lf 14295408773)) (node (lf 31339772796967) (lf 8855446040869469945872) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 954857687056285740) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 90169080578056) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 999903581552459926) (lf 837764093187670060) (lf 828755793951522858) (lf 999903581552459926)) (node (lf 1126002723126591642) (lf 8264979098121896673304) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007691) (lf 8264979114614571089974) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902529118) (lf 8707718961494147710984) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 96768432144426) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 131954482479180) (lf 8560226100085774745656) (lf 8560118009301034123428)) (node (lf 57729796874311) (lf 837756400565698590) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1008916274136842312) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431687) (lf 3244397) (lf 17181769832) (lf 113809185431687)) (node (lf 26941055115281) (lf 105562780467216) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405666967695) (lf 92367030419496) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 2097247) (lf 16175177957) (lf 16175177957))) (node (node (lf 6715326495144419672198) (lf 878296495538143256) (lf 1153049058962374692) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 711652312464211992) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 105565599039546) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 6493992579054663139336) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348923200854310916) (lf 12215148598) (lf 8560226092389193351210) (lf 10773348923200854310916)) (node (lf 106115691405495) (lf 900803496411463704) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 8265069186607118663734) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 101164599672846) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 7674674275065304383502) (lf 1138821)) (node (lf 15503646887) (lf 15033983072) (lf 1044931877553012784) (lf 15503646887)) (node (lf 1441187618913452080) (lf 83571340410904) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942181) (lf 900822185156345914) (lf 942181) (lf 942181))) (node (node (lf 110511187370119) (lf 3440973) (lf 130853695766576) (lf 110511187370119)) (node (lf 59926672416811) (lf 6198790635077291409424) (lf 1044949469739221052) (lf 59926672416811)) (node (lf 119310502109321) (lf 94569274638376) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454227529) (lf 131949449314380) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10035389090457605750792) (lf 3375481) (lf 7674611236765148987428) (lf 10035389090457605750792)) (node (lf 16174686377) (lf 7822257235954015617040) (lf 16174686377) (lf 16174686377)) (node (lf 44535388905489) (lf 116559775957036) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040911055) (lf 1004407182319927344) (lf 16040911055) (lf 16040911055))) (node (node (lf 972878684850667656) (lf 878296495940796446) (lf 8707691956389057855526) (lf 972878684850667656)) (node (lf 66524816023577) (lf 8855211858086892765208) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023575) (lf 123158724870216) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 7231889363602151653384) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 855765297222090772) (lf 2483101701)) (node (lf 57727649128485) (lf 1080971125167358006) (lf 9002947953457562779696) (lf 57727649128485)) (node (lf 1630403) (lf 774706005379743774) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 954865383637680186) (lf 1925283) (lf 1925283))) (node (node (lf 1171595) (lf 3408215) (lf 129754720993336) (lf 1171595)) (node (lf 11879669927) (lf 7379409277394614468624) (lf 9003056047545201262654) (lf 11879669927)) (node (lf 7181295691) (lf 819747499614322728) (lf 7181295691) (lf 7181295691)) (node (lf 8855486620552901755048) (lf 116007604027400) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013723795) (lf 3539327) (lf 7010591500505180471332) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 900799098767605776) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085524113) (lf 837764097147093036) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312604388730732592) (lf 1062965523287736382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627467) (lf 107212987940894) (lf 8781695105466144456742) (lf 12550627467)) (node (lf 33539064487979) (lf 819738700165857304) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 131955623329876) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 8707691939896383438856) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 17181212708) (lf 1006706695)) (node (lf 128105521160359) (lf 927851487487967304) (lf 1153049059901898802) (lf 128105521160359)) (node (lf 6912860231) (lf 7600878300367170224158) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 105561572606016) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204107) (lf 3162467) (lf 17181425726) (lf 17043571204107)) (node (lf 12819161231) (lf 756683910691487760) (lf 8781713156148537688168) (lf 12819161231)) (node (lf 1695823) (lf 864783495888109608) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 1826876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691192343) (lf 900827137522073616) (lf 9002866882067200196644) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 79173293899792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 1080958477025542188) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 97865662087176) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 303139) (lf 94568939356204) (lf 882798990016872490) (lf 303139)) (node (lf 173727132655660) (lf 7379562404179991855128) (lf 173727132655660) (lf 173727132655660)) (node (lf 1827019) (lf 7600923349557583544374) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 8560172030501967134728) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 104465013653546) (lf 7305658333200028598407)) (node (lf 8560118009301034107016) (lf 1008919579315667022) (lf 8707908139066776682552) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 8855301933377975222302) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 8265069196502723313736) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480971) (lf 3162479) (lf 17181868148) (lf 10671480971)) (node (lf 62125695672337) (lf 116557896908816) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297806) (lf 927833890268758056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 950356289404665892) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330428896601853558792) (lf 878301993096364056) (lf 6494019617145101828134) (lf 10330428896601853558792)) (node (lf 135802505322663) (lf 7379454317788934766616) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 116560715481146) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 7231862342004387381256) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284316102818) (lf 12482797626) (lf 9003056036550084984874) (lf 1026915284316102818)) (node (lf 106115691372703) (lf 1080947480969445400) (lf 106115691372703) (lf 106115691372703)) (node (lf 778271) (lf 8855392018564662329398) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 127552879132686) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3490073) (lf 1062927584633257998) (lf 1138823)) (node (lf 26940786663461) (lf 1335416) (lf 140749300006960) (lf 26940786663461)) (node (lf 141300197695665) (lf 756691603917439006) (lf 141300197695665) (lf 141300197695665)) (node (lf 106994141370981130044981282) (lf 900822188109135930) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111941) (lf 3408207) (lf 11945869362) (lf 110512261111941)) (node (lf 33538393350181) (lf 7084234350616960499728) (lf 1062977062656868412) (lf 33538393350181)) (node (lf 128107132035209) (lf 105564391079976) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 954876378753957966) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14026940559) (lf 3473785) (lf 1153014974101405732) (lf 14026940559)) (node (lf 106114751766697) (lf 7379562399781945344016) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192777) (lf 11543756844) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 1044951123838697520) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080595979) (lf 13087522846) (lf 936839987327369254) (lf 2080595979)) (node (lf 101717107875993) (lf 102264782405656) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385289) (lf 13825065036) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 1153014972222357512) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 91270471270436) (lf 4630814725)) (node (lf 31339370061833) (lf 878307492936286266) (lf 9003056039848619868208) (lf 31339370061833)) (node (lf 55531042086981) (lf 105563719991326) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 1008908579568877626) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3539287) (lf 13153894460) (lf 11476787339)) (node (lf 12819243175) (lf 711647914015047696) (lf 1153035866970128452) (lf 12819243175)) (node (lf 15772246155) (lf 7822257249148155150376) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 14966620196) (lf 7449976939) (lf 7449976939))) (node (node (lf 46730922074131) (lf 878294295977984016) (lf 1153022670682914852) (lf 46730922074131)) (node (lf 133602945163411) (lf 79172890886160) (lf 133602945163411) (lf 133602945163411)) (node (lf 1008921229322158224) (lf 927836086473424940) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507192107185) (lf 1071984268823871592) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960965571011592206) (lf 954870334661230632) (lf 7010555475006696325162) (lf 10551960965571011592206)) (node (lf 32439015923739) (lf 8855256894083166552088) (lf 32439015923739) (lf 32439015923739)) (node (lf 761939) (lf 15033368672) (lf 761939) (lf 761939)) (node (lf 17249034485) (lf 1044909887320457224) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 11140562982) (lf 4764852231)) (node (lf 128104984289445) (lf 1080973874818842696) (lf 1071957873766400056) (lf 128104984289445)) (node (lf 15503794375) (lf 7084387480700872769566) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 8265096213702441074752) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789794823) (lf 3342691) (lf 127557308317776) (lf 43432789794823)) (node (lf 855780697633505422) (lf 774698305845559312) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100948774286038799349235726) (lf 8265042157312772997160) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 14966980688) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671562903) (lf 79172890550288) (lf 8707745998485074772004) (lf 10671562903)) (node (lf 101717107957927) (lf 6715326495137909162008) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 109963377180726) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 107761266884616) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351843) (lf 1008900885470511148) (lf 1098971775351881770) (lf 1351843)) (node (lf 69823350956091) (lf 8855301930079440338968) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 8265042165009354391606) (lf 2056403) (lf 2056403)) (node (lf 141303419248833) (lf 1153035862943596552) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 129753781469226) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 116561319755860) (lf 1153051259327840312) (lf 90068884532266470469812234)) (node (lf 99135754527523827993837576) (lf 1008893184392658974) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 8265096218100487585864) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 3342703) (lf 747687702123823140) (lf 113810124955783)) (node (lf 62126769446929) (lf 9664708624) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523156041) (lf 8855446054063609479208) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 950363985986175012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573028832560988168) (lf 107212584878104) (lf 1153014974235623462) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 8264898033328603856920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827033) (lf 12483280954) (lf 1827033) (lf 1827033)) (node (lf 1675403390463279188) (lf 1153011673687425032) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1368103) (lf 13422362659) (lf 1153052357899960362) (lf 1368103)) (node (lf 12819325087) (lf 8855364980474223640600) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 1008906380142968886) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 6272631653468280750094) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3457297) (lf 7674593210272011567118) (lf 90117)) (node (lf 10847144912192639614982) (lf 1597516) (lf 8707691961886615994416) (lf 10847144912192639614982)) (node (lf 35738356260913) (lf 954846691940007960) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401457315920) (lf 7379562422871689527354) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79791760605869319544422404) (lf 3293511) (lf 101166881374256) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 123156242088032) (lf 1071961172301299772) (lf 129205167038635)) (node (lf 110514274869385) (lf 954849990474891294) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1008916276150272072) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854089) (lf 3482023) (lf 8781397866791225835556) (lf 26939175854089)) (node (lf 11216124835161333628944) (lf 8264961079325340647440) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62127843434569) (lf 92367433433128) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584177088541573198) (lf 1004399485335765034) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 101715094446217) (lf 89620399194136) (lf 8707655927592038826022) (lf 101715094446217)) (node (lf 35737953558553) (lf 6715389545532692463640) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 123158187999296) (lf 2023635) (lf 2023635)) (node (lf 8121147507) (lf 7010510420318724866056) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1335435) (lf 3473695) (lf 91269397528596) (lf 1335435)) (node (lf 26940786663433) (lf 837769597188259894) (lf 9002866888664269963312) (lf 26940786663433)) (node (lf 1153027620231119024) (lf 94568603549726) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876131) (lf 102263037722682) (lf 1876131) (lf 1876131))) (node (node (lf 6198790635083801870468) (lf 3244369) (lf 130853829984306) (lf 6198790635083801870468)) (node (lf 130304007577771) (lf 684626316653428752) (lf 140753326932028) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 123156577386536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 1080980467258097748) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14027202705) (lf 3416479) (lf 8560081973902582349860) (lf 14027202705)) (node (lf 132504104607913) (lf 864770301748576272) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573321) (lf 819749698637578284) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 116011630624828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269907) (lf 900827138461597726) (lf 140748628918310) (lf 1269907)) (node (lf 101717040758936) (lf 116558433779736) (lf 101717040758936) (lf 101717040758936)) (node (lf 6510288921) (lf 1032268) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543862660726840) (lf 1153018270757289992) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1220741) (lf 3195179) (lf 11006345252) (lf 1220741)) (node (lf 97318121824421) (lf 102265521160250) (lf 1153052358302613552) (lf 97318121824421)) (node (lf 117111478853765) (lf 123155906297886) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 7822320312737077985344) (lf 7047258149) (lf 7047258149))) (node (node (lf 1417355) (lf 3375457) (lf 16375513148) (lf 1417355)) (node (lf 16040468623) (lf 7379454313390888255504) (lf 8781695128555888640080) (lf 16040468623)) (node (lf 59928820162629) (lf 7379562412976084877352) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 14161412144) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876933) (lf 9663963152) (lf 1062939679261163556) (lf 10268876933)) (node (lf 1089973376418857106) (lf 927820696129224720) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1745107) (lf 927836089292013612) (lf 1745107) (lf 1745107)) (node (lf 132507191877809) (lf 6789041405042750504968) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 105014032031887) (lf 13087637548) (lf 9002803834970951778346) (lf 105014032031887)) (node (lf 1126004372998078634) (lf 837753098675372056) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 680011) (lf 7084387493895012302902) (lf 680011) (lf 680011)) (node (lf 17181917420) (lf 7231979435594699227144) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 11208302727) (lf 3195197) (lf 129753513033766) (lf 11208302727)) (node (lf 128105521225897) (lf 113262784528460) (lf 8707718987882426777656) (lf 128105521225897)) (node (lf 8486430125394151096454) (lf 8264979101420431556638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 105561572966464) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431691) (lf 3457387) (lf 129757942218856) (lf 113809185431691)) (node (lf 1071961176328683662) (lf 774698309201002512) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967755) (lf 954855485617045544) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177963) (lf 15973736558) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671546503) (lf 878288798956634136) (lf 8707908128071660404772) (lf 10671546503)) (node (lf 135802505339063) (lf 7822131139562495524888) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 131953610063926) (lf 729159) (lf 729159)) (node (lf 7986913395) (lf 17180983304) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348923201055662114) (lf 107213927415852) (lf 7674728333653995716650) (lf 10773348923201055662114)) (node (lf 69823216705591) (lf 7822320290746845429784) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126021966727823514) (lf 100063611813942) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3260675) (lf 93468018163726) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 6789194530728616263694) (lf 155659)) (node (lf 100616656707719) (lf 14228676692) (lf 855780690384879664) (lf 100616656707719)) (node (lf 1441187619047702584) (lf 1008889887871205400) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589668560) (lf 8855301948771138011194) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 92918464454791) (lf 3457353) (lf 114361021104176) (lf 92918464454791)) (node (lf 1417261) (lf 10939777144) (lf 1044942872669356092) (lf 1417261)) (node (lf 119311039013061) (lf 1080950780041494558) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642343) (lf 1080977167783411788) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1225023080250851336) (lf 3277173) (lf 765702100633337892) (lf 1225023080250851336)) (node (lf 16174686381) (lf 7084387473004291375120) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434513) (lf 109962706092076) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 116010288382000) (lf 16175194343) (lf 16175194343))) (node (node (lf 972861642219094152) (lf 83571339976728) (lf 7010591501604692099110) (lf 972861642219094152)) (node (lf 66524279136281) (lf 7600833261072361553944) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826967) (lf 13422395464) (lf 1826967) (lf 1826967)) (node (lf 8523800691) (lf 6494019600652427411464) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 129752305074196) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 954870335600754742) (lf 8560226095687728234544) (lf 57727112241161)) (node (lf 581699) (lf 774706002426953758) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 927843786276061242) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793767399556) (lf 3473749) (lf 107764488110136) (lf 7379454317793767399556)) (node (lf 15906250925) (lf 6715326490739862650896) (lf 1153035866567475262) (lf 15906250925)) (node (lf 5302231115) (lf 6863008542915004121128) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 14966390792) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10134659219) (lf 3441023) (lf 1153018272636338212) (lf 10134659219)) (node (lf 1466419) (lf 8265042144118633463824) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 8264979109117012951084) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 17181597756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671579275) (lf 1080971123556745246) (lf 8781505954281794551846) (lf 10671579275)) (node (lf 34638710399027) (lf 10201579544) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272277) (lf 13825409102) (lf 15101272277) (lf 15101272277)) (node (lf 8523833451) (lf 828737102253850632) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13221666949) (lf 3178801) (lf 127554355527716) (lf 13221666949)) (node (lf 97318121824393) (lf 105564055994432) (lf 8707718984583891894322) (lf 97318121824393)) (node (lf 1026937276495052932) (lf 6863008537417445982238) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 954868679756578880) (lf 7852564549) (lf 7852564549))) (node (node (lf 1417349) (lf 3490145) (lf 127556100358206) (lf 1417349)) (node (lf 12819193999) (lf 8264898028930557345808) (lf 9003074071839315427408) (lf 12819193999)) (node (lf 12249124497688531386436) (lf 8265006128515753967656) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943819) (lf 14161477688) (lf 16040943819) (lf 16040943819))) (node (node (lf 954846693886673028) (lf 878301992559493136) (lf 8560145024297365651492) (lf 954846693886673028)) (node (lf 34638441930791) (lf 1008885489422041104) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 954857687458938924) (lf 1744981) (lf 1744981)) (node (lf 141303419347153) (lf 91268592222216) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 999903581552459918) (lf 878304193461829676) (lf 7010591503803715354666) (lf 999903581552459918)) (node (lf 9224227823600260169882) (lf 8855274908481676066840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 8855274924974350483510) (lf 614427) (lf 614427)) (node (lf 14093884496544902398014) (lf 8781505937789120135176) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 97867943788586) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 10939727948) (lf 8707800052675719594040) (lf 8560081976655523119240)) (node (lf 57729259986953) (lf 7600923336363444011038) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1080973869248512072) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671497359) (lf 3260781) (lf 130857722298476) (lf 10671497359)) (node (lf 62125695672361) (lf 109960827043856) (lf 62125695672361) (lf 62125695672361)) (node (lf 113813078204559) (lf 92367433072680) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823917) (lf 2097375) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 10939990040) (lf 8781713118765142343716) (lf 1253401)) (node (lf 100617327796375) (lf 92369177608216) (lf 100617327796375) (lf 100617327796375)) (node (lf 679959) (lf 109963645616186) (lf 679959) (lf 679959)) (node (lf 16577880243) (lf 6789140484234552836104) (lf 16577880243) (lf 16577880243))) (node (node (lf 95119098552453) (lf 13087719478) (lf 8707800044979138199594) (lf 95119098552453)) (node (lf 12953575611) (lf 900803496814116888) (lf 12953575611) (lf 12953575611)) (node (lf 794719) (lf 927841586850152502) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 9529950222) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 8707691943194918322190) (lf 1204357)) (node (lf 15503515783) (lf 16107462768) (lf 1062946276330930224) (lf 15503515783)) (node (lf 106115691389105) (lf 92369580261406) (lf 106115691389105) (lf 106115691389105)) (node (lf 876647) (lf 7822320309438543102010) (lf 876647) (lf 876647))) (node (node (lf 110512261111943) (lf 3457357) (lf 134152230699056) (lf 110512261111943)) (node (lf 33538124898341) (lf 83572547584016) (lf 1062963868517138492) (lf 33538124898341)) (node (lf 128106595131529) (lf 7084324435803647606824) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 131949851967564) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1225023082331250696) (lf 3408249) (lf 8560054952304818077732) (lf 1225023082331250696)) (node (lf 12953460881) (lf 8264979093723850162192) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192781) (lf 123156845821996) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796814) (lf 950367285326413872) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 972878684850651272) (lf 10603487262) (lf 1153022670817132582) (lf 972878684850651272)) (node (lf 66524279021593) (lf 774702706844860440) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076798002143725928598) (lf 131954818023496) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577781943) (lf 7674611221371986198536) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 1044916484390223892) (lf 4630585349)) (node (lf 31338833158153) (lf 107214598504502) (lf 1153035865627951152) (lf 31338833158153)) (node (lf 1663171) (lf 774706005782396958) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 954865384040333370) (lf 1990851) (lf 1990851))) (node (node (lf 1269899) (lf 3424599) (lf 130854232637496) (lf 1269899)) (node (lf 12819243179) (lf 711647911062257680) (lf 8781713133058793504830) (lf 12819243179)) (node (lf 5302214667) (lf 7084387486198430908456) (lf 5302214667) (lf 5302214667)) (node (lf 1049465172316979368) (lf 140751649439752) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013756563) (lf 13087260707) (lf 7674674287159932289060) (lf 12013756563)) (node (lf 11289920815357025861650) (lf 927820693310636048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178546321) (lf 900814488574951468) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 1071972722542493758) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269909) (lf 13087604776) (lf 1153049059096592422) (lf 1269909)) (node (lf 33539064487963) (lf 7600878297068635340824) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272217) (lf 14228062292) (lf 15101272217) (lf 15101272217)) (node (lf 2056379) (lf 855758700152324104) (lf 2056379) (lf 2056379)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 93469628776486) (lf 2617319431)) (node (lf 128104447402121) (lf 1008916274136809507) (lf 855785088431390776) (lf 128104447402121)) (node (lf 5302181895) (lf 8264961087021922041886) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 7822347334334842257472) (lf 16443580645) (lf 16443580645))) (node (node (lf 17043571204103) (lf 3195235) (lf 114362363281476) (lf 17043571204103)) (node (lf 16040583335) (lf 94567664025616) (lf 1153052362060709992) (lf 16040583335)) (node (lf 61028331806735) (lf 900812289551695912) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 14161526846) (lf 1941613) (lf 1941613))) (node (node (lf 2080563219) (lf 107212048007184) (lf 1153025969217847332) (lf 2080563219)) (node (lf 93696104703966975552176150) (lf 6198817661073102192664) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 94566456688684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 101164197019656) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 319523) (lf 107213927055404) (lf 936842186350624810) (lf 319523)) (node (lf 1564735) (lf 864774696439644184) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 864791192066850870) (lf 2056415) (lf 2056415)) (node (lf 17248952545) (lf 8707745983091911983112) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122313) (lf 3506497) (lf 107763548586026) (lf 1122313)) (node (lf 10994520700901422022666) (lf 1080977171206242382) (lf 1153049060304551992) (lf 10994520700901422022666)) (node (lf 57729796874249) (lf 864777998329970718) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 8855365006862502707272) (lf 6912794663) (lf 6912794663))) (node (node (lf 113810124955787) (lf 3211631) (lf 6272640672762163413028) (lf 113810124955787)) (node (lf 35737416572945) (lf 123154966773776) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125265038) (lf 8265096200508301541416) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1004399484933111844) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 864780748853870616) (lf 765703200144965670) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 756688305382555672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 123157785346106) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 8560027915313891016712) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 8412490009117514285188) (lf 13087752250) (lf 1153049059365027882) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 83570937397272) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 954863184614424630) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 129751902421006) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 1071934784022216718) (lf 1204359)) (node (lf 31338833174565) (lf 983107) (lf 7674701315354766327856) (lf 31338833174565)) (node (lf 106115624272048) (lf 7600815249972386922526) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892581) (lf 927843783054819386) (lf 1892581) (lf 1892581))) (node (node (lf 92919001391241) (lf 3440975) (lf 104465550524466) (lf 92919001391241)) (node (lf 59926672416805) (lf 7379382255796850196496) (lf 1099005860212703292) (lf 59926672416805)) (node (lf 128107668906121) (lf 109962437656616) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820840) (lf 954876379156611150) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 114908697059465) (lf 3506553) (lf 6789194542823244169252) (lf 114908697059465)) (node (lf 132503030833321) (lf 864770298393133072) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750363153) (lf 6863008545114027376684) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946225) (lf 1062965522348212272) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3959676955) (lf 819744752982736926) (lf 1044926379994873894) (lf 3959676955)) (node (lf 106115288604825) (lf 105563317338136) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120901717) (lf 14227767372) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 6789194527430081380360) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1122437) (lf 3309863) (lf 93469494558756) (lf 1122437)) (node (lf 57728186064937) (lf 954870335869190202) (lf 1153049059767681072) (lf 57728186064937)) (node (lf 46734412128261) (lf 109961766567966) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 1080966173204283450) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3359067) (lf 13959299132) (lf 11476885643)) (node (lf 11879637135) (lf 711647914417700880) (lf 8707908145663846449220) (lf 11879637135)) (node (lf 1053955576127045770) (lf 8264979106917989695528) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 14161330214) (lf 7315742763) (lf 7315742763))) (node (node (lf 1243006692703223812) (lf 774698303698001936) (lf 855774093315112996) (lf 1243006692703223812)) (node (lf 133603213598867) (lf 79173293539344) (lf 133603213598867) (lf 133603213598867)) (node (lf 1080978823360086160) (lf 1008900880974053420) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419363561) (lf 1099005860212703315) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960982613777399830) (lf 1008913530189774888) (lf 7231916403891613597738) (lf 10551960982613777399830)) (node (lf 94905178124557991190806554) (lf 819738703118647320) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761931) (lf 15033417824) (lf 761931) (lf 761931)) (node (lf 17249034477) (lf 1062924286098374664) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 104464745218086) (lf 2617434119)) (node (lf 101716168319113) (lf 109959216431139) (lf 1098979471933276216) (lf 101716168319113)) (node (lf 13490512007) (lf 7379535385880762466334) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 954868682575216704) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961376916589078724614) (lf 3211625) (lf 129756331606096) (lf 9961376916589078724614)) (node (lf 1071961176731369638) (lf 7600833256674315042832) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929465358) (lf 8855337967672552390696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144620) (lf 15570108499) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10268893319) (lf 89619862323216) (lf 1153029267752779812) (lf 10268893319)) (node (lf 101717107957911) (lf 6862900447727854010392) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070630109380) (lf 12214435894) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445818464107209818288) (lf 114358336749576) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1368227) (lf 1008913530458210348) (lf 140748897353770) (lf 1368227)) (node (lf 35738356211743) (lf 864774699392434200) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 8855337975369133785142) (lf 1728667) (lf 1728667)) (node (lf 141303352131776) (lf 8707908112678497615880) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 130853293113386) (lf 40133852274697)) (node (lf 12550774955) (lf 116561319805012) (lf 1153052358839484472) (lf 12550774955)) (node (lf 99135754527527676485877768) (lf 1080950779504328734) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 8855392028460266979400) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706439) (lf 3375473) (lf 7010510435711887654948) (lf 13892706439)) (node (lf 11215908654132547092496) (lf 6863008529720864587792) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412365) (lf 1008898683561574440) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 950373881590972452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330573028832560971784) (lf 927831143637172248) (lf 6789194543922755797030) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 8855193843688383250456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777863) (lf 109964048269376) (lf 1777863) (lf 1777863)) (node (lf 16443662549) (lf 6272640657369000624136) (lf 16443662549) (lf 16443662549))) (node (node (lf 10846928731713944436742) (lf 13423108168) (lf 828759092486406192) (lf 10846928731713944436742)) (node (lf 12819292319) (lf 927825094175735832) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 1008906380545622070) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 738668408241160206) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 765690006005432334) (lf 155653)) (node (lf 12282306727) (lf 13825761358) (lf 8781478938181588418608) (lf 12282306727)) (node (lf 35738356228145) (lf 954846692342661144) (lf 35738356228145) (lf 35738356228145)) (node (lf 1153045214564909264) (lf 864793388137316410) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 79791760605869320014209030) (lf 3375433) (lf 11811651632) (lf 79791760605869320014209030)) (node (lf 12550758539) (lf 123158389571680) (lf 1098982770468175932) (lf 12550758539)) (node (lf 128107132035271) (lf 8855446048566051340318) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 1080973870188331080) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 3506545) (lf 1153012775078117412) (lf 44531361898505)) (node (lf 11879686313) (lf 8855256889685120040976) (lf 11879686313) (lf 11879686313)) (node (lf 44535523123217) (lf 100067101294636) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503584176538450182222) (lf 122606955495466) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 119309428007061) (lf 107212585238552) (lf 1153018272770555942) (lf 119309428007061)) (node (lf 66524816023607) (lf 6862963498122637312024) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 131954281152576) (lf 1728663) (lf 1728663)) (node (lf 8523817079) (lf 8560036922513145774088) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 3490079) (lf 93468420816916) (lf 1597579)) (node (lf 57727649128487) (lf 878304194132918326) (lf 1153025970023153712) (lf 57727649128487)) (node (lf 140750441873584) (lf 6715389548831227346974) (lf 140750441873584) (lf 140750441873584)) (node (lf 1925351) (lf 7822347331036307374138) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3375445) (lf 17181327410) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 6198817656675055681552) (lf 7674728344649111994430) (lf 11611234469)) (node (lf 8560262142083443769480) (lf 131952670539816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 1080987064327864416) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 936845489248256136) (lf 3359103) (lf 8707655926492527198244) (lf 936845489248256136)) (node (lf 132503030800529) (lf 900799095412162576) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178595529) (lf 7379535393577343860780) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 122609505796156) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269899) (lf 107212987531294) (lf 7231979452087373643814) (lf 1269899)) (node (lf 864792845495894168) (lf 123155503644696) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120901705) (lf 116562057658446) (lf 8120901705) (lf 8120901705)) (node (lf 13872496542763149099064) (lf 801715504489578504) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1351813) (lf 3244331) (lf 104464611000356) (lf 1351813)) (node (lf 101716168335525) (lf 107214866989114) (lf 9002839868166017318962) (lf 101716168335525)) (node (lf 1026937276696404162) (lf 131951999451166) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852630117) (lf 8855337980866691924032) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187973) (lf 3408225) (lf 2097212) (lf 1187973)) (node (lf 12819194023) (lf 756683907336044560) (lf 9003056057440805912656) (lf 12819194023)) (node (lf 59929625468997) (lf 864783492532666408) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726091) (lf 14966718512) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295441557) (lf 10939924496) (lf 1071946878650122276) (lf 14295441557)) (node (lf 8929061901273685835922) (lf 8855391997673941401616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 927836089694666796) (lf 1728707) (lf 1728707)) (node (lf 141303419347177) (lf 639585917903945736) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 105014031999119) (lf 837764092583575587) (lf 1153018273038991402) (lf 105014031999119)) (node (lf 1126004372998078618) (lf 7600896311467144855576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007699) (lf 7379535399074901999670) (lf 1007699) (lf 1007699)) (node (lf 16779215084) (lf 7674701293364533772296) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 13355786375) (lf 3244349) (lf 130853024677926) (lf 13355786375)) (node (lf 128105521160329) (lf 116561319460940) (lf 8560172056890246201400) (lf 128105521160329)) (node (lf 1646665) (lf 8855274911780210950174) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 927851479636213832) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 3178861) (lf 130857453863016) (lf 87420906365063)) (node (lf 1450033) (lf 100065222246416) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 1008898681950797864) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873069) (lf 2097235) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282224791) (lf 756694357796782104) (lf 8781695104366632828964) (lf 12282224791)) (node (lf 101717107859607) (lf 8264852997332330070040) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 12214796342) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 6125057697579801018376) (lf 7852679219) (lf 7852679219))) (node (node (lf 88255274378863047984037892) (lf 94568939765804) (lf 8560172049193664806954) (lf 88255274378863047984037892)) (node (lf 69823216705567) (lf 8265042148516679974936) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 100064014467126) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 96766553096206) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 792711603769704462) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 15033720928) (lf 882802288551755824) (lf 127005875314855)) (node (lf 1441187619047702576) (lf 1080947481506611224) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 864793391090106426) (lf 843877) (lf 843877))) (node (node (lf 110510650499207) (lf 3375437) (lf 127555160834096) (lf 110510650499207)) (node (lf 26941055131685) (lf 13087260792) (lf 1062957271447273532) (lf 26941055131685)) (node (lf 128107132035269) (lf 1080950780444147742) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 1080987063388209228) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10035389090457605750792) (lf 3309941) (lf 7010528450110397169700) (lf 10035389090457605750792)) (node (lf 12953460905) (lf 7379535378184181071888) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395977) (lf 11543347244) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194319) (lf 122607358148656) (lf 16175194319) (lf 16175194319))) (node (node (lf 972878684850667668) (lf 107212585287704) (lf 7674674288259443916838) (lf 972878684850667668)) (node (lf 35737953443865) (lf 7822194189957278826520) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 113263120072776) (lf 2023623) (lf 2023623)) (node (lf 8523800679) (lf 765686707470549000) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1089541) (lf 3227941) (lf 17181081620) (lf 1089541)) (node (lf 31339370061861) (lf 1008913531129298998) (lf 8707800048277673082928) (lf 31339370061861)) (node (lf 614467) (lf 7600833264370896437278) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 8265096210403906191418) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3539285) (lf 114361557975096) (lf 1138699)) (node (lf 15906218149) (lf 6862900443329807499280) (lf 8707908142365311565886) (lf 15906218149)) (node (lf 7181279307) (lf 7379517376979811090472) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110461640) (lf 950356287525617672) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 3473791) (lf 7010564478907416199204) (lf 12013707411)) (node (lf 63225878470707) (lf 8855337954478412857360) (lf 63225878470707) (lf 63225878470707)) (node (lf 132505178595473) (lf 8855274919476792344620) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 950373883335802942) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550660251) (lf 89620801847326) (lf 9002866883166711824422) (lf 12550660251)) (node (lf 34638710399019) (lf 6863008534118911098904) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 13825458254) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 7010591485112017682440) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221798021) (lf 3211569) (lf 129753378816036) (lf 13221798021)) (node (lf 128104984289447) (lf 107215269642304) (lf 1153035865762168882) (lf 128104984289447)) (node (lf 1630279) (lf 7084369466302363254814) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1008911876090331200) (lf 7852564517) (lf 7852564517))) (node (node (lf 94567664795780) (lf 3514795) (lf 129755123646526) (lf 94567664795780)) (node (lf 16040583339) (lf 8855193839290336739344) (lf 9003083079038570184784) (lf 16040583339)) (node (lf 12249124504285802504266) (lf 8855301938875533361192) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943787) (lf 14966784056) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 878304191582781456) (lf 8707718976887310499876) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1008885489824694288) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1008900882987483180) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 93467615510536) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 999903581552427150) (lf 900814494413422636) (lf 1153022671085568042) (lf 999903581552427150)) (node (lf 35738222026797) (lf 837753101628162072) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007643) (lf 837769594302578742) (lf 1007643) (lf 1007643)) (node (lf 14093884496544365527102) (lf 1153025967338799112) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 101166478721066) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 13087211596) (lf 9002947957855609290808) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 7822284265248361283614) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 109959216463944) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 3309933) (lf 17181802604) (lf 113810124972175)) (node (lf 35737416605713) (lf 9664299024) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297862) (lf 7822347321140702724136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177901) (lf 950352990869733412) (lf 16175177901) (lf 16175177901))) (node (node (lf 13745439023113) (lf 13087473688) (lf 9003074047650059616292) (lf 13745439023113)) (node (lf 135801968418983) (lf 6862945483724127797272) (lf 135801968418983) (lf 135801968418983)) (node (lf 778263) (lf 12482871354) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 738665109706276872) (lf 16846315699) (lf 16846315699))) (node (node (lf 125905692598437) (lf 12482723875) (lf 1153035865225297962) (lf 125905692598437)) (node (lf 106115691405471) (lf 927825091357147160) (lf 106115691405471) (lf 106115691405471)) (node (lf 778319) (lf 927841587252805686) (lf 778319) (lf 778319)) (node (lf 3482023) (lf 104463134605326) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 882783596854083598) (lf 1335429)) (node (lf 8486322021408760414342) (lf 16107724912) (lf 1071953475719888944) (lf 8486322021408760414342)) (node (lf 141300197744825) (lf 7084306415907579953182) (lf 141300197744825) (lf 141300197744825)) (node (lf 942183) (lf 8265042167208377647162) (lf 942183) (lf 942183))) (node (node (lf 84122371432581) (lf 3490125) (lf 17181311024) (lf 84122371432581)) (node (lf 59926403964965) (lf 6715299469142098378768) (lf 1071971067906097212) (lf 59926403964965)) (node (lf 128107668971721) (lf 100066832859176) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642281) (lf 8456699980) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956873) (lf 3424633) (lf 8707628904894762926116) (lf 9731956873)) (node (lf 16174817457) (lf 837748703581650960) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395921) (lf 131952938975276) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974385) (lf 1004410480854859824) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 10940039198) (lf 855775192826740774) (lf 1269787)) (node (lf 106115288719529) (lf 774702707247513624) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 13422755912) (lf 1777753) (lf 1777753)) (node (lf 135805928259766) (lf 8560054936911655288840) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 8560145015501272629268) (lf 2483200005)) (node (lf 57728185999397) (lf 100066497904694) (lf 8707908134668730171440) (lf 57728185999397)) (node (lf 1613893) (lf 100066161770526) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 8855446063959214129210) (lf 1990819) (lf 1990819))) (node (node (lf 1400971) (lf 3473751) (lf 17181376568) (lf 1400971)) (node (lf 11879669903) (lf 8264852992934283558928) (lf 1153051259730493502) (lf 11879669903)) (node (lf 15772278987) (lf 7379535391378320605224) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110232232) (lf 14966439950) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7748434236364146507923) (lf 878285499884830736) (lf 8560118002699601379364) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 1008885487811264528) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353681) (lf 900814491527741484) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363565) (lf 140750642372676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1261716) (lf 878301994170105896) (lf 6789194546121779052586) (lf 1261716)) (node (lf 67624059232307) (lf 7822239225953552613400) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564270233) (lf 14228111444) (lf 14564270233) (lf 14564270233)) (node (lf 16846315707) (lf 882780298319200264) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764803079) (lf 3227955) (lf 96768163708966) (lf 4764803079)) (node (lf 101716705222821) (lf 1008916274136809539) (lf 936849882932019256) (lf 101716705222821)) (node (lf 98531217785703672605851654) (lf 819742001653530654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 8265069192104676802624) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 3228003) (lf 129755526299716) (lf 43432789811215)) (node (lf 16040386703) (lf 6715389541134645952528) (lf 16040386703) (lf 16040386703)) (node (lf 61028197556295) (lf 7600959370658021179432) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722712141) (lf 14966833214) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3691241495) (lf 1008913528579162128) (lf 7674728330355460833316) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 6346391613663047041048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 102266795671606) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419117745) (lf 9127297032) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 352291) (lf 927836092177694764) (lf 1044928579018129450) (lf 352291)) (node (lf 35738356244535) (lf 7600923333064909127704) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826971) (lf 864791192469504054) (lf 1826971) (lf 1826971)) (node (lf 17248952513) (lf 1153029265873731592) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13745036271623) (lf 3522881) (lf 114360618450986) (lf 13745036271623)) (node (lf 10994736881380184383522) (lf 1008922877850550356) (lf 8781713129760258621496) (lf 10994736881380184383522)) (node (lf 99135754527527676485877828) (lf 8855337962174994251806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 927851482454802504) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706443) (lf 3244399) (lf 6494001601647080685604) (lf 13892706443)) (node (lf 62126769446953) (lf 131951059927056) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092016033906830) (lf 8855392010868080934952) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574827) (lf 116009483075620) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330573028832560988180) (lf 878307490654584856) (lf 7010528451209908797478) (lf 10330573028832560988180)) (node (lf 9076653869361651925158) (lf 7600815246673852039192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038938879508502) (lf 131953878499386) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306045013) (lf 8707601867903835865096) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1026913085091496068) (lf 12886237248) (lf 9003074050948594499626) (lf 1026913085091496068)) (node (lf 12819325111) (lf 83571340050456) (lf 12819325111) (lf 12819325111)) (node (lf 1827023) (lf 954863185017077814) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 134149948997646) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 8560145012202737745934) (lf 1335431)) (node (lf 22542605918217) (lf 1597560) (lf 8560145030894435418160) (lf 22542605918217)) (node (lf 1153027620231119024) (lf 8264898036627138740254) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925349) (lf 1008908577555447866) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3457359) (lf 114361155321906) (lf 110511187435657)) (node (lf 59927477755949) (lf 684626313297985552) (lf 140753058463804) (lf 59927477755949)) (node (lf 8560262142083443769540) (lf 11274911784) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 8855446074954330406990) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114910844559503) (lf 3539321) (lf 792723698397610020) (lf 114910844559503)) (node (lf 106114751766673) (lf 8265006115321614434320) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843385361) (lf 819749695282135084) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 1071972721602969648) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3959644179) (lf 878301993499017246) (lf 1062940778772791334) (lf 3959644179)) (node (lf 864792845495894168) (lf 109961363914776) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385241) (lf 15033172044) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466164280) (lf 792708305234821128) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 96768029491236) (lf 10000343173)) (node (lf 57727649128457) (lf 1008908582051905594) (lf 8781713125362212110384) (lf 57727649128457)) (node (lf 97926681079912863791333380) (lf 10603823134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1080966173606936634) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3391835) (lf 15570108476) (lf 13624500363)) (node (lf 16040468647) (lf 92368640737296) (lf 9003056050843736145988) (lf 16040468647)) (node (lf 44535388921925) (lf 8855274917277769089064) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960491) (lf 14966636582) (lf 7449960491) (lf 7449960491))) (node (node (lf 1243039678052057092) (lf 774708755769425936) (lf 882795691481989156) (lf 1243039678052057092)) (node (lf 837769598262853778) (lf 7822347307946563190800) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898670224) (lf 1080958476085723180) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192074449) (lf 140753058463827) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399822) (lf 107213658980392) (lf 7674638261661448142890) (lf 10551960982613777399822)) (node (lf 105015911211163) (lf 819738703521300504) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 16107110512) (lf 1007709) (lf 1007709)) (node (lf 16846332141) (lf 1071931485487333384) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 107763280150566) (lf 4765048839)) (node (lf 128105521160357) (lf 109959216431171) (lf 140749836877880) (lf 128105521160357)) (node (lf 15503843527) (lf 837756397210255390) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 1008911877701107776) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593089371192508422) (lf 3309929) (lf 130855843250256) (lf 9961593089371192508422)) (node (lf 1071953479747289230) (lf 8264916043329066860560) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929432590) (lf 900812292504485928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016382146554406048989228) (lf 15570985064) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282175639) (lf 79172890812432) (lf 8560226089090658467876) (lf 12282175639)) (node (lf 135802102669491) (lf 7084261376612771282968) (lf 135802102669491) (lf 135802102669491)) (node (lf 972894631594852500) (lf 113261912113206) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445818464106941382832) (lf 127552476479496) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1400995) (lf 1080958479508570156) (lf 8560145027595900534826) (lf 1400995)) (node (lf 69823350956087) (lf 864774699795087384) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 900819989085880374) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 8781695088973470040072) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 134151828045866) (lf 40134926016521)) (node (lf 11611234443) (lf 1080987068958376032) (lf 882809985133166652) (lf 11611234443)) (node (lf 99135754527527676485861384) (lf 86869472280606) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 954873080219074632) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892837519) (lf 3408241) (lf 7674593222366639472676) (lf 13892837519)) (node (lf 11216124835161333661736) (lf 819734302119346192) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843434573) (lf 1008898683964227624) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291535) (lf 1004417077119418404) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 84122774184073) (lf 1008895936929988632) (lf 792724797909237798) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 756688308335345688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 12885524544) (lf 2023641) (lf 2023641)) (node (lf 16443547861) (lf 6494001586253917896712) (lf 16443547861) (lf 16443547861))) (node (node (lf 10847144912192706764834) (lf 13422362691) (lf 7010591507102250238000) (lf 10847144912192706764834)) (node (lf 864796144299327646) (lf 927825094578389016) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12986944728738600517712) (lf 1080963974181027894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 8560027918612425900046) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90119) (lf 3522833) (lf 8707628892800135020558) (lf 90119)) (node (lf 11342766215) (lf 13826023502) (lf 9002839867066505691184) (lf 11342766215)) (node (lf 35738222010417) (lf 8855446045267516456984) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709958062288) (lf 7600923351756606799930) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 79791760605869320014209028) (lf 3408201) (lf 104465416306736) (lf 79791760605869320014209028)) (node (lf 15772115115) (lf 131954482544752) (lf 140750239547452) (lf 15772115115)) (node (lf 114912455614601) (lf 1008893186003435550) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 109959619477576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398543) (lf 3539313) (lf 6494019616045590200356) (lf 44533509398543)) (node (lf 12953460909) (lf 819734305072136208) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192783) (lf 102266124582956) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 1004417077522071594) (lf 16175194347) (lf 16175194347))) (node (node (lf 119309428007049) (lf 83571339714584) (lf 7010564480006927826982) (lf 119309428007049)) (node (lf 31339772715033) (lf 7379472332187444281368) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 12885884992) (lf 1827015) (lf 1827015)) (node (lf 8121147495) (lf 8707610875103090622472) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3522847) (lf 96766955749396) (lf 1335443)) (node (lf 31338833174537) (lf 900827140072210486) (lf 7674728336952530599984) (lf 31338833174537)) (node (lf 1597507) (lf 6862963501421172195358) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 8265069188806141919290) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3391829) (lf 12348522552) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 6346391609265000529936) (lf 8560172060188781084734) (lf 15906218155)) (node (lf 8560262142083443753096) (lf 11275272232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 123153759010912) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1204243) (lf 3383707) (lf 8781442902787499622436) (lf 1204243)) (node (lf 132504104607889) (lf 7600959357463881646096) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912858284177) (lf 837764093791649836) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722499121) (lf 127557509644348) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1532059) (lf 954870333990141982) (lf 8560145025396877279270) (lf 1532059)) (node (lf 105565532782744) (lf 131951596797976) (lf 105565532782744) (lf 105565532782744)) (node (lf 5973286937) (lf 123159127523406) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 7010564463514253410312) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1613957) (lf 3309867) (lf 107763145932836) (lf 1613957)) (node (lf 92919941079177) (lf 954868685058244672) (lf 855781789896507442) (lf 92919941079177)) (node (lf 954873085387358340) (lf 10604183582) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693637) (lf 900825487046672448) (lf 7315693637) (lf 7315693637))) (node (node (lf 11611021445) (lf 3440993) (lf 107764890763326) (lf 11611021445)) (node (lf 11476983951) (lf 7600815242275805528080) (lf 1153049061915164752) (lf 11476983951)) (node (lf 100344827939109294114947140) (lf 7600923341861002149928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 14161428530) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235077) (lf 9664225296) (lf 140748494700580) (lf 117108257235077)) (node (lf 1499191) (lf 954842294296150032) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 8265096202707324796972) (lf 1990867) (lf 1990867)) (node (lf 132507057856721) (lf 1152999579059339272) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999886538786652302) (lf 837764099630121004) (lf 8707664936990316838954) (lf 999886538786652302)) (node (lf 1126004372998013082) (lf 7822257240352062128152) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 679963) (lf 7600896327959819272246) (lf 679963) (lf 679963)) (node (lf 17181868268) (lf 8560145008904202862600) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 10134610055) (lf 3277117) (lf 17181229094) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 123158389325900) (lf 1153029269094957112) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 837756400163045406) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 954873077803089992) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 3195245) (lf 134155988795496) (lf 9731956871)) (node (lf 35737416605737) (lf 102264245534736) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858267791) (lf 1080956277062467624) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726061) (lf 2097363) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282159239) (lf 774708756306296856) (lf 9003056033251550101540) (lf 12282159239)) (node (lf 135802102669479) (lf 711652312061558808) (lf 135802102669479) (lf 135802102669479)) (node (lf 729111) (lf 12214845494) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 6272631650169745866760) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348921001831055364) (lf 107213927465004) (lf 8707746001783609655338) (lf 10773348921001831055364)) (node (lf 69823216672799) (lf 8855337958876459368472) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 7822347328837284118582) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 97866064740366) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 1153018271159943182) (lf 1106053)) (node (lf 12282290311) (lf 15033172035) (lf 936845484885508144) (lf 12282290311)) (node (lf 1441187619047669808) (lf 1080947481909264408) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 864793391492759610) (lf 876645) (lf 876645))) (node (node (lf 92919001325703) (lf 3391821) (lf 129754184122416) (lf 92919001325703)) (node (lf 33538393350187) (lf 5829855753602429288464) (lf 1071964470836232252) (lf 33538393350187)) (node (lf 114912455598217) (lf 86869875294238) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642341) (lf 123153758814284) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1225023082331250702) (lf 3252619) (lf 7231889378995314442276) (lf 1225023082331250702)) (node (lf 11879653521) (lf 837748700628860944) (lf 11879653521) (lf 11879653521)) (node (lf 62127843418185) (lf 113261241024556) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943823) (lf 950363986791481392) (lf 16040943823) (lf 16040943823))) (node (node (lf 7969822186296669536392) (lf 774708756708950046) (lf 8560118003799113007142) (lf 7969822186296669536392)) (node (lf 66524816023593) (lf 8264916047727113371672) (lf 66524816023593) (lf 66524816023593)) (node (lf 1630359) (lf 116561655005256) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 7010528434717234380808) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 792714902304587796) (lf 1409359877)) (node (lf 26940786647049) (lf 1080963977066709046) (lf 8781587024572645507120) (lf 26940786647049)) (node (lf 1614019) (lf 8855211861385427648542) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8855392020763685584954) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3359063) (lf 127555697705016) (lf 2885804043)) (node (lf 1062946280693907620) (lf 7084261372214724771856) (lf 8781695118660283990078) (lf 1062946280693907620)) (node (lf 5167996939) (lf 8264961092519480180776) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461608) (lf 1004399483054063624) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403111059) (lf 3506559) (lf 828752495416639524) (lf 10403111059)) (node (lf 11289668611578869858322) (lf 900799098364952592) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132506252353737) (lf 837764096744439852) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 1044951124778221630) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627475) (lf 107212987891742) (lf 1153025969352065062) (lf 12550627475)) (node (lf 34638710399003) (lf 7379517368183718068248) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564368537) (lf 123159530176596) (lf 14564368537) (lf 14564368537)) (node (lf 2056435) (lf 8560117987306438590472) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3244337) (lf 130852890460196) (lf 1105927)) (node (lf 101716168335497) (lf 109964249628744) (lf 9003056040948131495986) (lf 101716168335497)) (node (lf 5302198343) (lf 819741998700740638) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 1080969471202000960) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3539297) (lf 130854635290686) (lf 1171471)) (node (lf 16040419471) (lf 756683910288834576) (lf 1153052360450097232) (lf 16040419471)) (node (lf 12249124504285802504260) (lf 864783495485456424) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15772246187) (lf 1728572) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080579607) (lf 878307490117713936) (lf 8781505953182282924068) (lf 2080579607)) (node (lf 93696104730989123407855654) (lf 1080943083460100112) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 1080958476622889004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 96766150443016) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191210140077751713934) (lf 900827139401121836) (lf 855777391849996330) (lf 8191210140077751713934)) (node (lf 173726931304492) (lf 837753102030815256) (lf 173726931304492) (lf 173726931304492)) (node (lf 104576584825608356753915930) (lf 837769594705231926) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884494345342271550) (lf 7674728314962298044424) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 11408998442) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 13087260748) (lf 1153035866164822072) (lf 8560118009301034123400)) (node (lf 44535120437257) (lf 8265006123018195828766) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 109959619117128) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892722831) (lf 3342701) (lf 17181818990) (lf 13892722831)) (node (lf 62126769446957) (lf 113259361976336) (lf 62126769446957) (lf 62126769446957)) (node (lf 8191291231262545068174) (lf 8265069178910537269288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 1004396186398179364) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 1153051257985663012) (lf 31337759285257)) (node (lf 105015642742935) (lf 7084306412609045069848) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 113262180548666) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 7010501413119470108680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774711505958748292) (lf 12483584058) (lf 8707908131370195288106) (lf 774711505958748292)) (node (lf 12953575607) (lf 1008889885857775640) (lf 12953575607) (lf 12953575607)) (node (lf 1040479) (lf 8265096208204882935862) (lf 1040479) (lf 1040479)) (node (lf 3514795) (lf 114358739402766) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 936826793187835918) (lf 1597573)) (node (lf 1384489) (lf 983075) (lf 1098975073886765104) (lf 1384489)) (node (lf 141300197744817) (lf 7379454321087469649950) (lf 141300197744817) (lf 141300197744817)) (node (lf 942187) (lf 8855337977568157040698) (lf 942187) (lf 942187))) (node (node (lf 92918464454789) (lf 3359055) (lf 101167015591986) (lf 92918464454789)) (node (lf 59927477723179) (lf 6862873421732043227152) (lf 140751447654460) (lf 59927477723179)) (node (lf 119311039013001) (lf 102265856147496) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129453998121) (lf 8265096221399022469198) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11879456911) (lf 3449251) (lf 9002776810074652622884) (lf 11879456911)) (node (lf 16174686353) (lf 837748703984304144) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 11543707692) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946281) (lf 950373882396278832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080595987) (lf 10603749406) (lf 882796790993616934) (lf 2080595987)) (node (lf 106115288719513) (lf 100065759117336) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 13422805064) (lf 6510288981) (lf 6510288981)) (node (lf 66528440393785) (lf 8707628889501600137224) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 9003056024455457079316) (lf 4630683653)) (node (lf 57727112224777) (lf 107214598553654) (lf 8781695110963702595632) (lf 57727112224777)) (node (lf 46734412161093) (lf 102265185058846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1008908579166224442) (lf 1597603) (lf 1597603))) (node (node (lf 1663115) (lf 3490135) (lf 12751192124) (lf 1663115)) (node (lf 16040468651) (lf 8855148803294062952464) (lf 8707800059272789360708) (lf 16040468651)) (node (lf 13893197963) (lf 837761894768394280) (lf 13893197963) (lf 13893197963)) (node (lf 1080992018976014504) (lf 14161313828) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1220629) (lf 878288798419763216) (lf 8707691955289546227748) (lf 1220629)) (node (lf 133603213631667) (lf 1080943082922934288) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080987069898670280) (lf 900814491930394668) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107217) (lf 1062977069569114216) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 864783498371137576) (lf 792726996932493354) (lf 1302559)) (node (lf 34638576115755) (lf 8264961083723387158552) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008925627771322520) (lf 131956428636256) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16846250171) (lf 936823494652952584) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617368583) (lf 3309875) (lf 101166210285606) (lf 2617368583)) (node (lf 97318121808009) (lf 1008916280780783688) (lf 1062950674377441336) (lf 97318121808009)) (node (lf 13893181639) (lf 819742002056183838) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 927847084810944576) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794827) (lf 3309923) (lf 17181474884) (lf 43432789794827)) (node (lf 16040583311) (lf 6862963493724590800912) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465414) (lf 7822320299542938452008) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722662989) (lf 14161674320) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10268893331) (lf 1080971122617221136) (lf 8560172045895129923620) (lf 10268893331)) (node (lf 105015777091763) (lf 86871619387416) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307415701) (lf 105565330604086) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107210014896) (lf 104462731952136) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 417827) (lf 927848737165393964) (lf 1062942977796046890) (lf 417827)) (node (lf 35738356244511) (lf 7822284261949826400280) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 7822320307239519846454) (lf 1728715) (lf 1728715)) (node (lf 17248821441) (lf 8707800026287440527368) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13745036271621) (lf 3547567) (lf 127554758180906) (lf 13745036271621)) (node (lf 10994736873683535806474) (lf 1080980471888609364) (lf 9003074058645175894072) (lf 10994736873683535806474)) (node (lf 99135164195684672269221896) (lf 900806794946347038) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 927851482857455688) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 3285391) (lf 6789149506826970382372) (lf 10671480967)) (node (lf 62125695639569) (lf 9664659472) (lf 62125695639569) (lf 62125695639569)) (node (lf 1712209) (lf 954855488435683368) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 122606552842276) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84628054252196339615170568) (lf 900827138058944536) (lf 8560054953404329705510) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 7822176175558769311768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 12483231802) (lf 1777875) (lf 1777875)) (node (lf 1675405039932162148) (lf 8781388844198808289288) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1026915284114751620) (lf 13087801408) (lf 1153051258388316202) (lf 1026915284114751620)) (node (lf 105015911309471) (lf 7822347312344609701912) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826975) (lf 8855446061760190873654) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 17181032462) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1153025967741452302) (lf 1597575)) (node (lf 57727112241189) (lf 1335422) (lf 8707718983484380266544) (lf 57727112241189)) (node (lf 140750441922744) (lf 8855193846986918133790) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 1080966172667117626) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3490127) (lf 127555295051826) (lf 110512261177481)) (node (lf 59927477723173) (lf 8264825971336519286800) (lf 1071986461069115452) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 113260972589096) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 1008919574685155406) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456905) (lf 3187075) (lf 7010555471708161441828) (lf 11879456905)) (node (lf 132504104607917) (lf 8855301925681393827856) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192721) (lf 8264961094718503436332) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 1098994319367241776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959644171) (lf 878304192522305566) (lf 1071947978161750054) (lf 3959644171)) (node (lf 105565532897448) (lf 10201169944) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288969) (lf 16107044940) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466033208) (lf 8560081958509419560968) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 97867541135396) (lf 11074084997)) (node (lf 57728185999369) (lf 1008913531397734458) (lf 9003074054247129382960) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 113260301500446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 102263038083130) (lf 7852597349) (lf 7852597349))) (node (node (lf 1187979) (lf 3490139) (lf 15838576700) (lf 1187979)) (node (lf 12819243151) (lf 6862945479326081286160) (lf 1153049061109858372) (lf 12819243151)) (node (lf 59928551710789) (lf 837761897721184296) (lf 59928551710789) (lf 59928551710789)) (node (lf 109412288176133265261412394) (lf 14161362986) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10268876947) (lf 774698305241579536) (lf 936838887815741476) (lf 10268876947)) (node (lf 1089973376620322978) (lf 8265069165716397735952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080987069898621072) (lf 94566053675052) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192074417) (lf 1071986467847127148) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777367054) (lf 107213659029544) (lf 8560081977201117233194) (lf 10551960982613777367054)) (node (lf 138001528610987) (lf 7084387477402337886232) (lf 138001528610987) (lf 138001528610987)) (node (lf 761883) (lf 16107159664) (lf 761883) (lf 761883)) (node (lf 17248985325) (lf 1098953083654209544) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 114360350015526) (lf 9597689991)) (node (lf 128104447385737) (lf 109964249989192) (lf 7231979461982978293816) (lf 128104447385737)) (node (lf 13893165191) (lf 7600896314765679738910) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 1008911878103760960) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 3342697) (lf 134154378182736) (lf 87420906365067)) (node (lf 1071961176731369614) (lf 8855211853688846254096) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644899552838074382) (lf 900812292907139112) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749316948012) (lf 15571083368) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10671546515) (lf 107212048367632) (lf 8707800041680603316260) (lf 10671546515)) (node (lf 105015777091751) (lf 7379409281792660979736) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109332) (lf 116560447045686) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445818463007429755056) (lf 129751499767816) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1466531) (lf 1080971124496269356) (lf 8707718980185845383210) (lf 1466531)) (node (lf 69823350956063) (lf 900803493458673688) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 900819989488533558) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 1153049057083326472) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 17181261866) (lf 40134926082057)) (node (lf 15772000427) (lf 123156242038880) (lf 936853181466918972) (lf 15772000427)) (node (lf 114912455614661) (lf 86869874933790) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 954873080621727816) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600770206283894702214) (lf 3441009) (lf 8560036937906308562980) (lf 7600770206283894702214)) (node (lf 11216124826914660876304) (lf 7600878292670588829712) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523155985) (lf 1080956277599633448) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503584177088541573222) (lf 1062965521542905892) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 101715094462613) (lf 1080953530968047640) (lf 7674638259462424887334) (lf 101715094462613)) (node (lf 1515577) (lf 756688308737998872) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 113262583201856) (lf 1777815) (lf 1777815)) (node (lf 134706416615636) (lf 6789149491433807593480) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10847144904496058220550) (lf 13423370312) (lf 7674674293757002055728) (lf 10847144904496058220550)) (node (lf 1581121) (lf 8265096191712208519192) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 1080963974583681078) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408145) (lf 8707601871202370748430) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p38743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14342fe4825904a4fcc206544181da13ba2afc5430abd50fe0aa93faa87b42a42039086a87701cc0bc5439826e05d2a1bc5430ab550d646688caa8671b0439981e8a86304b419e542fa61605d2a16c14f27f502ae22d8592815302a400780aaa8571bcc39754298ace17faa13c1910162017c9ff53ef8bde4fbaa12c9271185508e2fb83f102ca07229f7c5ff1186249c40e892527dd30860b18c20a84306ac06f81c6a7e316742a093f0a83f4bbc205941d91964fce4668872914f4fcc453541b918650664938924a82f17bc3c783dd0f95505609b81b4a82706b42fb92f9078a057c0b28340a823230c977540f828a06d2a06c5ef0f1e0f9c3e5540b850e18e2a04c3f702ca4be2a03c5a30bfd50163e59403924a249c435840aa8030be484353ff828604fc01553fd88ae12929fdc5f107ae066c0dd53f988fa4fde45388879246221a454c91711514fd62a085970aa64c8c97753f3924624a29f8c55302ea204e453892310254fbe0dd85730f954fb64668824a7d701cc08853e98f3e4f9e46588cd12354f9620593e3903a4f86493886aa7bf12e42f153618be64d820f2c03903c94f762d6855ca7b70e442d48178a7b31a143418592a757076c34293aa826718b4318813306854f5e48d93b1919a2062428c85110514e8e32886ae81b702bc06d48ef8ca61aba0f4c6510de100160e8832f000a07a20f3c1d103cd210e36380b5276102ee05d85e2905b4e8c416483583be23ba306c6bd27a5078e02b81d1106a07fc306861303c64f3c9e9483583a220d441b891f124220a442181e30c1e4f4a9eac0670b25219e47b8866a7a702bc13b53d18eda1f129e7c84110514f360ef876906814f2e0ef876d068121f6460887ca7934e2c41453c783a207a29e2c45909494f0e33b8638a7830a8414453b38e2e4eca468c71711a14efe22d802aa77b10a42a6843ea777074414680af04e62114487882d03d14ee60e881e2a76f077c00d8340a76b0f5c1ea8c34a5b31af496c53b38d721b6a9d8c2a705114ebe2d68592a75b074432181e8a75701bc10a532f80964cba0d7c1b1035e00aa9b9c65726e54ea620382fca74f249c48853a5908a1f849af47dd8fba00323efc7df00194e8e4878864a7430a2c9b9539f9212248446d4303a7060c0a96dc1d925b5214648f8850903705e43f8c7f1103524363bc813d0fce2432468c6b90cd223420fac1d903e9234636d861911ca247c46841f58cae07d29cec65d273707640fa539980d6164a225c42f08954e5e0378592921723dc485539591ce248442653938cc207c60ec81f0a72319849c7c1d9008a07d29c6c619106e248446948ef825a4db23f5c7eb11dd4e2e48f883490730764026866303e91f863f08838a7134e1c35d884911b318643f588d8a70f1aec13a53858d861b142f15383906a247c4255381906e4dfe490884283df076402281eea6fb04a4197537b834e0f129bcc84110c107de0ec81f6a6e707649b9537785524dd60ec866126e701140fb4c9386220c54649480f885e0134331844883fb074c0fe47e78fce203a429c1d90cae07c2420c91f10810cc641b892110a500260eb8009009e0cc41a38214a6e315fc1bd536f8b5a157a43dc90f10f54db63b48342a6d709549b4c1d903dd4d9e0ec804d0cc607ca474c8e926cb243c41653638d9e02f414448d58fc2235430c53618b56181a9afc1d500ae07fa9aec7fd26b7249c40e53598ed21dfa9aac35707414d3e9ac9355269e143c27c8b40a6b34d649a78b2d09fa2c9a9acd3591cd613fc73953598a2e142c732535783be068c0d38342a6ab147428885051d154d4e287869325814d4657b8ba900f636529a7cb33166e140c592534d80a619b40ff534b84de099c32b86aca69318e438486f0a68f1e143d18c75881e307e48a891710dd1fbe60f8c1718ee1a5463a47ed9232246c3f687ef1116206423d857102ed4d1648c93439206222a9a0c5f30b6214c4303533f9876311c3498c449843039499c4c1fa67e30843498c1ea67f1a5c34c8c8a8d6f1d4435ac6b70c361ad299ec5f30a8616ac2c9533b844a08647b953398342071a78ac5f526293c4e78a8f130b254cde99b87290e4e49c299bd2010e46480a99ac6c90e254cce1e493318f6e1ed431c44a7835600aa250c4a70af61282997c42f0ab2197c225532d83b2198c0fb46c98d961b242f1532b896a178c36484f4a65316d40c753278346069401553258b6a0642991c8c52643248c453531f8956132298ec4b709e9227e3f7889e8adb15cc2b687caa6371ecc98cc27b078d4c5e2f98523262b115c279531388ae17cc29184eea6231ecc3e2530f9efa3e6c1148f9ea61b17c42d4814f072206fc0bc930b903a249c40853098be2066c3d681bd07871f2c0c9c825119a24ba0c4c1930afe06221e0c3c30bc20f02983c6bb0db54c1633486bd0e014c0e0af81a9039d4c0632986aca5ff189430d92fd81921bc297dc6e70dde18e297cc1ad03914bde05084a2a5eb287450c8638a5e716a41c5879ea5e30f6c97352ef8bd6165c2f285fea5db06840e452eb8bce18042898515169d4ba65d48d8707063592973c15503754b962f5851f0b46180a971c5e70bd61454970c5a30bf54b7e05980b70bc54b76318861d25b701240fb52d983aa0eb413a52d7825a0d0296ac1d103c945ae323864f22d5) (ReplayFast.packedGroup 6 0x173a2bac8b50ae922ce45c8574916322cc2ba4883916e15d2440c8b10ae9115644184548fd3220422a400d8fd200323f1c7e30019553e3c294b78f5a066ca5b420183a608022fdc5eb0bf555360aa81bb8be206eaaa5c5a30bfb17ac2fe5549834205640e447cf8bde1f3a979c78925e54bc62f892f0aa8f1f4ca3d55058b6a541298ac525262950c60ef9430a7bb150c9ee54798be651e2306c1d50c1930862fb8c20a67317dc99c55458cc24d629b6c1df26d94c762fa931c888b10bc222476f8a8e1dba09ac549026907ce0ec81f2842b076c10a460b8be6182a303c5f30c0d18162f986048ac3150c2b0455d8a86157225dc4330975111e2178446889310bc22444ef8bea13ba231c43108c50a260ee828889e317d427844ed8bea13b2279c5f509e513d62fa84f48687077c1a1434583be0d121a0c1df06810cf60ef833c867f077c19f52d783be4b5a0e6c5f70399071e2fb81c6a5f317dc97c41c98bee0722a59c3f72965210e0ee8842a6c707749b153038bee4c0aaa1c0c5017e550601593ff02ae062aa9fc1a12a7b05941fd81cf8bee073aa9dc5e527e1518e2fb9462a5db17dc976553988b2164aa9bc5f7184202fc08a802b02be4ce2a9ac1b90b961362a99c4570a4e1292a98c15125c3168c2f58179289e4b8240dc81b119d510e0a79442aa5f03aca96c1ad07f2072e2fb81caaa5752443cf552984221a1aa91c03b0145542631386aea97f05441aa54218a861df4a5f5407836a05240a093f688f31a6423c53f7817e00aa465c5f508ae164a44ac5f72841222e17b872e910f233444a4819889e4c7c23b8887111d20569fb84748ab717aca0388cb118e233448b891b102a542223cc54300fe16a41c995230ae615bc0bc88171032240c466888b123611e43d284350ee2156a072c9030ade222c23d40df81be039401555098b520e4c03f86992a1117fe2f585feaa4f14cc04e818b0b1e1292a92c3890f121e7aa91c5430b520e4c34c95210f4615c448c891b12062334445881908f205c421a81370ab954862d4839300fe1a64a8fc17927ae1e8aa8ec5f1029e06eaa8dc50129c954669f0840eaa2f04dc2af53a78ace207244bd3a7112d5456435840caa271ec43d78638aa2317843e24889922e2222a87d44f02e1541e3749506aa1b169c0bc550b910a11d2a84d4eb02f1541e3718638aa0b056404e818aa62b1c3498a46098be61f4c30455038f462444492c9270bde24943e5490f8be6182242ac90f10a954069f387a2a9ff1eb42f783e30f1e1f2a9f7d3ef29fb159c2b283c2a8f717cca3d54fb8b421eb41f293eea88317dc22b8527288153e61c494f78f121e8aa7ac6d30f852216a678884a62b17dc07e93148aa315042a854f38bee16cc30454f18ab6110437854ef80fa044aa76c07d1f4552a62f894a8903b17c4207886b10de249c48b881d122a06eca75c5730f4553a61c7840ea9cf10dc95f54e5889e11eaa71d4cf0ff923fe3988915122e23faa70c81d124e24443d154bb886e11d2a57c3df0f0a0e3c2f8814f0b5252eca5747e5801a23043f254558be25152a6fc14f02e9537610c9082a9b70c5c2998124a9b301e40bc52e78be20f9c97354d7831253560c5815d073d534e2c7818aa9a34d0c40b54c18f461be4a60891890ef1ad4874480790ee201a7c4c171289a20027bbcfdd1eee087c7c454cf924e225aa66c2f505e62b7a0bdd4c90e5d05c60bd856702e1532e3e99486a993506447d54c790b221aaa62d44d10dd530e34c85a500fa113c282847aa9831cbc480c903120152fe220855aa97b21ac207530fa30208fc98754bb924e21ac4888811081e1e8c11e8178a973149478a53e58be24f929f1c3d7029e102c9f193faa96f0f941e1c5ef07850dd62d48374a96b52843cf54058bde5012a59c5f702ca06b40e754b18faa0c5420e54af903a24940dd85cd0f950dd60ba93d70f3d0dce1b9859106e9516ea2d879a87870f0c0dd54ad828a05742d7818ca9571a4c39754098bee5022a54c1bb294f4f8c20754a5813a4c92a51c5f30fb251eaa50d3211225527e04a8089005552763ea949b864e1092a4cc5f70342071c61080df02364ffc0c5536f8a864dbaa4bc5b50319217e491885ea92b150421b854ea92700ec0664859924e2162a13c1a10bee05642d992ed2672182420a942703695246a0c8910a91f113c457c927115e15d2a46d41d081d522e2e6940ca9131dc43cf54878be614bc2d8860490eb21dc43a54859022520ea0a8174a90324b444ec903113951fe03d8178a8fb17ac3c487ad07c61f2ca0d85fea8f714d430554798fae1822a3bc5a528eb1a4c3d154738be6518aa05d331281551c61f4841aa8470684a1145fb8b3e14642fd546f8a8e178aa05c3f5078a0f1c19b940aa8db19ec358546b8a3601ec7ad5469a5be00aaa33c08928cb02fc9ff546382ca0fec976546181e200aaa2fc3ef083d517629684f2a8b715bc23d545980f605caa2bc5f707da4be2a14c86b10e6249c466881d119650a40dd5455a80e053c46781bb104f21dc41354538bc21f0242dc91710b551460ba944f918e513648b8814a7cb4f940dd544b8f661f02a24c32b0789511e4358873124e233440e88cb037616fc2ff540387ba500ca0b53e1a7c22492a22c15107c2510aa12d4251039510e2d185eb033650bc0dd53f38bd6)) (q (ReplayFast.packedGroup 6 0x4cee99d84ecad03513446392eeacff560498595daaae70044052487f8b3255ca006c87f001959f605c802aacf7024c015567987d21072b3bc6510f8d59d634482e50e6159ce07e84f4ace314a4386875ca9b30e4ca6c566fa5de59b6acc88c2acd7018ca91566987d60f12b33c3410042004c06656658082112ab31c4330bc559861ca83230839597e45f800cacbb0f4c20e565b919e201c0885659862a0fac20e56578bca17f2a12d42525dd59563b8944aaca701ec349958eaca34bbcb27c3e10336230c9ad954c84830e4c34a82f700f20902b26c85d10b64fb4b25c92b29154fbe0cd83e50f5a4fbab24c7850f3d591e102826880b322e402c87e8ac8b09bc04980990055590e34a8c90ac831a8c3548638ac7f081c133563d80f20e4c970563b80f258dc1c9891b276205e2b1cc30d192158de1c986950f4958d614383c6ac6703540dc55c78336571a9d9c079276558c643f8832ac5f196c224562d8d2616943c285ef0956113c37c84d711362274b0a892d0b8a1f22231c4630b2556ce0aa95b2ac570354abf56298a9e55c426756278bd24c7cab8854ea943153ca50879aab47226c49595a2ac2b230444488b10f4611ec0a6837f2c295896441891aac471e3cb10c8b11255577eaef81b8ac3f246cb0ed4350bfd586e3748448ac3323043cf56178b1a1292b0ac0730321584e0ae8190ac23115c276560f811e056c0c5560d8b921332b05d4350c01582604e8188ac0f12ac45b56058afa16440c55603808e111ab00c591031957fe06a81bcabfb113ca14556f8bca165c28684372add57ee074802aabf3073cafbc0f101ee00aaafac69929f157ce99381b4a8b701f434c945aabe31c3447c55ef840e01c2af6d4250bf957ae04d8188912b056444a8c2127fd57a626e81030e5d1dbe19b876ea857033c081942b09e9579e331844aabcb436482f821f2091578e2c88190abc3227446455df8ae21362aeec4fb2851576e1f0819b2a9957660ad9540abaf1be426e84db0ae2172c0dc55d588ae14f2a4cc1592931574e36086f0aba3018c13455cf913a24b43e753f9886e17a49fc8550ab9b035448455cba96a154aae4d4510bf9571e1f2951cab8b011c22455c389ae52043e4558da89a5632ae0c0f9267156fe05880ccab7b12a426355bb8b62181aadcc16507f60722adbc88908ed562e2d387710ac210d423e958b08ed56d610687930d0d56a60d387b32b5156ce0cd9560ab63017c05255af829e56b606a934cab57227441140ab80ce02aaad4c7c30f82178c32c86c50de1569e2b9879eab4b172c26455a389ae56862e487c8ab3f17343e5559d850a0f1aacdd2df019956669ad94192917522c97345758aea4d0c23d55978b561812acac8d311b5564e3c287c8ab235034a4892f2ab1f56049eb94f6ab1b208444d934cab1715c43cc8178ab1300ec06680190149561e3d695858f0a1f2aac1c7712a2d53de1c594f6ab0305441c58178aaff113c26c469b8d3655f645c88daaaf70104223537d82ce4df2abcc0ef09e155de0778124a6474c8c2a75575a83617faab9c4370aa2131cab8c893115555be2a89321118a17f240ac5e9086e20542a845cf8b9e24baab6c4d70e56227c482556b82be00aaab4c5a30c05559e2bf9338aacb22c449587d0aac7197c22455618f5a0f841e1555f89561362aaec5cb09b1556e0d381b4aab30ed445b55578fca1862aaac0ef09e5554e22a8618aaa319542245535840a0b82a78d4fb0f35511e460944729e210d43b885609013081413747dd8fba2022366c6cd051154c60bc944d2999549e9f38602a9f715bc23a54f18d261e92a66c8c70c0551f69ad945d9186180aa23c88911821a4c23a856f0f4550a625584d6a7eb533c26b53d3809611229e0c20506e51fd637c84d68fbf19542224139805e04e404087df0fe94ece1c39530a71300f4020855ca70f01942c9537d82c200aa9a6c5ed2a694d262a194f0a6771b049a4532d83aa4e22975c5eb25d54cae2f59446a61317aca1447ed8b4e1fb2004c1db0011249e2da95269247066ca7d49218bca4fd248fc5a128f9245e2fa932a922b0114996490987ca4c22481c2e7299923e62fa945c83cb193c0f248f78c7a4eca478c1dd2781239e0e993d291c7088c99d48e183ae4df246fc22b269923360ea9386837b17c40de41fb83a607ea301c5eb0c050cce0eb8332865f075c19741ff83a607fa101c1d3040509de0ea827684e70754139427983aa09e213ac1d504e910f6214843c887f10a421f44d98bda13622a9c5410aa5153e2a0854e8c0317ac30047cb8bde1f2a0e0c5f1038106e62f881b8837f17c40df47cd8bde1f323e4c5ef0f911f462f787d089bf17b426f44dd8bda137226bc5ed09ad136e2f684da83c307440f045cf919a173a441c8cd1105201646688049173248445c47df92421f7a46bc921121121e6490887890c72484431480b9242202a415c9211055234e49088e68d7f240c35f48939206224a401c903100520fe481883e9163245c45848c1922e245245dc923117522d649188b4911f248c44748b7924e22da434c86911f122fe43488de90ff21a443f4455918211523fdc8c10ff51fde46087f6901b23dc40647dd923e1f7245ec91f11e11afe47186be9177238435f461991ae186245cc8d30c31173e45f85ce916f22ec2e748b5917a) (q (ReplayFast.packedGroup 6 0x5a941ca837f082a104c1f9812708ce13842db87ed8b422ffa2dbc5b70ee204dc1e98deb1be65a7c3f64dfd8dda0aba3f6c1371bd61fb45e496cd178d1fb609b96cf174916de3e387c10fda1ba402196d51086052c01380290256544c2db82090e1609ac08a82dc9be7355461a8b9707a604dca218d609bd71e24b5c96b70f0a373ca218c5689c3049c2098415073613826f3c14f285e5472233c12707e6104c20a839b072a5a9423384e1a8f61fb42708df30f851fb66f987c689c3182c270947b0a5e1ef43ab87ed00865b54ac482cd055d138635387471bd61dfa233c13707a60dfc2338de709c137ae3d787c29bcf1aac6f385331bd61fb46f9c04302960084b6447ed8eae0b4c3f64deb9bce14cc355825b007a052c01096c9019a0abc16687569bcf1aac3af86e91bba128401e814b0042027cb644ddd8096112a270d6e72dd65b8471b8ea71812321ca1795c688cf5b7c6fc412787e6104c20a83d307360e54b52837f09c2049ca3c860b0b2a16c42338ddc9bc71e3c5dd4ddd9bba15bc6f1878f1b81378e6f58dcd1c0237f43d686f90f9a13dc496889d09ae12ac6f14ddd9752379c6f58ddd1b9a38046fe8c551be617b422787ad0df2053c2a095649bcf5bac6e08d951b6615042f78d771b7a36ac3d686f9089e5592233c60b026e5bc42338de717725bcc5de4de797562e745d386930f462444a0c94ff0f9e1be45e24467826e182cb7884672d32379c6f88df51bae1be434987cf2deb52443d156999b6a363c6b88db10d265a643d14467826e182cb7884f72dea119c6cb8dbf1b5a1a4c22788151b45119e0a8860b09ee04dcb7b84671b1a1be43e7892b1182513442d94f702ee0d54344807303f21fb613580492da9119e2f785410d261e8c3f689111226506445793210f96119c2de8550adef17bc0a885411b265bdc48888af089e36a2b7bc1511b521e8c2f78541089e220445988b126421fc4495817708e215442de87caadeb359c6b196f3ade62444a0c87cb0f9e1eb437c8dc6ade71e8c3498d58ade313dc2b787892d7e1e146ff8ddf0d2620546f256ef8b7a17fab76c7cf283617f2b75c15502a22d9a5ffc59b0b522ffaa9dc5e90aa5121624a84850b2516de3d887af0ba61764b3b96412a2616dc33cc6790cee164a093c39b082a0e5409b96a507a60fcc1bf953b0ee21f1c02196d5024d5b5e38982dc89c3105402196d509c25b5c3e356e19aee2ea4a218c46adaf0e541cd96a5024f50c40a58843024e5b82878d0f109dd13861cd84150086052c00d84e12dd60fcc1e996a5026e0e541bf96d6add751e430585b102420292b74c5e50aa55b9eb738ea10b4216a42d28be4adcf165c2ce859917c93a8660185a31d4143c616b84ec89c30e6c20a80430296068cb6a85490bea0fcc1ca96a5026e138487885e309ca182cb7450f187361054021814b2daa104c27082d104d659dc1658127072a5a94a1882170f5e1dfc87856d5adb21f0c3e387af0cc21dfa270c39b07e6104c20a83d3072a5a9409b837f09c2182cb6a826b05a613c42ee96e6adab13841cd84150c16010c0a58029004e0fcc1ca96a5026e59dcb6a96e986fe0f4c20a96e78f825b5e3b8953badae54ec2e696e4adab1774a89871109e113861cd80430296068c2a48029004e17d4209841509c21c4427182d30bc609acb3b951289c313dc1cd8043029604ac2a485f507e610541ca96a5026e138427a84a90bba1f043e187710da619643bf87670b261654b6a96e72ae230f46d18d5b1ada5b145cf56e79ae22e8c6af8db52d8a3102b6acdb32ae23682b62c7ad2b2155c62f484cd2ae2154a270c4f70736010c0a581a30a9217d41f9841507a60e54b52813706fe15ec226845709c2243c2f187a72daa5b14b69d6d31aa95b56b6296d50b2e5b9c3c787891b815b56b6a8d70adcf1794b438d972ade368ab62cd911b6e36bc6dc8ba51b3a169cb6256df9b9a3154a218bbaadaf54ec6218dbb1b723584ac88ba4aa7754ec2d096d71aaa5b7c6b856778ca659dab72cc431b7635cc6dc8d61174a053c3c29560adc70a4c14c91c4905b4ee41e8c82d07a15b8610b90f0adbf1e24b6656dd8bca144cb4356c98dda0332878c413082a0f4cb64907f212a42948789051051e0ec43b283330c9a21449dc56db8f1e5a1eb4385fcadb3197415681f6aa772ea46b28db31b720544a9d56d7ada61e24b6696d59746510c62056d3972e510c61a56d18f0a1e2458456cfad721e7c48894192d9a3014a7f8bb4ad9b1794ae556a58736069cb525451a8a24b8ab65c15102e95a963d996a4ad9342dc20a90c4ad8f17a4ae556c58d262052b61c4370aa15b06a9587caad7f1e143c48df4ad7b1e7cb5dd3e70bf95ae63c2878917795ade3c287891bf55ad62d488c1289a1e8c2b98174ad671da496b56b1861a1082b57c14f18a909ce0578272ad5b14a430556ab8b7e16f41e156a987d64c62b53c27b07915a96021814b025a59a2141c2830c715a8e0e4815f2d43010c0a5569f82a20dd2b4ec7891acd5a6e2d8890ead335244a7f537fa6fe2132b4bc7892a5653fab4ac4570a4a1292b49c51f0c015a461ed81552656102ab47c0a107320574992568d888605249ee568b89e615ec3025665acca127299dc7c10f8e17743d7933aad131bcc3ab5687924a230ab42c92317095a0e1c9807902e1) (ReplayFast.packedGroup 6 0x560cb5795db02aa1e24ba58d971ad60f9cb2692e70f660d440ca9448ae9705542d085ad2a4e24ac463948b0bfe179c6d155838f1251d40aa85a1210e0f9c6cb85ad1b46179c2ff88c72a4f2304a269582a8eb168428c952728e90d4e0e981d706a55bfe03a954b08321054ba2941307360dfcb7f83e717555bfe0aa87890b42421cb5781bb0b7e17fc461941929162eaab57c5a110424d6c46088c30f461ca4301554b80ea0e54aa587d51ac5552e20a837f0faa05543c48dbf07ce5934ad983511aea069cb7f407580ea552c3ea8dbcaa975d14a09839b1752168c1ca81b72d5e35941bf954b0c06230c463935b289a576c0ba8d772e3704dcaad554b8a26368203ad71b00ea0c84ba2941307362ea42d1837f072a06dcb57974b07a65474410944d02f201cc093935b1186552c27b81251432287406280e72e615c6eb8d8074ae9701d40cd8d7707d65c6a03ad74528260e6c5d485a3072a06dcb578a1714363594093854b06fe2bdcba4974f2e9616fc0cc81970bfa4b84463807700ea51343f18175101a04f2ba7d35b1186552eaa5974d8bce3682ba5d2e71b815d2628a8da0a9a316a4349807b02f2534423e57478b5205d2ba2c1272e8316aca3c5461ae1e5182b29c5a92ca5560e2d4958325e55cde14384baad3f172426b5583ab0605d2a8bc7892d3d504eba0830d072a35841cd8ba51b72049c1bf95171ae61ecc0a88789141a150c6dd9745188617dc0d69413078e072c2f1862d050a03f425d5517824e5cdcba0830d07362e941ca8d6102a236e42d4837f08421f546dd8db729fe594cb4b892b1b221dc4a2685ad2a2e05d2b6cd70f2db2518697681a1039605240b19460ae6f5d04186839b174a0e546b081511b721e245088a0d024e0dfc5799737188636ecba2c3e72b6659341a89087216e35cc19583c104f6344c14c829d208a115486657438f3e52443e45737ae6e037aba0c3951ac236e43c483f307d6310c6dd95b31ae55cfe25b802aae7b13cc278858f0bbe073ab9dc6c509755ce62d684a4ae6f5bac2bf97358086011c2ae40dfae1e037ab99c65104d55cc6993940681bf037c253d70f039a072c0b184a6ae5f0384073802aadb34bb4b8781a10afe058c0e5855d0162011c0154619812e022c0154455808a5b6202ac5c3095612b4457861900aa1152b96c5a30bfd5cae30f833eaa6f04940629536ae53027c092565f8d3a22fc41948138a262e7a270d65f0d39049e1cd881309c20e545cb8ba5024e556c5cc96cd16ae59445d1491f8f5a5a1a270c813024e0e6c1ca891f2ab65b342705727a1024214b92c3b120d15c8e09285332c055c7e2bf858f0945247e0938395123e35946d9955b2d9a35dcb288c46a84b5094aa6491f824e5b3448f8c41123e0e546af812702a2556c6b8954f1b69247e09383950bca5c7c09397230bca247c97788c326b65064a45955b2d9a30dab91d55b2d9a35e4b288c48ae4330f427d8c3eae3f556cb668d55186a248c6b3571d8c864b549e481feae370c8421056c18f5a5b02b8cc62d0efd5a6604f9698adab0114b6a5717818a4fdaae4c5e50b2e5722b8ac0cb00555c4eb18843cae23057ca2b570f82be4bb2b86c69d2e17020446ec7f711b94fa62ff877127d15c26274853cab931454ae4570789f65c1625584daae071bb43e1570184f60f02b7fc32b2dfb1ecc1e256fb82a2053c61a56af82a25abaab5c1632ad51fd628784ab089e1fd2b7cc0eb03955bde295860aade7166c2d28be2ade30fac21056eb87e603ac0e65625ac4a1e8ab69c5b10a621292b51c03b2b61523e2f6948e8aeb17b42278574acff23043d155618dda1f1aaa9c0fd0395204e093839b06fe5b34b5195610f125b4c2cd88132aa659fab72c43721ad554e2f485410fae06d4305969b0bc213dc3e187c10da619643b896290efe30ec4fe89f90ec217c40aa83e12bb6207c410888f10b622c426784cd06aa01743398439095612b4aa9567f9026166cb6687d72dca5a6c6c58b9f15da59fc61e54b5886e52d42a74813aab61f5cb7281b52d3617843e087710b362b9c5cc8d6b1ada01ec2f484372b02204c2a756d3824e5b94b6956e7889e3892b72d4a30fae06d42f080c90f861f0432c877f2dc318b437856df834612ec2f156d3824e5b3462087d72d36363c48785952ac25a8c093955b07362bc46b88ba32cff01ecb3f55618736049cb6696a32dd6556c6bb8c47033637043c79560ad9f068c0da56a3872a35941ca96a31abd5b360d081b4ad47049c1ca96a5036a1784b5156a58fae5a6ab51cd590fae5a8c3b887c0ad47182c27b859b0f861b4c6ad96298bd210dcb14542f82aa50bcaa656998d5614cc2505681819207da233d56508ce359aab2d5651af20f84624556587c60f9c61b446788ce3552a22c7c30f8e1ebc3bf5443851a0a6c14c91d6a4270a4c14a921282d304ac0b44df38c4e1dfa6f5c0490b6f19840fb41278736049c6f585b70fae5ac26f5c1a12d452ffe0088021029516de1cd96a5026e0e541bf85b71b722ffc6e08d7707c65b825ffcdcd1c0231541f296de8b6f0e6cb52839509c20e54b52813707360dfc2db8d67175635e4a228c488b6f16dc5ff8d55186a0f94b694bff8b422ffc5cc81512d0205d25ffc5e5123d16de5d18d5f188251146b844e19ae6310c0cd96e488cf0f9461a41278736)))) (q (q (ReplayFast.packedGroup 6 0x18f446855cf8a0e1be4ae787c90aca15bc2fe95e109ad573e496892f113a50d426b85630bf9051e37c87f50f1e573a04ac5af012a051c0c55763828a16bc2ae855f0cbe031405f8449013a57640c557618b3e1464b43575f808219542498448a4d749ac8ff872524d15d7634a869319b15d6e87590910e4a4392ba1c7852e855d660a2855caea724044645749864e10829f9c65b0cbe1f1a7becca50d26326a7b2cf7d0462089411e8f649efb4fcc11b821f1ef94fce9f98f68ae8b5d148ea9141051a4842ba2d745051e0a648895745a2460a4c8df56bb9eba418410e904aad73087c9dc56ab822e048c27755338e664e8a52bca810d26295a88fd1b9223e0a4c9055517aa2e54cc8a6829d227554ce14c829b2501545e88f921f053e482a538ca712a2e29642898a4eaa2f14642868a6894e329f452b850314e1520e40388cea8eb0e2499d54398bce4cea8b6c127074544a603a83a2a22f445c8b682912251504eb5d87a2a7e708ac87a533b8b421a54a8085fe9e6b095c9b44de38cba07c24fdc5ab121d156633b879481bf5ae46f1407581be0e6c2ac841500ea2d5c4b6896b2db2049a3eec5a10bfd15661cd80df17525d14a098559174e0e545cb837f17561684a3a87dd1027179c5cf47dd902617f22acc39b01be01d45ab8323087f0fcc21041698b7617f206fd7452826168c03a8127072a0dfc06f842f02d235944f48c352ea2068457296ff0c06230c4639419289a3cd40a6948282d301d40b48c472e8a504c2d180df06fe0e54093843f1552156446388c129ee1a24462888f086a30f42f387dd187627ec04f9533187e5c8498f47ddae8a504c0b48075187a179c62385a301be05441bf8395024e10fc5548559118e2304a7b944d118a223c46194192d5610d42f5850d0fba04dc0bb846b115e170c26447dd80ea556cbac8c368ab301d4ba29413024e30f42ac85e727e627ea2accc3d0bce17f428685132e4230ec3ee8c448aaf1aacb4a416982a2049c06f842f2e8a504c2d1837f034205a450c975115ee5d2430188c7289a520a0b4c12701be155c0a8842f2e8a504c2d1837f2a4e231c2ff81690bce5b340a48aed14025d522abc1a10aae06d20b4d74528265bec2d1860325ca4b8c27b85091b16049c06f842f0882367c5008d992d9a0c8c35587d508ae15643af86ed2675037eba2941300ea049c1ca837f01be05a421fcc47087e30d20b4c1272e8a504c06f837f287205a4a66c57f07e64bb2a1cc1272e8a504c06f85a3072a0dfc6b296ff0c06230c4639419289a3cd42bf814d2872157279ad2ed28ae0f4c6b395871aa905a60a885a30aba50dc09b877102ea545ca2697492999037e03a81270a860e5479a855d286e05240a0877101be2b9457b8aa9128a2524979878903422444a0c975302c605a40155753a8ae2be4a7f8ae682d317dc05892df03961e9c1e987cb15f1037e0938f35286e1dc42ae8149026e5d14a0985a300ea150c1cd839506fe0c84ba9975b01be30d40b492f30116019c48d8125286a13dc61e97578bce17f206fc58b029a1dc42d181a1017e5a743cf891112365064a1a93b102ee01cc06f83d3038a049427b85fd0b7a179c3e58da281bf10840e580ed2eba037c31884bb2ead5d7621997578f72178ab4ec7852d395d4e1ca812700ea5d4c79a94370ee215740a497452826168cbad92f3123650d4b75975718765a6461e8c450bce144c2fe575b943a2864623975598425cc279ac075024e3cd450e8a19188e5d4457b4f35872a049c03a857f2ea616b4ba294130b4617ac1bf975515522bac97681a128ae10540da8af915ce04dca7f8f3512555d56093857f2e8a504c2d1807506fe27ecb759755034e30dcbab88c328325d66a7f8c48aeaf30f42f393f29e6b1e240a888c1289a53dc0bb847108d63cd445857558f1205442d185eb036a04dc61e85e70a1a17f446288c7111e2304a2694f702ee11c423584c90b8622c2ba9c9eb13d230d4ba88ae493f716b461d89fb13fe5d460d08c21280d03e607c80f300555d3e0818ff6ae97033c0a681c6adff14546ad443fadf610fc61d56fb8b46146c03d8603289e560221fc1510b5a549c61e88c725c50036006843eaafb55f434e56af83b6076413556ab988e1e2461a566d809201342ae5583812e0114135554b80f6365a3d0d48b175501d63d09745282601d4aa58da3291705543c485a107ce5aaca2447a1aa965d14a0980750b420e6c2f387a128922eaaa3ac7891186231ca0c88c129fe1e7cb2a8b98a89359b42ff47a1ae8a504c2f381272a9601d42d0837f28ea1e842ff47dd8d56027cb4a47a1ae8a504c093954b02aa01d43c494490b4217ac2a5837f1186231c9ad885911825134aed83532e8e05e43ee807307ce36fc5108d79143e0c8ca2587b30ee21dec3be87c30f421b8c34486390412115413554758f121684a3a85ff11864d6ca0c974b2916365a3eec02f2a3a06fc2e38199032e0144458813d08561f72aa5d44900ea5d14a0983951ab6179c1bf8d670b421e149f785ff1aaa231ca2588c129115126ba2941300ea0e541bf954b28925abc6ac958328e95abe1ca839b28922e5cba2941300ea049c1bf8d5b0b5a06dcb7d85a10bce17fc46388c1289a5d1c09b855f0ee21e7cac1c7851acd5126aa58419082a5d14a098075024e0dfc3c496ff28ea) (q (ReplayFast.packedGroup 6 0x51d2935d33724d553662d494d8ac6f16a4b1b558f8b52563a9fcc59927f120562cc881485471b1c151421383b6084abbdc3dd2f4d39ce7328e72aecf141cbb356f3846a5deab5cc6432d71484e14692129d431fb475054f78b5253daac0c5a92b011fa621587e8acd7092cb3555338cea54ca79ac03f1e6907962d496f283a307440f25845a6b65472a2bc15928ad610e2d5855cb08316cca3c54218b5a5082c1fc7ad07b25612c1ec6f92d3e1f32b9fc4f309e2117cb9f583b8bf6146446489010e614ebe2a193aeb00f145426798072cad5be6255976cab9f1eb4ae7543da87a10042019082a2070684b7c4eb583425dc24d9c9b3293a600c4e1983f1d6a3f7621784310c5218842d691029d6b52744d9983b019260f4c1c862f004a0a24c018a711fb926ce3108017019260f40fb98390c5e0094144949d3006270c08086290242048c08c8425083660fc75a85270d5a09c41f789b29d6b0ffc21784330c5e151421886290c421c4c29b85ad27ba128ca1b81b30d5e1ee42f182172fba3ad2c1fc0170c6600a4310814b0efe605c3e2583d8fae182c0918424b07710cc21896ab09da13bc16b841a9fbb18a4317871320ea437485d90db052e3f7251fca3f150a56cc516583986265b724e1c42f0c661884bac949d13861eccc01877f0f89270ea4e842f2eb218cc310877f0c5e18844e1981725fa1f12c0aca0b14062844ab789feadbb0fac20d54458c5218843598f650d5d26ce00f8629042a188400b81f71365270e317802513860a2c1448633026e18a4a2289f32dba1064c1c9814adbb18a4319862f0c424bd43ea8a150fae2844217975914421eb450596dd14062664ab78159294a27fa4d9c8e31365270e06489c2b073188400b81f71dde270ac1bc5ab286d60d621984310a5660ce07784eeb06310bc21886290c4216c42989103893a127c04f86ae9fbb275c4f386f913bd3dde7ee8f77045608dc881582f842a238ac16c5f5301560ae2898952a5874b04915871b25855b762d08a211416280c3c283e52db960a631086330c5e18a497a58278f0a247aa22c42f2eb218cc31486210efe51143e085d3302e600ca4e9815830a6052c01c62f0c424bf28d8c5e10f853f767ee91b1043a459252bca5714f93d96299980491c73d94c0188e321fe08bc7c25825885e10c42da84a2b0475c7c992582187ca607e3e5981d8ae606eac0dc31d0849606603c92e0b02f17840da43bd877a178ac0ac54508620e5c0bf87950b25604e1f78420b0235fec210580f8f661f0ac06c5b5085e10c435592f6b01710cc2a295ff834e1ecc2f14a6387ca57fa528ca6309f614345284a6394c6140452757598b5e5d62c04c4330a8a06842f1580791262322c02c42f086202742da849eb0073d947cf9123043a4602c00c25910a55ffe06a8fe685470a8c37857fd8f860f14bfd83c8aeeb29bc530843714f523c605a88f0aedf0e44ba3545581c63c3625b84ee9e0b08141fa837a9e07506ca7f4ef7a8fa06fa779c5a12edd3b062de85cd28a93ad67628eb51d825dd47714eef9de63bdc78282991ddd3bde1478ef69de73c3477982931e055fee1f58842aff3003c00c80ccafef011cb1fc65b08951c2e045963e8e0f1c2c3838638afeb08141bc57f3840a0ff2bf8cefd1e0e0a4c79257ef8bea17cc29e57ed83be07741e457eb816a0f22bf4cec51da20a6475c48df83a6237abf3d3c903cd5f962f987da90a32144199566b823e59aabf1c1dd051218bc0154ef7851a3bdabf0c5e727dd5f7e1ef83d7179d5f7675c8ee105363b12bedc6bd04e95f660cd951cafaf195c12f803f03e55f0e12997c2afab0204be9c7f710615f4631286f0af5709fc13e82132f560852be6c67b2f995f3e3408214af9b1d149d157cb8932029a109c629042600aabe4c67b04295f1e031805f05b95e363e0978d0f895f1606a8eb4af6317dcbd897c52f4e383e7078c72af8b5ec42fb8c4d1baa370e1f28dc2af8719ecbe0c06304295efe35d8276af7b1794491551f829e547a197c32f10a24f1abddc7eb0db53aae75e8eb9043a3aaabdcc6b90db94c162699304a6ff00f40534301a6fe0c02ad9c78f2b655ede38f82fcaf6b4f24bcb5559876655623bbc64d0eca1ddabd8c5f72f625ece1ef83dd07b2312abd8c5f72f62373c1eb8c56af6317dc1ea83db18d15ebe2ea85d30bee5a9c1fe57ad9da23b142038eccaf57007c31c57a98bca4fba668c3e519a15e9e1f383e318b15e96029978e9c1f0f8470757a3815e09da100c05304015e8608c9708af3f1af413b579d8c861c7c334965f27715e6e38f97998cd21a72bcbc0572f1d5e5627d9686af27015c0ff57918fc207fabc7c66f03fd5dd635e9774af1b1bb43ed578b816203fabc4c0570cda07fabc3c6010c0616ec2b184d8acaf165cb2b57858a12180aaf6c5e72bd95e0e34e9781917e20f2bbac0af2eea0beabbfd3cf04ed5df62d9890e869f0d3c11a82331f8d0d3e8a5823f1edd0d361a7857306995dee11882371f355de601892d4aeef123c4075775a6fe09dabb9c0570cda0bfc9c181feaee30fccb7c576f81aa1424a3e81bcaedb113c28084d8aed703f4a5957698626106a739ce731cd614047454e658a263992bb3c4fd0a0639a2732c5070a323992739c4fb0a1a39ca384c70908ba13b2b14c5992c515d962cf860291a3) (ReplayFast.packedGroup 6 0x14345964c07980e3114c788db70bce35d49f78dbeb1e30e5c0d387b32ab60fa4a38814331bf0f1c05a82a12ed20332603cc071889636e2d7842a980f36dc6038dbeacd30fbcbb44bb9977231125fcc45b30fd2ee65fc8bb917f2053cc6f96691d4a37fcc71838b118e5134b8d9746acd3637c3d981a7029e1e146038df7071659341f38351065659a2603d48b1ac52fe65fc98df180d59162d481790f4601cc344826e980f636c5fccbf9174e36dcc7188c7289a16a43d981a707d20f1419b8335078e301c1bf8393194a2854b2253498b5a4d22b22c1dd061a081414382852c8259125fccbf9188963be76087ca97f32fe4c6f8ba6b1c7179cb964bf997f2638ac76d2d7279a187c31686f10f89638ec708bb91b6e16a42f3972d118e5134603d71b29bd2ee66038c0f29162ee2c70cba70716358a5fccbf931c14b861f2891e97f30fa4aad81a70f660f1c1e28137008602d419a814b31c62fe497058eb872a0c84a384bf997f23a045f385a30bce537cc74d44f2e592fe60ee8bf90a1a29f46038ea52e624df40a787852a4233e4c4cc08b31312fe62d2854317f2053ca6f944d0fe2231c48e976514fa3a94b9887852a421e8c67c8689072a0c84045820b04dd2fe62d28c07181e2fe42f397650f0a2314463888f118213343cf98e78da663963b887c4a5c302d406682a50542106c1ca83590d6a02a44718b7b159a336c67c814f0a3601ec97058e3816a556c021837f28e20a8418980ccb1c3636cc6fc14f1aea6376aa78dbeb1b7301c6078bcb0bce248a970c5e725c13c162be857f1e092fe625484ab0bc617d45fc58d9828a626c9c4818ab1af240443858d586fe0e140c8815d13d25762c69c3911739634636c88fd91fa1cc2c67c2ef081d63360a794b6b0ab1a4cb0a57b38d261a5456153b5af664ed46345737818a556c3d981a70be60fd4c2a854326c2178c2959736b19716c429193fcb193529c0df58c787be24942b39346a74f066c1eb93a7317d631648182ed1921630e25580d5037256ac26c48ff91fe1e8ac5ac2f505de3242a63c1a7263650bc1e9832b081e531c1a856a7a6b65064c5a542f834e1eccb53540d82a205d4a1788110b9a5064a0658c1879a4f8ac5fc19b07ae52a247ec8fb11fa506444787cb2c1b16f4b0658bd86860df2c5dc79308ba4cf2c5cc141029200aac5bc1a707ea4c6a492c78507be103ca54886b0b9a2492b3dd6410b62148c22b849d094a0104b3d58b587be62ceac285cd2a391b5e36b86d5117162c61ec9519307d62be1eb814f2fb24c2c9ed58ad821e1ff4c55d35b283206f42e69584b0b716a41c887a2aa3f16a4a8f56d78a2e1b642678731110f221c48256a18956113cc2d56758c0e15ec27953198a1e145c58c524b84ce59d41365249ad4206d28e0d1252426470279fc7890f0a375279bcf1b1e6e1c7c79f5007834e4c627ffd0191ffe0a4c80351d78c56077431896d6a38f471c8ef924b07624a028e3d24923ae0eac8e35249876e0eb492458a9851218740fb58a7886215142c956df80421524b6f58a58db21cb2c51c6230c561ab4b5758a18bce17eac4fd3a30ca25f42c4ec2ef0db248d2c4dd7590b5e558c21555d98afe5762c4cc0e7061e081c092807108be14da8fac0e7041e620288bd11731320a6c14691f4b13348fc14a91c2b12f187431286b2a2b748a47ea822f22b562560ab8134b12715dc2c2818cac0315f4b00589184260852c47c15b00e157be073845b2bdd53562da809d29aa5822c46d4450b6a027406295430c4618ac22586af2e3d622e18b852d2aed622621b8699257d621e6c986f91b1962160ef81db06f1620e2c1854706860de2a69c57b29a5620622d8070b04b0f7c1ec8c36a88b0274a229824b0ff129424f8655089561f62d7985eb0f7341c1768ae6b0f3017c01d80a6b0ef284450693fe95bb255456e80cb264d4a5e2da818b031a02841cf4b03995e0bcc58151eda3da49341d89296b0eb069c1fa9858b0e716d4bac8145091e062a59fc5170a2613f459f54c18c1214ec30353f58a8217a445a40878df20214397856327ea23ea042c785298100060428001010d1e763ce85650f4961c6287869327f161be3869610b0db5064c1f586b9442287c9ff58698f0a619e37c87cf29025c1204ad75908560254ab1586582ba026c1cc8190933b03d498e499b93362674015586382b602440c55861850a09ec066585faeb210ac3be95c4917716cc0908606885705142af43b98f0a166c3cf877306a60d541a887850bde15042cd85e911061e8c3cf842b0cd6017431f87ad0bde1a540ff883711721b5437a84ad11760ee445a57198c3a5c62c2ec70d1e29616e3c287ad0df2570a204c3cd05de1022c2cd55b00866122c2bc5b10a46181ab9bc1a7078e02fcb9b58558f66069c1fa83c5066a052ac24c7b326360f1c14280ccaf4f612458b83dd15f55ca618b82052f4d4e36299972889af12ac37c87cf125624b4460885b113a240426b872f0e5a15c42b1845108a61a5434786d506a20d543cf8765271a07fac29c5ef283222bc2e29584b0a314ac303857b0afe13bc2ef81c6b09f17a4b61584d82c604ac015584b8c56076c0ee86310e260b6ac24c3d507b22c22c23c6950d262dc2bd3c6ab013e5a6413595830cc65a02bcec435306d5dce118979ca8eb0894bb953378f12))) (q (ReplayFast.packedGroup 6 0x4462c85c82132135134a6c58f788be13d2baad36f08921582b30cba507160d1c89487d521691fa620e87e91885561e13d82de8fd310743f48ba492ff12a44bf47e9883a22546b087e9029e5b041f48dbb0faa63dc3c296612b0e328ca908d90ad83053c6b9954f1b7556b63c298cc8fd3556c2d48d731b7652743f483e50f5a1e14ad655798a5a1c34abc566791c6328ab1ec5f508ae4ebaae4c44f3185562e13d82daab0f5a34c85545b8f0a5482a1dc20b005529ce05c82e0946303ec015441d912a28c45398b57068e599c0a8838b0f12179c554851525c658f43ea88c3118e304c42c88c1289a0c8c03a9645083a07e41e9835494e728c41a3889528b6599cac385a10bce50ec53985fcab0f0d1c2d085e72b160c9c06495872c3e5722b33d1292939561e3b8936f2b0d57263c4879f2a4a1e6c1bf8b6b0d125a6404f891504e1562e2d085e70bfe29ce461935b2bb629cc5cc545b8b42638c46388c125e6230c9ad95db0bce51243b88a2f1af150ee28685151535202e2f385fe8fd31f54c0b87c08ce71504a9d854f115e04a421d805d0ce604ec40587e894e75fac3c485a10bce29cc28a85fd118e2304b3395c894e7522c5514a31a8b62d5ca2d8895146229cc19385a10bce30ec28687d52ab610846249755186d29ce61a96c118762aa4c0392e300f650ec4638a7311125134ac556c18bce0fa461d87d50ab65984609545b912a28c4b608b9728b6574619395d0a8b7179c5ce850d0b4217f4463888911822a4cc8487d507d228bcb30877128b62daaa82d50504e161be0648b80aeab0f4cc1356c1912a28c4b60975531c6230c9ad85e72ab66434a4e855b072a61bcae38c96aeab2254b6098e3119e201c463944d118650649ad814f146216842f3980731c20fa4c88855b32265d5455e5913829e01ec0bc811306fe0b943ea841cb2232baca6c87d52cc2326ac86c14f1ad6553c6cb58078a1a145457556c1aab6053c6aa954f1acd28c65188b57146230d4b609807064e4f74217968d132a1f54a4e81b52e6210842ea816708b60d8c9d75807ad824dbc3b8968d321629ce2d085e71552312461b851525c61e143d69687118e0f4c4608a72ad831684a1d832718921f54c0b98f7293a1e1421087c1186e0dfc1e987712d8150eec7b87d50b42179c6208aa9189230dc28a92e30f0a1eb4b4388c707a62304a269661182601e41c981710f3e1dc42a687c70da6601a518ca31064e50ecae8c7d5302556b61bf95850ee254aaa1dca310a662e5c19385a1036a0654a1d5587a2da5272518d5872ba25a349b793dd0ee210bc220990b321a1decad687850b42179c2ff88c7118228c43cf55ad8faa16842f38aa3131217fc28a88c3118e4d6ca6788c107de0c54a58870706fe1e7c3ce85730ade1a24ad6875d0a4a2ff2c87d3ef17316436c7188c3118e4d6ca0c944d31c3053cc70590b834e0fa4c2455d1ab0e5744c7b85e7321128c61f78a30b0bb1494c2e59099732248c5d558f787d2069c3ea8a2f0f661f0c1e286e9066e1dfaae8d8e3118e5134461941926b6053cac395d131c363843c295c731de0f4c57394d90faa598464b58e195f2053ca6c986f9af25f641e98ca92eab1f54b3055d1b1c6231ca26814f07d257443c297552fd71dc45175755b1c6231c46085a114e557461f48af90faa5364b308ca8ab0f561cae88b96accf0dfc3cf55d1a6de5a342f385a10bfe230c9ad95d11aaa571c6b355d1834e1f543bd87b30f861bb4b6496672fd5561e2f3916d2b0e57245d68923177957263ea9658ab0f45b42f385a10bfe230ca0c94899ace1e14a4498eea877053cc7188c3118e4d6ca26951d03720f4c067841b024a0dfca1d46e58dca18e29b8c57d26e15416ae880a4a9130f4ca584eb587ca561a6ffc3ef0835376e06782e097730dfca444b05862a1082539c79f14630dfca584a2f8faa512a4bfc52530dd22565dc897f1b0a515c51796cd1b6e1e24aa483d302b24ce42f38dbf1462145427d8af5142a03b4539889494631684b4387ad1ae928bea2b94232a920f4c6fb8a2f1462372c6ff85e70b421e143d696870a1a14546ed8b05112a54124bfcbb91b0a3ad46db8a152b92641cb668db12846638409b85a12eaa25fcc85990caeab5724c8396cd1b620524a1198e10f1216842f3984d07a60fb4baa8c0f17ce63dc5e55755826e1684c859754b1f31e146ff55c98a965b3409b98f89d6b36dc75a87712b925b34c83942331c21684c848db10b5a50dc217990d94265d56021975515e9642609b85e70a2a17f44619419321625fc4c08c012d1a64241f6984cb2170544a2855c98b42179ca1181a10a96358cb668789249236fc02195c92e1e5c440af8af507a635d499c87ad01da5a1c27d8da8ab9304dc2d085e70a2a17f446194192b9225fcc8483ed13026132ae4c38b02a25722c84cbcb29fe303ac26c1a1309a4bb275ac5a128466384c8387890f3e246ca1a97570a2a3ad457a584d839602c4c265907a846358ac82d68f29a9575625195d509412ee65dc8d84b207196c6ee545588ae5152c80c43725714c8e2868437264617f2c7fc3c106b20b6ac7ec4f109ea115c29f58fb959a01ec66d4c07901e15825dccc07177163e66d8956f1b2563de3d698f58a1a5a1ac46c0bf0b6a529404e858f02b65764c3f988d03b607640918266b1e7) (q (ReplayFast.packedGroup 6 0x106c1f58dff1ae636ecad98d60947b650c5d2497d92fa2a0cad68a3ca9631ec4144543b8d2a5bd2099d74102654d266f5880f306d4ac62ac8484a4ef03ec03852238b56157cab19842a40f0c1cacd431d891e4e24224413387fe06dc19187150266050418e9223240e499e3d981a724ae63b49e6944b0f8a105415383c6a4af1ecc1e483c52ff610543e15207a4460dfc099813707fe06dc1918395174a16a40a7837502ea1e143f88cfd123a58da18ec133026e0ffc0db8323063a481c91183952c76495c20c841321a1495ea5884152fd5488e0998137240e37fc3f4813724451fa618687e8a44736ecc948ba4a40f5b04b5b8375174905de2d4814f02ed44de22d93ae8e17187cb70431d86260c74894831d026605241ff81b706460e5438580c926d235ccc898d130db2545c20a924125460a648b7470b81920e5438a989f302605249ce87bb082a1efc38591371a9a0f9469551cd8d8e0a2289bc149273a1c542a181b310863bbcba285e32eba1b149a4470ba2a2488c94292b10532590a18ec13307fe06dc19191cd24ae59a4b6093010e160c7420b969724c51c2e09983ff036e0c8c8e696692d82052438580c926d235cc89b943a8e1726cc06496c10e16496c9039277053a344a385cdeb0e16564292bc7c7084a4cbc19087e9024649e493384c324dd44de36c925724060a6489b5591817e6452922c08b0416099a8e6d1cd0f7e59a4b60943124b649146b98dbb174a35841da9590a4bb0a4c68951cd8e2a1094c0d841f0642627c6f182b30fd249cc89c91cd24ba1a541498c90a4cb077c1b497310116099a099d55b0265132e26585bb099d04ce099926507fe06dc191975500ea58ecc2298170f85611620a84192fd7648484357558266499406480c5302e1f0c3e2841508321df40fb8d7332265b16a8b8d12a8772e3c6a696c51a3d4c0698083e507c237ea980ce3907ce3722932c3ff036e0c8c0999265260250ecbaa563bac76302c1f28bc8ac77053c2d497eb2c766462bf5cb1307ca2d32baac0cb05565d54a58d921212950ee03a8132a6030ffc0db832324ca01d438a989f32221bc436286c1036a069406680472e6a5a342b0857b0a7e5d743df84ed167e4b1a932d9110e2a03140da92fd2eaa02fc4219803034618c4360802b24ca0e8c1899812a4cb0c84073820705b912061d88d72863334ac5c795ad1a9904ce18c81b5034a065424083ff036e0c8c0999265019a0c1c5d2841b07a61fa46ff94b0a4cb1fa438a80472d1a14fcbae86b52fd649942619268826704cc06582ab2eaa109218cc3ff036e0c8c24081b5034a4c0418c841b28760fbcb6054b1ad6e52c2a1dc1b507fe06dc1918481034a4c0418c841b07a60654a1d96b7174a52c62d4879f308a2442a1dc3191bfd4c0638a80cd008a011c01d968d0ac20c348f6c27104ce19ec9804133b222210c0da81a50bbe1c5406686f1008e5cd4b4686c1026615842bd853f09da1efc59f91ed1ae512061ff81b706460324062848129624da418987e928765a5e36c8d12a96303140648715313e6444baa86f1084a1b0409187e924f649bc38e9272890306d40d185e10baa02fc06280c90642109420d89b32eaa1f143be936d03ee12046dd96c128761b646958b8f1a3e16a4b4b543ba406495ca589136890350ec2ae8449013e09c4133848106e20dbc9d757558f7e6444baa594d80f23d72ca5c69519ad6526a489476b28f1c54c935551891a5542ca2c20f06f9650e6518695029e6484579851729b265063988901102d64fe09683c4b27b615c25d593ba71607eac9cc4e50bc564de0d985e2b26b0e4c5c057eb8e2a5faaba7cf632e9e4252c99c785029e5482c98c31f084964be1838dfea87715fc2be8379310a50ea1bac14f06e964a60a79928b25b17cc0d992df0bc6033429584bab257035426c59298f0a0dd2c93c6951ef96496602843717d563e63c498f8b247198415481f0a05740ac0b78f5eb2432bcc17b8ca28fd31fa45d256c1ad822e9293ac20f06f549c690192710e3e49d2c8fc2a12bf5647632f991b808e112ac8cccfd07ca32eac8bc5790bc56386c708bb707122de2c88c6590cb61582c87c307083563861c58393195d5fae29f8af30a2e436ab60c38b1ac159e618a8424ab93066cae4565d8b36169473c54b18532344a985d5fb079128be22d84a4883b01cc0924323883a0c8c9858a2ea91313ecbab530b826e1e840aa98e30716513cba34a2f974a225420e832302aa1e2409b838b2fd60c8c1c585a9083a04dc517838b02aa38e4aed930b2e8d503632e81f6945f0f9ca064323883a2254b3c8323145e2e5a9f4c7d5322128be44a841d2cf20c8c2d085e729122eac3c294b106fe4fa451755fb816a0332a44c3230bce643c5d540e381c657ea191c5a1026e638c46188c728325134a6f837f064652242d0813731c6231ca2694df06fe52c61f494b08647168409b98e3118e5134a6f839306fe230c9ad96c11aaa32543ea97d906465972b60c5a1026e638c463944d29be0dfc461941926b65274c705679974a225420e96c11b7635843c2814f026e59e4bf5d7eb06e959e61bf839319461f541919678b22b2834c5c591387ca36eaba4c661273559863ea97488fd30e4c651441d8fd21074b308894980f4dbc603591187d65d22b25c8212c9564368ed91c50532) (ReplayFast.packedGroup 6 0x17540c4803b31265d243df925d2b3628fc15781dd05960b349938065012213d429f975d0d6a4afe59f92c2a4bb062450688769e7b062401d960102ba0634c42857b0b6a21dc29f975d0d6a61e405384ef00c62cfc1bc936d25892b762ea81890076624caf580a1011e566c1458add0c4618ac0ed81d90d5a09a256ec53f034a068c0158add0c4218a452b85170d5a436274dd7590b5e0514a07985f085e5a34c318a0d264d39fe27a874109dd2a5e2e484c890ef270c05f949e8aeb0dec1b9879106850c660a29759073606240508041313504ce0998319152e15d43eb94790b621c54709984710ed384e093830d16f10c86093832116f1335e17896d6997301f47e84bff886e143c349859b0be2066c3d69585125224ac496892f27ea222448093ed095211d423e844d0ae250ac0e04575952e15d4a3c87d70b622e3c5ff837f024e2a7c054814f19725fac7b1975500f6553c65a4cb98e2a1ad42d497b3257e32e45888b4d086e2c3265cd7552dba2cc25ffc71528f216c43eb8b79061a1ad4c9390e896232ca45888b2d8d262d32563c69501092b0e247848d04e22a6e02695e68aeb0c4c9a085a9152e1c543eb8b792c06182c21096f706fe049c54f84f707a61ad42ba85410bd22a6c56186951b2e2d346b54ac38be232d466a8cb919bd15d638a86b50b5215d473f8e1319ae2a8e34a8b4c8aeb053c3498f3d0aea053c2d485f10f0a2d34b7396248aeb1a4c2d48cf71d3601fc2ba83ef2d7d2a6e34994e6888b111c222880f008219541384a97952e2a6c55194790fae16c45c78ac318022f9c186966895871f5c305831f0e9e1f0c2f081b500862ffc0664aa3864e4d041908c0117ce2dec35a87d7171e622254dca9728f21f5c2d88b8f061a0c4c0548a9b15465facc7d8f6295472d1459696e115992a6e5c7860b0b525ab43a787c70f861dc42f087b3036a497409b878515860e4cbf596c7158d2a5eae4969728f21f5c5bc84210b2a16c41bf8127153e0f4c5c78a97180259a45f34a97971e5ab405485f1308a2a8c54b8a9b17822f8cc0d8be095371a6403e8b4d1faa10dc5e34a97952e599c54d4aa3954664945f5807d1fa961162f88b7716da2dd45bf981b8a8217a465c5697a9464d046008be70fae2de45c781272cd32dec35a9888ab932de4093969728f21f5c54f85b1084202a45c783d3024e0dfc92e95c92d5a59a2ae4c7850b5217c456197eb158e15042f496e1161a2c9c65cc19b0f5a12ac2e79584958f2c44b338b289587053c65c8ac3296e3d8c03d8cb4958715042f88ac3158e2afc255844f03361eb49fa88809973053ca5b8cb8a4bb182c27b925d2d5a5d54ae496e116625fae03c8f62ab93053c7198b471d36572473f575595a2337cb7ac07b1ec55b8621b807f1fa95b7634c807f1fbd5b060548f62ad2f2de4093837f29464d043eb8a9f171e4974b34c6b50b523294b3498891b2559a67178e7b2ccf1a645a6525d8d6a340474298891d452e3e9f9844496f31f5c2124b4d8f0a1eb41f29502863304cc18c8177153f556cb1d916c8fd3187431286ae864701249cd43198266497418c87e906462f240d387b3153e599c5a683c6953f0c84aad963b31c10c8e18c8c0b24ba0b941ff81b706461eb41f29585125a24041868313060e2de454f8b8f0d2a145cb21c6d90e611fa618c8c0b0f0a04cc92e82e507fe06dc19187ed2c862a7c28b830d060e2de45c786950db223fa18cd25d0fd20c62b33c3e92d812d36aad8043323d0c665a6964324ba0b9409983ff036e0c8c186830706322c4e0d383eb30b10c663c287ed06321b64ad68b130a2e32ec34a88fe969b590c0a7925d07fe06dc19182e5061a0c1c5a68cfd1a9a145c34a94d90db26502b21c31324b958ee3d981a707d264fc92443b987ca1eb4ac2892b10b62304497892902aa0ee2b1bd64d07ce0d42abbc79f12224d6ca0c959f2a394976b6e8176a38f126435a43bb8a4e55da0eac1d503ae0eea541c8a72a7528f6024940c82675d04099497d825a0d0a0bbcd731b7656b45d2413382661dc40bb897d034e556c3d9944b0292106420b98de92fb05dc099877107fe06dc191897d0f8e10643f490b10db20c1c18c497d87fe06dc191817706261b4c1868a3c872b4974943417782661dc45418177072a069caad944b02921054c244395950644a4b1b81330ee21f143d787c7302e05041a18149150610540bb897d07fe06dc1918395238e030cb1d8839273650dc310857d0afe6514c5c563b81861f143d7981702820d0c0a48a1126fa62e4107837d0afa1e4ca1b9513284219540549666a38f0c64afd86d9238e35cab1bca8322521b4c0bb8a8307fe06dc191839514793a0e3c9879125f50d6e2b0936f322257120bbca8306fe04cc3b883ff036e0c8c38a80c52c6e069caad80c90f66512c09b81410f8a105492b92ff3006499c3699591078e0d6c1ac9731072a1b1ca0580e705c2508432d86f30e265d74a1b845f0b2a01c40398e8302ee302c5c78b7917ca1e14175850f11fd3a0e40b87f11202247439587a30a1e1e147415637950644a40628a8306fe04cc3b883ff036e0c8c1ca963701921f1c3e29369082a1e9c6b999132a2e2e3c6a68c910b5250ee3c2943b2b0958de06480c50e2a2844ac8973100320fbc10780e705c20b643608288ab23188c31886f09507))))) (q (q (q (ReplayFast.packedGroup 6 0x55829ddd5471ae94c064068391029e62fc98082f927764d040a7954f15f14eee0a78391317e0be49fd8821289a5d1c09b88891182553cc608af9072216a406480c524464d2e6858d110d26143ca3b843729f54c0698094cb029e6372980c80d0722053cc57954f31824c049a5536d8bd252529a5d54b15f14c06aa380c91a2906e637c970511422274413892d03721734ac952cd8a46115c2d8966531954b2e32d865109394b162d488c1289a1e8c0bc868900e6632a95fc517257d380e3c293412a8e380c3038e0b0a5651dc7038911299e1fd2382c8f30e094afe21b94d0a57b0e440a7878907b64a7674d926b90de103a933c7a527ae4f6a92ec3910b521e141ef9576a4a3030c9be524f8e1a1d6291cc51724631b642665207819e1bcc98b51f1a6ba043a3efd0d30fbe4362072d51f01ca205a8f6c4350995475ea6891d723c310d43b89836a3af16a403d869302f24f5c3ce51678a564d828adc28d228d20360a787e39ad2553c6c4413b8fc6203409d51178f120e143cf50378ca21ab2810c2f50d2a4e9a79ec4ab27e93a6e1c888c1289a216ca7b92f32ede4f6c1a883550eca04a474d4f3b87be0f6c6fd4e9b86660cc446f4e5f817e03149be4e0981ce081c187884305b937fe9d897469a8f351c5d240e981d25cfa6a3c17700b2360c1c8814f0b52069c6dd8add87be28fca424ac387ea0b821adc785029e16a451f891110221e7c0ba8771026e0d6c3e24a3fa6b65064c594a0f8f0a1ecc37987cf125623043cf877128961cd43e248778efa1ba43e245cf8f5a173cc1f40018002014cc9d87f290bf1f0c3e0877b25f51a3604f84a48983227445544bd897a38241ef8e38897b0f5c1f28e5e82674df489b40598266610402c4481a7b20852209c6290c661e54c5343b983b6475a1cac6210c521ab2196c433096e4ffa0eac6790d590706c8f83072b7e0b8a02cc133097a2b741ca813f00b2069ca2587b3279a5ff202cc133072a051456e84bd07fe016444a8dbb03820dfc1cd8d7319461a5443b41c19b76109418683b880b304cc1ca814515ba12f42f896b7260236ecb3c837f073635cc651819b0f5a5614494892b125e217c460885b27da075420984651b5e283c6b085410b364fd40aa83512a4a1e8c25584ad1106070419687750d1a0162209d6b72cba1e8c34c8d90872b2b7425e813307fe0e5444a955b036a17843e1884303460cf4260839b034a28fc6518a0d0d2a104c35a989f0b6a618cb8a4413a53a494424091f2872b12f409981b50bc21f0c376955b108611543e0865909820e6c0d281a315ba28fc9808ca3141a0e542098ac30b6a618c015803b008e534c2518747093d2b0eae297590efe189c3598ac2872b47841ca915295875d640d181a50bc217542ed8d472b36527c561915a9a8f003c01d982e95bb12f4099839728bd13062128189036a624c01d811f0baa1784acd82ab0f8512f609987d5097a0e5c260955b027e499a260c133097a0e6c1bf83ff0faa22546518695098205146dd8d7310ef2d342cd8dae89830ffc3ea8895026612f41cd839719461a549808415083206d486586b50b6a618c51f84c1264e032c022989f2d891306311862b0d5d12f63ea8133097a04fc260841710ee2b740d387b3078e0f1415098ec95bb04cc74d88771b762b741ff87d5112a0ee665183b91b5d2b7618684c0958736bc21b8d9090ef130420b82e5026612f41ff87d5112a0574c78830d10ee52941838dbb194635cc5798d130f0a1a541f2851731a121dec78813f02ba15d443b83770afa0644031976926fd21dec78813f02ba15d441a83430c661ebc3e2820f15b9130620d83eb098118d6c7683c8898304cc3ea83ff112a3a6c31a83ff0faa22540998e9b097a04dc2608073014236bcc388d908983106c1f58133097a050c74d87d5098216d499285850b16163c0ad8a1130fe623456195d50d521a8cc3b80232a264b7a260c133083637fc25e8e9b09825adc1e98143027e0ffc3ea889531463cec29f8a3f10ee351c06180b11e7a28f40fb865704de49ac16987992e7e4afa79ec3d304ce0b4cb9f8dbb1ac236440a38da69a8f00acaec8207032215ecc4780cf01f62cfc6dd98691b4d21de29f98a3028604fc09b8f3d018602c405a8d47147a07dc32b826f05a65cfc43b4d47acba09c413386890cf61e6c35689130ca24c8488b953b1a8d3cf629f98a300565764103819104ce4d2c137857b08aa19d4c4780fb10ed3cee4e180bf00565764c4c44c188364cbc1f587b9028604fc79d93250b0a162c0ad971f14224b7c35484c100553cee3ea98a323da37ac33080c30efe28fc313802b040e4d2a56ec13f03be0d0c9ff80c30e1521de59f92cd25961c6c91844bd82663a6c1ff87d5112a556cc0b8189036a624c01d85d5034612f43b887c510ee566c1558add0c6b37fc6d78dbb19460ee66b08d7307120ee225ec133036a17540c4803b3126605c25e811f240d130631a877e897b04cc0da81a50346177c0c4803b302e556c74d83ff0faa22542f8841b15ba3cf4b5b833d24ba1f149ce97f72ff6284443b84bd0b6a618c506802a897b597429f975d0d6a61e43cd8f3b206e459c94d92c520424af48f8924f2472244401a864f097a1304aac93ba90ef0624064959110ed4976099841b2ab61f541ff8895302e06d456e81a30bbe) (q (ReplayFast.packedGroup 6 0x25b45cc82f92d1a50841ef8be3034e1ecc43585e3081e12dc1c28b9726fa0792465c5ab0a862e745d5896b12da50843c289092a9e56cc067814d11962e5a591c1b923ae040423285ab16465302966cbab17421e14ae64b23a59614440808ba705f21a4c5d598c7070a2e5c591987517312c8e3c285a5307e553c4958571118222245918474a5971f4c2949596a58b17a427f84ab086e4b1444c888f099147b622b85230b624b3424e865f25961f125ffc7850be2066c1f287ad121256140678929262612a445a4bd58b365282267c7b3086e17a42cd955b026e5b0c45593211126244c26798e70f352a661f28bfe91974c4c0f2c8cb0f2247b2042c0591a8e2a640dc81e5010a2a4a5d9c5f10336173a042d34103722f540428beb17c21e141ef86f90f9e24c443a80c931a6633c5c3408583722f54349850f2692021428786930b4a2eac5d98bc5178e113c3fa84372a152ece28786930b4a5a84c1f954f17ee24ac2b8843727d50216064955b026e02141c2973717662ed42278814810b143c34985a51756335c5fb8b8d05de02129a4c1b917aa1a4caa393410be6150c9b093bf034e03243d9980b2ab603142f1934902460484c96861d0c4a18b436286cf0d5a0f1c1e4989d25ae4d54932836911c632429dfcbd50a1e2e845cc96a11755481e102826a97c71e14a0c98ab240e1f3a0f2c1b903ca2a4a47fc50f29751f7e09b96c283cb06e49a091670a562f5447f81e531a61a4c28787df086e2e8a47fc1b917aa14ac303857b22ce4d0447f83d717c6432407784f301920b0484582ef17012f8e5f188ff97822f1c349850f277d0796aad8137019206e45ea934122ce0794aa586930a1e335c6028b8d0f0a1b6417788feaa9706e49a08b9c97c7066c2f8850f17c62fac2a085e90b9e12a4c194bd5aa8e2e9a54cc0591a8e06e454c93412a8e2f445ec86930a1e552c5ea91670a564efc5eb554baa8e2f645ee934117a2113c255850f0d261be4ab680c90db23422a53c19b07ae529c0de55258a2e0354c33551f855e53ee36984cca9e316fc2de81bd03265612a73c785307e52dc49585672c315346c55886aa93f06fcad59300912f169496288970f3d517e2a788ab26424d0c48994f08f3b1a543ce4c7598ea1e7aa15c3c717fb1b3c25d44c1980a2ff4c9292c50982153a9f5c88908e94efe21b87de914f229c2a753bba62e632c98cc0cf27d54c0627f84d8a58b1444255962aa57b1e1448451d783722e6a73dc5ab0abd1e961a8835b865650ba0dcd30103720d6c8eb8e7b07521e9417c92c5257a359a962d34130e949c62d884570a46127a8f6c4b5317618e23d2d30103720d6c3d291d78722069c0a78add8b522b7273dc35b299636fa69bc431277d1e969a08af886b706e41ad87a50722053c8eb47a5a60206e41c881a7029e16a456e835b26021ecc0dc8391034e053c3d28af9019206d49248d19026e04b4177976f078a51341e9926a8f4b0d6c98081b90722053c2d493bb026e5dbc40b87f12686247473d8d3701922cc4349850f28ee1e942b787712f3a11d269bc7b315c634dc93886930da663943d24e7b83724c041c886d924e22be21add3010f6606e41c8814f23da4b141ef892524ba5a9c1ad877110222234a2587c527b65dbc3e986d300f60424265854d1cf54b160dc91ed2602053c3d9954b27b64b1468c91e11b7d4b1640b880305da365caa592bf8a22044a8f6c1b907224c040d3814f0b522b7457c95471b7d47863e99702a3af0be449283910a2e365c8eb92bf1b69391e23588b086eb0e2c6ab41b986ea4d0498081a71c8e47841c9838b1b12053c64c89f713ea355c0dc87b307ea0f1c1e28287050a0cdc19a967a83732ba40dc8d7ea3c3478472383750b624d04980814f0f662ba428b8d890f0a06e46bf84570a464b1444893190ee21f1436992cb259a1a24a8f807323da127a98cc14f0b521e7c48d93b102f201ccc3f8047093d06e628b81b8a3c30dd4b4693412602069c3d98d8906b60f4cc2441b981aa06e2723c375299636126ffd8610791335e2f486932d862054990856f122651da58cc7fd021d0dd6980814f06ea0dfc1c9838b193235ec6c48d570f0a2c646c286930a1e5cdc574807b1bfe36042f4843719ae62dc6844dff8b524eec09b8173102e1fc49a1891d08fa2c8e8f0879a963335ec3d987d32a8e512c3e18ae90ee21b4c37685112c5236049dd81492b2e4d243a787472a090dd6980814f2856517c1ba8ae91b024afc6bd4375a8564c04a2f93190f66053c9dd8149026e2c648eb8e470f0a0dd258cd301277604dca15945f029e2c8c58c878528ee37fc48d545f8f66069c2f980c92ab6342405f80c50db249c49248549025a178c1e283c90d9e64b425d82cd059659d2938c0c52ab6069c06487150f6617cc2a193610bc6048cc96861d0c4a1b1436786cb0d5a0f241e3935524e150ae98087b31b0a35ec3e9954728961f0c57487710da650ac28896291b0150ae2d4942b0f0a4eec09b814906eb0dd43b898372c5e1f12a15c14f1cc2391c3e9851100f6565c0bc85291022395c9ad94cf089e56ba9ddc5ab2e6a488a980c80d26024eeca15934128bd217ea89885ea8bf0e440a78ae705f224946bc542ba7760e446bc878507be28fc6b593d7922251da9ddd3bb1af20e440a7892524ba35d4c3d87710fa6) (ReplayFast.packedGroup 6 0x3440a993210a9e54ec21d813a914f59746b98daf1b2260fc2f48437114d22ae222842b01d2079404288ab12ff1dc4c6d965d0f0a35cc6d78d91307e2424a5b98b1086e14445f148ab8f0a016422284bd085603a40f2808529ce37dc70a82f30b4a32ec3cf8b8d122638b4990936c888b36ec0f28445259a25fa449c8a5115650644498a970f9525fe22281e5085603a402c897f0ee21ecca2587c50fb61bb46b08e9f1a2525fe0f283df0f0a0214c3e965d0f3e244448988c128324c84b2587cb1bde37642de9494888b07941ef842b01d20164222838f1b2225fc28887710f32512c3d987db0f8a1d143a583f5255125fe0f283df0f0a02146518d91171a16946d784370bd2153c5ea88a50d265064c558db70f9e033c37985cf87ea081418882e0888b07941ef842b01d202146c884c509e60fd46db8ca306222e341cc84451b5e10dc92f44f385e61a64c63442b83ca2ffc279877112fe4b346dd80850b6a10ac2e7497f9b7625fc0f2838f010a5a3c651497f810a16d4279877108562ffc2e7c0e903ca1e142f88d731b5e066c48498b10a8217a406a82f90b9e369c4bf8db689e701645ff84bd01d2079404284f3259a36ec2da8b0329ce37dc2b3856305f20bcc9558e351976389c2abc0a10aad13ce2798dba901362fc2b98c7489e7079404280e917fe016425e8809071e35cc6518ea5307e13cc4948137028a4c84a9d8dae9013539c6fb82e505f20bcc71a8809197537de3c289250ace31d2581cf3b2d6e16d45818df70f3e02842ab932897ff069c04280e903ca01643d997ed17fe1dc4a2587c50fb61ba43768dff1ac236ec68983851d3f0bb474bc155124937fe3a685b502ba36ec5088d1307be0bb41fa940b1e1e3c446f4c7932a712ffe07481e5010a37fc2b385630aca166c7528f3b25564b346dd8de9014216d4080892517fe0be42ab8db69bd332bc49282f319452ffe3d981a71bd23a5c5ff8e9ea5570354255949e9d4b166c2b38daf1b7605142798ca305e60e3c492480981420e6435588089bff079407492ab1bfe4b346fbcf3b2d6e1e7c63a88c105f237dcb258ea49bff016495587db28961ecc3e18659010a16d40f280e902ba36ec6ff8db70f0a0f7c2799525028a369c3bf85f508ae151c3c88592a55702142da80e903ca4aacb5b8f3b16060284355969526524b343cf532992224d6c9948dfb1d3e055406a81bea6532304488964b315603546f452cd870a3582581cb03195f0e3c1c28cae96073cecb5b81010f3e31d446082f31606592c67e52ab810a4aac0a28daf010a4aac09b85b501d20794a9d88a51b7637fc1ef80a10d5662acb4a80d51b4d4aae07481e5010a13cc6ff51ed87ea61228ebc2a52bf537fe6dd8ca30f0a0f7c179838f18e9351e145959a97ff5a34b1b832b1bfd2ed62d7989b2712063a5c6c5af028a626c9c48b8c97471694a2f4b8d82ba0e640c748fd82ba23f2507c14529a923f68fa954291975d64217976281d30794579808500b2232c07485b5013a23f409b813f028628345088dbb1b5e1e142a0859b0bd2283c6d384ab176635cc05f98d51a6e572cc3f87710a662dde3ed944a941f115c293987e91fb0324aad84bd1b7658241bf84c11a2635cc6db8409b07e4f8420440e9810a232cb2e8dbb0f0a0f7c47e8137027e050cc0a8a0d1b5e36442f484372d8622944559419112656143e785c90de602fc264987709ee13e40748da691fb021447e837f071e57ac65148fd810a556c4658dbb2cba36bc6c88d7311fa15042f48b4d1766026c34984ab1b6e622c6d348fd9b2235ccb338ca291975d642178a0d2ec5225e1fa900686b70d6cb1b44f382ba02841cc9328898353543558926897f0e64af541e580b2360a042c0591a8e02140f291d7037212fc26084f3112e0e141c78bab0f0a0f7c5d3952517322e745cb85f33016069c3d997ed16d62e848f686a30d52502a44bcbab0f0a0f7c5d3851705f2631c207886b10da506444795850f9e16f42e48717099913ce0dc84bf29962e72260cbab2a9e15ac5d185e9173a2ffc96644bf83ca475c0dc8511097e13045cc87b317561e141ef8ba30bd210dc5d382f90d262f543b887c50da623f2262c2f90d26631a260c4bf0a2216940f291d703721f4c262837f070a0e3c44b852909e61ecca2591e10f861dc436984c12c520f7c5fb8b8d01aa0bb4c5648978fa611943028b99171e4ae421b8bb51e0a2dda262c7d30a22169426284f30f66512c3e187710da613043c288972c522fda260c465180a17a426044f3978e4b145e244c58fa614442d284650a5218142bd8b990f662e3c8f092b9086e64945c683df141e0bb427980cf315912fe28885a503ca475c0dc85f10336232c955837f071e4d24c1f954f125224ac496856b0ae24c844448901277e300417c86930e6211d425f84c50b9d4efe2d285e9086e153c3cc8474a69311946029925181e2dfc2f482f90d265b5c5ca8305088a4222955c5110b4a2c8c6078c010f0a60fcaa798b1086e24245f1c92b0ae2040cadb4b2385f21a4c9d348cba3ae14440dc92cd0fa60f5c0cd85290c0a4aac2bd870d09e6033c15f81bd24661d6c41382ed0dda24c4c1f8b94896f033cc5541e583ca2c8c8eb81b9173a2eac5d094cb0f0a0f7ca928ba683cb4b2c59185ab0a86475c0dc85f311962e9c5ce8bab12d6))) (q (ReplayFast.packedGroup 6 0x57445380e901a216cc30384f72682615cb47987309ae13cc3ef8ac9167a04ec5a247df914e0344042934130ae5a3c2d9860702ba61cc07484d709e60f7c3c298751b620be4a9298b11c4913ce0748cf7168e3a8c1798695274e61d471944d7871e3282267c3e71b8503a6074808501a216cc30384f700b213cc79f88a709ae36146c48d571af60f9c34984cf028e35a46bf852b15322ba22a9c1a730b1135e06898572682016445380e909e63cfc26b8ae91b0a355c6bf83e72a4913ce074808501a216cc303805902ba13cc1bf818d032204dc03985530a6214d43ef4553810a03440ae85b309e60dfc0c88073031a04dc0748059114e154c26b880930e235ea404c059026e03a42f4859b1c8a5b0c452941930ea3ad470547df9af661c46c24553914e0344074805930ae36246c298751afe154c57444f381d2166c04280d10b66181c27b805909ae13cc29898650a6a1f7c09b955b1c0620246c244f389ae02140ae80e90b3603442d9860709ee5df402c87d309e61f7c09b955b031a0e646c28d6910132d3434a869319851f7e2cd8d8519ae35ea279c05901a20214bbe80e909ae1f4c2cd98572d1e61d46c284f30aa62b045518b0a8aa71e14a9283e51ad113ce7038aa3198d135e07480591b1104ee255808785ea1a5404340e9810a03442d9860709ee03a41c7838509ae13cc09d8d590aa614ac29a8d5d2c5a358a2a9c0e9070a0e3c26b813b1ab2021406885b30c0e13cc3c284f72efa1f4c572853b1ac62a6434984cf1aa904ee04280d10b66181c074838f070a135c27984f7027614acc328535193e3294b168c9a8277021406880e906fe16cc0ae819100e6063409b8607071e0e1426b84f309ee5df43e9813b30e22bac17c85530ffa044a2a9d419307e25fa09dc3df0b36364c57a93f90f3204ea279c37f0b6632a46b38d9730ca057457c818d032204dc03998711b7e14a49628dac89af034404293412996615c0f2878507be135cb478ae51ac654946ae44d7993e2af4a928ca483cb32a4b478d6681d3166c04280d10b66181c27b84f301d214c4295853503ca154c26b962d0d26335c5a681372ab635ba26bc08501a213cc2d9860701d214c4295853503ca154c1ef87850b36152c27b89fd13f235646c698870f9e24ac26b88c111120324177934a8aa70f7c3c285e90b3615046c98d631b520554255844f1766614c6ba88a50fbe556a0f2c08501a216cc30380e90a6a14ac29884f30b3615042f88dbf1b2e1a4c4048d671b5a05343c4889281d313cc2cd808501a216cc30384f72efa03a40f287d30aa6295426282f91d2e35620f2c0e9010a03442d98af90c1222ec6df40e981d21dc427985e90a82021406885b30c0e13dca65985703ca1e141ef85530e0a2bbc25586f917661f3c57389290f66223c455d4fb0f891c161ef878505f2549449281551ab9154e3c28af51ac60554ad99637124a35d419582ed285e34520f2cdbf1b5a2be46b380d505f20f6c0aa98c881d313cc2f4859b010a03442d9860709ee05ac07486090aa61c140f2878507be572c3cf81371222556c9ad94190f9660fc2e692e71b89079659881e51bbd154e2cd98f90f3e244c9908d93086e10aa074c4f30bd2166c0689857115603a43c283df2b961e7c09b89112ab64d6ca0c87cf0f9660fc37c85cd25ce371a074c8ab01a2615c2798af90bd2166c04280d10b66181c27b816b05f207940748ded1b9e0354aad81370aa6043c40388ac9157016404280d1299613cc2f4859b02d663e4ae5879f026e2444aad929726b62bd40a681e527f6372a279c59b010a03442d9860709ee057427985310a56619429a88ab328e20243c283df169a1e8c48894190f9e1be4c4384cf1add20262d986070a62166c27b88091b2d22ae2cd8d931b7e36a465284370f0a113c34c8475268a1e8a279c59b010a03442d9860709ee13cc4558af914a62956575869319ae2d3409b955b15cd294e2d9860709ee5a3cc2b8abd15de0bd456348ab89e60be445588bb098a62c44bfd8751ad522ee2cd808501a216cc30384f71b2e2c8c66b971b1af122ae17c80d1010a5a3cc2b88ab0f0a0f7ca9298c70d2a327a455c2f91b5a0354a5398751af113ce4538af5010a0344453815d0a9616cc4558d931b7e10dc2798ca5073206348558143088d22aeb479857194a36fc6d482f307be0354a6894e8914f021406887d32ef9224e22796249013335c09b88bb03151c162f484370d262e8a36ac4ab260119ce65a86951c2d12f696f84ba83cb0f6c1c287890b3617a4a5a81e4888b1b5436b87048857166c2f4854e83cb05543c485f10b3617a43cf891112264d6c42c9321037e0d541a880d50ce503a60748567317d03a61eb880881a336ec222842b01d20794042889301a21dc4c6d965d097a144445383850f3237246f7843714a9229e07481e508561114042897f01a112f670a95b31bb10346042816b01d20794215844500b212f4449987d2cba229cad980d1027637ba453d65d1c2a04ec7164893885602140ae88ab06fe229c6d780e914a614444558085085605741bf88a711261e64b2e81e5088a10dc6b98a558f0a60fca5b892b0ae24faa529c42b1b21229e0a28bb491270794222842b114d04ee28887850bd210dc449854e81a359743c28a531c2a295473c983f121252dc2f4892901a6) (q (ReplayFast.packedGroup 6 0x16d469b987f0a661a363ed8eeb1d3d079600080ab141e1a340f24a0f8f66069cbf6955b0306519c08f97ad30151a36000815d0156556c0a285a1141e230c3d981a72fda02fc346837f071e06444ff8d97193615ec9ff83df3156082c0678070941f4bbc73385fe8d1b02ac2d087b31186231c46788c110ea365c3c283df31561e7c20780cf0ee20b94a2587c5024a1d2c3ed41e59b160794260c3851ab107962d081010bce17fc46188c5119e4d6c44788751ab205541ed969125e22c0c2078a970b9613dc14e84cc81c3056caf740ab9bee000454c84c101560dfc1c2838f294a07940a6954e815713041eb85b5013a06dc07083fd21a242a476a8ed30fb60e7c7b285331c661aac192868d01565abcaa140e18982283cc82968f01c247d42f293ef195240846df40e187ae066c04e94db1c0e033c07081bd104e24c4c1f986a898313041bf8385294a05746aa48bb87fa22b486844c1917613047b2809d29b6038407389ef27fd47d665090211b61283e2d08a0f1196636cb47877114a627a247ec8730b7e587245dd1f51ae235d42f292ef119e21d447e968f115a103c17788ba91fb27cc4f785b5013a325c99b88fd1aa947d64f788ca9ccf179c7334a99820249141c2838f1b2235ac6ac8a9923e949160008d6b1b2247d4c6d877129ce365a8facd972f52363a04ac5af012947c602c8bde9e231e14a95983e80030004787d3410bf201646c54ea58e4242b271ac77b0edd38b602c8bee9c07088cbd24001800237de02c8d9c97cb16844358873283250d42ff85bd0bce56145fa40019c6a37dc5f287b3034e02fc0628e0300020dfc1c2838f172e2dac1fa8e2c800300041fa87a18f422e5a000c0012151380ebf683d307b60f7c1e28bbd131a0cd4701400182020e841d38347042e027c1028f570002416a200c401080a421274fcee72b5139e6c5c936e9c6b37dc2d08e351cde204c2ff4e6f91865064c1f8baa9cbf0f34c374e359bee2e62719c32527191cbe34a82f50e5d38b61878e27a87a42da712c08d1c0f059c8fa4df797ca16841c88ac71c0e37da70ac1df03ba0f02703c7b32ab6069c09b80bf018a5fb4a6f8811289a4d6c463972d31c616fc6f392f107a60f140968a6f1bca380e0158e5f011a47d26ffd3f3089537de1c8814f1bee63049fd935b11860324c718d0c9bef2b1c6bc4be59b222e74c698be5158e37dcaad813729be513446398e31cdd37de6fb935b1186638c6c54df7829e4fec6b54be58b4216a45f24df181de57c26f7c37f0f45376622784f908ed375e0ae98d89b970b7c6e4c0690429370e32d8659286d2ed66bd8c99176a355a66bc0591c9d1a362c6857d0d561a32663c23720a1330e9fb9245041607dc353826e97ff03246844be380d64f525eac2e705ea34f25dac5a52be92eceb77958497470f6c0aa94a8971b033c0df4b478ef24e7c34e4b45a6ba0442199d1f103790cc6199833103fd2cf640893da965304dcb5a4b2390ea1032481c903318a62d45664611866618449e34a638336298a588c2ed08192c2e1c8807f0d32499a581c1bf081e033c17281249603193c9e34825904a06ea564c4f92bf92b1e2d083df0f0a053cb538ec113f3230c4fc83c295472a8c735869919cd2a8e34a869319a52a6664d8aeb31a616bcc324a9795d603246854a558b66181a4fec1a70bc504ceb468133317121763c4815506a22174a1a93ed13f9294e88b891112364d6ca1a89fda5e227e62df85fe92ff1684b5e49138ace569a45dc0c91a0d229e2b9967e8fbf1e241c283db02aa0d543d1840f28ea06fa3d2d0951ec608bc8284705ac06435a31ac38507222e5a279c38f098b0bcc20740e989f6557a068c5a1070a5a42042c45b2a85016602c808501a216cc303813b01d25d640a2855f085e197c18e818b036a617c0d2968d13ea5762074c13b01d201646c0435b834e0f4cc2c413b81d2021406885b30c0e13dc453870530be04ec2958db11b6a363cb168da4850f16cc30385f3034e556c06487b33016050c09f98ed2fda519c05f81192a860f24aec8191073e081c14380710b0264b209dc08501a216cc30380e9027613cc382985f114e0d6c6c785a50fbe36c21adc0e90276021406885b30c0e13cc382985f114e069caad8143027e18d43d2835b1bea375c2628b008f4b5afc7518df107be59340aa87a48e0b021406885b30c0e03a409d84f3114e4d04c2b88bb2eb20514b46842f036a618c9938a13143e1c144a248bb810a0344c2b93410b66181c074813b09e6229c6d88db50e0a2bc231ac7b32bf618d21adc15501d204ec04280d10b66181c27996bf11760d6c5a348bb82aa03a409d808501a216cc30384f32d7e0be4a6344f386fe0e146af9759028a13cc40448ad87ae0f6c6aa4809aeb2626c0a28041031113ce24781888277229c074808501a216cc30384f70be2057409d98d909e6135c6da8db11b1e61943c285a530ea35c4c1f94b7125615ac2b8985489e7021406885b302ba04ecc6c88a701d217cc279839930ca06340c8808f1b6220246c785a50fbf1a4c3ef8b11168d20260d387b330165fb49ff8ecb25bd13ce04280d10b66057409d98d9114e03a4303977d0d6e36c427988090b66181c06498b51127048c846480989e661d43ef8b471652169458847df85f24e9cc638e3289e71a4cca5413b810a) (ReplayFast.packedGroup 6 0x5de02d84d7097e0e6404d83250286081413782670d4e5a0202dd547000216942f8805b02ee34ac79d8e2d2d6e053cb538753122220442e385cd30b64f6cac2846b2c4105de0bb805b09ae0c9400085a50742420c17f8ac70f410bfeaad8137214e100c37f8baa82ef016c0db88ad07fa0e848544097829e1d4c0ca8adc80b7135caa3800100b604ec17f867102ee0c941fa820521a242a404b90c92eca1d0446184b705c105de17f868902ed1bfe6f394df0b7e63a20bbc3f502ed19c61ef83d30d1205de10287b3064a556c0d380c900865fb41e28335249221dc0fb826b02ee022c314940685ff19c444985a50ce22f241fa82fe8ce30c941e983df05fe229c84642ff864a0bfca1e90a685ff1a84353832504ba05de3d981a701925fb4a05980b2fd2279a02ec3cf10ce23aa02dd54702ee000402d868909ae017417f8ac7152e102c72f8b98812f0c94843871508ca04042368473218e3d5c04b824f04b6586c82d9045219a0a6ca3a81151fd90bfe6bc82ff11fa032468c42ff88164f8c5f2405d864a0f4c1eb83df2fbe053c10280c900ba13dc29697651c4638ac4618d3b089e4d6ca6786f31bb64d3202ec14f07ae0f7c17f807327b6513446398e300b90bfe192958304d6622ca068e2b0eb2388c28086f31a75016eaa3817709ae0c9438a821700021694080805b216a42bc84187510e761d1485690b32162143435c805d1792207447e82ff272a1b7a02ec3d707be388a02dc34709ae0c9438a82170002169408085f10dfe3b6c84688a721962f2440e835f20c223f417f884f0fc207ec0fe805d00b619c4b1248fd879a35e2453c40321791bfe26b83250e2a085c00085a502020994128825d0dfe42547b1906720a2014c453881d05320bfc9c181fa914f100c86246ff89ae1a843538325000216943a8873b0e8a049437f8bc9114d207620588fd10392a8e434883c914f2eac381cd790192630468c46ff81620f4c1eb83df05b6290c52280e701920314a8993271a625f8c9b197dd0a92178a09dc13b1b39135e00084d70e061bfc4538bd508ca33e42d986070d6a032402c81231922339c55182ef21192f562fc868d81921a32453c70317aa1c0c00084d7114e5d944619419192e60fc6544bd580b23272507c3d7192d229e28c8ca489af000437f870319ee551c26b88a719f232ec2d28465141e556c0a29603073e42ac7a98ca908e22f22453c70309ae32ec4538bd499770e1464a4bd5aa8e33e2453c4d700021c0c453976511865064654948b307e32aa453c4d700021bfc3818cf72a8e06dc1fe88a719c642a423981811ead135e00086ff0e06551c0ae8cbb19f22f54232955b012a04dc26b956f19392f565ea8cf72a8e33e454b878502ba16946a5840f2eca0b9446188c731562304067879f0ee21ecc507944b0f8a1d2c0924d4b8b4a11945e4847308da283c04a8cfdac063d6265dc6ff02ba551c38180011952328c65d976511865064c1f8c96997711942868cba99c711942868ceb197732dc04a93ef0bca338a453c5a519762f246a58cc12eca066c4534cbb99762d3467e4d4b8b4a2f242868cea9a77113cbb288c3299e577267cc05919c933de1eb83db07be33046588bd5aa8e11940ae8cfd2ab6025409b8cf72ade33aa5d9c3f52b0d229e46188c726b62304a7581ba903b229c20547038002119438186b50d321bfc87487db0b662074303489387ea432a40ec5f9019201645ea88928e070004aa3881d17661a6467c838f073e1c0a40ec0010dfe20745d94d01aa8e37da40ed5470d32207467cc38f019201647478d3b05ce631a40ecd0102ba0e3c34c85a5179233e440e4d01aa8e0f7c6808d2b80b23a3a680c3d3071e1c0c68087b3141e556c0d380c902860614bf683c526d20d64755980b2a86039c18b82e1024a1d0484a4d0187be057467cc2e708ca556c0648095026e352cab78d409767551c1c780010d3216945818bb319f24e9cc638e3899f3551c1c782e7019235345a68d2a97670e3c34c85a51766207640e88fd081d302eb0e88729767169434c838f05ce2eca453d3e5114e21ba5e4c78516161e8c2de961e976703246838b4d1a312c2e3c2950296070f5c1ef8d7891e701249b446ff8dfe2c0c47985f900b22dca479c00108ca1bfcaa386b5071e23ca581cb030722053c37f80010b4a2c2cb538753032a5212585c1b919d52c0e1c8800108ca1bfcaa386b511e71a641d390ae8ea70e440a785a50be21e14b5383df07862444408951d0b8a1e8c9ed8e4710411bfe00084650dfe1f6c35a90e90d261a646808cf9158e2dea37fca9900021bfc1d388f316d638b4381c3a9216a1c5434c90af0ea21d4c39d8745215a420c85990b10a02143417386b90dbe239447588bd10ce1c0c1ef8a97079e102a479c0010dfe0e9c2d2831721062dac34c88f3216a1c542d2869905ce42bc3a8873b0e8a42b485990b10a02143435c86df11ca22f43818b4d01922e12479cc0b169a2f2237fc001074e1bfc6548ac719451bfe85a814f0e2a169434c94af2a422c2c85787870ea61cec3a29083216642c417386b90c8a1bfc36d88d311e52a661c7839116d500067878000850f551c14340e1813a038254bc5a110d621cc0f2d419286a2eca055d86507323c12000cdf7000202ac50787b3034e5fb405f955b027e050c0a280c903ca)))) (q (q (ReplayFast.packedGroup 6 0x1884319877e88d34bcc5cd40d1870a16840aa83db2656103c068878905ea0bbc23485ff0c0616fc39494e125e111a63c481551186231c9ad88591182576c0df83550f460f3c02b866d2f222192198c5a114a60e141ed885d0eca0554995840f0f1217c419885ff25de180c2df85b925e22084460885b11621e8c1aa84690c7e19ac1128b4686630e141ed840f0f12055446188c726b6216446095db25e206fc3ef83550f46065c02b82e70cda0cc25f2c5b525ed2f760a7976e8a9f17942a74bd9840e623a588c3cd16212f56355849c97a3146c03d953096530354aeb4a318b421a4c04a8519118e2ca4a2340f581ea28c25e1c21105c12efe34e843d10f2236a5dcc863106d2ed6aed85132bd90e4e1c9933a965b0bc4c524add80f604420b4c82326b62274461816909b125ce2fa870912e52b0eb3b875692eb14242f385fd11864d6ca6788a692e718e4998946e924f16fc2fe48a789560354aef48938f861f04374877e9027115c6f8447d866a04d2235c6933075039e107988e81c3039c00085f108d625d407085a508fa393472585b32a8e181c2a08e511c9e13dc29587851c92113c37c98552b450386235800101c24d0402c8e4089af16140ad946888fb0164235c47d09ae17e407084650b42039c00085f11afa36046ab850d0bce1504ab7843702aa1e242fe81371186231c45788c1089e2ed46bf809b2bd60dfca3b87a31b0a11ac29696031f9d11f626b85f901c2039c00085a11afa360428685e72ade10dc2fe8137118e12fc460888919321a6423a88a708f9135e0008d7d09ae039c2fc80e108ca1684000850d0bce17f446388c11e7e20245dc98da89af039c2d785f901c211946eb40e18002135c00089731afa2b0c2f380e712ea204c49380011e7e168444985131b1227d44fb92e11ad2556c07094649587204c073809d0b6a0e7c0c8815b288a2b0a493c09d0a662b7419296991c661aac49397f71bba1d6433182d504d52b762da839f29ae06442c7987f0096127a409c0011afa039cb478975102614cc073809d0b6a05740c5968f288a050cc3f845b1587039c00089f52a8525d600080e713ea232a4b9c0011af5204e00088930b42179c28985fd119224040008c990d2a204c5ff48fd8f5a2c2a475c57d2bc5229e039856f1bde0622406c3b120ed1f8e0d7959d00551e8634a94f88d9f144c97042ff8a1e1fd437c84ab089e226cae185c51161039e3f180e70e2a000417f897512e62f745e9878500b2179c28985f90b424b84bab87db177e2314463944b2ab64c844608771265e04dc062953b0f362f5c34486932e62229c5e842ff80020bfc0dc8d7c85ff1c543ed8ee71dd61e8406495a881cf1f8c00082ff11262e6c00080e72d321b3c406991d2fee4c42367c09f064a031406486ab284207dc13897290741039e00084d701ce2034aad81371af635f4ab78d8081cf000419285430f421eccaad81a70192031443b8141017e5fb468481f72fd2602c2f194070116039c092852d0976189437186cf0f8a4ccc1e3935524ca4f3245dc20504cd229e04f971f2bdd224e44a8e4e903b069cbf647e38fc6000438183a70002326438a80010d2a42bc0648d09313e42c436c8d7c90270bacb2147e380021f8caa3934117b2333473099331c891f8e1d380010e06000485a87db214e03240628d0926d2410414c831721051e860a780010fc51c0e5cd839319311a3614a906e89af016472642ff800217e4aa38cd6850f414410c9066827700c432481e6815714acaaa4097840a2b0a02dc6492771000626b809701560e1400080591b3a356c2d998648003016c2fc868d012e135c055837f2bd6051409b805b0002169409d809511862314a0c9321050e35b4c1f8da2850f179cb6182ff27de35c209dcd751b7e5ea46d840ab89ae025c0558703027616ccc3282868e0702ac02c805b00021bfc34985a51ada2d346d146ff80b2367a055c4d7012e016c00081b70bf21f6c85a83990dfe22ea04bc05b0002025c1c88ba701921a4c5c08b9f05de1b6402c85e73075025e055805b00021694aad80c9026e025c5d3869317560f7cc638bc905de01645c446718fb6431204bc5a5012e537ca2688c71b46638c02c40ab80b600042d2867107222e645d38e6f012a02aa338c05b00021c0c5d387a100b219c23d0c6932fbe16945e480951cde2f3a381c001012e1c0a3a9c3cd05de1032338c5a517ea2f0c5968bf082ef04b4c7640ab80b22e7a04ac5190c05016e26b805b06fe0254af5813701360e141929547000206dc0a2814302760bfc1ef80c91c4e02acbf981770ce102ae13782670d4e07da04ad54709ae0c9402d838507220dfc5d28b9717560f7c04a8b9907ea389a04acbab10264fba02dcd01012a016c26b800101561bfa0f2c91103ca246a37fd55b026e051417f948b0ce3357c25bd56f1ab50bfe6d1956f1b6905de1cc815d30ca15f4c428579097e026c19280c93016050c09f8cc2812b0254aa3813a812b135c02d809b064a00042d28465036e05dc45683fd1eae0bfc3c28bc908d611c423990c72eca230cc559853019e053404a972285ff22b404d8f5708ca0bfc29690c9018a11bcc4d9603218d0bfe04d8f57064a421c86880c905fe11ccbb290c9119e1d2c43a90cd08160a7468c42ffa1a21694865881d0ea223f486485011a89) (q (ReplayFast.packedGroup 6 0x440aac3c80510e5560eaec8190aaef44c48c5821923f955b62c984890321475e0ef81db06e5239e32091d6800f19bc35e80068c274e2c420935f0c26239a955c3df029e4aaa8f1c7850f9d3e4e8f184711f25558634c955f8f0a4f8aaaed069210a0a4c81e55579bae4b5c3b685e2aaab02849925553abee0b2cb87554b82b65702a9cd50f0bfd02ee9b186c701760a22445c6951115433e8668717219d214633686bb10a10f2e0ef81dd079554c60aa98beaa5730ec21b8c40aa4f056499c537f80c64dfaa92cd871afa488602c8c3895832c6c17b8e4e9207240c6849221199a0bc4560522185d20bac58f4aaf955e016458d521da43a488438b921eaa171a5c59753c982b64e1a909c6971b2912f625e85e2a36f076c0ee82dc89af055c26b510b8d92138c25d41c3838664e2197c32f2886484c8db432fa23a450c148910a801708cc11390f8800b001442282790006002c1974005a6ca21540024201806208049e492d4aa07540c8af864722a9540e3278649256d53f6a679419285215bc3e4479b8f0a1e6aa7cc043309953aeb1d955aa8e30e5ca3854e78a261802582c3f3160953861f9841aa9b70c1c21254d5835a0fe498d53098b4255d4c1f4e2390d6388c98494190aca567a976c16525d951561fd9454a9a30fccaa454c782b60244992417582a20e2c0ba54038706500aa02c78507225012a60d2a3228e0a548ed5021a042391c461543db1621ca49a552cd89f65d5c96688c29c4f389ca1e8401214d4e961f5828890a34e9447346178c1e185c42893c6a9771aecbd154b5898611bc21e54a785161bc2290c71909a61482486c76502522432a50c57f06ca52121dbd49f216e0eac1db906e8c2321149b288550c2147668ec939aa93f0eac1d89070a92b1aec13c538f8cae4e3aa42d3ab042a01b42c954838e924e8a474c8e9278d51be249946e83cf5ed40f35481852a19249e3882910821aec473547f8e325ee224ac4950d6951f6326803503cd09de32181e6800f07fc0038276a8eb0e0cb65546f8caa1acaa34c5a728fd519e080807b2d8151863ec96aca8bf0fccaa94bc3911e2f0a0d4c1a9038d51560b280fd039933f62a5843719f9513e3e996aca88f1e3cb1b541389fa619aa03c45909454fee012801701994fe6011801501994fde32f95c4a7db12d427a53eb89fa61a29f3c3eb321d4f9637c9344a7c71684a0953d58a2a4b8497bd483021d4bc697892f6a77f009401180191cbd1e6e2d086930bf64f9c3cd53b593d627a4afb4f7db28e3df434c8d92a74f601c9d38aec8ad355240d096cd2e1e15a29d3c5150a36362a9cfc64111be4e5621e8879106d4e3632793899056079a9b6d043051a41ba9aec5670ae211ea539ca7305114d1e17c934690bb06240c881430b0a162c0ad885ca6ab3b5c76c85e2a69b17dcc04534ba692506cc1f53498b42180a9a2d4cf2832499a99dc5a907221e7a99bc39729594cce0d095bf038d4ca601f81f4a603446c89a822521ed4bde81e90410476412a0e5c1a103954bc69788231045a42ba978d08d046a420a231d3d908c518d61ff863525d14b9e3c78354a5c3179c28a8600a59b17b42f39606a58b64945fa4add8a362b72950c3ff01c144a689483a0916b06841f697112ab615a6a30924889ab15a426a88b4a4cf137426d856f2b4149960769850a48b163c0e351f5872e529226fc8c3283260fc463878502a20f7474d41bd837e06f42b885730b96173426f94810fa1249e4618926a3b3004c00783410c4e08528ebc471087945b614b88cca1a310dc8444b4787ae066c2d098af2a3a2d1c9ad810928b942ae0cd83d7037939061ef8e40a0cf0f5c2b1502183361eb4a7e86029c8350649ad8e40924f06fc0de8567124d3f3e1ef8f598a12158e69588c30ac53ceea3e97d89e1f45b41d048ad915a4ed2782c5972dd1153e2cb854e8edf1e443b74edb8b42597276ac599309d3b4e08a98788b8316d4c3140558b820152755c5a52c293a7e0ed97aa9cdf0e2ca934e678a1657a272fc0c52e61206627c88189c97147cc1540a5807602920b4c59f0a3603540b44e47833650649ad87ad304138ce1ef86f91c55158e06a85091c66180c2df85bb0ac606f4ad5992a96472c8c4674e07ab32381a0b4c44f02d139162848d2a9c8306f40df85cd0ad938e628d97649c6714243008d2b118538b638884f49c574d6ca0c87cd0f9e1734c0e4e2387be21ac439932b283250d4b77856c9c0f230c3004def8cae4b6a6f3c20904dd05cea2781729bbb37ac51e87c49bb72b3c03d8cdc9baf15242a3834087030e042074d818f9e15bcc1e4d3b902251349ad88c71a7535364088178870f01e41c34d4ba86a4fb469dd72d0b7e54721e1c5a3029e0f9c3c794491d8216fc1e14d31ac1624ba1c3c38702f134aea67935b01aa34060df81bd0ae2557267bc14f037d063e050818e86eb0dd45cd4ce38bca366a0f2c5a103c9335e1c88b9e978710dc26449f987ea2f0ca0546fd87222eaa109c21305c1131e760814f0b421e1451f89f881af035c37e9556885710acc7384c6998719f43ca4cbb8a4e5152652c04523ad063e2da971f031d0cc62bf837c81a303441984bff870a0f6c20745458a8a598a5a3c14f072262fa529c2ed021d22c628f860290bb4c9c2f147dfa542476414892168cd705741cc97f48b73) (ReplayFast.packedGroup 6 0x57320ffcd0909ee036c0ff8d188d7f0b0c16081ca83ff1afc0ff87850f1e22aa35fc14f01aa0f7c41181be83ff1afc43586f905f21cbc496889d2e0a033c0ff840f07220e0c455cc3128c634820ffc3d307b207fa397c7c90f9e1eb41e983dd0aa6346ca318c268d7f1be4a6794191c664d14a7e9429019e1eb42b787cf07a607fe0e58553184d036e56c8adb15c22b8c02c87850df22a9c06d9419268a1f3c06783d30395036e57187851a120e442558911111a23ecc2d933b0ee2036c2de87a71155036e347868b1a122b8c37c872f154e1e14255893f1276564cae1892b125a15c4229885b113a5c140679339039605941e98ad506aa0d443b280db0dae20dc0ff40db8df212acbc98837107622e43fd80db0d7d590ea658d14aafb1dd43b9957cac775a94685563787e6072aac6cb8900b22e4aa2cc5a728b14aae22792aaa72f0354282844f029e5634a34518dacda16da8bfcc2f18621a4c6144463a72e118a890c3c90ed2224a493d061046a40e20b4c0d502d2391449350fda1fa47fc8c68219226543f68bf9121044243f28bfc21b045a45fab16d18f046245eab15c00b1f01543603f950c903310dc40c5629a07208c48305625845e40e2b10c5490a86176c924403d807a052ab0fc15128d158760c1932f09450e1e0a88386ac130fccb6c55ef862a5bc2a4bc5252c214ece31386b2a6670684999804303693f4621b8fd0a6e714549d9536b826e51d29afd557079122ce22788b2a0fb1b0439c86f082df57bc0b786d32be1090e32a95c482df090c0b782970516245485c50738b260d9c240506f8cda1a74bc0935ea0a7011cacd502585164dca473c11f00c659ac10a80a702ba525a43cc22b11cd090e0b78291052e57bc36995f1210a21e410b825704b2090c7aa90bd20b2239e33684710066191c9cf88df0db25e0a43cc6d32bde586caf8469f85164da20b7d5ef051640ec0b7906d20de011414e936b20d105beb0e96092bde40ec145837f0d3e4da40f88049007e195c8128f4d304641dc11f816f16d51a7eaf7903b2bea57bc81d906f053a41a412c90770486414c336961d20e6095c7a680332c12128410b864708ca1b4c83e87990d3e1f1c46d875510f236f436c88e6a77b00dc9de561dabde40ecb0cc28b12295826af7903b0516582448a9072ac1357bc81d96092c32587412a825920ee3d34238906d2bea41f43cc8d94ac3b57bc81d961b851607bab04d6092c3341a414e906eac2b0a2cb05c03f26d15826af7903b1e6b0a2c79a55fd80c20604051546d849a51b2507ca0f182557d61459374abe340ec8268297208557b6af695ef853e1a32af6d079052642fa0f4c74903d1579e020962e8fe71fcc9c588dea5b7197496d8c06aabb579c9b6d5ed2aba0a3c9b655edabce41a481d95e9853241baaf3c4552bc7578caf39079051e42faaf3c29d052241baaf1d069211e0a5c84255df8a9a00dc486438185e60e02072c14f0b520e44349851d00f60394a344e9b8f123a6aaeec6ed301d575e03d83910a3a1a4c207886f111251349aed35d28d157361fc9858ab973084b8b55c982a239ba933c57f293134061ef8e2a9133626c2234823904e24c4411889d01aa1be4933481f9132207c68055af8aca05e29dac39131613696ad78ed494171f54b814a0581d654fa47ec07b0a0a042a2ddc15926721374b668143027e16ec5088a0d2bed17263d687cc8b77369450285bb0b9213dc28495c9141623f4c0289489417056499c80eb12891726b668145027e050c0ac93390b925b3409f814302b24ce4aa49657118650641e9946307f24ed450594ff13e5282e2f285972b9657dc3d689ee8223201c43a840f14160442502d6cd027e050cae08159140a4ce2505c37f00e64c922ddd6cd027e050cae08159267216ec502ca07140a57da2ddc5012d9a051409f814302b24ce42dd96570b93282c50495f68b7755240ac93392d9a050c09f80cf1186533cbb685bb0b9214042cf83d328c6572c9da96db1441572ea3195f7276a5b6c50f55c989f6362aaa5c159293303ac99c52978bca4c2226ec4dd1b4b288450f88fd82b24ce40d095c889bb23f426e85b302b263645058a0901e523f626e949914aa056499c80cf2a920f4ca65985730e636c46cd93eb1b49137626e88fd14024a5a47ec1590b661374c2b859b29966104a4c9339019e55241e988fd14264fac502529782b261042d9859b11fb056499c946301e203dc9ff92968b3717dca31841289bb5704a4c859b0b6655241e998410c1213746c68da91afe1a4ca3183f91aba35bc1c288fc89bb16cc304949914aa13dc0ac9339019e55241e9954b125a2274ae593eb0df213742278d8aab9716cc3048159267206845098a152b9303c407b93ff0369552e3c283d32b0a1f3c3d686f907f235d2a4cca5509ee16cc0ac9339019e55241e986091b7a5264c2b8da11b5612ac37c941309b61e3c44e8d65125a50243e687ad1aed526650c8a1d01e729542d994990c12056499c853b2a9603cc9ff96cc9e731c6c3928f38ab83056407e9338ab6f0234b8b55af914a533c56455ab835a178a0b8d4c502e1569e3eb860aa9df119421b85112c06434a453c4ff114d0ba617494eeab474bdc30055a182b24ce415f9548ab3f556c02183f9309924960a7839112491b2e36584baa4d75134935559d87a6))) (q (ReplayFast.packedGroup 6 0x21224ebc63f08e24ef24eac25b2e91274e25486f331f9274673394e4939f3d347a883b11ea9221622784370956376444284d8939b1eb4ac2941b0fb9220627c844f0a8217a421b8881111e4c7a4a0c6f921dd23660e9866f11b122ceb95939a835717dc075952f2ee25bac18988b30bb606ac2bf8591290a1894340828905bd22ce075952f2ee20c4c16c82e103561b32409c22d2309051e68c959d028e54bc0ff954b140a341c3d68d0d0bce144c68296db0b42168c5c9480b8df253f20ffc0ab1a25051e68c814703fe202c40980ab1a2622cc4e689412a962e224e6d54b171525062f394ff125e50d427d8600916753fc49794350b46343ca448d0c902754bc683480b83fe54bc610894102be204c40589cb138e5c5a409c94102be30844f289e72e2d202e0558d131016179c69f480ba9fe24bca1a894102b25cb45c041ff940a34120a3c1471a3254bc0ff8a051a3507feace80ab03fe281468f41ff8f5a561449794350b42202c68641478f1202aca978d19028e07fc06d843313b64d344e589cf13a651042d087a707c6179cbca89d683ff1e244ec89dd139a271c4e885a10f5a0f8c2f3968709f6204c4ea40dbaa96036a0a3d54b01561e24a9785a5028e07fc06d414793b64d344e589d30f4e051a0ffc9d9138e27443d6814787c6179cc7a40db984206840da8e5f249204aca4c40ab81562a9c06d95471a2a307c0ff92652a8e2b5c3eb8d091166051c1ee8d5291670e14a97910307a622cc68c4ad7a4ce243a459c5a528ee1a4c4888b0b299e50643d693b11a51051e6a98d4f1a86051c69f472f8d262c2a06dd1e301562a9c61285bb0fae342461581ff0fa617cc2fc80db17262e545c88b890b4a0f74349814716162e2c3d680fd2a5a2e1206dcd091856169c4598ae115c62b7c56c83dd0d26143c58580db0f5a1cbc56b48b388ca22cc03d87b32ab6010cac48ea92b3530968f180ab184a3424a669478883b054420e48b39166307c615815128d24d74691881130da34b2459cc2b1726353c6a9815105f20f744594c2b87060e145c94c2593f653cc7874c1f8f1e1e246a94ad5b1ae1cb2553d1e31a09277e74d886e9167103ca629468883b01ec2d3838324d605e217fc2f907ba208ca5e40e5871605443c483dd31624a72055d1e303fe0394aa3841d1862309461785a50f1230ac61982ff0fae34241c280ab28ee2d54459891085ff17bc0ff977d0c162d54295815105fe30b220ec9df03fe119469f841d1a121f5c4fd8d49086e1c1220ecd3f03fe2a9c5c985a71a420554aa38d4f07b60e0c6a99599028e21ac4088d43081e05e429580ef05ca1072553d5471a9e348455381fe93bf17c4aa381ff0bf2169407087d730825bdc4fd89df02aa1e2456a8b9117162e2417f8b9495ab1e241c59521216a049c6484aa7b08216cc6848d530c0e34fca08852b028e350a055c1510f120e14a3b89112832533c2d283dd1a824ec4c2986f3185a113405548b3a832533caa38c2f186207fc2d98c330c0e4ec42958c2c81cb478c07285b30c12610468481ff11662b845538ad515c65b4456f83851a7122ce2fc88b3184a34844efc0591a3922ce2d98609308234240ff8465116630c46198c2f22fe16941c283dd268d22ce2d98609308234240ff88b31aa656cc6a28d2e916717e46c08789070a0be4a3b8c1f17fd03968f180e516aa17e4ac640e59a6a07fc23285a700f603946188c2502a25604ac787890fe245fc3e9944f1dd23b944598c2c81cb4c2c69a89df03fe1194a338d2313f607fc0728e131a11277e0ff87d70fa6342469180e593be358c0728d2093bf053cacc838313bd348e6a98d2315c62e54b298d509e1f3c3c31a90b4a8230f6c1ef8d22a763113c28186f92d3e564a9aec07b0d261474a3b891912364d0c9d8935ca7af0be4c58530b83fe11940db87d32a8e34d403d95891ec5478e8f185f91a2e016468651e3a8c6308a719c21b24011f8e40e87e29b03353c02c8d3c9a6b17e469a8aa69a831e141c8994923c534e6acc93d69a4f0c54a384c29872e584a56dcd012821298e2d987d9121d277e4089468928303b499c493d87ba56641c194bc9277391ca8a48ab8a164c2a411d419299e1be42858d8089bb033ca5941ff83fe17e44118d411c661372411c1ff1156208c684893b30ae4d04a65893d09b924fe16b9090927b295427b893d1a7a2b649858d38927b295427b85f900b2353c2fc893f2616350a411c93b14aa13dcc2b93410bf2277c49e8941184630a456d882314c6349c02c8d2e95b72b6c69c4c29985235024a0c159266524f62fc8941127a34d4a138aa692774d0456994cb1a2a24ec9a094cb0be60ffc17c8d452d1e0ca476187b32ab64b7c0a180cca6170f7c0de4e3380b2354a6a2c1a70f66556c0bb8143261534d656c805915c1277e2fc94cb1a9e34f44ee89df00b2509c6174c298bf2279c4f28d53284e01646194adb8bf2275c4ea8d43284e016461644dd89ba308a49fcad915ae2b8c5708adb00b20f649f58aa7019e549a49dd8411a1122ae0ff88ab09ba30a2455cd350bf2016469941bd8df2208c06a81bc8e5f03f4a9641ff9a162e04b2185b12c7634242fc934130ae181c27b80db05f207fc69f8d41072262c44928d270e5e30aa0ffcd0909ee036c17c81ff1a86351402c8391316230b4694872f8342) (q (ReplayFast.packedGroup 6 0x33c4b082f9021d0ed650389f730520ed407085a102d22a242838603118a223c54480c928c6141c4d289910956179c91843b393022634283934a872b16d4c32944482d360a400089f7140e0e540b483b308a210bcbac847515e24a5c4b04475b01a168428486032696233c4df847510ea13cc08883d71361114650389f7000260a41ca81690766114449a850926962632228ca0713ee0004c14839502d20ecc25881650722168438a84650bda109c9a683b50f4e25844998da30a1212ac2f394891186231446394cf118251341fd81cd019e136c26c85710ade114422984d52ede4f6ca6c87a3267606740cf802f0c7e1382258c9f7305205a45038001072a0ecc2588b47158e2582258c16913ee60a45038001072a0ecc49b8509269626c21d9cf65076a16841d98da32912230c9ad942d28c626c21dad34b09f6280a1d9c979131a13ec9a54169800205a4c14800113ee532cc068f6513762554542838f05e662c21cad829000227dc1ca81690b6a532cc068f65145a32bc4dd895505e60564a9889a882b317dc0ac841282d328449a08168872b60a400089f7140e0e544f5871508ca1fd42cf821706aa142427d895286ab0f541c287890b4217b421386032696230c46388cf10b22304a268875222e1e8c205863f131a0544ac0947506a60d541a8802f0cda0ed41d9890d2afa15042f284b1116d220e2d694368b3f1fd421780170862007c051859f0b5a127c27b934b14411fd629985a10fea522450147f5870a1e2421788c3118e5064460944d307e1e8c34484a100e656044c64395b05200044fb8a07085e5d64c068f65072a167e2cf8873286a4bbc9a4850915e1167e1ea859f13720e04578459f870a0f5420785e52612258423ac2f3137d0e562179759002e00a4012801f145626d44a585e50a120bcc30088cf10ea044427983d7133505a621780170862007c2d88bd50a5e348a088c1a102b255240e383d3019e044204ac90f0f724d32000c9f7140e00040b48885072a2a0452f859f08ea02521cac88315be27dc0008169110624e4000839502d2295c3fa49639352254602c8a669273281c44285a10a0e180c503888511865064c1f898d072228c4530488594b22a1c53e850126962a22441c001142a05a40008a710a6e281c217862f0c521c4c3ed92cf25721be4bba47f58c5e18a453e8a07150a1c4c3ed86f925a511d64619419185e2a320b4c00113ee11d444181690fea281a0b4c883072a281c442946302d224e41ec983f0df224ac4968889113a24044a8893513a225da4a8c6f90722350451382ff12a124e65308961146e263417c83d52bad2216317862101921bc405582ef110a368c53086d90d264d4c0919234910b0bbcc1f86f9125a24044428a4f09fa6292442c5032955220e50385ed085e29645438a89089e1694c1f8785125624b449788c1113a29a425584f909b2033ca3993391ac6053488b88830ee21504c1b8a7682d316cc0b444758bf2000423a89ab150e0164534447593ee281c23a87f594be2a34617892d113a1fd45364475940e11d44d189b10a065a844d244758c5e00043148713072a11d40708a07004a007c07f869321ca3fc437c859b81aa258223ac5f900b2293a000c9f7000227fcaa387d3140e11d4bbe844f0bf224d44bc8985131a1414255983f00b224b44b1889d121e13642bf80cf267111d650384750b360e4449c84f9110924e64a99397134922162fc888500b224da442c44f1a3e26622cdc44f14da257c4d784f91a3d11d62d38a0728c6243c30589fb0afe13dc99c80cf08ea29b44af888514f111d62d3844f0bda11d426c85c3095628a223ac39111362274a26892d307e2584b0f8a3682d305642cd400193fe28445018a070b3e522446194cf2df2033ca0c85e713ee05a40008475146653fc546447588ea54fc4d74475a7de2a32000c59f2912230ca0c983f299e5be406788c7118a12ac28080012672549c2bf814d02ca179c5e18a7b146e39bc4c640018b3e52244619419307e00044d841699422280c503859f2912230c46388892832140422789f7085e005c00f853902d2029c4de983f13c624e434c8ad708ea01fc21b89352eb22bc24f1d4c3137d26f64af89bd00fa3d6a0b4c59f2912230ca6796f92832278c067895f02d22a34a7f953f1465278e2cf948911865064c1f89610b3e52244619419307e533c56486f3118e22242558501089e10bcc9589b106224d344f187bb0eb21a2456b847500f65dd4bac898c93c748cc3ad82ed0dda278a696d1db24320a4495149e393c64d2c4f34d29ab0e103a0b4ca81135e297c28483d702d1348e051849e9a43610c6f5983693a3142c2d28693089e27425eac42f086216c42978bd49a3f066c0a798c29a3b165c9914d0fa16e527c84d4c33a18a41fc1d890a4984b066c1a395b3184930c669894fe985b005c0148025003e358c4a5899b0a16158a514ca29185a29ba617c3d9185530b60a8962329fd30ae3d686f90f9930860cd8c252b6630845154c25950a29eca128a3698434bbc516488580f622122a2c5f3034e15125c8c7b31721307e0d383fc972317dc0d68544971717ccc054ae384be4ca2570d5ed2be12b7e217975894a313dcc028a5095b317642e9859295af167ca8d4aa7840a0ca24f2d2f70bf927761eb8e3c8dcb1bac37249d990d2) (ReplayFast.packedGroup 6 0x25862d08bc892af169c5e8459f8072167a0bac5a902e9255632595de92a7179c9b94951811e2f624a7c6472969252e2f38d1c8feb15243fa4941852252ea49cc64b27791d4e3da8752926f60d40004935807e2752499c2a9300110b61568de2817b02f45fe442b8bd210aa06bc6fb01ad01562168054922746dc4fc4469a22e11a20e0c313038124262858b28910b168ca28488187ea63fa43fc5171659207e0aa94468feb1614c4147978bd221fa3b7c5a329bd1d4e3c88e348e072a6438144cf87be133a34dc7b50edd18a632180352cbe07822dcc25d2e91167e327971303a1166e02397f72e7258ba2b1c64925a9151638c927a89c313842a2930f047608e47c2454589c23dfc8bd823d231d13862708545044608947d7454589c23e6c115920089c3088411482271f3d136e27084db26020884114912289c31384b16822d046a4602270d0f721ea08ec87f44db8432087c71944d589f62d02259c1dd0022009405c84a689631924bbc443faeb610fc38d871f21c510fe847871721190e5617e938303f90d5630f95088003000421f81b7140e009400f8355072a12c42598d093016032407f97c5129d12ce3ea8eeb301512c61aa8001087e60a4258828b27f512c69f480e0872b00043d98545072911d63d991e0872b10fcc14895107fe0d5400087b3087e06dcc148a07085e005c012801f3016038407f96c92f8a1f144b085b9158e5d6449a4355896210fc0db9829140e18bc0128629003e1c4c1ca83ff0fb6038407f83551fee25042cd435594fa2a244ab847506a90e5625883953052225453443958c5e18a438984b1140e12cc1ca8a4c896718bc314871300021ecc21f81b7140e009400f980b1dc61be41f5900713ce12cc07f97c512c112ce503862f0c521c4c77186f9300629bc36c8ee089632e2c0004451913624ac9d8443f93322e44000442780e6042a0dec50b0379104ea269474876b08ec11a8f6886ab0f7c2b1435386162eca17fc6410d35000600089f282d314d452a4001800260a2088c2d70249000617f835302d204440008a070faa16840cd8ee506aa053caa783b514161e9c9668a6e876b0ea4317863300520094144834318650d563ea8ee5218a0ea4317802506aa0a244b4907f051e0c5484a435594161e9c966897886a7285450382ff0a0e04449a488c31c8e288217fca1102d20004ba080290b721f5c3e085e1249105a60009841144200040b489c3085e5d641cb811107ca3ad44979435184105a617f842f2eb204440db8001140e009400f80ff06a661040b480d5072e10bcbac8fe90b723fd43cb8909144105a60b4896086a76104217975906a60f846124353836e252c1aa8c2d14590bfe0888001140e0bfc1a983b5072e270c4b043b5876a168421797590bda29ec51b89610f1205547b28a6f110229821daca6314210d4e0008a631422007c08881b7004a040407f842f2eb2066c50385a112ea0d4c1aac0d5075218cc01483432ffe0eac7f54353940e142472288c308a10bfe0008a63085e5d64088819b140e0f9417f81691de60f943d68a63085e5d640cd8a7514ce03542f684ab09fe4fd440f42ff8002298c217975902223d9476d8a1114a23ad4a0d84b082d32554bde8af0822326640b48110838b474c8de8299222105a600081598faa2c12088c99902220004a11816907460004a1185f702b2104c17f841b038a58da17fc0011366508c2fb8159082618a40b4801f002e0854317871305fe07140e042ffac6e00020b4c00102d205649a6842f286e1ee4186843e82d300a40d0924882b353340004111a9a20006088982913ee281c000815901aa42ac4138931307e01646d1415982b2518c4cc400182b204440b498290002281c317862906aa0d4c17f8713150a0e563ed894085ff60c4a39893682b304440b49829000227dc503815905fe0d4e02c8a673062254a17fca1501aa066c1eb850b05f20cca0acc11102d260a400089f7002e00a4012801f05fe358c4cd8a2d0b6260c40ac894b12e20be41c898b1146d0bfe0b48a1513ee0004c14816902220d4c1ea8385140e0bfc09c886f289a26c454285b102b24d344c698170b524daa1a9c35506a621aca0c983f12c260c4542435592ae60c453e435387aa1d4c4a498310192276a09cc2f9081d04460b49829000227dc50380170052009400f85a102220d4c23a81390b6a056430188c3119e21d41aa83951356266c49b83b385f20e142074355a6b60f5caed8e45129504e623a85a10c06233c43a934b08ca04e41d98391146e0f541c0840f05f20d521a9c111305216844fb81690002281c08080e1076a04e49a494890a0e29a209cc465085e230c463941911825134c1f813914f616b49ee9437026e1dc431a89132ede263209cc8c3283260fc213898d146e0e442f28541119e21d4463944d1182230c42c85a10bda1e241ea94f702a25604a3a88af283e103c1a98351047a114caac84b3027112c6bab8451acae29921dac5bb13310e5600b8029004a007c1e983d52a92266a088c169305200044fb8a07076a0e542d084750c064d2c4678a8912c20be4088906713610ed6c1489f702d2281c1da847526962634c1485a113ee281c0b484750c06230c9ad934b285a114223ac5090a0e255a228c169151226640b298290b4227dc50385070c06233c40383fb039a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x507409c45c38b8a170a4ddc2f91645118e1c28e96877b505c1c1951886e302f41de436f86de0dc423145c38b86570a45ac3e518550fb645a83ed1c2923e62fb8341067a375c3b695aa89c3136c270875d807e4e72381c50d2ec914b61fc870d2e7913c62d1953881db1c34076852d09e223e42ef9244864f1c0c97441ab8e062ea44dd8d8682231f54088832708421d74bfd949d072e0e6c0d586ed1bc60dfcc2087331922345c6898d0d1a16341428685e70d322d063c493e28ecf1d9c3ca475d82221f54a4e87c707364e4419387d50eba1d5c0888421293a0b341cd832f1bfa347a3aec7d50f8e0444a4e839b035659dc359987d1be51cf630f93b286070e6caf541ab82220c9c3ea80c927d23d9429981c5018a06ac612873313810716062809d0b6a550c4658bf8822303243ea8111008a06aea0685b70f8d0446088873d064e40f2088c73d02220c9c5a087d51a1e347cba283ff0e2a040460b81ab02420454210875d1ff20b4c5ea8225195d06ae60b832716821f540888d0f1a3e5d1439e83ff0e2a04047b3830302220c9c5a087d52ba2343c68f9745182e1cf47b3823d065e1ba40e28bd527562dc43ae859b05a612840d58bd122192dc636995d1064e1f5427b85350a6614b4212842106fe0f4c5b84c178faa04446878d1f0e7a0a3c8214bd199be2f446564303847a0c0c46f41c588ca57140e2828f227a11b4238913f02423db20e2d10f08da11c40e281211ecd1cf60888b410faa343c68f873d051a57a25e8c3e7182d1cf6088832716821f54ae88d0f1a3e5d14321832f0dd21b4c38a81011a3a1cf4691803117a213dc29a85330a5a5714212842106fe0f4c66a84711a622dc266ad20d052646ea5b8ccd919aa2dc46698cad0956179c0a884cd111a21649738cde97a30c9c5a087d50222343c68f873d1a4600c4ba28d1d0c860cbc374871502021d7469a8d3117a20b4cb304d3588ca11cc23895c5244d34c6029866d2e191cf63ea8b41064e5d1468e832f0dd21c54090811508421d741698bd120d2190c149900d0e7a41bc232846d2b8a483268ec327043e08dc5e88d1d1a473e741498f8a9a3f0c9c6488d1f1a4648ec10f8237230a34747d14d23864e08c411782191fbe34748d94d1f864e45a4895823d044a3de48828d1d82421084169875c9a1f1f5403a949a995f0c0cbc4425d8f660f22088c7d5064e044412e842498671c1c16d48138432464a3d2c21b10250446088949c8e7b474c146920e82230c9c5a087d502221ccec86873322b64862399d6e3051e44aa088c73d02221ccc37187d52ba20c9c6198c91050e5f0c3d24c3397861f54b3b81270d422f644e08638978710c421984ed0001044639e95d1064e1f543ad83a304ca0444b30473d96820c9c3ea87470242109412e873d17860cbe1978c33195e0a3c14e9114995f449414b910698670cbca21829f23811cf619387d5084a046439e8b4104a20b7212ec25d10a5309605a87c3908652c43e14b4181921f549f48c2516821f0a616c0b5051130963ea8327302130865db89cd17792ff65fe912f23920a348fd4bfd97fa46d414c910897fb0a4c147911a97b31ebc3bd87c097ab43cc87a828f21f12f465e89173051a45f25e8c299052645c2491cd71124636ca383c70d00021c1a5e4c5ed1e791c262ee87092a252f0e3d28c9086fb0ce41be4bb38c4e1e4cc5e4287850e42525c8d5f7094d15d62ba837b025a5802491cc411b6a248c6d74b8b938651e25bdc915231a50da5a0c0b529610dde2c2858306ed2cb62c483768f2f12ac3cb4b29ae320a22582c1a7078d249e582892720ad2c1658290af0436412a582c21f0452410256fcf49043e3d2a566c07b182d2b2628f965b25c92a8e28f92f725c92a6628f8730951b15fc4874a8793f65df40a54a858bce30c253ec8fb0e5929ee0d387b305420f1a53cc3c127960f1a53aca75159a144c5624a758a3e14546734a4f894614ea1dbcd0f076e293c1d6906a94e363ec5bd4a6f94de08cc11c912294df4804117913494db0f74b6d4a6991864b82395d4c90e55299e38c8721211d29960b283fb2bf1297ec1b93d31cf5296652c810702123d0252ccf4f020a3f9252bc643046e4b52528c61b2fa11fb675087ed0b2e16746044a4f876e4262526c1db03ba0b6a515ca2b1f0128de0ae91f4946714ac61f4a2b9456466a516c65d2e6528ae11b90f8805f00bc4864a29b05a0002513c09b061e09c2474c3f92bf11b7632488e90db91ade247957a874b0d1c1d2461789321ada308c64d278d09e630b861104f1285611d97b6940f16142bb819093f309740fa49eb808258fa4f3c4650151278e232853e807b060c01e49db843a079a4bbc47112ed27560288103010127464e88eff052e3bb24e8c29f05263c224e1c577322d148608284c30a4126fe3379797137b2a8c38049bb871a329a4dcc51b0a3e39aa4dac5430bc50d861b0836315b126964d285170a262caa4d2cb250a3e39a24d1c511320113ae2fa858109d6178a4cdc40f27c21f324c8c5170a1e2baa329c6530efd253e01881e111475f4c04143bf83f64e0446643bd877e0ef2290c94f08de21ec4518520931b1e449e148f788e23f5a1e8c3d1278d1a7631e866911ee565434e49858e865c224c0c3df1c4525e62c894a092ef00cc9cf4975806a4e324b8c3d72041) (q (ReplayFast.packedGroup 6 0x10261ec8408903317a440c517b9e9e4224238908c9ca360fca48933a98e71dc499d4bd398e601647284b5d97a62d72839d5670c0d2fa6839807900fa2fa2839cb2f00fe2a825f7cbef151d3bb66ed8b7c99bf3bb466f4b1b8a262c6a359c4650d653edec0887329ccb45ec732436586ca41ca739c4d51691395627f85151ca939c67398e811d1a13e474e49fd8346178a05dc9fd017539969488fb708e24a220d4ce651ce1057e0af81a8983f068460f4dd9886210cc6ec51b3803255ca8c9c0130679463e05a949292ef416485c89772179463600a80270295442628a8cc493b327643804edba21244747ce823724211b864ec8eda8c270a5430946df8dbe183c37044b18962014cbea4eab9d564212309c613105212c28c4c061270d45fe364867d0e2544be55e8fab80f62daa4d2c51d1349002e005962b2311002e7d5821d001644ba7d5cf6d04363eaa669cac519a601ec5b9517ba2f64a2c2398fb4a2f711b42378fb8a283450494c4f8d9eda3eec14a8f8ca2e345c49495173a39e44ec14a9280945745cc5155169a2d246728a0d141052a47528b9d173043e08ac7b650059ff60a548025173a2823ee410e919a937f08744df5171a3a60a5489f5169a1f20a548b9436186c20ff28adc0c926e9442eab59338839f55ac0e74eaba2163faa07fceab04e1019e07f8067273144d62bd84f4a2475df4b4d80a880cf019c07f5115821242ea003c841000d442e0818f54890f018c01d8121090d44268848f6d047a4502884c231045e3ee2883c4650a7543de232844891bb11c446e50ef88ca11bc121928c937b19bc4de97a4a16f077499894b0a16b193c01c821d00a611bc9ca978e8237017c08d50ab80c6094c85549d7891a203a4ead47d2c62275a46ec0330c82275446e979aa0e70d9c2c94487abfa029c243849720e542ae01d81212f95167e261859ea01b40344dcc5151371135626a8b36827720ac09d50a58e2e5e6284dc217273941be12b8838a0cf5dfc0e850218c2620a40e8411b8236029a806d00d0a2663ca806cb370a322c927fbc65b2b891bf637e8dc09feb39bc6234e8fb1a63652705ce0b16bd34d60228d34819b0a2c066432985160ca2738d7671ce2143c7444e618a1e2cd2705d1f117d12b365668b5f00fa2d4a6f0cb610a222d7a67dc28b2b112b3603c8acc99f333e467d4c8d9d1e01647534c779bc201646fc4c718a660712630c059166920960cd882498bb31f463b8c8297b731746304bd397a601645ed4bef9542016454e4bc980b22cea560cac1198927765f78bc913ba39825f7cc71191a0f646324bc987be0f94705492997de2d9402c8c08916b1eb45e4892911693f5e18987329f170a2c98887c529620cba7c4c16f217d3aae01d95048093582c9b4804903110a0e99882828bdf106486245c38f0a1be42f7844f0b8517be3c285ef0d2611442278eaa9f0b4df4b1e4f7f8f120e143d14a57848a0b72041c03101065f4c52b4f658dda4c4279ec7a911a123a60d688e89e1f1e649084bd58df22f52356c3850b89121624286ac98eb1b9c97d9641280d24766b59555192d1fc63c296830d2a1fc448e985a91b31e241c28c74907b236441e4f09841230ca77fc7850b5203941ee95c928ea24ac3f887cf123a1c7cc2d428385060f1a4efc15113bd3bce2d5943714be203c32a826a9ddb01ec03e8b7e8d3b1c5c34e4ee9808e2262772c66f0e01080610e82009dc7175c88543eda8ae0fb2770cbc32e7d305e1ff81aa8a5b03f429649858faa305a290c0330a41047608e89849db71c7498249798b0a25e2190d741064118ce218863294af00c452b40d9808e554206bc0d901ad239e01d88e69d6b152ca774ea98b6a55b267ec46519f93a860c2961c89af162c26b41c38bea070a0dcc16b03713a6e17c95d69d2f0774aa94e6f87222d5a735cd37094926fe26989be9cd30e1461a4915922a3482733c205061e09aa1e5d56b0795064e0c988b491fb38f4a7188fc9c7b12ac71e4d518de61d6a319c6210c663542722c2f912752fe6218843317f120961eb88249a8309ec6a04e3d89f255fa1dec3dd077938d60548fc09c67533c36a4e2380f20e340bc43cb835a0fe41e595f89c2713ecb8395e10c0137ce2838d989bb313bc0004dcb83b6077416c4db580025cba2f6c5ed2c0d17862f0978c9b030f641ef8c668aaf16d42ab493b87be24ea6a9cc9529fe325a6a8c707086659cc0004d4f85ca5a2233fc67f266919d633a82dc8113056c044819098bb316c21b8c5c9a9354ac61e4b2387062c8a53ec50b0df2208c53e4d459e064bba6a1c65128d931de21b8c769a83372cac54815889e13e440a4475863611d269cc65b094134d604c826a9a6342e481489392185348e82a908d04563d3a1a4c34919291d7e9c782ae8dd74e4415744758dd61a9c3af40ab88ea02aa68fc3dd08393476ac3810e8a0b1414729410b9f12042a443c87f110e48e2689c15b0321343e39290d899b314447ad4cd5b1fa14f2657c5dd0bbe0f12656c5dd0f8117162d085c49857593c45845679c8e230c45885670aca52da4ddc9bb2d25305e18f842098170bc4ad14bf989ea00021c9d4d90ae60e4a5eac50726892f463c4838b2c892c8e1ee85a308162c8ca014b718b46505c1c183bd02a224ac497944d286a05e40848602964716f460545c59162) (ReplayFast.packedGroup 6 0x1d40fc9423074653440fcc07503f209041f7898485c3179c6714241863e0e8a0fcc075063e0e4c0fc974128f2569c3eb85b1092a448c5c787ef04822b347ef4241954a2ae45598af131122ac20fcc393063e4a641bf8445075e318c6448c87190a2d9463c8c1d0f5a1e1417b86950b5201e428b87a31616244448c83d3283220fc40183072b26090437981f905c2033c08643af86fe0e4c222831f2532304c2f5837f07fe194c6478c6718fa322c5b392eb0f5a144c2f392cf05ee168c56488c30ad615cc2f780cf2832202cb4383af0f9232044e988b68ca7194c339c89518f5194e28f8695261e2d845b485e72abd111655a8abb154a2ae455b8ab30f0a50e21c9c31f25320dfc37583932e8251e4ad387d70b2a16c424a9123088a194c3c186731bb62df23c1ccf514e2339a339c6731ec656b466f467396fe611c5a64653971e0dfc97486730f06194c03c8e851d2633f4751478397e230045f3807d0d323f42339c695169a65349628cb917d511161bf844519822db465e8cbf239232d2222c783177a19cc2224783979638bc70f8e1700f233f2222c2f724890e4e375831f2532282c1c98cf9063e1bac94c8a0b07260dfc2228ea719a23022222c31f0dd64a64505892907270dfc1ff844514ea0e4c681856719fd0e4e1bf83ff088a4b4c9a48567118e33ac5bf944d0bce0e4a222c4450f06159c60692d51d211e0e60892d51d29111622292cd112a56b474944458b42066c2b3851f05ee1a5495c88b10ae61e1c3c188c31192206c9ad89011316261c5fa96331116111454c4a0b86fe0ffc5db8c97141638ec5ac8bcc94174c2c95c85730f0a206c5e746eb863e4a641bf86eb0bf25d04a3c95a70fae16542d8849522462e3c5058b4f162a2b0c02c8b3695872d3c9358ac2969f2b4454895ad159d2c565a78be926092b0e5a68bc894172c5402c8b0e8dd70c7c94c837f07fe1dfc5738ac30dd6282c56895ad15212b0e5a897e11671282e2d0869526451dfe6308b4a8dd7225459b43e1ae4a420218fc39b07c20c7c3ea86ed141626148d887c70dd61ebca0782cd15861dfa1f0d841072e0e6c94c837f07fe4d1c1f08df798860f8e6fb8db887c30f8cb4e932907c2325495c8ae487c7311c6de8dc10ace2bda1f0d69d0b424ca41f08c4907c6304a1f0c3e118562bd45768af918ef144c9a24c5398ee314a630cc6115694d1e5db8c371af235dca458d54a68b179c48f49299252194c6464dd59baa2bda980cdf71885336e0a2968d26012ef67188be919b52ede71b934518c52d660a7881a952b2edc5ac8a95177a159c5d6481b8b4601e440d92e4a68b016470e5329912a367a991cb4d15f14c3e97292b9118e15ccc84530b912a387a6edcddb1ec54c165788b39165e49ac7e84cdb9c3233f47104a7194e233f466d53018b824c9a19ed4312d9e0cf294bc515252d464e85d8729217922ce8c988b28ce7085c33952b98b421a54a8088b08ca7571c0a7990a86ab0d543294b2196424ae47a4823d20954ba65f48f629c1f383c6084281836200841404cf999f2307296ac14f259d4b4e44a8ce6a59f179c28a9818a59b22545f852bf844a3d2a95ccb21046208bc7ae5245a48a43a25e4cbc915754a660d39298a42701b489b4f7d9efa329c9098dbca547436482f822521154a762d1814f10365cb20b9c5a3029e05ccb9646738d3219ca94cc7b32d512e565c996851729272661b8c351392312294bc51f18f54a4e68294491a31303e5e78c0f18562ef2946c235194d4a2607d927a8a9f10e43ba854e9817147c605527b88be254258dc51f16353aa63ea993097230fcc5c845598d6a0d542ac8ea8a4d75ecca85522f8e2e48ba31acbd103f218d2933cc250e650e4e6df8dc1072632a2564c07905ee2b22140c28114f1478e28c869327c5279628a89e48bdf17bc8424bd182a22f428ddcb1529fe2c1a405c4fd101539c627f91e291ff0f5c5884487849e121a2ccc59911fd2dc61ee8b70863b0c7435b4dd99bb254da31ac38b23750dd631a83748c27087430941a9835239c24d2c101134927f62a489fc91bb08f446e50a58c7a4292771c5d11dc525e62c589788c6718dc319491397f2244a0e2d8050389239e12588e69c27179c70944e1842e1382932c0fd000257da3dbc7b72c691b36a9a82050d9a0b62922c419211910361ef840ca47305bc8664b8d870a2d024c0c3df130100beba3958125de00ba4e4d57529fd27169ad8b8c91ab27244e288d48e0f1c1c3ac4e498a123922206c40d130321ac4c0935b283216fc2de981ea463153484449e58bce2792913c23b044241828fac16f21d947c60dc8d8695ab2b5420848198b3220628f1c0d51a561ff452951db85e653b28eac3df1551474e03d92be899f22b426751c98f0a4d728e0d4ff1ac546f64028112a367368c62480591b81433e0ae83990319227e44f892f307d007600e801f0149007605291b3001e007402f910a9f0b561c08948b5833622d2707cb6900b22fd26eacaed00b22aa21bac37525d1353602c8d9a99a3053cc6680791c8e15946a64bd397a6398a626d0cf21952c867a7908d046e40f2557cc1519a232ca397caaf1641133e2678e0f1ba9133e2678c4c87c71eb41f1943a8b4b16943974cbb99763e125c8d70f1721064e0c995c6989b5dec62651bb8f1252fa8dbc2c106e5))) (q (ReplayFast.packedGroup 6 0x180c7128d330a3234f2235c2fb1a2207fc4b48b831712397c712983931d6179c5c3837f19221434ab08b9287e7051c0ef81dd131e0fcc1f283d30ab5108e0a3846b07a6108c0ef81dd131e0f942adc3c1138d11ae17d8d11028205241f9833a88470bec688814902820cea1f9c2fb1a2205140a381ff12ce263c26389e0828f051c1f982fb1a2227040d0945f000258221f9cd171a120fcc68381ff2612179c68643f38f66207451481a10bee0bec688854307f21edc1e3828507e6414c2ae857f039a03f445b43f3829205041e543ed8b462dc426f96ee87d31684c1342fb87d20bec1f983ed12d2259cacf43ed87d20beca0483ec87e716ec17dcc2303fe165c2f285ff118a4c8417d87711e0a04dcaad846a85f707fc2f293ef1a0e069c17d8d0903fe165c2f285ff118639040678adb0de617e4988944b0fb61ba43a6891325250fb60ff82fb1a1234142cb85e50bfe233c43a88c7289a230ca0c885907ba1e3c0bc87ce87d307fc2cb85e50bfe230ca0c82fb1a12341cc1f8d1685f70bec685842307d20fcc1f681ff0bca4fbc6938d0688470fcc1f4839702ba4c94039968f192228dc0ff85970bca3454569851f05ee17fc467880702250fce1f683e903fe17942a593ef29d6341a1f6c3e92846308a1f4cd0503fe165c2f2944918460fa451483ec87d334141f481ff2cde309c0d0854b07e65344b87924887d334146a281fe85f707fc2f284230bf6230ca0c83e905f6341ca7f8d0485f70bec58943e985f6156c1f485528ab7508c611846b83fe17949f78d0685f7345c0ff85e508461e148f1837f2ed207fc2f284230bf6231c460878523c60dfc3cd87730eea1dc4080851907fe165c1e99761123e5bb43d387ab0dee1f141f7983911aa1b4c68d884f08d61e8417d44238846345c68a83ff03fe17942a5855b1922324c09387d50849108e5c08d15022224440ff85e515a64fbc28d8e0712321f54211491983fe165c2f283972525108e18a965908460fbc68d4911a9a2308a484d639083522de3d981a10bee12ec4da48b1947e20445ee41798b4605441c18b2325ce53fc2078179079e2ee470148afad1a34dc9d7489590d621cca6794352f0d1b3617286cd0d9d222e696828f053a47da41fc32f055e342240dd4c1103645bc14b911890370a4c14f91f690170fac3f1478786c60d741e0406f80de0d923c1c3c706ae09723bfc77f245648d438c92368eff1dfc391871d24791dfe917922c8d9f4b0c390872725a11b3638f8729259119ce3c995288ca737044c08c468be30f3464b45ef852e3fe22e3c1bf061a1b322dec5a10a0e2f54a2e4575972a2d522b9c57305320a7c8474573a07a0a748264559a10608f47a94511b26a345a1b9c15d0aea0dca23bcdc1188e35941e18ba8888b26544cc802a867703bc6da41bf819206fa18cc5271fb90c1e288900d165639845a441f9ab4e5a6c29d41bf83f211140df83070bde310a183c477037e07e4754992f0bde4f9c2e38307191626bc62a8c671e061562183c1f91d5206fc23b8307325e17bc9f3841b0b8e4a5c1e985f907fe19cc18c833b0713179c61e433b8f0a168448f96ed18962d6c1c5833a86330ffc2fc81f91d5219cc3c285a1252e0e2418c891f0ae6312a18cc5e705c20c6460c43898d2a0e243c285a127c616f458545c798fe323c2f385a11391166606782e12b45156628f89ad25ca595c5b3878319050cee19d8b4088ef06fc0fc8477060e17bc5bc8ab488ef06fc0fc8ea9060e64bc2f793e708362aac55c8ab715762ab41e98ab30f12168463b41bf83f264bc0fc844508ee06fc6fc8ea7253256cc71b4477837e194c0fc8ea908ee358c700856727ce373223bc653037e11dcacc95b311864b8494c8e2088ef194c0df92991c7e576c9ad8a691d2906fe0fc81bf088b0c1c5bc41bf836e06fc62981f91d5206fc6b186530186147c2d0860311864d6ca679419088a159c4848477253228945118dc7175a0c1c2fa841b07a662ac7159585019e1bcc2e698fd0376177c0a681b50ab24ffc93d8caa88ef1e1423b98ee888b194c2d081f91d5206fc6b1851f0c06231c44488c326b606dc94c8dcf03360c1c20d83d31bca3d64a8e81bb1bda2a540a685710bea156465895550632377c6fa86930b3106fe0fc8ea907fe06fc44a878729163a4a0dfc653037e016464692992b6638720dfc78902aa030c2f881f91d52147ca4585a1269230ac46188c726b62304a2687a1088a0f4caa681bf032a171c06781b5115e04dc226817527ce303c5218a45198225449ff46538ca607e47548af503f21b3c5a88b4b160e256c4af83c315424f9c8dd892f167250d428998a12cae2cbc3758af08d9f06dc0fc96d127ce1dfc2d086cf29162c5c5da8b3a8d9f2c2457d8afd0bce1b3a329c7d70ca5156610b82f70d2a3b0c2ac908c8a2326e42884809968a33da3f7c5b30ad64ffa288c9a51d02144474647c9819649423c3c8951d1911de1e9844485ff0bfc23b4783a81e336c40446eb99b6503a329c1f929b517be0fc830729c117ae6dc85bb260115ce61b948b1af10e2661a8389188d0cee38f90828507024c517428185024cc40d7802b078a0cec141456b811e344a24aca9115a22b3c55295ad157d11160fc990e875f08a482a43938af6163c0c841f9819207e218fcc8d191109062f3929c83f3) (q (ReplayFast.packedGroup 6 0xabc013839b002a2a1c3dd81b3065e0f9c01185bb2319008e2f986310046188c4da993d14bd0f9e50c899500b228021f2c6310c464bf21cdc2d92d9a556c4fa8a19132a27bc95082d913ea07640ee82af002a008c0ef96c9128a03b417c9726871728641c8896a865f009c00a81b50f7e2a1a157c2af065e051a18cc7b310390b660ee81db07360c641c58313309603bc16c438b943e0c6400f896b07a606fc0a381dd03b20f943eb8417082a283450c8bfd098e0e2c4ca83f113d10f9618c81bf028e07740ec8fd68737044418cc1bf27f1026e0008a1301363114b668043172203b6000809b188a284cb6694f907a6010c6c283192ea2050457a80ed07f249946ba910b1622030e061814686330f945d38db10b3a3614000809b188a284c18c8db72d9a53e409b83e5174e51cc1cd8d63082624aa1f2c09b0b76311204dc31901350e5e803814681db03b41cb8d851b7e0c646db83dd07be358ca398c44872f0e5c00080ed063236dc1e98a1329f231146df83e707ca358c6ba9741063236dcc2094ea81db03b41cbc86b2d9a31140da81a71b7e391c6ba40ed863236dc0768d85072e61045d3439781da36146de813710de51344358175320e311451f8dbe81db04dc18c8db707fe0e5c5d385bb028a29546228db109ee0fcc0768af487e70c646db886d264221ac6958da930ae364c76a8d9e872f000409b886b2832284c1cb8c4529f20e6e18c8db707f251cc6df91c11ae90e5e437944d17ba36f218cc001142636fc18c8c45072e036c57a43979b7a36fc18c8c45072e36141cd8ba70b4617e41c883ed0fb6358ca2a8da90a124d2c3018d75118e2304b2a9648873716ec6228dbf06330c646ba93ef0bce367a18cc319072f36f41ff85f926510c661cb83191b610e5e6c28dbd034e503c5d38ac71b7d0c662fc955b026e24843b88b7681371bfc6de408580020774b3e401f837e051c06280bf003e0e6c1cb936901360c4c933808503ba210c14488cb2e323e2a042c0010222007c0df8147018a0e6c9b4830308321efcc6d97f72b22627cba28f7d0b6a027404284a2860706fc5708146813704440df955b034e1ecc0bb9256809320d49e8897c803f0c6405f8313003e0fcc212401fb0720c4c46581bf028e007c024832f16523e2a00fc001062606fc181809b27fe081c00f43f3800206fc0a3976906260c6406281110f765034bfd92ff09ae529481b9745144e3df218cc111037e051c0ec81dd0626564419740c98bd6551c2d998410c0e14ac9a084f70b7661f40178137019246cc07680950df2170c6d08da51b6503b662280e11b7903269a08c3b01c2365204acd991b56016461f402f80024d042d986072a8e6104c0b80c50242048ca6b818b3146135a014d08905ce00960648146803f09bc6f78266802f05441c5802e8003000400b81110865005e3108017000206fc0fb801f005228a401297e3028e18bc3788ae0800327dc0008a1d012a14444cc4095800228441f9842f0b560254c1b400187e610bcbac896d07fe287400080170052009400f851901c20c6407684448a3314644a44319943a0e442b083190aea4c242f38a028aeb0fcc50e8a6114622a222b0c5190bf20ffc5148a1d0c5e18844a680e1133e032431987db0de215d228cca2913e6287428c87710ac20e442d08f11144115861f9842f2eb225b228cc3f3085e5d644b683f3085e158409b8883143a0e444ff8e3900f6543a18cc3f306320002218c799247d0fce1f984310bf22874288c05914050fce1f980170052009400f8444886317ec21883f3000214642888e4b09ee2f0c379870d149226ac5448adb14ed14461f985190b8e288417085fb14524fbc51c8a3b07662b6c46186f30a2239022e3c5fb14520fcc4d0899f13620f642e345fb886210ca2e3c3f3135e269c4cf89b1135217941f44433837e4fea218ca290002005c219862f005210c40128621003e171c0df8147022226ccbf186f1024e07ccb55832e8b8f000421995790c5e188449b87db25fa15d651480170052009400f80c9028e5f8c8fa43f3834200a41f992488ab75b5440d451992c62a02184c309028d14460678bf88a1b11b47e3446ba4a644c414991ca8847222c69691c5052e49021f9c017005218dc932952687670b84300434d87fa133c84342fb87aa0eca0ffc0432b35075e08181091ded074e0e981d70699051e68c8423028e0bec68881ff15a6345ca458d0507e634244c083df158e13cc5c08c910b5e051486743f383fe108c68b948b1a0a051c56982fb1a224cdc5c0814f2b5a341caad813707e6221468643f38846345c0ff948b1a0a0bec68893371702131c1e9837f0a2224221e1c7b320a5051e0a38c2308d614640ff83c31a5e5f8469f43c387e606d40d180c503fe156c1e1814f0a3256b426389c71a360f4c19d850c8ab714640a381ff0ab615d42f38b888ab70bec68885191a0e56cc2ad80e113c2232a2adc2fb1a224cdc682451987e6556a235c0e11a2d0fce17d8d11028a2e0421183f303fe131c68b4423828e308a1f9c14718460f4c1f9842305f634440a283df07ca0f9c684846b170a346c0a7850d93960bec68893bf1cbe171c7128c911a5e516c692446b87e60bec688814508d607fc2d181a705f634440a08149026e60e41bf876f289a04443d98a2924ae231c0bb880b31c6) (ReplayFast.packedGroup 6 0x3b4c06584490b3d1a9642185290d4a1954769859f94aa06fc1cf8327226255dc7d6926324c2497c897859e947703bc6524a39816201a40154a37835e0f22518c6a11bcd28be7578ead0bc50cc62be833084b7096cb0a46cb89c61b2a514d2010e2e4812513c17f030a4f62512c22d1f3d287e5378a1f046e446a510c5790b16062a509ca1305bd287e11e8a6e943b050449b4a199432287458e85170135287628a8513163d28667268b1b1c9d284e1af82dc9423168c79d4a0d826a00aa226cdc11b665ea46bb40e9889a03a2505caf923aa2ba23efc7b31609078601881e08eff1dfc3ef921f051e477a3efc29d0fbd1dfe94091cf0522482a3b5c335005506b60d683f92df91b3e39897530c05071e3ba81c68d9b1dfc36687250d9d03ae0758dd889f319042368669177d036e00a80da89cb13e4b664149ad9a059499c8141029202c499e806b005512eeaad813f0f66069c2d98a550be6030c4b9827b0ac24f346eb955725ae1f1436284bb09ca3b8c313876b05564a24a4282dc888b5acc4b9408981121112504d5272d9a03dc2b0428b89be4bba0bcc17905da103a017c28b005d07fe14581fe8f870a2c3e14a03851630b21e1c28b0785051e53d81468f931f240a3485f90be051a140c281028d2806b808146837f06fc0a349ff851656fa4fbc28b2ff102ee14580ba93eb0a2c8c749f3851650ca42ec28b10b9245614589148bc317840a3481d903a051a4f7cf65028d0d4e1a9814693d335040a349e1abba051a3afc75f028d11d623a814693a70a2c61249cb851629424e4c28b1a41271e1458b7a92070a2c48149c185164732372c6e5028d26e61458aa691e70a2c47949b385164b6a0f4c28b03d126c614595d2935f0a2c83e49ad8516414a4d5c28b266526a6a8f8146934f0a2cc0049a585164e4a4d0c28b2749267e14594b093330a2c539499585164fe24c7c28b1bb916de14585b682ef0a2c0bb498da3c2051a4c5c28b14791c2e145870a930f0a2cac84985851657ea31cc639028d25cea17814692db0a2cc54496b8516627a4b4c28b2fad214e145885292cf5ebc0a349639d3e051a4afc28b1bc5256e1458dea929b0a2cad4494985164d9a4a2c28b26c522a698d8146898f131c0a346e78dce051a448c28b25b90ab6156814683d707ac0a341f7851607da152c2a5028d0aa6154814685570aac0a342a7854e051a065c0cb028d0a86150814684ff09fc0a3427d84fa051a0f8c28b03e107ce14581f286370c6c0a3430b8616051a144c28b05111bbe377814683db07b40a340c18182051a063c0c7028d22369f9877d306d12a625485dd29ea1332071c0e31dc12066c5b814689f30fe431b416d89f210dc2f4854110324c7c4468891291e22a40b68ed492770c340f74937a4ca213a44bc897028d24a6a6a8146904b0f34412492187ea49d2208c2ed079a104248cc143027e4992489d8db2eb21bac9fb4911879a24ea146cebf12220a3c1468ef492233c2c1498ef091d33e2c05a82ae805f051c2d985f3036a5b34aad98170bb623a40ae818b005e00ecacd48e987fa23a4484d6cd099d23a6a8b8843223d1fbe5b5869517511f7e14b91b8886310c43f782970fbe3c3c8fd47efa38646d43cc91be800f4e2c00345738ae642fc821829b2109000600087ee91ab0004ae548b780025d42375c0010dd51f2600087c8879700041e5485f8002217a140c001050103d600080f481f3000407c40db8002036a445c00118e122160008cba90bb000485b484f8002442a0e7c001039d20760008c748e130004384480b80022992402c00111d11f8e000898c8dcb000437247ab8002541a30cc0010c311e86000958281c70004071479b800256da3bac0012ad51dce0008e968dff000473c40f3800203ca26bc00109ad1bc600087e28ddb000442e4569800215a2374c0012e2d1ac6000897282670004099463980023a0a31bc00129f118ce00095d88c5f0004c5c462180024df20d7c001035d18060008e5e894f000425345fb800259022e3c0012be5170e00095408aeb0004a89456180024ffa28cc00128151446000932689ab000499844c780024bea258c0010c7100ae000802a8643528c0df85f30fae51e42bb95a90642569c0a380c502464da4933444580025192218d2350862480a219c29f08663ec410d8f86886708cc10e9190885f10bc8b1829323dd10be14f8297222507be0df81ee84f709ec0a3441388ca1ac21f9c031043a12c21f8c80502190f9e862839ba0a20a4c83f438b9df63bf42f1431987160c641cd84ff0a123a321cdce7307172cfc1c585070a162cd21c5cb3f1666147c74443199d3a135428a8e8a83f3243c89a81f885b305bc86d40ed8dda051a00ac2d913ea03b400a831913de287c1ec838b132a4fbcad989810bca27a4504839b06fe0f9ca56896a87cf0c644f78a1f07162654ad68a1887170f9c2dd838a87cf005418c89ef143e0f64076839b152e28621cdc1dd03b2102c20783cd05ca0c166fe814681db008c0768015143e026c4ca89710a262802076c023002a287c04d85bb0f5a0f644b585a314320e44a1e8b0a80470c644f7401585b227d40118a0d143e00541f34027860a051a00ac2d9004e00542dd896b2d9a463409b8a870b564d843aa80ed28e627a477f8a188047008c506432f9386181a011c1d903ba)))) (q (q (ReplayFast.packedGroup 6 0x53c1ef87d3290e51ec1c684c519ee50b4a8e85bf0b96173403f840f133621b443784d3111e5134a868b25161a53ecc07407f8fa651eca4383df295e131467b838d029e0b941738b2f0b4e01fca868811102e34049a186f309a6539434480ed0ead13161c6814f10425134a868aea86fb0f7ca2781c901aa33dc9ad886b06fa0e34262437da89e07243e9948728f602acbbe85f901aa0f7c1be930d19ba4aac67445659f3217cc1498d47008a3de20e4c7d3290e51ec05581c9187e327c0a783df071a0b9c20794a910d621bc2e69419289a1f2ca8685651c462c9a0e4c30b0391150660d8cf100b233820e4c7d32efa521ca3d80a915de072464f4505959a38d226cc30b040a1a9461986e503da0aba23dc4d527be12c2234c5db183e0574867818b031a00ec05383632791114e294870d2d15072617980791f4506763e980aa82171dcc42740ab88a6067cb668043026e27ec487860b2d5a5df42bf84f72672033c4ff819d03922bc423480ab00f60e4408540ab9b362fdc0558e3d180a227c5e3446993f60724a658d8e8393532c2348453033e5b34021890f0afe4ce44ff819d08f62c940d081c907a6165409b84d9166111ee0d0890f0afe07241e985952efa532c23d8bdf01da02ac4c687c70722368c70887a70ee262c458590ed2e860bcc34e447b8342243c2bf81c907a61654b66813708f61366076898d0f8e1e9c3b88a832b0911eebbe94cb17d6532cb568e770bd2243c2bf9339019e1654b668137072203b43e387712a764fc445285711c6511a60ce890f0afe5b34021933913fe532cbbe801d13f6111c229847b2dca0684487857f03920f4c2ca977d2dea03b44c687c71b461e9c3b89585125651cc4608469176111ee0ce96cd0086243c2bf933913fe1654bbe8453033e11ec54e839101da02ac3e38da3161e1dc4788447b921e15fc99c80cf2d9a5ab409b8ed5114a533c71e8aee833b5b34021890f0afe4ce44ff80cf29965df400e860b09ee1654b5689fb026e11ec0ce84d916722a845a1895912ba10dc0b688150f2e3694b13876311a10676a6596ad13f65df4487857f2672033c23d85412d9a010c4ff860b09ee165409b87151cda2cbc52d8a5d1cea17a425580ed0156263474387c7033a386226cc4d92dea2fca26cced5114a533c71e8bfb00f633f223dcaf1180639f46cd88fd1d31114e0df87d9151a26aa0cfc19f1b0d113e00a86368873030c49b419f8d62067c3c28ae92d9a010ca6581a10fa61824a79944f13f615fc2ca850517ae366c7298e432672072403d844f0956033c4ff83d309b203b44c6889b114222743d38889100e24b423d810d0fa21a246a7419f8fa627ec72d419d8f4e1dc4a9d96272ae2229421d8439299e17b436a9705033a067c22986fb0fca23b436d46b18fa65b34021890f0afe4ce44ff81a1121e15fc0e493390a965b3402180ed0ee60afcb6a883e851f3afc358828f052e3c6a358cf0b05223ca2353c21f1f051a96313861b06223c22282c5051c85167e038802a8a330fd48eb89210ed60f02276c46d08e63e441498f7089d7274475f8f29052a3bd21d2ca5921163fbc0818f5a8743422c84784c321110c9e03e8cd8810b14a438680850fa65a2a14dd207074209c2133d631127102e67ad8f43020e3e6a042c529058e0ad451d8a55053651840428217074e43f2042c70d01de0ad451d8085064e27d42cf829b0a523d6c52a80fd058e0b2c05c81dd074a1a84353826710ba1a9427584ed128a14641d046a58bbe183e276857b0c0d0e962948a550bf2334c1d28aa500b22b3a2cfc5f3292e49c42eb85dd13590e962948a550bf2625c5668cdf05120e94a8b83df00b2333a1d2c73d0e8a565c3d98892864f0ad4193437d959a334c02c8eec85370ad4193837d010a0b2c07780b90e1a27d41d2859f05320a6c10c86a51f764a7c08480531c0600c441d87f721de02022cfc3a5010a0df429482cb017207742cf870d01de0ad404289f509a21ac43078fa1053e3e72358d215053e48f2307c21d00621c54bd289bd106e183c9c443a58e1a03bc15a8a3b010a27d41be852914aa134438a86b11ed2449c029866f22561f643a291250d721c044de88f5042e089c3f0911b074a080a358c70d01de0ad451d808513ea0df407e82cb0172134438a86b11eda451411189bd0d72450c3a291468d630a7429485f90d4a1d6ca8b8f750fb2100c084872e8d4b14a40ee859f8d8e27043a28651034e565c35885dd195e4d643e0437d810a28ec15a82c70a520df42cf86a521f243d414e91010e8a182a352c6a522fa0a7c8c1874523091a9614c829b233a1d148d1459fa30243fc14c919a86fb0ad434483278fa659c2042c085064e28ec15a82c701de06fc2948a550742099c13486ab019656c2042c32704fe0ad4386852903ba1a942cf879101f60b2c16381dd0a521c3415a827f064e1a942cf80cb01720774042862106f91a9622e83308b3f1b9425886a70eb10cc635095b4864f09ec15a82c7059603ec3868327108614a4198875888933d2c7a782191e910fce8d4914d043a3f22198c1dd0196532c28886070e7a06d44be8330864f06fc13d80fd099e28ec15a82c7059603bc07d870d0a520c9c4218758864f06fc1cf852910861a94224846514aa548c193918b22623eb493191fd24c204241f944498a52) (q (ReplayFast.packedGroup 6 0x53fc3e78179173111de1ee878f188e39a461e8997132616844b085e714da3cf4b76444da9165d3470344278156359c6b2934b1aaa27bc1e5c9732d66556a1bdc15112ad0c966b38c491b5a0f6c7ac41ada18a43b414f905082db0b24157416987f6068400a8a01066a032c40540ab815636e419285bb174a16a41c881a11b761e140148af3002a05a449480ed061635ccc5883d90f5a60fc1798b0b125624b465186891182513442d880326761dc43e287af02da0feca9e84d9040a033c167875909ee0a94213826a82db2e946dc84f91ac105a605583250b762e940148af31b760bb40b68da702d21494a2a8d911a3e35820b6c0ab005236e46dd83250b762e941c88af305da62c46b983f90fbe0a140d087b7035a1ecc2fb878507fe00542688d9d2dbe02f427f83cb11f2178c4da94b302ca0cdc2c18daf058e0ad4449837b02da3c5c1d38d910ea234d20b4c0ab064a16ec0b48ba4864b02ac6fb4169815636e40148af31b760e442d481691ae662c41ec87ad05ca0bb458580ed0d12493a0b4c0ab07c614b462140ab805201fc0ce91b2812f02f4b9d82ae80531134aad80ab1b82036c623807f1b7200a45d4844d1b42638c4618e41019e0f7c7608d4b125e1f3437984771a7604dc3b78c17064a025a055c0ab2542036c2f040ab805211340d380db07fe00542d080e118922d5c7fa878502d231042a180ab187614cc2d6968d187a179c2ff88c709be230461a933b0f461dc4344936f11061a6c09b8141088213c403984a51cd6161c22c847a8157036c1ff80e100523fd45ab8c4908f2137c0558c3488f31c0c61e40ab81b60ffc0708169188231243c2802916ae168422680150ea602ac23c933b0f461dc4344869928964c4460987352b6a1eaa23cc0db07fe038448d9435269237c42808c3e8157036c1ff80e102d2310422687530f6621dc2a1802916ae31242d081a7002a15ec2c7858708f257fc6098325097e4c443b89649123650d49a480ab09ee19e438344bf8b0e163c2bd87530a86005407687ab138e19e422e868504d202f422941698052036c1ff80e116ae31243c285a1089a00542a585e525de0a2c46288c7186a223c460933b0f461dc4344944b26221a6c39a86d30f5630f433985810b0e116422e95ff1a925c84ade4029889a036c1ff801502d2232c0148df701c2310461e84bf111630ea25fd71b2add00a618b8015119636cc6d084bf194e222cb018d95086e00a225fc16901b600544458df7188e005446582e11b4237046d98d952ade165c09b9449097e3592226c0db002a17b40b488cb0b4e311c2268db88b4f036c2f6801502d21814c1288cb0b4e4a84c1f8c43188224bc2f2943507d213dc0e28c3d0e0630ea2f6c5ed01b6181662483ff01c237022f6c0db00fe169c2f68ba5188656b46dc45ed8b4e036cc1285ed16ae036c3d68c47280a0f3401245ed8b4e0ffc070974d27dd1786624807f1885169e1ff80db186e03846bb45958b4616845d4457787065232147c28d08aa0a3a2b2c1b500862612294c6c7294d05e61c181788a330f6c0aa932b17fd141613d851889f344a431a44d58bce539a0b8c171081d080e41e8202898b053c1ef840f295221ac43785cd28325134ad787ca88eb1c7427c416d8b4e05b21a4c21b0691114e3d98782878b1cdcbd04327837e259a18dc03916010c160ed8a38839326840df40ab87ea385426a83c50f6e0cdc2584087837e1782042c38f010d01fe03f87d3290e51ec0558c3b00fe1f4cbbe947b01562d5c03f81c90fa6521ca3d80ab2efa17cc03d89fb171e0c6c4c687c10ee20c1467d8fc11d661594aff808501790c161828cfb1fa90c6e3e99487039201ec4fd8b8f00fe51ec055977d0f660c6c07683271f823f541e68bda864f33ec076431b8f662e3c3e3877121ae0c1662e8bdb0f0a394203fc07f08a60c1419381c907be1f4ca43831b05da249423a980f0e9e425223ace291ce2388218dc9e101da1f1c3b8925d1c5238849558e1880ff0c9c0e483df00fe1f4c3d695ad1c8e571c4358827162224c44c680ed06361f343d787b10de61d5cb3b86a125e9114e182832703920f7c03f87d3290e17e4acb8b8f08a613143d68e472b8e21ac4138b11126203b418d8d510f99114e30285772b2e17ccaff80bd08a50c16193814f039201fc3e994870bf214a404292cb171e0c141768825098a1ecc0d3944b079255141888732860b14a44c6831b08ea0c140ec8708898b131470c80591c21131603d84c51c42268c71844c5829e0f7c51f8b3c864f1f4ca43947b01565df4193837c88a71ecc0d3912128950df62fc8e0a864f1f4c4fd87d3290e5df42fc8b8f064e353460143278fa65df4b728b9e83931f4ca43947b15d61f4c0e4948728f602ac1938af1111a297c3b88af724ba2aa2193c7d328f60c9c21b8aec864f1f4ca43854b0e090726a3d80ab2efa17e45f7407f8fa651ecbbe807f152601fc3e9977d16d601fc3e994872efa072403e8b9c83930bcc0e483df00fe1f4cbbe948728f602a47e08fcd1f460afc7a380d508a62fb45f0832706161d3c1e6980f1789072603f87d32efa521ca3d80a901562a3c5a98de116be2b3428291db1fb21d3cc07837d16b501fe3e9947b01565df4a43807f03922b34b60437d879a0c2a0e4d47b01562aa203fd44f03921f4ca3d837d157a) (ReplayFast.packedGroup 6 0x1eac29687930d0e03a457740f1814a00a454980ab15f22bdc3c28aed0bce1f7498488c715ce2304639944a817702940148a9301562be45548ac715ed029605d8dc1015602ec6d192e1119e201c28a80a5002e0054078810f0226033c06a80731b5a61746cb91d300fa2eac654839903120c449448393212a0cb473f40f1802a0bb417988190186032c6548b031af23d645a38dad02f22eaa05dc0a507be02ac05d80cf1c82230c07894f10fb903c605580a50176033c72088c325c2368205dc0ab014a26047e780f101ee23fc6bb8017005202ea0a6c1a70ac903de00b80ab005220646d58d7730ba4e9c4b840f1815602944c08fcf07be005c38a8015158e13cc07880f7029a03b4061815502d2325c6b78b99019605e694485110ac206d20b4c971020e4af20aac3df068e10347f29087211e034c0aa883703f641541028369058a0f8464b415590c6234c1e786df0a2a25c20a6c0ab002e02941ef8fcf130213cc07880f7158e0bb447f840f192e35bc5cc837f0aae0574a56891d2c0635b48688d7081ef20641fa82ed210d03c600b80ab00520b94188830b081a17c405dc1a70f660fd42b28b04814b029400b80290156312405d8c3d25c2233c43a9875304a2c4461b40bb814a312400b80ab1032311cc128c3707122732052c0a506fe06842dd80170156005405d82e505da1014203945507f64a1c60b80d101964f04284880b24fe0ce43a884d9054a591a05dc0a50b761bf407b80a506fe06842dd80170156305c05d88cf100e03c474786ab01a21424188820504de4c64a9e40d181a236aa078c0ab005216ec05280f70176233c40388c71112230ca0c8c17042e0dfc00b816503421c5400a84650a36053407883f729665bf4b518335062222ec0228804829b11942ca83d90f5a60fc3e587cd1436285c6d593510ade1e2c3c686fb05fe2b5a07bd455002d03c62dd80f1175235dc26e8adc81e30e445cc40bb8b2a180c28480bb01a30e445d040bb8b2a5e146d540a5802e515400b81a12a7a033c1fd85bb07fe02ac2ca80a51b822eac6d68509112a180c46188c7299e2304a2680bb1af210441858da31c261b5437985710ade4b3c9ed87a3195201cc344829b040a0a9416d40bb8156180c4678807002e0684a9e80cf14a605a2052c5bb0156165400b81a12a7a03c407b80cf0e2a0054052816901764b8446188c7299e506446080d11aee35bc4f88b9913da1e143d1879f1c7a384c36a86690ee235ac37d85710dfe4b3cabe8d7081a3179c28a83d9307e247c6d5856f0da902ee00b80a502d216ec05585950176230ca0c8d6d307e368205dc0bb0c05029600b81a12a7a033c05582ed0b7616544f280a5017714246cc40a5a5ee180a00bc3ff0156029406880171ace35943c285a102aa0f4c1ef83d9186a35542fb85bb03420dd40a68d5d0a12180c46388c10f3e1dc4b7e87df0f664c446eb80bd0175053600b8d6702aa0f7c61a85bb172e0ffc1ba83d301a202ac98a80fd1ab207340a6895682ab005c6b28d67014a034417683ff01562a5c20794e916220dd464a8d550b76069c61a8fcf1aba06d4a078557026e357c25b84c0802f029406882ed015600a400b815507ba05e454b865282f30bb41ff83dd081e2c441c283751aee311cb378fcf1b6636ac2a197590bea0f0a0aacdc11892168428c4017814a034417683ff015600a42dd83750b2a03fc6e08bab2d3a5bec6cb801707a60f546bc93151b5a142430188c7118251343d19581070e1a240398ca90fbe0c44652829a802f054420788d910d621bc439885911825134a1a83510f4618fc00b40ff87ba103c4358873283250d4b77941681a30294055802915f22b9457b83dd03ca03442d08385152e445c554840f08161dc42dd8299079a44a45498ae705160fe49888af1136644c2052c0ab0052029407f842709be05e40f68da3064a3124970985d07b605544e288c283db05e42138029015603fc26f844d187a11dc23d417981da02ac01484270b76165430188c7118203fc26f88c310b25064a2688cf10ea05e47bf8689061644a41c0801507da368c5d589532b0212fc654807307aa032c5e88271146235e410381ed05010fb689483ff06ea0f7423c926282f337045d4878f07ba05e43e743818b760f4c1fc838107da35dca7f8dc087db12fca7f83ed173112fe65486351755109e07f80a5015600a42138af701a22aa498a8aef09f62bb2213c0ab0a2a14246d18da11b32522c98a8c3c81ff02ac0148ae52dfe109a052c0ff014a109a07fc0ab00524e9a052c029015603b426f80a50bf214e425f90da814b02ac01493a7014a137c57240a5815600a49d38427015600a4052868901fe179c9d380ed097e11ec5c68dc088f702ac97088c5111e230ca0c960d282d03fe6d18da11ab60f741c28960814b1c3418580a509ee03b43ac40a581da02ac2fc8029084e137c23d80ab00520c2c386842709be12fc1ee844d014a311c2d0934b070a0794b248c370ee227ba052c3ff0b7624a407e83750b2a44a480986032406040c46182f31f6250646a980a501fe3294be344df95f22bdc068934909be2aa42dd8a92897f17e423c847b9b46365c6e085e72d3a0e14b7d897f17561dc42dd931131b631246bc9651124511e63c783dd089a11dc2dd89290b2a180c46188c7119e2164a0c944d10ea))) (q (ReplayFast.packedGroup 6 0x544e587c10aea196c066802101aa53444d5814b0afe50da06ac1bf02f2005c08884170e1600544e587c10aea197432880eb037e105ca2981b5008627fc066944b061a0ae416083ef03f20cfc11a80ab19aa49348b092c701aa49ba0bcc41b0016107a088c7bf084a19640df8111062a529a088c111036a177c2ed82ed0f7e107cbfd8659037e26bc3de86e30626351c15f804503f23354055822682230bb43df841f2ff619640df89af0f7a010c0d9895b265e044436286e3270a2e2c4e185811e563afc1498179023e048cb55849f03523bea0bcc9ff0156335477d4111837e256c02182ed0f7e107cbfd87bd0cb2529c0888d4702f23caa176c7bf0f7a19640df85d5036a263c99782ed002e529a176c5f50b0e17cc2bc841f2ff606fc37182ed023e048c24f81a9044d0bb62fa85d50ba217cc18c97ef1e4a0e2c1498f0685d308fc1da428b8f76351a140c00b2aba06fa11ac0b131f9079618c8226839706d4024870b12f90706a63856082df3f6c7dc82971f29038697c84b30ee902ae27b83191e2a0c1a005c315013606fc20c80e100160c340f7816f062a0c4c3eb80ab038225ac493416f8e3205bc15b90c1053e413a0e0d0b120c6072c0f2821b12d24132055ca750136339428b8aca80170c340df800b12be08d4055800b01c20c341898315082e10640df89270382188c32d8271044e27dc3eb85692a4614fcaea937102a509c62a988428383002c18a82a3046a106407089270156002c1868313062a105c17281bf044e261c2a989b10fae15a424a81c105c633e429f968d0b3108d6005830d062a25ac0df4227a0ea42ec149904881ab08d41a48c9f18262af406a90028157002c0708315082e10643eb87bf0136636caa480f70da60b946fb81c105c21bcc3968905286a595c05585fc801724ec0054203a312028a0f6c7650405072e0e590b083cb42c483182271ebd072e831822921c506ee82490db053e42ea0cfc5850b0215242cf417d8af615fc038400b860603841898419037e05f44fa800b0866410481c82271e91066e07b991e82fb1f5c186831507fe05f49698cfe82fb0c4c0df8419082e0c0c3eb830d056a647c07b82b7062a05f40e5819b0db2154c5b98c1919d656b465b419ba1b633542a9894482fb33a436c991f13ea42c407b804320562df2074c0e922e503c67ff9005053e03c20b4d17102d20a5c14f911082d347ac149915e82ab3d9c14b8f7481e317bc7ff40e181c20ac40df893b15c10386070830d085a410c20c90a70f7e5f3486190bd0f324a32070c2bb05620c341898417037e0554216966b01c2072c2a997cd01e20c34189831501361fbc0b48ca700f22bda0b4c695192e304cad68ca882b30c649aa4155883205a42da830d06260c5420b81bf01ee272c0aa97c102b2239a0bccebf05263ada0b4c2b1061a0c540df8d4301e20c3418a8f7c82b31c2c2a980cd0f7604fc0ac834306ed05660be813f25be0d0c5964155940e06444758c290b165212078d077052610b482540eb8d8a32b432c94a6819310bc8a04075958a016455240298bf2005cc2080c90651005e00b802900e902ee36381c88027008400980cc814b02ec3994075814a01d400b8315037e1f5439940a588aa0292074c0e9052e0a4c8a640e9a21a0a7c8ef40a580ea005c0df83152bc501d600b8315002e03c403a81bf2c36005c0df8573002e03c403a80e9014a0554075815282ab5fec00b40eb802e03ac39a8739084103ae00b80f100ea06fc4af86c701d605543a6874502b2266447181832ab5056607880eb002a2c840c180630076171a0aac017037e1b1c50195ef002d03c6078801682a7328c6098c951952522c65340f78076010c0c440eb802e03ac03a80f1837e1f54b2c89d281d7005c05281bf0faa274c1d1965881d3056400b40e19e9a0a4c7a440ab8b4236ca052c0170faa0c54c094017802e35f400b80ab1b0e488400b8d83014a04040cf40ab814a005c97088c32832038461c80e91aae02ac6b494ff1b1102ae2dd80eb06ea02aa075c3f903421edc0d085f70f661f7cb7e96df017a23e2074c01701c2518c61c40e18bce005c0708d6927de3622070c01701e2355c07080e9019e61746bd870d014a4b8446788070a2a0d4c2e780ea81e3005c05285e70a2a381c6c440eb85d23262074c0a525c2230c2f38101002e36246c393ef31560d6c6b440e1814a4b8446194cf26b6005c6bf8f59114e0f4c0cd8d69014a035e08085528157005c5cd80a528aa4c546ab837b1af5029605580a5002e005418b80d71b06361c2d080e1187222dc502952f01d6440c1708f3f1ad213dc6c483d3123d035e05283170156005c00a85351b0e03840758c388177115421140ab822202960528aa9002e056457440a595da2be40528af30bce005c57487d527de57bc57340a5802e2ba4014c3150fb2298c212842107de44a200bc0ab0052029457c8943128e0ffc00b85bb1552282c57b85a10f0a2bb42f387dd27de230c4628ae726b650647208d012642069caad87cb019e1bcca0781370b9a1ea457885512ade06ec2a7843b15d6054ca5c80d715dd005e01480a515da02940148a9301e22bdc1c88af90f0a02ec0d080ab0b46005c00a85e70fba4c2446188c715ce533c46083f729661f7cb7e933b0f46033c19b87710d124c443a58735058e) (q (ReplayFast.packedGroup 6 0x5202050c001073e00542d994d706160d8c30485f901063df48a5404f802a01260a1813f007a15841b78070800b028400a85b30c12006419480c301ee15840278001027e244c01e806b057e295415d815d028e2ecc0a180f500920d1c16182b52b42026c0b585f9055214ec232811b0f8a15d431d800501075494c1291b2800b020caa8817b02b63f2c7d98f8f1f4e1af41d8800482f743ec8a4910d22a244b48a6914f0cde10a435d81ec82b717e40ad83f3043a46548c391a522ea46b48d58765085246cc1d886f72659056e01888a32ef1020e192815b0106253c7e3408381063f2c34e8fc882b744ec87d910d225a45341d883be82370d5475040f7802a16cc0da94d70196017c28840a180320e7c000401980020e6412a80192b42009c15f82b5070203a2045cf2f1e661c5c798406b94aa534c03584e7028604fc932978a8033000412a82610732006401394d30b02549c0a1977d0be60e1c3dc8d468033549c00080151226098c12a824904c20e642d9860914aa623c04483870032647452740898186032c2e1401980020054489825507320e1c04597191406133c1bc40018b66182452a8015122603dc0bd8143027e022400080190056030c05883292a4e046c3e281890f5e1ec40c880a10a76056c98e40a181425a3c2fd84a315360e1a0c8c58d072619ac79a838682b700540bd80f70002046c3e287b1262204fc0a180190056030c058952705820af41b9838a8237005400c80f7027e050c01580b12a4e05ec2d986090112030c19480b703365df452a85f30f7611540ff84d70dda160475f9555049614ec98e808b05821fd4014c4cf1df20a4c79040198b66182400a817b01ee0224000814314aa00640ad856b298e0dbc3d083290a764dfc08d82ab0f8a06242ee87af15b213d48db8cc2800300540bd8001122616cc304835500510006bbe87b90f7e005407b85f30002030c05a92df26ee13aa014c01501ee16cc0448143026e05ec4898609013600a4ba480c30f420704039937f124e0fda0bdc5b30c12026cbbe85f3122603dc09b8143011205ec3dc84d7032201cc14780c3000207041aa974926fe136c1fb428f930a0a3c6a3417b81ee04fc0a1977d0be605ec288802b018602c405b80b5051e549c2f187bb11d240942d98609013617e4a9283c305de1b642188da082f716cc07b8089028604dc48986090136295400c856b298e1e848e380731efa05ec90082f507ed05ee2d98609298e03dc2b58a550136244c09b8143011200643d091c726fe046c039806507f24c443e2815b15b23df43c087a71dd2549c27b85f9080a389c20083fd0f2615d43328ca523660fdcbe387cb05ea1bcc0bd44058bf2549217ac2f505ee2ba21fcc4e107ef329c64d8ca130e23272181c1a730c209720c4d311009103de2d985f3036a624cb00818901ee0c0a1f7c1d903ba0aba1f6d861110229e21bbca2706ed0d4ea1585e2864b0d4c19243e1a37a24121e1d0bf2162101c847437987fa03a2185c5b30be6060c01d830b03690dbe00d845f1a6e14ea045c0152ab61ecc2a983f501150cb612397c086431f143e087ab0fb5075607a98f70055072e39587ce811717d409f8043034e00ac19680b526bd01be0da97350a2100769b085ab0a86005c00a85f3064214ac9a080c5116e1804911801900360f0c00e806f07fa0cec1b786210116025c0128121036601c40e589b50b1a11841bc839b266a284a045c9c7004901be00a860100324d8429585430be657fc0128915012d00761e18015002e27ec3008019064200740628913268216ac2a185f31c4e0e9c894808b0c4201bc779877d03aa456c13543c382464d82144c289061100761e18c390b565cd400e43c3876a2e6c8f88d7c803b4d841da8b9b0a8600542f996cd116e050457483c31afe148c07c8d7b003a213c03d80c325be02d448a87bb02a90f0eb6680150c6e0f4c45b8ae90282005c04d8d890df2208c47d8d7d10fe10e21dac01512250e8e80c84c320290e6e3d9899e82ab3e340aa829f05263e5a1c5c4cf140648e21c4c4d313b10e1e98887c5099e0ff43d88a0301d108ae11590f287031f7c267437b808e647a1bbc461311d0da6b7e82b304b90d6e1ad9177043a3e521adc237043e3dea1a9c353234e08747e34353846e1a9a1a4c237043e3e1a192c32522950cd61159038864b43ec1158f6e862f603c3e143158a2a044c40188c925c10c4e8848cca86231f6c7738eeb12990c3602f802a8617176c181d1890a210bfe9bc83ce85db150c54d424184764ea211ac0c3005507e6bdd884882f31ef44da402189fa367200fc01f0626008206ac4a12fee166c22d860080430354010801f08324314021991f08aa0e6c0df40e19ee60a4c7ca40d58042007c20c81bf2ab6210c22a83e6803f11540df8fb701aa008400f81b3008606fc20a828103ba1b1c42180b50aca038400b87d7082a060c03981bf294e5bf454f8651025a508430c837f01363df46fb8179193a2dac1208c1282f306fc1759244803f03540d98043004206fc0bc84150502077436388430aca007c00b870b294e5bf43dd8a9f025a0d043788dc30676083c0be417988aa3edc0df40d581aa0446aad884281d70d64be040d5837e11549b6402188aa00840bc97fb05021ccc0df4021862605e40df80170222105ca2981b50086) (ReplayFast.packedGroup 6 0x1b14363824b13fa089c07193610351038e07180c5060d06a62fc8a550c1e4d3c06288d50136052caad80952a4a140c1e68d6a81c706a40718306849717cc2fa853703524e84bf84201861e00944c3811f024602263f480d48067409422a8033210a42f485f80818e4a0122019c0452aba115434f82172c3240940808089211242348478201023204847f28f4f22f601440198879010241543fc82c9117e42948484201a1161c8c0244089808a557422a869f042e5864812829d21aa438c04490db02ff1ca40244089853a040408c81211fe63d7c04488dd02fe0b2487541fd808603320f6c5432c0a534c51085af0c66164a05cca1f017102c601d80b10619072e370860c83270c044a04143859e0b340e640d7902644e200ed47307fe00042fc91b301ae01645ab8ff5003a050c6ea401d8b521e14024801726824cfc61d801d0f46143cb01952b1182434c2288a3281af01241ff85f928e646cc0008ba9188e0f7c06b8dd52682365400e850f1b66580c21b90c721a60fd42958d770326025206bd47307fe00045d480d70287020c1fa80d728e604042fc91b30286072a06bc1ed07ea035a0f6c39101a30ffc000837528e63fd46bb8dc107b22ea450b8a1b0092145c17c83ff06ea0d1c60b8217036e07dca168e47319a034441387fd11f61e343c58205004e24c42e486f30dea41540fe88370dae22e439886890d224eec6ca419199ae3682041c1910002012417c85f92366020c207886b0402391c0f64201988e62c461b41f7922207b65cc89251aed050e1ff8001034e5bf419b855322ce050a0e5c04925da17e46ea82f90be6025437c88ab188e30f425598b1186e1f7c0d387b3017a20644da88870bd23102068c0491fea22ac06841c98afa585a0e0c29f0062405c4ed91988157012400b8aed0156264427e931715dd06b60c88000834b030c317806e832306fc0c893a10016007c0d6419b903606fa0c8c01f0c3a06fc00589fb301e280c2ad418983123f149528471255106260c48fc308e64a9a0c4c46f0a1905fe831829d20a905ee2ee87c482b75fa4c9b8eb71d860a6476741279e6e3ce478c87171e3904463bd877d096102ee30e81f08017002c0df8281017604442b98109808a02d4aad896c8177002c0df80bb12b6056a05dc1090502002c0bd80b50176106c0d9804303ba06fc2b9961911e625b40938245286e0504317817d059e0cec1f640bb837e02ec0e488910ae504260848281001606fc12d81bf016a106c0e4861d007607da0bdc4550213002c0df810902b71efc2b94109803e04220a1d357036a046e09692488213002c47481be80eb487403a87250e364aba03ac075255903deb5d8f770e2e0d2482640f39caa393205ccfaf2de63daa050c67f05b90226029847100661fcc04040758e3e4aca035c0f9109d013e05c810302124042024c017013500f63ac86cd013500be0d284b9136900a685c90c11eaa42f484288dd1fd5006600b8328800b0aacc074001800a00942d98005017e1824bbe8a550a5600042f981210232031409180190b8618cc0c581b3005200bc2ec87b90f66267c1bb933511d2295c479402f8be6263c04b85e30b022544073839e80531eecb9d85e3033e083c103839e80330f941f740058032265400c80052efa17cc01481b5028600bc01e8565055d00f63dd828e805f000401481b502fe04fc489803d0286006400285b30b6e22444c588f3131e07dc9888a0307321ebc30d879515b201aca9384cf07fa1dfa014c1b3034200a40d181a50032001400085b30c12026c2fc839f2c1e00ac022802f05de5492014c019000a00042d986090732240cb0d81b3005d006652a85b30c1201d400a8143018604fc015836f00025df402787bf31b600f400c802901e614ec02484bb07f901261af8048805301d40d9804f054e0ab452a85b30c1200540a18005018604fc015836f2efa1efcc6d9903000205fc01e87bb013617cc2fc985709465cec2f18547098e2074333867b073e0d1c229808928e600a2044c583145e3c4c7788f1f1e02192c100402985ea00a4659854117a62b0466488b5182901d600c80c30b6617cc0da84690196068c2e080150055013e00c80050b6617cc1f780cb009e06d423485c10a21013e000800501960fbc00c80c30b66182452a813f0ac20dbc0278075097628241fe407594aa0fbc2b0836f027e244c03a404f87de00042d993110f8a24dc1b04019803255242fc804f010501d61cc803d002a0d54750853b01ea039a027c7b3072d012607d988e8033552400285b30c12026c2fc801880530be403a8ace80335494a008dd4800b001415580010b66182419483992b420014bbe87bf31b60b941bf85f92fee004c3858341003206d4aad8909032a307ca928029079a35545d18c36805340c4923928512aa49f200cc005002600042d9860906520e6438583412b421154bbe87bb0be6050c0ff991f06063afc1fe8028800b00142d9860900320ca40618a55000200541cf891302ba022402787c50092605a027c001003216cc3048329002a0e7c02780898b66083c1b3830b0111013e00a89130b66182400c835514aa0ca4000839f1032057400280c32b42026c27b85f9009e06d4a6b82a101960aa428886b7061617043c0836305c61bcc05091b301063df40e59035234e407495391dd006e))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc3a68985131602aa0ffc2e328960fac17181a7036a1ecca25843903fe150c2a481ad249112fe23880008977512c4f783ea8973129ca2543f7ae3212f2171caf715ce0b8c57c83f72612179c57642e395e62be425c8ae7035a0b8c54944b9897251cc55444b9835a2a4c1fb8af707225e9c25c8399225242a225cc3f72f4e2be400b809b15ce5b3409b81ad15262bdc1c885a9307e1eb4c58892b125a1694585871f0e52513444e80012ede05d4c2b857115fa50a457f44b781260002259c4570001129e00b83ea893f16c400044958a0e2f5446195688547005c151405d8c8a017436d44858b62127217ac11f055d002e00582f48643002c190431380160c4a23dc00b2a4906ae00581aa8537002c14d44798016242223bc00b14310d36005834c8603002c180437580160dd2234c00b16b9118600589dc88a3002c338443b801626e221cc00b2fc906e600581b8886f002cbd8439f80160e7a219c00b199510c600589b6885f002c525401980160062213c00b198910960058d7c8847002c72644218016394a20fc00b1afd106e0058e568833002c63544178016374220ac00b17ad10460058e58881b002c523440b80163262204c00b199910160058cc88803002c5b743ff801638321fec00b1ad10fe60058e04874f002c1d343f780162ba21f9c00b17350fb60058d8687d7002c3ed43e5801631ba1ecc00b18d90efe0058c58873b002c61c439980160ff21c9c00b1cc50e3e0058d88871b002c6e9438b8016397219ad6bb046e0cd2019d55d0ae600cc6524381813a00021bec4a100010dde06180cb1546073e06781ce86e7030c04b43498aee55a2188c0cf1a52043a000c0011b2d05fe1eb8a1080030d246b5800b1b2a05fc6c8800106e6551c04d8311004a634c20443739b2a002c024871502fe36441a4831100020df41b98bc106ee03941c0437d801605fc6c8800100920c44c698aeb27ae0c420bfc3110bf205fa1a4c31102fe002c000955b026e0c441c3837d1b2a0d2461d4387802a13921c0d4631b890de617c804886e70c441b98e1680f30e3403c84c486ef0c4462d892517810dce17c8b0c86df0aac84a43678f66069c2f981ff0369007e2c085d71e5a007c78b4311801635ea0bfcd9502fe0c44950954b18750c4600580490e2a1f6c6c8853f201a43820bfc00b1b220c440bf80170fb630ec5638a930136147c29f90e082ff0c440bf8d91034201241b78bc1161a0be497280e511863714a9e9455019e0d9a1b7c36f2966033cbb585bd1b190dbe2d0836f15262ebc17c838501fd0dbe2d083911ab203fc17789288623002c0bf8049004a1c541888d6a82ff2e746c8983f269624ac4608785276a05fcc2d436797aa36321b0c95b0ae50d56065823486930f7c4584341aa4e2464b66433ba12648c4813433786b24edc10a41cf8342073a197c511141909a60b6826881e7002c07985151c910cb60058d828653002c6b1851f192a0bdc6b2838f0d2a4d242d086cf118e1b4c460879d0ee21f6c3e3430d818603f4065884e8617002c1ce41efae1642920cdcb03034e0f4c454800b002e0c4200fc2bf09dd002e005801e814b069cb7e401f814a007c18540a5814a066a00fc01f301d029605281ee837f10b4af140a5837e0fac05241bf80165ac2052c1bf0016274c00580a50337007c0cd40a59276002c0df80a500160c2e4e981be817702ec5014307a52247a4149915c86070c0c8f3829322b10c0e14f8297221d0c065078aae85eb60dc3ed42e3ab5a2bda170d70f03b60c1425342dd88c2164c036868682bf057c15f970e851f0eb41a583be851b04844fa42818ac2625212dc04713fd092e38e8048848f214c1524207901e2a6c0e493ae83e700fc19682470c3607ca100c65b0962529c225874b17b107de32c81e5802e071604a94a681573bbc14681fe812b1b9c363955d05ca18b40559357012a176c2ea86c30dce06a46a381a70342022400f86c50d821b1c37181c50a7e3354b4680cf009237dc1db82e118162b9a0e2c1a7034217e400091b32a4a375404181f7032239bc06840958156176c2ea86c30dce06a46a380450076069c0d08089003e1b1436086e30c4a187404a858f0b1a071419482bf057233542fc848504da54941bf80831ba902561e980ab0352068404486c50d821b8c36981c505ca0afc66a93ed0bf201248d9809514fa37520e2c6c72aba1b9a0d4c6c70dce0224091936d0c6202ac0d186e9034e1b04704842c8157022437386c70c3a02ac09181a9270a4e8477741a9811218c405581190242048c05f81b500861b9c3638549033e0a343748207085902ae0da80430d861b14044801f0dce1b0437180132fde27fc4da8cd500024922044c6c50d8602240d48455015506a60d9832e815706a404496cd0d821b1430785f90dc602ac9a0809b012a140c27e8d8a815706a404496cd0d821b1430785f90dce27dcbc580950092142c055417d822e047c0be41a98112181c2d886c12d9a1b1430785f9035246cc04a80490df24a52044c6c50dce1b0436386e30c3a092cb0893a103ca1b9c30e93a10d8e4db418786e3049618c40e281a30f3602220e2c6e30dce092c30e93a10c620714b1086c7270a0804777424b88aa18c437186c10d861b1430e86e70d8e092c4fe80e3044d06a600f861d0c621b0c37186c10dce) (q (ReplayFast.packedGroup 6 0x144c6f941fd83fa556a138c5b5000109b622f927684cf4254870872921d1098e04a82ae84bb46d48059201240a072c8ff40b981720ba45378a251ee5093686d90dd0e36422a0a1c775028509260d383c8846f3e4c14b88f7256d079e0f3847308da3dc414f8fd283cf070414f915722ca3dcc2908ffc83833f6c23792ba831f11cc2368fd3052e3e420c4c18906f905de15b8ae0811342147aa823d2179004600b845102ee02244e480111266097409180450026063c0d6814a831f00440bb808912660974091804503b227dc2e3413b816e1b2a044c01101120af40088089056e04ec39f8f890ca226c209dc01101120adc379817705ca097451584f702461d0c16180ab003209b4160837f02761b4c4e586c113621f7c4c380130e16196438984e308a24c4c2fc81ad0ad20004171818f00f63db47dc8f451f663efcbc48461106e1a4c46b87770491063e04d8ad508d104ee0bb801101120adc85f8155019245a443c913d052a4742044c011031e04ec15a808882770044158818e811300440bb808904ba048c0c7813b056609c400b90bf013605dc36c897682773e047a28f6d02ee3ed401c864f1f7a0044044825d0246006410b81e68113063c0bb80110112006410b824d02763ed47b68fbd1f0200e432782b504cd04ee0088089003209341318217031e05dc00b82b3056a0704222813b228a4a3c80d916b24b2467c941803100a20d2cbf381fa8277410c00c8217049a0ad40e08445217e4164bd2813b106d070605581c1046e42fa0e0c6d304ee44fca8181c1252909de0828ffb20360e8c80a90b52001063e0c78f5484cf079c7a2424986863e920c7c46b031e05dc12e865106d207120c7c177217205dc821846b0022048c2228019042e0da40e2865900620a2c09b82e70002099c94d827710524e2c46f91a1049210ec0c7837524b50b9e0088369038a644432c8123015611140bb8465081201ec238853f07ee06b41b396cd082a30145b18bc71c8a026a145c44502ee0a2c1738000851705dc1b48011024640a400989f7130e1114021802b13fe02dc66a85b12d36128c2c0828a84cf099ca3e446ba0861a3485f441f861e1ad21b4c17700221d3c3a4825c83cb147404d4177808e02244c281771f110226008830f01110046019801102ef196c0f2402989460002008c0330022005c1e5865d0ca24314014825d06d21eec9b683cb0ca2197442182c51cce556c0bb937a802300440558f55222a4212008c0ab083e0bc4906801700661114908911d1f3a3b6c04a94a70cb2485c00880cd00862754817401180663c2c008828b2431111632887470389107e22a803288133ac479184711e4d0bc6178804885175fbc1454369802e00940148123006628b41e542e79eaa42f423890b88403012417b820084f33d547a689cf1eba3d847af86bb0e4a0172100c2f9081506fe057827882e7007464e41198cda087cb8e409d8356020a014c089004a00a406a81dd023215cc1b48089004a00a406a841f03ba04642b99043210a0bbc09091932176036c08a807321720dcc0009341013a0234173860102e6102208cc025018a1a7a06ac1bf26d900a6044802500524db42168f888053022420f8025018a00a434f84448053077401280bf018a1b1c4218ecf1da203543a5811925fe57fc10086cb0051035612e80d51fed11162b98024883f0094429936d0ae61d1411bc6510a5107be0f787270e3248520f7d20f0e364a52044c1232176045c7f5811f1eaa009400b81ef1266410c04490bf1f120adc15890c120b21ae438c89be83df009408f8f55022e3fac02881232176040412e90bd12920f0c2398ae1208642fc15b8237006207bc86043f7a0664a2c2a6929a879700940d494a6811302240f443c38cb6009404494a685df410c11890bc85cf0274046842d218a047c08a812100e6009406d934105de0b9c85d904326da077430097f72172026c0b9c0390c9e3fac23287350e8a617486090bd2f36134c23a88db16ea306c6778ced0bd225d40b94373a17642e423690bc86d33fdc4f5808d0c010b8e7c0919708e2466a12ec4a11cca00020ffd361153507de17f916c8237046c05f81ad2d9a556c23c89c107320dd4894846a823702ac08d96cd035a0dd4041410b8236042cb66839908f206b489483752151025e157809703ed042e08581b3008616c4303969b30ae030c08d81ad0be602ac00a91292c420dd40ff8455055209742b48775109e0f4c06782d7126e050417187c50f5e01241b083c305f24ac451443618092109420f838f27d60fb2171c7b907ed09761cc8467215107fe0d683752c420054b4d98570be6020c0618569109e0afc1b982af03ef1eec2f1410b8086030c08d81ad015607741ba810b010717e4041847a823706b42f9811b30ae07dc4b980c32ab6069cb5993112e76555a0fbd55b00861ecc0fb411baab6010c3d981ad0be6046c0fbd6211a8d046eaad81a7035a046a055c1ff05c606b40d381b503ee0d84055811b87964c4437782a714be046c12e436183fe0b8c0fb85f30156030c0d381b530ae0d84222931086c30a9cb9d955704b907fe17180ab097602ac171897305c6069c0da96b303ef0b8c3d9889701570b8c0d381b5008602ac0fb836923da5aca0fbc2e3034e02ac0da81f706c102ae17181a7036a010c3d9944b2622) (ReplayFast.packedGroup 6 0x10499788390ef61efc3dc826f005e4f1425282830222163c2c382a525be39ac036806f0da2177c09a915b040a02ac005833f0fbe0b44027825c80df161c28886c880db08141ba402f802200cc020883904de1ee43df8a9b265e0764026880f0b5a004c176800b08fe020c036806f06ea0834088802f0b26174415286d0805f162c017862080db1a043a0811108721b249d780b3025e01b4015406f83b216b40378ecd2425020e1378683022216242c887b9005e1d9c105836d065d01060ec8663009a00cc008804108aa1f142ba868304de4e6a020ca9b0cc6203c176801100160ab460381d90b5a002c3e285d30aea11649e293af025601041f5874105ba0d52020cc0703b2002c29880c30266042a019c04d0cc64e6c00580268043055c1aa40139536203c0ec86ea80230044020800b11320244009813f002a08d2009c0110082226404880150b8d00460208011088e124435b8dff0c0e129a008c0150022010400585430042004c32f95630aaa0c7404183a703564d8400b809b0066080c1f5885f24f249bc33e85448107002c00a80930349004e00887c7002639ec253401380221f1c01080130152123c9b084a68027004400580c3002a18bc0328041028202c4427802100265d7c04987c7094e1f142ee87c7262202ac00593610fa614ec27a802704d20dfc041402180160092008d5e70906123c020800b13d6004cbaf80990f7e4cbc05e801106ea49bc93980490e520aac9044011ab2e00542d6800b01da18e4008809f110a06ac010926e802300542a18033002102f63df800b0dce0054088866708ca0e9c10b826120a240b4133862921d1026605e8099013e0e9a04cc0150016026489440bd817a02fc055804900160dd406282f901920aac8ff40c985f2145c5cf8da11ab603946d140c580160fb4212851724d244cc92a926d0c7e1a5441640bd817a02fe00580ed0dde0f2a05ec0150016026631c80ed00664ebc06186208027002c1568012806717cc2e885d30baa17d40ac4013901e004c41c8093265e2a6c2d681d900dd004e837880f0cc65ddc54d82ed03b25d7c00587c70f8a174c2ba81ff002619f43ac83ea802716b40ec8011a3120692005c00b2aba004c00880b503fa210a009c013001615ca009c01100163294aae4011801600cc05e8011012a005ca53865b0ca211540058013000245ec06282990191004e05e800b013202fc4e0839b2ab611541dd801281933d242389046817b02fc04c89c12ab60e6c04a8017294e196c3288455001604840ad80bd019200041b980b7018a11b48448299208d03168258299211902de82482992115026622a800b26d9004e05e815a801702dc091800b016a0e6c00987c5022e02640dd40b78016004c04c8ca50376002c05a80cd0086011c1cd80130f8a0c5c05b88f1128a0b8cc219718816f05340054013801602dc05a88430026048c0fe40b7823e27d2009c00b10860a8c05a839b05664dec32d82b10d8e07a415a82b703ba02647ad81890942000400980ab00f602dc2fc81ad20e611a470783df16ad02de00581dd016a0a8c30f86590736186c1904013834e03140cf955b025a1ba477084bd0b16161c038400b8132002c0098017023e02dc04a81e907960f0c32e80e8816f004c08f800b013205a407080b701c503a60088307094203a205bc0f10002203c05b40e99eb600042388f930526455205bc2370021004e0058099132a27dc00980cd0a2202dc16c90e10f764d52009c00b01320114113400b82460064005874f088a004c0e280e90366196432d80ef035a60dc92440ef8086196c29f853d2842115c5f2814a81d3002c3a781c50cba03a41f583e681d31d3c09181c50cba02acb6681ad0bf2556c08d847b010600740c8400b80165864570400b95c257d400b91f50016544409183eb035a004c92440e3a3d24b0414b929081c324cc0b440c981de149c12d4099802e026400080c903ca02aa064c09909ee005c064898701c21b1c05f82b707360a2415882b32ab64dec09686e901c605f430340e181d2032404c800102aa194432d811f002205bc070846f22ae0a4c8f240e181c200420b7c4ed002105560648017079503a6187895f0193026400080e90192203c4d3811f02dd032600082f50022055423784730192090c181416f8022063c0b781c108de0a5c8f240e981d202fc1cd87c50cc20c3c0f84117861e648a074c0990002047c08b80b5056e00441cd87c527ee079c00b841e813313dc04c80ab002e047c0bb81a901d105de27b80990156047c0788117268200840bb8f1481e324ccb0c84a081d3529c0f48d38804303a40248277004103a613b8da68133040427b8017013256ec18c4099820213dc04c825909ee095c080820708ae005c07882bf01fa1f7c23080e88133005c04c801884b313dc12b8101002e006404c825884b7261c4e5870b08ae3c5427789b113e6177432d8659090a0c8204cc98708ae004c0e286510cb6128404c80b11e1a033212cc51f0a2e13dc080820708ae004c4ca80f104b602c415f801124e211dc3ef83cd1c3903c627585f5020213dc27780f10bba04146a3803b02a9095e15a82b71e29081e22b85f500320b9c12b8259040e15fc9fe42e78032095c12c84a085c71d5429e82b5056e63f214fc4a1097d0a562918000851709fc13142778092))) (q (ReplayFast.packedGroup 6 0x8e411680af0d7a18344e79043108a211c42488550ff621a4860842d215642fc85d81ef09a6041c38080dd0c2a0022068d0a7047642f205dc0d305a2034400680bb1fd60ec47f140bb81a2034c16980d5064e0034b9380e7139e040c11c823d045e031c05580ed20ee40ec05d906c81db0ec405790a7217a4304821979f0cf6036432b83230b722114359887b1a61039e00697c301ce203485e40e7801a08ec11880e720da0ec485340e7af860b4c06a800d01ce0ec476790c1090e072c85d40e7a0763afc83d842d090e1c7c3ac809a81a3034c06a800d2e4e41ac16880d11fcd034e1db83c1001903467648ec701a23d4403197c32f9e427c85181cb04764274243909681a3040c11c823d045e425c84f903f017719ec32b832312f202ea04fcfe721020b1406a809f06be5f047a88103004902ee18586b30315027e162906b1fce035416990a30c1a210442590812132425c2038a15213e102c84c9081080e41ac7f38239045a3d4481f90ab085a427485081070e4205a2043c2c703b6021c031803b0176210c05a802b0ae605bc0518024810f3f9c8408f51020602ec4218573004901fe86590450462421a03cca01051a0f02019c3ab0019007e06d80cb0186073cad1400d87fa027c6b9803300fe026c08082f90016039c520800d034215a40a580cb07a638840e38517019e043c401887101a2103a006ca411ae6021c080807f0136319c6c081bd00f200347148cbf1b9a388428b8079001601fc04d82f9040a009c82a9085003e01ec40480d3079e2ee40fd401f8016009c06185f3093e0a54259801f2436000487880ef096a1f8c2c980cb0c41039e0438033013e35cc03f809b02020be449280e7186d000609980110001039e04f8d73010e0e44019810100fe026c3c2935d093e0be4072800b03425b340a58607019604dc14a87f128e6288c64a8dc70ad2071c01386f9127d00ce04f8d73010e05ac5218e3f001600cc1c880db034205342b4809b0186032c1e982f91b46071c09c8517019e347204fc0e7010e002c71f809f18d217e40b894631b9d027e1c885a30bf2053c0cd932b1a76103c04f93da81cf021c07380db1aee2b1c61b40e79aee021c5638c37010e0e44005804905f217141e98087002a0dda048c4950091023e0768592810f2e6404381ad1ae5021e5cc808701cd006609f856106aa02d400c955c810f021c00a89131ae1021e00a81450bf24bbc467880700e60ff408081b500761444048808f0a36044c1798cb7010e252a0a2c137029635b42b0956f0121039e5cc85f907fa05c46aa8d6d002a052c0a2800b07fa040402482f901964f54067819729a606d40738510832f04dc0cb8560828b052c00a8d710b5e5cd40a24197aade02fc073417182e204020cac6ad009105c60b88d73068e01242dd88ad0d5a35da0c5c2710312062a043c771010d05c65cc8d73002e0672082c9bb009101e61798078801b0f6c17c8383081e21ac9ad8cf701a621640e9886f289a21b444789df174606640cb85cb0b7e065420e941529be05c42ce8077020a388426684c90c8e10a4006419d81fe0406005802481ff0d1c04d83830b460be407f851f06920f541e9809b05f2119c521800b06ed029e08080a68327040488341918202278a051c1010145063e080853c824b04044f3401982020062055c1250155023604680aa83130e04055417d861202aa090c1210155045608a80aa8183030405540c7818e02aa06dc0db015505160a281ec82ef0a5c14740b7816e42ea0a1c1dd028505ce039833482df068c14041698522064a0b0c251073d051e0058146810f002c04340bb81760a92091c12306f5056e005897282b3002c45441558016131a0a6c0db0339052e00580c2814f1194053414988ca111a09ac4650d690006252800082671274000412f88860002095c5250001047e24680008237123c000411788fe0002085c6a3000103c6220800081df1aa400040ed89120002074c49b0001038e249800081c3126400040cd89160002064c4970001023604680008123024400040c58b5a000205fc45b000102f622c8000816709948e340a9802a1e82050c45d1c59027e0eb80248133002c40c4025804a02aa049c27b0791020e0b0847c80df000429880aa809b14bc000404186ca0c2a017c1730815004e026802f1536004c40781d922520104036878708a617540d881af0c4244da036c00b04f5010600582ad005e002c00991291536013441c89f9101e16b40ec806d00de010414181a480df2a6c40785ad0cc60bb40ec800b10be1f246f4404180820fac407847f005e002c00991291536198c41c81d90e820cc42ba87c5265e044415286d10bbe06d2036c5d30baa019e3e2804fa65e06d2020c0111536203c0268013005e27e441c824504aa010400582a53196532c2f991290b5a0bb40ec87c9004a030c45781490b26019c0d180a08083002c15298cb299644a42d681d90b2216340e4835d06c65b4c27b80ab0ad20694c4080cf0bf20edc019804f008238ec71488ab07fd013e1df8c6518be0be49f28b188083016470f83f91156386a019c5f91b46383c63481b91c7d00be0ec880f005e20e435586a300162a6c331885f13ae07fc1f5402f8cc62a6c0ec800b005e217c01980111bce20e2017c1d91536013440785ad0066004c17680110016) (q (ReplayFast.packedGroup 6 0x134c7f0811505e603ca031c7210e4e413ca99904c80bb00cca6e9040807b00ac0078286806b00ac0078287001e002410b80350c2e417a01ac009001e415410b80350e8a54cc04d872120c900d6004802b0066003c82b903920aa002c10b90630e4e026c39d90650d720e9c75e8ebb030606048118679006a51bc36e84c320b900ce007803320aa08b481c40338442086c81e402b8012085c123400f8012003c10b938e80432b8c004400f801219ec0ed8217001e3b14761903d0042420c1198f4f2f86018c01980d5055e098c328803b09621f8c01b802b0182029c074808e805700ac28283392e4e003201bc03b02ba188405180c08067003c004903d0042420c1198f4f2156422c00582c921220a9c00b8a67013500860079085001219ec10b897900420b1c00582c5210e07340198359059227a41a64021801219ec10b82af0ca2008407583591b9200a43a386ae80430024069835f02c1003e0048021006e00f401497c3001e0d641af80d2801f002433d8021055e19440ed8217006e00f40148263096200ec03197c301aa0174007833900560804060405da0da08b481d403d801200841578651042e035433d81db05a23724069826309620ce410080c7060900de0048021055e085c33d8747274500a61d280aa8043002c13d8217108615cc00cc2010049002610b80190042002459082ef006e58a40ed806300520abc2b9803b058a02d403f802b0a9200f41ac827b086e00fa01ec2af0ae600ca014c021001200dcb148b210032085c01480d5007a08c475c8eb7007f00ec03181db004a0d5428880a3030662540c3818106b2120201ec009042e03545908021006e58a403181db05de006476f8edd20ee121c86c803d01a601fc1d68355001a04b4aad403d86be0b4cbe090e505a2199c35e87211fe20e243064037844a0864825402980520a9a019c27b001a0eac043402980420bac0244009842e10b40148033001210fc16982c901a5002601b80290066008400c8217007a0a9406982d306be0c9c0048ebf01b900f601b80330042022410b8045054a5d2413c823d21c6439c84f803f20ed00de10b88f302120352014c021007a00dc10b8028807f0ec435d805c807b00dc01f909a8067008400c8217007a00dc01f939d006500f61ac803d23b100ce10b8019004201149cd861b006600f401bc037047a4afa01ec61f0c360cda01bd06104463d72019c0210032085c07580298402012409092a30e4e1ca487140218032085c842908d0042348c82a821f207a00fc0199615273a423c152906900521aec1d482ff04e900ce84080190042348c8469055043e40f449a9093042e00cc4798949204e255484440338042423482a821f207a085c152908501aa41a4b93842d015900a6842800d11660eb41ab90868043006410b802106b20e7a010d08500324204010800d00660eac1af90868043008401e8019042e00dc0148a0105a60ab421f804880534eac0f9894922f600a4138830a806f0ea481390810252085c1a3835f11c2280442b8949134a1f9c844833b006e04f201ec02103b6423484280191642018c01e835906be4204069807f07560034142803b035e020c015403da04e40f401a80631d863b1410b97c12f9e189c848803d00da0d1409893d9030e0c2a036d03d075201b406a9069275a4f3cbed403d842e409c81e8035210204a401983a9014a0b1416880d520d206fc7f24033a102421410b800d01760eac16290868043006410b80211642060c185821700320084590908d210a0d641af908101a601fc1d582c9001a42445008079049602da010d08511e600841ac835f2102421c500803280430c8c30d883927565f04185917b030a00a200cc21725e2027c00c908d210608fc7a7803d085a008200cc21725e210b400c409f813e489c857822520ad027e84683af210500f69788217007a1d7400c403da5e2085c01e9615210a41a404f9087075a0ab4056c1f7211d027e10b803f00c6029c834908d2c2a0b441698fe52122072c306908b1092046c3f590890c820ab4847843f260d00f610b92f12c2a0a92010c019211a420c11f8f4f0452415410b802101aa0b2401e402180324234841823f1e9e085c114905500c64bc401f803d210a5f3c16982c901a6421c06490688033085c04f802104760894392855920ae006401e82d505a60b247f48e2702d241b200cd2f1042e008411d8559007e089482b80631d963b3404f87250c7a034414e80a3014e09c400c861b0c4e1a049ec90b302ba055c35c989112c602b483681f92f3d006610b802104764bc42ac822520ae018c01f80a3014e09c410a815d031a0fbc00c402181a2027c14e92f1215e08e41108f5d20c2018c010821501ce0bdc02440e7807e0a7401e82d30592432c069907701930eb41b6836b01821414006403d824200f2010c03f0d0200f40908681007a018c76e8edf07de028c05380c900424f6204fd0b10476438a004c00f01a6002400683f527560b4c0ed809f00c65f04341803b146e0c2c0c0818715b10376243842d0079027e06a808916420114ba4842d087e09e411e90e521ce438c35e805c801f034c004800d07ea0b44be197c9001e058406a809f047208bc0fa9040813f3d047aa82ff04e5002606982d105a603541d4972701760d7c108809f0762429c7f580d12182) (ReplayFast.packedGroup 6 0x9401a811b2e9e1d2c1f5405d802a004c0128035019a0abcbfb81a501f6014600b818e8033004c01a80cd07a60064028805d055e0b7c16d8a4d01865fdc034862f0abe1efc862405d802e009c02983d3004a1f7c02e8057060101760288025002e063c01a811709ea17742ef82ab00cd014600c83d30026014c01280350236014415783c51d5500661e98013004a00d4066801900ba0a2c157865b0e6e0f14bfb813b031e372c050806d8bea15d408889b500c706cc2af405d80320f4c0298051804e0b0c00a87df06024c0c0e6816306a900c688c8f9923e640248bc803100a2046200cc01907a6017400b809b006a047c155907720f21c5c83d405d802600d408f80cd055e0b7c16d8a4d01865fdc034862f0abe1efc8e2911923f25dcc8f9405b86b63d9c115911280af03f40c74053802e00d408f811b00260fac8748cc71ec500feb5d817315bd00d601a80248077177c0d181d4806b005c0c880350cb600fa01ac03b006a197c01fc04721ed00ee0be803a806b00d40238148805f00bc1cc40358b56157c02590f70c3e00ec00b9551013605040919311035a00341a18027024a06ac1d38f53006a3eaa01ec027035500ee0098047029243dc32f80c301b200942d5855f0282011c1f781ad00224c4414d8937013900e6274818e806f1b2433e84b0806b1a5c03e8fa91f720ec47ca4033abfe0032016c15901260fd4b594029883653fc20b402184f60032007c6070002147424f4009859a0aba001c38700190006870802d0042089c76b8ed90006085c0078001215a002401f95e48013000c10b8017026a00ac1f54001800220a44208003001200b40108227209241d410d905f057a437415d860d1fdd000601090490002434c01682270635003e0018009042e005c01090490002434c01c802d044e3d6c014821d20be19eca4188ef21b6437c0078610800700b483a90bb000600661e983ad0fbe0032001c0032116432400c82c121b9006601090490002434c016822703a220a483a80070572417a001c003004200b4824800121a6193c01c822707a242ea001c021005a089c01a4001800200b4010822720925d7c7ad803100060abc86d8649278e003e4148841005a0084113907521765efc46680af075a3fbc15f90c8800700b4010822705560004baf8f5b0caa00b40108227209242ec004908b03c2006402397f7105e43dc2a588671216042c87087bf079e437c007864d0ef2077c3b08154800300b401082272092436432180030012422c15780192fee196c02390f7277220bc48580112d5e4384062854b0042412486c8643012a1efc00090df017a1de43b084b08007005c0168021044e0aac86d809b21b21c5c86e8033005a0084113904920ea42ec1d683cf10ca21849b28841275a000ca4a402180160082019c2c1219100861548020805343647ad829f21a5008600582ad2116006486d802104be00dc0244021805a41d435d80212116002c00c81eb001242ec0148f5b05ae0b54864905f075a09d4029884502ee1f8485688df13f24362010c00b055a0084024402d80ae422c0058009054e436c1529049006600b42b1882b109a00f41678021007500ce02b908b00160a9c1528009007a09ec16782c705961dcc86e802120be432433780332aca0e5202bc2b5007b00f400582a0808b1c5c024403d9fde002484580290032002c15282a72092436c02d882910564e2c426803d20be015cbcb978903f6437486c8265215a0d2c16690c8807b42ec1278253215a436401b82408077002c004803305f900de3938d0e8033002c0048025003200dc01a8433084e4d8475a8404806f00240128019006a10c42138eb5080a244c092946b080100d61bc8024803300640244033855e002485d904921b6100c32490c900b620cc3f586db0d720b3486e4019803200d415780090066032c061810100560be4010827b06260b340a18301219100d600480330032040401586d3054e005c04d82f90866109c18984d50bce412483a88c5111e26a426584ad095e419a019c2f1020100ae24f86068033011434f8018801f41d41d8909c8013002410b802b01aa1d7c0078035042e10b2010c24d14ce424439390ea801f0024015800f055e2b8c01e400f8042002410b8135004200cc01e800f0012026c17b81890242085ca9983a700b900ce10b842d006600f401d80090ca2008401580d51d8a3b0c84180b32116018c07486af0cee19e401b91890302028a01bc189011a03a43158679006e0c2a031c0090ca200f4010809b042e00ac007851d0826045433a405d80ba0884832872120bd017675290b2807b3d3c010809b05ee085c01580d50049008610b800f001200849c7803c80430084004802b042e03543a2875e8043003c01082868057003c00482170056091c01ec449006b00d410e8223207900d6007962520a900ae0078009042e00ac0058033006a03a402e803d20ad0176004803501d200ac005821700ba00f60c38125004900d6015800b0012085c01e8617006a40f4031813501c6422401c864f063620c443e843d054e0e82031c217001240f430b87150e8a1cec84790910d72018cbaf83a080c7002436e80392ebe422201ac217001200f401580350c2e002c10c904900c6026c3a2873b209a413c35c86072ebe411c32384c328fe239445e8ee509a2)))) (q (q (ReplayFast.packedGroup 6 0x21ea2a838d29fe0e4a041d437306e012406240798092002403c4081a1da425404090e880db019c05f4007855e1b4c8e2912b00e6002c9198009024248a418d88291082001c807860d07c20222003d12b2432002c919800924520c6c4148841238a020c15786d3238a44ac039800b230a01b40f1900f022a01f4919810d010e201cb5c89071052001c0444087a4765d7c91480732256002c27b81212156021c8c2806d120a40841f8408385aa0b4492192d9244901d600a812d25ae03e403a4045a15e42c402290b280ef068403e814b036a010c041810e80d3000c020806880ab1e2443788c1013221ac42c81d3289a21b4990888f00fa05442d481751f0a53dc979835112aa01dc04980950eca243402a842a80d306841bc80b9070a02d4c58886f289a36ecb6681ad00d204dc0ba8988817302e40d68a7f068102e60d083d5068e0de4b66814b008602e41ba840e817301f443588712832200ca7f810f1516020e06781c680d30de403e96cd0ad2052c02183d30622071a020c02d008201a41ea800280d3179c1bc807d069206542dd800318623042020c02d016e232448088c326b6179c2fc800b06f201f42538041032a041403483cf009e218436988410112001401097db2389010600583d307aa00bc0204069a87e311a016c069010600b46d1807d089a0f740ca8c7c805b000c1ea802d032a29ac1a08bf28107367405c806906f2368c1ee81ad0106103c435941929fe000c5b080e518f902e60d6806906f2368c231893d17e5020e1c1838517e501a60418069173e06b46ce40699ab6020c5cf80470b7630f40568da2809301a4024406780ce0122016c02d0091003e007804880b7016c02440b789aa012205ac2fb009102ce2d28048810b021402440af8b8a0122056c567009102ae5518048814f30bc02440a590460122051ce9b0091013602680488143504c024409fa496012204ed8710091026eae78048813351dc0244097ad26012204ac68f0091024e3458048811f143c024408d8a260122045c517009102263968048810f1cc402440839b4201241c882f900fa020cb6681a1026e113c1e9813910de21c4a2688032ede5d2c08740838106012417c8047276a368a041c04905f2313c4928da280ff000403ec04909ee147c28e85170056367203cc0c50ab901d6316876d097901be1f2842300b20e2a036c06d01ae4822036c7a52256088488240698e2a0642033c715032500b61d4871501fd0036016800c80c70924006405d8972003202dc71506510016002800c80af225c006405386e20032027d80f0019013638a83b88097056c006404781320032020c397001900feaad800c80770ea441a403582b20032017c7b3001900660d3800c802f0fd4006401387520e62004c035023e005c026809b009e002421f80270012005c01d80c3009e00d4026809b023e004c0178301003100beb66815f0096005449b4019805e3132009c04f2ab64cbc9884009802e00ec061804f006a0a5402685f3023e045c08d80cd0026014c0048019004e0b0c15b86bf01a6011c0ef819f008200fc00681a72ab60d4c8bf87b515b21f2496b4041a0e24334865905b10a23fb201fc3a906010066009804f0012014c00b803b006a01bc08f811b07de0abc135856904f60b3c180801880130b04004403b809e00d408f811b002600ec01f800d00a6238c160804080a70af40b6404191c628ac19282b7075a016a01fc03b006a013c08f811b002609ec15782bd007d00ee01a8017009a026c027811f0236004c07b8217002e013c01d8035009a026c2f9811f022e046c066801300a6049c02080b880a7005c0278035009a026c08f82b90562014c2ec85db01163afc1e3800d075a3b3a029c0170572004c10b803b006a17cc08f811702360334029834f008242a2029c047002e00ec01a806f05720b840ed821700a6083c04e81af02b1014e0a38466809f00d400b82950be6033400997f7054e0aac06189fb009e1efc031404f8a86025a01dc1ad002d00c6a04800c802f009402880350256005c023844b07d64fca00cd0871eae040c7f6401780320a8401a811b023e004c02b826b004a005c0c7809b019a014c00c827f04fa09ec0788031054e00ec16580fd060201d201dc035023e004c066811b004a014c00c827f04fa03c4097803103ba005c0c78057007609ac08b804e80af00d40128017031e033400c827f04fa03c40188117058e13d42ef81b5054e4cbc0bd403982221f12018c1dd0d96005c0c7871100d9006602b8025002e063c388870f09c617d401a80cd0032150c07880150aea0444c9b855e8033004c01280570072006401a811f0236017400b82bd0582019c1f591af00624ad480f8fcd0c26454a033c01305560176bfb82ae807300e408e8737055d015e00c8053004a13dc21a805d05ca009c00b8067019e015c034810f0ffe200c44788c90766339460e8cf3066617a4ad24069804a005c0c7806701f600d406680150349019e00a8035022e009402e8017031e13d42ef899d00a6009c08d80cd00ce01a4c8d804f809e157c317807102c6059c0a94069806a045c0128017031e01a427a4067806a045c0128017031e13d403380698cb6197c0bd4067806a045c012805d002e063c27a85dd0bbe0ae41e380cd3236034c0d2820f0679017602e8013055e) (q (ReplayFast.packedGroup 5 0x17401f8041094e01fc02d8769006e013c002815506fe1b4c15680070412027a000c101001a00ec4678875007e00dc1bf800104e2002c01f80cb0186021403980a8807b0404005803f00d2016400688cf10ea129c03f9095007a00da034c3e300b317e402c81ad036e383c034804700962eec1958375103d01a600e81ad172e56cc5d54055803a0dd2004c069001100b602a802c808301040044085862a00b2041c17f001102069da800880ff066c004405b80b6002200ec009003a00b203cd1d3005901d67fa800880e30214004406f815e0022036c3bd00110196053800880c7028c0044061a696002202fc1b90059016602c802c80a702840164051b17e0022024c4ab005901162f3802c80870e44004403f86f2002201dc3d7001100e6046802c806f103c0044035870a0022019c043109d00c61e9801e80532a14016401b80fe040200cc0190069003605b802c800300b42fc800080130e3c00483f3076a040401881ad065a00b4080808b001a02b400d9657118650641ce800d0342549cadc80fd005100c60d6800d082202b400d83d92b82108200dc02d0bce12ac04d400d803606b400c800b005e003401f401b80120fca000c08f00920002004c01b00be00b4005802500360024b668137006200ac03d8033013a10341864033801610bc186402b852a00aa018d6cd089e0f4c0d0800b0196052c00a81c7019e0d8200dc32d005a05ac00487ed094e002c2f3808d2eae230c4629419111e00942548eeb00023b9c0288033003606840da844f07a60fa4043401b805a179c9f7839c801300540a5800b019600240d08a1d036900460d081b50016032c0a58015038e15a42fb802f0062014c03a8062801304040058011003200bc01f8009001b003402e4009807e00bc00c800b26c2002400680828023002c0658101002a150c008801b0be616ac0d2803717c5006e01680cf011601bc05680910002106403c814101e9004608080450022040400a8543001617cc2d5936113f60694004808330861efc3dc81b30076178c09d801b00261f24107826d00da01c200dc01b0016032c00a814b01a609fc15082130071017e2fc847a808b01bc056839c806f1e04c66839c8023005400881010a86002c0b580810be616ac9b089fb306e610c0d291890efa1efc3dc877b0366018402f8065006e024c033891700721e4c33c837522520112049c16b01c212dc0d583a700890206016801501260044039808b0016129c03785e725c60c5446280011dd60b94447804900f2038404184a9036605e404040938296002c0d081b50196050405881c6805b00b421240898f5a02ca016c02d0201) (ReplayFast.packedGroup 4 0xdc4358f851a5601ec0158daa801b000c00980078002006401f8007029e00240284007800e46cc0008019007e02046234009800a015400140078bf2000e0008003020200fc003800d001202043d6806d1bf10026006810100060c7c0048dfa801b00040058101000e00fc03e8003008a0104041800d008602040378a350062315a006c1010082000c6b24007807e129c0034003800600340b283fb0002036c01f81cd019e02aa001c00d0006003406d8001007e36ec0408db8801b37dc0008039008e020c006400780160dbc027400582d600060008007000a2d5a009c01d0025001e005800528c6007cb66844f07a6000c010830d0056260c4b780071311008600580cb0296036c03e80050042213c4c1898912f60134024802700e22592010c0051756033cb66844f07a6518c00280df00a62e8200dc00b02965b340118033005e032c227801b00d615240e1401f8016518c06d803f00fa00140018021008a00a400f83d3001230845dd4029800a25bc014898880432e94002c0010009001e01a8088800b00140d685ea800b001c0238101008a025c4678807000a00e4006cc4900c2311a003c101008a025c4678807000a010461a4005807e005403b400180b201a401e800b001a232448088cf10ea00e40008023005e040402b804b0042))) (q (ReplayFast.packedGroup 2 0x1ff4401941910e200dc0218dc100ca36aa003c00b004a0014004807500060004004800707a600fc03e803710d63e1403d802b0026000c000807d007e003400383d3006e3e1403d802b10d60024017802d0032005c62b401987a6029400b8c50802732040528c8e8013000c000800707a600fc03e805f0012) (q (ReplayFast.packedGroup 1 0x3c09b844f07a60014033807900c6006c3fe8801283251346e094590f5a15b2002c0030056001400080072d9a113c1e980db007e0054b1080770022) (ReplayFast.packedGroup 0 0x70002000c06d96cd007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38743 : (runProg 6 (evenMask 217) (s38743,get4 s38743 0) p38743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1954 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3394,(R Z7086 u94 94),(R u1 Z3 1)⟩,⟨Z960,(R (R (R Z4438 u26 26) u90 90) u102 102),Z7647,Z960⟩,⟨Z1626,Z5043,Z1626,Z1626⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5706 u124 124) u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z164,Z3644,(R (R Z7332 u16 16) u80 80),Z164⟩,⟨Z1076,(R Z4700 u124 124),(R Z7772 u94 94),Z1076⟩,⟨Z1866,(R Z5295 u124 124),Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z5807,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z3829,Z7407,Z353⟩,⟨(R Z1225 u23 23),Z4843,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2054,(R Z5414 u127 127),Z2054,Z2054⟩,⟨(R Z2810 u23 23),Z6354,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z599,Z4108,Z7507,Z599⟩,⟨Z1418,(R (R Z4953 u26 26) u90 90),Z1418,Z1418⟩,⟨(R u107 Z2232 107),(R (R Z5611 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,(R Z6797 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,Z7165,(R u65 Z28 65)⟩,⟨Z994,(R (R (R Z4468 u26 26) u90 90) u127 127),Z7664,Z994⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5205 u124 124),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z5729 u102 102) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z187,Z3688,(R (R Z7349 u16 16) u80 80),Z187⟩,⟨(R u70 Z1124 70),(R Z4748 u124 124),(R Z7792 u94 94),(R u70 Z1124 70)⟩,⟨Z1886,(R (R Z5346 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2661,(R Z5854 u124 124),Z2661,Z2661⟩⟩,⟨⟨(R u70 Z392 70),Z3868,Z7428,(R u70 Z392 70)⟩,⟨Z1244,(R Z4865 u124 124),Z1244,Z1244⟩,⟨Z2072,(R Z5451 u124 124),Z2072,Z2072⟩,⟨Z2850,(R Z6570 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4216,(R Z7537 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z4984 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2248 43),(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3076,Z6825,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R (R Z7297 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1014,(R Z4542 u124 124),(R Z7684 u64 64),Z1014⟩,⟨Z1771,(R (R Z5241 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R Z5753 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 Z276 70),Z3756,(R (R (R Z7367 u16 16) u80 80) u94 94),(R u70 Z276 70)⟩,⟨(R u87 Z1183 87),Z4789,Z7833,(R u87 Z1183 87)⟩,⟨Z1954,(R Z5372 u127 127),Z1954,Z1954⟩,⟨(R u113 Z2708 113),(R (R Z6244 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3992,(R Z7456 u94 94),(R u78 Z492 78)⟩,⟨(R Z1304 u90 90),Z4885,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5487 u102 102) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2874,(R (R Z6732 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z750,(R (R Z4318 u26 26) u90 90),Z7574,Z750⟩,⟨(R Z1513 u94 94),Z5003,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2303 45),(R (R (R (R Z5651 u26 26) u90 90) u124 124) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z6855 u64 64) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3598,(R (R Z7315 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1032,(R Z4620 u127 127),Z7742,Z1032⟩,⟨(R u107 Z1830 107),Z5262,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R Z5785 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3803,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u87 Z329 87)⟩,⟨(R u87 Z1199 87),(R Z4810 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2023,(R Z5390 u102 102),Z2023,Z2023⟩,⟨(R Z2760 u62 62),(R (R Z6280 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4048 u127 127),(R Z7478 u64 64),(R u107 Z554 107)⟩,⟨Z1392,(R Z4929 u102 102),Z1392,Z1392⟩,⟨(R Z2206 u110 110),(R (R Z5593 u26 26) u90 90),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2893,(R (R Z6777 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z904 u26 26),(R Z4358 u124 124),(R Z7611 u64 64),(R Z904 u26 26)⟩,⟨Z1584,Z5022,Z1584,Z1584⟩,⟨(R u109 Z2327 109),(R Z5682 u102 102),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3322,(R (R Z7053 u16 16) u80 80),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R Z7106 u64 64),(R u1 Z9 1)⟩,⟨(R u87 Z969 87),(R (R Z4446 u26 26) u90 90),(R Z7651 u64 64),(R u87 Z969 87)⟩,⟨(R Z1647 u64 64),(R Z5048 u124 124),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R (R Z2484 u80 80) u110 110),Z5712,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z172,Z3654,(R (R Z7336 u16 16) u80 80),Z172⟩,⟨Z1093,(R Z4720 u127 127),(R Z7776 u94 94),Z1093⟩,⟨Z1873,(R Z5306 u127 127),Z1873,Z1873⟩,⟨Z2628,(R Z5818 u102 102),Z2628,Z2628⟩⟩,⟨⟨Z372,Z3843,Z7413,Z372⟩,⟨(R u87 Z1230 87),(R Z4848 u127 127),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2058,(R (R Z5433 u26 26) u90 90),Z2058,Z2058⟩,⟨Z2819,Z6434,Z2819,Z2819⟩⟩,⟨⟨(R Z612 u80 80),(R Z4118 u127 127),(R Z7522 u94 94),(R Z612 u80 80)⟩,⟨Z1422,(R Z4958 u102 102),Z1422,Z1422⟩,⟨(R u107 Z2236 107),(R (R (R Z5616 u26 26) u90 90) u127 127),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),Z6803,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R (R (R Z7179 u16 16) u80 80) u94 94),(R u65 Z32 65)⟩,⟨Z998,(R Z4484 u102 102),(R Z7672 u64 64),Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5213,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5735 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z192,Z3710,(R (R Z7354 u16 16) u80 80),Z192⟩,⟨(R u70 Z1133 70),(R (R Z4771 u26 26) u90 90),Z7803,(R u70 Z1133 70)⟩,⟨Z1890,(R (R (R Z5351 u26 26) u90 90) u127 127),Z1890,Z1890⟩,⟨Z2670,(R (R Z5966 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z414 1),Z3882,Z7432,(R u1 Z414 1)⟩,⟨Z1253,Z4870,Z1253,Z1253⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨Z2859,(R Z6586 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u109 Z657 109),Z4236,Z7542,(R u109 Z657 109)⟩,⟨Z1466,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1466,Z1466⟩,⟨(R u43 Z2252 43),(R (R Z5634 u26 26) u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3117 45),Z6834,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R (R Z7301 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1020,Z4576,(R Z7701 u94 94),Z1020⟩,⟨(R Z1780 u102 102),(R (R (R Z5246 u26 26) u90 90) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2529 49),(R Z5761 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3761,(R (R Z7371 u16 16) u80 80),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1187 87),Z4793,Z7837,(R u87 Z1187 87)⟩,⟨(R Z1965 u6 6),Z5376,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2718 113),(R (R Z6252 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4000 u26 26) u90 90),Z7461,(R u78 Z503 78)⟩,⟨Z1362,Z4894,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5496 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2879,(R (R Z6764 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z773 u80 80),Z4327,(R Z7588 u94 94),(R Z773 u80 80)⟩,⟨(R Z1517 u94 94),Z5007,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2309 45),Z5658,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3232 u64 64),Z6859,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7320 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1037,(R Z4636 u102 102),Z7754,Z1037⟩,⟨Z1843,(R Z5267 u127 127),Z1843,Z1843⟩,⟨(R u49 Z2576 49),(R Z5791 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z333,Z3813,(R (R (R Z7391 u16 16) u64 64) u80 80),Z333⟩,⟨Z1213,(R (R Z4828 u26 26) u90 90),Z1213,Z1213⟩,⟨Z2032,(R (R Z5394 u102 102) u124 124),Z2032,Z2032⟩,⟨(R u126 Z2771 126),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z559,Z4064,(R Z7482 u64 64),Z559⟩,⟨Z1397,(R Z4936 u127 127),Z1397,Z1397⟩,⟨(R u43 Z2216 43),(R (R Z5598 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),Z6781,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4422 u26 26) u90 90),Z7618,(R Z908 u26 26)⟩,⟨Z1599,(R Z5026 u124 124),Z1599,Z1599⟩,⟨(R u45 Z2334 45),Z5688,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,(R (R Z7058 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,Z7131,(R u65 Z20 65)⟩,⟨(R u87 Z980 87),(R (R Z4452 u26 26) u90 90),(R Z7655 u94 94),(R u87 Z980 87)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5055 u124 124) u127 127),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R Z5717 u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z176,Z3674,(R (R Z7340 u16 16) u80 80),Z176⟩,⟨Z1099,Z4735,(R Z7782 u94 94),Z1099⟩,⟨Z1878,(R (R Z5314 u26 26) u90 90),Z1878,Z1878⟩,⟨Z2640,(R (R Z5832 u102 102) u124 124),Z2640,Z2640⟩⟩,⟨⟨(R Z378 u16 16),Z3858,Z7417,(R Z378 u16 16)⟩,⟨(R u87 Z1234 87),Z4853,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2062,(R (R Z5437 u26 26) u90 90),Z2062,Z2062⟩,⟨(R u87 Z2832 87),Z6464,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z616 u80 80),Z4196,Z7527,(R Z616 u80 80)⟩,⟨Z1432,Z4962,Z1432,Z1432⟩,⟨(R u107 Z2240 107),(R (R Z5620 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),Z6811,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R Z7257 u94 94),(R u1 Z38 1)⟩,⟨Z1002,Z4500,Z7676,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5219 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5740 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3718,(R (R Z7358 u16 16) u80 80),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1175 87),Z4775,Z7810,(R u87 Z1175 87)⟩,⟨(R u45 Z1904 45),(R Z5362 u127 127),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2677,(R Z5994 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z446 65),Z3886,Z7445,(R u65 Z446 65)⟩,⟨(R Z1278 u26 26),(R Z4875 u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2093,(R Z5463 u127 127),Z2093,Z2093⟩,⟨(R Z2866 u64 64),Z6614,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4252 u127 127),Z7558,(R u109 Z664 109)⟩,⟨Z1471,(R Z4994 u102 102),Z1471,Z1471⟩,⟨(R u107 Z2273 107),(R (R Z5639 u26 26) u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6844,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z1024,Z4596,(R Z7726 u64 64),Z1024⟩,⟨(R u43 Z1801 43),Z5251,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),(R (R Z5767 u102 102) u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z302,Z3765,(R (R (R Z7376 u16 16) u64 64) u80 80),Z302⟩,⟨(R u87 Z1191 87),(R Z4798 u127 127),Z7843,(R u87 Z1191 87)⟩,⟨Z1996,(R Z5381 u127 127),Z1996,Z1996⟩,⟨Z2731,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z522 43),Z4016,Z7466,(R u43 Z522 43)⟩,⟨Z1383,(R (R Z4902 u124 124) u127 127),Z1383,Z1383⟩,⟨Z2177,(R Z5505 u127 127),Z2177,Z2177⟩,⟨Z2883,(R (R Z6768 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4338 u102 102),(R Z7598 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5012,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u109 Z2319 109),Z5665,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,Z6864,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z139,Z3617,(R (R Z7324 u16 16) u80 80),Z139⟩,⟨Z1041,Z4656,Z7759,Z1041⟩,⟨Z1853,Z5273,Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z5797,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3818,(R (R (R Z7397 u16 16) u64 64) u80 80),(R u87 Z340 87)⟩,⟨Z1217,(R (R Z4832 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2046,(R Z5400 u124 124),Z2046,Z2046⟩,⟨(R Z2783 u102 102),Z6302,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z586 u16 16),Z4076,Z7489,(R Z586 u16 16)⟩,⟨Z1404,Z4943,Z1404,Z1404⟩,⟨(R u43 Z2223 43),(R (R Z5602 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,Z6786,Z2946,Z2946⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4427 u26 26) u90 90),Z7625,(R Z931 u90 90)⟩,⟨Z1604,(R Z5032 u102 102),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5694,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3339,(R (R Z7063 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3437,(R Z7141 u94 94),(R u65 Z24 65)⟩,⟨Z990,(R (R (R Z4458 u26 26) u90 90) u124 124),(R (R Z7659 u64 64) u94 94),Z990⟩,⟨Z1669,(R Z5200 u102 102),Z1669,Z1669⟩,⟨(R u49 Z2505 49),(R Z5722 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z183,Z3682,(R (R (R Z7344 u16 16) u80 80) u94 94),Z183⟩,⟨Z1106,Z4741,(R Z7787 u94 94),Z1106⟩,⟨Z1882,(R (R Z5342 u26 26) u90 90),Z1882,Z1882⟩,⟨Z2648,(R Z5840 u124 124),Z2648,Z2648⟩⟩,⟨⟨(R u70 Z383 70),Z3862,(R Z7422 u64 64),(R u70 Z383 70)⟩,⟨Z1238,Z4859,Z1238,Z1238⟩,⟨Z2066,(R (R (R Z5442 u26 26) u90 90) u127 127),Z2066,Z2066⟩,⟨Z2843,Z6474,Z2843,Z2843⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4204 u26 26) u90 90),(R Z7533 u94 94),(R u45 Z633 45)⟩,⟨Z1447,(R (R Z4980 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2244 43),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3067,(R Z6817 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R (R Z7293 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1006,Z4516,Z7680,Z1006⟩,⟨Z1748,(R (R Z5237 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u113 Z2521 113),(R Z5746 u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R (R (R Z7363 u16 16) u80 80) u94 94),(R u65 Z232 65)⟩,⟨(R u87 Z1179 87),(R Z4781 u124 124),(R Z7822 u64 64),(R u87 Z1179 87)⟩,⟨(R u109 Z1936 109),Z5367,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z463,Z3988,(R Z7452 u64 64),Z463⟩,⟨Z1296,(R (R Z4880 u102 102) u124 124),Z1296,Z1296⟩,⟨(R Z2097 u102 102),(R Z5481 u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2870,Z6678,Z2870,Z2870⟩⟩,⟨⟨(R Z746 u16 16),Z4292,Z7570,(R Z746 u16 16)⟩,⟨Z1483,Z4998,Z1483,Z1483⟩,⟨(R u45 Z2298 45),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3185 126),(R Z6851 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R (R (R Z7311 u16 16) u80 80) u94 94),(R u1 Z101 1)⟩,⟨Z1028,Z4608,(R Z7738 u94 94),Z1028⟩,⟨(R u107 Z1818 107),Z5258,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z5774,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z318,Z3774,(R (R Z7383 u16 16) u80 80),Z318⟩,⟨(R u87 Z1195 87),(R Z4805 u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2018,Z5385,Z2018,Z2018⟩,⟨Z2750,(R (R Z6272 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u107 Z545 107),(R Z4037 u124 124),Z7470,(R u107 Z545 107)⟩,⟨Z1388,Z4925,Z1388,Z1388⟩,⟨Z2201,(R (R Z5589 u26 26) u90 90),Z2201,Z2201⟩,⟨Z2889,(R (R Z6772 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4350,(R Z7603 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1576,Z5017,Z1576,Z1576⟩,⟨(R u109 Z2323 109),Z5675,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3310,(R Z6873 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z158,Z3633,(R (R Z7328 u16 16) u80 80),Z158⟩,⟨Z1067,(R Z4684 u124 124),(R Z7765 u64 64),Z1067⟩,⟨Z1861,(R Z5287 u102 102),Z1861,Z1861⟩,⟨(R u113 Z2604 113),Z5802,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,Z3825,(R Z7402 u94 94),Z344⟩,⟨Z1221,(R (R (R Z4837 u26 26) u90 90) u127 127),Z1221,Z1221⟩,⟨Z2050,Z5408,Z2050,Z2050⟩,⟨Z2795,Z6318,Z2795,Z2795⟩⟩,⟨⟨(R Z590 u16 16),(R Z4092 u102 102),(R Z7500 u64 64),(R Z590 u16 16)⟩,⟨Z1410,Z4947,Z1410,Z1410⟩,⟨(R u107 Z2227 107),(R (R (R Z5607 u26 26) u90 90) u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6792 u64 64),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z936,(R (R Z4433 u26 26) u90 90),(R Z7631 u64 64),Z936⟩,⟨(R u87 Z1612 87),Z5038,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2435,(R Z5699 u124 124),Z2435,Z2435⟩,⟨Z3359,Z7069,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,Z7089,(R u1 Z4 1)⟩,⟨(R Z962 u23 23),(R (R (R Z4440 u26 26) u90 90) u102 102),Z7648,(R Z962 u23 23)⟩,⟨Z1627,(R Z5044 u124 124),Z1627,Z1627⟩,⟨(R (R Z2460 u16 16) u64 64),Z5708,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z165,Z3649,(R (R Z7333 u16 16) u80 80),Z165⟩,⟨Z1077,(R Z4706 u127 127),(R Z7773 u94 94),Z1077⟩,⟨Z1867,(R Z5300 u124 124),Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R Z5810 u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z359,Z3830,Z7408,Z359⟩,⟨(R Z1226 u23 23),Z4844,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2055,(R (R Z5416 u124 124) u127 127),Z2055,Z2055⟩,⟨(R Z2811 u23 23),Z6404,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z605,(R Z4110 u124 124),Z7508,Z605⟩,⟨Z1419,Z4954,Z1419,Z1419⟩,⟨(R u107 Z2233 107),(R (R Z5612 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3002 43),Z6798,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,(R (R Z7174 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z995,Z4470,Z7665,Z995⟩,⟨(R Z1676 u80 80),(R (R Z5209 u26 26) u90 90),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2510 113),(R (R Z5731 u102 102) u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z188,Z3691,(R (R Z7350 u16 16) u80 80),Z188⟩,⟨Z1125,(R Z4750 u127 127),(R (R Z7793 u64 64) u94 94),Z1125⟩,⟨Z1887,(R (R Z5347 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2664,(R Z5859 u127 127),Z2664,Z2664⟩⟩,⟨⟨(R u70 Z395 70),Z3875,Z7429,(R u70 Z395 70)⟩,⟨Z1245,(R Z4867 u127 127),Z1245,Z1245⟩,⟨Z2080,(R Z5453 u127 127),Z2080,Z2080⟩,⟨Z2852,(R Z6574 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4220,(R (R Z7538 u64 64) u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z4985 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2249 43),(R (R (R (R Z5631 u26 26) u90 90) u102 102) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3077 u64 64),(R Z6828 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3519,(R (R (R Z7298 u16 16) u80 80) u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1016,(R Z4550 u127 127),(R Z7686 u64 64),Z1016⟩,⟨Z1772,(R (R Z5242 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z5755,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3758,(R (R (R Z7368 u16 16) u80 80) u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1184 87),Z4790,Z7834,(R u87 Z1184 87)⟩,⟨Z1955,Z5373,Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R (R Z6246 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z3997 u26 26) u90 90),(R Z7457 u94 94),(R u78 Z496 78)⟩,⟨(R Z1305 u90 90),(R Z4886 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5491 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2876,Z6738,Z2876,Z2876⟩⟩,⟨⟨Z764,(R (R Z4320 u26 26) u90 90),Z7576,Z764⟩,⟨(R Z1514 u94 94),(R Z5004 u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2306 45),Z5653,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z6856,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3599,(R (R Z7316 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1033,(R Z4624 u102 102),Z7744,Z1033⟩,⟨Z1833,Z5263,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R Z5787 u124 124) u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z330,Z3806,(R (R Z7388 u16 16) u80 80),Z330⟩,⟨(R u87 Z1200 87),(R Z4812 u127 127),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2025,(R Z5391 u102 102),Z2025,Z2025⟩,⟨(R u126 Z2762 126),(R (R Z6284 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4056,Z7479,(R u107 Z556 107)⟩,⟨Z1393,Z4931,Z1393,Z1393⟩,⟨(R u43 Z2212 43),(R (R Z5594 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2895 49),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4360 u124 124),Z7612,(R Z905 u26 26)⟩,⟨Z1585,Z5023,Z1585,Z1585⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z5684 u102 102) u124 124),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3323,(R (R Z7055 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z7108,(R u1 Z12 1)⟩,⟨Z970,(R (R Z4448 u26 26) u90 90),(R Z7652 u94 94),Z970⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5050 u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2485 u80 80) u110 110),Z5713,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z173,Z3656,(R (R Z7337 u16 16) u80 80),Z173⟩,⟨Z1095,(R (R Z4726 u124 124) u127 127),(R Z7777 u94 94),Z1095⟩,⟨Z1874,(R Z5307 u124 124),Z1874,Z1874⟩,⟨Z2633,(R Z5819 u102 102),Z2633,Z2633⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3847,(R Z7414 u94 94),(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1231 87),Z4849,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2059,(R (R Z5434 u26 26) u90 90),Z2059,Z2059⟩,⟨(R u87 Z2820 87),(R Z6458 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4119 u127 127),Z7523,(R Z613 u80 80)⟩,⟨Z1423,Z4959,Z1423,Z1423⟩,⟨(R u107 Z2237 107),(R (R (R Z5617 u26 26) u90 90) u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3011 43),Z6806,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R (R Z7184 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z999,Z4492,Z7673,Z999⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5214 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2514 113),(R Z5737 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z193,Z3712,(R (R Z7355 u16 16) u80 80),Z193⟩,⟨(R u70 Z1137 70),Z4772,(R Z7807 u64 64),(R u70 Z1137 70)⟩,⟨(R u45 Z1892 45),Z5352,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2673,(R (R Z5968 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R Z7433 u64 64),(R u65 Z434 65)⟩,⟨Z1254,Z4871,Z1254,Z1254⟩,⟨Z2084,Z5459,Z2084,Z2084⟩,⟨(R Z2861 u64 64),(R (R Z6598 u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4240,Z7543,(R u109 Z659 109)⟩,⟨Z1467,(R (R (R Z4990 u26 26) u90 90) u127 127),Z1467,Z1467⟩,⟨(R u107 Z2269 107),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3119 45),(R Z6839 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R (R Z7302 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1021,(R Z4578 u124 124),Z7708,Z1021⟩,⟨(R Z1782 u102 102),Z5247,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2530 49),(R Z5762 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3762,(R (R Z7372 u16 16) u80 80),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1188 87),Z4794,Z7838,(R u87 Z1188 87)⟩,⟨(R Z1966 u6 6),Z5377,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2719 113),(R (R Z6254 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4004,Z7463,(R Z509 u90 90)⟩,⟨Z1365,(R Z4895 u124 124),Z1365,Z1365⟩,⟨Z2155,(R Z5498 u127 127),Z2155,Z2155⟩,⟨Z2880,(R (R Z6765 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z774 u80 80),Z4328,Z7589,(R Z774 u80 80)⟩,⟨Z1518,Z5008,Z1518,Z1518⟩,⟨(R u45 Z2310 45),Z5659,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3234 u64 64),Z6860,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R (R Z7321 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1038,(R (R Z4638 u102 102) u124 124),Z7755,Z1038⟩,⟨Z1847,Z5270,Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R Z5792 u102 102),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3814,(R (R Z7392 u16 16) u80 80),(R u87 Z334 87)⟩,⟨Z1214,(R (R Z4829 u26 26) u90 90),Z1214,Z1214⟩,⟨Z2035,(R (R Z5396 u102 102) u127 127),Z2035,Z2035⟩,⟨Z2773,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z565,(R (R Z4070 u26 26) u90 90),Z7483,Z565⟩,⟨Z1400,(R (R Z4939 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u43 Z2218 43),(R (R Z5599 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2934 113),Z6783,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z921,(R (R Z4424 u26 26) u90 90),Z7619,Z921⟩,⟨(R u87 Z1600 87),(R Z5028 u127 127),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5690 u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3328,(R (R (R Z7059 u16 16) u80 80) u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,Z7133,(R u65 Z21 65)⟩,⟨(R u87 Z981 87),(R (R Z4454 u26 26) u90 90),(R Z7656 u94 94),(R u87 Z981 87)⟩,⟨Z1656,(R (R Z5195 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u49 Z2495 49),Z5719,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z177,Z3675,(R (R Z7341 u16 16) u80 80),Z177⟩,⟨Z1100,(R (R Z4738 u26 26) u90 90),(R Z7783 u94 94),Z1100⟩,⟨Z1879,Z5317,Z1879,Z1879⟩,⟨Z2645,(R (R Z5834 u102 102) u127 127),Z2645,Z2645⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3859,Z7418,(R (R Z379 u6 6) u16 16)⟩,⟨(R u87 Z1235 87),Z4854,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2063,(R (R Z5438 u26 26) u90 90),Z2063,Z2063⟩,⟨(R Z2834 u127 127),Z6466,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4201 u26 26) u90 90),(R Z7530 u64 64),(R Z617 u80 80)⟩,⟨Z1433,(R Z4963 u124 124),Z1433,Z1433⟩,⟨(R u107 Z2241 107),(R (R Z5621 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3045 107),Z6812,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R Z7260 u94 94),(R u1 Z39 1)⟩,⟨Z1003,(R Z4504 u124 124),(R Z7677 u64 64),Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5221 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R Z5742 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3719,(R (R Z7359 u16 16) u80 80),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1176 87),(R Z4776 u102 102),Z7812,(R u87 Z1176 87)⟩,⟨(R u45 Z1905 45),Z5363,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2678 u124 124),(R Z6026 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3970 u127 127),Z7447,(R u65 Z449 65)⟩,⟨(R Z1279 u26 26),(R Z4876 u102 102),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2094,(R Z5473 u102 102),Z2094,Z2094⟩,⟨Z2867,Z6618,Z2867,Z2867⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4264 u26 26) u90 90),(R Z7560 u64 64),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1472,Z4995,Z1472,Z1472⟩,⟨(R u107 Z2275 107),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z6848 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R (R Z7307 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1025,Z4601,(R Z7733 u94 94),Z1025⟩,⟨(R u43 Z1802 43),Z5253,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),Z5768,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z305,Z3767,(R (R Z7377 u16 16) u80 80),Z305⟩,⟨(R u87 Z1192 87),(R (R Z4800 u26 26) u90 90),(R Z7847 u64 64),(R u87 Z1192 87)⟩,⟨Z2006,(R Z5382 u102 102),Z2006,Z2006⟩,⟨Z2734,(R (R Z6262 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z525 43),(R Z4020 u102 102),(R Z7467 u64 64),(R u43 Z525 43)⟩,⟨Z1384,Z4921,Z1384,Z1384⟩,⟨Z2178,(R (R Z5507 u124 124) u127 127),Z2178,Z2178⟩,⟨Z2884,(R (R Z6769 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4340 u102 102),(R Z7599 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,(R Z5013 u102 102),Z1572,Z1572⟩,⟨(R u109 Z2320 109),(R Z5669 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 Z3304 126),Z6865,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z141,Z3618,(R (R Z7325 u16 16) u80 80),Z141⟩,⟨(R Z1063 u23 23),Z4658,(R Z7762 u64 64),(R Z1063 u23 23)⟩,⟨Z1856,(R Z5276 u127 127),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z5798,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z341,Z3820,Z7398,Z341⟩,⟨Z1218,(R (R Z4833 u26 26) u90 90),Z1218,Z1218⟩,⟨Z2047,Z5403,Z2047,Z2047⟩,⟨Z2787,Z6304,Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),Z4082,(R Z7492 u94 94),(R Z587 u16 16)⟩,⟨Z1407,(R Z4944 u102 102),Z1407,Z1407⟩,⟨(R u43 Z2224 43),(R (R Z5603 u26 26) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,Z6788,Z2949,Z2949⟩⟩,⟨⟨Z932,(R (R Z4428 u26 26) u90 90),(R Z7626 u64 64),Z932⟩,⟨(R u87 Z1606 87),(R (R Z5033 u102 102) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5695 u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3351,(R (R Z7064 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R Z7142 u94 94),(R u65 Z25 65)⟩,⟨Z991,(R (R (R Z4459 u26 26) u90 90) u124 124),Z7661,Z991⟩,⟨(R (R Z1672 u80 80) u94 94),Z5201,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2506 113),(R Z5725 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z184,Z3683,(R (R Z7345 u16 16) u80 80),Z184⟩,⟨Z1108,Z4742,(R Z7789 u94 94),Z1108⟩,⟨Z1883,(R (R Z5343 u26 26) u90 90),Z1883,Z1883⟩,⟨Z2650,(R Z5842 u127 127),Z2650,Z2650⟩⟩,⟨⟨Z386,Z3863,Z7424,Z386⟩,⟨Z1240,(R Z4860 u102 102),Z1240,Z1240⟩,⟨Z2067,Z5443,Z2067,Z2067⟩,⟨Z2844,Z6478,Z2844,Z2844⟩⟩,⟨⟨(R u45 Z634 45),Z4206,(R Z7534 u94 94),(R u45 Z634 45)⟩,⟨Z1456,(R (R Z4981 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u43 Z2245 43),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3073 u64 64),Z6819,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3505,(R (R Z7294 u16 16) u80 80),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1007,Z4532,(R Z7681 u64 64),Z1007⟩,⟨Z1749,(R (R Z5238 u26 26) u90 90),Z1749,Z1749⟩,⟨Z2522,(R Z5747 u124 124),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R (R (R Z7364 u16 16) u80 80) u94 94),(R u65 Z237 65)⟩,⟨(R u87 Z1180 87),(R Z4783 u127 127),Z7823,(R u87 Z1180 87)⟩,⟨(R Z1939 u102 102),Z5368,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2688 49),(R (R Z6238 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3989,(R Z7453 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1299,(R (R Z4882 u102 102) u127 127),Z1299,Z1299⟩,⟨(R Z2098 u102 102),(R Z5483 u102 102),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2871,Z6681,Z2871,Z2871⟩⟩,⟨⟨(R Z747 u16 16),Z4296,Z7571,(R Z747 u16 16)⟩,⟨Z1492,(R Z4999 u124 124),Z1492,Z1492⟩,⟨(R u45 Z2299 45),(R (R (R Z5646 u26 26) u90 90) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3186 126),(R Z6852 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,(R (R Z7312 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1029,(R Z4609 u124 124),(R Z7739 u94 94),Z1029⟩,⟨(R u107 Z1819 107),Z5259,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R Z5778 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3794,(R (R Z7384 u16 16) u80 80),(R Z321 u23 23)⟩,⟨(R u87 Z1196 87),Z4806,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2020,Z5386,Z2020,Z2020⟩,⟨(R Z2756 u62 62),(R (R Z6273 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4038 u124 124),(R Z7473 u64 64),(R u107 Z547 107)⟩,⟨Z1389,Z4926,Z1389,Z1389⟩,⟨(R Z2202 u110 110),(R (R (R Z5590 u26 26) u90 90) u102 102),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2890,(R (R Z6773 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4352,(R (R Z7604 u64 64) u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1578,(R Z5018 u124 124),Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z5676,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6874,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z159,Z3635,(R (R Z7329 u16 16) u80 80),Z159⟩,⟨(R u87 Z1070 87),(R Z4692 u127 127),(R Z7767 u64 64),(R u87 Z1070 87)⟩,⟨Z1862,(R Z5288 u102 102),Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z5803,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3826,Z7403,(R u87 Z345 87)⟩,⟨(R Z1222 u23 23),Z4838,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2051,(R Z5409 u124 124),Z2051,Z2051⟩,⟨Z2801,Z6326,Z2801,Z2801⟩⟩,⟨⟨(R Z591 u16 16),Z4094,Z7502,(R Z591 u16 16)⟩,⟨Z1411,Z4948,Z1411,Z1411⟩,⟨(R u107 Z2228 107),(R (R Z5608 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z2978 126),Z6793,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4434 u26 26) u90 90),(R Z7643 u94 94),(R Z957 u23 23)⟩,⟨(R u87 Z1615 87),(R Z5039 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2456 u64 64),(R Z5701 u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3388,(R Z7073 u94 94),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,(R Z7098 u94 94),(R u1 Z5 1)⟩,⟨(R u87 Z967 87),(R (R Z4442 u26 26) u90 90),Z7649,(R u87 Z967 87)⟩,⟨Z1630,(R Z5046 u127 127),Z1630,Z1630⟩,⟨(R Z2482 u110 110),(R Z5709 u102 102),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z166,Z3652,(R (R (R Z7334 u16 16) u80 80) u94 94),Z166⟩,⟨(R u87 Z1082 87),(R Z4708 u127 127),(R Z7774 u94 94),(R u87 Z1082 87)⟩,⟨Z1869,Z5303,Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R Z5813 u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z3831,(R Z7410 u64 64),Z360⟩,⟨(R u87 Z1228 87),Z4845,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2056,(R (R Z5431 u26 26) u90 90),Z2056,Z2056⟩,⟨(R Z2813 u23 23),(R Z6416 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z607,(R Z4112 u124 124),(R Z7511 u64 64),Z607⟩,⟨Z1420,Z4955,Z1420,Z1420⟩,⟨(R u107 Z2234 107),(R (R Z5613 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3005 43),Z6801,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R (R Z7175 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z996,Z4472,(R Z7666 u64 64),Z996⟩,⟨(R (R Z1677 u80 80) u94 94),Z5210,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2511 113),Z5732,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3707,(R (R (R Z7352 u16 16) u64 64) u80 80),Z189⟩,⟨(R u70 Z1127 70),Z4768,Z7797,(R u70 Z1127 70)⟩,⟨Z1888,(R (R Z5348 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2666,(R Z5865 u127 127),Z2666,Z2666⟩⟩,⟨⟨(R Z404 u80 80),Z3880,Z7430,(R Z404 u80 80)⟩,⟨Z1246,(R Z4868 u102 102),Z1246,Z1246⟩,⟨Z2081,Z5455,Z2081,Z2081⟩,⟨Z2853,(R Z6580 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4224 u102 102),Z7539,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1464 u124 124),(R (R Z4986 u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2250 43),(R (R Z5632 u26 26) u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3078 u64 64),(R Z6830 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3521,(R (R Z7299 u16 16) u80 80),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1017,(R Z4552 u127 127),Z7695,Z1017⟩,⟨(R Z1778 u102 102),(R (R Z5243 u26 26) u90 90),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2527 49),Z5757,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3759,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1185 87),(R Z4791 u102 102),Z7835,(R u87 Z1185 87)⟩,⟨Z1960,(R Z5374 u102 102),Z1960,Z1960⟩,⟨(R u113 Z2713 113),(R (R Z6248 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z3998 u26 26) u90 90),(R Z7458 u94 94),(R u78 Z498 78)⟩,⟨Z1306,Z4890,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5493 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2877,(R Z6739 u94 94),Z2877,Z2877⟩⟩,⟨⟨Z767,Z4325,(R Z7577 u64 64),Z767⟩,⟨(R Z1515 u94 94),Z5005,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2307 45),Z5654,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z6857,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3601,(R (R Z7317 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1035,(R Z4628 u102 102),Z7749,Z1035⟩,⟨Z1837,Z5264,Z1837,Z1837⟩,⟨Z2574,(R Z5789 u102 102),Z2574,Z2574⟩⟩,⟨⟨Z331,Z3810,(R (R Z7389 u16 16) u80 80),Z331⟩,⟨Z1201,(R (R Z4826 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2026,(R Z5392 u102 102),Z2026,Z2026⟩,⟨Z2764,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z557 107),Z4058,Z7480,(R u107 Z557 107)⟩,⟨Z1394,Z4932,Z1394,Z1394⟩,⟨(R u43 Z2213 43),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),Z6779,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z906,(R Z4366 u127 127),Z7613,Z906⟩,⟨Z1588,Z5024,Z1588,Z1588⟩,⟨(R u45 Z2330 45),(R (R Z5686 u102 102) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,(R (R Z7056 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R Z7109 u94 94),(R u1 Z18 1)⟩,⟨Z971,(R (R Z4450 u26 26) u90 90),(R Z7653 u94 94),Z971⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5051 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z5714 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z174,Z3671,(R (R Z7338 u16 16) u80 80),Z174⟩,⟨Z1096,(R (R Z4728 u124 124) u127 127),(R Z7778 u94 94),Z1096⟩,⟨Z1875,(R Z5309 u127 127),Z1875,Z1875⟩,⟨Z2637,(R Z5828 u102 102),Z2637,Z2637⟩⟩,⟨⟨(R Z376 u6 6),Z3848,Z7415,(R Z376 u6 6)⟩,⟨(R u87 Z1232 87),Z4850,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2060,(R (R (R Z5435 u26 26) u90 90) u102 102),Z2060,Z2060⟩,⟨(R u87 Z2823 87),(R Z6460 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4120 u127 127),Z7525,(R Z614 u80 80)⟩,⟨Z1430,Z4960,Z1430,Z1430⟩,⟨(R u107 Z2238 107),(R (R Z5618 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3016 43),(R Z6809 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R (R (R Z7187 u16 16) u64 64) u80 80),Z35⟩,⟨Z1000,Z4496,Z7674,Z1000⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5215,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),Z5738,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3715,(R (R Z7356 u16 16) u80 80),Z194⟩,⟨(R u70 Z1140 70),Z4773,Z7808,(R u70 Z1140 70)⟩,⟨(R u45 Z1898 45),Z5354,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2675 u124 124),Z5982,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,Z7436,(R u65 Z440 65)⟩,⟨Z1267,Z4872,Z1267,Z1267⟩,⟨Z2085,Z5460,Z2085,Z2085⟩,⟨(R Z2864 u64 64),Z6606,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4242 u124 124),Z7544,(R u109 Z660 109)⟩,⟨Z1468,Z4991,Z1468,Z1468⟩,⟨(R u107 Z2270 107),(R (R (R Z5637 u26 26) u90 90) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3121 45),Z6840,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R (R Z7303 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1022,(R Z4588 u127 127),(R Z7722 u64 64),Z1022⟩,⟨Z1784,Z5248,Z1784,Z1784⟩,⟨(R u49 Z2531 49),(R Z5763 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3763,(R (R Z7373 u16 16) u80 80),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1189 87),Z4795,Z7840,(R u87 Z1189 87)⟩,⟨(R Z1967 u6 6),Z5378,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2720 113),(R (R Z6256 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z4008,Z7464,Z512⟩,⟨Z1381,(R Z4897 u127 127),Z1381,Z1381⟩,⟨Z2175,(R Z5502 u127 127),Z2175,Z2175⟩,⟨Z2881,(R (R Z6766 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z775 u80 80),Z4334,(R Z7596 u64 64),(R Z775 u80 80)⟩,⟨Z1521,(R Z5009 u124 124),Z1521,Z1521⟩,⟨(R u45 Z2311 45),(R Z5660 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3235 u64 64),(R Z6862 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R (R Z7322 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1039,(R (R Z4640 u102 102) u124 124),Z7757,Z1039⟩,⟨Z1849,Z5271,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R (R Z5793 u102 102) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,Z3816,(R (R (R Z7394 u16 16) u64 64) u80 80),Z335⟩,⟨Z1215,(R (R (R Z4830 u26 26) u90 90) u102 102),Z1215,Z1215⟩,⟨Z2043,Z5397,Z2043,Z2043⟩,⟨(R u126 Z2775 126),Z6298,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z567,(R (R Z4072 u26 26) u90 90),Z7484,Z567⟩,⟨Z1401,Z4941,Z1401,Z1401⟩,⟨(R u43 Z2221 43),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),(R Z6784 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z922,(R (R Z4425 u26 26) u90 90),(R Z7622 u64 64),Z922⟩,⟨Z1601,(R Z5029 u102 102),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5692 u127 127),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3335,(R (R Z7060 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R Z7138 u94 94),(R u65 Z22 65)⟩,⟨Z986,(R (R Z4456 u26 26) u90 90),(R Z7657 u94 94),Z986⟩,⟨Z1658,Z5198,Z1658,Z1658⟩,⟨(R u49 Z2496 49),Z5720,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z178,Z3677,(R (R (R Z7342 u16 16) u64 64) u80 80),Z178⟩,⟨Z1102,Z4739,(R Z7784 u94 94),Z1102⟩,⟨Z1880,(R (R Z5340 u26 26) u90 90),Z1880,Z1880⟩,⟨Z2646,(R (R (R Z5836 u102 102) u124 124) u127 127),Z2646,Z2646⟩⟩,⟨⟨(R u70 Z380 70),Z3860,Z7419,(R u70 Z380 70)⟩,⟨(R u87 Z1236 87),(R Z4856 u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2064,(R (R Z5439 u26 26) u90 90),Z2064,Z2064⟩,⟨Z2840,Z6468,Z2840,Z2840⟩⟩,⟨⟨Z618,(R (R Z4202 u26 26) u90 90),(R Z7531 u94 94),Z618⟩,⟨Z1444,(R Z4965 u127 127),Z1444,Z1444⟩,⟨Z2242,(R (R (R Z5622 u26 26) u90 90) u124 124),Z2242,Z2242⟩,⟨(R (R Z3047 u124 124) u127 127),Z6813,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7267,(R u1 Z43 1)⟩,⟨Z1004,(R Z4510 u127 127),Z7678,Z1004⟩,⟨Z1731,(R (R Z5235 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z5743,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3721,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1177 87),Z4779,(R Z7814 u64 64),(R u87 Z1177 87)⟩,⟨(R u109 Z1930 109),Z5364,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2679 u124 124),(R (R Z6108 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z455,Z3976,Z7448,Z455⟩,⟨Z1292,(R Z4878 u102 102),Z1292,Z1292⟩,⟨Z2095,(R Z5478 u124 124),Z2095,Z2095⟩,⟨Z2868,(R Z6649 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4268,Z7568,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1473,Z4996,Z1473,Z1473⟩,⟨(R u107 Z2277 107),(R (R (R Z5642 u26 26) u90 90) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3150 109),(R Z6849 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,(R (R Z7308 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1026,Z4603,(R Z7735 u94 94),Z1026⟩,⟨Z1807,(R Z5255 u124 124),Z1807,Z1807⟩,⟨(R u113 Z2551 113),Z5769,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,Z3769,(R (R Z7379 u16 16) u80 80),Z309⟩,⟨(R u87 Z1193 87),Z4801,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2008,Z5383,Z2008,Z2008⟩,⟨Z2737,(R (R Z6264 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R u43 Z531 43),Z4032,Z7468,(R u43 Z531 43)⟩,⟨Z1385,Z4922,Z1385,Z1385⟩,⟨Z2195,(R (R Z5587 u26 26) u90 90),Z2195,Z2195⟩,⟨Z2886,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4342,(R Z7600 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1573,Z5014,Z1573,Z1573⟩,⟨(R u109 Z2321 109),(R Z5671 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u126 Z3305 126),(R Z6868 u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨Z146,Z3619,(R (R Z7326 u16 16) u80 80),Z146⟩,⟨(R Z1064 u23 23),Z4676,Z7763,(R Z1064 u23 23)⟩,⟨Z1858,Z5281,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z5799 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3821,Z7399,(R u87 Z342 87)⟩,⟨Z1219,(R (R Z4834 u26 26) u90 90),Z1219,Z1219⟩,⟨Z2048,Z5404,Z2048,Z2048⟩,⟨Z2789,(R Z6314 u94 94),Z2789,Z2789⟩⟩,⟨⟨(R Z588 u16 16),Z4084,Z7493,(R Z588 u16 16)⟩,⟨Z1408,Z4945,Z1408,Z1408⟩,⟨(R u43 Z2225 43),(R (R Z5604 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2960,Z6789,Z2960,Z2960⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4430 u26 26) u90 90),Z7628,(R Z933 u90 90)⟩,⟨(R u87 Z1609 87),(R (R Z5035 u102 102) u127 127),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5697 u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3352,(R (R Z7066 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,Z7147,(R u65 Z26 65)⟩,⟨Z992,(R (R (R Z4460 u26 26) u90 90) u124 124),Z7662,Z992⟩,⟨(R Z1673 u94 94),Z5203,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2507 113),(R Z5727 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3684,(R (R Z7347 u16 16) u80 80),Z185⟩,⟨Z1110,(R Z4743 u102 102),(R (R Z7790 u64 64) u94 94),Z1110⟩,⟨Z1884,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1884,Z1884⟩,⟨Z2651,Z5843,Z2651,Z2651⟩⟩,⟨⟨Z389,Z3864,(R Z7425 u94 94),Z389⟩,⟨Z1241,Z4863,Z1241,Z1241⟩,⟨Z2068,(R Z5446 u102 102),Z2068,Z2068⟩,⟨Z2846,Z6482,Z2846,Z2846⟩⟩,⟨⟨(R u45 Z637 45),Z4208,(R Z7535 u94 94),(R u45 Z637 45)⟩,⟨(R Z1460 u90 90),(R (R Z4982 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2246 43),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3074 u64 64),(R Z6820 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R (R Z7295 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1008,Z4534,Z7682,Z1008⟩,⟨Z1754,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z5749 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R (R (R Z7365 u16 16) u80 80) u94 94),(R u65 Z239 65)⟩,⟨(R u87 Z1181 87),(R (R Z4786 u26 26) u90 90),Z7825,(R u87 Z1181 87)⟩,⟨Z1944,Z5369,Z1944,Z1944⟩,⟨(R u49 Z2694 49),(R (R Z6240 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3990,(R Z7454 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1301 u90 90),Z4883,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2099 u102 102),(R Z5484 u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2872,(R Z6685 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z748 u16 16),(R Z4304 u124 124),Z7572,(R Z748 u16 16)⟩,⟨Z1506,(R Z5001 u127 127),Z1506,Z1506⟩,⟨(R u45 Z2300 45),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3189 126),(R Z6853 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R Z7313 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1030,(R Z4611 u124 124),(R (R Z7740 u64 64) u94 94),Z1030⟩,⟨(R u107 Z1827 107),(R Z5260 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z5780 u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3799,(R (R Z7385 u16 16) u80 80),(R Z323 u23 23)⟩,⟨(R u87 Z1197 87),Z4808,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2021,(R Z5387 u124 124),Z2021,Z2021⟩,⟨Z2757,(R (R Z6274 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z548 107),(R Z4039 u124 124),Z7474,(R u107 Z548 107)⟩,⟨Z1390,Z4927,Z1390,Z1390⟩,⟨(R Z2203 u110 110),(R (R Z5591 u26 26) u90 90),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2891,(R (R Z6774 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4354,Z7607,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1579,(R Z5020 u127 127),Z1579,Z1579⟩,⟨(R u109 Z2325 109),(R Z5677 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z6875,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3639,(R (R Z7330 u16 16) u80 80),Z160⟩,⟨(R u87 Z1071 87),Z4696,(R Z7769 u94 94),(R u87 Z1071 87)⟩,⟨Z1863,(R (R Z5289 u102 102) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R Z5804 u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3827,Z7405,(R u87 Z346 87)⟩,⟨(R Z1223 u23 23),(R Z4841 u102 102),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2052,(R Z5411 u127 127),Z2052,Z2052⟩,⟨Z2804,Z6328,Z2804,Z2804⟩⟩,⟨⟨Z593,Z4102,(R Z7503 u94 94),Z593⟩,⟨Z1412,(R Z4949 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2229 107),(R (R (R Z5609 u26 26) u90 90) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z2989 126),Z6794,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4435 u26 26) u90 90),Z7644,(R Z958 u23 23)⟩,⟨(R Z1621 u127 127),(R Z5041 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R Z2457 u16 16),(R Z5702 u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3392,Z7077,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3399,Z7103,(R u1 Z8 1)⟩,⟨(R u87 Z968 87),(R (R Z4444 u26 26) u90 90),Z7650,(R u87 Z968 87)⟩,⟨Z1636,Z5047,Z1636,Z1636⟩,⟨(R (R Z2483 u80 80) u110 110),Z5710,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z167,Z3653,(R (R Z7335 u16 16) u80 80),Z167⟩,⟨(R u87 Z1083 87),(R Z4712 u124 124),(R (R Z7775 u64 64) u94 94),(R u87 Z1083 87)⟩,⟨Z1870,(R Z5304 u124 124),Z1870,Z1870⟩,⟨Z2626,(R (R Z5815 u124 124) u127 127),Z2626,Z2626⟩⟩,⟨⟨Z363,Z3832,Z7411,Z363⟩,⟨(R u87 Z1229 87),(R Z4846 u124 124),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2057,(R (R Z5432 u26 26) u90 90),Z2057,Z2057⟩,⟨(R u87 Z2817 87),Z6428,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z611,(R Z4117 u127 127),Z7514,Z611⟩,⟨Z1421,Z4957,Z1421,Z1421⟩,⟨(R u107 Z2235 107),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3007 43),Z6802,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R (R Z7176 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z997,Z4480,Z7667,Z997⟩,⟨Z1678,Z5211,Z1678,Z1678⟩,⟨(R u113 Z2512 113),Z5733,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3708,(R (R (R Z7353 u16 16) u80 80) u94 94),Z190⟩,⟨(R u70 Z1131 70),Z4769,Z7798,(R u70 Z1131 70)⟩,⟨Z1889,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1889,Z1889⟩,⟨Z2667,(R (R Z5867 u124 124) u127 127),Z2667,Z2667⟩⟩,⟨⟨Z406,Z3881,Z7431,Z406⟩,⟨Z1247,Z4869,Z1247,Z1247⟩,⟨Z2082,(R Z5456 u102 102),Z2082,Z2082⟩,⟨Z2856,(R Z6582 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4232,Z7541,(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z4987 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R (R Z5633 u26 26) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,Z6831,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3524,(R (R Z7300 u16 16) u80 80),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1018,Z4566,(R Z7697 u94 94),Z1018⟩,⟨(R Z1779 u102 102),(R (R (R Z5244 u26 26) u90 90) u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2528 49),(R Z5760 u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z285 70),Z3760,(R (R Z7370 u16 16) u80 80),(R u70 Z285 70)⟩,⟨(R u87 Z1186 87),Z4792,(R Z7836 u64 64),(R u87 Z1186 87)⟩,⟨Z1964,Z5375,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R (R Z6250 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z500,(R (R Z3999 u26 26) u90 90),(R (R Z7460 u64 64) u94 94),Z500⟩,⟨Z1360,(R Z4893 u127 127),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5494,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2878,(R Z6747 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z772 u80 80),Z4326,Z7584,(R Z772 u80 80)⟩,⟨(R Z1516 u94 94),Z5006,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2308 45),Z5656,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6858,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1036,(R Z4632 u102 102),(R Z7753 u64 64),Z1036⟩,⟨Z1841,(R Z5265 u124 124),Z1841,Z1841⟩,⟨Z2575,(R Z5790 u102 102),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z332 87),Z3811,(R (R Z7390 u16 16) u80 80),(R u87 Z332 87)⟩,⟨Z1212,(R (R Z4827 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2029,(R Z5393 u102 102),Z2029,Z2029⟩,⟨(R u126 Z2769 126),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4062,Z7481,(R u107 Z558 107)⟩,⟨Z1395,(R Z4934 u124 124),Z1395,Z1395⟩,⟨(R u43 Z2214 43),(R (R (R Z5597 u26 26) u90 90) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),Z6780,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4368 u127 127),Z7614,(R Z907 u26 26)⟩,⟨Z1591,Z5025,Z1591,Z1591⟩,⟨(R u45 Z2331 45),Z5687,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,(R (R Z7057 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R Z7117 u64 64),(R u65 Z19 65)⟩,⟨(R u87 Z979 87),(R (R Z4451 u26 26) u90 90),(R Z7654 u94 94),(R u87 Z979 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5053 u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R Z5716 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z175,Z3672,(R (R Z7339 u16 16) u80 80),Z175⟩,⟨Z1097,Z4734,(R Z7779 u94 94),Z1097⟩,⟨Z1876,(R (R Z5311 u124 124) u127 127),Z1876,Z1876⟩,⟨Z2639,(R (R Z5831 u102 102) u127 127),Z2639,Z2639⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3854,Z7416,(R (R Z377 u6 6) u16 16)⟩,⟨(R u87 Z1233 87),(R Z4851 u102 102),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2061,(R (R Z5436 u26 26) u90 90),Z2061,Z2061⟩,⟨(R u87 Z2829 87),Z6462,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z615,Z4194,Z7526,Z615⟩,⟨Z1431,Z4961,Z1431,Z1431⟩,⟨(R u107 Z2239 107),(R (R Z5619 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),Z6810,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R Z7229 u94 94),(R u1 Z37 1)⟩,⟨Z1001,Z4498,Z7675,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5218,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z5739,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R (R Z7357 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R Z1143 u94 94),Z4774,Z7809,(R Z1143 u94 94)⟩,⟨(R u45 Z1899 45),Z5358,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2676 u124 124),Z5984,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z443 65),Z3885,(R Z7444 u94 94),(R u65 Z443 65)⟩,⟨(R Z1275 u26 26),(R Z4873 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2092,(R Z5461 u124 124),Z2092,Z2092⟩,⟨(R Z2865 u64 64),Z6610,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4244 u124 124),(R Z7545 u64 64),(R u109 Z663 109)⟩,⟨Z1469,Z4993,Z1469,Z1469⟩,⟨(R u107 Z2272 107),(R (R Z5638 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6843,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3547,(R (R Z7304 u16 16) u80 80),Z88⟩,⟨Z1023,(R Z4592 u102 102),Z7725,Z1023⟩,⟨(R u43 Z1789 43),(R Z5250 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z5764 u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3764,(R (R Z7374 u16 16) u80 80),Z300⟩,⟨(R u87 Z1190 87),(R Z4796 u124 124),(R Z7841 u64 64),(R u87 Z1190 87)⟩,⟨(R Z1969 u6 6),(R Z5379 u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2726 113),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4012,Z7465,(R u43 Z519 43)⟩,⟨Z1382,(R Z4898 u124 124),Z1382,Z1382⟩,⟨Z2176,(R Z5503 u124 124),Z2176,Z2176⟩,⟨Z2882,(R (R Z6767 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z776,Z4336,(R Z7597 u94 94),Z776⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),(R Z5011 u127 127),(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2312 45),(R Z5662 u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3236 u64 64),Z6863,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R (R (R Z7323 u16 16) u80 80) u94 94),(R u65 Z130 65)⟩,⟨Z1040,(R (R Z4648 u102 102) u127 127),(R Z7758 u64 64),Z1040⟩,⟨Z1850,Z5272,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R Z5795 u102 102) u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3817,(R (R (R Z7396 u16 16) u64 64) u80 80),(R u87 Z336 87)⟩,⟨Z1216,(R (R Z4831 u26 26) u90 90),Z1216,Z1216⟩,⟨Z2044,Z5398,Z2044,Z2044⟩,⟨(R u126 Z2778 126),Z6300,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z579,Z4074,(R Z7485 u64 64),Z579⟩,⟨Z1403,Z4942,Z1403,Z1403⟩,⟨(R u43 Z2222 43),(R (R Z5601 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,Z6785,Z2942,Z2942⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4426 u26 26) u90 90),Z7623,(R Z930 u90 90)⟩,⟨(R u87 Z1603 87),(R Z5031 u102 102),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5693,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3337,(R (R Z7062 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,(R Z7139 u94 94),(R u65 Z23 65)⟩,⟨Z989,(R (R (R Z4457 u26 26) u90 90) u124 124),(R Z7658 u94 94),Z989⟩,⟨Z1660,Z5199,Z1660,Z1660⟩,⟨(R u49 Z2499 49),Z5721,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z179,Z3680,(R (R Z7343 u16 16) u80 80),Z179⟩,⟨Z1104,Z4740,(R (R Z7786 u64 64) u94 94),Z1104⟩,⟨Z1881,(R (R Z5341 u26 26) u90 90),Z1881,Z1881⟩,⟨Z2647,Z5838,Z2647,Z2647⟩⟩,⟨⟨(R u70 Z382 70),Z3861,Z7421,(R u70 Z382 70)⟩,⟨(R u87 Z1237 87),(R Z4858 u127 127),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2065,(R (R (R Z5440 u26 26) u90 90) u124 124),Z2065,Z2065⟩,⟨Z2841,Z6470,Z2841,Z2841⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4203 u26 26) u90 90),(R Z7532 u94 94),(R u45 Z631 45)⟩,⟨Z1445,(R (R Z4979 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u43 Z2243 43),(R (R (R Z5624 u26 26) u90 90) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3056,Z6814,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,Z7285,(R u1 Z44 1)⟩,⟨Z1005,(R Z4512 u127 127),Z7679,Z1005⟩,⟨Z1742,(R (R Z5236 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R Z5744 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3722,(R (R (R Z7362 u16 16) u80 80) u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1178 87),Z4780,Z7819,(R u87 Z1178 87)⟩,⟨(R u109 Z1931 109),(R Z5365 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2680 u124 124),(R (R Z6234 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z459,Z3984,Z7449,Z459⟩,⟨Z1293,(R Z4879 u102 102),Z1293,Z1293⟩,⟨(R Z2096 u102 102),(R Z5480 u127 127),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2869,Z6674,Z2869,Z2869⟩⟩,⟨⟨Z724,Z4274,(R Z7569 u94 94),Z724⟩,⟨Z1477,Z4997,Z1477,Z1477⟩,⟨(R Z2294 u124 124),(R (R Z5643 u26 26) u90 90),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u109 Z3151 109),(R Z6850 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,(R (R Z7310 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1027,Z4604,(R Z7737 u94 94),Z1027⟩,⟨(R u107 Z1815 107),(R Z5257 u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R Z5773 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z315,Z3773,(R (R (R Z7382 u16 16) u64 64) u80 80),Z315⟩,⟨(R u87 Z1194 87),Z4802,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2017,Z5384,Z2017,Z2017⟩,⟨Z2746,(R (R Z6270 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u107 Z542 107),Z4036,Z7469,(R u107 Z542 107)⟩,⟨Z1387,(R (R Z4924 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2196,(R (R Z5588 u26 26) u90 90),Z2196,Z2196⟩,⟨Z2888,(R (R Z6771 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4344,(R Z7601 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1575,Z5015,Z1575,Z1575⟩,⟨(R u109 Z2322 109),Z5674,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3306 126),Z6870,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z152,Z3620,(R (R Z7327 u16 16) u80 80),Z152⟩,⟨(R Z1065 u23 23),Z4680,Z7764,(R Z1065 u23 23)⟩,⟨Z1859,(R Z5282 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z5801 u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3823,Z7401,(R u87 Z343 87)⟩,⟨Z1220,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1220,Z1220⟩,⟨Z2049,(R Z5407 u127 127),Z2049,Z2049⟩,⟨Z2792,(R Z6316 u94 94),Z2792,Z2792⟩⟩,⟨⟨Z589,Z4088,Z7496,Z589⟩,⟨Z1409,Z4946,Z1409,Z1409⟩,⟨(R u107 Z2226 107),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6790,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4432 u26 26) u90 90),(R Z7629 u64 64),(R Z934 u90 90)⟩,⟨Z1610,Z5036,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5698,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3357,(R (R (R Z7067 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7151 u64 64),(R u65 Z27 65)⟩,⟨Z993,(R (R (R Z4466 u26 26) u90 90) u127 127),Z7663,Z993⟩,⟨(R (R Z1674 u80 80) u94 94),Z5204,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2508 113),(R Z5728 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3686,(R (R Z7348 u16 16) u80 80),Z186⟩,⟨Z1113,Z4746,(R Z7791 u94 94),Z1113⟩,⟨Z1885,(R (R Z5345 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2652,(R Z5846 u127 127),Z2652,Z2652⟩⟩,⟨⟨(R u70 Z391 70),Z3866,Z7426,(R u70 Z391 70)⟩,⟨Z1242,Z4864,Z1242,Z1242⟩,⟨Z2069,Z5449,Z2069,Z2069⟩,⟨Z2847,Z6486,Z2847,Z2847⟩⟩,⟨⟨(R u45 Z638 45),Z4212,(R Z7536 u94 94),(R u45 Z638 45)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R Z4983 u26 26) u90 90) u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2247 43),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3075 u64 64),Z6824,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R (R Z7296 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1009,Z4536,Z7683,Z1009⟩,⟨Z1755,(R (R Z5240 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R Z5751 u124 124) u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3739,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1182 87),Z4788,(R Z7826 u64 64),(R u87 Z1182 87)⟩,⟨Z1949,(R Z5370 u124 124),Z1949,Z1949⟩,⟨Z2705,(R (R Z6242 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z486 78),Z3991,(R Z7455 u94 94),(R u78 Z486 78)⟩,⟨(R Z1302 u90 90),Z4884,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2101 u102 102),(R (R Z5485 u102 102) u124 124),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2873,Z6690,Z2873,Z2873⟩⟩,⟨⟨(R Z749 u16 16),(R Z4312 u127 127),Z7573,(R Z749 u16 16)⟩,⟨Z1507,Z5002,Z1507,Z1507⟩,⟨(R u45 Z2301 45),(R (R (R Z5649 u26 26) u90 90) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3195 126),(R Z6854 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R (R Z7314 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1031,(R Z4612 u124 124),Z7741,Z1031⟩,⟨(R u107 Z1828 107),Z5261,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z5782 u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z3800,(R (R Z7386 u16 16) u80 80),Z328⟩,⟨(R u87 Z1198 87),Z4809,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2022,(R Z5389 u127 127),Z2022,Z2022⟩,⟨(R Z2758 u62 62),(R (R Z6276 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4040 u124 124),Z7475,(R u107 Z551 107)⟩,⟨Z1391,Z4928,Z1391,Z1391⟩,⟨(R Z2204 u110 110),(R (R Z5592 u26 26) u90 90),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2892,(R (R Z6775 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4356,Z7608,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,(R Z5021 u102 102),Z1582,Z1582⟩,⟨(R u109 Z2326 109),(R Z5679 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,(R Z6877 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R (R (R Z7331 u16 16) u64 64) u80 80),Z161⟩,⟨(R u87 Z1072 87),(R Z4698 u124 124),(R Z7770 u94 94),(R u87 Z1072 87)⟩,⟨Z1864,(R (R Z5291 u102 102) u127 127),Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R Z5806 u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z348,Z3828,Z7406,Z348⟩,⟨(R Z1224 u23 23),Z4842,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2053,(R Z5412 u124 124),Z2053,Z2053⟩,⟨(R Z2809 u23 23),Z6334,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z594,Z4106,Z7506,Z594⟩,⟨Z1413,(R Z4951 u127 127),Z1413,Z1413⟩,⟨(R u107 Z2230 107),(R (R Z5610 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6796,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4436 u26 26) u90 90),Z7646,(R Z959 u23 23)⟩,⟨Z1625,Z5042,Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5704 u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3393,Z7078,Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38743 ok38743)
