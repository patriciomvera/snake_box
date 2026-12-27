import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s29662 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13087473688) (lf 90117) (lf 90117)) (node (lf 846771849111306380) (lf 1116998272918945846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813078204559) (lf 1062977070374420584) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 1153052360450097232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 113262583742542) (lf 2885787659) (lf 2885787659)) (node (lf 103915996881045) (lf 1044957718224109576) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826967) (lf 1153024867827154952) (lf 1826967) (lf 1826967)) (lf 8523849851)) (node (node (lf 12013723795) (lf 13825851470) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705567) (lf 1004393987374891044) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 9003074038853966594068) (lf 2089183) (lf 2089183)) (lf 3227907)) (node (node (lf 999903581552427150) (lf 16643981408) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128106595147973) (lf 950362887414054962) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 1044932977064607794) (lf 136355080093896) (lf 136355080093896)) (lf 3457353))) (node (node (node (lf 1089541) (lf 16644595832) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260774) (lf 954873085050912840) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436448841) (lf 140753864646772) (lf 5436448841) (lf 5436448841)) (lf 139104933028021)) (node (node (lf 147339658502154) (lf 138548666662936) (lf 147339658502154) (lf 147339658502154)) (node (lf 105015642841255) (lf 950357387305697292) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 747674507715854348) (lf 14564368585) (lf 14564368585)) (lf 14020088513050675216444)) (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (node (lf 1144019320927797406) (lf 1071972720797663268) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892547) (lf 9002812838871671652388) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 1368103) (lf 105563719942174) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 116011093688376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 936852081955274808) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 918841538581725238) (lf 13221666949) (lf 13221666949)) (node (lf 1089971177462849682) (lf 9150539936938691559502) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1744981) (lf 6567779555349635563528) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 1216014781350232070) (lf 11678236702) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 3825639449) (lf 950357387439915022) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608356753915930) (lf 6936714443421567451156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513900345131196)) (node (node (lf 10671546515) (lf 786490) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 950367284655325222) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 9002866882067200196644) (lf 15638241477) (lf 15638241477)) (lf 3162419)) (node (node (lf 466981) (lf 927841590474031158) (lf 466981) (lf 466981)) (node (lf 44535388872717) (lf 134154579509304) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1071984262045827128) (lf 1957999) (lf 1957999)) (lf 3342701))) (node (node (node (lf 1122313) (lf 12214992950) (lf 1122313) (lf 1122313)) (node (lf 64325524332597) (lf 950357387037261832) (lf 64325524332597) (lf 64325524332597)) (node (lf 974937) (lf 7674647250169005228040) (lf 974937) (lf 974937)) (lf 13872496543863466164280)) (node (node (lf 7600770206283894702214) (lf 1409082) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 68723570860085) (lf 950357387842568212) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 846758097833099284) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334)) (node (node (lf 118757524684948) (lf 136352864600136) (lf 118757524684948) (lf 118757524684948)) (node (lf 13490512007) (lf 122606955462698) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 1153024869840420902) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 129204361732267) (lf 1144024268192858184) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707800064226900869260) (lf 1044951124778221630) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315726417) (lf 8781695117560772362300) (lf 7315726417) (lf 7315726417)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597614) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 954863183003811894) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8191291231262545068174) (lf 1099005867393450088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329169461) (lf 1153051262549065832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476770955) (lf 11543969816) (lf 11476770955) (lf 11476770955)) (node (lf 846776247694688404) (lf 1071979315988381704) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002143725928598) (lf 8707800026287440527368) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599027)) (node (node (lf 46730922074131) (lf 16912859260) (lf 46730922074131) (lf 46730922074131)) (node (lf 140200686117047) (lf 1004400584444756004) (lf 140200686117047) (lf 140200686117047)) (node (lf 942181) (lf 6936723459416915230756) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 319523) (lf 139654620758136) (lf 319523) (lf 319523)) (node (lf 119311039013061) (lf 1004410480989077554) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742763) (lf 7010609522600271380530) (lf 7315742763) (lf 7315742763)) (lf 3408207))) (node (node (node (lf 4630618117) (lf 107212987695134) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 1135019269169315916) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 7674476113383164837896) (lf 114912858316945) (lf 114912858316945)) (lf 139104664461525)) (node (node (lf 112709673787531) (lf 918828892184739864) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802505322663) (lf 950362884863918092) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 1098955282677432332) (lf 14564270233) (lf 14564270233)) (lf 141304224768189)) (node (node (lf 954862087250813074) (lf 112162400469046) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 140750441922748) (lf 140751649669156) (lf 140750441922748) (lf 140750441922748)) (node (lf 1089999768121016514) (lf 936838887815708708) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3359007)) (node (node (lf 100067236438150) (lf 1134993975838244894) (lf 100067236438150) (lf 100067236438150)) (node (lf 5302231115) (lf 122608297689144) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 140750105313336) (lf 139104127639757) (lf 139104127639757)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 109964249792584) (lf 1006706695) (lf 1006706695)) (node (lf 33538930286643) (lf 1135043453861691488) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632852) (lf 8560027915313891016712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130743)) (node (node (lf 87420906365063) (lf 12886196254) (lf 87420906365063) (lf 87420906365063)) (node (lf 11511308765289750364184) (lf 950363984509779982) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 2056413) (lf 1153011674492731412) (lf 2056413) (lf 2056413)) (lf 9445872510601273245884)) (node (node (lf 12282159239) (lf 13423345736) (lf 12282159239) (lf 12282159239)) (node (lf 117111478853765) (lf 1044951123167608870) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1153055656032239652) (lf 15906676901) (lf 15906676901)) (lf 3391797)) (node (node (lf 7046897701) (lf 12886327354) (lf 7046897701) (lf 7046897701)) (node (lf 100344827885064449117683724) (lf 950363987596787772) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773452463) (lf 1099008059235991608) (lf 140203773452463) (lf 140203773452463)) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 13691387980) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538661720085) (lf 74773166489608) (lf 33538661720085) (lf 33538661720085)) (node (lf 974871) (lf 882780298319167496) (lf 974871) (lf 974871)) (lf 136905775554793)) (node (node (lf 114908697059465) (lf 13825835086) (lf 114908697059465) (lf 114908697059465)) (node (lf 173731159187508) (lf 950363984912433172) (lf 173731159187508) (lf 173731159187508)) (node (lf 6241820749) (lf 1044916484390191124) (lf 6241820749) (lf 6241820749)) (lf 9408965512754617893054)) (node (node (lf 1269787) (lf 116561923440716) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 950367284923760682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 9002812842170206535722) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244349)) (node (node (lf 128654404575370) (lf 136351119769696) (lf 128654404575370) (lf 128654404575370)) (node (lf 1695823) (lf 140752455188542) (lf 1695823) (lf 1695823)) (node (lf 1657385143260479568) (lf 1153052359107919932) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 1597632) (lf 1597573) (lf 1597573)) (node (lf 105015105904783) (lf 113262583201850) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1071986468652433516) (lf 1712209) (lf 1712209)) (node (lf 112434676557187076642734132) (lf 1153055660998295662) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13624270987) (lf 10201022488) (lf 13624270987) (lf 13624270987)) (node (lf 9002857884217955877012) (lf 140752454746120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901717) (lf 1153049057083326472) (lf 8120901717) (lf 8120901717)) (lf 1144052860663513322)) (node (node (lf 83418980840614172431630340) (lf 12886376500) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642808479) (lf 950363985986175012) (lf 105015642808479) (lf 105015642808479)) (node (lf 942147) (lf 1153012775078117412) (lf 942147) (lf 942147)) (lf 3244301)) (node (node (lf 10773348927598900822020) (lf 819750800296689694) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119310502109321) (lf 1062965522482430002) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 9002947954557074407474) (lf 16846266603) (lf 16846266603)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 107214598946870) (lf 9463472261) (lf 9463472261)) (node (lf 92487031301390908245950482) (lf 139650862661728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912791167120) (lf 1152999579059339272) (lf 114912791167120) (lf 114912791167120)) (lf 9298276040563618513076)) (node (node (lf 112711552868493) (lf 864790094702608408) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107986125593821334) (lf 1044957718492545036) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761931) (lf 1153051256375050252) (lf 761931) (lf 761931)) (lf 141304224719085)) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 950357389050527782) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1098968476816965668) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 1035927981531652230) (lf 954875282731991116) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758980235) (lf 122609505796152) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 140750239547448) (lf 139104127590573) (lf 139104127590573)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 138551552344160) (lf 11208302727) (lf 11208302727)) (node (lf 33538661834789) (lf 950337595827666952) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470204565) (lf 6936723444023752441864) (lf 134704470204565) (lf 134704470204565)) (lf 17114783927)) (node (node (lf 113810124972175) (lf 116558836432926) (lf 113810124972175) (lf 113810124972175)) (node (lf 33539064422427) (lf 1071972719321268238) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826971) (lf 9002776801278559600660) (lf 1826971) (lf 1826971)) (lf 14093884496544365527102)) (node (node (lf 3825410069) (lf 1572960) (lf 3825410069) (lf 3825410069)) (node (lf 8412634141899923931268) (lf 1071972720931880998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 936839987327336486) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359031)) (node (node (lf 860169) (lf 139649654702138) (lf 860169) (lf 860169)) (node (lf 121510062301381) (lf 1044957721713770556) (lf 121510062301381) (lf 121510062301381)) (node (lf 1076488969238724782) (lf 7674728343549600366652) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3277173))) (node (node (node (lf 110510650499205) (lf 16644178040) (lf 110510650499205) (lf 110510650499205)) (node (lf 93089501971846011145191444) (lf 950363984107126792) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777863) (lf 1071931485487300616) (lf 1777863) (lf 1777863)) (lf 141303956185305)) (node (node (lf 936828446616682632) (lf 16912842876) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 139100905971885) (lf 950373880517230612) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353237) (lf 9002857866071852417044) (lf 16980353237) (lf 16980353237)) (lf 141304224751809)) (node (node (lf 86871821664394) (lf 116562057658446) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729259970569) (lf 1044957720505810986) (lf 57729259970569) (lf 57729259970569)) (node (lf 860233) (lf 140748897321002) (lf 860233) (lf 860233)) (lf 3350935)) (node (node (lf 130303739125925) (lf 105565196648500) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 1071972722945146948) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 9003074061943710777406) (lf 16577896691) (lf 16577896691)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 14228676692) (lf 1204363) (lf 1204363)) (node (lf 131404458746023) (lf 138551351017530) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412361) (lf 140753327874156) (lf 53331750412361) (lf 53331750412361)) (lf 139104664576213)) (node (node (lf 1155085) (lf 113259898847256) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 950350790235832332) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 666609714423037964) (lf 6510288921) (lf 6510288921)) (lf 68727329235005)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (node (lf 864796144030826654) (lf 1004417077119418404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990885) (lf 7674647265562168016932) (lf 1990885) (lf 1990885)) (lf 3244303)) (node (node (lf 125356406571173) (lf 1144009973467955230) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107668906121) (lf 1098994319501459506) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 8781713126461723738162) (lf 16040943819) (lf 16040943819)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 116561320198228) (lf 10000375941) (lf 10000375941)) (node (lf 133602810945683) (lf 954873078608461896) (lf 133602810945683) (lf 133602810945683)) (node (lf 1745107) (lf 6936642379230459625480) (lf 1745107) (lf 1745107)) (lf 9298276040562678857908)) (node (node (lf 918828891447050372) (lf 9150539907251877609496) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279136309) (lf 1098994316951322636) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007699) (lf 140747018272782) (lf 1007699) (lf 1007699)) (lf 141304224522429)) (node (node (lf 10268893331) (lf 13422362682) (lf 10268893331) (lf 10268893331)) (node (lf 46734412161093) (lf 950362886608748582) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 8707709969688055742500) (lf 7852564517) (lf 7852564517)) (lf 3244331)) (node (node (lf 466983) (lf 927840490962403380) (lf 466983) (lf 466983)) (node (lf 8634004080183119200394) (lf 129756532932664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413930598572) (lf 1071971067906097208) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3228003))) (node (node (node (lf 13355835527) (lf 10604380190) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 950350789967396872) (lf 64324987412517) (lf 64324987412517)) (node (lf 9002984002601856041108) (lf 1153012773199069192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528440393785)) (node (node (lf 96217938911367) (lf 139648580960286) (lf 96217938911367) (lf 96217938911367)) (node (lf 94905178124558541550665754) (lf 950350790772703252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 7674647256766074994708) (lf 2056395) (lf 2056395)) (lf 141304358985919)) (node (node (lf 84122774184073) (lf 112163608428616) (lf 84122774184073) (lf 84122774184073)) (node (lf 5302198343) (lf 140751649685542) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 140748628885542) (lf 16577798375) (lf 16577798375)) (lf 3522871)) (node (node (lf 1342130966965346338) (lf 927851486078681160) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 130305886822541) (lf 1098994320172548156) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976937) (lf 8707800054874742849596) (lf 7449976937) (lf 7449976937)) (lf 3424633))) (node (node (node (lf 900799099506311300) (lf 1144014370574942262) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702859460787) (lf 950373879711924232) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023635) (lf 7674692286165279014920) (lf 2023635) (lf 2023635)) (lf 1121531563521933528)) (node (node (lf 3422724115) (lf 1425466) (lf 3422724115) (lf 3422724115)) (node (lf 138551150149804) (lf 1062972117538930708) (lf 138551150149804) (lf 138551150149804)) (node (lf 778319) (lf 8707908119275567382548) (lf 778319) (lf 778319)) (lf 141304291885248)) (node (node (lf 105014032031887) (lf 14227865684) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754491495030974873608) (lf 1098994318964588586) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1117020816129425608) (lf 1153051258388316202) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260741)) (node (node (lf 103915460010125) (lf 1135006070466150452) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 1071972723750453328) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 8781695128555888640080) (lf 16846315699) (lf 16846315699)) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 13087522846) (lf 155653) (lf 155653)) (node (lf 1062952877763674276) (lf 1135012671428460598) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405532717199) (lf 1071984268823871592) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867061) (lf 1153055658985029712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2885804043) (lf 12886081632) (lf 2885804043) (lf 2885804043)) (node (lf 134702859460773) (lf 1062965519663857672) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023623) (lf 7674701293364533772296) (lf 2023623) (lf 2023623)) (lf 8389615675)) (node (node (lf 12013756563) (lf 14228504660) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672799) (lf 950352990869733412) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 1153055654958497812) (lf 1826975) (lf 1826975)) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 16912449632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 950363986925699122) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080077512) (lf 1062947375842525234) (lf 136355080077512) (lf 136355080077512)) (lf 3391821))) (node (node (node (lf 872488965) (lf 16913031292) (lf 872488965) (lf 872488965)) (node (lf 1071952929991475342) (lf 109964048465992) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223437) (lf 140753864745076) (lf 6510223437) (lf 6510223437)) (lf 136905641205973)) (node (node (lf 1207006482449645572) (lf 139648178307096) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015642841239) (lf 1004400582834143244) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 9002758782482003574796) (lf 16711885013) (lf 16711885013)) (lf 14020088513050138345532)) (node (node (lf 117110136283269) (lf 12214288438) (lf 117110136283269) (lf 117110136283269)) (node (lf 141300197744829) (lf 1071979317867429924) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990891) (lf 1153019372147982372) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 100617059360903) (lf 1144019869072605214) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769480) (lf 122608163455032) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1044938474622779448) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 107214598307894) (lf 13221798021) (lf 13221798021)) (node (lf 133052988022930) (lf 1117009263874277460) (lf 133052988022930) (lf 133052988022930)) (node (lf 64327135043605) (lf 738665109437841416) (lf 64327135043605) (lf 64327135043605)) (lf 16712130803)) (node (node (lf 87420906365067) (lf 98966650126366) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639541) (lf 116008006647822) (lf 8120639541) (lf 8120639541)) (node (lf 1827037) (lf 7010501419716539875348) (lf 1827037) (lf 1827037)) (lf 9445872513900345000124)) (node (node (lf 12282159251) (lf 16643981370) (lf 12282159251) (lf 12282159251)) (node (lf 125907840344261) (lf 1004410480183771174) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 9002947946860493013028) (lf 15638241445) (lf 15638241445)) (lf 3227955)) (node (node (lf 303113) (lf 100067235856438) (lf 303113) (lf 303113)) (node (lf 59928820162573) (lf 134155384815672) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927759) (lf 1099005860212703288) (lf 7449927759) (lf 7449927759)) (lf 3285391))) (node (node (node (lf 1677795335) (lf 1179706) (lf 1677795335) (lf 1677795335)) (node (lf 31339638464533) (lf 1004400582565707784) (lf 31339638464533) (lf 31339638464533)) (node (lf 729111) (lf 9002812823478508863496) (lf 729111) (lf 729111)) (lf 13872496543863466033208)) (node (node (lf 7600842271574514024582) (lf 1573036) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 173726931304500) (lf 116008409301012) (lf 173726931304500) (lf 173726931304500)) (node (lf 6510321749) (lf 855765297222058004) (lf 6510321749) (lf 6510321749)) (lf 9445881521099733975230)) (node (node (lf 972861642219094152) (lf 138551887888456) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503843527) (lf 950362886877184042) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 8560226090190170095654) (lf 16040911015) (lf 16040911015)) (lf 3506491)) (node (node (lf 95669055742090) (lf 954876382377836622) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707854109071898132620) (lf 1044957721847988286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893033) (lf 1153049060572987452) (lf 893033) (lf 893033)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (node (lf 105015105904807) (lf 1116992771199860790) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 140753059340392) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 112434676557187077582389300) (lf 1153052362060709992) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624254603) (lf 11678187544) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319574692) (lf 1098994316682887176) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 8781587002582412951560) (lf 1777753) (lf 1777753)) (lf 16980599019)) (node (node (lf 46730922074117) (lf 17047076990) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115691307167) (lf 116009483042852) (lf 106115691307167) (lf 106115691307167)) (node (lf 827459) (lf 7674593222366639472676) (lf 827459) (lf 827459)) (lf 3383707)) (node (node (lf 352291) (lf 139654889193596) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 950373882530496562) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 9002857882564526833714) (lf 7449960491) (lf 7449960491)) (lf 3440975))) (node (node (node (lf 2483200005) (lf 112163273670732) (lf 2483200005) (lf 2483200005)) (node (lf 32439284441139) (lf 113262583349326) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858284177) (lf 9002641686692668473352) (lf 114912858284177) (lf 114912858284177)) (lf 139104664461493)) (node (node (lf 112711552835723) (lf 954857689203769368) (lf 112711552835723) (lf 112711552835723)) (node (lf 855784546461073558) (lf 950367282910494732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711884953) (lf 7674692288364302270476) (lf 16711884953) (lf 16711884953)) (lf 139105067245805)) (node (node (lf 7822230218758660702340) (lf 113261912113206) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17181450430) (lf 140752454975524) (lf 17181450430) (lf 17181450430)) (node (lf 7852597349) (lf 1044925280483213348) (lf 7852597349) (lf 7852597349)) (lf 3408159)) (node (node (lf 126456052433063) (lf 112161864384588) (lf 126456052433063) (lf 126456052433063)) (node (lf 5167996939) (lf 116011630624824) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639725) (lf 1044939574134423608) (lf 139104127639725) (lf 139104127639725)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 1144024269602144328) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579237) (lf 130856044576863) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307415701) (lf 8781388844198808289288) (lf 119311307415701) (lf 119311307415701)) (lf 17114783987)) (node (node (lf 96216999387271) (lf 109961766567966) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638710399027) (lf 1044951121556996110) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810587) (lf 747678905762365460) (lf 1810587) (lf 1810587)) (lf 2089087)) (node (node (lf 6715326495144419672198) (lf 13691781196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125908377247941) (lf 1044957720237375526) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 801731996895559718) (lf 16443547845) (lf 16443547845)) (lf 3424565)) (node (node (lf 7046733833) (lf 109962840309818) (lf 7046733833) (lf 7046733833)) (node (lf 100344827939109294114947084) (lf 950367286131720252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773255855) (lf 140753326932024) (lf 140203773255855) (lf 140203773255855)) (lf 3506545))) (node (node (node (lf 110510650499207) (lf 13825605710) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325524299813) (lf 122604673761288) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038938879508502) (lf 936823494652919816) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303956300009)) (node (node (lf 114908697043081) (lf 14228488276) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115557138605) (lf 1004407180440879124) (lf 106115557138605) (lf 106115557138605)) (node (lf 8389369941) (lf 1062930883168108564) (lf 8389369941) (lf 8389369941)) (lf 141304359002361)) (node (node (lf 3959676955) (lf 13690994764) (lf 3959676955) (lf 3959676955)) (node (lf 1646665) (lf 1004410480452206634) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 882798990016839722) (lf 1908841) (lf 1908841)) (lf 3277117)) (node (node (lf 128654538793098) (lf 1135043457217167480) (lf 128654538793098) (lf 128654538793098)) (node (lf 61028331806735) (lf 950373883738456132) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 1153055657642852412) (lf 1990771) (lf 1990771)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 13423370312) (lf 1138823) (lf 1138823)) (node (lf 131404458746027) (lf 116561118134330) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523156041) (lf 1099008065611399276) (lf 44535523156041) (lf 44535523156041)) (lf 139104933028083)) (node (node (lf 11476885643) (lf 12886147096) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319459988) (lf 1004380791624548364) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973385241) (lf 1153052355618258952) (lf 5973385241) (lf 5973385241)) (lf 2072701)) (node (node (lf 10182981059645083369476) (lf 109963242962996) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 140200551833775) (lf 1004407181514620964) (lf 140200551833775) (lf 140200551833775)) (node (lf 106994141370981130044981282) (lf 801730897383931940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260685)) (node (node (lf 99517413499013) (lf 95668115292190) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 1062972119552196658) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8707908135768241799218) (lf 15906726091) (lf 15906726091)) (lf 3473749))) (node (node (node (lf 10000343173) (lf 13087653946) (lf 10000343173) (lf 10000343173)) (node (lf 92487031319405306755432466) (lf 7600977402648716738632) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912656949392) (lf 6272559592575707807752) (lf 114912656949392) (lf 114912656949392)) (lf 9298276040563618382004)) (node (node (lf 112711552835717) (lf 864791194214252568) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220062870) (lf 1062965519932293132) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007709) (lf 801718802756026382) (lf 1007709) (lf 1007709)) (lf 141304224719037)) (node (node (lf 2080579607) (lf 138550679928886) (lf 2080579607) (lf 2080579607)) (node (lf 1630403) (lf 1004400584578973734) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 140748494667812) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 319525) (lf 1144026467081896012) (lf 319525) (lf 319525)) (node (lf 15772278987) (lf 127550328823864) (lf 15772278987) (lf 15772278987)) (node (lf 130307497500845) (lf 1062957271447273528) (lf 130307497500845) (lf 130307497500845)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 139651063988320) (lf 13355786375) (lf 13355786375)) (node (lf 33538661834773) (lf 950340894362599432) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406084) (lf 7674593206973476683784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781943)) (node (node (lf 113811198713999) (lf 10603986974) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624059232299) (lf 1098994317085540366) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728715) (lf 801722101290909716) (lf 1728715) (lf 1728715)) (lf 14093884494345342271550)) (node (node (lf 31337759285257) (lf 16644571256) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670170696942895236) (lf 1071979318001647654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1044926379994841126) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 7046897673) (lf 12886327392) (lf 7046897673) (lf 7046897673)) (node (lf 130306155323589) (lf 1062965523153518652) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696787118) (lf 8560172059089269456956) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 16912613500) (lf 110511187370117) (lf 110511187370117)) (node (lf 93091568025198314593337364) (lf 1004407179635572744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023641) (lf 1098953083654176776) (lf 2023641) (lf 2023641)) (lf 9445854497302812360920)) (node (node (lf 114358941237388) (lf 17047060606) (lf 114358941237388) (lf 114358941237388)) (node (lf 105565801316524) (lf 1044951121959649300) (lf 105565801316524) (lf 105565801316524)) (node (lf 16980353229) (lf 9002893894868871446548) (lf 16980353229) (lf 16980353229)) (lf 141304291885304)) (node (node (lf 1302559) (lf 13825212494) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 1062965521945559082) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 7674692304856976687146) (lf 8121032777) (lf 8121032777)) (lf 3547567)) (node (node (lf 103915460059277) (lf 1116998272784728116) (lf 103915460059277) (lf 103915460059277)) (node (lf 100948774286038799349235726) (lf 1098994320709419076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 1153049061109858372) (lf 16846332147) (lf 16846332147)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 786467) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 139650862661690) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 1099009165123027054) (lf 5436465225) (lf 5436465225)) (lf 139104664576181)) (node (node (lf 147335430619140) (lf 116558433779736) (lf 147335430619140) (lf 147335430619140)) (node (lf 31339772796951) (lf 1004393985764278284) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901705) (lf 9002677717688710758412) (lf 8120901705) (lf 8120901705)) (lf 68726792364093)) (node (node (lf 117110136283283) (lf 12080382004) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019871287656622) (lf 1044951123033391140) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876163) (lf 8560090981101837107236) (lf 1876163) (lf 1876163)) (lf 3293455)) (node (node (lf 125355869642884) (lf 810734798238023710) (lf 125355869642884) (lf 125355869642884)) (node (lf 8560262142083443769540) (lf 1099000916571226162) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 9003074055346641010738) (lf 16040943787) (lf 16040943787)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 13087653984) (lf 11074117765) (lf 11074117765)) (node (lf 133602945163411) (lf 927853679867445324) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728707) (lf 7674512142180183867400) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 918828891648401540) (lf 9298113859841822457880) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825655833) (lf 140751649472524) (lf 3825655833) (lf 3825655833)) (node (lf 1007691) (lf 9003056021156922195982) (lf 1007691) (lf 1007691)) (lf 139104664527037)) (node (node (lf 10671562903) (lf 13690830906) (lf 10671562903) (lf 10671562903)) (node (lf 97926681079912863791333380) (lf 1004406082137194534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 9002857874867945439268) (lf 6778560549) (lf 6778560549)) (lf 3260715)) (node (node (lf 319497) (lf 100067235545142) (lf 319497) (lf 319497)) (node (lf 1679437) (lf 129757338239032) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 1098992666072973368) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342691))) (node (node (node (lf 11208417415) (lf 1409168) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 1004393985495842824) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 765686707202113544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528306077753)) (node (node (lf 113811198697607) (lf 1425580) (lf 113811198697607) (lf 113811198697607)) (node (lf 94905178124558541550600218) (lf 1004393986301149204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1663131) (lf 8707664924895688933396) (lf 1663131) (lf 1663131)) (lf 141304358953151)) (node (node (lf 119307280490633) (lf 113263120072776) (lf 119307280490633) (lf 119307280490633)) (node (lf 6912811079) (lf 140752454991910) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 7674692302657953431590) (lf 15638257863) (lf 15638257863)) (lf 3178809)) (node (node (lf 1342130965958639626) (lf 954873083842953288) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306960629901) (lf 140751649865788) (lf 130306960629901) (lf 130306960629901)) (node (lf 909421) (lf 8781587031169715273788) (lf 909421) (lf 909421)) (lf 3449251))) (node (node (node (lf 900803497552822404) (lf 12886081594) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 99517816152213) (lf 936823495659749384) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728663) (lf 8560136001704948105224) (lf 1728663) (lf 1728663)) (lf 1153058410315186392)) (node (node (lf 10134659219) (lf 1573038) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1071972719723921428) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 8781695095570539806740) (lf 1040479) (lf 1040479)) (lf 141304291852480)) (node (node (lf 999886538786652302) (lf 136353669906516) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135754527527676485877768) (lf 140751649718314) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136355080093924) (lf 846774590507515954) (lf 136355080093924) (lf 136355080093924)) (lf 3342661)) (node (node (lf 130304812884133) (lf 105565330554934) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 1098994321514725456) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 1153049061915164752) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 1409091) (lf 155655) (lf 155655)) (node (lf 1062944631225090188) (lf 1144019870683217974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532684431) (lf 1071984269629177960) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528305913909) (lf 8781713156148537688168) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9597722763) (lf 138551351181436) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460757) (lf 1062972116733624328) (lf 134702859460757) (lf 134702859460757)) (node (lf 1630359) (lf 7674728314962298044424) (lf 1630359) (lf 1630359)) (lf 8523833403)) (node (node (lf 7748434236364146507923) (lf 1425504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372719) (lf 1004396186398179364) (lf 106115691372719) (lf 106115691372719)) (node (lf 12986944728738600517712) (lf 6567788577942053109796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3285391)) (node (node (lf 6509813785) (lf 17046683744) (lf 6509813785) (lf 6509813785)) (node (lf 128107132035271) (lf 1004407182454145074) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 1098976173398360114) (lf 1925227) (lf 1925227)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 17047249022) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 954875284074168396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 5460866824533992112136) (lf 6510223433) (lf 6510223433)) (lf 136905641205941)) (node (node (lf 147339658502148) (lf 95669055586328) (lf 147339658502148) (lf 147339658502148)) (node (lf 135802505322675) (lf 116007872430092) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368537) (lf 801717703244398604) (lf 14564368537) (lf 14564368537)) (lf 14020088509751603462204)) (node (node (lf 810731505810817156) (lf 12886392886) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953567420) (lf 1098994318561935396) (lf 12953567420) (lf 12953567420)) (node (lf 1925315) (lf 846766893926121508) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 127005875364007) (lf 918821191845249054) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560262142083443753096) (lf 104459175182392) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501005) (lf 1062952873400696888) (lf 8389501005) (lf 8389501005)) (lf 3440987))) (node (node (node (lf 7231862348606289805445) (lf 12885450810) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 133053122240658) (lf 1135023662652194900) (lf 133053122240658) (lf 133053122240658)) (node (lf 102762974726248130400632900) (lf 6936714436824497684488) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114800375)) (node (node (lf 96216999387275) (lf 100066161770526) (lf 96216999387275) (lf 96216999387275)) (node (lf 66524279119897) (lf 122605076414478) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810643) (lf 7674584206371291693076) (lf 1810643) (lf 1810643)) (lf 9445872513899808129212)) (node (node (lf 10671546503) (lf 16912449594) (lf 10671546503) (lf 10671546503)) (node (lf 112713432342661) (lf 950373881725190182) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 1153035864822644772) (lf 16443613413) (lf 16443613413)) (lf 3277107)) (node (node (lf 860197) (lf 1116992774823936054) (lf 860197) (lf 860197)) (node (lf 51132458639373) (lf 17181597752) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735119) (lf 140753058463800) (lf 8523735119) (lf 8523735119)) (lf 3375473))) (node (node (node (lf 4899151881) (lf 1573008) (lf 4899151881) (lf 4899151881)) (node (lf 64325255864357) (lf 74772361183240) (lf 64325255864357) (lf 64325255864357)) (node (lf 974931) (lf 846751500763332616) (lf 974931) (lf 974931)) (lf 13872496543862660726840)) (node (node (lf 79724190736521) (lf 13423181896) (lf 79724190736521) (lf 79724190736521)) (node (lf 1423205656064114740) (lf 122605479067668) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 6510321741) (lf 882786895388934164) (lf 6510321741) (lf 6510321741)) (lf 9445881521099197104318)) (node (node (lf 118757524684936) (lf 139651399532616) (lf 118757524684936) (lf 118757524684936)) (node (lf 13893165191) (lf 950363986388828202) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 1153035864956862502) (lf 16577781927) (lf 16577781927)) (lf 3522875)) (node (node (lf 128654538801323) (lf 113261375389774) (lf 128654538801323) (lf 128654538801323)) (node (lf 8707854107422429315212) (lf 1062965523287736382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893009) (lf 8781713131959281877052) (lf 893009) (lf 893009)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 13087719478) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 1135007169977778230) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 140753059438696) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 112434528969722038816768052) (lf 1153055660595642472) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403045515) (lf 98966247473176) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675319574676) (lf 1099000913752653832) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288981) (lf 9002947931467330224136) (lf 6510288981) (lf 6510288981)) (lf 17114816755)) (node (node (lf 46732801155093) (lf 100067638165556) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117039) (lf 122606552809508) (lf 140200686117039) (lf 140200686117039)) (node (lf 827427) (lf 8560036937906308562980) (lf 827427) (lf 827427)) (lf 3227913)) (node (node (lf 417827) (lf 918828892587393054) (lf 417827) (lf 417827)) (node (lf 114912455598217) (lf 1044951123972915250) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181262891) (lf 1153024870645727282) (lf 7181262891) (lf 7181262891)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 138551552737404) (lf 4630683653) (lf 4630683653)) (node (lf 92484965266054652776169490) (lf 116561118232660) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912724066449) (lf 639585917635510280) (lf 114912724066449) (lf 114912724066449)) (lf 139104664330421)) (node (node (lf 95117487743109) (lf 1116987275789402136) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107989974220161190) (lf 950373879980359692) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117012018828214424) (lf 1153024868095590412) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 139105067245757)) (node (node (lf 954862087049461892) (lf 116560447045686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17181450428) (lf 950352991003951142) (lf 17181450428) (lf 17181450428)) (node (lf 7047258181) (lf 1062939679261130788) (lf 7047258181) (lf 7047258181)) (lf 3440927)) (node (node (lf 126455515504774) (lf 112161729380410) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893214411) (lf 122608700391480) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 1062953972912341048) (lf 130307900154029) (lf 130307900154029)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 954875284275494988) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 950336496316022792) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771093) (lf 1153011673687425032) (lf 134704738771093) (lf 134704738771093)) (lf 16577880247)) (node (node (lf 113809185431687) (lf 112160789856286) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638710399019) (lf 1044957718626762766) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827019) (lf 6567806583544469602324) (lf 1827019) (lf 1827019)) (lf 14093884496544902529118)) (node (node (lf 1253401) (lf 13825998926) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 1062965521677123622) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 846767993437749286) (lf 16443547813) (lf 16443547813)) (lf 3506485)) (node (node (lf 466953) (lf 11677728826) (lf 466953) (lf 466953)) (node (lf 100344827939109294114897932) (lf 950373883201585212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144045712696983758) (lf 140753461166136) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3178869))) (node (node (node (lf 110511187370119) (lf 14228258900) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325524299797) (lf 950362884595482632) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777875) (lf 1044909887320424456) (lf 1777875) (lf 1777875)) (lf 141303956283625)) (node (node (lf 79724123619464) (lf 1409120) (lf 79724123619464) (lf 79724123619464)) (node (lf 139101174472885) (lf 950367283447365652) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389369933) (lf 1098959680723943444) (lf 8389369933) (lf 8389369933)) (lf 141304359002305)) (node (node (lf 10671579283) (lf 136353133035596) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874309) (lf 950373881993625642) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 1062942977796014122) (lf 8121032777) (lf 8121032777)) (lf 3309885)) (node (node (lf 103915460059301) (lf 1144050656471924856) (lf 103915460059301) (lf 103915460059301)) (node (lf 43435743043599) (lf 1044951125180874820) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 1153035866567475262) (lf 7852679219) (lf 7852679219)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 13691805772) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 12885688378) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 1099008066416705644) (lf 53331750412365) (lf 53331750412365)) (lf 136905641320661)) (node (node (lf 13624500363) (lf 109961363914776) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 950340894631034892) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 6124985642184786214924) (lf 6510288969) (lf 6510288969)) (lf 68727732084797)) (node (node (lf 10182981059645284720644) (lf 112162266251316) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 140200551833759) (lf 1004410480049553444) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 6936777502612443775012) (lf 1892581) (lf 1892581)) (lf 3293453)) (node (node (lf 125906229502117) (lf 105564794503198) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668971721) (lf 1071972721737187378) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 8781695112063214223410) (lf 15906726059) (lf 15906726059)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 109964250431560) (lf 11074084997) (lf 11074084997)) (node (lf 100617462112403) (lf 918844281589432392) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728595) (lf 6567707497755597504520) (lf 1728595) (lf 1728595)) (lf 9150688575524852891828)) (node (node (lf 918813498284261508) (lf 1116998270905679896) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3825655861) (lf 1071972719187050508) (lf 3825655861) (lf 3825655861)) (node (lf 761883) (lf 936826793187803150) (lf 761883) (lf 761883)) (lf 141304224653533)) (node (node (lf 3691192343) (lf 139650191573046) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 116009617260582) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 7674692301558441803812) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 3825524773) (lf 98967723917364) (lf 3825524773) (lf 3825524773)) (node (lf 13893197963) (lf 127557509644344) (lf 13893197963) (lf 13893197963)) (node (lf 139104127393965) (lf 1044949469739221048) (lf 139104127393965) (lf 139104127393965)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 10201727000) (lf 10134610055) (lf 10134610055)) (node (lf 64325524299827) (lf 950349690455752712) (lf 64325524299827) (lf 64325524299827)) (node (lf 8117540287063797563540) (lf 8560036922513145774088) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9372063017957968363702)) (node (node (lf 96217938911371) (lf 136350046027806) (lf 96217938911371) (lf 96217938911371)) (node (lf 34638576115755) (lf 950349691261059092) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 6936777493816350752788) (lf 2056403) (lf 2056403)) (lf 115457101795695841518534718)) (node (node (lf 3825410057) (lf 16913006716) (lf 3825410057) (lf 3825410057)) (node (lf 8412670172895966150788) (lf 1098994318696153126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1071947978161717286) (lf 7449927719) (lf 7449927719)) (lf 3424567)) (node (node (lf 1400875) (lf 138551351427196) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1062972120223285308) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712428351662) (lf 1153029269363392572) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 17046831230) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915996995749) (lf 950367282642059272) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777815) (lf 140746615619592) (lf 1777815) (lf 1777815)) (lf 1153058410315284712)) (node (node (lf 114358941237384) (lf 12081020980) (lf 114358941237384) (lf 114358941237384)) (node (lf 138551351550132) (lf 1044957719029415956) (lf 138551351550132) (lf 138551351550132)) (node (lf 138553297895628) (lf 9002947938064399990804) (lf 138553297895628) (lf 138553297895628)) (lf 1157564759124410560)) (node (node (lf 4228112399) (lf 136353267253326) (lf 4228112399) (lf 4228112399)) (node (lf 99135754527527676485877828) (lf 1062972119015325738) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 1153024870108856362) (lf 136904835915977) (lf 136904835915977)) (lf 3178821)) (node (node (lf 130304812884139) (lf 954862083492184116) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465358) (lf 1044951125986181200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 1153051260133146692) (lf 16443662515) (lf 16443662515)) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 786499) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 136347495694394) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223439) (lf 1099009165928333422) (lf 6510223439) (lf 6510223439)) (lf 139104933028069)) (node (node (lf 1207006482449645572) (lf 10201333784) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407855638) (lf 950352989259120652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 6567779557548658819084) (lf 5973286937) (lf 5973286937)) (lf 14020088513050675347548)) (node (node (lf 99516071190661) (lf 136351522422836) (lf 99516071190661) (lf 99516071190661)) (node (lf 1144019871287656606) (lf 1044957720103157796) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925351) (lf 8707664933691781955620) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 125356406513796) (lf 810734800788160542) (lf 125356406513796) (lf 125356406513796)) (node (lf 7969930299079227113608) (lf 140751649783858) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 1153051258925187122) (lf 16846250155) (lf 16846250155)) (lf 3473751))) (node (node (node (lf 13221601413) (lf 107214464090164) (lf 13221601413) (lf 13221601413)) (node (lf 100067639189650) (lf 9150539935839179931724) (lf 100067639189650) (lf 100067639189650)) (node (lf 1990867) (lf 9002677715489687502856) (lf 1990867) (lf 1990867)) (lf 8523817079)) (node (node (lf 1171471) (lf 1116976278525444120) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 950340894765252622) (lf 8120639543) (lf 8120639543)) (node (lf 614427) (lf 6567779561946705330196) (lf 614427) (lf 614427)) (lf 139104664395965)) (node (node (lf 10268893319) (lf 13825065018) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115941660810297348) (lf 950363986120392742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1153024869706203172) (lf 15906709733) (lf 15906709733)) (lf 3309867)) (node (node (lf 860199) (lf 105565331505206) (lf 860199) (lf 860199)) (node (lf 42336231399437) (lf 130856044576824) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930401964) (lf 140751447654456) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3244397))) (node (node (node (lf 13356032135) (lf 1425552) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286629) (lf 950352988990685192) (lf 33538930286629) (lf 33538930286629)) (node (lf 729171) (lf 7674611221371986198536) (lf 729171) (lf 729171)) (lf 66528305946681)) (node (node (lf 113811198828687) (lf 12081004596) (lf 113811198828687) (lf 113811198828687)) (node (lf 94905178124557991190806554) (lf 950352989795991572) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056347) (lf 9002812830075578630164) (lf 2056347) (lf 2056347)) (lf 141304358887615)) (node (node (lf 84122707067016) (lf 116561655005256) (lf 84122707067016) (lf 84122707067016)) (node (lf 13893181639) (lf 950357389318963242) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 8707709970787567370278) (lf 15638257831) (lf 15638257831)) (lf 3227961)) (node (node (lf 10994736881380117200906) (lf 109962840506440) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854109071898132676) (lf 140752455172156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909417) (lf 1153035866433257532) (lf 909417) (lf 909417)) (lf 3473785))) (node (node (node (lf 1138699) (lf 109964048859208) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 1004417075240370184) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827015) (lf 8707709954294892953608) (lf 1827015) (lf 1827015)) (lf 1153058410180968664)) (node (node (lf 10403094675) (lf 13423198280) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148511) (lf 1098994317488193556) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 9003056024455457079316) (lf 778271) (lf 778271)) (lf 141304157634752)) (node (node (lf 999903581552459926) (lf 138552693194836) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99135754527527676485861384) (lf 116010422566962) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108541542600) (lf 855781789896474674) (lf 128108541542600) (lf 128108541542600)) (lf 3408201)) (node (node (lf 130303739076749) (lf 1135007169977466934) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 140751650029648) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 8781713142954398154832) (lf 2007157) (lf 2007157)) (lf 3539327))))) (node (node (node (node (node (lf 155659) (lf 1597612) (lf 155659) (lf 155659)) (node (lf 1062952877763674252) (lf 918834385984782390) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092566125297862) (lf 1099005866588143720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329300565) (lf 9003074085033454960744) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10403029131) (lf 86871619387416) (lf 10403029131) (lf 10403029131)) (node (lf 134702322458773) (lf 1071972718918615048) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 8560226073697495678984) (lf 2023575) (lf 2023575)) (lf 17114833147)) (node (node (lf 1220629) (lf 16644423800) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 950357388916310052) (lf 106115691372703) (lf 106115691372703)) (node (lf 876645) (lf 747687701855387684) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 303139) (lf 138555109113976) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 950367285460631602) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 140749434191922) (lf 7449976939) (lf 7449976939)) (lf 3359055))) (node (node (node (lf 2483134469) (lf 878301993499017246) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 112163071721548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858317001) (lf 630578718380752904) (lf 114912858317001) (lf 114912858317001)) (lf 136905641074869)) (node (node (lf 95117487743115) (lf 900814493675225112) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015642742935) (lf 122604942196748) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 9002812825677532119052) (lf 16711885001) (lf 16711885001)) (lf 141304224768237)) (node (node (lf 954846693886673028) (lf 109963377180726) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140750441922748) (lf 1099000915631702052) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 855774093315080228) (lf 1990851) (lf 1990851)) (lf 3490073)) (node (node (lf 127005338427527) (lf 1116979577060327454) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 116011227922488) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 1098981670956531768) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490139))) (node (node (node (lf 1105927) (lf 13087014970) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 9298276022413756923988) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 7674584199774221926408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130791)) (node (node (lf 113809185431691) (lf 10603675678) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639513) (lf 950362884998135822) (lf 8120639513) (lf 8120639513)) (node (lf 1810635) (lf 9002749779680795328532) (lf 1810635) (lf 1810635)) (lf 9335178535360133824700)) (node (node (lf 12282224791) (lf 17046683706) (lf 12282224791) (lf 12282224791)) (node (lf 125908377215173) (lf 1004417077253636134) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1153049058962374692) (lf 15906676933) (lf 15906676933)) (lf 3309875)) (node (node (lf 3825508361) (lf 1144014372588208182) (lf 3825508361) (lf 3825508361)) (node (lf 59928551661581) (lf 17181696056) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 1071986461069115448) (lf 140203773485231) (lf 140203773485231)) (lf 3457393))) (node (node (node (lf 9740205143286557491204) (lf 13422952520) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864341) (lf 116007603994632) (lf 64325255864341) (lf 64325255864341)) (node (lf 974919) (lf 855758700152291336) (lf 974919) (lf 974919)) (lf 13872496542763149099064)) (node (node (lf 114908697059469) (lf 13691617356) (lf 114908697059469) (lf 114908697059469)) (node (lf 1423205656064114740) (lf 950362885400789012) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 8389402717) (lf 936830091722686484) (lf 8389402717) (lf 8389402717)) (lf 9445881518900173848766)) (node (node (lf 118757524668552) (lf 113263388508236) (lf 118757524668552) (lf 118757524668552)) (node (lf 15503777927) (lf 1004407181917274154) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 801734195918815274) (lf 15503777959) (lf 15503777959)) (lf 3178813)) (node (node (lf 1053937981860438154) (lf 1117005968963469390) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854109071898083468) (lf 1071972722542493758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 860241) (lf 1153051259596275772) (lf 860241) (lf 860241)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 1597498) (lf 1204357) (lf 1204357)) (node (lf 131403384971431) (lf 112163071557690) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 1071986467847127148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 1153052362329145452) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11476787339) (lf 100065759117336) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 140746615840776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 1153035862943596552) (lf 5973385289) (lf 5973385289)) (lf 17114816747)) (node (node (lf 10182836929063844724740) (lf 12080070708) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200686117023) (lf 950362886474530852) (lf 140200686117023) (lf 140200686117023)) (node (lf 942187) (lf 8781397866791225835556) (lf 942187) (lf 942187)) (lf 3178765)) (node (node (lf 1351717) (lf 810743601041932318) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 1044957721042681906) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 8707718984583891894322) (lf 16040960235) (lf 16040960235)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 107214464729140) (lf 4630814725) (lf 4630814725)) (node (lf 92487031319406406334308386) (lf 1117009268706312276) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912791199944) (lf 7674485120582419595272) (lf 114912791199944) (lf 114912791199944)) (lf 9298276040563618513108)) (node (node (lf 112709673787525) (lf 105564794454040) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974220161174) (lf 1044951121422778380) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761939) (lf 1153049057351761932) (lf 761939) (lf 761939)) (lf 139105067180221)) (node (node (lf 954862087250813060) (lf 12214599734) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 565315) (lf 1004396186532397094) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1071946878650089508) (lf 7047258149) (lf 7047258149)) (lf 3490079)) (node (node (lf 126456052375686) (lf 1117002670294368328) (lf 126456052375686) (lf 126456052375686)) (node (lf 15772262603) (lf 116012436029496) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1098982770468175928) (lf 139104127590605) (lf 139104127590605)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 136352529055840) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864371) (lf 1004379691844468744) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 747672308692598792) (lf 121510330671253) (lf 121510330671253)) (lf 17114783975)) (node (node (lf 96217938927759) (lf 113260301500446) (lf 96217938927759) (lf 96217938927759)) (node (lf 33539064487979) (lf 1062972117136277518) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056415) (lf 765693304271880212) (lf 2056415) (lf 2056415)) (lf 14093884496544902398014)) (node (node (lf 1677893641) (lf 14228652116) (lf 1677893641) (lf 1677893641)) (node (lf 7822338331541218279556) (lf 1062972118746890278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 855775192826708006) (lf 15369543845) (lf 15369543845)) (lf 3522869)) (node (node (lf 860217) (lf 136351119769658) (lf 860217) (lf 860217)) (node (lf 130305886871693) (lf 1044951124644003900) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983726) (lf 140753863868472) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3228021))) (node (node (node (lf 84122371432581) (lf 1179744) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987297813) (lf 1004406080123928584) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827033) (lf 1062924286098341896) (lf 1827033) (lf 1827033)) (lf 136905641238745)) (node (node (lf 936828446616682632) (lf 16644407416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 139101174472877) (lf 1004410478975811604) (lf 139101174472877) (lf 139101174472877)) (node (lf 14832804045) (lf 140747420925972) (lf 14832804045) (lf 14832804045)) (lf 141304358969537)) (node (node (lf 10671579275) (lf 139651667968076) (lf 10671579275) (lf 10671579275)) (node (lf 44535120437257) (lf 1044951123436044330) (lf 44535120437257) (lf 44535120437257)) (node (lf 991337) (lf 1098971775351849002) (lf 991337) (lf 991337)) (lf 3326269)) (node (node (lf 95119232770189) (lf 819754094670823476) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556239) (lf 1062965523690389572) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986896947) (lf 9003056047545201262654) (lf 7986896947) (lf 7986896947)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 13826023502) (lf 1597575) (lf 1597575)) (node (lf 105015105872015) (lf 136352327729210) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 140753327775852) (lf 5436465229) (lf 5436465229)) (lf 136905641320629)) (node (node (lf 7453250302387237781643) (lf 112160387203096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930803) (lf 1004384090159480844) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 6567707499954620760076) (lf 8120967257) (lf 8120967257)) (lf 68727329366077)) (node (node (lf 99516071190675) (lf 113261777895476) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200551768223) (lf 950373881590972452) (lf 140200551768223) (lf 140200551768223)) (node (lf 1925349) (lf 7010564478907416199204) (lf 1925349) (lf 1925349)) (lf 3326221)) (node (node (lf 98967590576260) (lf 95668115603486) (lf 98967590576260) (lf 98967590576260)) (node (lf 128107132035209) (lf 1071979318806954034) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 9003056040948131495986) (lf 16846282987) (lf 16846282987)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 113262785314894) (lf 13221568645) (lf 13221568645)) (node (lf 133602945179827) (lf 927851480844189768) (lf 133602945179827) (lf 133602945179827)) (node (lf 696403) (lf 666607515399782408) (lf 696403) (lf 696403)) (lf 9298262528114529304756)) (node (node (lf 918828891648401546) (lf 954846690329395224) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339772813337) (lf 1071979316256817164) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 1044913185855307790) (lf 680011) (lf 680011)) (lf 141304224653501)) (node (node (lf 3691241495) (lf 1572922) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 122606687027238) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 8560136017098110894116) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 2617548809) (lf 900818893198131252) (lf 2617548809) (lf 2617548809)) (node (lf 15772246155) (lf 127558314950712) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598604) (lf 1062963868517138488) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 94568201715736) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 1004392885984198664) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 8781397851398063046664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 113811198697611) (lf 138549069316126) (lf 113811198697611) (lf 113811198697611)) (node (lf 32439015923739) (lf 1004392886789505044) (lf 32439015923739) (lf 32439015923739)) (node (lf 1728667) (lf 7010564470111323176980) (lf 1728667) (lf 1728667)) (lf 141304358985967)) (node (node (lf 84628054252196339615170568) (lf 17047224446) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630279) (lf 1099000915765919782) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1098969576328593446) (lf 16040927463) (lf 16040927463)) (lf 3506487)) (node (node (lf 1342104577679573002) (lf 139650863054974) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130306155323533) (lf 1071972722408276028) (lf 130306155323533) (lf 130306155323533)) (node (lf 9372022478413690945710) (lf 8560226102284798001212) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3408249))) (node (node (node (lf 684626317392527492) (lf 112161729937484) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915996995733) (lf 936823494854443016) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728711) (lf 7231970428395444469768) (lf 1728711) (lf 1728711)) (lf 1153058410315284696)) (node (node (lf 114358941221000) (lf 12215238710) (lf 114358941221000) (lf 114358941221000)) (node (lf 138551351550124) (lf 1062965520469164052) (lf 138551351550124) (lf 138551351550124)) (node (lf 794719) (lf 1153035863748902932) (lf 794719) (lf 794719)) (lf 1157564759124410560)) (node (node (lf 86441664369572064459407374) (lf 139651802185806) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135164195684672269221896) (lf 1071979318270083114) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835899593) (lf 1153049059365027882) (lf 136904835899593) (lf 136904835899593)) (lf 3227973)) (node (node (lf 130303739125901) (lf 1116991671688233012) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 1062965524495695952) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 8707908152260916215888) (lf 16577880243) (lf 16577880243)) (lf 3441023)))) (node (node (node (node (lf 873778601320824964) (lf 1597536) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 855780147877691534) (lf 927851487286640712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 140753461993582) (lf 53331750395977) (lf 53331750395977)) (lf 139104933028053)) (node (node (lf 1207006482449645572) (lf 136349643374616) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407757334) (lf 1004396184787566604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 9002749775282748817420) (lf 8120901657) (lf 8120901657)) (lf 14020088513050675347516)) (node (node (lf 117108257235077) (lf 138550545711156) (lf 117108257235077) (lf 117108257235077)) (node (lf 1144019871287591070) (lf 1062965521542905892) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1990887) (lf 8781451909986754379812) (lf 1990887) (lf 1990887)) (lf 3227925)) (node (node (lf 1026919682631049348) (lf 864791194616905758) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8560226109437932765320) (lf 140752455090226) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 1153055656971763762) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 900827140072210486) (lf 11074183301) (lf 11074183301)) (node (lf 133053122248883) (lf 9298113888429124780108) (lf 133053122248883) (lf 133053122248883)) (node (lf 1728659) (lf 6125057697579801018376) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 1215988393071165446) (lf 11544018974) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 66524279136281) (lf 1004392886386851854) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 738671706507608084) (lf 1007643) (lf 1007643)) (lf 9445872513900345131228)) (node (node (lf 12282175639) (lf 14227767354) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115943859833552900) (lf 1004407181648838694) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 8560145024297365651492) (lf 16443580645) (lf 16443580645)) (lf 3326251)) (node (node (lf 3825524745) (lf 900819992709759030) (lf 3825524745) (lf 3825524745)) (node (lf 59928820162629) (lf 130856849883192) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 1062977062656868408) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3260781))) (node (node (node (lf 7305658333200028598407) (lf 12080775220) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286613) (lf 1004396184519131144) (lf 33538930286613) (lf 33538930286613)) (node (lf 729159) (lf 801715504221143048) (lf 729159) (lf 729159)) (lf 13872496543863466164312)) (node (node (lf 6420178585566483398790) (lf 12215222326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548349) (lf 1004396185324437524) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1153019371074240532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204578824383)) (node (node (lf 972861642219094152) (lf 13422559304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503794375) (lf 116009885696042) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 8781496947082539794470) (lf 16577847527) (lf 16577847527)) (lf 3359035)) (node (node (lf 96218878664843) (lf 1117002670428586056) (lf 96218878664843) (lf 96218878664843)) (node (lf 8117504253868195217548) (lf 936853181668393022) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909393) (lf 8707908141265799938108) (lf 909393) (lf 909393)) (lf 3506553))) (node (node (node (lf 1006739467) (lf 112163072114764) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 1044951121154342920) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023647) (lf 8781496930589865377800) (lf 2023647) (lf 2023647)) (lf 2056315)) (node (node (lf 12013707411) (lf 13691633740) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 950350791846445092) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 8781713109969049321492) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 999903581552459918) (lf 139652204838996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455614661) (lf 122607492333618) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117020816129425608) (lf 936846584397103154) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424585)) (node (node (lf 130304812884109) (lf 105565330866230) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717255) (lf 1062977069569114216) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329415253) (lf 1153051260938453072) (lf 68727329415253) (lf 68727329415253)) (lf 1597584))))))
set_option maxRecDepth 524288 in
private def p29662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c740cc803f05190b960c6808b022631e42c381f105ca3172298c05d0911022e0458e8f00860cc40898c790f82323464486971ce214c43908c290b0e182c1dd835508821efc13d8c610bda183c3e787030ed20ba23e6c6dd0b9d1efe2208c8d0d2e14c461d802505d21da4381871f0f9e045416386108c17044c63c87c1191a322434b8e710a62161c17487690ed61c0c38287cf0f7e169c287860a8117044c63c87c1191a322473885310e4230a42c38c85065e00a41e387cd187600fc0ce827b18c217b4617833b06d6178c0458c871917155c2be4c2f8f8232340898c7919121a5c29885870ef21c143e8860b8c16178c0458657190e26ae2ab857a8f9b0f1c014832f0d2e14c422182e9067e39543b44721822631e43e08c8d0b0e00ec38e81ef03fa3174644818b0d2e39c40ce8721187609ec63082e5859e39cc73282e48eeb1f8c3b34721822631e401d871d03fa1f046468c890d2e39c429881ef18ba16242c387210882110c642833106aa0eec2d387bf0e0a1dac174472180761c740fe8e7103de31740e781b9190e314c2ae87c1191a044c63c8c890d2e14c42c4818b0b0e022c2bd86570c221f3437f87371ce6076c1668083190630bc10c8e7a8e3b39340cd411398d6044c01d81f90336150c0e78c8682273924635827518c20a0461d87c1191a161c61480251d0e394c642832f0a6e110c088833f02260f1c64485490b2a16fe0cd800d03d1044e6148e871ca632143e08c8d1c920a0461d80250886161c13a8c6118d603e462e85bf0a92066c00587210dfe1c740894721810239241408c3b04ea318407c87c1191a17b40c68c6b0b0e1cdc3a08e6d03b608c4735858b0532320c6458c530ac608640d6411181f217b40c687750ef21bfc38287410e421f4408882308b7f32146148c8907c20f1c2df89ab011606e410d8c529d0f39241408c3b004a09d463080f90f8232342f6818d18d6161c0f681fb0326065462e8c890b12020429881db0e6e1ce437f87030e1e1c743e687430462027c1dd83c7190a0cc41aa84410223183415f81109c9339347244e81807607e40cb4e498f8232347478c850a6e0cbc0cc819d03da07e40fd8021007e31746148c891876062c0408589078e110c0ed833f0e6e1f8c3ba47c18a9a1f047248c79050607b40cc4e498f82153472481f11d0d39ee02b81ac9cf3023c2ea4e77835206ac009851d03d539263e0854d0b0e394c0cc819b050e09f40068021007630ec6358c611c9230a464282cb03d2078c6418595042232241f08e8a9c93063407c82e30ece1da437f87030e821c7c73482bb021d1f062a6858718ba062c3e08199033609f4141803b18c231e461482cf1ccd1f062a68e8718ba15340fd8c790f820b3c630827d1c96003c0ce47c183fa30a40fd8c7918ba062c7338587848e392473c87c11c9a06740078587191a3a2472581f103f6318462e82cf18f1161e1238e4d033a00fc61d803b185200843e08e8f190a39241368c7903da07ec62e8c890b0e02041e381db1c8f396c7234e4d8a9239c23e0c2470332152473b47098e121f02724c2470316063462e8c6118d639240f68c7904be098461d8e4d191939260c68c61048e392461d803f01fe3a0273cc2471cf615240cc819d03f600fc63c8e79187539ee1238e8f190a32247448c8d0b0e39dc73d8c5d1ce20674010803b185202041e38e471cb60772738cc890a8639c2747c0430a9e0672746c531065e00a41e3833f0c12169a73bce89191a091c0cb803f1cee30ea2c3ce89191a322412385850b0e16246458c5d1cf6394c0cb8c85001a00ec0f38c2907c20854745c3c70b7d39ee0f68e7a9d131534743cc890bc6022c6438c8f0f77155c336857a8a27144c38487ba9d0b00fc741c54d033d15861998059080a15841b44e81833e14641214e7b9cf631e273fc5b71cfb16442c984de9cf709846354e7984be31aa724c2471c9139de1338c6a9ceb17d43184e739cda0764614858903fa3222738c5e3190d39be359866d0c6139b604081d69cd70b3416a8c6104ea31e2734c0f904591d1638287449ccf020417181d71ccb396c3b34e639cb61c3a730c3310086153c1a84e5f8662010c2a783529cbb128c22c4e5b8fc61cda72cc18d000a011c1188295035d0f9e252816487c30f9c26383e08e2b1ea438a4e578e2239563e987769ca7010c2a7819a9ca31f4c3994e4f8a6a00ac0c84e4d81fe392e2fa82429c9331ac126826718c232342a685f50486003c0cf4e478e1e028a3dcc7030f72144a2dfc0f110ed16f62de85170b7d1ca63f987288af315042bc4e458a8e1afa721c5f504fa18d2720c2bd058e22ca71fc09509bd38f604787818b2a07aa2ebc5630b1e175a2c1c7c90f0116062c185150b0138ee1078e369c730e3c1c084889c6f166c2e84e359c3a060c1d2c16f003d0e7e1d28471073d38ce19884510a960d522ccc6db0df5165e2cc859709bd38c625481629c5f12a40b24e2d8f5a38ae3f4878e9c531fa43d64e278b4a2832712c3b5081d388e09081629c4313fc1ae83ad084e10222eac59b03d5174e2ea851d0ba5387e255816482cf1cbc3da87fa82bb059c23a815c9c3b05040b681828b5316a42d785289c3716ac2d885289c3308ac14e4e17893e0afc331408b9916176c6444087810e022c26f4e1581fe0902709c0390169) (ReplayFast.packedGroup 6 0x59408c8f009d4b140c7524f5f866e0e723bbc38709111a6634c87769ebb01d47adc13b1c5d1e563ca87ec9eb3150c2be4f57827e058a7aac0c30192007a7a9c39f073a14fc2ad857a9ea3125c3f386a09e9f04847844f4d88323cd2345c68b0d1214a27a5c4cb09ba1b1a3bfc7db0efd3d2633287d50fe31fcc27d87f10d9d1d0e3e987429e8f3a4c3324f458c923d0e31086769e831a1427d82ff0c821b3a79fc6490cf53cf631086749d7b17a41f885a31d793cee15e8f398c7e1992776c4a51dd93cde057801e888f10dc2234f3586b20dea76cc4a31db13cce33d855b09113cc63758f2f8c8a19da796c33906e91c1e00487a90e0d3bb63168eec9e5714f42944457887213c422b4f29890a057a3cac7b50f291e1e3f987869e4f3a843e24ed988723b62760c4391d8139c621c8e709e4b0d0c1f047c78f921f1a791c475090e19da790c4f30d7d3c7e2b7866488a70d1c2294f1d8a021bac32286e28c2310e4278862d0c213b6630f8ed89e37148400f4eed887213c47764f198276140c0bd816502c2030c08b8f009e2f10e477647e78cc60ab615687e69e2b3c0c3314f138246046c00f4f1189e21b1a787c4db07c90ab63f487d685570aac24382ac9e1b1a0c3018f0b85c21a8276fcedf0cbd3bc63288ef09e1304fc783c4a502c13bc628086ed1de13aa626584c31d513c1603a8e2e9e0738ac3eb4f0180de01a400f4eff895205823a9c2d90ea61d863f487609dfb10dc19c84449df71a0474f47518fe61d4277cc5c71de91c0e38187509def3a843ea479786b21fcc3cb846a9deb192c327852888af129422b4ef38ff21e363e4878c9de31a1c3714e198c7e0ae470c4eef85da0cb2776c12108ad3bae24d8ee98ada1992773c495084a1412772c0d11c413b8e2ae857c9dc3021c00f4edf88ce0dea76ec6490ced3b6e28183071d5639cc0b6801e9db313c422b4ed781a6388276ac117003d3b4e18882ae9da301d42be4ecf853a1d563ed87548e4b1f6c3924ecd8c8e190c29447cf8fa61f3a765c501061e1b8c26e817c9d931a3c34685289d8f10f434685fa9cbb10e472e4ec5887213bc22b4ec38872115a760c34108a53afe21483ad07bd3af61d383e49d7710e422947b38f6a1eca642c58f19093ae607f823c9d6f155c75ac53d0af93ace2e385c90a513ac630b86250a510c9e377830f064d3abe25581609d5b0adc14e4eab8a060c1c754c14702f93a9e2558e989d4b05bc061817a8eb31dcc3ac4ea38f563a863f987f09d3f13ec32083030d9d1e463f487e68f1f1e4435087db0fd509ce11582728efb0df43c787e90ef93a76255813b02c13a6e2ab86e09c5338a43f34e99827e058274bc4390c46165c2944e958c261874294472f8f6a1cba749c7b30f6a1f7a748c13f0ca20aba745c6810d413a2632286271d0f128c33b4e7382de05f2738c4ef06821152735c5670aca12222e7c59b0b9d1cde2b387369ccb148c08182429c9b1474724c051035938ce0f085288e4f1ed43934c8f8a7a15ea646c53f0af532262a08e390afd321629e85ba9907158c0d5473380ae06a20fbc595011207dc0f440bb8126137a05bc0b7001a02ea360c6c10e653186253848898bb12ac0b14c538d6e0bda61dc48702c530be2a586309853162c04181da8f870154244476b8f861daa13fc0ff04fe392a53ec32f078e0cfa1e7c3cf07b6137a53dc35f074529e6461888d14ef061448d47e381fe1f4601c81248f9b0d8400f47c1865e110c19e47bf830e020c0eb87390fa61ccc0c841b18a3a148c0d8801504891ef600980190362147c122477980fe026a3bac4a109111d0629f857c88a30104228812c8e6f01740d74721808238ca33ec5f5047d19d633a84730cf91c760c582cd1ccd1c2e023801e8e0b148c12147038fe61f520f2c59b03c91bfe2ab87cc8d93062414c822e8d831f4c3b4459d8b3a137a34cc7d30f790d5619883d906a91a56197853708860cfa308c4a108ad161e3f187408117022c635452b89b20f8a286c7430fa61ce20ccc7750e81044e36084c90d91022e0898c790f8232342c38a7914fa1c84614808b0a92066428385090a1a14ac29b8c87190a394c74781f118ba02040ed87370e721bfc381870f0e861a5461d827b18c20b3c1178c8f052a0a643088c528d2b30a432dc0810bd7009404d419994f2161c3e08c8d033200fc61d8043190a110c0e78c87022631e419780210022323c045854914fa06e462986110aba15f42bd836b0cae0cf43bb877902221c0c3828c610ed21f4415082e30c1a320c2f582cd0a52165462e4199822631e404585490b0e1c740ce81f118ba062c0cc827b18c20b3c73987370dfe1d9c17146118aba06bc2bd805b00ba19c4335848883331c84614808b0e3a07c462e80810316044c63c85871876009473382d10332076c172c7370dfe1c3c04d4199822631e43e08c8d03321a6434a808b0b4629ec53b858b0b1a13043d0870b0f8a073c2f44199811615243908c29022631e43e08c8d0b0e0664172871d033a07c413d8c5d1876062c040802505d21d9c3b4876b0dfe1c0c38287370f9e1c4c0ed80a30a1e0eec307844108863214305c33106a90b960898c790f8232342c38021008600fc6428c3b065e110c17487690e061ddc3e7833d0c220dac32b865b0b02321a0ccc08b0a92044c3e08c6105ca)) (q (ReplayFast.packedGroup 6 0x3a8c28243958922127c45b4385872a0e1424450698ab615642444a4389c611223bec4210ef922e645c84991485419e78184488d831b0417450658c8204be0978504a0c715240fe819ea0c303440bd505f8a06140419048798c7a18fc43c505d89c63c5282dc1351c31416660c86971845415e19c84469edf180c3408f6f0d9d415633187fd9d2614123f0c08303ad1d663ac87fc8e9f1d3c3f0505385fe3862139c2e104e5414677b8f40a09f3a847a047e78fce3c32826c6411d9f3b3c3fb47f1827e38ba097c7f10f5504a6097800f0251412e7f783f6a093180433150478f221a82822c08f003d079e04481e6a0870cd426f4fdd8c063f72820c54d0c5d40fe3048f0aa07b19243778f2f061219ec37186e70c4a40ee2ab8ec8a073068c00f50378aae14fc29450358a8a40ce2c78528a0630c343714f2f8dde3cba785c6831e151766340863d0d3a197c2ec86cca05f395c19d502d858e15bc333502b9caa0cea814cec31d761afc08f90278a8e0d42812c3690911408e3f2869c888b1114781865ea0431a0c3bd501f8efe1e6c1bd8131202940763cc87dea03719043cd87f68fdf0b643b287eea0330ec41f245f38be618c280bc2b90cc540560308164a0270d742035011827e0592807cea50fb53e162778ec508aa17f419b8f84a01b085471b500b80ea057261dc473187540261ac8f7c9f53138c246841f06723ea2803c0cd003d03661a9854707c5035606a80d9003d40162b98f3aa0073f4436350018c8a19ea7ffc0bd1ea13ff637586871ff719143704ff99dbe3fde083806102b93ca62388f289feb19047d14edf8efe1e7c76f4ff38a9e182a7f8c48702c93fbe3c687b09fdb04ec0b24feb882a3df27f4c643047d3f9e1ce8337088d3f962e485c71d293f8e2c785ba9fc30cdc2fe8eba9fbf0c540be4fdd858a198a7edc78d0ff21b4a3bec33909d21df42234f159e2a11227ecc03d06a11e563ca869c9de70fc477986cc9faf1ebc3bf837c9fab1dfc1bd4fd3828e194418a82ae9fa313641f24fcf8ca20c543744fc58c7a3f127e6c01502493f2e34584de9f9312640868f989f8f1a043664fc58b8a1b327e1c3af0a513f0632682370bf53efe25d86cc9f7b1a047ddc63d0d991c0621b83a3073e0d5c19b87011c5611127dcc01902493e760a18f9c9f6f1a147dac63d0d9d100e2cb840307713ce615f8f389f670d742044fb187620f7a7d7c35907e53b7e300856d1dbd3eb6233865e9c5b15142dc4a7d829229f23c9ce2d08891e163c287929f33138c3028f989f570c5c78e4fa9888e38ac3d685049f4f050400f4fa58c7a3e8e34086ce9f430c6c0c04f9f8f361fdc36a4f9d846a041231cc54b06a118ce31c85190c653e6e27186011f33141471684489f2f05040824f95817a0fca7c9c6510dc53e462a083509f0b3e1432f4f8f87de1dea7c6c5a50bd13e2e2b6837c9f031e7c7c08f83066e17f422d4f898b3607a27c3c0430a9e067a7c2c46706e93e0e2b686669f031dfc3cf856d06ea119c3324f7f8d0e1b827bec3a907e13dee33c83370ad60dd27b1cebb1ec301041a84f51875a102276dc0090e213af632486789d2f0d741cd4e6d8bfa1a72734c07b006600dc22c4e67806600dc22a4e4f829238d602984889c470d2c75d4a7d8286007a3f9c4f91d791fa630a8e968fb712947b047d989ce3d423e9c1471db5044612781108f93062c73347b58a0638d23d4c26d1ec51e9e2998a7c8f4b063473447a3831639b20c3c1871c9d1dce2528e2284630634118422f831a08ba119c18d046508b60c6822c83b7062c0ed41d78316075a0eec18b03b907660c581d886770cbc19d433d865e0cf219fc32f067d06460c3819087e713e41f94449886e1122222c4370889141627b85048d9f13ec367417789fa05da368c4fb0da11b3627d86cc8dab13ec36a43f789f20fda1f8c4f907e10fd627c83f48ecb1dcc3b2474f8ee61d3a3d0c7b50f411e663da879880131f4c004471f8fa61c7a386c7d30e191d763e9875c8f0b1f243c2479b8fb61e6a3cfc7db0fb11d2e3ed874a8f3b1fa43ce47838fd21e0a3a4c7e90e911dee3f9879e8ebf1fcc3af47718ee21dea38dc7a90e3513063d284c08f431e9c260479f8f4213023cec7a3098111ae3ce846a8f371e6c23547998f3e11aa380c79908d5002638080089dcf13dc7734e6f8a7e39ba760c4a109de3b0279fc13b02f91b4e27d86d29c2f18fc70b445389e2114a74dc5011d3539ce2558f3e9c87140c7394695805a1a52614c18b185138ee2a68e429c4b158c71d4c4789fe38921a9c33106a517ee21e85fa820b10fc082445b8872116a22ac43908a9116621c845887730cd41dc434f86620d3a1a8c33106a1102627f840886d30ccc1b4440b89fe102a203c4ff080d103627f840c881f13fc20746e98a021ba2370c5010dc11b9628086e48117022c6234f79827e387a0c0c503030105ee281817a82fb140c0be46e38a021b8a373c5010dcd3c763438f1c9de30c247784ec78c963b1a70ec5031c393dde09c815e9eeb051c18881838a06060a7b9c35f09110dde19c83769ee33a9400f417f8a0605fa7b7cef70cc53db628f857a9ed7139c340863d1ea10a7e09a829e88a710e431484529d37193c74d4f69890e05827b3c4ff06ba12227b2c0610cf215ac1be4f6384ce09bc6924f6182c2) (ReplayFast.packedGroup 6 0x264e2c481da863f0c7c17588fa863f0c7c82f831f132644b256dc77f1e690c7e18f85031521175e57281b915b50c7e8a9847f090211bc18f82b104f6058218fc31f181a454c0c985d7090211bc88f816502c201441438117035a148400f84d1099e1334261885d014e025c0f886c71211275e60281cf177d0c7e8989153032a1404281831f08fe120415789d7046e2ea40e781cd17c629cc7268b96a26311fc240913105651db6174809b0e2a1db25abcbc303722d5a88fd11f00ae39ec0d4855d064a0a848a181cf16c245645bf514396e245645c74a81a2aa450c540515583a207345db49d193a2296c0e68b3693a306e40dd8a6a933326640d981bb14ad266652d81c31601264e2808503132626644e889c68baf175c19288faa287073c0e88a6aa25b2ea40dc81cd039e455c59f4c0991162dde0c288c0951b00cc03c45d7951a2e8c8a98b7704f60a1c2eb8bc30d2e2eea5bbc4810a0611bc0b08a91911644b44604a8d83722a348aa8b3a951b073c5489153090211bc546828702c2222c28182c702a243ac3368af4951b073c0e681b922a60654240846f151a09ec0b08b7715b605444454b778542455a546c4cf08fe17ec2eb8b7718122e5c7268a850d2e2a32604cb4f0d2e2d5a5cbc55d22852dde60086971811175e27f847f0a0212040f8905f0562175c5bb84ff0a0224042e2890a96ef2e5c5bb9159859e23e28a9cb1d22b22c7458681b9039a2c048a98a56a2b306cc0e081c3166e454c5355157835606a42ae80511501453e02881a8981b2e8c8aa81b916752d6e16787c89523453c5ad8bc7039a073c5488051035a15746065155974607340e78a6f17a2454e02891518aba06b282cd05917b9453e0dc8bc695372a9c0dc8a9aa29b130c237827b04fa3b0a8a5c2fb06494526336862ea28f0dac2174a21892a28828a2c503119141be837809aa28706b48a0c0170a5144fe2808503063e11fc28084810a060c7410b82b093430c0c17f89a093af140428189c9132a0c044eb511f841a447a50dc2fd143544f6028913b8ac606b289cc2d5052e08ba89bc5010df22fa2070c4ff0a0602140705135809a038a899c58b03b5038607280e0a2631404281831ea25f014400f512d830a24124e8c2fd13a144a61759128a257155c27f85010b1e1732894c50105e21be459549938a06264a893c5ad0a51449637991238d260ba2070c04d01c144862b18e7aa23f13fc281808f00ae038a58ecb1d176e0714586511d895619ea88dc25f04c634ea58ec1c1039e2c7269fcd3f04ca37ba88cc8bf222f222488ac18511d9444e25384ab00f541b60ac906ca22300a404ec33b1cae0272887c38d1cc1443604081da99a7443466982691a2544361298251197d421618590849e871bc47a1484d909a007a85bc5f50481336666c8ce71a52095c6bf50318a4a42dc81885cca17b00c407290bc99b3443466c82631a314436125824d198928ce2118a32946b105c20d8a34946710742128a32a217163c2db4cf799ee35141318dbca213013c0ac90e4a20f128c278861f1d753f2e2798fcaa20b0e4c2a0803706a5440e29e85450ce5440624a84190a0943fe07e808d003d43f624a90fb89ce141287cc147060e060287bc41d0b8a43d4366846108ce14147f783f0a1eb1fe43fd878d0f660fc422f8504a1e71254212812e8d9317b436450f1806e15041c98350a1df16542a481f10b7502e60f7803b017143b62b68812a1d7260486a88d4a1d343a46958d0d037e3122874d0e9036a071c62a50e998da06dc6a950e789e213cc3054c3f838a06f40e88c3e83cf166c0f350e5806601ea871c29301fe0912870c4970846415286fc84f0ada212286ec03521b715240cd50d984b6332a6b5c4431ad5435e10781e49c8b13c43148e451d751ff63fe8664a1ab061444f50d39262250c115891ca1a3006409650cf8dda0caa866cebb0259432e86590cd1a42099c65e50cd84ca098c66e50cb9b0a334c1378d12a19341fc06885d0a18f00e409650c58ab21952861c4e50a0943061878f54a17f13942118504a17b021405a50bb811202d285cc03f0086115285bc5210a4a174285ac4bb07e142be75d90af1d8542ce70d86c4a1633b0c75d80ff215f010409250ad876a007a855c4db030539c62508e70a15312841d150a7807200f422a4f55a1223d541d2d091030205fc0a283a4a14b3bd437350a3818a032c00f50638076418a850c6830d41427e7648ef98dc63be4372509d8a3208fa84dc41d025d4266342812ea12f13641ee509588ea12141d05093830a230a829cf410eb2414a848c16d028205f214ec25505393e5e0b68f96a11f05ac17086830ea51d5e17e81371c3205ac3ab872f02ed198e33182ad0d49423627985b50d89422e0b684dea1131054843c3a907e93e9e0a28fa6a10b033c0bf475384560bf43a98e18a10704d409988c4a10318fc31e8934a0ff0c2c0678180a03b4074332507d841238f4100507b861e1b8a83cc30b03011e5e27c8796a0ef0ea43ce50758d0616943514e19826e3862839c3b909bd362611582fd05c2362270cc2fd1c311f9e27387e68f431e843f650718d1e1ba2837ce510e211f9e30187e693eb180c30089f4a0db03ec0a549939326264418089ba93270bfc1818992872b125c1ca506b81a603d27cfc3591f3d3a8e77b8664916f))) (q (q (ReplayFast.packedGroup 6 0x14362a18035033513461e188e6899b14742dd446f83c2077c5679141035d0c7e496893f05fe25fa070c563035d000e001831f0a1a091c23f846f0bae275c0c989d10cf209f4143848109a2041423f8b01150201442668af9055e06bc2b18acf03be089407089a314ae073c58a8b7094af2a1455344cd80a213442668481060a082c10b81af1d5e2b3c55f809693a3275c286831f14ae0c144e8855d043206bc0288a5f03fa29bc54481cd0bb62efa544c5db1511297e4e8831f0a1a295c182855d035e014410b8a5e950b2dfc5ad8b6094bf1204237816501da140c52dc85910de061442a49d193ae296c0fe8a9b063e44ac4e881f1153e143452b8305156e06540c985d709fe133424084c3150a297c5588393160a0f7c1e08967083a25aa558c57d00f601e42908eaf018a3b52542c4ff072e03a42184a5b95be275c0ca8a5a94bf2d1c0dc8bb094b727442f285db14be06e45df8a5b1761297e5a38b5314b70e5c6454a5780060c9428649d78a1a000c4eb831e8baf1434001831f0bae275e58e8a930aba1efc0288731035d1efe3df81cd0382295a3dfcb0d038629aa2ebc003048e1efc4d18a5b03e207f42eb8aa714be2c045408bb700a206bc2b185dd13ad297e5b0808122562efc2c581db0e761dac52f8bc694c70e5c03c4a5f8a0244922ebca5b03fa07c400187bf1346065418f8247039e07340dc8a8514be2bbc5588ae5150a296c0fe85d71536274418f80030f7e268c52d81fd039e2a140f881cd0372297c1238aef15621f241678a63229a09f45ab9105160a110c49682bd12f52ac65808ab117c62bd410b8219004a2b344eb87791cc630a2577c2fb15de2c5638e8ab095df44ac1108aeb8aba323a52fca5f165e30145b84a85837207340e78a5b03e2000c3df89a30a1a09ec54282bd22960c7c5758a63059e248a542c27b037207340e78a5b03e2000c3df89a30a1a452c18f8aeb14c60b3c4a14a63970a298c5c78a8516652bae5b38a5f165e2dc4542c217156d296e18f80030a1a06543df8a85050e09f424084d1020a296c240846f064a05841058207157e2a04572c55d0af5296e0ca831f099a140c2618adf14b62c145728aeb15360f941e3889712d606144664aeb93a22c040f780e11356088a572ca85050e1204237816095bf2eec0dc8b4e94b72c0452d8b3703762b7c5354a5b839a06e452d8adf87261602542c4cf0986000c363850d0a0229ce379832c94df2eec0e681b9150a2e5c5a749a39746073c0e681b917a229bc6028b3a8f7f000c18f850d0e630c14192450d8e6229cc4d187bf0a19268e572873114e6000c18f89a3163a2a4c0d2820b191e080a4d1cae50e6229cc001831f09a213342808193162a068c105821715de0a1c4d186f712aa41640fe809715be045c408801e95cb1cc4539847f090211bc1578b2304f62b92539c5010a060c745398af88f7f1cc423f848108de2c543df8ba9055e09ec0b08aeb167f05444494b15890211bc58a8ae48f7f065418f84cf08fe11bc0d281a30416085c10c87bf0cee3f0440884cf099a140429485a11c361be23dfc19309a2133c26682871f3a2044758801f0b4207f404b450d80061cc418f8247163a2a4c5398b230416085c150820104060a2c2a2866d0c4e2cac144803906aa14340e0853b005e2e8c5b08ac516fe0b3c3df4b23975207045894b19a0de064258ac47f09022a4c13d82b094e71404281831d175206e40e68a72960b2eb40dc8b4296032c0459b81bd176d2c060dc81cf16952be65d481cf17c52bbe240846f15cb058456fd14515af25440c28892959f14840d3801e957f00c40288077035e029c78d4ab7a2562a7c1118aa38aba06ba54fc051009a088a50dc1df2071268e267850109861bec36147318a062324398850112ad000e28082eb00064514426c9570e630c0449b450d962a07045d643eb9436268a0ffc30113f5000e59f83eb0a061404175831d063e091c39881c10006213410b820b04322d845e18aa7158a2efc14281ff18522b945dd87391ca2061a001c1c10a1a140c28082eb063a0c7c1238a930a720a5410b820b04320a845b08b7f158a2efc2f68c290e7239443a18191000608c2398cb3f0a1a44a21f5c50d0a061404175831d052a0c7c1f5884d042e082c10c82a10e622c9c55f8b0516460a146148ad70e7a009454bc7150ef11cc6123802703822dfc5e18ac5177e2d841428c2915ca1ce407c8e510e860644284823087d71434281850105d60c7418f8247052a13fc58e8a93042e082c10c82a1034a1cc455f8b2316122c3458280830bda07346148a570e721cf43a187150e36396411880c100060fac0518b1907760e5c2174731804e14e40e0819116c22b145df87311cb630a2549ca931602070459b4a93837206cc586484d88fe1204158827916ad1436281850105d60c7414a831f048e1344266847f0902064c0f681fb04ea0a0c14081f9056244fc08282190346025c00f8331098611bc761850d182a176c60e450d898613341f284d1012e1204082850d15be2dd454f8b6b08860f1c426450d959e2bbc5518a97156e14345494acf9726304457c8acf0a1b17b407c8c290a1a08c2577c0810b12076c39c873d0e861c54577802917130f1c0514aef97122bbc2f680f904612cfe17882eb226d29ce59f8a73180b15745cbc051035d) (ReplayFast.packedGroup 6 0x29128d1c62b0c3614a27f0c3a70f39111624884449f6b18f40b583010d0a45fc7da87f50fee1d843cf865f04c2093c16c4f2d88423cb23e6c56f0cc11a7e19987cc8ccf1e4434f43758f3e1dfc3338fe106e9468632883130dd1467e8ae8208a33b04343c7519b87523f7a8ccc6010d41465e32786e8a32b1bf437151938c523b0a8c8c0f707fa03b28c7c03b22a946366d382691a61334e6698d251af6095c67047ef8fde3c2a8c5ce6b035d45b628a916ca31334042f18cfc8cab1484293865520e91a462938525066a1a428c3cbf3078e304a69fcd3f1b5527be15e89eea30b124478a5181810a46028c1c13f0565460602680de85570acc155864d04853fce0218ff289831e6c260517f8c7a1a141808f48a2fb07ac8bdc5170a3a15ea8bcc03f033945de1cb8580a0d710ac8354e3d842238f2871d0e3051545d607f8242a2e7194c3268e1a9d4718f47da856f1d4545c60d481ab00b639aa6f7cdc90bc6370a099c49f0266055a6dcc5db1b71025604a81ea99770d843ba43cd9bde05d465d43c9879212c41e651458dda451216ec16b0d060b727c8c32d064a0c243794dc787163e42504c53d22da323a3cac795141136de6e385df1b6d45be2a4819c8773137c2cb83b8a2db14742db516b88e611d4157516980ca055a8b3c04d00ed2dc63408b709f270c247c945bd83fa16f20ccc19905c5459615582b30286090a6dfcdbf0bba371a8b1c03d0c150a9615282a30911458632886e6a0471a0c7cd90229b9b37342ee8dc496e32dc47d2515f8a8a151c22d515d8a32148c2db515b86120c927cdc4fd1f354566248849b1471455e87a86d2819b033407a5007818e401a8aac54d03393dbe31e8f6ea29b0d9420751458d0e1b128a1c4ff06ba1dd206dc0db003d450626d8408a27f125c27286050f2543a687487e4a26f1d7c16d51318c021e4a896c3011f6d286e1138a1b044944ae18780d102fd44a6340812e956f0d7455b50178c7e405a3c9c41f06721e4c2825125861a0c9288fc54d0c61446e205840f06ba10ca876c54520e3442c83885b6a1d33a847d243b98b960ee2224c6050891438618690cea1bf0c0484c50db9cce057a856c6030b4a1a7a0cfc1e90a2e067a83ac33308761222836c4e51dcd417e280843909e21a1c0435059814e02b400f4f77894a04647bb50318196068c818505788da11ec0af410582720412828c46d08f605827b4c4731ed140e623c843d04860ac2818c36100bd2cce03a8b8f166540b61d1839d0a82182a562cac515861222810c7f50ec20b627efc43709d21e727d9c819003d3e76406801e8cc3198423086669f3705ac810479589221e52623c0d7188d209e413801e9f3304f4036815e9f07034c7a2c42b1f653ce631e86850b8a3bca78dc1470622060276ac0d30b961032742c4e920ad393627690748ea705ac3a9477d891e1df26fcc49f205937de24a8ee89ac7125c7cc4cb5892a3e0a51ac41d14691eee29f87ba86530bac1944c3f849e1b2260ec14102f53056133911a91730e5445c4bad8a022eb2416c2ed10592a9e2718aa69823013c83640b9811202e2606c1471fbd1e9e01487a697c717dc291851f0ba217e43744bd1850e3a12229c4a108a52efe2e290b50da12eee206840b06ca42b23bac4390ee90fc620c835907e1100e26f809108052ede029838306d12ec609d81651d4a3c025d6c43b066612ac5d1c64509112e4e34290f6905b1bc43108112905720ac4164b8f8a42146c2bd478f8c121e3a5bac48d09d618043c7c78f089120ae2d2882a96e31fd43c8869c96d70bac1964b6785f60caa5b0c6450dde44725adc6ef061a0caa57cc42d15f12d5e6da81b91ac52d4e19885270a36129422a8ebb024218c2348c69109bd1e5630087949647148432286ef16452d3e2558f2e969705642444b479bee176c6fc4b3b8c7a426259bd0cb19da092c6634b23a0621b82424c81f16461ffc58a884900ea2d1c59d86ed00c2208440988250c7a2d2c161880b05da3bb4192881905f6138c59b90f2969718f421284971dd61f543ee87df1d42160c3d98f350a0a205c25984e50d9e20540ba88090852034c65a4b47865a0bbc4034b4389ca438259dd0ed1041214e271812e9093005c2908b15164620245a181af0a3615ec59980110d4a067477786ed1676213c424884310a6211c86f849b20a23cea59dc0170a422c545918809168606bc28d857b167620825a1c011003a04fc182815d02ca0c9425282ed02592cee5998813084a125c008851b100e0bbc352819d1dde3bb437683251032209417d84e30c7a04bc59bc685101d2cce198833309520e82597d0951c5d2c8e0b986f1162a0cb425586f10662441c008801d003605c459182ed025a0582591c3350876120424386770d5a1af426f4b15903e06144004b0585de0cb2580c50108760ccc56fc65115bd2be6198833300ea12a41ce4af589563d12577c4a308a92b96255843b0666192456fc13f09112b3e0a382b2959b0c247484abf8c4212ac7984ab7818e0ed42044ab1a21616dc2c886e0954f1234282479589d61e5422446a5987e43a234fc69f09661a9254dc4971f352a2624f90511e712a160c2888886ab00f42a383549503000c4714a6f801600340714a5f82a2222252bc5a10a51275e028807693a300ec86d49a38aba06aa2ebc5ed0465)) (q (ReplayFast.packedGroup 6 0x112624b84489dab10ac76a4ab788562ada7f5c0bd21113f9e2738f0c9e2b0ec404b4ee98876410a65bc34b1d9132d6820828890fb109443e4bb387ca0f841d684309463139c7454a2d81a627fe21489f1875a102a4e9c5b50d8d1e6630290168893138c22445f39c521a8a223c34d08a9036e738827f1d81035e06b80da87cf0eb421390128263194418486e6818f254422380c713e213f40988925026e17ca098c4471222031c098856d06d6195c2c082c3084a37146da86fb01d232dc0ba8dab062623ea098c951088e031c4f88ad709fa0f9c0ae81071fce12940b281310be7195c2b6836b0b02126c4928a31122218fc15c87df084a36d45d9879908520d644a643e795ae031c223813f07ce24444a784250ae70b0c3028aa71d2632d2223c0c709362b5c4f885f309fa3bb42238ee913fe28b409b863f086e15cc15e901d06ae0d645158429075a473c4e94ee9888e17cc56b8eed018e253c2718ee70f5e1e7c518444792a22b5c223806f00c217cc4f88eed018e126c1b584f3129e138c2b984251dce1ebc3bf8f3506f625341ab84291e293b8685180ec990f47943fa444795ae057408385f313e23bb4063849b09e6195c4a8894f09c615b42128ee70f561eb43d887871c561f1c2238337190e10a44a6835923a61fcc2e085c512ae23ec6fbc6872341321e4a8842506d616046da81cd190d031e77080c712922b5c03a8df71dd13f9e4888f99a0ce253a063cad7129201d425490110be627c42168df709fa47ac492895109c604dc06381070c7e124421b856f057a3cec80e87d706ae3d4e7158fe6818f12444a880750952404449291f1085a2be47cc8f29073a3cec1a287df003e1ecc0638aa7083a253250fc41d143d3c561d680d901ca1022774c911124a253c4a88605057218fc24884e323ba3c52770cad7027e3c144a44df795ae27c432b84a51ea625224f8c9f112a1285623d813d1dc10d8e1b1848893e3252c7748a1513e244fc4a74a159296125c27289f1083e14147748a150f5e1e7c492863f057237da774d1ed122128c68028924942b252c2728ad713e247b450a891112ae18f420f82c3092e14143d7879f1dd12856252813f08721404328848906ae15b44a58497083e139428287af0efe129480a837a93e3475c7f58a3123da27c48ec89ff026e414c50a4fdb8b8a3f6c7be51f5827a3c120b3c16702ed476656b91d723b147ce834857aa3af25244a591f323ad3fae7f58950a3e7474456b4feb95ae3fac03a89489fd73fac4a55067892e138c302906714893fae7f591d789ca125c8eb4feb9fd647b42118ad702ba041c4a78d6312213fae56b813f094a1404328843909120d5c2f9868709ca125c21185050f561e1c7f588faa3db25448f6894b15ae17cc8f9849b09ca107c28287af0efe0184776894f1f170ce47c551f395ae17cc776815d020e252c7d4894e9e7715bc79d51f18272045c0af51ef8b8a25328f6c5f315ae47ac24889491296254421190c30f5e1e7c2b78ad700ea12a4808892509223cea8f5ceed129d47a6761845b094239828f3c34d08b547963b082daa3c7151c3054feba34217042e58fea91630b1c16188b0a3c303fc01f812c8e0738643818eea9f03109424d84f11f013fc62398ff0a37304fc18e513188aa18e47615031820e3da27a4c63d1e913f0627980b10b6a46e22d4cfc10b521b1a816c0ed01ee10ac07140c7a05a031c71040458952047c02243f381da03dc05e841107e53fe60c982009f0b02f47104ed586ba3b520a4c06b029240c27afc619236d3c4621691b08fe318b478847018b061ec22f9c95522622b5c2f9849109d625443808949084a3b9c54d8ff90f5d1c06248860109d613f4216807509521fc449281370c7e1c042b58f05088a12147af45f395ae253c32b91310be612944a8849709ce47843d7879f0efe478c492863f129215b42128df71f0a0ae409089108be710b42f951e39e9e24443018a44a3c314147738411129217ce738811f0242129427784391ce20d0403a85f302320e7423e869f010e0ec48e451df948a1f5c3c890aca26344c44a851d99446474609f8f04a263252c8e891d91126253c898807508462a6c8eec10702b944c62738497129e44c44a451d9a3b225428edc057035d47668ec849709ce252c4888603084614143d687911e1624da8ecd1d112a2224c4a5849709ce3d3c8ebc423124a47562828f478ade18fc15e8f469fd73fac4a651d38162238a8e8c18512a13d462148f50a39f034c20451cd8fee472e3cf865ea33b13ac8ce51c9885a0d041ef47c385be0c9202cc0590f85471e3f687b31dcd44de89b87aaa38b013400f5049892241228e1c06f02b9401624d9004a383007c82c80c501d9036606c83dea37f04740ae51bd80d2416407951bb8a36007a8dcc3ad08520f8a297c52f03210d262428164808b0d2473390a721720112804c413201146de75991a0a36b423c4974f539d820d0403a842d1ea546ce3f5879f148946c605880f68be713642648ec1068217cc2a283dca0ab139c24b9054a35f181433051ad87f212228d5c5cb234130be22a8c2f1d850dd62b6849b0f3e0dd42338eeaa353126c65dc56d1f69291616187cc83ff0c0c0ff49f9827a32ea4faca4513ea27e28d3c43d0c9a12228d2c6fd184140b61ae842b2059291612389f50c0a) (ReplayFast.packedGroup 6 0x48c629e85b6a45f13bc1a083dca45b0c5c06e86e909b213742078485030548ae09c81171d5d48a606a82112121461630282c5230935ee11582b7047e35ea913c2ed244b1bc41964a8d827e0acc0b2816100a22a32911c13b02f52b7e2808ade939304f471a49bd878e444229ac535163126564e4899505fa26f2910c13f02760c6250ac13914290ee628086d70771487e2ac90691c720d4c251858098c315f42bd864918c1473606890f8a36f05bc0bd518d8c7a47348964d09838e06fc68447a9a36e1ea48c6521d84d6344a12ac2551b4d486e90d824f04ca345290dcd2504b235ea90cd11d0a7e2d3a90bc7871d423df423386cca42b18f432f52138c920aba908c13f055d483e7538f79006604b2906c5150aba18dc33c520b8c863852902c2eb064947d61858324a3bf38a48615163860e0c928afd2050301455e37786e71e5e1b8c33d85c90a7e3b22870c68505fe408611590211e81421e26e8c0ca0ef081c14082049d273a4c8e5505580ba06b2816c63f0fcd1fbe341822b05c21fba7edc3f70f553ec636186750cee15643454fad827a01b47174e278e0e1cf2707c6250a7a19d26c5c0ab0166007a69dc14702f9348632286e699bf457c22d8ec307b212847ec4cdd841a2cce2ae8e7a876f0edc2d084dd012d295e21d843d09a6135452b4b2f8a82458a524c58903b9291e2ae87378e6e06bc02d84888af30e4c2bc4a4183e21432128ca491482291c135825119b929265248b2f1a76096c68a4b2f84a609b46904a49997a330412a8cc6948f290466a825919e12906137826904ae362a50ec013001a01da506c5ed0461281e009800d035a077c0cd49a9861e433a369cea10f0e17141fb81750da5269e09d8165176203a40b6817a934b037478d499d827a213e064817a808b01d425484ef068239c42168045073a046434f80a91f61211e423826304ae361a423ccef0496337a087c0f9021d20f61d9840e8f2b17742f18e0e8ec300344274757882e3f6a395c23d1d7204040af44f781fa05c21f9c3f30eae01d47888e2f02ba3d6c7f88139027a04fc0838b3320b203b427b90a3023a00fc02090950e5608448f6820505de2822395c0bd064a0cac16f82ef14121bcc10282150dd219fc3958761241e26944ce898f13511d865068a071c4e1e52395c9a71492282c3b08a1c89ef01d47178139027a2ccc82c80ed027e3d6c0ae87571e2240b4006808f025a0bac5b583250402081c0ca91e3107a482c8b643f38eae01d47888b331e0a04ec09c813d027e416407680f7082210ac1f984f7108e2624867830d120d0fce24b80751e221d5c5998f05027a04e482c872b01ee10ac20880ed027e0fcc28287ab0f5e1e1c3cf80bd147a24ac494908711ee17148708934947b125c79d472b89c613944b443f3892e03dc2088505092e1ebc3cf872b0f561e1c7a3892b125224b42b783a90c023eb41f949758f3e3cea395cf3b126513de4c38a47017a04fc09d89431262235434184f702d647dc39587290f561414553845d147a41dc52048518e6e06bc2ae83a0909f023c89f4847926225b44ba88d50606190427283a9084617148ab484385c21e3a41ec0750af62cba3abcb330ead20a64238843109e214441e908f10511d5e03a8f770eae47d482c47fd892e1ff2066c42b01992646747819d0a860e824c7c60323bd1d5e906807501ee104407680bd1eee38bc0ae8f5b027e048408f90a324220b7c4c7899111ee18fc9078757128a243c15c89eb8c0641523abc75711e926464e289cf13d61d8617e868302d647dc395876121a60b624c7c8d51322235c4c782b90c7e180c82a88d2a42347b4192520f92361d5c4a0520d80ea03b47bb82ef09e201148518e2f1eb60c94196813f24171bb41904197a2de081c0cb4e93a40605f232fc4970ada3b9c749865ea4131fb43d98aa6a40f04ec37786451d954816255920382ca0584026803321fd46ee8dd819ca40300d48ffc543033947f621f8439025947ee2ef85dd1bf5436e252811f21b547e609d8ea502f603d40b68f00a3ef05ac09b82fd02ed45e61439178a3db47b41048e3d040147b601f916f033a081c28b808f042207aa78bc4a51e2d369e6d38d211b1609746c24da7a3da34ec1258da6a3db09241288d3087ef1e1c75083f6a3d736f40e08d4481bf101c205836501bd479625586768e0b18dc5778630833f09d40f68705048600640cf50259a5606f46834cbf997e096c6984e979cd64092213c4271d2d477627886870d7d340e6818dcf04c635228ecc0fd0249475e21c843d0c6d474e32886e887ef0fdc1fa84671f7d472e09d81808e0b003c00681ed0e0a07a28dbcce119da09ac65f4f199e3205b45d847e7892e1f9a65accb505192dc627384970c7a3e940978b710fee17848e551599d9246da711c5770aea3b22311c6230946388a521c48d14853a1624b9158983b123c74247bd82da307204ac59f012906c6150820b0f7a06c40f5501f8936407a76fc48f1dbd40a62789028a0bb124482e46738aea19ca8e7c3af0b41453613e85f50c6d0d7e2ba835f073528b62e08a2ca27f081c8b782008f1f139c246878ea11315d433d5043866a0cc41f250418d3a0984351501d8d021a8a792c5cb14592efe2168f248da71b4c2338bbea02f0eb48a64a1f884a287a523c4e709c6291a80ac4a31d89)))) (q (q (q (ReplayFast.packedGroup 6 0x38c3d58817102210742828ee7154e11740f4807515f23d6c4ec8825102a200c5a783a90b4a17f481141e983d2212a290c0e30f56205c40f841d154e1b347738b930a420ea4413813f1e0a204a413c83f15f22102366c4e713b114867a0841d154e171477390f50752206440a80451025038e40f88171022107429080e30b77139c4ef45219d42149c00e86851e82276c2e282fb06020fdc36680bd0c76148409f8ea7055e090c13b83248a43004400e801b002e20c483c882681c720440718af9104a07a6290851b0afa2d82071c817102212ac198843b0666006c00b85bb03d220943779207175a2b7c74485251646132433f8aef18220cac19686df061a0be407180ed03f220ac0e181cd1a6520ae27c8a8f18623e3c649452582d6200a0f4c817102210740f486ef104907a628d8525102216ec2db8527003a006c41d8b6b03d220ac60c8d791bfe2b94217824500ea38bc9208d9d1e460b3c1428de690770044293851b0c6e20ec7918eae8b770cc400885250a42146c88386f1160a16ec416883b1ed20574768911c93bf138c4ec49dd826a406c7a049db8d0a171436849d98662004400e801b002e3ecc8838822939f189c09249cb8946192483a49c78c4e129493b49c5845636124e0d0cb166e093412b8d30937f13542678488937712547a649b9815e01c407b49b789e23aea4dac6490ca21bea480c54d229920d62c4910c9067139c904903e8a270c2c289885c8f33048478345558c12290a289c5130aaa0c2c4458833061623d4187830b12160c2c3cc82fb1d5a23e2419c30b10660bac46d483390660c2c4848555061620d44454853840e229241ac30f0616242c24c84e70f320c2c17d86410d023fd409787fb0f6643cc85f841d11fa23fc7728900906748943cc830b061e0bec4838497057a23e448586851d451e66183830b11ed1556183830b061e0bec2aa88350f3220cc4dd89c7138a1a1431e849110a6270a419c799106a04ec782855506160c3c17d851309c6123441989b720ca26d44e749b785f60c3c185813b1e0a20d43cc85130aaa138c246883313da26d655387af0f3e4012419c9e120ca272a3ccc7990616202478c47998aaa110409d830706161e642558eaf106a059475c806f106620ec4d388f71afe23d241dc01d025920ce09d8165229e01bc4dd8833136a269c15a8d0b1aa247fc0de8b568f330c2c47c8307061623dc2aa830b061e0bec3cc89ed0c821a144db84e3091a20ea4dbc30b13d11e663cc830b11e920ee41a812e8f330c2c187890b0aaa12447a08ef70f311556185890302763a9418588090fb5144e1858904831306242aa8512906b20ec09d8ea506163c144ee883508220c1c8fc80c913b23c1441a87db01ca05740b28107007212ac00f89df022e26e420c89bf13b641744db49b99382278c82e89b893bb104409d80d102f6136c0b6840908e20ccc5d8483b88220c2c4ee80d1107647e24eec13b1e0a0c2c4ee841b13c9276620880f3061604ec06889051e0a107421289d8906f42740ce4835906a106441b49df93be10644f34c39a50a33840aa8c38a50b05440a78c649f133e2418588da9f130a5446d8503019e421483f8f8909ae05bc23a84870e6e14742b181e904493e260679085043e089c0b78f88a20315bc20e87fca09744041ac904aa4ff23cc47188ed24fe49ec941527f900e236c067830b210a41fc9419079074a238426584750c823d04444868524921fec24c88eb0f6642fc27188e721e649fa941c8df1e36236a90bc5c5242d4a0620e85c51fb549fe1a288e4a4fb0bfc756527b85fe2382756c6411d5a3d0293cc56d1e9142d61ac841b0b8a42d47dd4ead8eb204d41158eaca4ef048422c505d8c0a18fc15c905ca397033c8e550b98242491a3d0c7a11c993a5e09d817d02f6033c18d4e83a1723a0a298c5311d2d422e21f908aa4eb355c68382591a9549ce13f82b0a4e30c147244d0b9a1635440d98d289a1707040dc8d0aa4bf313c0d98c42a3b313c421c91070c3e3b6433a8e8706621504020847f0c8e190c8ec85290d16497a937c307065549b628f865304860aba935c0851c25192e325823ea4d30c3c195414b802e00740a59074a4cf19142538e230cf549960e28d5298a334246284d7f84560ad46bf5263885a0f8a81dc6451a4240ec371523b8c8a48ea8b8c501190645c426a8ffaa4c308646414ee987a6409a0d5c1ab0e6606a4290800b074905c600d801d02e23ba22bfc51f0afd497e73e86bea4bb093c506525b87aa371a033c14d00cd49662528eba8f8300b43e045d781f2175a3d3c5010df50446221802902221e9a92bc037204d495642f860310e5494e06a87b4a0031bac8004be397c6090a928cc0d09ba3f3a78dc0cf1e35493e7d38488a49b19242558e730e8219da925c65105653f6e7ed8aa6a0cb1a1483244bb892e18f425d84b1025d300e2ed85e318053efe7df83f0a493033c7aa90a71cce03b2923c627202949167898ec2a48713c426f4f1989563c62920c15d1ed20e5c88e5079827641e291fc4ab176148f6834857ca4770c3425591569fcb3f947fe523987ce08747105237894e3d9a91ac48307390d1626d84cb085a0d1405783dea00713cc2da90029a9f349c0d98d4e8ba70ff42e951f38a8647ca8bcc54d22f148ce244838702c9465e0d58c83232d) (ReplayFast.packedGroup 6 0x454349810f0cba2c0c3068fbf16c610f421c89d116e61a5c4718b7916f606543178b6516bd0456087860d1f7e197458184d5098a04545b98b5f11c606542de86c70d8a406c7ed87bb0aba295a2dec43b087e06e40e68b2d14ba014482c8884888b0eec7f941158c1a19744e88b02821f1974581860d13a22b7432e8b031f7e043c13e8b79022a11142de8b690886135421c84c50d8e414445d45bd8cba2c0c30684391fe60d541ea8b730bca2db208acb7916be0544306865d16062d8c34b8b7308720d545b48443005a1a4c7df8247022a1c8c3b88695077616f2222c15116bd043e56e8b5f1f7e32d482881511142489c08782bd113d043e56e8b5d16c63efc123865d16060a343068cb505d21da438f8b5f02a2043c0169051039e10e444d876f0e121d744e88b730bfa03e481385870462142428785ef0592169c2748444996b3efc32e8b03051a18344e88b73087a10e43498cb516f619b47ed50279f7e0a345af824716c610f421c876705d21a4c65a8b7b16cb19b45b74199852e0b2c0cc87a493fb2d745af847908f62d941578297059627f2306cb3f0c1a2d7c81281b9165a3384192502596de2d7a811c65d160614345b7c1cf16dd2cfe52e81cd16bd18367df865d160618340c988e28c1b10e421f860d024e2cfa80dcb5f03722cb259fc60d15ba2cfc5af460d8c1a2b747df865d160610e423d846d16be058c471894f032a073c0dc8b6f165a44142ae8b69088615ec5bc866d16f518365b18fbf0cba2c0c26b84d3087610fc13d8b5f0c1a3f744328f01039e06e404b8b6f165a085c5994fdd88f611b40b24fbf9f7e2a745af8fdd039a2972802c43908ee11b41d083a307aa3fca7eec65d1606418c5b992011fb7178c5b74fbf8cba2c0c04c8fbf14ba00d40cb4fbf887a10fc1218b5d16c63efc030865d160611ec2368b5f1fb62b740b1815311193f6e21c843f08f611b401f816502553efe1248b5e9f7b1974581803f14ba066c5af854303a62dba7d9c03723c53e3e07582048c1f155c307465d83822d7a32cc443078e26c2307c43d087614f4819460d96ca11e423d8b5d055e0b2c14b89fa877b00e48fe433f867e0ef41e2860f0c1a1a0c32c865d09813e2e0a8844302293d6e34b88f09e9b00c421d843f010a471279acae902a629c2783cae702a629b23b9c13f0ee53bf61e38bea99e30f0c5f74cc7891e3bf260ac4ff08ee100426f47a98f52331c60a8cc104ca33c26d3c9870c1225ea12ac2552436369a40ac13f0561095612a8814998f1ea460a825d04c2331a77bc0ff024d22de2738497116e3ef2360c6c1032114d601385348ec302143b04b718d022dc2248c4210921174e10e85d2937310b44dc4ead827e492a751c64524313a2615c902c819b01ac06641e989ca07a26c8c43f1b21175e12d85d69cf303948c047c18a6e1f024e8c1fd13a1188e2778622996f0cc465b45a989e616a2248c4911f1537fe25290289b3b127c7ee469188761a426c8c47b207135fe275903e9a1b13bc8e4482f9a1a1bbc322921916c212ac690882f0b96038c8ab482f905e40ea6a9d1c72141343618688f499c315749388c04997f191c2ae911c993706941594c99807a0d541ec90a9204d325e10d91209927020c4c945d38dba174a631c27918ab040c7254c3d9cca165a618c1bb0372497a223c4ef088d306660c8c31039e073462a4c319832313c0e88d52983306e40dd81bd18d92eb65d681b3037240925d6cbad038249925d6cd07039e343259bc00d0036023c1d24b239b2233d41268dba962b31cc61e824d18c52be617f8aef8c8243ca56bcc991936093c64b4a8f895201ce039815e93db085473c42ab828e0aaa4f4cad71191279e28c8f6c93cb162c16781d893c7172c91649e1a20a03c24efc12d003e04f43ed49cf818e21923c5c78b0fee42d2424c7ab0a09105620a84e508c2119c2828fef1ef920ee03a83a0904301842b58f34902f13941d4868121ed1e4e320879281c7038c40747938b8a3efa1fac5711e6900461988011003a128c2778ebb139e13bc57740e381c6208440f881701c620441fa8823083a125c27385050f5e1e7c008801d0036005c3c98f3b1f391e4e40f881701c620441fa8823083a125c27385050f5a1e447f3880b100e19561758f9087eb107424b89df0f56141455384e1096612c442488190f26200c41285030b8a3f1479c87f906b21e3440983f51076128405e813b03020c1c32a49df9d42270441289a91092200a3c9c5010f2527063428fc48f2726a43c9483b894213c41988011003a115441d8eba909704ec83f4841861e3cfa41fc4a915bd20ee31681248f431a0c27c83a90f4120ae21d8333094a2b7a3c9c68702e107a6246879281c707a4412881101c6200440f88391055052e3778011003a052c744812490731bbc934414b8c8a1bbc28083310946115426486e320f60c240a548319382432c1278259197d1ffe18b81ea83d320440f4881f1062205c3ff8011003a006c00b88031f3a140c78d814721f2272c05e841d0b8a3f6c41c41e99076207c17f864109321a1440b81e9213520ee07188009063038c58a482b830a200a071c0e30ffd209e1908324902b369c366921d24351b366d38261243516ee3778d208a4315f433c41e98b76207a071c81701c61eac40f841d03d22a9c36641e98a42)) (q (ReplayFast.packedGroup 6 0x39443a18191038a06cc284850b04621c1c14a8047166a2a8c5da41538502075c0a9833f83662cd20a9c28102a60b545d3828103ae2ef4171c2190ac6070c7248a6685af14e458c42818382075a119c43d087640d20ebc23303ae08a4587828f05020a6e0e78b1a85030444594423383ae054c16a822903aa026421e843b08f611b42a9823305020a345e48bd70a9a08642b185291c92163c0b18f0710a50a060eb85530466054c16a8229048e11e423d846d05060a0414d856305ae0abc10c8e4902c6091c0a98283053608a423c847b05aa0b5c1578219052a0b8c0aa8a8b14a617b401280f904622a5c3a342e3914a0bac45742d781c2014493081cd14e10a6e16a82d70102062c21a843914962bec5f38c1b004a03e42f682e303b61ce439e87431caa1f3c38a8a0d013e0a6c1dd8ff317e20cbc29b87c108861ee41ad833e85c7162460781fb183e0c8c62942818506075c2a9823302a60b54040871f192e2bec5f38c1b004a03e410b82e3052a0a0238fc2d515a22b242b182191c920734528428185024972171c73319062b42119c1d70aa6054c16a81b908f211b45a882e316722cf42fe871f169a183c33c823316b11c7e0ea84390bca178c5a28b49000a2d041c58e5e8aa7075c04091330e7a1c542a981b90bd62b62222c4451681154e04091330e7a17040a982d50aa606540c9871f0aba1d740fd85dd0bb62ffa3aec08122661cf438a85eb15cd1c7e04081d50316026426b84d3087a10ec21c843f0a52295c2d681fb23c62b9c5e48bcb004a03e41978707008e06b43ae801e8aa70204899873d0e72162c0ea8e53039e07342a9850d14da29d414180051515154e040818b048e2bcc5e78bed004a03e41418c070bda1d0c19785370e0e1ee42a98e588e1b178c5dc41d79616054c16a81d685cb0b9489941d7810211e42368ae317422e9c14181d7132644cc5dc8bbd0c1e19e45e2823386461b7435b86f483af009404082e482a7054c5718081004a0a0407c80250102091c119850f05ca07720a9c0810a221c3c2f5808102a607045738ad505061c343a2873b03ad1c3657e85ed048e30fc117913915b20a549308ae88a23396c0eb415382a62bec5eb85110baf07045904511804a02041418c1b0bae0a063a387150135054e04081d5087244cc39c81530a222b9c0e08ad505062bf40028aed220a0a02288c7431ca202040c58247004a03e42eb87a504660a5414c85090a220644004804715460b8e59c8b5505062bfa0a9c0812266177439c874302a62f3c603828303822c6a0a9c5d70bba2bca088c43d087214fc3599148813b0264262833709a60f9421c8443115626c40a983c71771019e04c84c5066e134c1f28439150619645294005813a0cdc04c854309a610e4262800507ca019c54183c70222066c4d8803f0886294a088ca83078e0264262833709a60f94103907705d6044452940678132019c103907705d6073404c84c5066e134c1f28bb915c60f1c088c4430221019e04c84c5066e134c1f28439033600fc0e68ae30cb22ee2031c69714d90016307810f013a14dc014832f0102091c2a1818b087210fc031828105c6299c5718ba1177a00fc13d858b22662df439c82cf0bda1d0c38687b90466154c002857d06d6019c09342e3813a043c30780630502183c0408247039a2a1c5298a6d226609ec39d8a610ed60b3c171428185021a5657181cd14a5018e2fe8029065e020421c847b08da041c22181630d2a09d40fd88ab02a2062c5338b7d177a018c07c8e2722651a56236847b020e058c040824708720a3432e871d11361a545de86c9a266398c2f546958872073479a81b905762964150892c8cbb2e84306c1cd14d9027612386950c1e02742f7c029021e02042f587110e1e1c7c72d91331f162ef204ec6950bde14dc197809d07760f042fe86c9006a183413d8ae315e20e5c75a855d0cb9183608780810132135c269843b087e11e423d860d0aba01447248c05003e0abc3aec217012d183689987390e7e162c0c5875d0bda18323aec7b90312154c5a283971d691b26307810f08f211ec2368afb177a2fe45eb827b072e3ad48bb8b950aba45b433b82cf05622d44378829913f5027634a860f0bde00a419b810f0102026412384d3098a1d743b7827b013a0f7c1cb8eb50aba028c388870f0e86396c8998bbd172a2d4416786c88edf00a4040876915f5027634a860f0052043c040854304f602741678b950ed3162c72381da813b14dc2fe802901021da41b5809c8ed311e423685810afa19dc8b686f1141d1d763078537065e150c0c58ae717ae09ec2c58b8103b617b439c8e550f720cec2a9872386d615f234ac5ef0a1a026410345ef8a1a0a0413a81fb05d617ba306cb7d03722cc22f7c60d0bde110c571865d83722b62306c54308f211ec2ae8e49180a295c10c82ae8bdf0264262833709a60f9421c8a2507820f1c5fb8bb9072e07e42dec1b9169907e62a18ee2822310e4512410f88721974581810f167e40942869201220a07e40fd8283050209d45b48a9d16e62de45af8add16ba14dc0884115887a10fc121410f8cba2c0c21c843f08f611b4306803b021e17bc30681150cba2c0c7df810f16be2d8c26284d5050e07f43638b7916e61a5c2de827b203627f46708b6e8bdf05940934115821e2d7c8118fbc821f) (ReplayFast.packedGroup 6 0x10e42628ff31cbe0e2c1f14279887a10ec2ca85490a5107d62ae81f5039a07445da41f58aba07d453f81cf14cd08ce21c8e5311d6110c53a41f58aba1454002810f006a066c0f881f517fe073c5dc41f58aba011c6014191832215740f2caf3039e2b8a0c8c247000a043c0c880470d2a026426b84d509a610ec21f847908f6131401a8e4900a2007c106820b03be281c374818315d2394c2a482e307ca26b44c683011365064621e843b0872142456a81c503862bcc5298cdd0aba441455e8aed00fe14ec0c887350e2a027c17181118b2a3caa051c20f1c91011e002810f13da011c16f80a303ca026408882090501044630782930466158c57f81c51691028e0f28005021e166c0d98099014606f458d40a385be1354262860f04f208243638b1f1eb62c92023c1e5008e0014087824701462c2c5618ba100fe07d429a8bb88147011c002810f0146435c59a40a383ca011c002810f03422e840518bad051e04445e241e5800a043c2cd829b008e2ed40f28ba103da435c21a41e5808e0794002810f05be14bc2cd829b176a07c438641e5800a043c2cd829b008e2ed421e843b03ca0654268852883cb084c0f2429b887a10ec2ab85430a51011e0238005021e166c21e843b0536158c1078529032a079214dc047000a043c2cd843d08760a6c294854302a50a6e2ab8152808f0014087859b008e0a4c13c829b0132082411985631759011e002810f087a10fc16b828f048a011c0dc81cd03822bfc89e8a54808f11e423d80468a17158c10781ad0026175216bc005021e166c13c829b03ea070416b42e395ee0f1c57642d7963e178c58d429b800a043c2cd80a3051e435c13c8bac8503001408780a3051109e621e843b206d028e21e843f08f211ec0f28245008f083c10982b2800b09e402380a3000a0a04307827503820a6a140c04704f2001413a828103aa026410282d6800b09e402380a303aa026400282e304fa142c30781cf15e5142e57e8ae709aa131457b86c7040e3d6a171c28104f1001613c82e3013209e405181d5087a10ec0028195040e163c30785290ac6054e0e78152800b011c13e80050a16028a2a9cbd30bc62f3a285c4c5010207540c584d5087211e423688eb0a5e142c3618c210cee23c430088ee8a5f0c94471450b887223ac40280250132135c269843b087e174c82880970bd6216c444871101da042401a870b00110b8e04c81d504020b5e8288a5e84f3011c13c82e30146075404c843d08760b5c1008195040e163c3078529176a13462b18435837a2cd2171c27516150b5e023827915c6001421c8b0b04fa23ac19f8ff31cbe10b442d4279800a028c16b8279004e02041238ba1178a1c745d385d315861de429a87110e262ee4728876b0a5e0b8a13cc027008e0204123827885af009c0c780a30102075404c8247040a183c2688bb484f309e416b8bc0800b011c0028275086a142c0e08baf0bca2ee2285cb1f0bca2c5a284c027004a2b5221ac047000a09d40518081048e183c21a80250a1614245fa450b8c1e179c58d81c1176911160e78b0a886b111457840058146001457884350c1e11162f38af2886b2bc404c84c503aa134c103844515ed001604c84c503aa10d410384d307c6239c02382470872142c2a9827d1fe616e45fa8bfb000a2faa2dcc3c119e1154e04084390aa60f041e18b1f17de2ffc88281c31505154e5fb8535162d142e04c84c503aa10d410384d307c6239c0e78bb907862eba21ac0a30c1e10d45fa81cf175d142658b84d1a0de14ba21ac0a30c1e10d42f38bce886b0204012809b0e261dac04c82470e3a10d42f382e38c1e163c5f084d1163607040d982e3169113461238549224616e221ac60f0b1e075421e843b0402065429485630bce2ed40a9c1b91691011e051804703aa054c21a8b8b09a2183c2f38b8c89a32e2c04c84d3098a2e44103844587c6134221ac047048e2b84051815317021c745c18025010217ac388870f1cb610d45c88c931582174c5ce4435886a183c5c644359ca2091c21a852f160d10d62c7843d087615242948563037a2cc20a9c1d502a62c1c0e08b7c82a70a0c5be8b9902a62e1c002835b839e2e320a9c4391cbe054c0ebc1cd14c1054e21c9105071a2e342f38b8a8147011c04080a3172a1b2457040a383ae02040ea8247087209f40a98ae3177a2f0401291330e7a1c5405183bb0bde3fcc5d5415382a60d6c0dc8b5086b7054c0eb827d0102075421c91330e7a1c542ee81b915b22d545a48025000a1114051433f9782110c5d541d78102075c56a86c91641075e0a981c1067d054e023815303ae2b9c5708ae304ea0a060e08ad483af011c0a981d705020d6c21a827917820704592443597420704587435b84fa09d45ec4281808e054c0eb81d5087a10ec21c828106b609d45e7855d0a86001452b852917963fcc2d68e5286b7009404082e506b50a060eb828104ea17741adc5d717790a062ee8bd683af07545ca8b8116fa070458381d705062e642ae8543000a295c5c381fb1ca508c629c819083af17745c64153808e054c04081d70d922e520ebc2470e3a020421e843f048a0a843648be682a7011c21e843f15c209140a982a1059a2ba2023c047059e054e12387c8808f011c0eb81c115c5011e0eb80270102062c12380f90502054c89987390e7a))) (q (q (ReplayFast.packedGroup 6 0x52e09984d109ba24dc4888893030e254c13986d908762494847814a887709cc21d86d902663a44449443b830e254c34684dd047e3034213c9cf119109ce48884d1030e254c301893705c204cc449868705ea1a34264827322ea0b5c21342738d0e134417a81331126244449b82e1030e09cc48889530c061294213c6331bd509ce0998893122224dc34384d104e608ac49284d515be04fc32885011d220ac418982cb9cd64152139c911126e0b8417a8d8c830f04cc449881104e60b2c3468187047d0b2e139813311262444268893705c2204434382f5030e10ec49242738266224c48884d1126e1a1c17a84dd0db209cc3468233047d09ce74889251b12052e79f88c8826709cc2688133126e0b8434382f5029a1a3426e89e9181a35ec49241338596241409986ef0296061493488c686eb0614462414b826609cc16584d10cfe0b8424c919d030a240c251814d0296139c1ba85fd0d421fb43d98ee70a0a42fc20e85091196233c4668e230682109a284c6ef0c8a1404187853b1a410dd637786451d0d0b8e90f857c85972d6c099427391ea29dc461891109ba421442f413384e6246c13984d10d1a04cc4c089410c060b141659087047e271449742cb8d1a1a1c318853f223e09cc099894113020b14843823f125e08ac68981c51b0104ce13984d10d1a1a1c4c0894105c204cc318854b0a8a15bc162860309b2132433087d70f2242b4476896b07ca02c4437413386ea0b2c13984d11302234c16282e3020e250417082c50c0629144c787df12d61c9c760813300ca257a171c4d112822604847892f0612194417086030d1a1a1c2648c2f08b612844af856d0cc21f5c3c890ad12d632dc171890486eb09cc268894113020b8424f867f233a25e2165c27312a10ade086894e84e7053426884dd04e6254c49b89111d12249460689e884e709cc849908704e606144618273123a243415f863f029a1344165867f061e1a542fe87c30fb109ce1658499029a1344346868709ba13642648273058a061415b8509061e1a540be90910c62152c29f854508ea30bc09290a71cce0f9484a860306ea248c49d863f16850dd67448fe71252249c3f5842306e914264628e89118d0ade268860309ce1a3c34384dd09b2303446388591fce1fb43f587b30f3e141433084110ada42fc4658509119909ce0a684dd04e60adc4988c0d21d509ce13984dd181a0534875427389a2250c17082cb09ce1a3434384dd0cfe1324498818511aa0c3c38385fd02fa11d4617810704e61d2c3f586a08e0f053434ac4dd099205f48488475215d0b2e0a684d10d1a1a1c09486330d2a08fc16587071262434c6d382b71b091c1e30182c50bde3614382c92d045624fa165c68d047e1a1c31984d10cfe243c48e8919121a18fc15f86010fb2373c6c286d9059636ba34ac4dd0d2a061460688c28d9338a434e469589a2137434a8185181a231a34ac49909ba19fc170919d030a30344684659830a235a2f7c2c5021a181467644d18d0e1344450895509ba260c0c288d710e6421448444d18d0e2554268830d12111346343895506561a1c4aa87c309a1175e11582b91af91346343895513061bbc4c3849709ba210446b894509a21a3433f84c90ea624cc09f8e9122ea0b5c4be84e30c0a05840ae84a900c2258c2b684250cbe3b9c2e9c4670b7f3f543d745b98a8214fc75d419183220b6229dc4dd0992128c743867b0aae1fa229ac2631a2d14be36b832a8a1334349178ec1016238b2268c687123d11163008918887708ac6c6433f8a520b8e0d2916485af1294617429b9d1e3aea147ce8f0a9a1c1213cc03f23fd08ce34684ab03eb04fc748819fa2ea05820ccd06906d106463b287b6830f1354280813f095639cc9339069249904460a380cf0305019e2dc8efd17ed011e23c847b055d009657b8c1308862fba002c005021e00940dc81bb008e04440f88066822300940d981b91615011e01281b9008e2ef42ed8bb880cf43745334025804a019c5a680470bb62d42033c067000a043c07cc59503e215242df4067804a2bfc0e08b34804b011c002810f048e10e40c8802500ce03e466e855d022206640e081c314ce44145dc81870bb61cd45688bf10e2a01fc5c441998aba044459085db163d044621e843b022103e603380f9088a2c6a07cc1c1038a2ed204ec8df11e60c0c45f406783220014087809909a610e426281f504f203e40338e4900a20a6c10581af03be281c729854d07ca02745e98bd90cb22f2a04ec43d08f211ec0cf82ae80cf03e4002810f03ea09e40cc809d14da2a2c0f68e5300ce29d204ec0f90332001408781f504f2064423d846d039a2e840f68e531782058c04e8baa83330a0c32e40f9800a043c0fa82790322026412384d3098a03e4119827d0a9a281c14d8a8314c2299c0e78a7f03320a0453883e514ea082c1e388fe84670b7c13c84d5087a10ec26286c7051e14a4503829b15062a2c119869703c2242214dc43b087e00d4897428f898a135416f86c70132134c21c854f032a0f9447588f111ce461c221869717dd063634b8c0681f309e40e681d1051e009404c827d16fa2ed40c680f919ba0a04561829b17550a3e1478bc0853701fc0248779065e3b6a147c4c509aa0b7c363809909a610e45da828107ca2eac5dc833f0d2e0f1c51f428189a6) (ReplayFast.packedGroup 6 0xc7c4a786d3028e1d7683f8902863f1264369897f0d0a24b418f864124fa253c48c886d12ea25ec913897d09ce04bc4758411083a02c43ae897092eb3d044ba87f68da725fc4688b2914a221b44a783010d0a47444ae8495084a2cb44be90fd0f563a8436986d112e228b44814b2da3a22574518897b0ada3ed448c82ed0e62240a594c97f11a20c04342892d0c822944436894f147a25ec594897d09ce43cc4758aff12b928f67a087f70f3e28f2594c8d112fe24b4180816b0d0a1bc4777832d12320b7c8104b2196d623aa58fc50315ca3c6206ad09101aa060257ac4c909b20f7a518c6f109562bd476e8a310c260c1458f4b0189562c0458b4b1f8c9239cc09f8eaf100a45d41584b1b89e60bbc2da9144963329dc5d64b17861212ac377903d0dc52c1e05885b304092c0e20780e2816702cc7fc4aff885a01d48d843f7883a0fda57dc5ad03c2081a579c6450dd12bc60548f3695d326e47aa4ae187aa082256ec4b31f89276e06e90ab2235271618389c489730c040b5868505c2408225bc4b9096d1d5610b8e7a896f12dc779429d8d02190409b83031d3e1fd43fb87910eaa1a7435190410539127618089da87eb127403283f495b32eb460c803522dd2b5601d91fe856f0adc4494ad181ea00c40794ac9a1b2352a12bcce31a4e095c6be4ac39b86365c1268cfc93e722c44f947138e26361c69182651b3d2b0660280ec8aff14642bf47138e2634cc12c8dce8e671ccc8a780ec957b26a488c4a978aba476a53bca9714ee30140e08a9d8366356254bcd33039a06e46268c051a2129fe53b8d33039a313253bc1c3038231d2203c333066a101c0714a718456361a52fc2ed11b913a62748cc694bb13c434486190d85295627c919a94a710e49214a4b8c9a292c00f4a51913623440c28978949708ec2fd4a25944a2362522c15b23fa2d2a51fc015001604b2518c4ab1dba04fc753827f242528960c288a2941b10943fe4a0781aa0e924fed1cd01c63d524e9c039007620c21e4c8bb09ed0556766867682a3108419c83c8829f05540a7815118b505566198155199d2716378832a9367024c0bd49b1892e14124cdc2ff0606266a4d6c4f11f0e3a0c4db499d89e2116a4c9c993199e35bc12d8d669327264c668824d1ad1264e133824f1999263628c9174908f363c6d6824f1be10a3e423828f199123fe32482b2917b39ac8348bac9177003486848b9849e2c1a457c033024922ae68188ab04ca099c66448ab99de09bc69948a59b5e338c1378d268a6b229429a8cd6914b092c1268cc290a71d8c420c4ab1db920ee2a1857a86531bbc19486e2900b15747248804905f0c247564805827e3de471785808fd319440a382b30fb3494464b81808faf13cc4e947cf807e45d428c819c8f9342440a38181055649b473d46e38c8a04cc37147c189de128c75d47b7885a16d41f047718b6a13cc5d9476f839a070c69547658276457c79f46d589de40620b3c4070812170405e81670da91d8e11f867d0bee4792057c4db099602bc21480d107be00dc077475d81a203ca3a9c4231f191d2e2fe8a308e8f144c79f47279f8e3c9c2f444919fee124234cc5310561169e29986950d32169a38fcdad0bc636aa389c24b049e3522386c86513d2120c239883a8e1704a477b828a8e0f16bc1f246df89e2464a36bc27d22a91a56299802906751a3e20e88988d1b108c44e44cd8a2a133233fc6130bf5198627983e28cbf128c1a94631847217ea2f9c4a3091116ee253839c8a77038c2e8909f0b990e5645c8395091a124c45e452f841a03b2292d0af02511346346868f1d664292256c49323390e261c484ac89171ea48ba82548877002c7e642d781620f8a147cd33049a348a119c42323be39320fad179051d061e0068fb8829704ec4ce8f7082671344099814b030e243c4488941046607d421d892283eb07d40c3890f09a2052c0998891128208cc4a1868d0d0e19fc26483091d2245d416b8633091624e48e888628917180c273856d1dce370c67e87ad04be411a0fac187121e13440a5813311222504119843b124607d425485808877250c30184e70c7e197c49c88e107e6218a119c80f247623e20c3c4dd029610ec4208233030e134433f848b0a5e2d3c37785bb0bfa0bec186890505c2139c85087ed0f663b9c29287ef101a499c493452582d6149493388ca8a5f0b8429d84e70a5e08ac74488d502d60bf416c88710ec61ecc773896107e623ba297c52f0a7726048da88d28a5f24c4284c60323663f9a245c6d70dbe0cac0a5443b8d1a08cc11f84d1030e052c099889d111e08ac744889f0dde0ad46c34233826608cc44e814b0612061c26884d90a5e10ea222c425106510ee27385bb113e125c7f387ed0f6614147738411083a225480988988467052c1848651030e134434684d9065604fc0fa82330dae0abc238848b095212948ba815d00c210ec4c0897912be35fc3f58edf0822106c20389728877139c21d88330a0a25ec3d687911fcd10ee2088425083a101c4ad42738be614120c3c91b09a2061c48e849709ce04cc446814b0cfe23d4186827312263b9c3d687af0f221e7c79d890d064a07d416f84a5088a1a82139c56f12361344273814b0266223425481f5121a18fc15e87fd10be107476a891683eb1a3418481f4830f052c099882f1119)) (q (ReplayFast.packedGroup 6 0x396c19d8507221a43bc6ba469580520f1c34a8e57014934860e18d3c9a2f03a403c4d0d9a7a07046d44cf1810200a46788d0d0e1e378c72d8d11226637a2678ccf1014934462ab8f589a1b0db41e0852d2221340e2a38fd899fb378c0e78da899e30f0c1e08de724ae3752671c1cd1b5133861fe900c947747bc4ab4a37926e255c17f8924946b28d451b84211475335e063895299a325bc19c89648177165404a80bb03d5333673284de99930cb44a84cc792a618045f54cc389da40722cec0950b3932de4c185a512d5295687785491aea442c04082e51bd112763428a550fea127250bca13142e180450c4cb58d0212b264dc1bb1a21314e8a982ca987f32fc9264c338ca6326a4d6c0ff218d214e37884ab0c3e26b44298712985f42c48578143242530860ef822501c2087a248c49118392d4e01980ec8f171bc458244b78c7a17143c58359096d1e2e31e84fb0ada1e2c1ac901e969712945a9920288c311845a587e4983729f48a14c0f8c523d7a601c1071e512fe62778f168b7316e42bd43f78b8a0fda5fac12309de479a5f8d1bd01e92cfe1d38b3e97771e347be4407880e2eea3f4c3150fd11c1e27987068f6f02c43db4a5f85de297a3e7c27b0f9d1a561e386948cff190c33f4bef8dde3a8a5f5c131129d111e252844697cf00f492d4be1895248ca5e4c51f24192ece28a921e942b120450a410d821a46125cece71050a3b025cac13b0f312e2618b84d081ab04fc18880d486c713fc329836288270ea42094b818276403a5bdc333066a2c0a5bcc68709e21b7c7af8ec289a3134477c4b639b5e349c12c8d7c938f12ac31381212172271c0ae8f6916c52dce2d091cf098e3d8c76149cb81c613fc4e5441388263eba5b7c4391c9e39a25b6cf011dc1111e08f84468ccf1eb42d1866696d3128c313924496cb3b1c48c4b63a1e219e25afcae50fb52d7608c810496b710240714b598946187c798435f885a0d7a5a8cec10af92d2e7508fa29687038c8514b3f817a102a34cc13b0a0612ac5d8869902da418259ec64924212c7e16582b0962f02c4801423586220abc15982350346494a56ac13d00d20592567c4f31d7d0d0e4ff83e107c60d0c7e142cb8596122234cc13b0956192458f8ea7241e3d7421f80ff0d311d061888d3a8e3719dc3a0867a817f1c6c05f4a398afa2eb24ffc5b3224d26ce3288315159d25f618b897b2122038c503497b862e278c06e848703011b9e328831502931b9c0a486e892f30c5c1134975862e08922eac5d513da26ca4b4c20315aa081a49fc203231e081a496c3850a6124662e580e31d65240e7648ffa905b135c0bd47e7900a0ac23aec5b51e411b4e06889fe8cab03447a843f588360fd218fc0c900bd052634386fc8223051c08880cf02920d143da4131863e23444ba81308ba70ecc2d0431f927e0c7c2e986f1160a23aa18fc5d312f20c7c4b4842309ca25ec24b85050f561d4475086551de21bb44968e190eb9174e436897d127e1a0c09887e7063e25a427681730ba624b417e86d312fe3bec32087f50f22393416f8325064225e440b90f312e220644ae46d3826212ac3778f2f12f217f458b45d3826224fc3f3831f12d225f427691d11ef22c044bc895d0da601844bf849520da437c2b885d28fcf21b449f897d12f61f9c496908f123220b451c88ea905b1f9c496882d064a0c34481482d92f625f4847891905d623aa3f3c97d0fce0b7c7c847e7826247444ae831f12d213b43f38978899b12ac378882d1e862dac79e84cd1c1e3b447f84b298b4a0a72590d0bb040528e63798b6a93b701bc8df481980ea41aa3f3d1c71c991b4e211842114710b1601a8200830719148818ab0826324fc162813112fa29444d4897f138a20649138918826325e444d8499127e0b1418f896914a204c449690bf0da61eac827897e82632944162813112fe25e418f8969102e25c48e6886c82630c1c32486ef20f604c426e81828f87131c26c86c2872b04cc7c942c5927e25e41628395063e25a44be897b217e1eac75087c30caa25fc46886851e823edc7e28fbb125a0bec48189710b821f9c0a389da8f8726a452842c5927e226c1628979072a0614468831f12d21a4c379830f0f8608ca3f3cf1b12050b164bc889b127e25ec590891905c20b143018e890fce3dac528892d0c762ca44bf4b2d8a261d922d7c2ed09e6188441685af1f61060e0a382b3192e060a594c1471d952c6e1829212863f0eec18f897895d31bbc1964819913649f4496465592fe44b44bd427389ce1a0c1708272863f25a449f894f063e195458d475d9dde246232ac75d0caa24b4574897b092e21b440c84e71d1224647a38ee70a0a257420e84a900ea402c4b891f1023a401c7104ae9863e1954496875d15d223443778b4f0bfa2c5c58dc97d163623aa58bc2fd02d6139c3f788eb16d62462574c819027626a41878f3f240e06044be897b09ce18fc90184a912ba28b6212856d057a1ff23aec89b14a2253c32a892d063e20644d4830f12fa139c369897b057e18fc43690c10eba1ff4212841d12ba25c41a2912a8ebb20642b68ae912b91b4e187832911d519564a7831f10323bc44be886d0da62c5c8e8897b12ba109487e87ad0f223f9c475865512311b4e52881470eba21b218fc94f0da60c7c44d897590da212c481431f90da) (q (ReplayFast.packedGroup 6 0x3b944a64bbf89ce278c18b894d083a2a9c3d687af10ca1e443bf80b10d460fd42d18949177e10b448c852b0dd1278631384a30cf104d649b889305ee05fc4aa86830932191416f81350466252c47d84e70932278c4a6841d0a0a21943d687af019e02c43c8877f0d460fd42d18949085a27841f0413591f6139c24c864505be278c492894d026a08cc15d841d129614149238b9d0f5e041c4a4872522d135863138d4b89463af2268c4d11a96038a0bfc17f12a520e632c88a0868b20e41a24bf989463dec3e04bf59d8222520bfc6570fda05fc47d47518ea22dd63ea8f3a82ff195c5ba86570fda05fc067886482ff0c5c0bf818109ba121c8ca4b758fda109a3cec43709d61e723f6c2df05d60d1447888ed11de23843418b75092e139c11988e70fd642843f6815d0f663b9c472807510b51fae2fe86010fd52dd6083812116ea04c23f5cbf902610d1617588f111de222417588ed09ce1264470880705be08cc4738d61117e216c8608bf521421fb43f587b30f3e3b9c70b88e511be0d146064bf58bfa18045fa81309ac30bac88a4d4d89da1e8232ac0d10caa12140c04d37829a110469b4d4b8b9614ea6a4c60517d501ce09f811d00e534f60838ed9056d34ee3408685128934de09486330bdd34ae32488149a4f05ac49b44d186261342691c60109d6412415690a09a431dfc1fa4d178ade3ed268ad12f0149045e08b81049843308400f4d0da1462fc266ac64919a912760b5849c99ab3a6409f8cd49a1305ac87049dd89f62772664c14d1c820aec5004c878ad63322502c8c3057223124cfc98912860c0446a43eb8d0a321a0ffc1ff07d628120ffc1ff133d33f618083031245306e55b8c1a940f031c46449a1a122281a4cfc9a1133d33c618b80cf195a02b41d2429f8c7e0a7a66ac277055d33262fe8ebc998716946614cc18fea1e446614cad819e03b2642c4eb23310dc6211887e83e307c4729436d86da0dc263cc11b0c212d6e18d83a4946b040411e43719bae31e41b88dd08bf71a2c2fd8e1a946728cc51a4335806a0672199c333066a2d6a640c00f04790dce2a183731345173e2b1820f0b9d0dce2ae915100ba0dca41fc83f13d131ee343908c98ef155c1fe8e3698c3013c71a4431806a455203cc03508660e5c218807914aa405a628ce8f0c5a3fca5eec4a3094e397a295c4c90a552f6e2648fd097b305ec4f442d582ba27a214bc29705aa27ea1b9c05b18c105562938335123205521b7c36f18a235321b7c36f036e3424692436f988a06d4632436d86da374c1b98c7686db0db41b78c7a83a7072c68a824d1981072e125826319a907260e48d37188a074c69241c98396071c0e48c7a916322c416088b48397368c0e58c64960711cc91a45f3887217ca554c59b1c6e2adc0f54a638026003403d4a418aae157c33d49d78a8626aa3b4c503249d079e0f781e68af300d44eb40a594fa0ac2050c03b00860f92000c0a10002029229dc31322c114360028aa8870f2f645e5844315cd066e0cd8c7b039a368a0cdc1d1039e31920aac333160502de1b5835080ef02dc6ee8c851a1a055405b8ddd00ee35ec28681fd1d6e32b41b583931a4e3752051c5570145055605b8d2b1bb902de03b8d0d0a9235ec05b83d7195a0f4c6ea83bb02aa37a42c784331bc614b40cd8d75010244441b58387037a35821c3c03500a2158c7248079043210a429d419b9af6343403b8549006a07c40cd415580ee34346bd80b707ae32b41e98dd500520eec0aa8d751482359a0aac0810ed101de6f38d4b1a1a35ec05b85430a1a01dc10383870aae10cc2cd83e1066244142bc85290c2a128c0aa4a55809a345a03bcd7b1a1a14342a18035016e2f6c5ee80b100ee35840dc8da888670e5c68843879b12379a03bc0510aba301403c8077070e04fc630433d80a2298a05bc0b71992320205bc4331a1a152405b8fe31bd233246b340b7867a34348878dd5086602dc65680291992378c01a81f114aa44fc2b78eef1e7a254a05bc1fd01d602da664cd0d067a10cc520850d21e235d40fe8dd5195a33246ee8d3b06d633c2664c4331a1a0cf428681fd195a43c46ea8029072e34f2640cc851bb90cf619e8ddd190232162f38de299030cf46ee8433190a32046908cfd195a0cf46ee8cc9004610cc2a481f11a92348c6ba870f1baa020472d83311fe644cc6f485572216297470d4cc99cc237541e0836f12b10cf66408cfd195a008c6908d8d1ad20dac2088cad0866168c664856b071643bc6ea8d750102026c388870f1caa396c88691330a0e0cf45538d8f8f621f1c2f44d8d990233f465680231a4234f46b4c1d11bc535260f8809b010235d269eccad086643bc6ba808101361c3c72d91331d6e37a2642cc851a57177c6f44cfd9a42274421949bd8a6626f2671c38b1cc110ce6f38d49086632b46f38ce3190234f48878dd51a56176c6f48d1119f934f66718c81086632b46f38d3d0412239c1e38dd521e235a26c4c5db1bd110ce2198d7b99c63202690cd21190135a60e28de29acf17746f144339bce35246f38433072e352e2f18de2886703ac2194a63806203ac5314d498bca377269dccad1bba349e1e080291a4e0294283852d0e1e378c72d8a41221a35d2695c36b0d29349e01483c1205e0292691c36b0d2a379c0148ddd07820294388870f1caa) (ReplayFast.packedGroup 6 0x22325b8c07101da03dc2158a6e868b0d140e18c9a95c30f4c5704b6992de16944c542c5858a44fa5b3c63d1b390c0e09b8303209a3bea435c41d10d51a76276869c947339e4075833320b1055607180d302a914c6184813323a620bc3288501027e474429885cb0595130e09f84a320223c243248439060a30cc58d827f22ea19e428c90f10afa2f8426192588a43128c324813f167a3c2407f827f24da148245ec4a3185d0cde19b86491eca40421afd15318a622f451c434386823b041af842d0c2a0d0a58dc13f16351f661048207032a38ca28dc30d0dc5055628d8154814b12ac05245afa2f210c40ae44cd8ade0af46e240a58b5e133200ec4ab15aa04fc90786491d4e0064007801d01fe2c6c05287d903592d7e211909896430bd437e8076960310e430f91071c7219e23bbc66b0eed21de5908208863f007c34f831e8e3719142558f5d0cf63a6c38d469982763a94281887715ca1a620d4cf5d0b0206a45d68ac1806a46ea0d4c13b1d4a3d740ae8581183206a4544c00b002a22b2525d1791d1e00fc8664a45a3da03b2198c6471ee5035609d830703023aac06a8e6521910aae09d83070302424415580571d523aac78490db21fe0c9419892590d660caa51ec307109603543e4445d9a9a117411946e38dde1b8a424c3f7109128be4f0813094430be419249e1861641fc4f090849437105c90b4a0d891e3cb24fec2ed18790afe17690e2853f0afc14f425d842a31da0e5c25d03950d7e253835e81670bb4059472d862a1cb23f8c2ed0fe1278e1768e6e85230bb4148428d85da0a32149c2ed05250a2e176828a85130bb414442f985da0be2179c2ed05e50bd617682f493bf0f64681467f8d1219fa4e5c2ed077926be1768e80915b277c09248a98a2e2dca2d7c6f10b5d16a617685a880e701cc7c848a796f6286a43bc13f16bd0446188811090af00cc5224805900a268a3f5c6471e651f663238bc88fa7045461e45278a4e292a2d3c3c70b4d06860d08c308f370ccc5688f548ecb0bb4192472d828e1f62333c48d0932226a178c56d14190bb603982ed05e2238a282c13b1d250a16180868109d604dc320843709f60a147cf44c1918e061444843ef830a23621a2cc59189a06d463a42eb96322e5c53f42b39e823edc4984285826e10dc0b5848f06b21e6c260872d07de47da13acea1225a43aa09ac4cb1e1d02be83c80dd01c61d92039c0af00e62542057c2eb11da01ce039895500e60bac478407380e6141449b407384ea01cc05784ab026a3a9c66a828510820c8c37c40af815e0d144f44277912e222c44a8ed7113102be13a80730c9209dc16f81470fd60bac1838eab1d52060472182b3017a015c3338131091a08cc40388e70fa6216c05787eda50223a23f3c7e710b91fae31282748ccf272c5b44073826a1bcc13b82750cce01cc1758f4f026223bc3008b6716e1035618389db13f901ce333827704ea0b6c7a784e712a620446639215129223ec254807301a9199e09a86f304ea199c175926f22311f9e06e886a8ccf09d44f4862590ca185e78d88fa84ef04d430b895684eb09d4282893704eb09dc312866704ea0bac16f9119138e04c446f848d04661a0c27386411e820bfc879812f0ff6104420e872f117e239c47288e923ee0d747ff47a186ea223a13ac2eb05ee09d2333c2eb026a23ca312c277026a1be431281ff12ae27a4492868309ce0b7c3208f4121e61fd43c88e8b0bfa3c8c4a48f0510c9189609a82df12ae1a0c2738a37124a3fd432087f50ff643cc3c887b3129239344a58b9d17d6359c55342778c4a141413b4625826a09dc175861711de0bac51e88de8c2f0bac479427784ee0b6e213895284ef09dc16d850585d6238216dc93704ef09dc16d81350a0a0bac34184e705be23cc17f86411e8243cc3fa87911d16393430b88ef10ae1fac43b461785d60b7c30b919902622e544548b9d114d185e4d78f5d1159141616d8683026a139c16f89571e821fd43fd87910f661a8c2f284e70a0a2a9c24b8a2f172a22d216dc13505b609da2e3c2c71e3d0b6e16d82eb05ef3e2442d42db92ae254c141c56f151109de492827585d6237a0bfc68d112d04d609a817f0fda2d3c14186ef160229dc5b0417f826a09d409f865102fe12ac7538cd504ee0c4c3f38275026a12ac09f86510cf20a14757427592a225544f1881105ee05fc09a88fb09ce48ac4e3886505be09d42fe86170c4a0a14141891902ba3abc0378f0100ea121468681df188e288450f8f8f0cce141213ac86509ce48ac4e3864509560b7c33c8bbf1582155c2e385cb04ea2324492893717d62534341816b086e10743d08aa712961eac3d680b10e521d7c3c891f705b61a8c05e81d50b4603b47c78bf095832efc25586450cf221944e382df1192249449b8beb0d0605ac2468233129602c4792894d083a2a9c3d587290ebe47dc16d80bd03aa2b041114bbf9192249417e8936944312345104275832a09d4763852893c723ec0bf8645026a12ac09d8501062e3abc79f8181050a135c26e867909121ba45f08560868b0bac88c4135826a0bac88c8345026b27a43f4813512a127862658475249104d64f4893711260bdc09a817f12aa126432282df0d0627845f58233129623ec32289e3177e253430b841d0cf22a9c25387af1a4225226b3c865083a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124c4ee816b1fea1fd43fd879d0e5e05dc05e83ed0ec203ca393c0af0162023c0988073065a1bbc33384e3144a34ec604848f815e0c9417d87310f4219040978411083a03cc0698899030a233a047c08f026202bc19282fb00e60cb4377922b2016276c7578ea702ba12141908061091e16fc4c28983103e24bc4b58cb712be3c046868641084215c421787270b82311a2dfc0af09c612342df848d09c6259466885711dce10947eb448f82ba018403980af065a1bbc1928ea70642023c4ed900b245604c417d82c5050b26144c188d3103e24bc4a0895f1a1a123c1428761885225ca162c0af09c6123416285bf9a761d842338641124e15c477384250b7d1d8609790f30822204c686444592462bbc49c42c5904a259468685711dce109421487af15b625da047c13100e602bc19686ef064a0ccc1628839088a22440bf8cc7060a023a222d093095a130219ac891111a111444a42c5930622744a084ad123505fe448888d02fe20ca047c0b1011e0b1407680f720fa1d842148a6f227e067428b81ea858b298c16281eb0b2a145c19a82088e07251c45184ad1241023e0588f11085a0b14079808f13da0f9c89a433380e602bc19686ef064a12ac75391c302ba058419081390bae03ac072833317e1175e89f81df0422084c5bd8f0085bb0614320817f025d09de338923c80e729cc2eb807321d506463f4828b20b208a410081d505b901ce0399125120901ce2eb8839032201cc2eb91250f42139c05782bd16ee09da2ebc191224a241c484890509ce02bc03983f30b8f23dc31f82bd05e223f20c8c32d0de6456c0c88c31099f02bc48f891d11862434273863f030a22341f98a2d12250646618819109820dd42eb889e832302bc1f9832505f609244c388d521a6250c4b082e109ce05ac34181911dcd0926124893318a6248c49384e70c06354a124c2b90c7e270c74488d70e06258a0e5ccd30396097c1248cbc8967135426790690d15127e34590b28537129414d410d89c60432230c49f0b8d0c2e31e84970ffa12cc7a440af88c202bc177885d06160c92230c0af0f16118405782ef10b1118623080af05de209c1928173015e21c44308879026e296c43a886310de3d043429053092e1fec42f87b31dda04c42718867154d209e057846102e60bbc4134461815e042e3768b048213330c23082328013042c0848008941735648a78c7493ef073c64846c98b4a1b2485f46738ce627dc15a8a0a951b2514377898b1a762be24e6cc59128916762ce81ea90e7095475c87a888c7260415c8463128121a68748fe6909324d44a38d0312411fa614980ff05151f9e49788d3130a250425c891a8bb3251c48786030bb11f360c28c308e8f35fc098468d8cea30642188bac8baf2284744888e898700d45d64331894e0cc2194c647094e4222156c68d139902be2618329055a02bc52d8307028e060405e887310de21d4273849910ba03743f3886b1091130e0578854865302bc15687e914b50ab615680af10c6296c3e6851324090ab615680af18660ca2156c861015e0ab4438886314b621d417f851314b6424419282ed047a175c42f42ad90c221bc43882bd055a21741869204815f1d1c05786491d4e12ac43482ed10ba0c1458d8a8d01fe09fc9078ec1098521a605788598e622172057c8730e8e2ba442e80af10d11d8e1758677895616bc33a867724023fc2057c2ed015e0c8c3b1885f10c20ad46c3822b10c502be057886105da2164431486990ba2ba43a3832510d221ba596c777247921a62898b2d138e04c4430848d09ce0bec431868310ea19047fa812f0ff61ecc433c2fb21e642fc4358867247221a2596c86310c2216642c88750972217a404c80916592ba63a384ab1e5e0ca4377830d22e22ba417685af16312ba657487478e8e21c24f7cc2f12391d1e3a389ef060a21724f7c87310c64814437850910bd1d1e430887113de2174439874706170c2c42c4747857a218c31f832505be348c0988859027641e43a384cb169527be438885d02e627bc618920516d60c3437949ef892e05cc43188610ade0af4626917f240a0c3443a4673858627ba14dc5af053511c651f815c869311c41a446598b56386c7668672895b1a0c25643759862130487583751d121962640c931113e49f44c44add92be25847448926938725044a189231272251431f84e705e112b617084ac93830e9c7c147df8c7a15bc332917f0faa1f7c75087b3138242fc4678fc11199267e443888d113e125c68b493d928e22444a18cd50c7a15bc33287d50fbe3a843d990bf12763f0449e8add22010fbe1f7818505062352159d0d311aa26244cf81370c823b3c15949978c7e0bc241bcc81106d1a364e182fd132d09de447889f0c7e15bc17887fd0d1a107413b4d21830a231446c927d1185340e744898899ab126424f898087ef18f424b80bd0ade19943f383f70fa9331e4518887111a12e44474c9b86020bfc462446385fe414c2318f6e98ef30f447b4c59931624cc48f927d11411f3643a886110be49f442a42ad90e621c4431925510be139c78682ad0f99314e499892305c22432626c87310b221c4431908f10bd30f647c82ff121530ce1878a5a9863234c4c1892f1282246c8478980985f261c41989429793136c26583df03fa0f725dfc185173b108c4664b73a126) (ReplayFast.packedGroup 6 0x223a00dc00305da133a00bc0d501c20c3c0d580e3061e02bc0d5800305da04cc091812f1832006c01a807b002e3d5200dd09100d601c4560801b1ea904be4eb883b0ab21ba2091c0af175a2e3c50490c1001a02b48be820481c70c3c057865501c643044dc858109863062070c00301aa0bb444583750f9a230a06ac00305da04cc05780d50dde146c7fd84ab17de2d3c5b08ad514823b440ae8165090a04e42288c8b0cee3c44554839d030610ac10280e320b1035600182ed0266140405780e106120e54566882f23a604542b1853101aa129409180ad0162029c27a8171025e068c1dc8103003d04be176856322763924238412380060bb405780e1159a045429884a50c6604c4099830923a620bc2b180d507e60b7c091821b01e6104409789810b020bb431989f511a615bc1e6412f8b022a9c3d6879113de15bc64286010d060f344634123815e158c64b8e4901d903860578123025e212c00182ed07e6055c414830d0266160433980e1020e064409884a50232047c0d440e182ba3da403486e90b960384519842f16ae06f46a8415780060bb416f81fd128625b44b08495046504be05783f300060bb42c0812f06460c3c0ab86731b8a06f40e88a0a83fb0924267412f815e000c1768133232e07f409d8e4321220604068812e83fb000c1768133232e02bc1f9858115b2055c33982ad0e3d055e00182ed099e09244834123815e048c79280e3061a212c1f9800305da04cc2c08157020e064409884a5088e04640d4cad5214630820c8c00305da30c400182ed05be133c124878f0d06250a0abc0b105da05747b480690dd203845d68ad903da3a3c10f80e907c1048e05780b100060bb43998123061e04ec72190910caa0604097c0e3019206a2091c0af01620fcc00182ed02661ccc2c08bad15b230642d78e8f00de0f840ce84110852145428b85d102ae04c409783230dc23da40838122825f000c17681330dd240c4097415789de4962097c131024730c454d8906819b126487d4003800603062898324811f3a7408c923e80e72bbc486404b80ca0dea008cb6912de251c211827280130c1419f86151179000e057832503221cc409780c100960bec039832d0dde0044004811b0246189c16284a30872000c083808f103e24bc4b58cb71282261444e898311a619047fa82bb21061fd43fb83030f221c941148cc305160b3c0ca80cd01da01846088b2d02ae19e422f84830c8e190c76687570fb2163c41e8972819b07f40f78d6c811f20e42738a250f421c9c69d8719011e20040668ab71e25002605780090261004605781910e6201cc09780030182012c19680b115f60b7421c84a30236048c31380110c460b1476680ed0cf2304459642dd826202bc058832503221cc406082fb00e60cb437783ed0cce138c5128d3b091d0a1631387c083230304548412f81820b7206cc333198e2242060c04b00e6030422081210232047c06c80af0e6212ac56a832d0dde0b1409780a720b23e744ec8825101e200c25c880a825f02bc19285d701d9036602580c10232048421c8073095602bc56a832d0dde0c941908649027e40448e88a3923da03cc06c84ef0c46292c1af40d9885e13fc58f91750f9e467a060c13100e612ac0578ad50096041c19686ef018248ac4ed80d9103e41644828731214604bc076895f050a01842b8877d12d50366060813100e6012c1d58d3b032203644844191815e03044ed80732456000c2558ad500960c9417d832d0dde1cc409880af025e0b140c880b1014e416427a84f70d210b160698b42832302bc0768061058904be40c807501c6470206cc0af13b648ac001813109562b5419282fb065a1bbc1908649027e404457291d100c228e400f812f08222fc483e90070f9e2c7c0488a33098a0362097c00315ca04fc32484ab091a138c56a8107154e04bc3d587ad0f5e119c3af8e2b0efe290c2fe86790ad620141bd82b11272232c13d8190875702bc4ed8073245612ac56a832505f60cb4377882520b2242c39890a301da018403a82c5858a16fa060c1310096041c057832505f601cc19686ef003a0c8422c80c10fce260a060c6ef015e138c0608d3b075624cc546896288b312ac56a881900ea3c14071813920b229121d5c4e3088a210c4868aef12250306060898a8547109449340c1891a138c49085551c561eb485f8ee712de2bfc4b2404b818201cc02584a3087202bc19282fb065a1bbc1d58003248e189c22c828d05263b0c7308229098e138424982a30e4e24bc4c2889d1306234c15d83028e4f12743d08a251a761c62151c4390c9235841518e388e3312643208760893b228c4508897102e2262249c35d1f060a9419043ab81820b760398325065a1bbc16e89830fce0c1448242dd85ba0ccc1828b768667348426042dd912222846638305111503060258073138e0cca047c88f15de2252025c0af064a0bec039832d0dde04c4047872715221cc4004c2dd086e261440d881d113a260c469892f12d6250427d8d3b2106124c4ee816b1fea12743fa87fb12e638ac7ef872f01a60e9c1d581771e8a012c4af80c1183a002438c42dd8262199c2718839144a1a043d082dd0c82221c3b0cbbf025d1c9e0478131015e0c9417d8073065a1bbc0588727120a1cc41f6c437130a22744c188d3125e250427d8d3b2106)) (q (ReplayFast.packedGroup 6 0x356001801b1dda04c427180af160a1bb4840865707e624d4516896480370024039801b1242243c4868283111901ce08580028037000c00d865700120bbc0578b0507e6129419286ed05f6243c49089130d0a109403984b709ca245c7e089148037195c00d800900060bbc00e91f514f1007600488f48037002400182ef015e2c141f983250dda243c098892112260bec34284e300e5004621290988013000c3c580110006006c004801d00060bbc8b1873116ed00761779163048e267c448401b80221b2c004801b1902250a00dc00305de030405780030012004424b86cb05861f7c49e40118012000c1778011002f3bc48b18a248023002400182ef002226a419288a3126a262417d894709321d4482d40118006042c51280098012000c17780c08013000c17780110e62002458286f1064a0bec48384970ade23e434282c31e91004600180af160a1bb4177832500121bc41f982fb048e004424b856f002e1a147da8a051e91005e2b7892312720ad4212830a8023091c4988943056a0aca004c0af00062c1437883f30dda0bbc00487311215002649a88d91312259409b9081092e0ae41788eeb095e13943ea896f0f2e3f044bb40038012260c004800305da246c00d80090022035400b800311a626144a08301003a250444e84ad0262128c32482df015e0b0448283051b622ea45d280db12be01942b88c671b5619b45b740db82d6207c071896b09da39346a687e512e627047cd401d913a234c13a89810faa2d9a00dc0090022035400b80af23a2006c46989851282257c8d489808037035405791d100060bb400e40098022002441c800305da002448f89450022235c00b898b01aa02bc8e88963092a32ec00e89868013000c00b801101aa0bb416f80af09ce0024849890f1242230c446868302d60c048e889131dce43cc3d5863d0ebe247416c88f504522c6a008c0d500060bb405783071e361f22004c0af00060b7c176801700220354260801b144a036c07083050c92048c24c81850466200c46680b109de188c45e80090c2a07842d681f50409048e324868309ce221c1808123112a12542128ee721e608cc3d687af08ce225c3c8877f17f217f4785412390021924071849d01a6306c2158ad081c702c4277834281c304c465a833502fe20cc76b868e81b70044604401b8036004606a800305da02bc8e88011003b3a9c00e80d906462cf44c6852081b3192409f8c3f24e62102008c0af00060b7c176801701aa036400886f306560bec1828869120d004606a80af23a204fc2738017104a259424a84251dce004441982730f5a1ebc05881310b461e443bf84a50fb63c2c78686d50bfa0cdc4c440d9a3a2139c4a389390d02125477387ab0f5a1ebc75087910f3e1a8466185d911f2182449d8943060a04c4311852081ab03544c180d501b2005c00182ed015e261449789411236207c93e8f4108c622743fa808f0f221d1a06ac0d9002e000c17682df015e03544c58933128a247c4e68d3b05fe43843208f5d096a43cc4b140d58006005c05780d905da0b7c27380d51242243c486868105fe3d0403987f50ff6244c3c887b31eba1a8c44685e50199035605780d901aa036c070880d111e12b409889e111ed038606d80d50006005c05780d905da0b7c070908502d243844128703145d038606d80d501c249f444540e1802e242a06dc0d50006005c05780d905be251c4078891196a04c44f088f881ab000c00b80af01b20bb44258f5d01b631dc404868309ce212456e886901a9036e2738947124624e43408641187a43ca06cc0d91306036400b800305da1f9a06cc01700060bb416f80d91316235c49989451a12247a06cc003002e0bb416f80af09ce036406d890f121a2484461899b0d063bec03987f512261e4457f8e4d1229036e00182ed01b6038419186770ec632fc58c40e1802e02bc07081230d06036c27380e3025e12f40b588d9118a19045c990f3119e2064465412f8d0602bc2738003002e0bb416f812f126a055415189271066125487e90f3026208cc3d687af0c76119c49487910efe1d2c5fc415580ea2bfc835892908ba24aa097c22b056a1fbc6be85fd1d7220dc4524123993624d417e88d881c7242c46084b911ed03862738947118e248c340829d19fa16942228aff1275036e0578003002e139c17686f310920fcc19586810492258417d80d595de24c200bc00305da02bc06a830901b6005c4c1800305da035400b883906121b8c4c3891f015e0fcc5668963022a109429884a50ae604c206ac01700060bb406a830f0dc602bc411891f130e242442589e1114234dc09840d5802e260c00b800305da02bc48f89090a36261c12483f31071005e00182ed015e005c18480d501b73f4c8488f1b239a2f8a06ac003002e035407082ed06121b8c32882df015e22744c089411236207c2568603131e04c46fc896b120a1f74792858312e60fd44af80db1ce226e4157818714f9038600182ed002e0c2437180d516e6006e260801b030a142446a401b8a12227a00bc00305da005c09986ef0c8a41ec7fd851b015e320c3468e9b05d60bb44d78d1116e247fa00bc0d500060bb409980af002e0c3400d907f12f6033c243897d02aa1e6c3748cf10b9201c45cb80e3085d006e00182ed1862000c176801b09820dd48758887211e) (ReplayFast.packedGroup 6 0x239a070c0db014a239425388e311da004446f88f30c82216c271848d015e22fc0c2888900ea3c140ae8485020e037c37888f11df602343fa84111ea5037e47180db10b601d40ae8f0511da00441948f2317a20baa052c8e311da004446f88f30c82036c42d8807092a1094057808d117e23c40c28889014a237442988eb09c6437c47040db91da23bc4718011092e237c06d88bf026e037c47982bd0ade3cec7a4830b0faa12fc20e8423084a1ca40bb88e911ce3e1447240df91c6037c18688da81bf238c86788f109ce238c00888df0c7e125c3b2832511ba0b7c30182b913d6179433140db91c6004417b88de815f49fc42d408d89ce44a200ec01d00e5005e05784f10872129456f8651027e036c8a180df062a005c04684f7020a1152046cef110ca10e42528adf01b613c441580af01c2005c04980df0dba023482f813124b20dfc328813f22862edc077401781c2037c36e83130ca204fc06d9143094a20ac0578687002e13c421c8adf0a02294c04a80e30d3e417c048813124b22edc808410b821625ac20b897282171074211896681c702bc278813f094a046422a8bb702c5037e34391d30ca2140406d89f9027e450c22984a5105602bc778801709e210e456f80df181e246492c8ec10a4e2edc1bf905f01c6100c08540e3802e194428080db13f21a1c41580af027e450c06f8c0f08a6474c48c852720be10e42528adf09e249641bf8bb716f23bc487f810a81bf1a1c8e980af1dda13c428085d10fa63a4206dc0e10dd6129441586871de2005c77684f108722b7c280813f01c60d9409780df0dba0fe41ff84df1d22036c081812281b7140421c868709e2137c776811909ee417c725917524b214647b084f107c60d2c06d88e281bf0384071813f105610e42528adf002e3bc405786eb06ca04bc06f868709e214047848119003e101c82f83b509be024c09892591dd213c441580af01c2038c09f8439094a2b7c00b8ef10dd60d9409780df1e12046400f905f0a021a1c1da84df012604c492c840702aa14647b0842910c9055677880170872129456f80e306ca20ac05780e1027e1bac09780df1e12046400f905f0a021a1c27883b509be024c09886c705e622a492c85290a9e0812098c6290c321ac41db852881bf005c21c84a515be0d9434380af09e220ac20283fb0802305487f808d2342037c22b86df226218643588fc10a52078c2d0412f8dce0c542b087b48247392c22b410b81de2192071c439094a2b7c05783690a021944727901081c31a1c27886511efe20ac21c84a515be02bc7788e4509a2038428080e313fa04fc58f4105976e0572070c5d106ba0382071c4f10d8a297481940e1894a39142948a5d0c320bcc3ae8dfe81b713c435885b506a2496206ac0a907621982060d1fb1c16179c70040af827e129477684f1087202bc735855d05362c72057c13f0ca6147c77682b122ea3c22039cb470bbe1794702401d8bba179c6fe401789e204fc86d4011802e3bc4008800311e500460088017003a01cc78d89c510e101ce0578010803b0044183807300220c1c0a381811e36005c00e8855058e0fda00ec00320f2007405e80dd0fda04c2057c30700e71d943e4401d828e1e6415540118022000c39888da8023004400b8a5f1de2000c518801d23a223cc47088bf11de46a44724017802e000c478401d8006216a00bc0170006236a00dc62316a1005e349800305f21cc2008c003223100266ab81b3037606f46988c732402370a001c0030022489c0048003002e24bc17787311209005e00489811282005c44e80730506261200bc003001226044a0801105de02bc5828eed07e60c943768e8512be0bec4c28685057a49e2008c0030f160044001800905de246c4a08981113a3354039898524fa24bc8b18d1711a50046004800305de02bc58283f312360c94376898112be0bec4c2849b0ada250434291a91e92234c15c8307125d00260088009244e000a008c0170022000c1778731120d005e0048003244e005c008800305de030446a4017802e002400d80110006489c86a401b8022000c17780af1dda0c94913813105f6250c1f9893109c61a145778960801300440048003160a1bc448e4017802e00440018b05244e1bb44c440178012000c58286ed1241004600e80170c7a004400182ef0036458c06a88c7110e3edc3fb879f08c1035600e8017002202bc00182ef0036458c24b8657030a224489682750ff21eac3c690bf112e3f0444c856f083a17148c684bb154e17f41f88bf50261005e008801b00060bbc00b401d81aa000a008c0af00060bbc00d91631de2195c1f983250e620bec00e8eed0262242c31e84e3092e036c46380111195036e776849701c202c42da88f90ade08248c68e5f0bfa2c5a00ec00305de006c398801c81ab0bbc8a5401b80060bbc00d80730182289406a8657118a231c1f7888681ab125c32b81851122223c13a8b748037006c32b800305de02bc1f98eed0262138c06a91f50b8d0356001801b1dda04c427180af160a1bb484082ef064a0bec4ed865707e6125c19080d501b603844638b5f1199036e05884f30b6a410c06d40e189c6125c07087ab0f5a1ebc7508e2b0efe44b449c84911275038677390bf12b1036e77680b109e616d410482071cbe077c58b83e516da09f414384db0209))) (q (q (ReplayFast.packedGroup 6 0x4941b8c03314fd09be27f91ac84c7098c6628d4304ce34a2131c26319ea0994673426384c609bc6dd4359844a0a8411141cb839636f2199c0e113d10cc62ab855d04410c0e0e8876e83fb03844a841ad860606b40fe43038846220a0d6c303035a0f9c1b84303944e0f9c0d642d781c221920d6c883083a22020b7c1e10505052e08c801e82230bb4039c0e1122101166608f408033038400c85c10da628ea00cc0e10262254400c8425083a252476b894c803301cc070895109ce255c00c89250c823f1c3fd87b31dce03345538949112601145f5401980320384098895112ae01cc27388b712a6052c7008111129234442b88dfa829710a4216894d12923b9c3d587af0f0e3a843bf8793124a1a641fa88928263038447d407380e602a6070895480e703844a8807301c2255c27983eb0162111c4a68937083a3a3c22283e512920e9c1ac81311e72441c4a9407380320bb41f580b108ba044c26c84f30d5618b41f292631cbd006607080a9003215c44a440198df20064021807301522544021803b159e25340a580d509e62fac4a48a3b154e0d647f787f2829703544a887cb0f661f143c38aa712fe25c44ae85c51dce12c41f840d581aa25cc20d895e81ab109420e895a81531be400c80430889006637c80190df610b4279850307d6111422382d701aa153c26983af06160c841988e390b9a007200cc01909e61bec1f580b1088e02a41f283e109a6136c1d8830b0df6140c0a586710cd641a4244884f06d1052e0ce851501c603240678a55035a3062098cbeb126e25444ab894d09c62e4a054c4f305da18843638f4b02622f6c07380a901c70c2c0bd4073a20e1bea00cc5031cbe1be437d861f17ba405403980190152030c0b78f150296077c1148303066501ce72f86fb0df20c2c03983eb016214ac3f88e8e80e7187c5ee84ef0a9e0f4c74782ed0fe2127c0718678803b00742f1807285ef14741d782f6895f24944ab8893122249f449b44ad850e24047cb43238a06422c00f832300860f7a24fc6430c8e0aec14e86c6893b192433f82b1034a0a0a24dc4ab03563af47f4435f86220cda181c6230c4e128c21c81471ac2038c834830280230d7c00842d785ae0042249cbc90021124683e801086970d2c008448f90ee0042238cae100210cd619a801088df31ec0084325864a0042231c9690021118649f801088bb4234008445995f60042059c0b3002111565838010888f3f0400844458f6e0042220c771002110ee7c78010885f400c0084405a0ee0042200c8a700210c06180801085ff0bfc00843fb88de004214ec29d00210fe62d6801087ef16ac00841fb83f600420c9c193002107be0f7801083e707cc00841ed83da00420f0c1e10021077e0ef8010815702ac0084205840a00421f9c5b300210fbe2d88010832b0654008420184020042053c0a7002102b6056801087db1f5c00843eb8b6a00421afc6890d560d7a1bac375002102c6058801081b304fc06c8ea686bf16c41af40d99e0a0362120d0b70482146428f86430afa06aa1e6d1b7003d0ee61908678876f2504115892e8757157441d408f82d6023a1d2c43b21c90e562cd828281c7038c259437581c6127a1afc0e30cb1035e07180d68297038c0a5434b81c6362a1a1c0e322b10c7e071831e867f038c68a433781c6268219ac0e30bf50cce0718b5a865b038c3b4432b81c6240a194c0e317110c9e0718b80864b038c4ff423581c608d2088c0e302210c8e0718af08643038c766430f81c622b2186c0e323450c2e0718fa68613038c914430781c62852182c0e3134d0c0e07185a88603038c8b942ff81c6416217ec0e314f90be60718bb085ef038c7e542f381c643fa178c0e31ea90bbe07183a485bb038c7f242d981c61f6a15dc0e30d150ad60718eb08567038c74a42ad81c63c4a155c0e31de90a8e0718ec8853f038c3da429d81c6386a141c0e30a51007e071801e84eb3e943ac829e84e704e42444249841606b2114c125025201044db421f856a0b0c50042098412004210dc2b5058222ca103ca1f1446106c515400380060bd20e9c1d3178d080e15a892483fb21f444141f583ea2c2c5e0825916f907d60fa88b9164907d612582651731078e5e38b2b04962e7a0e9cb2b04ca308a0e5cd4504ca380a0e3c13f13d106ae2558678835306a46548259194906a61258265194d064608a8ccc8307060c0c88d8304b637220c8c18304ce09346cd41839a02336c1278cea82ff34646a1824f1a5105c63228649063505a60b490e082af072c0e9415584060042001c00305f104c62649096825f038c822412398ae35540e38d0e820b038c0098a8881df1414071c81101c3000c00840df840e004206dc497167502be24684e30d9102966e5809d8bc63712047c30107d63eda008c8e310b6004445f9283014a23cc93d808e8023445c047885b015e238c06d80110139036e17d91cb147a31da057c0a511c5004600888ec814b029404782fb1441029604782fb219e238a047c80711c6036c04780a52476236a052c0db11c6023c4768889014a0be40c28327117d02964718abd011f238c47680db10b60294472808f11e249fc37888bf01be2a12047c8ed011e22240c280af117d023e47684e701c223ac05288e511e6238c00888df01b6216c403808f138e011445f88dd1652) (ReplayFast.packedGroup 6 0x2f3205ac2ed017202d459c81bb14d902e659a81bb14cd02d607080b5059e27ec14c81cd14b102d653081bb166100b64c382bd14050096059802504fa0bb4123836b087e02d405c810f04be3d344e8837503ca0e5c1cd8ae717962b1c5e98bcd005a14cc64983bf20561ce21cdc0b3021e038413e807907360b3c5c38b9117160efc43f439b81c221ea0f2c9d10aa607947a683bd070e2e342f18b90870f11dc23c847b08da0e1c56581cf15890e1e16787e10e721d0c3d28387039e10d21c3cbb505322d2212fc0b3004a09f405c810f000a2a8412f8261859e095e0708936817302d40598005004a153405c8aa504ae03e45594257887a11dc23682570736081c2ed8ab484af0e5c05fc1cf155d02d626a84d70166001426984c5016a2a940e68256816b02cc0c9843f016a096405f81cd03762cd205fca670372296205ac47b1c6202d2024cc93009202fc39e40b581c2135c23d8bd8804b009405a8a8b039a2f0205ac02517e602d405c810f13a2304c2998afd005a0dac7a68ad319261ce472a833b077e2fec1cb85e3180d009605a80b305da135c21c847b004a0e1c13083dd01d6039c82b817b14a10f7621f847708da0dd41ce4261887221b2012c0b501660bb403c84d5098a03844e882610d8e009434b8885004a135c21f847708f611b41ba839d01ce32dc82b817b107102e603c80b884c302d421c843f04c20dd443643bda0a215e21bac06b05fd098607084d7087211dc23d846d073a21b4073905717b102d60598261016a001455c426188722faa12fc2ed0a1902d60028a9508862aaa059c0b3016a00d423b846d24020e6c12f81ed05ae135c269843f00d603a404b801e84bf02d401a916f0166038405a8035087e037c12f806d003e077c47d425f816a480426b80e108ee11b41cd803508f627a40bd80e922cd02d6070846f01660dac12f81ed021e02d412f81ed02b60444237905708da11dc1d0854301660dac21e84390c6a15d452b819d0016098410d848a84c310fc21e8243008e364410c915084bf11b423b83a10a8610f421c84c504c211bc32e825f122109868eb86350cda15d41ba425f84c22bf412f8bc084c309841368ae2816b056c0708111087a10fc17a82430d2602d41de83dd0b12169a245caa517721a545d543dd952a2ae412d8aa0877b2bdc609825b172102d65f98aed04b62e1a059c3bd007611dc236899108ee11b4900839b01d601e401d80b520a2287203cc07908de134c262848b07ca01e4070847b06462a3c8b7407989a6131424583e501f20fac07083dd085a11ec0598079093a3abc1914079887210fc23c847b08da049c143816500f206ac37e8bc5039e302a24ec6fd000a2aea245c43f06963eb423fc0e106450f7626984c507ba27441ef432389ae1354269847b098a21944f4842d1d4a05ec064832288df00fc8fe42918146344a128c29104a201ca223c2930f5201ca21dc24704aa1f8c3d4441b84f645d21ffc86b10dd017e23d8477087e017a1f8c13f17c1054660e878502a10f9e375846e845b1fa411642f78a2e0bda1d9c24709150ec60708e96832f065c10040c781c2031a1cac5f505050cd61f78334846b051c11a42b99c820ae2163c893058e254a15cccc91169017e02f801e855f333c6b58d6e84432d345aa86971671063626a84d3044206345e7423b809a04ba116c48b10e608ec12a41dd82c627ca003ce5b0b0e08b411780070a1e077212cc08500ae007a12bca4d149e137a110cc0117fe137a103c557072907ee32481aa82ff0ae44924163848e22c2051c1c10d9a056c68e80a302c607cc2f2817f03f6073462041fb81c210ec43240a38d9a056c04c82050d9a07040ad8d1d0bb6178c68f8d1b0372073468280a3188106a60d4826504962e6a0d4cb27049e2c220b1c1a903f505665e182591619036606c822102c630140ac416384420bb42d780e105ea187435686b30d7a187c06c84ab02b64474800847908fe3da4190831d03fe0f2417b84df0e4221942cf83b30e1a10ec1038dec82b3088417685af01c20bd435686b30d7a187c06c867d0956056c088866902c60c644ca83b104ae05641e488651e0a0f9c4e482ae87cf2c4c5c2824b17510abe0ac84ab10ae1fac26f8369056602541ff85d282c7088417685af01c20bd430e86b30d7a187c30980d90cfa12ac08882dd063a07fc1d8825702b20f240b181e1055d088617685af01c20bd435686b30d7a187c06c84ab02223fc47ee816502ba44742408139027a0f2455190c709be088416e831d03fe080c6a7422182b60254102416385ba0c740ff81630441095e29a825687632e0c5d3824b16210abe1418be920d1058e2ab82b317d2165a06cc4ab05da038409f816305ea184c30f86b30d5a187473980e105ea04fc324815b05da3a9c8ba8a3f1176205415791510416127410c91cf040a03647094163a2f210c40b143a7874e176c2f18cfb1b2a09346e043a79b7e0e9c1268cf90bba33fa1d3cd930bba36621b8c147146901ee1b5807a83f732741278c9e825712ac095415b82b6000a0e5c11503e9056e0fd811105da1aec35783eb0d6e22ac38981d3022a45d475c864d074e04fc0ad848906e226dc6ff8f6706fe042c0e5437182221aec35b88ab05da1c4c07f83710259056e455815b14fd0e9e08886b70d761c4c45580ff05da)) (q (ReplayFast.packedGroup 6 0x291a0afc111040607d41768b0d1a5a1cdc93a81a1221231841d2885706d2176c2f28d2f04de342a0abc6fd021e041c2c084530169054e18e81ff16c5043e29f85430a32043a093c0e10df9043e08882ed047e20c206bc265049e0a4205fc0bf194e093465440bf84ce096c6524093812638fa05dc0bb042208540a440bb81da219205cc3090f7902d6088892512a6254482e8bea8167335c08888d311a2235482e88c48023044c00886c2815711741f58bda812f080405d820880fb252c20b894c80f3309c6128267185501b606b8406805b00b4144807280cf0aac3704063851601ca023c21b02c6051c47f402d82ae334a012c59b0b1e0552003c2e1126d00160128693000e010c21c8ff3087a11e423680e1005a0f4c1928047072600148bc867902a610e421f8563024e01d437e81ad17f900160038047072610e401683551d1e001405f8aa4808f001c01681f1021e10e47f9843d064a0f4c74780e108ee11ec23683a30aba15d405c80471c620b1a023c47908f609ec15880b4805b001c07084391fe60c8c0038439005a44147ee402d800e00b421c8ff3087e0d2c0708097200900b60038e8f05da0384012869308723fcc2a784d308f21314236828107c60e3401691790cf21bf4031804700ed018e21e84390c5e4692023c697182d009621f8439004a0bb40038043025a3fcc4d784d3098a056c03c83e2805b11ec236815f00ce001a012c439000e3fcc2a7843d08f60094016910501c2011c31b862f050e018a023c007087244147f9854f09aa10f423c847b01c2011c1f5845d0cda18d471d82871c621eec52b855d05620ae405c402d804a001c02184391fe6134c21f847708f211b403e83a3005a03841f586611e9a07bc1a580ab021e0144036918f22f21b5c1238621067e0ae45d08ae3070e2df2016c007087211dc236807d07463fcc21f80e1005a0d2c04bc06d064500b601280070a9e10f421c8637050e01f4002802d155d01f60128439000e3fcc1c6847b00fa0a1c718847e80fb001c21f8451000e01e607084391fe60e3423d8e310645018e62e8322805b00142f38aac804b135423c84c508da00b433c80250d8e038437e8c0b0bc6305a012c439000e3fcc26a83ed01c211b4016835508f219e40128e8f04f61272016c00708da009421e802d0872441420d8f5700c5019e21c806388fe3fca023c1ef01f20a02016c43f087a0914012c439000e3fcc01283d3008e018c0168bb50bce2eba016c46d000e10e47f98025008e018c23c867909aa0fb4070802c80c703e40878439000e3fcc21e8325220a157405a8e8e808f10e40038ff3004a10f419284d507da038423c847b056206944ea40258872001c7f984d507da038426984c5004a498c44240258872001c7f984d507da03840588884800f01e405982ed004a0a1c13d807d000e06242d1819509ae10f42628067039e07340dc818d0442157414180631c92011c0f08a5680c7018c54540478aba30147248219008d019e03c80b305da0094143827b00fa001c0c480e100ce07bc08780e1039e0734514818b012e2e1c5c68a61077e0e5c5c5418b9796075c53683bf072e2f32033c5a31452073c0e6818b15562fb453a839700cd062e1df83c7155a2abc1cb8a4c831303845d08bab17822df434b8097021e07bc55283c71451025e07082cf143101f6059802504f60a1c176824709aa131434986c701f22744087807d17422df455282cf01020b9c288876680fb1354059802504f60bb414384c50d8e03e408789d101c201e403e81cf039a06e452c8b3915322cc45a08b49072e097a03ec4d5016600941768287098a1b1c4e8843d053a1a4c01f8247087e11dc236855d0742014400f807d039e2f3c5578bed00521db2003c007021e03e40598025177211e423d827b03120ac404b81cf07562ffa04bc007021e03e40598025177209ec0c4804708f211ec158820b050e11b433c85751c92073454140078166009413d8189052a038414382ed048e001c5d08bc117722df42f682cf031608bc3078745177a1cec4f240078166009413d82ed03120a1c01f8247000e2f4c4e881d703aa11e423d82b1008e135c269843f0aba1d5404b833f0c19075e0e78bce800f11e423d82b1052a00fc0038b9113a20d6c0ea847908f60ac402384d709a610fc2ae8755012e0cfc0eb400781c210e421f82cf039e286450980070eb6049c0a682c90cae18046038aeb18250626059819501c2009413d828705da10e40ec810f031227445e98c1317722e441678297039e285c50c89fb17ca2ffc2ba829914ae498411041d981660654012803f01f22ee42de843d087e11dc23683fb1346453c1d0418981660384012827b050e0bb40ea840503122e845528bab16fa020401482cf0316183c1728bbc83172f0421c847908da19e450b418980f202cc012828704f6062417681d5080a0654123847708da062c1d0916d172d062e21e860f0aba2a5c60282830b0a18340eb82cf03160734545418b89a611dc207818b03b21ce439d876b0c1a038421c82e71422284c42286070bfe07343dc85c3150d06260c4815382a610d45da418983aa1014070860f016a0e5c0f28aa517562f045be8b35177a020419785370bda162c0c4873f2265079617681e503722a640dc8b311682097e5a282cf0782283a0f2cbd70bbe) (ReplayFast.packedGroup 6 0x41c35b86b305da002408880b50166126c0c140b3816a040c09d86b3020e115c07081610952254c0598bea820b04446a489528207038416d40b581c227a408386b7040a038435c86b3022202d444982b712a647a449b8865011e006205ac0e11a7a0442049c0e10dd6024a059c0e10d6e1acc00481110c0a25242b68e068127024c1938a0712a5024e4a984270df6044409d8315043e25445f580b509c6041c77f8156811f000c35c811102c62544047845b1d8612844a48f81030a1ebc464906d12960d344be88fa811f000c4a886b90012023c4928093030a2322049c11102c60bb47e980ff115e024c4a4856d00ca31b2047c0030d6e0024088816305da0a541158eb91b06178c6c04087810e0bb40ad8003022247740948953112617bc5f5408785da19f4088816314e22492005c11100120384047810304fe002c432808713d2078c29f810705da04140518635016610f42f883f10afd021e00181030d5a056c0048111011e09fc0f186bd05da00348fe807c80170bb4047800b139600240888003020609fc0f186bd0d5a021c01c830b0a7e050451f8635028a17c48a88ed31545050601c830b089a41a4646400b81c2002408881410016058c54e8d3280170bb4047800302060024088827f03c6043c00581410d5a1af40ad813b028a10e403e80a2828b023c081827f0a7e002417686350be20ac453b400b8a7e03840058145147e47f430c844d11f641a40b74141820615746464115802a092470e410f82b60812081c08f0012044438982ed0006056c8ba85f90d7e13c475c8129027e14640e981408177349c46440a3823e052a047c009022222ac070808f0a7e0bb42fa823f0c6a3c244f4808f0a7e0bb473a86bd0bea18d408a82430202140c2c084a120d216e2047c009051e044203cc1b718e1011e4ab8953126e023c4644009808e00242fa89e28013011c00482ed00f2040c7b6823e80fb021c03e409381461492004c009031601e407081030df615ec4d585810ab61b9c41f407d81260812023c0030d52002435986b901761adc102807901c2040c088810f10620504023807d13d1011e17685810282028c023414185da15ec2c080a3029d02ee03c80e10df6000c35980090d5201e4070810301760aac0f088fa81773b1c10381f30dd245ec7638111021e07d441882ed0506156c0a088570b0212a483480bb24410506088883105da27a40c387fe81af0aac37440a389521284094407d8222274c18340798ce219b400480e102220bb400186b90dd601f40a080fb008e149409f8079047a054c0ff80d70146092c6a04141801219b40c5807d000619ac338810302220bb40c6810f0282053c5968e2f0af906360c680090cda062c03e80030d521ae4070815b0ce2040c17680ff22ea149428f819910ca3b443df4199a2ea147c2be85230cd619c45968b011c720e1445d83c9135a06a20c6c0090cda062c03e81030ce219ac00182ed0a0605040a78be10af9062e08882ed0395053e08882ed0a3e41a48ba81f4828308a4094800f087e441c58082e280fb040c07080090cda19c4335800302220bb441881150282053c28190690afa48dc71c838504c60ffc222807c829f0384004866d02823abc4f44141822220c4176818c80f304ec8dc4047828204ec2924023973a234a004c2ed240247fc01f815d05da47fc00780230012279c12140098cda0bb474791ff007e3974335867105ae00840058023135e07b490080e1022203dc07689e90a0632b406891510012086c0238147022a0a941c2819880130bb40a7818b00f200220c5cccb037630da03cc15b022206b403c414f829e0abc44d407980f206ec0c541ad8102026c3878e5b035a20d46d941ad88862faa0d4c3e10b7611f41ae9072831b28d41b881c68317328c64a8267194105fe37491d30c95008e17682790045057e84889e882b3044410f82df12a6254449b8925092e18fc11586650e9e09c205fc0e10df5008e088815b00061acc0c181ed132626bc05f808100460bb490080e102b205cc0af86eb1fa6254c492817f0456361462f804919662a5c0dd8ac882bf038437d80e105da05644d792010cd605742578865028e3c6c0768b33056105661769201013f038416a4023935e056c0f682ed2402044405f8183132602042c48a490e721cf439f8e550e2a1c240ac815f186e33b40118e8d013e33941dd83c319c6339a0afc11102b6060c0f68993135e02fc04082ed2402057c1278c350046026a0afcb150046027c1dd83c3078e2c8c6718cf282b304444d780bf03da196c4c940bf817e2b5a087c1a902b1040e070810f0a8214fc2a185190a2a057c338866b0aee040c083851905da000c8ba910702522fac43288fb167a34ac1058951129211547d4894a8207044417688310316140c0a3818d0df21ae435481150486122400a81030f7a30541b4418d8dd60bd20c5cea713d106268d78f030891057e088895302be224c4a8810f0a8214fc28c82ed0df61bf40c48949084a3f245f5899d13d230347e980fd048506264a8811108a62fac15b906682bf043c37d86fd002e2fac2c0811112a625448338107201621920abc92512a6265c4a440b381662192087c0e1022214fc2a182ed0a32043c70a853d0a2a055c338866b0aee080c0c4815e82b305645bf418983ea06cc93a8c050f7e)))) (q (q (q (ReplayFast.packedGroup 6 0xf5c0aa414580060802088d09104b20bba087c0b105ad0416155814881bf0fac04340b385760a8c37b409d80060dba044c0e10de9011e070804710c9021e0018154808f000c0438de5008e34e410485df1bb203ac0e18c7c808f000c0598003010e37942ef80471bb207e41cb809d18f9021e0018bd317aa04146ae8089021e0dcc1d5820f1a22037c253803b014e021c3358da5148e073417e877718f9043e0018ddf000602240828d5d0222037c087800303a231f2088c563041e38940f38e492321022600181051aba05541048089004a083c0f54105800604140d98d38820b000c08281bb18f9041600181110a8604145e98bd524023444219806b0732275c079808705fe19b45968141820203ec1464111800606f46ef410f81d6179c6ec41058006041407480e718fa037c087825d03a2377a087c003020a03a463e80e701be08245e98bd5008e043c0dd8d5c821f08341b94105800637642ef8de50006325c059cda50372357204ec1cd1b49023e3de8332810f000c6f34007800e2442041c003088d018e001825500c5012600182088047000c06f400b83860684683400986060412001c0230106041c0ae80e10006023c0b9815b05ae008c00580090222058c6e58c751ae2012465c80cf11f5020e0708003011e020c07086248107021c0708111043e023c0b9815b01c20b5c011800b001228dc6e58c751ae236c418d80cf197201260418048810f0384088821f011e0b5c176800919de3ae46c390d3013a0c9c0438936813b0024677811105da3ae46c383b702b6372c3828d630bc20622047c0e1011e040a04ac0e1139e254a019cfef20d9008e16b80e1012a008c04e80310012044417680e50162029c18780fd01fe1ef438989e9129617f4019807516ba335c465894f03d2234a011c09d012a00c40708009022222ac1478c6305ae0394053802301c627a2011c09d0012044404a82d701d633dc05880e511560a3c63180e10066488c66b8022813b26bc04ac09500120bb404e920102b602ca04ac09501320276005810e812b050401a82ed1d1e455404c815b2402002404a8e09039e027204ac15b001205141e38094828b056c00480010e221c5c72a8709012a002408885890bc63a34706414185da056c900800b001235dc2f18d78813b002c00482ed02b608146e59201013902964f6818104261752005c0a5001607b45d640a58a160502005c0a5006607b400541418012029401981ed02b6002c09640a585da038400181dd01c2000c0f6800b02b60024052412d8f2a382c2ed8e0880070bb40198141025a000a0a0c00900660bb40948141112604441608cee828300cc15b8110825b00248ec4007800e2552086c51f0a320aec1f640ef856a08dc14540d9a46e134c7a2408f93d200ce06c82ed011e00cc09d84ab0bea067a019c0ef00660bb400481330e360362077c033095603bc06c83b105f203f47cb40ef80661a6406c4033806612ac7f680d88067023c00186bb01b200cc74e40d981b2023a019c13b0a06023c35686bd0c3e0bb421884ab001200cc8fe812d0fd603f43de82b309be0bdc2cf926b040902ce65885e3195d02566fa85e31be5023e004884105da04448f286750c863da413c8e150e2501f62f285e31bad011e6ef85dd1bc9005e13d91e08013000c070807d00121bac16d400980fa03844f4807d002e075407086b30012044416f893712ae02ec02390e103f6249203ec01703da038435b86a90d721acc004811105da023c03e8a37012a34fc5d680ef047a178c42340958012038400b81ed011e01f418d820b175901f6281801703e607b435b86a90d721acc08882ed01660c4404a810d0362062c418807d09be05b40bc82d716a60c3a086c01703da00245d6410598da071462140ef8a0610fc0b68e1d09be083404a40b3828e05f426d8017166e424428181ed0d521ae435982ed0222024c0f5819122d620c407782288127038478d8864811f005c354808f0dd6038400b81ed0d521acc00480b3012602d61078bac81270c5c049814908e603ba059c01703da002473b8bac812704441768317212205fc0a4883108e608a2047c147062a3f3c4f68180802f038449b808f0d66002408882df002e02ec464886519ae1bac0fd895721c2249200bc0e110ca038449b808f002e044416f80ad05e2024c4ab80b3124a05a41d840b381c2023c00b80ad05e2024c059408f802e0384176886513d202b4178808f0c2e12ba047c0e111261acc08886eb062a254c492863f12a224dc047810d17d502ce359800903f61bea00cc499092e227a00bc0b30d6e081400c818f01c21acc004811105be24dc00b8957016a07ec492822b1e821fd43a4820304e102d6070818f0df6005e070893712a21ae4359811105be1bac4a98497016a496400b821f124a0564115856d04e225243a683410f6642fc4a540b592a625447cc8110803302cc35b820501c21acc00482ed126e224c00c86eb12a6023c09481052311006607086fb01c20bb4257833312a21acc0048d4b17d63af42538bdd12923ea44a58019088102ce35b820501c21ae43598111020e02cc15b8d3d23d21acc070893712a6224c0478865003227a2059c0b3020e0384359845712a61adc0048111020a0b0c6f740b38d6602cc004811105da041c24d85e31586096c1338d808167) (ReplayFast.packedGroup 6 0x16a002c5170a3a060c0a282d7015a0b140678087010a148c14e8325002a00145588c3b0665001629180870a3a0a740a2812702c6001202dc6e515e6049a01ccf770665005604385230a3a00e421f80fd002a016c73e829d050e05a403b405b8a46021c28e814500720f6c14e801500ee13d408d8168802b00e40a280870b2203f421f810705ae164c01285230a3a145c04c85a30a02137c1e7829d00b60054112907115e6021407380cf1606092c0c48229018e23340a888d0802b14742918087028a00e407e843f0b2214041e7829d0b26137c18b8015010a017200ac0390076009400a822280bb017427a8189823605a4115405d81f6387c19940158a3a00540d7405b889e0d5201cc51d0a46009404385910076051401c82d7058a088c0c182ff153e017402d8189191e00220c4c5010c8a17cc7fd90c7001219b415f4183810e148c28e829d0076147413382ea82f319b40044089862e2bca01dc5230a3a145c1a180870076009454f8145010a088c112829d055200c4044911302f2099c33d400582d200120bcc51d0a46021c14e8325028a02142c98025067a102c133810b23d50226043824b004a148c28e829d191e02242b78d4703823732042c3f9217900ee28e8009007605e4646403b804a0514043803b05161fa414983590072148c28e8085058a0c94709403b807605a40434179801219b453f41698a46147414e8006801300240e7876f038231220b1c66d0fd1023e04782fe825307940718332820b19b409340ed93ce02fc8bd810480ef099c03b40d9874208a206ac0491c7a0512045c1cd13ed01f6579826680af03b416b40538a5e0b5a027c47505fa291a023c2ab011100ee01d81cd0382062a01dc15903860622002c2d7000a014c023819b01d601f2002c053008e001401d804f0ce2015c045809d06663de456a8aa2811734440fc85db034206ec0c840578666387c7d68056809f001412580c704a900ee002803b009e0014336833300d201d405382ff05b248ac900812900e5013e002804f0666015e09c82fe8077160403a8332800b015c2c0800501ca01ac3de82fe800b015c2c0850300a6011c06a818f007620ec00280a70ab20c2c1c285e50115035602b805301aa11d405f822b013a15743968c8d23b607940bd40d581b2058c24380d50139058e06c805713ce014c043809d19ba03540c082a90db6431206cc18d0386060a06ac503148e051c78d82ca80af19ac338805701ca1ef40188503014e0bfc185882d18c1015e336866b0ce2140c02980471fda015c0c7803b0a860bc4053830b01aa179404580e70f7a017c18f82768117058c0e6808a81ab07e42ae875501b2001449680f480af021c04e820119ba157408a80570fa2072c446405785260a2c01c81b10221014e4e8805700a60b5c07a80d502d2140c04e8aeb0ce219b43358305040201cc149828b0072074c08884390542291a0b4c05700a60b5c07a80d517ce274404e8aeb0aba19c475a833320223eb442840d58392014e02982d681630ccc098897d04cd014e4e880eb0162015c19980530f7a05a417f81b300a205e2029c3330f7a029c075803105fe0c2c035805302f6450406a40b180ae274416b80eb00ea08a4058853d1da23adc2ad855d1a16103406a40b18ae205fc21080b080af0b5c4e880e501ce015c11489df04123ad42ae809c80af03944e88259013a0394073839f00ae2a8c575915101ca3de478d833284b303944e8803d0392027402b8aa315d6157412c87551ef2057a0e4c9d103910ace3de83cc856304e419942af847a10740fe423184d608c2152c35d045106f60de8f4881c308540a240b381c202ca14cc0e1058d0416070810482bf03840af40bb81c202ea14bc0e10571077607081dc82e303840b8429581c228ea148c0e1146d0a3e070884c829303840a4428d81c226d2144c0e10f4d0a1e0708a80850303842cc427181c2289a137c0e11249099e07086f884cb038418c426381c20c7212fc4a70cbd096e21c80051cbd095607088c884a303844ab424f81c23e82080c075045100b608080fb0059093620c904a849703844a94249875a09068098228847f1c044dd4195832a0afa058c0b1043508f6070894c845f0384449422d83260122115c0e1164108a6070894884430ad433a421f86ce069c2b4400781c2001a10dc0e11295083e07089ce821b157c2e6400380060432104c00306d901f6001807c812f000c04b402d800600b2008c003002102ae00180aa840f000c128402580060092102c00307cd080e001822c8403000c21d41ff8006127a0fdc003085d07d600183b283e7000c24841f18006123a0f6c00308e101de001807683cf000c3e1419b8006066a0e4c003039107960018f4a83c7000c23141d9800611820ebc00308b1074e001870a832f000c0cb41d1800609520e5c0031871071e00186c2838b000c6e841b780061b1a089c003022506b600186c48353000c6ed41a1800631fa0cfc0031bc106660018de88323000c6af418d80062c3a0c5c003188906260018d248307000c536417f8006375a0bec0031b4505e60018d5a82df000c6554169800634d20b1c0031b41056e0018d7282b3000c6324157800637720aac0031bc5054e0018da8820b2464082414f8272007a094c0030f52095407f8129241e09020a5c0030402)) (q (ReplayFast.packedGroup 6 0x67429e855703c2316c0a28ce303b631a428380290e460cea0f0c53d221607cc0ac4021833a14f42d18159184e17041dd910b032230b401087111ca207840f9d0ef1886009c1188c730d6231d20f0cc27077600843878e5b00fe10440ac856b14ca29a462d81450f46338c0ed82d105a631a42c683c50ef61f142f44191833a163c613855707fa09742e88145043a080c39e8715184e0084616825d18b605140408ce3013600a4634402183221de463480211b8d067629e8c2718d631d40ce80010776025e88586b10d6a025a0cecc2701e231d42c7819d03c21c3c72d81f30407319c0ac80f918b60b343d141e18b1e06746338159042a316c1668256833b087437f40978a7a10440d48c2701e231cc0ce910b09ba025c07c801118b631a404083c10a6e44442128270812f29ac53380e1012d06a6635855718e605642f28c6f0a7a163c4e88283021e02b40538c43033a09ac0398293051608e427b801f019203d20ceca6714d6165c2ab8c6b02b217946378c750a7a39fc1418689080603c44e881f71886316c0d98c4f04ae0b3463382190dfd0646014877882fb30b462d8c2918e1037e0bf85dd035101f603e812681571efc64440a19b6e17946dc400380060fac0c881e1021e0284218804881430704001c3eb0006028406f8073040607bc8bc84311d1e02ac0be82050cda0e9c2e78c1882fb037c039820304960b0c2b791790006054c0c5817c81fb0094252818e81bf028406f81ef1d1e07ea06fc00301f9028627983eb01be08240f080a1033a3a3c087870684130fac0ec417d99d23604129817c8007000c62a83eb04120f5474780488413000c13f800309e60fac08783e520320ebc1018023041210c404f42098cfa1d040f5420387d6043c02440038006090c0078073040606740fa420380e608242a18202841308242a7810f03f508261f581ed0aa10806056822c82f3033c079411d823a064c53f8179052507e62ae872283e304f40348e1e83cf48ac00f811d00de05720f2c10f01e5077608081dc83c3131c26c81b6811704f404541b99eee06e402b80c5003d07760a981c083a70f4c05b41d18aae1c8a0e7c1011ef1073604383d90289072e630807a806300c405382fc8393012429e8722838f0a940a88182838701c4035829e8383043c07b4191821e06420dfc0d1056506ee06182b28373032c02b408b811612220dac35706ee0a9206ec0dd1ee906c6152840881ef03dc16b40f381e60b5a07ac0f505ad054e0a982d682a3054416b407180e20b5a035c06b05ad040608082d6834310a416b40e781ce0b5a074c0e905ad03ae07582d681a7034c16b40cf819e0b5a064c0c905ad032e06582d681a3034416b40c381860b5a053c0a705ad02b605682d680d301a416b406f80de0b5a062c0c505ad066e32482348173003c05c419187d619820c7c36b06a506361b5834e83170dac2c04189874608a20c1c39d045105de1c5822882d30e341144153885a08a20a8c42b045105261c7822880e301c4114412b870608a2094c3810451048e1a38228823715d411441118aee08a2072c3930451031e1c8822880d701ac114408f894208a2045c36104510216253822880f30dec030834880ab048c02a8c4b037e34ba02ac1b500f100466288e8f1fe6010c2a790e723d2022c6718e610942096c03a827b002206dc4e880f100aa07fc2ba833480ab0a1c8f98055010a0ab2008c0111cc2022c2a78687057615d405f40119fe63984250808b19c6010c2a790e70022079c1d589d72026042c6de81b91ac9022e7f98e610942010c2a790e700ea031c047824b0ade022c6e2408f98a2153c7f9804321ce398425080c700ea023c07281b70576159460c40e587ee0aac05f408f80ea010c7f98e610a9e439c04791e901ca1a9c25080c7051204442508a7b066a09ec85840f181e20b5a088cff30086153c87391e91cc21284063837f0eea03ec0888055010a007a088c9d100ea015a072c4a1018e06dc34380be818f187c0ff8678812314043278488810b0bcc0488084811f3fcc77680430a9e439c14d4085838e0a245294075806e021403a854f1fe6439c776829a80eb021401b808f00ea18e2047c085006e023c776834f1f66031a047c085011e495c03ac07505ad023e0428037011e031e03a81f0811f00dc1a8851903ea01ca042c0c7006e044404280a701ca046c31c806b011d046e01b8128810b021406380488223031c042803703e1031e7d9925702220a1c1c1838d21e2031c1808775028e0cca063c4a107de0fdc063824b0c220b5c0358297055a15bc55b810b1b69044692b803707de439c7d9808502221ac4390861f03ba054c6998cef04d201ca088c4a1216203f60e88072810b021416b40c78c3e0ee2042c08501f227447308ff3006e153c873910f00d631440cb91e9055a03cc0618332810b39847f9854f006e021416b806b033a31e417f40859cc23fcc01b854f221e008c16b819d18f208ec07940778e523a8436886cf0b8211a42328177167e1dea02ec4f9177611aa002c1e10009016e0a480bf018100ee07f803b0cf23af4905403b894604aa012c4a90451005610c8110800b051401282d7002a060c0028975007603ac04f403b804a0014111851d00762e5c16b80f5000b14742918087053a060c2c88025028a021400286a5042e) (ReplayFast.packedGroup 6 0x440028283002a120c32691db172e32640784015802200340008b1d004e0014141843d003a009c02d80c10416049c05f8019028a18648738df719be112c39b400b801a009c30580b7011e00440028283087a00042408485090e1cdc0c482a70062050c0a2823b0801000600680270022001401e802b008e43c430580b708720134000828300a6002c240804f03be2bac043400b887202aa000c129029200440028999068a323c04382830166077c0008489002a17c487381b68003266424382fd0002022c0a74001852e002c000404d801a011c87880110aba342c2ef8054808f00ac0c5802b001a009c2bd812901ca052400881cd005600f400680270aba0d1405f80ed024e1b6402684f3008d00ae006802b03820034013803d0056018c0088005064207340ef825f01ca441421c806b05062a4c0e58c61029e2eca035c51f0e45018e0088005039a077c12f800d0aba0834141806300a20394882801f00f6046430a8ec480c7043c078402b807a0034013825f00220014878860b016e10e408d806306420a0c30a80830236004400287bf0056291c02780ef027e061a031c03d001a009c05b860b087243c412f801113320d14335866d1a1600ac04180fb00da042a01ec00d004e004401e80370082010c026834501da19b4041405f844e088c0ef82fd04c5011e18981df0422011c02f8091060e0a5c05040538be217dc031404d801a00440248145008f07dc10880f0808700f401b803f828a0834078403983be0732013c5470a82007200cc08706aa0512007c05302890036006817702d200260088008801b0044006800f004e021a007c00d002200f40a2400d801a004400c800f007e02e40078027002207b4024818d01d600e201fc1eb0a2e07b405b4019803200dc01e800d002207b40248057228e034c3c04019801a00640088027003e07b402480b71b8e03ac28b85190a961a940f581a3048a081a006c00d004e004405380488033004401f8be7003100fe02080270077004402440278a8e074a010c28f04a9006607580088027037c2f385df033d004674780110026006408140138276004c7f981210a9e010c05b808f02c100660098ff3138e0046009854f008602dc0088019015208bc0fe8499066604c40cd80210c7619141488251011a104400d4021802600647f986270666096c021854f016e023c1438679005603940bb830b014e03da00dc179019e029c3de80f500d6007a00cc0130086004405482570d060a6412581fd00320ccc00d835f0261006e098833712fa0bec12881bd045e094413a826e8027043c01080430666006c01d848700260324079805705de0f4c8bb80230502029409640138086121c0098473021e0a1c2a7825b056606fc00f80cf02da00fc1e991f3004d00fe01180a50b3a0f4427780f7220a007201dc0210666043c021825b007e11d401d8013802606ea01dc25b00860084087801b007e11d4199803b019203cc02b80e307a60e248bb84dd00461fc40528127025900ee12d80430042043c01f8475066600ec159403f86660a1c01f803b819e04c2017d17904fa3e5a00dc0210666043c14380430a9e096c12f802f007600fc061830b003e006c3138621095900fe07980570396054a00dc25b050e010c2a7825f091219e4015855b0036063a01dcc610192015a017c333021e121c19086450c920fe40eb802302e2093c0af80c9025d00ae33c81290911009e1fc83eb0556049c08680c080430084013810080530de422f837c804f153c021818f21722e5408140218042009c09e81390696054c07b40278a9e010c07e81648043153c021818f1dda1dcc85c81270316092c266826e802f013403d40158642011a000c01718b6005463780f900120084613801718b6005463780f91886009c2ca815918ea00a4639853904d608c439a871500020eec91886930d8100a63588104802b176c2f18c71002a31b2010c01718b607dc0f78c6f001200542ed8c70802f008400a8c6d001200bc01080151832075401080150012008c2a4858f184e00ac63981590ac60a0c0148017186e09b4039871d046e49846334017807e09ec07f801700e600ec092824b094a180c05483eb002226da014c02902b100ae010801500560022017c9d10bc631ba015c02b18de1514010858f002a27448bc8c27186e02042f5870f1cb630640ac8c970ac630b41ca814b0fc100ae0ea81590b46021c0ec827d0053098462f402180520084635402998e207540ac802901ce05f439c81311ca2088c2ed85dd18de31d463689d115d6310c015866d046231ca014c1d5184e051404091330e7a1c5404d800100520eec6348ce30bba31b2015cc43005e00ac0138c69186e309c5f3810f18d62cbc390844f035200862ef8c70802b008403f8097188602b40738c2d0366313c0988219002a319c0ba8254812f025c03f802102b2274463781ef18b6039c6168c9304361cec2d2876b03c6091c174414b859e317a04bc10f004101fe010810f18d61794637853d012e31d2010cc27004231bc011804900fe1794635407f8a86155c6708c2d00fe07846718c690e4626f2010cc270aae163c0ce802103b630b41fe825d0322174462d814b07a608740408c69040600a472341db833a14f42ab81db03c31c8c0a941db984e0084000870f1cb61c4472a8e5100fe))) (q (q (ReplayFast.packedGroup 6 0x191428084d3076a000c045800b027228d400f807300823362006c01909f61b2c00782570d0a08bc0fe84e5084600cc11e800d054a009412a80210176036c0a8810104963de413782630c823d0409b8bdf0fea3f840b340258032095c0fe8033047a003415284ff0846139401c800f045e1b2c09d802504de0a4432080db2132092c2468beb09e2187c88385f3024607fa012c00f045e04ec12b81fd006608f400682a5004a13fc01c91a70262037426584d709ba0d8c244829d051a06b2006c01904ae07f4019823d09ca3b9c3d58ea11e8204c4137803b0032095c0fe84e51dce1eac7508f4104de1ebc3bf87ad1c561254019823d084600e4007822f0d0a1b2c27d828f02d6437c03b912d08ce00341259107095600dc5f5403b934a095201cc6cb04ce0064054802d003202a42d2800f045e095c36581fd084600e413782910c8201140468007091a271c5f54039803202a4007822f04ae1a14753884104fe17f459e80af05f62fac0848f4f000d00de00c84e9190e283201ac01908462a9c7ef87ac8067006427283a9172500c60c4800d01b100be2b8804a802f00642fe861f03d22faa007c00f029a0cca007c01903fa108c24c90c30f563a840988017001e286c11e400f934a003a016c1fd0496083c12a84ed0846092c4d887af0f3e125c09880931e7609ba015c1510481009e34180190b4a1a72000c001228d008e00090ec803b0004838401b8002457200cc0010435005e3428256801f003c137401582023fb2009c49501e6026483687af0efe1eb43c187ab0f0e107c27283a9000a40241e580bd0b82168c07a88210039003e7a08256800b00cc20940038a022e8a000c0050002003c00183eb09e6043c006813517b606b41f2901903f60ebc31586210c360c3405f81310c9e24641008049043e009c00f400f8002054c2b8813101520684208810f03fa002487e806100ca1eac02b822f0e5202f4067810304aa3de413791f704ad002611e81fd047e43f2002c009021e00040a980a9000a155c0e480090152001400081530a860742004c001001a043c0a981fb000618840c540058262043c0eb8001001a06840a984110d2600145ed80490046150c0ea81df00120aac374806705f60c5c093800f04ae1a0c0fe80bb226e43f2007c693000e0ccc005c1f103cd00262a186930ad61044133800f001607f400386970d360a1c100823d052a38440c587230012093460f866f0aba156c05e9069065a017a002c56b000206840a984110b460014005400f852a0662005c1fd21fa0a546c740058a7a04c408781d70002054c155818b000a19b429e81f90e46147c00581f500e60afc4d9831323060cca005c0f90662088c18b80cb018a03a419981e704f20572002c53d021e04c40eb82ab00ce0cac194853b09ba04cc2ae855b066612ac4df8b19027a04e407c8193002a007a000c131000a0eec087800b07d60004009800f002203e400b82670b960abc0e2817f02b605bc29680810ae2444200bc1550bce055a007c02b0025000601680010036043c57a800b07d602a41f9801903ae0c842d1800504ae001c341828517d613ac0fe8017001e123406b90fb062e1eb419987911cda06aa00dc02d021e000457a800b07d60014060801b00f900b60878005005a02d40a2402d80160fac00c80070326043c1f981d70642001400b85c9056a06ac0588220802f064c087800b07e600640eb832107d60014133867b223a021407b801701e500ae07080f280370354079401983ca034c05e80190496001400583eb024e02a48fd81fd041e0ccc27388cf049a077200cc10f02f10016005853d021e0014647818b1356156c000801901ee0ccc038801a803300940808182800b043c002814503be002c29e83f906420fac00c802b095600b4078803f01960d1404e801f02c6001a016c10100d21c8c00f855b0aba2a4c21f8272805700640878005028a077c005853d01ee0ccc067830b005a00ac028855d022a007a016c0cf042607440e1402b800a0ccc067800b07d625e41138267062229da00cc0050016043c1f5801902f20cca00cc06f007e0474003809c800b043c002803501ed0016087800b01f2004424980150a7a001404284ab03a203dc54f807a802b031478a4005821e14f41fc832101f2065c14380110032001457a8493003e0054013c27d005e045c1994019898a134c1ef4015821e065c1438005032e007c3188325028241a2007c1fd084a0924157400b821e00ec1f04009864215642bd400598c201640784001801a00440008005006e010c3524005801a000400e8009006200142808267018100160088001175a0034000801d001200c4013800f04be00440028321002a002c28f81a5003207342db401984be0064028918b0022001419081df07f60cb4158400b801a009c007825f001200440028321002a014414181af087a1224005803905f9005624284770ace00aa004c0010011003e0068001003a004400a803d0ace00b464c800e805b00440008015007a2c740d3800d004e00b406380fd00f500b60068001004e005428f8011007a069400c8565034e159c2448047028a00b4053801e808f004401683fa8033004421f843907f6006201ec011175900c61f58074802b00040088015175900ae244812b176e02dc06989f0802b0034000801d004e) (ReplayFast.packedGroup 4 0x475200fc00d04a200244bd8130802f17f401382568017002400580d1003207f4272800900160a9477387af0efe1eb4715849506ca12141ab842302f60acc2658017005e08ba00bc019054a121486d8beb036a30740308c028017006412b801106ae07f4211823d00160ea47ca4011803207f421184e5001a09443c487870f221eac55389b1217e2fac125849916b208bc05489c7000e3932005c485001a09440c0831702610026005826f001208f4152800f803207f42728ee70f5e1dfc24a842306ae0ccc2b88078801300640fe842306ae095409b800d04a20fa4199820f049600245ac8ffd17d6170421b848d082a0172004c01903fa108c054834900c204042b880088017095c12a8095003209540fe8423030a08bc272800d04a2002c77384950f5e1dfc00780610ae200a419c8beb16b2271c05480070465003e12a81fd030a08bc255800d04a219140078abf0dd63ff478e80170e56099408985c90669003e00c81fd092a02a4119809f000e041c4e38fa917d5002e00c825503fa061411784ab017613f40068251020200c4088800b047a0ea4098800f01521a0c04f8e1f006a04f45f580a3023e029c0dc400f89562afc7fe82dd0e562d92005c151003209540fe8423030a08bc0068251001606c406981308017040425581c70022)) (q (ReplayFast.packedGroup 3 0xc8d584d90b96034c015800f081d000600c83e9000e001400080bd0025001e0e7833280070064004800d04a214040fe842300160084054802d0c8a000c00a8aa7019a2fac117813b0be5000e00c80210012002c00f80030036003412880a9005a19140fe84950262095c18b8233000e008c0ca801c800700640068251015200b42d2823d03fa108c001822f019a1ebc3bf83f5002b00640fe87ad0f621f1c3c8800d04a200b43228085002a005c33c401580320034128856b023604443a982a30b8202240984003827612ac0018bf700020052010c009001a0944010824b1f5604c2010c01903fa108c272826f092e) (q (ReplayFast.packedGroup 1 0x944189800104aa095c928814712f6060400885c11fd608f2000c003001a0944189800101523c7404a4001803200b40b981fd0006000411e800d04a2) (ReplayFast.packedGroup 0 0x26200640fe8003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29662 : (runProg 6 (evenMask 217) (s29662,get4 s29662 0) p29662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h24 h56 h64 h78 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u56 (R u24 (R u20 Z1208 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1219 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1220 20) 24) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s29662 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4052 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1142 u88 88),(R Z5669 u32 32),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2035,Z6676,Z2035,Z2035⟩,⟨Z2958,(R Z7841 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4861 u8 8) u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1350,Z6012,Z1350,Z1350⟩,⟨(R u107 Z2237 107),(R Z6855 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5108 u14 14) u23 23) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1588,Z6296,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7288,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3321⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5184 u14 14) u78 78) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1866,Z6498,Z1866,Z1866⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7692 u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3656⟩⟩,⟨⟨⟨Z35,(R (R Z4180 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1196 u88 88),(R Z5755 u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2061 56),(R Z6710 u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2985⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R (R Z4919 u14 14) u78 78),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1397,Z6058,Z1397,Z1397⟩,⟨(R u107 Z2270 107),(R Z6949 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3181 u64 64)⟩,⟨⟨Z501,(R (R Z5126 u14 14) u78 78),Z501,Z501⟩,⟨(R Z1624 u93 93),Z6338,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2513 113),Z7442,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3417⟩,⟨⟨Z936,(R (R Z5258 u32 32) u93 93),Z936,Z936⟩,⟨Z1887,(R Z6534 u92 92),Z1887,Z1887⟩,⟨Z2731,(R Z7735 u92 92),Z2731,Z2731⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4484,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1304 u81 81),Z5840,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2155,Z6782,Z2155,Z2155⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R Z5059 u14 14) u23 23) u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u20 Z1427 20),Z6126,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2312 45),Z7193,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3206⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1768,Z6374,Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z7466,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3553⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R Z5525 u23 23),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1956,(R Z6562 u92 92),Z1956,Z1956⟩,⟨Z2787,(R Z7760 u92 92),Z2787,Z2787⟩,Z3817⟩⟩,⟨⟨⟨Z141,(R (R (R Z4756 u8 8) u14 14) u78 78),Z141,Z141⟩,⟨Z1320,Z5986,Z1320,Z1320⟩,⟨(R u43 Z2213 43),Z6833,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z348,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z348,Z348⟩,⟨Z1526,Z6190,Z1526,Z1526⟩,⟨Z2329,(R Z7248 u92 92),Z2329,Z2329⟩,Z3258⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5162 u14 14) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u107 Z1819 107),(R Z6412 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),(R Z7538 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3591⟩,⟨⟨Z1072,(R Z5558 u23 23),Z1072,Z1072⟩,⟨Z1992,Z6610,Z1992,Z1992⟩,⟨(R u56 Z2852 56),Z7788,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4136 u14 14) u23 23) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),(R Z5693 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2044,Z6684,Z2044,Z2044⟩,⟨Z2965,(R Z7845 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u92 92),Z6020,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2241 107),Z6870,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z463,(R (R (R Z5113 u14 14) u23 23) u78 78),Z463,Z463⟩,⟨Z1605,Z6308,Z1605,Z1605⟩,⟨(R u49 Z2492 49),Z7402,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5191 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1874,Z6508,Z1874,Z1874⟩,⟨(R u49 Z2688 49),Z7697,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4236 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R Z5766 u32 32),Z1254,Z1254⟩,⟨Z2079,Z6725,Z2079,Z2079⟩,Z2989⟩,⟨⟨Z277,(R Z4958 u22 22),Z277,Z277⟩,⟨Z1404,Z6066,Z1404,Z1404⟩,⟨(R u107 Z2277 107),(R Z6999 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3188⟩,⟨⟨(R Z508 u78 78),(R (R Z5130 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6346 u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7447 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3460⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z5305 u112 112),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u45 Z1892 45),(R Z6540 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2768,(R (R Z7740 u64 64) u92 92),Z2768,Z2768⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4604 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1308,(R Z5866 u112 112),Z1308,Z1308⟩,⟨Z2178,Z6788,Z2178,Z2178⟩,(R u107 Z3035 107)⟩,⟨⟨Z331,(R (R (R Z5063 u14 14) u32 32) u78 78),Z331,Z331⟩,⟨(R Z1436 u32 32),Z6138,(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u109 Z2316 109),(R Z7201 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3210⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5148 u14 14) u32 32) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1772,Z6382,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z7488 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩,⟨⟨(R u20 Z1004 20),(R (R (R Z5532 u23 23) u32 32) u93 93),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1966,Z6570,Z1966,Z1966⟩,⟨Z2831,(R Z7764 u92 92),Z2831,Z2831⟩,Z3830⟩⟩,⟨⟨⟨Z172,(R (R (R Z4760 u8 8) u14 14) u78 78),Z172,Z172⟩,⟨Z1324,(R Z5991 u92 92),Z1324,Z1324⟩,⟨(R u43 Z2224 43),(R Z6841 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3080⟩,⟨⟨Z386,(R (R (R Z5095 u14 14) u22 22) u78 78),Z386,Z386⟩,⟨(R (R (R Z1545 u14 14) u22 22) u32 32),Z6202,(R (R (R Z1545 u14 14) u22 22) u32 32),(R (R (R Z1545 u14 14) u22 22) u32 32)⟩,⟨(R u45 Z2334 45),(R Z7252 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3263⟩,⟨⟨Z618,(R (R Z5166 u14 14) u78 78),Z618,Z618⟩,⟨Z1833,Z6422,Z1833,Z1833⟩,⟨Z2626,Z7586,Z2626,Z2626⟩,Z3601⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R Z5578 u23 23) u112 112),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1996,(R Z6628 u64 64),Z1996,Z1996⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7795 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4152 u14 14) u32 32) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1188,(R (R Z5710 u32 32) u93 93),Z1188,Z1188⟩,⟨Z2049,Z6692,Z2049,Z2049⟩,⟨Z2972,(R Z7852 u64 64),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4910 u14 14) u78 78) u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1358,(R Z6028 u64 64),Z1358,Z1358⟩,⟨(R u43 Z2245 43),(R Z6877 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3153 u93 93)⟩,⟨⟨Z483,(R (R (R Z5117 u14 14) u32 32) u78 78),Z483,Z483⟩,⟨Z1615,Z6318,Z1615,Z1615⟩,⟨(R u49 Z2502 49),(R Z7410 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3375⟩,⟨⟨(R Z908 u22 22),(R Z5223 u23 23),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1878,Z6518,Z1878,Z1878⟩,⟨(R u113 Z2712 113),Z7721,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4376 u23 23),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1278,(R (R Z5782 u32 32) u112 112),Z1278,Z1278⟩,⟨(R (R Z2100 u112 112) u120 120),(R Z6747 u64 64),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,Z2994⟩,⟨⟨Z289,(R Z4981 u32 32),Z289,Z289⟩,⟨(R Z1410 u92 92),Z6084,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2299 45),(R Z7033 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3195⟩,⟨⟨Z512,(R (R Z5135 u14 14) u78 78),Z512,Z512⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6358,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7451 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩,⟨⟨(R Z988 u81 81),(R Z5482 u22 22),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u109 Z1925 109),(R Z6548 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2778,(R (R Z7747 u64 64) u92 92),Z2778,Z2778⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4704 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1312,Z5958,Z1312,Z1312⟩,⟨Z2201,Z6797,Z2201,Z2201⟩,(R u107 Z3044 107)⟩,⟨⟨Z335,(R (R Z5067 u14 14) u78 78),Z335,Z335⟩,⟨Z1474,Z6158,Z1474,Z1474⟩,⟨(R u109 Z2321 109),Z7225,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 Z577 16),(R (R (R (R Z5152 u14 14) u32 32) u78 78) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1780,Z6390,Z1780,Z1780⟩,⟨Z2574,(R Z7525 u92 92),Z2574,Z2574⟩,Z3572⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R Z5541 u23 23) u93 93),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1980,Z6584,Z1980,Z1980⟩,⟨(R Z2836 u120 120),Z7776,(R Z2836 u120 120),(R Z2836 u120 120)⟩,Z3847⟩⟩,⟨⟨⟨Z180,(R (R (R Z4765 u8 8) u14 14) u78 78),Z180,Z180⟩,⟨Z1328,Z5998,Z1328,Z1328⟩,⟨(R u107 Z2228 107),(R Z6845 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3095⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5100 u14 14) u22 22) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1563,Z6210,Z1563,Z1563⟩,⟨(R u109 Z2361 109),Z7263,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3303⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5172 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1853,Z6432,Z1853,Z1853⟩,⟨(R u56 (R u20 Z2647 20) 56),(R (R Z7596 u64 64) u92 92),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,Z3613⟩,⟨⟨Z1128,(R (R Z5612 u32 32) u112 112),Z1128,Z1128⟩,⟨Z2017,Z6642,Z2017,Z2017⟩,⟨(R u113 Z2921 113),Z7813,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4168 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1192,(R (R Z5715 u32 32) u93 93),Z1192,Z1192⟩,⟨Z2054,(R Z6700 u64 64),Z2054,Z2054⟩,Z2978⟩,⟨⟨Z247,(R (R Z4914 u14 14) u78 78),Z247,Z247⟩,⟨Z1362,Z6046,Z1362,Z1362⟩,⟨(R u43 Z2249 43),(R Z6907 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3177⟩,⟨⟨Z489,(R (R Z5121 u14 14) u78 78),Z489,Z489⟩,⟨(R Z1619 u93 93),Z6328,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u113 Z2508 113),Z7438,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R Z5234 u23 23),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1883,Z6526,Z1883,Z1883⟩,⟨(R u113 Z2719 113),Z7727,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4400 u23 23),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1290,(R Z5802 u112 112),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6755,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2998⟩,⟨⟨(R Z298 u78 78),Z5044,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1417,Z6094,Z1417,Z1417⟩,⟨(R u45 Z2307 45),(R (R Z7136 u64 64) u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3200⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5139 u14 14) u78 78) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1742,Z6366,Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z7457,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3521⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z5514 u23 23),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1939,(R Z6554 u92 92),Z1939,Z1939⟩,⟨(R Z2782 u120 120),(R Z7756 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4751 u8 8) u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,Z5974,Z1316,Z1316⟩,⟨Z2205,(R Z6805 u64 64),Z2205,Z2205⟩,Z3056⟩,⟨⟨Z343,(R (R Z5072 u14 14) u78 78),Z343,Z343⟩,⟨Z1489,Z6178,Z1489,Z1489⟩,⟨(R u109 Z2325 109),Z7242,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3241⟩,⟨⟨Z593,(R (R Z5157 u14 14) u78 78),Z593,Z593⟩,⟨(R u43 Z1789 43),(R Z6398 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R (R Z7530 u64 64) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3579⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R Z5552 u23 23),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1988,Z6594,Z1988,Z1988⟩,⟨(R u56 Z2841 56),Z7783,(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3860⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4848 u8 8),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1340,Z6006,Z1340,Z1340⟩,⟨(R u107 Z2233 107),Z6850,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5104 u14 14) u23 23) u78 78) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1570 u78 78) u93 93),Z6220,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7283,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z764,(R (R (R Z5178 u14 14) u78 78) u112 112),Z764,Z764⟩,⟨Z1860,Z6442,Z1860,Z1860⟩,⟨(R Z2675 u120 120),(R Z7629 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3637⟩,⟨⟨Z1138,(R Z5645 u112 112),Z1138,Z1138⟩,⟨Z2028,Z6662,Z2028,Z2028⟩,⟨(R u113 Z2937 113),Z7834,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4124 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1143 u88 88),(R Z5670 u32 32),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2038,Z6678,Z2038,Z2038⟩,⟨Z2959,(R Z7842 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4863 u8 8) u32 32) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1351,Z6014,Z1351,Z1351⟩,⟨(R u107 Z2238 107),Z6857,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5109 u14 14) u23 23) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1591,Z6298,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7292 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3322⟩,⟨⟨Z776,(R (R (R Z5185 u14 14) u78 78) u112 112),Z776,Z776⟩,⟨Z1867,Z6502,Z1867,Z1867⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7693 u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4184 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1197 u88 88),(R (R Z5756 u32 32) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2063 56),(R Z6712 u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2986⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4920 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1398,Z6060,Z1398,Z1398⟩,⟨(R u107 Z2271 107),Z6957,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3182 u64 64)⟩,⟨⟨Z505,(R (R (R Z5127 u14 14) u78 78) u93 93),Z505,Z505⟩,⟨Z1655,Z6340,Z1655,Z1655⟩,⟨(R u113 Z2515 113),(R Z7443 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3420⟩,⟨⟨Z979,(R Z5276 u32 32),Z979,Z979⟩,⟨Z1888,(R Z6536 u92 92),Z1888,Z1888⟩,⟨Z2734,(R Z7736 u92 92),Z2734,Z2734⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4496 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z5854 u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2175,(R Z6783 u92 92),Z2175,Z2175⟩,(R u107 Z3028 107)⟩,⟨⟨Z328,(R (R Z5060 u14 14) u78 78),Z328,Z328⟩,⟨(R u20 Z1428 20),(R Z6130 u92 92),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2313 109),Z7194,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3207⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5145 u14 14) u78 78) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1769,Z6376,Z1769,Z1769⟩,⟨(R u113 Z2552 113),Z7477,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3557⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5527 u23 23) u112 112),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1959,(R Z6564 u92 92),Z1959,Z1959⟩,⟨(R u56 Z2793 56),(R Z7761 u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R (R (R Z4757 u8 8) u14 14) u78 78) u93 93),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1321,Z5988,Z1321,Z1321⟩,⟨(R u43 Z2214 43),Z6837,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z352,(R (R (R (R Z5092 u14 14) u22 22) u32 32) u78 78),Z352,Z352⟩,⟨(R (R (R Z1540 u14 14) u22 22) u32 32),(R Z6194 u92 92),(R (R (R Z1540 u14 14) u22 22) u32 32),(R (R (R Z1540 u14 14) u22 22) u32 32)⟩,⟨(R u45 Z2330 45),(R Z7249 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3260⟩,⟨⟨(R Z615 u92 92),(R (R Z5163 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1827 107),Z6414,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z7552,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3595⟩,⟨⟨(R (R Z1089 u81 81) u93 93),(R Z5566 u23 23),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1993,Z6612,Z1993,Z1993⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7790 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4140 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1185,(R Z5699 u112 112),Z1185,Z1185⟩,⟨Z2046,(R Z6686 u64 64),Z2046,Z2046⟩,⟨Z2968,(R Z7847 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4907 u14 14) u23 23) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1355 u92 92),Z6022,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2242,Z6871,Z2242,Z2242⟩,(R u109 Z3139 109)⟩,⟨⟨Z474,(R (R (R Z5114 u14 14) u23 23) u78 78),Z474,Z474⟩,⟨Z1606,(R Z6310 u92 92),Z1606,Z1606⟩,⟨(R u49 Z2493 49),Z7405,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5192 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1875,Z6510,Z1875,Z1875⟩,⟨(R u49 Z2694 49),Z7703,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4340 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1255,(R (R Z5769 u32 32) u112 112),Z1255,Z1255⟩,⟨Z2082,Z6729,Z2082,Z2082⟩,Z2990⟩,⟨⟨Z283,(R Z4960 u22 22),Z283,Z283⟩,⟨(R Z1407 u92 92),Z6074,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2278 107),Z7003,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3189⟩,⟨⟨Z509,(R (R Z5131 u14 14) u78 78),Z509,Z509⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z6348 u64 64),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R Z7448 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5423 u22 22) u23 23),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u45 Z1899 45),(R Z6542 u92 92),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2769,(R Z7743 u92 92),Z2769,Z2769⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1309,Z5943,Z1309,Z1309⟩,⟨Z2196,Z6790,Z2196,Z2196⟩,(R u107 Z3037 107)⟩,⟨⟨Z332,(R (R Z5064 u14 14) u78 78),Z332,Z332⟩,⟨Z1467,Z6150,Z1467,Z1467⟩,⟨(R u109 Z2317 109),(R Z7205 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211⟩,⟨⟨Z559,(R (R (R Z5149 u14 14) u32 32) u78 78),Z559,Z559⟩,⟨Z1774,Z6384,Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R Z7512 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩,⟨⟨(R u20 Z1005 20),(R (R Z5533 u23 23) u93 93),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1967,Z6574,Z1967,Z1967⟩,⟨Z2833,(R (R Z7765 u64 64) u92 92),Z2833,Z2833⟩,Z3831⟩⟩,⟨⟨⟨Z174,(R (R (R Z4761 u8 8) u14 14) u78 78),Z174,Z174⟩,⟨Z1325,(R Z5992 u92 92),Z1325,Z1325⟩,⟨(R u43 Z2225 43),(R Z6842 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3083⟩,⟨⟨Z392,(R (R (R Z5096 u14 14) u22 22) u78 78),Z392,Z392⟩,⟨Z1556,Z6204,Z1556,Z1556⟩,⟨(R u45 Z2335 45),(R Z7253 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3291⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1837,Z6424,Z1837,Z1837⟩,⟨Z2628,(R Z7590 u92 92),Z2628,Z2628⟩,Z3602⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R Z5584 u23 23),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z2006,Z6630,Z2006,Z2006⟩,⟨Z2893,(R Z7796 u64 64),Z2893,Z2893⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4156 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1189,(R (R Z5711 u32 32) u93 93),Z1189,Z1189⟩,⟨Z2050,Z6694,Z2050,Z2050⟩,Z2973⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4911 u14 14) u32 32) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1359 u92 92),Z6032,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2246 43),(R Z6882 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3158⟩,⟨⟨(R Z484 u14 14),(R (R Z5118 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1616,Z6320,Z1616,Z1616⟩,⟨(R u49 Z2505 49),(R Z7434 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3376⟩,⟨⟨Z926,(R (R Z5224 u23 23) u93 93),Z926,Z926⟩,⟨Z1879,Z6520,Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z7723,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4380 u23 23) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1279,Z5789,Z1279,Z1279⟩,⟨(R (R Z2101 u112 112) u120 120),Z6751,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,Z2995⟩,⟨⟨Z292,(R Z4992 u32 32),Z292,Z292⟩,⟨(R Z1411 u92 92),Z6086,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2300 45),(R Z7118 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3197⟩,⟨⟨(R u43 Z519 43),(R (R Z5136 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6360,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7452 u64 64) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3491⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z5487 u22 22),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R u109 Z1930 109),(R Z6549 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2779,(R Z7750 u92 92),Z2779,Z2779⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4708 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1313,Z5962,Z1313,Z1313⟩,⟨Z2202,Z6800,Z2202,Z2202⟩,(R u107 Z3045 107)⟩,⟨⟨Z336,(R (R (R Z5068 u14 14) u78 78) u112 112),Z336,Z336⟩,⟨Z1475,Z6162,Z1475,Z1475⟩,⟨(R u109 Z2322 109),(R Z7238 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z579,(R (R (R Z5154 u14 14) u32 32) u78 78),Z579,Z579⟩,⟨Z1781,Z6392,Z1781,Z1781⟩,⟨Z2575,(R Z7526 u92 92),Z2575,Z2575⟩,Z3574⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z5546 u23 23) u32 32) u112 112),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1981,Z6586,Z1981,Z1981⟩,⟨(R Z2837 u120 120),Z7777,(R Z2837 u120 120),(R Z2837 u120 120)⟩,Z3854⟩⟩,⟨⟨⟨Z182,(R (R (R Z4766 u8 8) u14 14) u78 78),Z182,Z182⟩,⟨Z1330,Z6000,Z1330,Z1330⟩,⟨(R u107 Z2229 107),(R Z6846 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3099⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z5101 u14 14) u22 22) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1566 u78 78) u93 93),Z6214,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2363 109),Z7276,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z724,(R (R (R Z5173 u14 14) u78 78) u112 112),Z724,Z724⟩,⟨Z1856,Z6434,Z1856,Z1856⟩,⟨(R u20 Z2648 20),Z7599,(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3620⟩,⟨⟨Z1129,(R Z5614 u32 32),Z1129,Z1129⟩,⟨Z2018,Z6646,Z2018,Z2018⟩,⟨(R u113 Z2924 113),(R Z7826 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,(R (R Z5716 u32 32) u93 93),Z1193,Z1193⟩,⟨(R u56 Z2055 56),Z6702,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2979⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R (R Z4915 u14 14) u78 78),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1363,Z6048,Z1363,Z1363⟩,⟨(R u43 Z2250 43),Z6915,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3178⟩,⟨⟨Z495,(R (R (R Z5122 u14 14) u78 78) u112 112),Z495,Z495⟩,⟨(R Z1620 u93 93),Z6330,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2509 113),Z7439,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3388⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z5236 u93 93),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1884,Z6528,Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z7728,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4404 u23 23) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1296,(R Z5818 u112 112),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6758,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2999⟩,⟨⟨(R Z299 u78 78),Z5045,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u20 Z1421 20),(R Z6098 u64 64),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2309 45),Z7165,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3202⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5140 u14 14) u78 78) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1754,Z6368,Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z7459,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3522⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R Z5521 u23 23) u93 93),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1943,(R Z6556 u92 92),Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R Z7757 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4753 u8 8) u14 14) u22 22) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1317,Z5976,Z1317,Z1317⟩,⟨Z2206,(R Z6808 u92 92),Z2206,Z2206⟩,Z3067⟩,⟨⟨Z345,(R (R (R (R Z5088 u14 14) u22 22) u23 23) u78 78),Z345,Z345⟩,⟨Z1490,Z6180,Z1490,Z1490⟩,⟨(R u109 Z2326 109),Z7244,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3244⟩,⟨⟨Z606,(R (R Z5158 u14 14) u78 78),Z606,Z606⟩,⟨(R u43 Z1792 43),(R Z6400 u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2604 113),Z7533,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3581⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5553 u23 23),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1989,(R Z6598 u64 64),Z1989,Z1989⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7784,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3861⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z4849 u8 8) u32 32) u93 93),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1341,Z6007,Z1341,Z1341⟩,⟨(R u107 Z2234 107),Z6851,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5105 u14 14) u23 23) u32 32) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1572,Z6222,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7284,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R Z772 u80 80),(R (R Z5180 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1862,(R Z6446 u64 64),Z1862,Z1862⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7688 u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3641⟩,⟨⟨Z1139,(R (R Z5653 u32 32) u93 93),Z1139,Z1139⟩,⟨Z2029,Z6666,Z2029,Z2029⟩,⟨Z2942,(R Z7836 u64 64),Z2942,Z2942⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4131 u14 14) u22 22) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1144 u88 88),(R Z5671 u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,Z6680,Z2041,Z2041⟩,⟨Z2962,Z7843,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4866 u8 8) u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1352,Z6016,Z1352,Z1352⟩,⟨(R u107 Z2239 107),Z6863,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z455,(R (R (R (R Z5110 u14 14) u23 23) u78 78) u112 112),Z455,Z455⟩,⟨Z1603,Z6300,Z1603,Z1603⟩,⟨(R Z2456 u64 64),Z7400,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3324⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1869,Z6504,Z1869,Z1869⟩,⟨Z2681,(R Z7695 u92 92),Z2681,Z2681⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4188 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u88 88),(R Z5762 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2066 56),Z6714,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z2987⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R (R Z4952 u22 22) u23 23),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1399,(R Z6062 u92 92),Z1399,Z1399⟩,⟨(R u107 Z2272 107),(R Z6982 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5128 u14 14) u32 32) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z6342,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2516 113),(R Z7444 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3434⟩,⟨⟨Z980,(R Z5287 u112 112),Z980,Z980⟩,⟨Z1889,(R Z6537 u92 92),Z1889,Z1889⟩,⟨(R u56 Z2748 56),(R Z7737 u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3737⟩⟩,⟨⟨⟨Z87,(R (R Z4515 u32 32) u93 93),Z87,Z87⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5855 u112 112),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2176,Z6784,Z2176,Z2176⟩,(R u107 Z3031 107)⟩,⟨⟨Z329,(R (R Z5061 u14 14) u78 78),Z329,Z329⟩,⟨Z1429,(R Z6132 u92 92),Z1429,Z1429⟩,⟨(R u109 Z2314 109),Z7196,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3208⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1770,Z6378,Z1770,Z1770⟩,⟨(R u113 Z2553 113),(R Z7478 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3559⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z5529 u23 23),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1961,(R (R Z6566 u64 64) u92 92),Z1961,Z1961⟩,⟨(R u56 Z2795 56),(R (R Z7762 u64 64) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3826⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R (R Z4758 u8 8) u14 14) u32 32) u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1322,(R Z5989 u92 92),Z1322,Z1322⟩,⟨(R u43 Z2217 43),(R Z6839 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z380,(R (R (R Z5093 u14 14) u22 22) u78 78),Z380,Z380⟩,⟨(R (R Z1541 u22 22) u32 32),(R Z6196 u92 92),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u45 Z2331 45),(R Z7250 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3261⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5164 u14 14) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u107 Z1828 107),Z6418,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R Z7556 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3596⟩,⟨⟨(R (R Z1090 u81 81) u93 93),(R (R Z5567 u23 23) u112 112),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1994,Z6614,Z1994,Z1994⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7791,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4144 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1186,(R Z5700 u112 112),Z1186,Z1186⟩,⟨Z2047,(R Z6688 u64 64),Z2047,Z2047⟩,⟨Z2970,(R Z7848 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4908 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1356 u92 92),Z6024,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2243 43),Z6872,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z475,(R (R Z5115 u14 14) u78 78),Z475,Z475⟩,⟨Z1607,(R Z6312 u92 92),Z1607,Z1607⟩,⟨(R u49 Z2494 49),Z7406,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5214 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1876,Z6514,Z1876,Z1876⟩,⟨(R u49 Z2700 49),(R Z7704 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4364 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1275,(R (R Z5774 u32 32) u112 112),Z1275,Z1275⟩,⟨Z2088,(R Z6738 u92 92),Z2088,Z2088⟩,Z2991⟩,⟨⟨Z285,(R Z4963 u22 22),Z285,Z285⟩,⟨(R Z1408 u92 92),Z6078,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2294 u112 112),(R Z7008 u64 64),(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3191⟩,⟨⟨(R Z510 u78 78),(R (R Z5132 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z6350,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2525 49),(R Z7449 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3463⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5456 u22 22) u93 93),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u109 Z1918 109),(R Z6544 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,(R Z7744 u92 92),Z2770,Z2770⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4628,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1310,Z5954,Z1310,Z1310⟩,⟨Z2197,(R Z6792 u64 64),Z2197,Z2197⟩,(R u107 Z3041 107)⟩,⟨⟨Z333,(R (R Z5065 u14 14) u78 78),Z333,Z333⟩,⟨Z1468,Z6152,Z1468,Z1468⟩,⟨(R u109 Z2319 109),Z7216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z565,(R (R (R Z5150 u14 14) u32 32) u78 78),Z565,Z565⟩,⟨Z1775,Z6386,Z1775,Z1775⟩,⟨(R u113 Z2557 113),(R Z7522 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3569⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R (R Z5537 u23 23) u93 93) u112 112),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1969,Z6578,Z1969,Z1969⟩,⟨(R Z2834 u120 120),(R (R Z7767 u64 64) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3842⟩⟩,⟨⟨⟨Z176,(R (R (R Z4762 u8 8) u14 14) u78 78),Z176,Z176⟩,⟨Z1326,Z5994,Z1326,Z1326⟩,⟨(R u107 Z2226 107),(R Z6843 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3089⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1558,Z6206,Z1558,Z1558⟩,⟨(R u45 Z2337 45),(R Z7255 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3294⟩,⟨⟨(R u109 Z657 109),(R (R Z5169 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1849,Z6426,Z1849,Z1849⟩,⟨(R u56 Z2645 56),(R Z7593 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3603⟩,⟨⟨Z1126,(R Z5585 u23 23),Z1126,Z1126⟩,⟨Z2009,Z6634,Z2009,Z2009⟩,⟨(R u49 Z2902 49),(R Z7807 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4160 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1190,(R (R (R Z5712 u32 32) u93 93) u112 112),Z1190,Z1190⟩,⟨Z2051,Z6696,Z2051,Z2051⟩,Z2975⟩,⟨⟨(R u65 Z239 65),(R (R Z4912 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,Z6034,Z1360,Z1360⟩,⟨(R u43 Z2247 43),Z6903,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3165⟩,⟨⟨(R Z485 u14 14),(R (R Z5119 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1617,Z6324,Z1617,Z1617⟩,⟨(R u113 Z2506 113),Z7435,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3378⟩,⟨⟨Z927,(R (R Z5225 u23 23) u32 32),Z927,Z927⟩,⟨Z1880,Z6522,Z1880,Z1880⟩,⟨(R u113 Z2714 113),Z7724,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4388 u23 23),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1283,(R Z5791 u112 112),Z1283,Z1283⟩,⟨Z2102,Z6753,Z2102,Z2102⟩,Z2996⟩,⟨⟨(R Z295 u78 78),(R Z5018 u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1415 20),Z6090,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2301 45),(R Z7131 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3198⟩,⟨⟨(R u43 Z522 43),(R (R Z5137 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6362 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2529 49),Z7455,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩,⟨⟨(R u20 Z991 20),(R (R Z5510 u23 23) u93 93),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 Z1931 109),(R Z6550 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2780,(R Z7754 u92 92),Z2780,Z2780⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4733 u8 8) u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1314,Z5970,Z1314,Z1314⟩,⟨Z2203,Z6801,Z2203,Z2203⟩,Z3047⟩,⟨⟨Z340,(R (R Z5070 u14 14) u78 78),Z340,Z340⟩,⟨Z1477,Z6174,Z1477,Z1477⟩,⟨(R u109 Z2323 109),Z7239,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3237⟩,⟨⟨(R u16 Z582 16),(R (R (R Z5155 u14 14) u32 32) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1782,Z6394,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7528 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3575⟩,⟨⟨Z1042,(R (R Z5549 u23 23) u32 32),Z1042,Z1042⟩,⟨Z1982,Z6588,Z1982,Z1982⟩,⟨(R Z2838 u120 120),(R Z7781 u64 64),(R Z2838 u120 120),(R Z2838 u120 120)⟩,Z3858⟩⟩,⟨⟨⟨Z185,(R (R (R Z4767 u8 8) u14 14) u78 78),Z185,Z185⟩,⟨Z1338,Z6002,Z1338,Z1338⟩,⟨(R u107 Z2230 107),(R (R Z6847 u64 64) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3100 u92 92)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z5102 u14 14) u23 23) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6216,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7281,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u16 Z732 16),(R (R Z5175 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1858,Z6436,Z1858,Z1858⟩,⟨Z2662,(R Z7604 u64 64),Z2662,Z2662⟩,Z3632⟩,⟨⟨Z1130,(R Z5638 u112 112),Z1130,Z1130⟩,⟨Z2020,Z6654,Z2020,Z2020⟩,⟨(R u113 Z2928 113),(R Z7829 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,(R (R Z5744 u93 93) u112 112),Z1194,Z1194⟩,⟨(R u56 Z2057 56),Z6704,(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2983⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z4916 u14 14) u78 78) u112 112),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1383,Z6050,Z1383,Z1383⟩,⟨(R u43 Z2251 43),Z6935,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z499,(R (R Z5124 u14 14) u78 78),Z499,Z499⟩,⟨(R Z1621 u93 93),Z6332,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2511 113),Z7440,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3412⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z5242 u112 112),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1885,(R Z6530 u64 64),Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R Z7729 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4452 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1301 u81 81) u93 93),Z5825,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6762,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨Z300,(R Z5048 u112 112),Z300,Z300⟩,⟨(R u20 Z1422 20),Z6102,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2310 45),Z7191,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3203⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5141 u14 14) u78 78) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1755,Z6370,Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z7460 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3524⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z5522 u23 23) u32 32),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1950,(R Z6558 u92 92),Z1950,Z1950⟩,⟨(R Z2784 u120 120),(R (R Z7758 u64 64) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z4754 u8 8) u14 14) u23 23) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1318,Z5978,Z1318,Z1318⟩,⟨(R u43 Z2210 43),Z6812,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3068⟩,⟨⟨Z346,(R (R (R Z5089 u14 14) u22 22) u78 78),Z346,Z346⟩,⟨Z1492,Z6182,Z1492,Z1492⟩,⟨(R u109 Z2327 109),Z7246,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3246⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5159 u14 14) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u107 Z1815 107),Z6406,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z7535,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3583⟩,⟨⟨(R Z1067 u22 22),(R (R Z5554 u23 23) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1990,(R Z6600 u64 64),Z1990,Z1990⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7786 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3862⟩⟩,⟨⟨⟨Z194,(R (R Z4859 u8 8) u32 32),Z194,Z194⟩,⟨Z1342,Z6008,Z1342,Z1342⟩,⟨(R u107 Z2235 107),Z6852,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5106 u14 14) u23 23) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1584,Z6226,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7285,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R Z773 u80 80),(R (R Z5181 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1863,(R Z6494 u92 92),Z1863,Z1863⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7689 u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3653⟩,⟨⟨Z1140,(R Z5661 u93 93),Z1140,Z1140⟩,⟨Z2032,(R Z6670 u64 64),Z2032,Z2032⟩,⟨Z2946,Z7837,Z2946,Z2946⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1145 u88 88),(R Z5682 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2043,Z6682,Z2043,Z2043⟩,⟨Z2963,Z7844,Z2963,Z2963⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4904 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1353,Z6018,Z1353,Z1353⟩,⟨(R u107 Z2240 107),Z6869,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z459,(R (R (R Z5112 u14 14) u23 23) u78 78),Z459,Z459⟩,⟨Z1604,Z6306,Z1604,Z1604⟩,⟨(R u49 Z2491 49),(R Z7401 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5190 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,Z6506,Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R (R Z7696 u64 64) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4208,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u88 88),(R (R Z5763 u32 32) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2076,(R Z6721 u92 92),Z2076,Z2076⟩,Z2988⟩,⟨⟨Z276,(R Z4957 u22 22),Z276,Z276⟩,⟨Z1403,(R Z6064 u92 92),Z1403,Z1403⟩,⟨(R u107 Z2276 107),Z6990,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3186⟩,⟨⟨(R Z507 u78 78),(R (R Z5129 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1674 u80 80) u92 92),Z6344,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2518 113),(R Z7445 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3437⟩,⟨⟨Z981,(R Z5304 u112 112),Z981,Z981⟩,⟨Z1890,(R Z6538 u92 92),Z1890,Z1890⟩,⟨(R Z2759 u22 22),(R Z7739 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3739⟩⟩,⟨⟨⟨Z88,(R (R Z4536 u93 93) u112 112),Z88,Z88⟩,⟨Z1307,Z5860,Z1307,Z1307⟩,⟨Z2177,Z6787,Z2177,Z2177⟩,(R u107 Z3033 107)⟩,⟨⟨Z330,(R (R (R Z5062 u14 14) u78 78) u93 93),Z330,Z330⟩,⟨(R u20 Z1433 20),Z6134,(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u109 Z2315 109),Z7200,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3209⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5147 u14 14) u78 78) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1771,Z6380,Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R Z7482 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3560⟩,⟨⟨(R u20 Z1003 20),(R Z5531 u23 23),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1962,(R (R Z6568 u64 64) u92 92),Z1962,Z1962⟩,⟨Z2828,(R Z7763 u92 92),Z2828,Z2828⟩,Z3829⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z4759 u8 8) u14 14) u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1323,(R Z5990 u92 92),Z1323,Z1323⟩,⟨(R u43 Z2222 43),(R Z6840 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z383,(R (R (R Z5094 u14 14) u22 22) u78 78),Z383,Z383⟩,⟨(R (R Z1544 u14 14) u22 22),Z6198,(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u45 Z2332 45),(R Z7251 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3262⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5165 u14 14) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u107 Z1830 107),Z6420,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),(R Z7578 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3598⟩,⟨⟨(R Z1091 u81 81),(R Z5569 u23 23),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1995,Z6618,Z1995,Z1995⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7793 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1187,(R (R Z5709 u32 32) u93 93),Z1187,Z1187⟩,⟨Z2048,Z6690,Z2048,Z2048⟩,⟨Z2971,(R Z7850 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4909 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1357 u92 92),(R Z6025 u64 64),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2244 43),(R Z6873 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5116 u14 14) u78 78) u93 93),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1608,Z6314,Z1608,Z1608⟩,⟨(R u49 Z2499 49),Z7408,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3372⟩,⟨⟨Z883,(R Z5222 u23 23),Z883,Z883⟩,⟨Z1877,Z6516,Z1877,Z1877⟩,⟨(R u113 Z2708 113),Z7708,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4372 u23 23),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1276,(R Z5776 u32 32),Z1276,Z1276⟩,⟨(R (R Z2096 u112 112) u120 120),Z6742,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z2993⟩,⟨⟨Z286,(R (R Z4969 u23 23) u32 32),Z286,Z286⟩,⟨(R Z1409 u92 92),Z6082,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2298 45),(R Z7030 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3193⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5133 u14 14) u78 78) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6352,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7450 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R Z5478 u22 22),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u109 Z1924 109),(R Z6546 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2777,(R Z7746 u92 92),Z2777,Z2777⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4700 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1311,Z5956,Z1311,Z1311⟩,⟨Z2199,(R Z6796 u92 92),Z2199,Z2199⟩,(R u107 Z3042 107)⟩,⟨⟨Z334,(R (R Z5066 u14 14) u78 78),Z334,Z334⟩,⟨Z1471,Z6156,Z1471,Z1471⟩,⟨(R u109 Z2320 109),(R Z7217 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5151 u14 14) u32 32) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1779,Z6388,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R Z7523 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3570⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R Z5539 u23 23) u93 93),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1979,Z6582,Z1979,Z1979⟩,⟨(R Z2835 u120 120),(R (R Z7768 u64 64) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3845⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z4763 u8 8) u14 14) u78 78) u112 112),Z178,Z178⟩,⟨Z1327,Z5996,Z1327,Z1327⟩,⟨(R u107 Z2227 107),(R Z6844 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3092⟩,⟨⟨(R Z401 u80 80),(R (R (R Z5099 u14 14) u22 22) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1560,Z6208,Z1560,Z1560⟩,⟨(R u109 Z2360 109),(R (R Z7256 u64 64) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3297⟩,⟨⟨(R u109 Z659 109),(R (R Z5171 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1850,Z6430,Z1850,Z1850⟩,⟨(R u56 (R u20 Z2646 20) 56),(R Z7595 u92 92),(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩,Z3604⟩,⟨⟨Z1127,(R Z5593 u112 112),Z1127,Z1127⟩,⟨Z2012,Z6638,Z2012,Z2012⟩,⟨(R u49 Z2908 49),Z7810,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4164 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1191,(R (R Z5714 u32 32) u93 93),Z1191,Z1191⟩,⟨(R u56 Z2052 56),(R Z6698 u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2976⟩,⟨⟨Z244,(R (R Z4913 u14 14) u78 78),Z244,Z244⟩,⟨Z1361,Z6036,Z1361,Z1361⟩,⟨(R u43 Z2248 43),Z6906,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3176⟩,⟨⟨Z488,(R (R Z5120 u14 14) u78 78),Z488,Z488⟩,⟨Z1618,Z6326,Z1618,Z1618⟩,⟨(R u113 Z2507 113),Z7436,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3380⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5230 u23 23) u112 112),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1882,Z6524,Z1882,Z1882⟩,⟨(R u113 Z2718 113),Z7725,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4396 u23 23),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1284,(R Z5797 u112 112),Z1284,Z1284⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6754 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2997⟩,⟨⟨(R Z297 u78 78),(R Z5042 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1416,Z6092,Z1416,Z1416⟩,⟨(R u45 Z2306 45),(R Z7132 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3199⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z5138 u14 14) u32 32) u78 78) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1731,(R Z6364 u92 92),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z7456,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3517⟩,⟨⟨(R u20 Z992 20),(R Z5512 u23 23),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z1936 109),(R Z6552 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2781 u120 120),(R Z7755 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4736 u8 8) u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1315,Z5972,Z1315,Z1315⟩,⟨Z2204,Z6803,Z2204,Z2204⟩,Z3052⟩,⟨⟨Z342,(R (R Z5071 u14 14) u78 78),Z342,Z342⟩,⟨Z1483,Z6176,Z1483,Z1483⟩,⟨(R u109 Z2324 109),Z7240,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3239⟩,⟨⟨Z589,(R (R (R Z5156 u14 14) u32 32) u78 78),Z589,Z589⟩,⟨Z1784,Z6396,Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7529 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3578⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R Z5550 u23 23) u32 32),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1985,Z6590,Z1985,Z1985⟩,⟨Z2839,Z7782,Z2839,Z2839⟩,Z3859⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4805 u8 8) u22 22),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1339,Z6005,Z1339,Z1339⟩,⟨(R u107 Z2232 107),Z6849,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3101 u92 92)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z5103 u14 14) u23 23) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1569 u78 78) u93 93),Z6218,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7282 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3313 u112 112)⟩,⟨⟨Z750,(R (R Z5177 u14 14) u78 78),Z750,Z750⟩,⟨Z1859,Z6440,Z1859,Z1859⟩,⟨Z2668,(R Z7626 u64 64),Z2668,Z2668⟩,Z3635⟩,⟨⟨Z1131,(R Z5644 u112 112),Z1131,Z1131⟩,⟨Z2021,Z6658,Z2021,Z2021⟩,⟨(R u113 Z2934 113),Z7833,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z4172 u14 14) u78 78) u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1195 u88 88),(R Z5754 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2060,(R Z6706 u64 64),Z2060,Z2060⟩,Z2984⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4918 u14 14) u78 78),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1385,Z6052,Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z6944,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3180 u64 64)⟩,⟨⟨Z500,(R (R Z5125 u14 14) u78 78),Z500,Z500⟩,⟨(R Z1622 u93 93),Z6334,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2512 113),Z7441,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3415⟩,⟨⟨(R Z934 u81 81),(R Z5248 u32 32),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1886,(R Z6532 u64 64),Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z7732 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4480,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1302 u81 81) u93 93),Z5826,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6779,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R Z5058 u14 14) u22 22) u78 78),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1423,Z6112,Z1423,Z1423⟩,⟨(R u45 Z2311 45),(R Z7192 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3205⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1756,Z6372,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z7463,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3525⟩,⟨⟨(R u20 Z997 20),(R Z5523 u23 23),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1955,(R Z6560 u92 92),Z1955,Z1955⟩,⟨(R Z2786 u120 120),(R Z7759 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3814⟩⟩,⟨⟨⟨Z139,(R (R (R Z4755 u8 8) u14 14) u78 78),Z139,Z139⟩,⟨Z1319,Z5980,Z1319,Z1319⟩,⟨(R u43 Z2212 43),(R Z6829 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z347,(R (R (R Z5090 u14 14) u22 22) u78 78),Z347,Z347⟩,⟨Z1519,Z6184,Z1519,Z1519⟩,⟨(R u109 Z2328 109),(R Z7247 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3252⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5160 u14 14) u78 78) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u107 Z1818 107),(R Z6410 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),Z7536,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3589⟩,⟨⟨Z1071,(R Z5556 u23 23),Z1071,Z1071⟩,⟨Z1991,Z6605,Z1991,Z1991⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7787,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4860 u8 8) u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,Z6010,Z1343,Z1343⟩,⟨(R u107 Z2236 107),Z6853,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3105⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5107 u14 14) u23 23) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1585,Z6294,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7287,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3318⟩,⟨⟨(R Z774 u80 80),(R (R Z5182 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1864,(R Z6496 u92 92),Z1864,Z1864⟩,⟨(R Z2678 u84 84),(R Z7691 u92 92),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3654⟩,⟨⟨Z1141,(R (R Z5667 u32 32) u112 112),Z1141,Z1141⟩,⟨Z2034,Z6674,Z2034,Z2034⟩,⟨Z2952,(R Z7839 u64 64),Z2952,Z2952⟩,(R (R (R Z3980 u8 8) u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29662 ok29662)
