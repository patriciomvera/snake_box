import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s16219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 747672308692598792) (lf 57349) (lf 57349)) (lf 105015642841255) (lf 133056612319460) (lf 3408225)) (node (node (lf 13758472325) (lf 8560136005003482988558) (lf 13758472325) (lf 13758472325)) (lf 139650863194294) (lf 8389501005) (lf 139648580960286)) (node (node (lf 118757524684936) (lf 9445588739837034741796) (lf 118757524684936) (lf 118757524684936)) (lf 51132458639373) (lf 70926621024313) (lf 139649252048936)) (node (node (lf 7315365925) (lf 855787287454646328) (lf 7315365925) (lf 7315365925)) (lf 1728711) (lf 70926889590849) (lf 122606552809508))) (node (node (node (lf 2483200005) (lf 8781496930589865377800) (lf 2483200005) (lf 2483200005)) (lf 66524816023605) (lf 15906676901) (lf 3449251)) (node (node (lf 1712269) (lf 801722101290909716) (lf 1712269) (lf 1712269)) (lf 140750441922748) (lf 16577880243) (lf 136351656640566)) (node (node (lf 253977) (lf 7231970444888118886438) (lf 253977) (lf 253977)) (lf 8707854109071898083468) (lf 1040507) (lf 112163071557696)) (node (node (lf 1089971177462849682) (lf 8707746011679214305340) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 8120901657) (lf 3326217) (lf 116011094589500))) (node (node (node (lf 11208417415) (lf 846770197829746700) (lf 11208417415) (lf 11208417415)) (lf 8389140541) (lf 16040911015) (lf 86871619387416)) (node (node (lf 99516071190675) (lf 9445480653445977653284) (lf 99516071190675) (lf 99516071190675)) (lf 6912860231) (lf 139104933028053) (lf 2031736)) (node (node (lf 100066833784966) (lf 103365502009400) (lf 100066833784966) (lf 100066833784966)) (lf 14027448525) (lf 139105067180221) (lf 136353669906516)) (node (node (lf 64325524332597) (lf 9445831973799331790956) (lf 64325524332597) (lf 64325524332597)) (lf 1827019) (lf 3408183) (lf 122608163455032))) (node (node (node (lf 11342651529) (lf 8707800028486463782924) (lf 11342651529) (lf 11342651529)) (lf 8523358271) (lf 1117020816129425608) (lf 7379508360984463310872)) (node (node (lf 10268893319) (lf 9445534696641506197540) (lf 10268893319) (lf 10268893319)) (lf 8560226109437932765320) (lf 8523800631) (lf 109961766567966)) (node (node (lf 11342766245) (lf 1099005863836680296) (lf 11342766245) (lf 11342766245)) (lf 134705007206549) (lf 14093889002893577404478) (lf 122606956150796)) (node (lf 134702859460773) (lf 16980353237) (lf 3260741) (lf 6124949611188743929864)))) (node (node (node (node (lf 1138821) (lf 9445480638052814864392) (lf 1138821) (lf 1138821)) (lf 1107989974220161174) (lf 7047258181) (lf 3178857)) (node (node (lf 10671480971) (lf 6567779561946705330196) (lf 10671480971) (lf 10671480971)) (lf 1581121) (lf 130307833233612) (lf 136350717116456)) (node (node (lf 221195) (lf 9445795905419894161444) (lf 221195) (lf 221195)) (lf 130305886871749) (lf 113643749955258445145505848) (lf 100067638165556)) (node (node (lf 7449403407) (lf 1071960072789655608) (lf 7449403407) (lf 7449403407)) (lf 2023647) (lf 141304359002305) (lf 1044957720103157796))) (node (node (node (lf 13221568645) (lf 6936615359831718608908) (lf 13221568645) (lf 13221568645)) (lf 66524279021593) (lf 1892455) (lf 3391869)) (node (node (lf 3422740499) (lf 846758097833099284) (lf 3422740499) (lf 3422740499)) (lf 11953940565911115702276) (lf 68727597867093) (lf 136352327729216)) (node (node (lf 1351717) (lf 9445579733737291612198) (lf 1351717) (lf 1351717)) (lf 12322920481182758551622) (lf 17114816755) (lf 136352327729216)) (node (node (lf 33538930286643) (lf 8781587031169715273788) (lf 33538930286643) (lf 33538930286643)) (lf 16711885001) (lf 3490079) (lf 116011631460420))) (node (node (node (lf 9740061028098481635332) (lf 1062942979943923724) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 68723839311925) (lf 66527500509225) (lf 105563317338136)) (node (node (lf 117108257235077) (lf 855777398695116836) (lf 117108257235077) (lf 117108257235077)) (lf 13893165191) (lf 136905641074869) (lf 139654620758136)) (node (node (lf 126456052375686) (lf 134151828045880) (lf 126456052375686) (lf 126456052375686)) (lf 1728595) (lf 139104664395965) (lf 139654620758136)) (node (lf 33538661720085) (lf 1728667) (lf 3359035) (lf 140752454680632))) (node (node (node (lf 9597722763) (lf 9445795892225754628108) (lf 9597722763) (lf 9597722763)) (lf 516127) (lf 1117020815994978472) (lf 9150449835259330035736)) (node (node (lf 10671546503) (lf 1044925280483213348) (lf 10671546503) (lf 10671546503)) (lf 1663051) (lf 16712130743) (lf 138549069316126)) (node (node (lf 128104447402121) (lf 846774590507515954) (lf 128104447402121) (lf 128104447402121)) (lf 9003002018649834406036) (lf 9445881521099734106334) (lf 1004407179904008204)) (node (lf 1098981675319574692) (lf 1826975) (lf 3359055) (lf 8707493781512778776584)))) (node (node (node (node (lf 1204363) (lf 846751500763332616) (lf 1204363) (lf 1204363)) (lf 31339772813353) (lf 7852564517) (lf 3342697)) (node (node (lf 13892837519) (lf 9002749779680795328532) (lf 13892837519) (lf 13892837519)) (lf 4362575929) (lf 8523735119) (lf 105565196386356)) (node (node (lf 1302559) (lf 855777398829334566) (lf 1302559) (lf 1302559)) (lf 130306155323533) (lf 1153058410315284712) (lf 116560312827956)) (node (node (lf 1573032) (lf 1071961172301299768) (lf 1573032) (lf 1573032)) (lf 2023575) (lf 141304291885248) (lf 1004406082137194534))) (node (node (node (lf 11074183301) (lf 7674584201973245181964) (lf 11074183301) (lf 11074183301)) (lf 1414164371881738266) (lf 7986798631) (lf 3539325)) (node (node (lf 12013707411) (lf 9445831925420820168724) (lf 12013707411) (lf 12013707411)) (lf 117111747289221) (lf 68727329169461) (lf 139651399532616)) (node (node (lf 125356406538405) (lf 9445777892120896274470) (lf 125356406538405) (lf 125356406538405)) (lf 8781650092566125297806) (lf 70926889558077) (lf 113263120072776)) (node (node (lf 33538661834789) (lf 8781713131959281877052) (lf 33538661834789) (lf 33538661834789)) (lf 1007691) (lf 3260709) (lf 127558315491432))) (node (node (node (lf 9740205152083657170948) (lf 1062926485121597452) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 138551351550132) (lf 108807751456828358694338600) (lf 139648178307096)) (node (node (lf 954846693886673028) (lf 1062942981554536484) (lf 954846693886673028) (lf 954846693886673028)) (lf 44535120437257) (lf 134705544077493) (lf 9297915704756752678942)) (node (node (lf 57727112241189) (lf 1044938479052324924) (lf 57727112241189) (lf 57727112241189)) (lf 1728659) (lf 9445872513900345000124) (lf 122606956118024)) (node (lf 93091568025198314593337364) (lf 9224371956932425629850) (lf 3522875) (lf 1153044112770859068))) (node (node (node (lf 10403045515) (lf 765702106136215566) (lf 10403045515) (lf 10403045515)) (lf 8523341879) (lf 15906726059) (lf 92369580261406)) (node (node (lf 3825410069) (lf 1153011673150717988) (lf 3825410069) (lf 3825410069)) (lf 13758980235) (lf 17114783927) (lf 7600923341861002149928)) (node (node (lf 15637749897) (lf 1153019369732112434) (lf 15637749897) (lf 15637749897)) (lf 729111) (lf 9408965512754617893054) (lf 1153044109683851278)) (node (lf 34638441930803) (lf 942183) (lf 3490133) (lf 6125057697579801018376)))) (node (node (node (node (lf 2483101701) (lf 7231970428395444469768) (lf 2483101701) (lf 2483101701)) (lf 31339772715033) (lf 15638241477) (lf 3252619)) (node (node (lf 1171597) (lf 93468420931604) (lf 1171597) (lf 1171597)) (lf 12953575613) (lf 139654017630414) (lf 138550545711156)) (node (node (lf 999903581552459926) (lf 846767993437749286) (lf 999903581552459926) (lf 999903581552459926)) (lf 8117504253868195217548) (lf 1153058410180968664) (lf 9371810780636921724982)) (node (node (lf 100617462112403) (lf 1062977062656868408) (lf 100617462112403) (lf 100617462112403)) (lf 729161) (lf 3293443) (lf 1153044111294464038))) (node (node (node (lf 2617319431) (lf 6936723446222775697420) (lf 2617319431) (lf 2617319431)) (lf 1414197357364789274) (lf 15638257863) (lf 3441023)) (node (node (lf 46730922074117) (lf 7231871364596804927524) (lf 46730922074117) (lf 46730922074117)) (lf 1026937276696404100) (lf 139104933028083) (lf 1687630)) (node (node (lf 1368103) (lf 1044932981494186034) (lf 1368103) (lf 1368103)) (lf 5436465229) (lf 114852675792889672121417788) (lf 138552156323916)) (node (node (lf 64324987412517) (lf 9445795923012080205892) (lf 64324987412517) (lf 64324987412517)) (lf 1810643) (lf 3457327) (lf 130856850374766))) (node (node (node (lf 10268778629) (lf 8707709956493916209164) (lf 10268778629) (lf 10268778629)) (lf 4362592311) (lf 136904835915945) (lf 7600815246673852039192)) (node (node (lf 3691192343) (lf 801730897383931940) (lf 3691192343) (lf 3691192343)) (lf 114912455598217) (lf 9298262528114529304756) (lf 7084369466302363254814)) (node (node (lf 31338833158153) (lf 1062953977073467454) (lf 31338833158153) (lf 31338833158153)) (lf 102762974726248130400632900) (lf 2089087) (lf 1062972116733624328)) (node (lf 99517816152213) (lf 6241820749) (lf 3506497) (lf 1099008066416705644))) (node (node (node (lf 7453250302387237781643) (lf 9445471634152094990350) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 140200686117047) (lf 15772246187) (lf 116558836432926)) (node (node (lf 84122707067016) (lf 9002857874867945439268) (lf 84122707067016) (lf 84122707067016)) (lf 42336231399437) (lf 70926621122665) (lf 9298086847040151207976)) (node (node (lf 15704875146) (lf 9445579740334361378866) (lf 15704875146) (lf 15704875146)) (lf 1827033) (lf 8658083961) (lf 116009886580772)) (node (lf 93694038668630720082395158) (lf 1990885) (lf 3440987) (lf 7010501413119470108680))))) (node (node (node (node (node (lf 155655) (lf 6936723444023752441864) (lf 155655) (lf 155655)) (lf 105015642742935) (lf 1876069) (lf 3490145)) (node (node (lf 112159649513604) (lf 8707709957593427836942) (lf 112159649513604) (lf 112159649513604)) (lf 139650863194270) (lf 139104127639757) (lf 98967321215016)) (node (node (lf 118757524668552) (lf 8707800041680603316260) (lf 118757524668552) (lf 118757524668552)) (lf 59928551661581) (lf 113643749955258445950943320) (lf 9298275998224501112872)) (node (node (lf 7315169293) (lf 936852081955274808) (lf 7315169293) (lf 7315169293)) (lf 2023635) (lf 8658067521) (lf 950362886474530852))) (node (node (node (lf 4630814725) (lf 8560145008904202862600) (lf 4630814725) (lf 4630814725)) (lf 31339638497305) (lf 16443547845) (lf 3187075)) (node (node (lf 1712265) (lf 6936777493816350752788) (lf 1712265) (lf 1712265)) (lf 1613893) (lf 16846315699) (lf 138550679928886)) (node (node (lf 532511) (lf 7674692302657953431590) (lf 532511) (lf 532511)) (lf 44535523139655) (lf 17114833147) (lf 113262583201856)) (node (node (lf 133052988022930) (lf 8781532987974186729532) (lf 133052988022930) (lf 133052988022930)) (lf 14564368585) (lf 3244301) (lf 122608164356156))) (node (node (node (lf 13356032135) (lf 855777397084504076) (lf 13356032135) (lf 13356032135)) (lf 499765) (lf 16577781927) (lf 92369177608216)) (node (node (lf 117108257235091) (lf 801734203166572580) (lf 117108257235091) (lf 117108257235091)) (lf 5302181895) (lf 139104933028021) (lf 2064508)) (node (node (lf 126456052383911) (lf 104465013653560) (lf 126456052383911) (lf 126456052383911)) (lf 14027448521) (lf 141304224719085) (lf 138552693194836)) (node (lf 31339638464533) (lf 2056415) (lf 3424567) (lf 122608297689144))) (node (node (node (lf 13490135177) (lf 9445669791436188024844) (lf 13490135177) (lf 13490135177)) (lf 516151) (lf 1117020816129425576) (lf 9150395792063801491480)) (node (node (lf 12282175639) (lf 846766893926121508) (lf 12282175639) (lf 12282175639)) (lf 8560262138234951729288) (lf 16712130803) (lf 112160789856286)) (node (node (lf 128104447402149) (lf 1153049059365224552) (lf 128104447402149) (lf 128104447402149)) (lf 134704470204565) (lf 14093884496544902529086) (lf 122604942196748)) (node (lf 134702859460757) (lf 16980353229) (lf 3293509) (lf 765688911593832456)))) (node (node (node (node (lf 1204357) (lf 93467615625224) (lf 1204357) (lf 1204357)) (lf 1107986125593821334) (lf 7047258149) (lf 3211625)) (node (node (lf 13892706443) (lf 738671706507608084) (lf 13892706443) (lf 13892706443)) (lf 4362592317) (lf 138554371817676) (lf 138549740404776)) (node (node (lf 10671579283) (lf 9445831934216913190948) (lf 10671579283) (lf 10671579283)) (lf 130305886871693) (lf 113643749955257345633878072) (lf 9150404814656219037748)) (node (node (lf 7449600015) (lf 1098981670956531768) (lf 7449600015) (lf 7449600015)) (lf 1826967) (lf 141304358969537) (lf 1062972118612672548))) (node (node (node (lf 10000375941) (lf 6125057699778824273932) (lf 10000375941) (lf 10000375941)) (lf 94300641436780481776877592) (lf 7449944167) (lf 3416479)) (node (node (lf 3422773267) (lf 1098959680723943444) (lf 3422773267) (lf 3422773267)) (lf 117111747322053) (lf 68727597867061) (lf 138551351017536)) (node (node (lf 3557105701) (lf 9445588740936546369574) (lf 3557105701) (lf 3557105701)) (lf 131405666967695) (lf 17114816747) (lf 138551351017536)) (node (node (lf 31339638579237) (lf 8707908141265799938108) (lf 31339638579237) (lf 31339638579237)) (lf 14564270233) (lf 3277089) (lf 116012436766800))) (node (node (node (lf 9740205152082650513412) (lf 1071950179198681100) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8389107765) (lf 13282196222757368004680) (lf 1245208)) (node (node (lf 117110136316053) (lf 882798996459388964) (lf 117110136316053) (lf 117110136316053)) (lf 1035941177416278150) (lf 139104664461525) (lf 139654889193596)) (node (node (lf 1384489) (lf 855787294702420028) (lf 1384489) (lf 1384489)) (lf 696403) (lf 139104127525053) (lf 139654889193596)) (node (lf 64325524299813) (lf 2056395) (lf 3391803) (lf 1004407183125233724))) (node (node (node (lf 10403029131) (lf 9445831921022773657612) (lf 10403029131) (lf 10403029131)) (lf 1040447) (lf 16040960235) (lf 112160387203096)) (node (node (lf 12282224791) (lf 1062939679261130788) (lf 12282224791) (lf 12282224791)) (lf 5302231115) (lf 17114783987) (lf 139648580960286)) (node (node (lf 11342749833) (lf 855781789896474674) (lf 11342749833) (lf 11342749833)) (lf 9002984002601856041108) (lf 9445881521099733975230) (lf 1062972117002059788)) (node (lf 1098981675319574676) (lf 1056849) (lf 3391829) (lf 6936615357632695353352)))) (node (node (node (node (lf 80273610948740) (lf 1044909887320424456) (lf 80273610948740) (lf 80273610948740)) (lf 31339772813337) (lf 6778560549) (lf 3285391)) (node (node (lf 113810124955787) (lf 9445471637450629873684) (lf 113810124955787) (lf 113810124955787)) (lf 70922862567481) (lf 139654017663206) (lf 116560312827956)) (node (node (lf 4228112399) (lf 1044928583179239462) (lf 4228112399) (lf 4228112399)) (lf 130305886822541) (lf 1153058410315284696) (lf 136351522422836)) (node (node (lf 1466419) (lf 1098982770468175928) (lf 1466419) (lf 1466419)) (lf 9076798002143725928598) (lf 141304291852480) (lf 1044957720237375526))) (node (node (node (lf 13221666949) (lf 8560027917512914272268) (lf 13221666949) (lf 13221666949)) (lf 1414197357364871218) (lf 6912794663) (lf 3359103)) (node (node (lf 12013756563) (lf 765703207124254756) (lf 12013756563) (lf 12013756563)) (lf 1026937276964864197) (lf 112434676557187077582389300) (lf 116561923440716)) (node (node (lf 125355601207428) (lf 97867943837746) (lf 125355601207428) (lf 125355601207428)) (lf 8781650092566125265038) (lf 70926889492541) (lf 136352864600136)) (node (node (lf 33538661834773) (lf 9445795918614033694780) (lf 33538661834773) (lf 33538661834773)) (lf 1007643) (lf 3309861) (lf 129756533440620))) (node (node (node (lf 10268778631) (lf 7231970430594467725324) (lf 10268778631) (lf 10268778631)) (lf 16913006781) (lf 13282196222757367775272) (lf 6198817661073102192664)) (node (node (lf 954862087250813074) (lf 1071950180809293860) (lf 954862087250813074) (lf 954862087250813074)) (lf 57729259970569) (lf 9298276040563618513108) (lf 9371702681051725103134)) (node (node (lf 31338833174537) (lf 1062952877561839676) (lf 31338833174537) (lf 31338833174537)) (lf 1744981) (lf 9445872513899808129212) (lf 122604673761288)) (node (lf 103915996995749) (lf 761941) (lf 3350935) (lf 1062972120357503038))) (node (node (node (lf 11476787339) (lf 738668407972724750) (lf 11476787339) (lf 11476787339)) (lf 69823216672799) (lf 16846282987) (lf 98966650126366)) (node (node (lf 31337759285257) (lf 7674692301558441803812) (lf 31337759285257) (lf 31337759285257)) (lf 15772278987) (lf 16577781943) (lf 9150485872852442087464)) (node (node (lf 1044928033423917192) (lf 7010609522600271380530) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 974871) (lf 2105473) (lf 950349691261059092)) (node (lf 31339772796967) (lf 1594336947366314084) (lf 3424599) (lf 765702105733562376)))) (node (node (node (node (lf 4630585349) (lf 7674692286165279014920) (lf 4630585349) (lf 4630585349)) (lf 66524279136297) (lf 15638241445) (lf 3375481)) (node (node (lf 1171593) (lf 846770198366617620) (lf 1171593) (lf 1171593)) (lf 141300197744829) (lf 1144045712696983758) (lf 105565330604086)) (node (node (lf 999903581552459918) (lf 1044926379994841126) (lf 999903581552459918) (lf 999903581552459918)) (lf 8707800064226900869260) (lf 2056315) (lf 116560447045686)) (node (node (lf 133602945179827) (lf 1153049056546455608) (lf 133602945179827) (lf 133602945179827)) (lf 991321) (lf 3178761) (lf 116010423500850))) (node (node (node (lf 9597689991) (lf 8560036924712169029644) (lf 9597689991) (lf 9597689991)) (lf 1548349) (lf 15638257831) (lf 3473791)) (node (node (lf 46732801155093) (lf 7674593222366639472676) (lf 46732801155093) (lf 46732801155093)) (lf 1026937276964839556) (lf 139104664576213) (lf 136353267253326)) (node (node (lf 3691323431) (lf 1062947380003700786) (lf 3691323431) (lf 3691323431)) (lf 5436465225) (lf 114852565098911132447113276) (lf 139651667968076)) (node (node (lf 64324987412501) (lf 8707908152260916215888) (lf 64324987412501) (lf 64324987412501)) (lf 1810635) (lf 3162419) (lf 134154579951732))) (node (node (node (lf 11342520453) (lf 8781496932788888633356) (lf 11342520453) (lf 11342520453)) (lf 532543) (lf 136904835899593) (lf 7822176175558769311768)) (node (node (lf 3691241495) (lf 6936777502612443775012) (lf 3691241495) (lf 3691241495)) (lf 128106595131529) (lf 9298276040562678857908) (lf 9150404802561591132190)) (node (node (lf 57728185999397) (lf 1153025969621041214) (lf 57728185999397) (lf 57728185999397)) (lf 102762089264516544363790356) (lf 70927023726655) (lf 1153044109281198088)) (node (lf 134702322573477) (lf 8389369941) (lf 3547567) (lf 1153051261945249900))) (node (node (node (lf 1155085) (lf 846770197963964430) (lf 1155085) (lf 1155085)) (lf 140200686117023) (lf 9224444023324234301610) (lf 1294366)) (node (node (lf 972861642219094152) (lf 9445579732637779984420) (lf 972861642219094152) (lf 972861642219094152)) (lf 59928820162629) (lf 70926621122617) (lf 9150539916047970631720)) (node (node (lf 15704875146) (lf 8781505960878864318514) (lf 15704875146) (lf 15704875146)) (lf 1777863) (lf 70927023808577) (lf 122606956347428)) (node (lf 93696104730989123407855654) (lf 1925351) (lf 3490139) (lf 8560027915313891016712))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8560036922513145774088) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 855784546461073558) (lf 7315726437) (lf 3514795)) (node (node (lf 1171471) (lf 9445579720543152078862) (lf 1171471) (lf 1171471)) (lf 1144019871287656606) (lf 139104127590605) (lf 100066832859176)) (node (node (lf 253979) (lf 8707908128071660404772) (lf 253979) (lf 253979)) (lf 100344237589254090412032012) (lf 113643749955258445950943288) (lf 9372062974519473537064)) (node (node (lf 7315365901) (lf 1044938474622779448) (lf 7315365901) (lf 7315365901)) (lf 1728663) (lf 8658034753) (lf 1004406082002976804))) (node (node (node (lf 10000343173) (lf 8707908112678497615880) (lf 10000343173) (lf 10000343173)) (lf 66524279119913) (lf 16443547813) (lf 3219847)) (node (node (lf 114358739894408) (lf 9002812830075578630164) (lf 114358739894408) (lf 114358739894408)) (lf 11953940561512800755716) (lf 2007157) (lf 139650191573046)) (node (node (lf 532505) (lf 8560136018197622521894) (lf 532505) (lf 532505)) (lf 61028331806735) (lf 16980599027) (lf 9150512907644345892928)) (node (node (lf 133053122240658) (lf 8560226102284798001212) (lf 133053122240658) (lf 133053122240658)) (lf 16711885013) (lf 3277077) (lf 116011228807230))) (node (node (node (lf 7305658333200028598407) (lf 936842190377320460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8389107765) (lf 15503777959) (lf 98966247473176)) (node (node (lf 117110136283283) (lf 93469494673444) (lf 117110136283283) (lf 117110136283283)) (lf 13893181639) (lf 136905641205973) (lf 2080894)) (node (node (lf 126455112851590) (lf 127554758180920) (lf 126455112851590) (lf 126455112851590)) (lf 14027432137) (lf 141304224653501) (lf 139652204838996)) (node (lf 64325255864357) (lf 1728715) (lf 3522871) (lf 127558314950712))) (node (node (node (lf 13490266249) (lf 8707908114877520871436) (lf 13490266249) (lf 13490266249)) (lf 4228309023) (lf 1049465172316979368) (lf 7084369463003828371480)) (node (node (lf 10671546515) (lf 855774093315080228) (lf 10671546515) (lf 10671546515)) (lf 8560262142083443769480) (lf 17114800375) (lf 113260301500446)) (node (node (lf 11342766217) (lf 1071986465095663724) (lf 11342766217) (lf 11342766217)) (lf 9003002018649834406084) (lf 141304358985919) (lf 1004406080392364044)) (node (lf 134702322458773) (lf 1827023) (lf 3342661) (lf 630578718380752904)))) (node (node (node (node (lf 1138823) (lf 846770197561311240) (lf 1138823) (lf 1138823)) (lf 1107989974220062870) (lf 7315693637) (lf 3260777)) (node (node (lf 10671480967) (lf 6936714443421567451156) (lf 10671480967) (lf 10671480967)) (lf 4362592313) (lf 138554371768524) (lf 139649252048936)) (node (node (lf 10671579275) (lf 93469628891174) (lf 10671579275) (lf 10671579275)) (lf 130306155323589) (lf 136905641238745) (lf 109963242962996)) (node (node (lf 166033638277134) (lf 1153024867290284088) (lf 166033638277134) (lf 166033638277134)) (lf 2023623) (lf 141304224751809) (lf 116009886597158))) (node (node (node (lf 11074117765) (lf 765702106001997836) (lf 11074117765) (lf 11074117765)) (lf 94300641436780481642561560) (lf 7047274535) (lf 3441021)) (node (node (lf 10134659219) (lf 1153002877057695764) (lf 10134659219) (lf 10134659219)) (lf 125908377215173) (lf 66528305913909) (lf 1638472)) (node (node (lf 10773348927599102173188) (lf 8707800042780114944038) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 8781650092566125297862) (lf 2072701) (lf 139650862661696)) (node (node (lf 31339638579221) (lf 8781695117560772362300) (lf 31339638579221) (lf 31339638579221)) (lf 16711884953) (lf 3178789) (lf 122609506533456))) (node (node (node (lf 79791760605869319544422404) (lf 1153014972491497484) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 139101174472885) (lf 13282196222757368004648) (lf 136349643374616)) (node (node (lf 117110136283269) (lf 936842191987933220) (lf 117110136283269) (lf 117110136283269)) (lf 1646665) (lf 139104664461493) (lf 7084306415907579953182)) (node (node (lf 31338833174565) (lf 882808892466692156) (lf 31338833174565) (lf 31338833174565)) (lf 1745107) (lf 9445872513900345131228) (lf 1004392885984198664)) (node (lf 64325524299797) (lf 1663131) (lf 3440955) (lf 1062972120223285308))) (node (node (node (lf 11476770955) (lf 6936642382528994508814) (lf 11476770955) (lf 11476770955)) (lf 8523341855) (lf 16846266603) (lf 113259898847256)) (node (node (lf 1253401) (lf 1071946878650089508) (lf 1253401) (lf 1253401)) (lf 13893214411) (lf 16577880247) (lf 98967321215016)) (node (node (lf 15637749925) (lf 1071954575231483954) (lf 15637749925) (lf 15637749925)) (lf 9003002017000365523092) (lf 9445881521099197104318) (lf 116009886400526)) (node (lf 1098981675319459988) (lf 1585337443753328720) (lf 3424597) (lf 765693309640409096)))) (node (node (node (node (lf 872488965) (lf 1062924286098341896) (lf 872488965) (lf 872488965)) (lf 66524279136309) (lf 15906709733) (lf 3482023)) (node (node (lf 927828394254614662) (lf 6936723450620822208532) (lf 927828394254614662) (lf 927828394254614662)) (lf 8657575993) (lf 131407344877774) (lf 1474612)) (node (node (lf 10551816850382935736334) (lf 1153014974236327974) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 130306960629901) (lf 1121531563521933528) (lf 138550545711156)) (node (node (lf 3691421747) (lf 1153025966801928248) (lf 3691421747) (lf 3691421747)) (lf 729173) (lf 141304157634752) (lf 1062972118746890278))) (node (node (node (lf 13221798021) (lf 9445471633052583362572) (lf 13221798021) (lf 13221798021)) (lf 11585104751533025017882) (lf 16040927463) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 747687701855387684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 954875284611965060) (lf 112434528969722038816768052) (lf 1671244)) (node (node (lf 1026919682362613892) (lf 846774597889523762) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 8781650092016033906830) (lf 68727329366077) (lf 113263388508236)) (node (node (lf 64325524299827) (lf 9445804925813288452156) (lf 64325524299827) (lf 64325524299827)) (lf 12765696388744587329562) (lf 3326245) (lf 129757338746988))) (node (node (node (lf 92919001325703) (lf 7674692288364302270476) (lf 92919001325703) (lf 92919001325703)) (lf 16912982196) (lf 13282196222757233557544) (lf 9371657641756916432920)) (node (node (lf 954862087049461892) (lf 1098971778573565988) (lf 954862087049461892) (lf 954862087049461892)) (lf 57729796874249) (lf 9298276040563618513076) (lf 6715425577628246376478)) (node (node (lf 57728185999399) (lf 1071960076816597052) (lf 57728185999399) (lf 57728185999399)) (lf 64327403610181) (lf 9335178535360133824700) (lf 1004406080123928584)) (node (lf 103915996995733) (lf 761933) (lf 3375425) (lf 1153044112905076798))) (node (node (node (lf 11476885643) (lf 6936714440123032567822) (lf 11476885643) (lf 11476885643)) (lf 8523341855) (lf 16040943787) (lf 100066161770526)) (node (node (lf 3825410057) (lf 8560136017098110894116) (lf 3825410057) (lf 3825410057)) (lf 13893197963) (lf 2039929) (lf 112161460944936)) (node (node (lf 1400970) (lf 8781496953679609561138) (lf 1400970) (lf 1400970)) (lf 12618104419557378146326) (lf 8658083965) (lf 116009886449684)) (node (lf 34638441930791) (lf 1892581) (lf 3490135) (lf 738665109437841416)))) (node (node (node (node (lf 2483134469) (lf 8560136001704948105224) (lf 2483134469) (lf 2483134469)) (lf 66524279136281) (lf 16443613413) (lf 3408249)) (node (node (lf 1712271) (lf 1062942980480794644) (lf 1712271) (lf 1712271)) (lf 17248559295) (lf 7852679219) (lf 116560447045686)) (node (node (lf 999903581552427150) (lf 1062940778772758566) (lf 999903581552427150) (lf 999903581552427150)) (lf 8707854109071898132620) (lf 8523849851) (lf 109964048269376)) (node (node (lf 100067639189650) (lf 1153055653616320568) (lf 100067639189650) (lf 100067639189650)) (lf 729113) (lf 3211529) (lf 14161363000))) (node (node (node (lf 11208302727) (lf 801734201555959820) (lf 11208302727) (lf 11208302727)) (lf 4362575925) (lf 16577847527) (lf 3506559)) (node (node (lf 10182836929063844724740) (lf 8560036937906308562980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1630279) (lf 139104664576181) (lf 1736788)) (node (node (lf 10847144912192706764806) (lf 1098976177022730290) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 5436448841) (lf 139105067245805) (lf 136353267253326)) (node (node (lf 33538930286629) (lf 9445795929609149972560) (lf 33538930286629) (lf 33538930286629)) (lf 2056413) (lf 3424565) (lf 140751649718400))) (node (node (node (lf 13490004101) (lf 9445579719443640451084) (lf 13490004101) (lf 13490004101)) (lf 4362592287) (lf 136904835899561) (lf 92369177608216)) (node (node (lf 10268893331) (lf 8781451909986754379812) (lf 10268893331) (lf 10268893331)) (lf 128107132035209) (lf 8523817079) (lf 9371765731446508404766)) (node (node (lf 57727112224777) (lf 1062963872678117456) (lf 57727112224777) (lf 57727112224777)) (lf 102762974726248130400632852) (lf 14093889002893577470062) (lf 1004392886252634124)) (node (lf 134702322573461) (lf 8389369933) (lf 3195205) (lf 1153055659991761012))) (node (node (node (lf 1207006482449645572) (lf 7231970431693979353102) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 140200551833759) (lf 1941613) (lf 136350046027806)) (node (node (lf 118757524684948) (lf 8560145024297365651492) (lf 118757524684948) (lf 118757524684948)) (lf 44535388872717) (lf 66528306077753) (lf 136350717116456)) (node (node (lf 15704875146) (lf 9445588747533616136242) (lf 15704875146) (lf 15704875146)) (lf 2023641) (lf 8658083905) (lf 950357388916310052)) (node (lf 93696104730989123407855638) (lf 1990887) (lf 3318163) (lf 8707601867903835865096))))) (node (node (node (node (node (lf 1106053) (lf 8707610875103090622472) (lf 1106053) (lf 1106053)) (lf 1107989974220161190) (lf 7852597349) (lf 3309923)) (node (node (lf 5301854223) (lf 765702106538868756) (lf 5301854223) (lf 5301854223)) (lf 139650796011678) (lf 138554371817700) (lf 1376296)) (node (node (lf 221203) (lf 9445777891021384646692) (lf 221203) (lf 221203)) (lf 130306155323595) (lf 113643749955258445950812216) (lf 9372080988917983051816)) (node (node (lf 4228177935) (lf 1062952873400696888) (lf 4228177935) (lf 4228177935)) (lf 1827015) (lf 141304359002361) (lf 1004407181514620964))) (node (node (node (lf 11074084997) (lf 9445777875628221857800) (lf 11074084997) (lf 11074084997)) (lf 66524279119897) (lf 15369543845) (lf 3375485)) (node (node (lf 3422724115) (lf 9445534687845413175316) (lf 3422724115) (lf 3422724115)) (lf 11953940565910847266820) (lf 68727329415253) (lf 1572928)) (node (node (lf 158333969612824) (lf 8707709970787567370278) (lf 158333969612824) (lf 158333969612824)) (lf 43435743043599) (lf 16980599019) (lf 116561118134336)) (node (node (lf 1482805) (lf 8707800054874742849596) (lf 1482805) (lf 1482805)) (lf 14564368537) (lf 3424537) (lf 122608298573886))) (node (node (node (lf 1122313) (lf 1044928581434408972) (lf 1122313) (lf 1122313)) (lf 1024061) (lf 1908841) (lf 100065759117336)) (node (node (lf 99516071190661) (lf 846770199440359460) (lf 99516071190661) (lf 99516071190661)) (lf 15503843527) (lf 136905641205941) (lf 138555109113976)) (node (node (lf 1035927981128999046) (lf 129753781469240) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 114912791199944) (lf 139104664527037) (lf 138555109113976)) (node (lf 64325255864341) (lf 2056403) (lf 3277113) (lf 129757338239032))) (node (node (node (lf 1006739467) (lf 9445777877827245113356) (lf 1006739467) (lf 1006739467)) (lf 8523341879) (lf 1117020816129196200) (lf 9150404799263056248856)) (node (node (lf 12282159251) (lf 936838887815708708) (lf 12282159251) (lf 12282159251)) (lf 8560262142083443753096) (lf 16712130791) (lf 136350046027806)) (node (node (lf 15637749927) (lf 1153051258388480108) (lf 15637749927) (lf 15637749927)) (lf 8117540287063797563540) (lf 141304358887615) (lf 950363984375562252)) (node (lf 846776247694688404) (lf 2089183) (lf 3457357) (lf 8559919828922833928200)))) (node (node (node (node (lf 1204359) (lf 1044928581165973512) (lf 1204359) (lf 1204359)) (lf 35737953558581) (lf 7315693605) (lf 3309929)) (node (node (lf 13892706439) (lf 7010501419716539875348) (lf 13892706439) (lf 13892706439)) (lf 8657575999) (lf 1957999) (lf 100067638165556)) (node (node (lf 86871821664394) (lf 846770199574577190) (lf 86871821664394) (lf 86871821664394)) (lf 114912724033677) (lf 9445854497302812360920) (lf 9150485879449511854132)) (node (node (lf 1581225) (lf 1044939574134423608) (lf 1581225) (lf 1581225)) (lf 1630359) (lf 141304291885304) (lf 122606956363814))) (node (node (node (lf 13221601413) (lf 738667308461096972) (lf 13221601413) (lf 13221601413)) (lf 4228358195) (lf 7449927719) (lf 3506557)) (node (node (lf 10403094675) (lf 9002857866071852417044) (lf 10403094675) (lf 10403094675)) (lf 125908377247941) (lf 68727329300565) (lf 138551887888456)) (node (node (lf 98967322140804) (lf 8707908129171172032550) (lf 98967322140804) (lf 98967322140804)) (lf 8191291231262545068174) (lf 70926889558125) (lf 112163608428616)) (node (node (lf 64325255864371) (lf 9445777904215524180028) (lf 64325255864371) (lf 64325255864371)) (lf 761883) (lf 3195173) (lf 127557510185064))) (node (node (node (lf 9740205152083657170950) (lf 1044912086343680012) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12886450356) (lf 13282128667113555558440) (lf 138548666662936)) (node (node (lf 810731505810817156) (lf 1044928583045021732) (lf 810731505810817156) (lf 810731505810817156)) (lf 57729796874309) (lf 139104664330421) (lf 92369580261406)) (node (node (lf 22542605918217) (lf 936852087995236412) (lf 22542605918217) (lf 22542605918217)) (lf 1990867) (lf 9445872513900345131196) (lf 116009886351368)) (node (lf 64324987297813) (lf 2056347) (lf 3506491) (lf 1099000917242314812))) (node (node (node (lf 13624254603) (lf 6125057700878335901710) (lf 13624254603) (lf 13624254603)) (lf 4228309023) (lf 15906726091) (lf 139648178307096)) (node (node (lf 1677893641) (lf 1098968476816965668) (lf 1677893641) (lf 1677893641)) (lf 15772262603) (lf 17114783975) (lf 100066832859176)) (node (node (lf 128104447385737) (lf 1098976173398360114) (lf 128104447385737) (lf 128104447385737)) (lf 974937) (lf 9445881518900173848766) (lf 122606956167182)) (node (lf 1499191) (lf 843877) (lf 3473749) (lf 6936642379230459625480)))) (node (node (node (node (lf 1409359877) (lf 1152996279987929096) (lf 1409359877) (lf 1409359877)) (lf 66524816023607) (lf 16443580645) (lf 3277173)) (node (node (lf 9597722761) (lf 801734202092830740) (lf 9597722761) (lf 9597722761)) (lf 11806492703664705601592) (lf 139654017663182) (lf 136351522422836)) (node (node (lf 999886538786652302) (lf 801731996895559718) (lf 999886538786652302) (lf 999886538786652302)) (lf 8707854109071898132676) (lf 1153058410315186392) (lf 139650057355316)) (node (node (lf 11289920813158069854226) (lf 1062963868517138488) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 8120901717) (lf 3162371) (lf 1099000915765919782))) (node (node (node (lf 1006706695) (lf 747674507715854348) (lf 1006706695) (lf 1006706695)) (lf 1414197357364871194) (lf 16577798375) (lf 3408255)) (node (node (lf 1220629) (lf 6936723459416915230756) (lf 1220629) (lf 1220629)) (lf 1026932878649892996) (lf 112434676543674628493180980) (lf 136353133035596)) (node (node (lf 125356406513796) (lf 855781797144281138) (lf 125356406513796) (lf 125356406513796)) (lf 1712209) (lf 114852675792889672658288700) (lf 136353133035596)) (node (node (lf 29140480991253) (lf 9445669822222513602628) (lf 29140480991253) (lf 29140480991253)) (lf 1827037) (lf 3162407) (lf 130856045068398))) (node (node (node (lf 110511187370119) (lf 8560136003903971360780) (lf 110511187370119) (lf 110511187370119)) (lf 1564735) (lf 136904835915977) (lf 6641584554839210524696)) (node (node (lf 954862087250813060) (lf 1153014974102110244) (lf 954862087250813060) (lf 954862087250813060)) (lf 128106595147913) (lf 9298276040563618382004) (lf 9150395795362336374814)) (node (node (lf 57727112241161) (lf 1153024870109413436) (lf 57727112241161) (lf 57727112241161)) (lf 64327135043605) (lf 9445872510601273245884) (lf 1044957718224109576)) (node (lf 134702859460787) (lf 1024093) (lf 3440961) (lf 1153049062921994344))) (node (node (node (lf 13624500363) (lf 8560027918612425900046) (lf 13624500363) (lf 13624500363)) (lf 106115691372703) (lf 16846250155) (lf 105563719991326)) (node (node (lf 84628054252196339615170568) (lf 8781496945983028166692) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1679437) (lf 66528440393785) (lf 113260972589096)) (node (node (lf 1917099) (lf 9002857882564526833714) (lf 1917099) (lf 1917099)) (lf 1777875) (lf 70927023841345) (lf 1004407180440879124)) (node (lf 34638307680295) (lf 1925349) (lf 3391835) (lf 6936714436824497684488)))) (node (node (node (node (lf 4630618117) (lf 8707709954294892953608) (lf 4630618117) (lf 4630618117)) (lf 35737953542185) (lf 15906676933) (lf 3424633)) (node (node (lf 1155209) (lf 1098971777499824148) (lf 1155209) (lf 1155209)) (lf 17248559293) (lf 16443662515) (lf 1490998)) (node (node (lf 8191210140077751713934) (lf 1153012772662345766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8707854107422429315212) (lf 1024123) (lf 9150485886046581620800)) (node (node (lf 133053122248883) (lf 7674728343549600366652) (lf 133053122248883) (lf 133053122248883)) (lf 8120901705) (lf 3293449) (lf 14966669368))) (node (node (node (lf 11208351879) (lf 93467884060684) (lf 11208351879) (lf 11208351879)) (lf 532541) (lf 16040911047) (lf 3539327)) (node (node (lf 10182981059645284720644) (lf 8707610890496253411364) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 5302198343) (lf 139104933028069) (lf 136353669906516)) (node (node (lf 100616656707719) (lf 1153019372551274546) (lf 100616656707719) (lf 100616656707719)) (lf 114912858317001) (lf 139105067245757) (lf 139651802185806)) (node (node (lf 33538930286613) (lf 9445795942803289505896) (lf 33538930286613) (lf 33538930286613)) (lf 1810587) (lf 3359031) (lf 140752455024768))) (node (node (node (lf 92919001325701) (lf 9445615748240659480588) (lf 92919001325701) (lf 92919001325701)) (lf 8523358271) (lf 136904835670185) (lf 7084360455804573614104)) (node (node (lf 10671562903) (lf 9002812838871671652388) (lf 10671562903) (lf 10671562903)) (lf 7969930299079227113608) (lf 8121147447) (lf 9371810767442782191646)) (node (node (lf 57728185999369) (lf 1062977066817650792) (lf 57728185999369) (lf 57728185999369)) (lf 134704738771093) (lf 14093889002893577470014) (lf 116009886384140)) (node (lf 103915996881045) (lf 14832804045) (lf 3227973) (lf 6051162634893771505672))) (node (node (node (lf 13758472331) (lf 7674692289463813898254) (lf 13758472331) (lf 13758472331)) (lf 105565935550622) (lf 8389501035) (lf 138549069316126)) (node (node (lf 972861642219094152) (lf 8781505953182282924068) (lf 972861642219094152) (lf 972861642219094152)) (lf 59928820162573) (lf 66528305946681) (lf 138549740404776)) (node (node (lf 4093943821) (lf 9445831941913494585394) (lf 4093943821) (lf 4093943821)) (lf 1777815) (lf 8658067577) (lf 116009483042852)) (node (lf 93696104730989123407757334) (lf 1990891) (lf 3375457) (lf 9445471630853560107016))))))
set_option maxRecDepth 524288 in
private def p16219 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2aea2fec3e90c0117ee2708a968bb70734563440d881a28221aec34b06b90d661a583588ba3176c2e845f78c0a17da2fac6050be9177631285dc8b5f18942d745e78c2a179a1bac62106e917e6310861e8b7b18842de45f38c5617ca2e4c6350b91174e2e986108bcb174c2f2459f8bfa167a2e3c6130b8d169630985a48b2f188c2cb43f38c0e0fca1dac5f9076917de2fd83b48be717dc1da43758be60dd22fac5f506e92b4e0bb83ff02ea00440d142ab87460f7c1554ad181be04624e3c4df138d28fe1f38a3e955b0eb45564a2f87d228ba4eec1db13b927ae0ed89ea816b0d4405a436d869a0db21b3c34d06cd0dae1a6836a865f0f94197433187ca0cc2196c3e506590cce1f28332866b0f9419a457187ce15c22b4c3e70ad115b61f3856c959f038c4e8411d87d2047208bc3e9022d04661f481188ad70f9c2b5456f87ce15ba548c52315212a2613c8a88823f0fa408f4acd948e004a08dc3e902352b2e1fe846283ff03640ff4a3f89de28fa564c39101f92b1e0e381cf11c52b1607e8101018629fa523c3e9148d2b0e03180df08a92b06044808d00252afe17082df082e10e42314abd871e0b9255dc39b0afe18a429b461d8c3a140a55cc0cb150d1b863708296947328e414b4ab78a4e14942004ab586820c5a30dc5090c3618ce31a86330abd2ace2748ab18986144a557c52104ce13842af4aad89d2145a555c4c30a212aa610d8aa789be1422552ca7f02010da61d3836894530fa413e8a2886cb0204009435b86960d6a156c36505560ab42444a6d874a29b2551c58715431394289459983d22a740f54005800a17f42cc4369899e0da254fc15f0ffd2a76018813295370e3c07d45f18c0a17c22f4c6350bd12a662618550952f09c431d4a6d869a29b2155c34d055528b61a68a2c952b0dfc1c8851295270f8c2a64a9187ce161c272856a94db13045364369869a0f841b44a8f81be0fa408b810101fa02240608a7e8c7704ec0ff45b98c7618542dc4a8d869a0da2314c507040f081c3144a819502141a062c0cd018a004a103c62b0c3908161028391040d2a2e28f84ab048a14da544c4f114f12a1e0718a85874e03f253cc3e70b1229e2525c3bf076e292a541c06308a92a06229861c94ff016402980128aef13742bb4a7d83fa08d42e085cb8c56172a139c51d04e516fe31a85be93fb27f42df4a7b948a186a275c4eb09de100253cc5230ad5272626f821513910da6065836894ef10ec2324a7580d6004a539c5250aa129c6274851294df106c0984a6d87c20da2535c3cf0aa1170e31085c28b4f18842d34a6989ce138c2004a39947218ca533c3e704f615ac1e7811894cb14ac294840094c700ac0678011010529861a683df06d1297e1a6836885570aac1b24a5d86820bb418c4a5b882a121a52cc34d06c9180e3028602943b11ac50e4a578162067252ac435082a1192529c51f048214da4b9c19512e529461d680fc949f084c0fe4a4d87d209dc525c0eb023129261d68a3c948f043404481168b8b176c2e24a458c6a18ca139c4e104e6157a520c62b0c5117b62f685370c4218b20e8c19503a128d61d68a408aef14742bb8a350abe290e314862b0c6d290606f80fc947f10d42b44305860a18a251ec0e301f928ee25c84bf080116a630285a8947318d42ea4a3781c613c41044a358aee28ce28e853694630e942894a2f821a0462516c3df05560d9a222c44508860e4a515c475092528a6278856a828f11140a34a2787f6289601e8144944700ac0414a21882a118a50fc41708c5287620a848894370ea41c94321888211d419081489433105421d816708c5285e0368174942b108c26a44b389f612ca509c43b02ce27ba508c4350925283e05881dd13bd283627483a908be1452505c07302f1282618182a88bc717f42f14a0781060c56185831507a1281633981210c89280e036817c9403105c23245eb80660d8c06a41478086051a28cc0330bd51446288837d0a3127fe1f1855093fb18d430d45978b2e00124fdc313057527e601881df026d16ee31185ba8acf159c140455787960c722a7c54f077a155a4fbc043072527d621a846493e710d423146178c26185a4f8c02d025d27be01f814493cb05040a1800d13c916de31185b693db00d421381348b57184c2d5446d88da11bc1e849eb884a127c09b800b0341279e0b089e7026627a61fb817693cf001c004814513cb0fec0bc49e388e205da4f0c035084e0ada30cc035084e0ae22efc4710911168e0368178864300340bc431b86420eec18d44798b4618642ef417b806a109c099407788f201dc0bd49df893e068a4eec425093e068c0058136891b02c40d1448b89160fdc24649db879a0c624ecc4f90a5e1d1a4ebc2d50e652756039817d88e205f2370c61f0c42175a234c6e10d9e1124373446788d20fd423349cb87ca27523b3c7670ed20e4a300c9cb023e0b9e086801285c30b9c1bd82e08bd70d8c21182ba88ab0eac08044538c5617aa1f7c45507de114a182c62b0c010bae1758304867f0f9416282ed067e0cba4eac2c50665274e25181a2893311d40be449789320fec24b49d1875a0402081c5a90c0a18f207cc10306fe03e24e7c18f139b04cc004817893970394085811e939306540fe49c787420874283406b80d601bc1e849c5806204da4e1c0b10341) (q (ReplayFast.packedGroup 6 0xe2c1bc80fc8dbf0484324425d87ce0fa412e871904ce099436f471984ba0f9c1f486d904da1c625b2c1210c952d8e1f48b558c9e048433f47d987120e2c5a0820c8fa30f9c1f4825b16a91f3e2208142816b030405a478f8f1e06243b7478987120e2c1064757807e05023a6c74d02be05643c4474d8eae056c3a64759887610023aac7590ea918fe31f87c08eb700f40a047598eb214cc3ad4791807a14c621d81448a5f14c43e787d10a5e1f3231fc7c70a661f22298c63f0a6614c43ec46f98f221e6429987948da30f941f486f9010e1b425b0c5750af21c0a5afc4910ded2d7601b804896b709a41f383e90da709ac3694b598ede062c3dc4b5787d219da12ec25f07ce0fa412c825d0db92d56134826b0dbd2d4e0b2803d169b11040a24b47807204f25a0c3e707d20a0a558c5750e55228607a8048893301cc24c482389922282338c82307d219c2411c1210c851fe6078864288f311044f74373875a145a0dfc1bf038623e20fdc1fb02b6056441141fb91fa057c3fc41f983f60dcc0fc407d803e0a9423c807c8bcb010c01f832e8b4317942d047358b1a2ac22b0c4910ac1080e1c885690ad61104101814886730ce4397833b0e690ce619c833d0e612c6e1d283e109822962552c2db083200a415c48a1875a032c53088a106d5143e20a841d0a1d2a2e1cc833b07d901c605780710025246e07582770239228627480e30a2a03fc409c02908320b6c15b4805914219f23fdc80511d222f40a987fa900b204c0a681591009204e409814f123529e623a85a2945f0cbc24a483d918624d40bf883c908b253c422817f1199287e0f689c981620692488c11308d113ee4a984fb10812126424817f11a1243604c80a1065d1c6e4a58959030a210a32ec65d02421b3a384c42102651bbe21281308adb2a2c23141f78b1207dc15044fb8306231a0fbc24d03ee2a24384818f03ee272453c824d0b12148c2b68a890d7e1bbc0958225118a04c421284fb129212b438d44fb87c20df45a0813707ee287a0fbc18f09f629e427785890a4615b454481430d7e24440fb81f1121924462c485230ada1afc5448a7909de050c27d891103e6250a488c6bf1221015602f80550025287e1f0852309d6132c5a6854c93db03945178aa493932a24548824d09f624e634b81950d412286090864c8e1705ac09744fb8b12148c2b684fb0d7f11d40bb4667820a27241328b4689f70934544858916a6063c27d8a7916760e441be8a910e16287c097813113da24e4018842506d6199c35f88a0943f1c2c50f81010cce24ca50fc09f127724ec46181831079199e50f8b1b0ccd287e10986a0927f004406a493987220df40978027006203ea27dc18f151209342c48b3b14f213bc548893f1266140427d8939143e24f25a9ca89049a162459d8a910a8e24fc49e8b5309f624ca5a9cb3b127a24cc38581c5038e230c44b8b51884227e2385cb1b0e152d3e5a78b5111be071c4444b51838a070c4524b4f92de22840e788d8969b0df452c841f09d52d2e2108130969300ac06a4b478b82172c1184a9789ba2a5a5a2c3d507d92d0e13d80e8968300c401a8366967f0fdc24a4b3d883a135259bca59166e297a59dc19f094612842b54b3994be29640588b378066033a59ac2f5002528b61d18a2c96670e8c1724ac1805600bc1b340e981ca03a2173cab70aa503a656080e5023a046c07482e69663147c29b4b2f87960c5a596c37f071e0b8a047c2c9011e0cba595c1210ce529ee55785c514f5039608580e502312aee0858aba9653113c0258b278b3e183a35fc6bf01761932592c4df09ba1a92533c37d06fe299a591c27b0ad5272606d89c896430ffc24449c984ca272258fc57f07ae18a258ec4810a712c6e13189368c5312ac3144b1980622c5e2128136962b00cc15d4b11887210dc1c94a8b882e2c4206bc0d707d92a0621081368fbb024408b47db87a62a0231fc7db0a6a1f722e2c5c50c7d29ee13389c883a309140e849c7938e18ce53d8aae8c5318a454540d78c6617fa069c0d70016034a589c4a90a0d2c4620a854e961f1484135855e961b13a42c58aa104f2145c2b5856f098e10d45324aa18b162a82585c27914ca15aa2f3ca5f14b2153406483d9883e0ada165c2cb07250bae1ec82eb0bce0d62139c0db04e62c2627083750c712c1e21182b28c6308d42e8c5d10c612c1607181009607291c3034b0181be2bd257fc06301f12bf621182b895f70ae420f831c955311245544af980c203e257bc4e50ad12bd6030810095370dec54d462389c2188a22ec45d08012bce21382ba95e30e440804aef84fa0462540ca8106b92bb601782b695d703ac278827d04112ba61e5831e95cf13c413e857095cb003c0674ae386e6141a570c2e30abb0e3428b43b18762157256fc011019d2b761fe84d2816b039c05a4aa7843a2a9a56dcab70aa12b6620e848695af0a8c1ac4ad5871e0cba2f7c11d02360e441e785708bcf179c2f74ac78b7e2722562c0af022d188e28e855e89b70ea422f862305c502d60cc80b489af136c1fc84d69577039405a4a978a42157a504c4f10ad518d603680828c5700d421381368c4b148c2b44623871a1452310c033056d187e176832e8c2b13a428a4613804a00a41b34611855e2962303c3a715890ab61a682ac8c0b11ac244460187ae) (ReplayFast.packedGroup 6 0xe8c4f047d785620db23eac5cb046d1f4e00c840f025908ce01982328fa30df457847cb806204ba32cc0870cb11f260718a828c77048c353426f81b609bc31d47c7805603423e1c41f090d187e1a0861e8dbf048c36f47c187f6121a3dfc6390bf2140a2f6c3db0bd91ee61cb8b128f6b016407c439f873e2aa23d8c01902591eb657d831880bf017c3d3c0c701f113462548a52855f1344157836c8e5f0bb41a0831c8c371cbc22486f48b730d9c50a8a5e899b0dc43d342b3883e0aca194c4cd097a10020c6c5b9031909b626e810504da148430d83290c6e18e42e585f90a0607040d782348f4f17e4571479f933e0c0c42a474387ea1252388c7430e221c523b1c4f10ad117b605d85ec8a0f137c10b850688c3105423043dd87ba1d8a3ccc4a90a6d174628f83dd0ba11e5e1a189ca8f2b262c0e488ee8e871c44256874289db083410284ed03450ed601a8af286eb0dd41da461b89ba1484136861a8f2728fc2b6478f87ee0fec2314789806204d216ec2dd08cd1e1e50f81e88ef705040a1804108891dde1fc8b20827f0dfc1be813f04151dc61fb83ff09a91dbe13c8a0889a70fdc1ff84d28ed710941474769933223ac0ae88148ecf13c42b7413f827e004a2e8c763048e17423b1c51f0ec517462e882368ecb09b454b4763848e2c723b0c27b0122046a3aec41f16291c4625484ab0e21184e290833d01ad0ab61d182ac81f7184c07d436f840e0dba3acc249095614da036c06d00251d5635684490d0d1d4e1f3834d07c2148c0354751944210545b6474d86ee0e1407e450b86fa2b22282cb4b026210942a642bb87060d3c0d1820a80a30b9416f84190575013e0658af88003013c000805086df14141b7850a8e4b038c57a470b83da079c24f81a48ccf065433341bf838e06fa199c57b06651b4612686d086230f4c1884233884608ca383c4351441080e02082028abf009c385440d81d62bba00fc01f08190cee0f28b188667148412f832989ba157a164c33306620b2459a42bf86760afc19446f981be04045238a7e868f0cd41a346d18b1a130c2a7465580c211922f6c4b10bd918ce1ca83db095215fc2f6c5ed06b9154e272858b06e514ce1d68aa08a5f2d3c45581ab1121143e0b5813288bb0eac1714459965a1152094c12909f6060442443e5875a2aca1e1c0eb04190ede26183ad15450ece4c888ff035625ea17ac2f5076623b40d88988876706ac0d488f685eb23744b681bd12e9022e04582f5065d0c461ca83ec84670d8c15c423184660ecc118428388b2117212ec3a10c662a9a0e9c02f083e27ea0cdc2830fa2063c14181d304ae0de43c48389071608240cd8b5b04ba1e7c3bd81590caa056c3a887b1144e10543ac425d8506074c12b87d106f21e24188825d16b10c4604d818f16b60c444f78a1307ea04cc3a6437984d214ba188c3e507d2001c00480948507074c188876f0f4e027414187ad07d61efa188c08503a60e1c1c483790df21b443dc878f0f3e1efc3d187a716820edc3da83c30ef605fc3b085330a2e1cd428781670876121c2458465144e0c4c18882de8a67069c50c87b1085614040ad840b089a182c2d7812d00321c1a1e1c7bf0f3e0e241c583e906f210840b0849b0266145c3d880310a0203f440243b7810a074c3dc878f0f461efc3cf83c3076e11f40c281810a66154c3b0877b02c2126c37f87b102be1c1e04f87508df3074c14187a68da30f941f38496893710ec0b0841b0266001c0a2425d87ca0f9c22081450936001c12e41d393c6074a31fc16d026514be1f383e904c609ac36e41d383a6063c50b82850a5d074e50b81d30c7d19c624887248c7f1f440bb87690f9611c40c287d2850b05d40bb800904b9074e4f181d313ce285c29741d383a601ce039817483a7285c1418b4103a60a144f1852f8ea61d943ae81810ed50a161db83c307120e2c1bc82850aa618fc07e810103b207940b7820b0a2614bc35186710ee21e643e487d702aa1b42338c67102761e5c3ca89d90f2519c61f38b610e0d18fe1db83c30aa62d8c338863f0df214bc0a984250f161d52142c42108e2273a141c3e707d20a7414141d387ce0fa40e9818f05091c663a385750e91074e0c781d28e1300441ff817883a70e2c1bc81650202074c36f8b568cab1e8c0c087b488f711ec20041d387d20f9c144828303a5151620d8132851700b4384425d87ee04ca0e9c1d3051209743e887ca84bb0a2c14887c283a709740e982891682285c3d3428f805a04ca12ec28907120e2c12b825d0412075438c812502460f9c1f4825f0ca90a365b3878683a71f04144838907161f6414785450ec61d9c146878103a6082412e47678fb20a3c3e08289070e0e241c583e906f21f0c3b38b6901fa1ddc07881230c810a3e14787c3052a1f52147c28d051e1f223b1cb67051a1d8c0c187c696cf0e1c1c4838b06f22dac3b345458a8a2d9a3ecc28916811f0614487c10fb20a443b1817f0f011f663ec82890f831f041468b410f951f6614483e707d20a2c14887c30f3e279c142c7d905091f3621d814282df106c0b7878b804e04ca3a9c78b030605fc3e6474d8e9a1d4c3c047c58b66167c02447538ea605743e24b6d87f612223c5c785030a1e2a5b5c1830fa52da61c4838b03be07545b382090a8a09743e981830f0d2d9e1f385908e33))) (q (q (ReplayFast.packedGroup 6 0x6fe0df89bd05fa21a20dfc2fb0606218a0dec5db037a06fc44681c5115d070625886c6836b06d446d898a836b06d40e541bd8bb606fc0de81c111212bc642d88f7030626c2577c0b101a108d62c08234854b006c1524a53802a2d721d8c0e3076122962788a5288b713944524215842a116a15dc35105752b8e2358a5a898b0f7c26245e7874e179a15dc3850575182e2ba860a95c3139c21d8372959703cc02648ef875a16521ecc02f03a60c4c59983d889f323c447484f911dd2b2609587f5158f23a40ab88b486cf0f7c1b34ac587d20f441c28118957b0f8c12a46df80e61b7a559c4e90b1d1b7e08d810d02e919de07584ec8c831b7c33b81250c812ac61fc8aca9553035400980e10c0d273e13d8ad08c3b15e43804537863e028418b452f8a6e290430e411f84fa28a4075811e89f714bc5a781af0372273a094c12909f5072e4c58aa90396236a554c98b0382236a2b7c58b0add2a9e06c8b09155d2a8e264836b874e0daa297cb4f0a5e06b40db88ee954309e41504a97879a04620efc03103be04ba547c2d500012a1622a83ab157922a60658a848c7f163426186d1098e14444ff818f0c7e16623f7ca8f115203d43f74a8f81e203bc4084a5f81be25da527c26709c2293c5574137801204da527c5c5131f03640ca8a4e86d7032c1b541fb83f6263a1cbc4ad09be08541cb44a78196129a518c0df050204624fbc37d0ad11e4623587430c090b2e4fb82ca82d305a43c846ef941e082a0f0c1e10ddd12be06c84ae93930f841a68b1b098229b42888a31083200cc1c484e709c6272c2008ab714bd18fe4e481a503da002c31f49ff8a4a27fc3bb4a8d87fa13cc0d1820893c309344f04a7d853207da16bc01b05ad29de13c820c88af13941d484570a2d29be3ed8802922f07bc09d8211032a29bc48b4a75868a0c72537c3e70f9e1dec1e38af689df050c3e784ef0c4929965a586ef0a9d25ce12c897294bf11b42a64a45806e0b4c0258b2707dd065e0d7819687e3029c1f849d182ce29da287c0270a1d25ee2288b27009917762ee83ee92ef01844e847c187522b823d8ca130a2117fe20683cf15cd17a627483ad155a280428943b189e2083215fca8b092217fc2f48a4507620afa253c4c9094d117e22f86d28eb30f841e84611875a1842395c0df12ee03f2394c3a908c90b1614e8956812f0bb419f82c50632025c16f46d387520b92314c32b092d173613486d2870f09ac38041e5884a079216bc40912f505c61c3837b071e0e04588817105ae11922bbc3db095215da266c0dd018229421d7c7290afe1caa1b8c1950426067c4b442358a3e12ac1248221032a137c11a83af0eb218a43138371158d08d626f823514fa13342e6461b8c361cda3a3c3f50f81134e2698ad88e8310443d847118e221d1c38984b189621d023ecc0dd0fb1294e23b86bf0ad1286e232846309d2286a4e9c099022d10de1d283e1086d2656048891a92ef037c08086f901362b123dfc4dd0f7e1d9246cc27703491f6e0ac8153116d1e56491814d11e51e4e29187928bb71f6c2ed87948397072c46c41b5836a262a46dc977035e071446d497791c606e44b448f982da29ba46fc27909e228dc4e9856a914b0dcc20b85328c1b171c30642a7802e101c1698357054e1774228488989d208221ccc0e304110cf65248acf004a0352182c399067a0f741828b44807700ec08e48498a3e091c11b473f85320a7c4ca4631879e10322eac0430289116e26f845a8b7f147c318853683f304ec2ea85bf03f110de2a885110a2610dc55b405781c2015c22a44c7898e1c3620a85108adf13942b7447b869e0f141e3847a839b106415c41c98e4615f439f41b38dfe1c320d8c1b3039221240e581b1114906ce44481b311f206ec46d41b38366073446f4889911222340da88909093072445181b9115d07260e781c9036e25da27dc4fb109206144164197893a065a51fc40b02590fc60f983f0943f0534096411f879e047a495c27b03ed229e070808d022d1cb639681c3036e25c2396c8ad0356229a05ec0a701790bce17983348e1b1ca42be87488dff16142bc872c8d6702bc08743d587a60f5435946fd8dfa15fc37f45a18afe1b0a1f8c5b70b762d1c1f88196854b102416980010b420a92038c13b125500ee1d6810101fa00ec0128070826b106c09a42318b9608c2376c351069a0352224c6ed08921c323c4c18f028103ee06f8b0281930e9c06480fa893f127c0cf4115820a036c132811483cb07943c44a15806e00540254a09874e2a324c5c98b11be25dc0de896e9317282447c81ab131528260d481b111dd24d6121893493f7090c0ca893493c309dc15049d9875a144a4e7c88b037623ba165c445059511de23b8176916322c44ce81c31215272e05780ce93230d341a784d884df137c10d826e931313c42b8497b85a60a923edc8a91156072c4454611951e042c37c445b87362c7a22bc45b08ae2992262c4c5074a18422f3c3e10bcd0e5e1cb87da92eb13c4585455d86f615724b6c4570a2d1c5e28e853883430d441a781a08e2b2ac439645fb8e2e15d438a44af843217ea043c0870de1129e1d28a6087e7129c25783f291ff0bc403c460b87ae28ca1b3c2b106cd17762ee860a91bb13c413c856e8fab1f5431b47d9870a038453a4103820604521d1ca5f06da) (ReplayFast.packedGroup 6 0xc3bc834d070a0ddc07980ff0042052c0b0816d0f1a1ebc01c842d080e13f415387a90c320b344bd402180321d3c07980030ef20d340bd87a906ae196c00ec15302be1e3424d87ae80331e74001877902d60f1c1c183b906ee00640f287bb0a1e05bc0ef83f508421ebc28a87a10aaa1ecc27e85350e060554512878c80331dd43ce80030ef2009c0b5834d07060ddc287816f02f610943d787a90f7614541ab84fd0df6055400c878c8007000c3ce401986a200f400983c9078a027c04d807880070124001878d069e00843db844116a61d3c00c8159003a0a2401b846b0802100c20a841d025a1ebc3dd85b109fa171c07a822c803b00743d0829100061e3401087b716a61d3c220834f07020e0c1bb803708d6100420a841d083e1ebc3dd85150f520b8c27e82d30e3d00de00e87c50f41008e23584948043000c3c680a70042284c4f787af0852056c04d804a8043029c0118021091e00743d080030f1a0f141c0876d066a021c3d7843b144a1d3c0ac8036810f0e041e2848f066a1db40538023004200743d0815b006f0a4404340238046008424780030f1a0f1c1c1829d0f4a15c4089876d14261ebc0ad818f02221732011c021091e000c3c683c507020e141bb802302ce284c0b4876d066a1d3c080815901ea1962011c3770f7a00dc01183830f5e145c0ad8501031e1a2201bc03700061e340b380a8806f123c1e383830ad21ef41bb87af0a2e14043a440218042029c055874f02b21c04055874f02b2029c24780030f1a0f1c01b87af0f9a2b9c367403781561d3c0ac80368157008405380a9091e00743d080030f1a0f1c1c18a250eb610ec3d7815b0e0215c4573829d05221b32054c48f00061e341e3838306ee1ef42b480a9144a10ec3d7851702b6140438240a9891e0f1c1c185690e9e056438040a780061e340b387af0296059401bc42b0095008624783c50702008401b404b881600743d08049069a029a01bc0370f5e10ac0ad840b003a1e8402480030f1a0d34248804b02ca029e3a78019147e16d42e9844d089e13f416682d505a61eec3d587a9160e0c343e2404b82b61bda01bc0030f1a10ec0b38a250e9e05645af4023803a1e84001878d0526008c01b843b02ce28943a7815909221bc201bc57307060ddc3d785170a0219c2011c48f078a0e04010c335013a0cb200ec01d004200ac1a6835101a20e141bb809f0201008600e83c9070a1dd43a680f1013e1d3c0ac802113a61902010c3c9070a0a6408c83c507020264486818f0eda1964329401d80921d7c00e80230e9e056401087af147e16cc2cf87af0e9e029c3b680f5151e02743d5402180461d3c0ac875f003a008402480030f1a284c3b6803700ce012c053c0f514a5012e2cd859d0b5e1d043dd859703ae078c3cd80a70ee9008e001878d007a059401180030f1a00840b2803d07920f141a8804b03c6009400980a9142601e2054c7bb07060ddc3d7851509fa1a22025c7750e9a1fe2023c2d30de50086025877501e2012c3a680030f1a00843a7803d0092059432b802382b614c43d7402180961dd402480030f1a0e141bb804702b203cc07f86570042059c3dd838306ee1ebc28a84fd0cc50086024837700960e1402380ff0eea03cc0ac802100061e3401187b30fa616cc2cf80a90ebe02ac5ae876c8157011c1a8838106ee00fc0348013005e1ea450987af05c60b4c33040a98046060c3d9404b869a034c1c2837706a20354012810080930d3c0d381c303561dd4246879a805300ac37640238a8e12c2001c1390006069c15d81a0800705341a681f50b66167c0018413081e104420587a90f661eec3d781d3154a1d7c3a7801d0072012c02482cd01e608cc3ba400380061d7c0fa80290f52008c2d9859f029a027c3a780390142012c16887aa800707d401487a9004616cc2d886170b4a16b42dd85b7034a053415a817f0bc61e8400187bb05b21e6c054877501e202f2054c02503c61bb2001c7a104ae04e41a48383070a02fc3ba85db04161e6c0f98197093a02a400180ab027a10bc21982a908621edc1aa85f50b9e08dc28f84b30f7a0a6c2b342a985520be418084b7096a147c27b84ff06e9176e1a7835103aa068a05fc0f106ae02fa16cc34f06a2075c0d142b583ea00a43d480230b66167c0a685db0e9d00ce1e2834d07720ad2014c5b30b3e1b643af80290b6a174c0a6834d00661b743a78aa505b21ebc57e842d0f7613f422646dd803a05342edc039114100ce36c875f003a053436e8029805200cc3a787750072176a36ec5b50ba616cc2cf83c5069a0ee436e87af085a113c16682b58f5a0ad236ec34d154a07343a782cd0072012a36cc5b50ba616cc2cf814d069a00bc36c87af154a07343a782cd003200e407a804c8db30d34017842d089e113416684fd15fa1eea0fac1f5143e006400e874f013e1d7a0fac139069a0e0c1c284030826103c20887a90f661eec0e9875f02fe1e842a3899103ae082c3cd81f30d3d06860d381ab03421e6a0d2c1a50f421e940fa8383070a04e410683c9078e0f141dc826b04b609a436c829f0ad62b1436e46d987920e1408c86d8834b1e941c18385027208341a78351034a08bc3cd47c583021eca2edc14f0032070c07987c5143d0fc61f8859a896310744c841cb87ea0fdc24941bf837e217c4db82ff1371)) (q (ReplayFast.packedGroup 6 0xf9453884b907e1100e031865487e313a455680e3075a1c945288257091a082a1dcc3e30a46093454c43b5868a2a121d8c279075a162c5868212870b106c212851487031d142be872686cb01fc1b2437d81d609dc274820d11122934085811d0b1a27844ef87b086ef0ddc1be88f5030a20ca1bec1810306215a1bbc865120a05fc4d5437582a220021b8c15112310db62be85830d95065e0cb894686af0d3c5a441d183a225c447081c512fd07460e888f1037226721aaca81162e153a041c007001a020a01cc039085a2ca200dc01b148901e61dd83bf00f10d3e008800b01050d261a68758861f0c3c340420582ea05dc006801107f60ffc0a281a304090cb6126869481ab003c00380d4861f0484328430380621ed2180c3ad14d2144a077c30101de03c440543018fda03d444c42f982ea01cc03a811685c7148413587d5161d0b661f0836c83770b6444c8949037624ca16cc2d9113e06b449e42d9838e06bc44b413782ee05d41fb8136859713a454a820c816702cc08742bb88d6284215ac00b0166281a053c72d014e224a154c009127d073e45881cf038a071c44941cf915a073c47842238176088c44542a7804e04ba149c3ad14e10a460cf870903390a0e1fa8adc84af10ec512825684ff09e41d8426f93ee1dea0e0c02b0381095e0718acf08aa119a124c4f101d60834122c5ff08f2047211bc0cb01f108be30e8688845b034c27d422781ca03ac08e8677151a27ba10fc4e50ad5084e272801d0ad500ee06f803b15a107d63418685042a1a2a081c32d065e123c04281030ac507ce0cf849f094227620edc2ed1569019603284da80ab015407c41d78596082a0e8c1ab035e242a0e0c0d315de07a20d2c39106fa028c08041a192b223240c18842832f20fc0c188c482f3087c14b416987ea2db209ec3e3063904e620d816d08c504b61f1831882330ea416f40ff8e7e24040d5897c81fb06f424681b4817f001c57240a791e206b4470403d807a200a024c00915bd011e06f88a71599007600e80a70a521a54024819f008e02fc34f82150d8102fe2c583ad0aa614a429582830d0e245c34f4047808e192a025c2990add0126023864b003a09e427880e30412064c02483a7010e15cc02583cf081a029c34a82450a4619ec388810507ae09a42df4087810e2372055c9fd04dd012629482790091007600e86a6808f1a54053801d008e0914291825101da14a41e78641081a0dc434d4047817e02ac13c858b0a46011a05fc6950a52067c05e827b0d3e084c0ca826312d502f6090867a815703b4053801d079e02ac3548691042a1a6c2068640815702ac59586310156048433980ab0d2e1a3c10e84df01da029c05e851b04f602fc25282470c0102ae05380ab024203f410a869e81fb0f3c206867a815703b41e780ab04261a842068804815702ac0538245017a0f5c07685290a460f3c1e5851b077a1a84090867d04f603f425284d50846107408c80e506fe16e405b80cf03a22b042de831f0c5a1adc240853a81fb03b405fc3cf077a0464072837f166d02f607680a70a52148c06984d7017a067c05f80fd0d4224e40e0821312dd03f62558227015225bc0ca869c817f14a40cf852309ae029c28d86970d261a3c26f821d0afe12a4300899d12de15941178992817b0f3c05e8121081a19ca05ec0a7015615fc1ce83cf0a3609142f68121081a19e2055c3cf0242103433e40a9844e02ec25688aa80430dfc0108a94814f148c36140878762237c51b80b1009b2d4c07c404784aa0a8200ec523003a1a64291828904a200741208583010e14ac1e7804701be01342b281171416255a026c087003a01340234087803a04943224047824619ca010c4170a2d007612d801d0492148c14482510042160411080a713010086291828904a2007402380870a520f3c206819f00421a82053c5651319021e023801d0492148c1448251010e15942c181230cfa08844c64087808e096c00e85230512094412481230cfa08844c04047803a0924291828904a214a40438641008e012c0cf8973024619d2023c2890c821594023827e810f14a41e7840d033e00741248523051209442c18125010e25cc5688646810f0f3c206852b0aca25e40ca864701be291c0bc8956807b00f4492404d879e2b42025c529075a01260718a37091a03f200ec523047a0a2412885290092067c351820f003901263188523024619fa023c5290a560f1c1f380e3075a2ab422b8283162217a201ec15d116d00de165820c8043083c120801d832a25a200cc46b083a150c243401786060a92001c0190e9e000c3bc838506ee008419d8775002e1e7407f80f3003a190a00bc0190e9e000c3bc802106761dd400b814b02c205b43c6879d0f5e00e421680370f520b4c565859b0b6e04f40f781f313d61e6a01bc03900061de419d8775002e0d3430c862b059a069c0ed8acb07e21e6a010c01900061de41a6838107060ddc3dd8021006e052c0b0816d0f1a1e743d78515080e13f401e83b50c32109c17289f9061a0c3c3d087b3030a1d7a01ec7af085a1d3c01c80030ef20e041bb87a905c6006c16984510c12183c2db859f027a013410981f30e1e07643cd403780061de401887bb0e9e0e041c1837702f604cc3d4879d08361ebc28a82e309fa057c02340218f3a00643a78775002e) (ReplayFast.packedGroup 6 0x11040a280070f9e04cc0c88aa1039503ce00a85f5025204d40f7816112a216d40c888dd01e60514003813307ee10940b585110ac507be00a85f502520b6c4064131887e2612079c1ef051204a40bd894d05a610141fa8429026604c401881a71136250417f80f30456183422542db82c2143c1fa8a24826b10ec20d847b02c214c43e680070086010409a819b14350b5e27884ee83cb0fac2e94015802a10320b5c54f06520d5200ac1e5031e005200bc2d30bba0b5a00ac2db002a249449381e502960bec41c85ad02d6200c03989190676140444a856701e6005c0008921059a18ac264861885f7005417d443f903a03d414a864880e7153c28883ae802b1604039801480730fac2ce401583ca16042cb818f05b6052c21f816b002a26ac441881f130e062428089b10ace006c23a85111342109432285b6802b079416d818f0b02165c21f816b0d7e07940a585bb0b4a117c20280150072159c16682d3080e14442ea836d098218622cbc099014229e41f585968b0307940c782db029617d4094816b12a204a440689410a02159c28884250676226c0798001059a0b4c4a6862b006a132415c447987d6269222fc7eb0312208217fc50112810b6e0f2816d05b616e417dc0a107d6248a16dc1e502da0bfc16d845f013a0bea22fc43f02510bfe16d80a105f70fac4d342db83ca0b6c0b681290d7e05b417d83eb013a0bfa17dc16d0b5d0b6e050809905b60b7653c845e85b7285c2cd41e5881a079423c85fd01460b6c0bd831b0b621bd216dc1290bd216e20f2c47903ca17f416d840b093204a216dc479014607942fe82db02f6143c18d85b1084a153c2c042db8b660b743c984670bca0b6c17d831b0b011266287816f0c3907960f280a308f31a1c2f182850c1110fe35f85ae83cb15942a785fd087e05ec21281e5063616c428780f90fde19aa21fc5fd025216e423c8077092e28ac24c843e8c8b0e941d486188aaf0ef42ab4643877a2ba2318c73b0afa1c8230ec4250a21185e04e845e8c13243c4a08153101917f650b840d0beb028422f45ed8082286a2f4c6bf08f301cc2d7426f91ba09ba239c44108f21f3c0a2827909e2010c2b583cb08e628ba2f2c795130510fe21f832e8bc7178c53789188bc7178c0a787db11c5178e3fb814d102116f617685e488bf0fac4a742fd8aba117a168c2d105f916ce2d985bd130a053447a45db91c6053c48c45d5934624840c4887c85fb0b5440c42fb85f6268417d82fc8b9f173c4a542d1859e0b4440e45d3934a23cc0ae881a8b9f21ec0c3890e8b9b06ac0e188a28b7b16f42d945bf8b7e171e47a87f702be238a2dfc5bf02b2056c40e45bf930a057440845bd82aa054447145a58b4a20e22dac14302820fd400381328b630bec4d385b110b10bf617e8858807b16d401e45bb935a062444045af8b4a16bc0c189b10312220a2dcc5ad124d16d62da815102ae1fda2dbca690a2d16d647a881d029e24922d9c925116e056c48c45b185fa26822d7c8f7031221d22d6c839030622da2d2c85b031220a22cec9a705ff23cc0c1885485f71e7c17f82fb10a5166e4878955031221ea2cbc9a9031221fa2cac68b02761a8a2b4c6c50af21b021d7c3af0b0a15a22c1c435087a145a190c8a50641160639b857f0e7115a62c186c685cf0f8c17343c787060f1c2b445678d4e161436045658d8a15d436145638e3215fc2bc874a8aab03cc436440d881a1afc4ab453b88ea273229ac85d030626ca294c133001205f2206c40d13c6255a206c9b5081a255c4f3892900e60624442440d936623ec4ab818308191026091867a80fb1084287406780ce0b3c17e840900f9146e12d82630d350dbe254836e87ff0fe41ff84868a130c6c18c83cd03ad0a9e1968254825f0a9c097803101f113fe57085e889fb02c45a444c5898a10da070c07f0c0e0374070836481cf2ce459b80e7111113b62768a8d028913de5a08a8c89c70c7405282f114fd136e07289de89b309dc01d44d589be085c28444d189560402110c22114720cca263c0c103322aea25bc3df141112c600484b0896b03341ef87d68967085c370850689630bc43d643b98b1a0ee2124c27d0491129e1ed84a686db0db438a40218722008222dc58b08b510de260843689570e2c3ec44a78b0213421a1c9ff0a9d025e1a18096846b096411a42ab945a078c15540938026024c2fe44a181be22a224ec0cd06cd118e1d684c90196129c55180f90a16118a247c4a514c1118e4098514806f13a41d2834d141a00da22bc38d0859075e236848680030fbc59380008217037c1f483ad0df2075c08587dc88ab13a41cc420b889a082a228c0e100a60402227c3e314b911361c9833d888a17520ebc0df075a13a43088a49067a2b0c1a880b103ad10ae2898a010a2d0916071827d078610ac12243c389e209f41e14433886a2cfc4f9442f87fa10ba1e4c3c9022d10c6051831a885f0ffc24a442d8122187a215c72506f62be403080e3148e017c06080e9027e004c100808d0089109e1d6858d0da21cd45558169098e100c3e8441380b21e9a043ca430ec9013607184f104f229dc51b8767010e013415043bb87760f2c2a84411803a1dba207c51109c61362206ca1710b9102e35f840788ee2bda1f8c27d01d2103402c83cf159e1654514404d83aa01321f2c58d075a)))) (q (q (ReplayFast.packedGroup 6 0x98c4a1411f87be0aba087c24d0d8d025e25483db0f72081c598407b89021b8a01ec4e9147a038c01e407987b6006c020862f088e17c456b82e080830dbc00d403f89be07fa01ec1d50411006e1ed8798802f0e3c19e401592ca212c0c188d280271034000c013000200544ea81c88027004c0008015002e05840c8401782c227bc1fd8421090e05845a585b513de10840998009051605ec01f8169089e278404a4001802a004c00d80010142027c03c828b032200f402080170b7e08ba00bc0150026006c00081910142027c03c828b002e2ab448d810e802f13d4501828b028e050c1ec816905ee07944a88017101901e621d84150a62119450c80430232074c18984370915000603c801b00260054000819100830f1c1f388dd04de01ec0a183bd079e0fd40eb40018036064400d8013002a000450c822f13c625444a0815f02b6203416d88c68003006c009801503de278c00080970d0e121c4a083fb144e05144068007008601040ac815f02661e0c3c28a1b11e9025e009801b012e00540f780011236000c3d1816b155a04d4087c5bf0cb9025e24d8aab14c9000603c801b002600540a187cd0eb616d422181690b7e145c1d4800080f70b5c31240798026005400d8191007b110423584930f9e008c54484730682122a00dc013002a052c0b3816500f2280c40689511282140400d82f70626005e00b894c8037004c0b38079014201ec00a8a0312a225042808165091605a43608951101a052c00a81ef0aba0bf401e8aed05e6253419c801a80f701e4050818f0026059400a846b08821254249807b061616f4486814906f6047c392864080f7004c00a848b0c0a148c20e82030776154448683bf06f6274c080864080f3063c009816502ce05840a5801500f601e44f18001068a0b8417e841f03660ebc169862480030bdc406894112aa25442808017129a0c3418488450662275c16a87310a22000419282330aa901e6009816502ce052c00a89e3101a25044a888410a0201e416683ef0c1e167c50a887a80f30054009818f00f6278c0b4848b00f2107c15b862105662adc0038a6d02921d8c0d94079802a05a4245807b002605940b381611282254428086c1007a157423782f300f2023619c884480f7004c0b2816702c200542358441092a124c190894112a2140403d8341067e0bb4422832f0aba275c406407b8026059c220801508d6124c19089511282140430281ef0d8101e63e0855d068d00f651d85108027004c04b8190806b01e453f4013812e004c1738015075e11ac17f401385ce004c05082dc80270a94087809b013a01ec01e85230296025c173801502e6108430282f707c6154419d8af90c82023404489dd1576004c01a816d052a04c2152c03d09ca043c04d809d002a01ec0a582e703de0ca430282f707d605b64d2881b133e260c07a82a4821f0054173810f02da01f435f80f2852b0b84168871d0b0a1cca0b6c0a5021f01ec01e8523012e005417380a3021e1e441f1855102da278c4a8817312820cec14a850115f21fbc334416d802a278c03d80a305ce00540878791007a148c1f18551098611ac24a843d07ea025c01e817306e6271458b86410fde002c1e1819d12820a5432f89fb0cc9043e051807b05ce00541a08605084205ca03dc01505ce10d4011807b065627540b680f280f700541738435004610d420a846b143a0f8c19f807b08c1025e00a82e7012e11ac2438ae3007a043c0c785b303de1bf204bc01505ce00f4087818f08d605dc15d809f0bc6025c38382eb1281025e00a810f013e178c23581771512148c0c7822b03de18141f183b9062615440cf8b1b012e154c0698941118e17343414097886a2954286809700450aee01e801505ce11ac0bb82bb021e03ca15dc01505ce11ac15d848b090e0d043a142bb81460054173803d021e063c23581771282178c15d870705d71a2428089508577043c05185e3014211ac0bb89411512063c11581ef0c0a0d141dc8a55033e154c41e88c7101a06ac07a8656821f063c1f3846b084201f4145853b02f604cc3028487089e001c004800b0a4624ac1f1810f012a0294183800307a100f6175803d002a0b9c23583350576125c24981cb087a026c04c848702d2113c194c5170c8a05ca175c1b3031e00f601e801505ce11ac194833513aa18a404c82eb01e50cd600a82e708d6125c24982c70c3e05a2175c42105d6121a194c01505760b9a01ec01505ce08bc2b1870708d6125c24982c702d20d04176832f121a026c227817b00790bfe0f7848685cf00544f182e685f7108429442eb95562d2a173c6170b350b4e24184ea845712e41a141ef883a1c320e4c099013a03ca09ac09f014603ce1f5884480f728ec56d4073883600e60b587cc802b103400a80f3007211041908a2a8073005407989e7026a059c0c78073007201dc2b384070aba01ea01cc09d007101ee5788335039212443624073826a063c00a80f30b460fdc1fd8073080e22941d7814905ce020a039c015026a059c0c780a108f2026407980770662168c1fd83f700f601cc252816502960db40d986ff03921304173855d0da60e043188339072a0bac40d801b803621fa0b5c43b0a62010c2f64135802a03cc09a816b01e504d609a814482d70fec0bb4135801a05d2079c953002a17d4094816101e6) (q (ReplayFast.packedGroup 6 0x1d1c094864b03b203ba049c1d5006f052406b8279006e1af429687c9076228dc13f8093031e1b042338755095203544b0828303ba289407c40d5803a03544c440d7829214b408387c901ae163c0c784670d821d5412389ae81af1f24071897714a2035c14e81fe819b1d1c20a840280e727bc08e4037831e01cc01b82490a5a074a039c0730291024e35f8477131101ce1d38037069a14b43e4872515722c140978467040e163c083809f0d821d5448389af02fe219a021c90b1382060c4354037808609dc0758889006e136c13b84d91496039a021c03703c619ec0a48037074a1a54362824b0086129430586270b92051a021c4e913b21454071872500be0a741064037874a13a41a684c902ca0a541f4827701d6222410683930332010c0b58073006e047c0668092852b208c0a440ab8d1619fc36386a301561aba10dc68d0d021a9436480ab0d610846108868f044a1a82108c21104361a5a145c6b50c261ab2134c3970d3d035e27480e309fe1bbc149408b87aa1b1404586c30d7a0e5428e80d709c21a7a045c3370672022c53f41ed84d207b2139ca73036509c648f880902b223020dec1bd044a084436d41bd8daa086c36b41b5836a295c0de426f881e145a131c11f0162045212fc5db102104e612f815302b224c409c88c084bf2024413814d02721ffa12dc4e7075225b212bc14d0ffd0956483899b02b2209a06acb53169a035407c42538d42193452786c8815702ac1cf425184c609ac352424f865e0cc41638a2a80e309c4038424d895e09c42e2862284771684360421988921c4a0b5c4e902d5078e13c81e2840f0f9c071827f09e21c9422640e7874a039a101c14b043604ec277891e83db07b437541ff81c613a41d68455041a2924507805f0c2907b62bc86e6818f031c07c8027004a047a0f5c61904660452085c0df148e131c53f80f880c3037c52380610215003e003800f012d07a614e80e883cf0fa43ab83c90ef5074e13b858f020e0a8205cc2770172074a0f2c3a913a105ae0b5820c83c7162c10941d584ee074e0c7822683930efc5354163831e0922039c16300e506ce0028786833700143854191800a166201fc21d007d06362c5840a82e70014153413f800a2af2098c00503d5047e00281ec822b00140f44109800a079a083c00504a9040e002824e81b700141284029800a00a205ec0050335025e55480ce810f004415a406181c6181a02fc2570f9900062b98000809f0f8c03b89e302ee05d450b8075063e0fdc00483490571001604381230cf6021c0278005049a0da402f83b7048a146c06f82f90d821af42c2839b158608ec1e980970d3e085c14b85d70bb217e430184d507da1d5416a80611015025e56186ac80bf001412d80df05f2093452386110366164c4ad819105022be4580805f098e075409f4087800a0934353404f809e001412680bd0c91012e06f89ec80831b7c4a1403d909a060c46b401b892206342b040058d86006c0208097000a00f4360804b0d4d006e02080970a3a15d4002823b157200f435e80b90cf61b04043801a8083010432580bd824a1a9a020c005029203ac17c8277012e15d4135829f12b500f61d68041149200f40f182930536164205cc27700cb104c074405d932a1aea025c1230cf6097c11d857709421af2002c04b00ba147c35380970aea001434f826709c22abc31b863d0c0616a40a484630d7a0d2c1ca8311066e19ec08280db022a09cc08f8327057a0ba408186b8800b1a7c308823b07ae15d45578637148228cc25287170c7a180c31c85c308a6099c270851f0c960f7423f839d0d6a035c05e86bd06962a9c15e842d0d722a2c19182c305821ab42fb83f30212041c00280b906b612bc15180650d0d02f61d2849d055603a4356829b1516144c22b86b8812f0104362405d80ba01042b183d704761b14360869f155e18dc05e8a410c9628cc08783dd0d69017634f805d0a3e01042b183d70476094c0c78097155e18dc52086c10f321af4250864a812f19bc380874901be2c9410d88a9012e1af202ec0410ac604c434f86a700ba1a1a027c1250c95012e144825280830104129804f0a66078c22d855315f22bfc4fa804a82db037458840418082052605e864a80bb086402e404184a6010413d856f09ca162c591852b079e299c28b8435029105ae1a683a50899059e09d8914828f04140a3416589920e9430a41498ec21252098c18f04a5047e1a583db0be5043e25284a9021d013e361804f0d81032e35e88a901be19ea03cc0b7019618cc35e404f80820e6c2bf83d70a3e08ec03c86bd01960e9c0278ab915fe1d54356869f060a137c35a848f0a5d01e6020839b0afe0f5c28f823b095218cc3cc80b70c5a2bfc57c85f90eaa140c26f80790d3d043e25b86bc80f30a7c026405b894a12a425a86bc80832d94020864f021e19fc13d8b430dbe04c43518aeb0492075402d80ee80830104325405d84c61cfa020c6c10a3e2d941f3823b07420f5c2bf867b168609ec36f800300821af4066805d0a7218bc30183ed066e01e4245889d01e2251a03cc0cd07be020408f82b10a11017623e84810d6a0f7c040836705620c7c1bf8a96808315fc1eb83a109521e64319862f01e2180c2f8804107da0d6419b82cf0d5a017403c414784d2212209ac091085a0e3c08e4131843a) (ReplayFast.packedGroup 6 0x5ac53a813d02e70694215416b813e0204268416180520a7c0028053098212fc1d6845107ca1e24196812b07c60a6401d814b025e28ec0bb8a690b06096c1b9816103b6058c07c81010552037404a836502cb024c00a4163813e10c20b0c1cd04661ed2029c3e3075a153428885130a4e0694534841900a501ce14f8029020e151c241848506020a6403981068263190c28241219526158a087c14b0eaa1b0207fc211159103de0c08185105d03c60d381b481db0eb428a4039869a1d1c1ff841d167a0d7c0eb8389085500be0178949035624f2017c1c5037224ca00bc0a1013e0b840bd80a1013e1dfc3c080170142239c04f82e107520264439802f150a00e4076879711da0c94336873d0242049427c86e503d21c8a076ca791189005e00b82e48073027c3b580ed0efe1e0420b803881db0284170842301da285c46240ed82c20a3a05dc2710176054c12b40bb902e053c4784083810623ec41a81851211020e29a8181010502a614e8299109a235c0bf82c4810705fc434407b920605fc430407980f61ba2014c083053e001401488f90a2205cc31580bb020e29f4076807905b202a435e40ed82e603b401b856904a502ee00280290c96063c09740838052063c0f04079831e077a03ac005042500a60148172808700142fd4029808600a403c8005020e0d3c041829f0346277c0ce84a3082215341f083570532063c0e784ed152a15a2021c029000a2b4c014807900ea010c03c829f11ae0a640d08005006e067459d80e503d9010e0cb829903420a7c00281c5038603c45078a57091a010c1fc83fd094625d42b181ed1496153203ac079032e0a6414f8029000a01d40e281c301ee283c05d40f7800a03c644f80c3806e127a03ac197053e0a6400280c300ea02dc078864b149207ca061c197094a071c44380bb8a22295c24682cb14e20fe40f24075910e283c46a402980f201d4014893b032e0a640d081f102c501ce0fb856880d301a40db81c3126501a644c81ab112d00a603484fb053200a408381f7031e027c2b484c100de04ac343406f8d7a03e432580bb04460e1c4474069853201d40148573000a298c1ab8a230056041c04180fb074e01a43a9806f07c2063c04f80730f1204043e8838f0956243429f849713b207b411783b30256024a014c00505320a7c07f81d1014e298c0148357144600ac061810701060d8429f818f00d612ac276837880eb03dc03a853f020d01d603b8299021e285c098812b01ee00140ba86df00ea041c2a4834907a20aa43a6818f0cb904c61c58389041201e41bc8b66821f0a6407b807700f2001408385490a7e285c0c78175040a002403a8131021e0f42098c6ed0efe1dcc0d6877c821f0de414640f780f2041c14f80f707c2041623b854c81ef13ec00282a902e9036628881ef0e5229c203cc00500f2063c5a5407980f200143bb8037033e122c19685470a960a7c0e880d9001613ec1548a7d0d6615a40f789d909120e0c1c4846c81b30cb4002822c80f3122c2a585470a820a7c06c85e7055a11c403c80050eee00dc0cf832d0d3e06541328299126d03665b280798916152c2a38079000a1ddc01b819f065a0a7c33d800b03a227240b5407996a20e8a02dc57b047a0882029c3bd165d0036029800d01f1003e0bf88ce801b00340074055800a00dc31f403f89ea015406c821d09be0e84076812502921a9c49586c504ce2abc53d825d138e18e434a84a50b4e170c01f81fd0326016c07b80b70261016e0ab80c880ab00dc34f86c109be1b0c123805b0cf60484082864b05c60154362405b806e1a7c36086c3042a1a5428f8247020e137c005864b043a180403c805b1686163c4c640798d86122c35a8481130d0156005867b00aa0e6c01b869f02ca1b0c1eb82470a3e01e428f824709be099408285d10d6a2be457f810f0eaa14ba0b2c0370d3e162410180c9831e1a1a02ac0370d3e1a54020866680172b0c00580370d820154308869480ab037c01d82f9146a1a7c0d3819514ae0a6449a400b806e13d40b5800b00aa1af4250869f0d2a01041338aaf032a08c431b4055801613741e9816309ea05ac1cd86ad04ce2abc1458639057e17e435c839f085a1a1c1bd8b0080170594362841301be273c1df80c90d7a24ac083800b001213d40b58037033a1a5426b8269016e06c402a812e82d708ec495856882cb2d0c3624163806e1a7a0a3c23d095a12ca075c0e304fe2acc10640e7829a249206bc95711ae06044b340d58d4e08f434a4085874e1c9401b8a8706d2038c1a683a70186021205cc177025102161fe848d0109024e459818910e1021627984f7041501ce1b4829900e500de00d8037151202141f28568810b00dc544801b0ad20df40a4405d905a20fc0ad88468083090c34a401b831e00dc54486c50082024c01b80eb04ee0df408e80850a4209ac00d805c8083024c13b80b90d0e192c13582290081024e0a4803707ca1b0433d803715121b1408280370f921d541cd852104d6137413687bf0eca129431b863d0b96180c34a83690d7a08e41a583d30622064c2f9828b066e04c40c881eb05d20f8c2428316809f11dc027407381c62a1c1d380c308a213b201bc6c3006e14b40838247000100de01b8163006e09dc075852d020e246c36f80b90126063c0e98099013613a4444820d00e6))) (q (q (ReplayFast.packedGroup 6 0x5c0a5803b0f2613bc1da804d821e1fea01dc569001900e613c85688067005c0068573003a004401986950ad201340a5879309de03fa019c23b0019005e181814b001a15cc0088133084210942a7823a801b0074008814b001a104c11b80f90182005c233805f07562a0c02b838f006a151400dc01b00661f6c3fb814d100500ce019815902a620ac0c288bf13c622ca019c03302fe061401d40338fbe05343f0401b84be03dc019801b0fc900d6050836500a100ce07b801b105e053c41b401b82fe01744754017806a0a74006801d0022052c00d8033007201640ab815d0b8e239445a8065002e03dc3b4805d93c6231200bc099002e244443940598fea20440bf818110161f945018768807300cc00d801d02be056c01c803b8ffa278c3f94039802200743fb81850fbe285c3f94033803600740a5817b0065006e0068413003a00440a5801b0ff604cc1fb8421007200ec0a98999130a061442785a3128900ee412881d030a1f9c2d1880e8073249449781851076168c489401b806a0a7400e800d01f21f44008814b00ca00ec0fd8039006e050c4f2814107ea0fec02180570036121a01cc985007223d2021c95f0302233a01dc1d9073216d201ac00d082600740a5803b02660fd420d8035133604e44f38962806b052c006801d007605ec2098133083600ce22c810e801b0034019801d0022052c097803b00b2171c0958035130a00e60ac881c806b052c097804304310036019801d0022004c07c87d1053a052c4f8800d006a03841b284fd01ba0824541814108ce043c01c40358022007400680f9029627c41ab83a7160a0504108825e806700d4019801d00ba043c021c01d01f200443e48459150a0d1428c804280bb052c0bd87cb153611740874035803a00440a588f908ce00d402c80830ea20d1434a80a50256275446b40598296119c3e4878f11f2004405c88f90022296c2a1804381e21a5201ac14b08ce0eac55888f9003a004405080f915060e3c06e82df0bd603f434a40338022052c0198035008627c448340438302258c50189be806b00740a5812f006a060402181590ed2280c4a24043904a280c4074035853a007407c802b01d2052c09787d1013223a447e8877022606f40718b0504120e9c27e4033829604bc1bb803500a50076008809f0146018c04d801d00660174021807d053a043c0a5858d0e8e2894033805900e620bc03cc155105501ce0ad8151106d019e033815b06e1019e45b815511c501660bf8059117621bc459806708e21f0c45c405982aa23940c38872808701f414e805900850176019801d00c6052c233858d0199016603e814b00a6016401c817f11fa22f40c3887680b31d6c512874707c60214258817d006a2542029c9e300b9010e0a5848b02d216345108a25007200d4419884f029a20ea01cc98501ce23d201ac17f13c6233a019c05900c6028c04f8011006a04a403b803302c60c741ef89e9057100ce008809f014600d4019812900ee026c03183390d7e0cc2019c0330b3900d600e829d0ae6026c02c80630146052c0bd850f0abe05bc074816307ea10941b58a25006a0eb42c6858b070a133430a81cb071a0b2419c803900f21b1413a808a807326ec4968155132d00d60a5850f07ea289404f801d053a0164074809b00c60044142857302961c6c01a801b83ee006c135821a806b15cc0a580eb0b9e091c055401d80c6028c04f80110296007401a803902f6143c0b184250a9e0a1411d8467037e186c4b14039810600041f58032806b278c008809f01460a8403e80f301510076051809b00b2018c04f8011093200740f78035091218142ef846f0662023201ac01100c60164051801d03de0eb404f8035019a100c1f184c50f5a12c41e283c102da29fa01ac01100c60164051801d075a0a8404d809f0296144428b85530722142c1198035163622a41ef89db007100d655683ad0a2e0e4401a83cd022e0a1a01ac51100c60eb428b850b046607bc0968319090e09bc23884cd0069007624c809b0146027c0418129000201dc0c6824f00660ce40b1831d003a0f7c021403380f606040c28830803b028c04f8163063a0f7c552401182960014014829f025e004401d809f0146018c02c809b003a0eb4029807302c600cc552841907be05c4201831d09c6139c1e080dd072501ce14f8005020e0cb42a383e503e60742029c29f029600140978011007600741d680630052144428b850b0466058c2a381068077052c05d805f04aa00ec0ad815d102d00ee54f88f0803b00440a58005025e0a7c14c806300b2026c23380e9020e0cb40958901120e244443c4011853e00a414c80730076007404f80a300c6016404d81630aae014c04a80110c0e2bf45498106812b04fc27140538722037402983df09c5007601d800505320a7c3e8801d0ad615a200ec01d0ad1014e2ab831b0ad62bf4090403b80520eb4228803b013e0d9406e8100807700a409f803a80872bf4288403b80e60a7c014803b0796155c3218a750146069407c823313b100ee0a58029053e01cc09e872f00a60eb42288299000a00ec097821f0086125c0958161063a01dc17881a1002a02540c5887082c311440a58005025e028c04e8b05028205dc0b2413d875a0fec1778a7502e60c72029c3ad053e00a40a583e300a614fc0b083fb05de) (ReplayFast.packedGroup 6 0x2c32540278132027c01c4015802a07dc11d4025804a1fec01383750fe9009e0ae8ac6802b15cc03a80011522008c00a40258ff6056c0aa815f0fe1008e00382a08043130c1394019831e0032007c48b002200144958148800f001414e80070dbe0072003c58b053a07dc0c78011004e0a7c00380a1013a04a4245874706820d140118a21001e2d942f78468800f162c14e81f7031e0044013829f0062001c0a48099013e046c08e83cf06fe0e3c1c8857108660b94010848b067200d2003c58b053a07dc0c78027053e04a424583ff0e8e2884007801d01ca092401280e90286001c01980190d1206cc0fa40318b160a740fb818f004e0a7c018812909161d1c17681351442023c00781450066007a018c29d0132007401d87608033006456c84d30ee217fc062819a804f007414e80e9004e00c401480ef0022192a01dc11d079a2b52019c067007605fc0198155116500ee41f807300f100e61bd837f008900d64a7895d03022332007c00f12a100ce462883f02fe2502007c00f108d00be1a880868013041c081818f001100b611f86a6804b02240124029831e0a12012c07f021a23fa00ac23f048e1aaa002c0050022001436280150d86159401b869f0c9609340644015800a00dc34f864b004a005434a4025800a00dc34f864b0d8a069c2708041032a099c4c782310b81005602a86c10ad200fa002c6a70d8a098400a80250d8a098400a86c1066618dc52081250c96001436184a70246032a002c6c504c200543608593024a192c19986390bf218dc229839b0afa0da435e83d3024619ec00284a50a0e0d7434f80b70215001600281c9146202d40638046804b049432586110811005634a80150d82016c36240158d8a15f409281230c9619ec1d6801501be297c03086870d3e079c1408070802b004431d800b802a1a9c005867a802b0054362867b004a0a242b988ef05121b0c06f83f10d3e096406d824100521a5411a820f032a1b044bb868703f205e2014c69f01be18445618b010d821a1c233875503ce04ec492402581be161c36080250d2a0014014869f042e0be411f8940805300941228694804b148c0d3802515ce09f406f80e5023a024421781a3146d00962c386c1073615cc34f8259028e03ec35e40158ab20a2433d8593075a1caa006c01500120a14012854f067610943c5800c804b0a7400e892b002a00dc00480e9050a00b4128871a803f004432e401d8022052200ac42105f604cc3c58031001b03e4077864a8013009414f8005005204fc004817b169604c2004c029027e004453e8299001a001414f832d001200540198a5701a602fc0588b3906fe13b200ac29f005204fc00a801f065900564f18104801300a409f8011004a29f414c800d053e0cb400285470e5e125c00a807702ea081418f8a75001201241488afd014e29b42b44015803a068400a855b061d0096002802f0186009401780b1002200144f88a7d001a0a7c1968033839e19742b4812b14da192c11186bc805f00941a88a170142027c0088029027e00144f8800d053e0cb401780d3015a272400f800501a6151c1af83630976132c55f853708ce0f041778401088a19744028225159100be04f8011000a27c453e8299001a0a7c017832c804b00a403f8081013e004400289f114fa0a64006829f065a025c012802f814e19742b4812b14da01ba012c005005201fc0408097027e27c453e829f065a068c0ce89df07fa14940e7854d01b215a2006c00d00520a64010c08101d1003614c86df000a0a640108033065a00342a3801f805e230c46a81af118900360028299004200cc196893b032e06ac0d788d5000a0a640108033065a00d4002829901ca17ac010893b032e06ac0888289105a232c468800d06a60d7c00f804b0bc2033c2d580250fe603d4093400d800a0034069403589f6151c49d819700d206b44434033865a00140f081370f9606ea010c0e5044e067200ec29f007a259a00dc957109a05fc46b401796aa00460c7800d8d0e052c008801d001a0eb4567845102021f4407c814101ba00cc2f180170036008409580350e6a1a5201ac5e302fe0d940298a5b08e21f8c0ac883e8043007400683ad08a203e4567814b0282040406e87d1006600442f18017004200d42388ad914b603b201ac7f31166054c46240218036007400683ad08a203e4567814b0282040406e87d1006600442f180170b1a08ac39a89c30d2a278c1b2883d0352231200dc01d001a0eb422880f9159e052c0a0810101ba1f4401980110bc6005c1c7848b02d21ddc2c684270d2a270c0108a95085604ac30285df0a32046417a809d0125005e01a80170056006c0c288eb117e054c3fe4035830200d440a814d100d00d60ac814f1239005e01a801702a623ac07b806d1189005e45f8185002e01b445940358ffa061400b806d0fe500ce1c28a9c8037005c0c087e902b2214200bc7df1056054c417400d801a08ec019801d082602f400b800d0ae60044009803b0a9e006c01a83b5021e013c021403581f21464026401b801a00cc00e80110ae60a8401c80f9018208dc20980170296119c3e6856d0756015c00d84390069013622c810f06ee18d4021403b801a00cc00e80110ae60a8401c80f9046e005c0a5803b0eba05a43a884590286013201dc00d003a00442b982a10072)) (q (ReplayFast.packedGroup 3 0x41238565002a09ec00b400380320024002800b000e006c012801f0ad2035c00180110012008c18980bd07c6009c25e853d062a01ac0158109005e2364059402b805600ca013c0090046001c1f1827304c6047c08a82010f8e29640138364804b00241f186d109860c4c139811f16360a4c0e0401f8036002c0038005077200240fb827b1512063c04f8793003e13bc012401b8016006c00ec1f704f6007200dc0090016001c00d800500aa15a2005c00b005a004a002c005006a07dc2c48013002209ec1218a04802700240094035801203540058012806702bc06884cf139500c60418a1701ad002e3538123024a) (ReplayFast.packedGroup 2 0xb000e063c0008003000a004c123800d006e16d42ca8914800b00a4001c0090006000401840038002000c00389e30026091c01b86a3031e1a2c3a3814302cd000e007848302ee000a000c009000215cc121818f000a00340088037002a003c1f180210d2900563688694802315a400e80058012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16219 : (runProg 6 (evenMask 217) (s16219,get4 s16219 0) p16219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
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
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h56 h72 h78 h87 h88 h92 h93 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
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
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have u23 := (R (R (R (R (R Z5111 u14 14) u56 56) u78 78) u87 87) u120 120)
  have u29 := (R (R (R (R (R Z5144 u14 14) u56 56) u78 78) u93 93) u120 120)
  have u21 := (R u29 (R u23 (R u22 Z1044 22) 23) 29)
  have good : Claims4 f s16219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6796 u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1397,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3759⟩,⟨⟨(R u72 Z286 72),Z7140,(R u72 Z286 72),(R u72 Z286 72)⟩,(R (R Z1620 u87 87) u93 93),(R u22 Z2754 22),(R (R Z5072 u14 14) u78 78)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z7467,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1961,Z3070,(R (R Z5414 u56 56) u120 120)⟩,⟨⟨(R u22 Z1113 22),(R Z7733 u92 92),(R u22 Z1113 22),(R u22 Z1113 22)⟩,(R u107 Z2232 107),Z3277,(R Z6312 u92 92)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6853,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1426,(R u113 Z2555 113),Z3861⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z7238 u92 92),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,(R (R Z1674 u80 80) u92 92),(R u113 Z2934 113),(R (R Z5135 u14 14) u78 78)⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z7532,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,Z1995,(R u45 (R u29 Z3121 29) 45),(R (R Z5764 u56 56) u120 120)⟩,⟨⟨(R Z1304 u81 81),Z7778,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u43 Z2252 43),Z3359,(R Z6414 u21 21)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6962 u21 21),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1523 29),(R u113 Z2614 113),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨Z488,Z7410,Z488,Z488⟩,(R u43 Z1801 43),Z2984,(R (R (R (R Z5187 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z7588 u21 21) u92 92),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,(R u72 Z2079 72),Z3193,(R (R Z5857 u56 56) u120 120)⟩,⟨⟨Z1320,Z7851,Z1320,Z1320⟩,(R u109 Z2319 109),Z3574,(R Z6536 u92 92)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z7023,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u23 Z1581 23),(R Z2675 u120 120),Z4982⟩,⟨⟨(R u107 Z547 107),Z7443,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1886,(R u43 Z3018 43),(R (R Z5281 u56 56) u120 120)⟩,⟨⟨(R u88 Z1016 88),(R Z7625 u21 21),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2200,(R Z3235 u47 47),(R Z6052 u21 21)⟩,⟨Z1351,(R u109 Z2361 109),Z3637,Z6717⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6805,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1409 u92 92),(R u49 Z2525 49),Z3793⟩,⟨⟨(R u72 Z328 72),Z7191,(R u72 Z328 72),(R u72 Z328 72)⟩,Z1625,(R (R Z2783 u86 86) u120 120),(R (R Z5085 u14 14) u78 78)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z7485,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1975,Z3077,(R (R Z5594 u56 56) u120 120)⟩,⟨⟨(R u23 Z1167 23),(R Z7738 u92 92),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u107 Z2236 107),Z3294,Z6332⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6892,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1433,Z2575,Z3874⟩,⟨⟨(R u1 Z420 1),(R Z7248 u92 92),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1756 u33 33),Z2958,(R (R Z5154 u14 14) u78 78)⟩,⟨⟨Z883,Z7538,Z883,Z883⟩,(R Z2017 u47 47),(R u109 Z3143 109),(R (R Z5783 u56 56) u120 120)⟩,⟨⟨Z1308,Z7784,Z1308,Z1308⟩,(R u107 Z2276 107),Z3465,(R Z6422 u21 21)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6967 u21 21),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1532,Z2648,(R (R Z4911 u14 14) u78 78)⟩,⟨⟨Z500,(R Z7415 u21 21),Z500,Z500⟩,(R u107 Z1828 107),Z2988,(R (R Z5191 u14 14) u78 78)⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z7595 u21 21) u92 92),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,Z2102,Z3203,(R (R Z5870 u56 56) u120 120)⟩,⟨Z1324,(R u109 Z2324 109),Z3589,(R Z6568 u92 92)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7033,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 (R u23 Z1586 23) 29),(R Z2680 u120 120),Z5018⟩,⟨⟨(R u107 Z556 107),(R Z7448 u92 92),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1890,(R u107 Z3035 107),(R (R Z5308 u56 56) u120 120)⟩,⟨⟨Z1025,(R Z7688 u92 92),Z1025,Z1025⟩,Z2204,Z3258,Z6072⟩,⟨(R Z1355 u92 92),(R u109 (R u107 Z2421 107) 109),Z3680,Z6727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6839 u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1415,(R u49 Z2531 49),Z3800⟩,⟨⟨(R u72 Z335 72),Z7200,(R u72 Z335 72),(R u72 Z335 72)⟩,(R u16 Z1637 16),(R u23 Z2807 23),(R (R Z5117 u14 14) u78 78)⟩,⟨⟨Z724,(R Z7493 u21 21),Z724,Z724⟩,Z1985,(R Z3100 u92 92),(R (R Z5639 u56 56) u120 120)⟩,⟨⟨(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120),(R Z7745 u92 92),(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120),(R (R u88 (R (R Z1249 u86 86) u87 87) 88) u120 120)⟩,(R u107 Z2240 107),(R (R Z3314 u112 112) u120 120),Z6368⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6940,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 (R Z1487 u21 21) 29),(R u49 Z2590 49),Z3879⟩,⟨⟨(R u65 Z440 65),Z7292,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1775,Z2965,(R (R Z5164 u14 14) u78 78)⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z7560,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,Z2046,Z3171,(R (R Z5798 u56 56) u120 120)⟩,⟨⟨Z1312,Z7791,Z1312,Z1312⟩,(R u45 Z2309 45),Z3493,(R Z6432 u21 21)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6997 u92 92),(R Z167 u8 8),(R Z167 u8 8)⟩,(R (R Z1568 u78 78) u93 93),Z2652,(R (R Z4920 u14 14) u78 78)⟩,⟨⟨(R Z507 u78 78),(R Z7419 u21 21),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1850,Z2992,Z5206⟩,⟨⟨Z993,(R Z7600 u21 21),Z993,Z993⟩,(R u109 (R u107 Z2141 107) 109),Z3207,(R Z5980 u21 21)⟩,⟨Z1330,(R u109 Z2328 109),Z3596,Z6600⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7069 u21 21),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u23 Z1590 23),(R u113 Z2714 113),(R (R Z5057 u14 14) u78 78)⟩,⟨⟨(R u16 Z577 16),(R Z7452 u92 92),(R u16 Z577 16),(R u16 Z577 16)⟩,(R u109 Z1925 109),(R u107 Z3044 107),Z5375⟩,⟨⟨(R u88 Z1034 88),(R Z7696 u92 92),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u43 Z2214 43),Z3263,Z6168⟩,⟨Z1361,(R u49 Z2496 49),Z3713,Z6779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6849,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1421,(R u113 Z2551 113),Z3854⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z7217 u21 21) u92 92),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,(R u88 Z1653 88),(R (R Z2838 u87 87) u120 120),(R (R Z5125 u14 14) u78 78)⟩,⟨⟨(R Z773 u80 80),(R Z7522 u92 92),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1991,(R Z3104 u92 92),Z5671⟩,⟨⟨Z1283,(R Z7759 u92 92),Z1283,Z1283⟩,(R u48 (R u43 Z2247 43) 48),Z3325,Z6400⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6950,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 (R Z1492 u21 21) 29),(R u113 Z2604 113),Z3883⟩,⟨⟨Z474,Z7404,Z474,Z474⟩,(R Z1781 u97 97),Z2973,(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z936,(R Z7583 u21 21),Z936,Z936⟩,(R u48 Z2051 48),Z3182,(R (R Z5833 u56 56) u120 120)⟩,⟨⟨Z1316,Z7829,Z1316,Z1316⟩,(R u109 Z2314 109),Z3540,(R Z6440 u21 21)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z7005,(R u72 Z178 72),(R u72 Z178 72)⟩,(R u29 Z1573 29),Z2663,Z4945⟩,⟨⟨(R u43 Z522 43),(R Z7434 u92 92),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1876,Z2997,Z5248⟩,⟨⟨Z1003,(R Z7608 u21 21),Z1003,Z1003⟩,Z2176,Z3211,Z6016⟩,⟨Z1341,(R u45 Z2334 45),Z3618,Z6696⟩⟩,⟨⟨⟨Z244,Z7081,Z244,Z244⟩,Z1605,(R u113 Z2726 113),(R (R Z5067 u14 14) u78 78)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z7459,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1950,Z3063,Z5401⟩,⟨⟨(R (R (R Z1091 u81 81) u86 86) u87 87),Z7704,(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,(R u107 Z2227 107),(R u48 Z3270 48),(R Z6298 u21 21)⟩,⟨Z1381,(R u113 Z2508 113),Z3737,Z6785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6797,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1403,Z2522,Z3762⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z7141,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R (R Z1622 u87 87) u93 93),Z2768,(R (R Z5075 u14 14) u78 78)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z7475,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1962,Z3073,Z5415⟩,⟨⟨(R u22 Z1114 22),(R Z7735 u92 92),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u107 Z2233 107),(R u48 Z3280 48),Z6314⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6858,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1427,(R u113 Z2556 113),Z3866⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z7239,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,Z1731,(R u113 Z2937 113),(R (R Z5136 u14 14) u78 78)⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z7533,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,Z1997,(R u109 Z3134 109),(R (R Z5770 u56 56) u120 120)⟩,⟨⟨(R (R Z1305 u81 81) u93 93),Z7779,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R u107 Z2270 107),Z3375,(R Z6416 u21 21)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6963 u21 21),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 (R u22 Z1524 22) 29),(R u113 Z2616 113),(R (R Z4905 u14 14) u78 78)⟩,⟨⟨Z489,(R Z7412 u21 21),Z489,Z489⟩,(R u43 Z1802 43),Z2985,(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z7589 u21 21) u92 92),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u72 Z2082 72),Z3195,(R (R Z5858 u56 56) u120 120)⟩,⟨Z1321,(R u109 Z2320 109),Z3575,(R Z6540 u92 92)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z7026,(R u72 Z185 72),(R u72 Z185 72)⟩,(R u29 (R u23 Z1583 23) 29),(R Z2676 u120 120),Z4988⟩,⟨⟨(R u107 Z548 107),(R Z7444 u92 92),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1887,(R u107 Z3028 107),(R (R Z5288 u56 56) u120 120)⟩,⟨⟨Z1019,(R Z7626 u21 21),Z1019,Z1019⟩,Z2201,(R Z3237 u47 47),(R Z6064 u92 92)⟩,⟨Z1352,(R u109 Z2363 109),Z3639,(R Z6718 u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6808 u21 21) u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1410 u92 92),(R u49 Z2526 49),Z3794⟩,⟨⟨(R u72 Z330 72),(R Z7192 u92 92),(R u72 Z330 72),(R u72 Z330 72)⟩,(R u16 Z1628 16),(R (R Z2784 u86 86) u120 120),(R (R Z5086 u14 14) u78 78)⟩,⟨⟨(R u109 Z657 109),Z7488,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1979,Z3078,Z5595⟩,⟨⟨(R u23 Z1168 23),(R Z7739 u92 92),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u107 Z2237 107),Z3297,Z6336⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6932,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1436,(R u49 Z2576 49),Z3875⟩,⟨⟨(R u1 Z423 1),(R Z7255 u92 92),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1768,Z2959,(R (R Z5155 u14 14) u78 78)⟩,⟨⟨(R u22 Z894 22),Z7545,(R u22 Z894 22),(R u22 Z894 22)⟩,Z2032,(R u109 Z3145 109),(R (R Z5784 u56 56) u120 120)⟩,⟨⟨Z1309,Z7787,Z1309,Z1309⟩,(R u107 Z2277 107),Z3472,(R Z6426 u21 21)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6968 u21 21),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u22 Z1537 22),(R Z2649 u56 56),(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z501,(R Z7416 u21 21),Z501,Z501⟩,(R Z1833 u97 97),Z2989,(R (R Z5192 u14 14) u78 78)⟩,⟨⟨Z989,(R Z7597 u21 21),Z989,Z989⟩,(R u45 (R u43 Z2103 43) 45),Z3204,(R (R Z5871 u56 56) u120 120)⟩,⟨Z1325,(R u109 Z2325 109),Z3591,Z6572⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7036,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u29 (R u23 Z1587 23) 29),(R u113 Z2708 113),(R (R Z5032 u56 56) u120 120)⟩,⟨⟨(R u107 Z557 107),(R Z7449 u92 92),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u45 Z1892 45),(R u107 Z3037 107),(R (R Z5309 u56 56) u120 120)⟩,⟨⟨(R u88 Z1027 88),(R Z7689 u92 92),(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z2205,Z3260,Z6088⟩,⟨(R Z1356 u92 92),(R u48 (R u16 Z2455 16) 48),Z3708,Z6739⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6843 u92 92),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1416,(R u49 Z2532 49),Z3823⟩,⟨⟨Z341,Z7201,Z341,Z341⟩,Z1638,(R (R Z2835 u87 87) u120 120),(R (R Z5121 u14 14) u78 78)⟩,⟨⟨(R u16 Z732 16),(R Z7496 u21 21),(R u16 Z732 16),(R u16 Z732 16)⟩,Z1988,(R Z3101 u92 92),(R (R Z5647 u56 56) u120 120)⟩,⟨⟨Z1254,(R Z7746 u92 92),Z1254,Z1254⟩,(R u107 Z2241 107),(R (R Z3315 u112 112) u120 120),Z6384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6941,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 (R Z1488 u21 21) 29),(R u49 Z2591 49),Z3880⟩,⟨⟨(R u65 Z449 65),(R Z7398 u21 21),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1778 u97 97),Z2968,(R (R Z5166 u14 14) u78 78)⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (R Z7578 u21 21) u92 92),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,Z2047,Z3173,(R (R Z5811 u56 56) u120 120)⟩,⟨⟨Z1313,Z7793,Z1313,Z1313⟩,(R u45 Z2311 45),Z3495,(R Z6434 u21 21)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z7002,(R u72 Z172 72),(R u72 Z172 72)⟩,(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z2653 u56 56),Z4921⟩,⟨⟨(R Z508 u78 78),(R Z7420 u21 21),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1853,Z2993,Z5207⟩,⟨⟨Z997,(R Z7601 u21 21),Z997,Z997⟩,Z2155,Z3208,(R Z5992 u92 92)⟩,⟨Z1338,(R u48 (R u45 Z2330 45) 48),Z3613,Z6616⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7072 u92 92),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1591,(R u113 Z2718 113),(R (R Z5060 u14 14) u78 78)⟩,⟨⟨Z579,Z7455,Z579,Z579⟩,(R u109 Z1930 109),(R u107 Z3045 107),Z5387⟩,⟨⟨(R Z1039 u92 92),Z7697,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u43 Z2224 43),Z3264,Z6174⟩,⟨Z1362,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3719,(R Z6780 u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6850,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1422,(R u113 Z2552 113),Z3858⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z7218 u21 21),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,Z1655,(R Z2839 u87 87),(R (R Z5128 u14 14) u78 78)⟩,⟨⟨(R Z774 u80 80),(R Z7526 u92 92),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1992,Z3105,(R (R Z5694 u56 56) u120 120)⟩,⟨⟨Z1284,(R Z7762 u92 92),Z1284,Z1284⟩,(R u48 (R u43 Z2248 43) 48),Z3351,(R Z6406 u21 21)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6954,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1519,(R u113 Z2605 113),Z3884⟩,⟨⟨Z475,Z7405,Z475,Z475⟩,(R Z1782 u97 97),Z2978,(R (R Z5175 u14 14) u78 78)⟩,⟨⟨(R u23 Z941 23),(R Z7584 u21 21),(R u23 Z941 23),(R u23 Z941 23)⟩,(R u48 Z2054 48),Z3183,(R (R Z5834 u56 56) u120 120)⟩,⟨⟨Z1317,Z7833,Z1317,Z1317⟩,(R u109 Z2315 109),Z3553,(R Z6442 u21 21)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z7006,(R u72 Z179 72),(R u72 Z179 72)⟩,(R u29 (R u23 Z1574 23) 29),Z2668,Z4946⟩,⟨⟨(R u43 Z531 43),Z7435,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1879,Z2998,Z5255⟩,⟨⟨Z1004,(R Z7611 u21 21),Z1004,Z1004⟩,Z2177,Z3220,Z6028⟩,⟨Z1342,(R u45 Z2335 45),Z3620,Z6700⟩⟩,⟨⟨⟨Z247,(R Z7098 u21 21),Z247,Z247⟩,Z1608,Z2731,(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R Z613 u80 80),Z7460,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1955,Z3065,Z5405⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),Z7709,(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,(R u107 Z2228 107),Z3271,(R Z6300 u21 21)⟩,⟨Z1382,(R u113 Z2511 113),Z3739,Z6788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6801,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R Z1407 u92 92),(R u49 Z2523 49),Z3763⟩,⟨⟨Z300,Z7144,Z300,Z300⟩,(R Z1623 u87 87),Z2777,(R (R Z5076 u14 14) u78 78)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7479,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1965,Z3074,Z5416⟩,⟨⟨(R u22 Z1115 22),(R Z7736 u92 92),(R u22 Z1115 22),(R u22 Z1115 22)⟩,(R u107 Z2234 107),(R u48 Z3283 48),Z6316⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6874,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1428,(R u113 Z2557 113),Z3868⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z7246,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,(R Z1754 u33 33),Z2946,(R (R Z5137 u14 14) u78 78)⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z7534,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,Z2006,(R u109 Z3137 109),Z5771⟩,⟨⟨(R (R Z1306 u81 81) u93 93),Z7782,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u107 Z2271 107),Z3417,(R Z6418 u21 21)⟩⟩,⟨⟨⟨Z139,(R Z6965 u21 21),Z139,Z139⟩,(R u29 Z1526 29),(R u113 Z2617 113),(R (R Z4908 u14 14) u78 78)⟩,⟨⟨Z495,(R (R Z7413 u21 21) u92 92),Z495,Z495⟩,(R u107 Z1815 107),Z2986,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z7592 u21 21) u92 92),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R u72 Z2088 72),Z3199,(R (R Z5859 u56 56) u120 120)⟩,⟨Z1322,(R u109 Z2322 109),Z3579,(R Z6552 u92 92)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z7027,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u29 Z1584 29),(R Z2677 u120 120),Z4992⟩,⟨⟨(R u107 Z551 107),(R Z7445 u92 92),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1888,(R u107 Z3031 107),(R (R Z5294 u56 56) u120 120)⟩,⟨⟨(R u88 Z1021 88),(R Z7627 u21 21),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z2202,Z3241,Z6068⟩,⟨Z1353,(R u109 (R u107 Z2419 107) 109),Z3641,(R Z6721 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6809 u21 21),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1411 u92 92),(R u49 Z2528 49),Z3797⟩,⟨⟨(R u72 Z331 72),Z7193,(R u72 Z331 72),(R u72 Z331 72)⟩,(R u16 Z1631 16),(R (R Z2786 u86 86) u120 120),(R (R Z5087 u14 14) u78 78)⟩,⟨⟨(R u109 Z659 109),(R (R Z7491 u21 21) u92 92),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1981,Z3092,(R (R Z5621 u56 56) u120 120)⟩,⟨⟨(R (R u23 (R Z1172 u21 21) 23) u24 24),(R Z7740 u92 92),(R (R u23 (R Z1172 u21 21) 23) u24 24),(R (R u23 (R Z1172 u21 21) 23) u24 24)⟩,(R u107 Z2238 107),Z3303,(R Z6350 u21 21)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6933 u21 21),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1439,(R u49 Z2579 49),Z3876⟩,⟨⟨(R u65 Z434 65),(R Z7256 u92 92),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1771,Z2962,(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R Z907 u17 17),Z7553,(R Z907 u17 17),(R Z907 u17 17)⟩,Z2043,Z3158,(R (R Z5785 u56 56) u120 120)⟩,⟨⟨Z1310,Z7788,Z1310,Z1310⟩,(R u107 Z2278 107),Z3488,(R Z6428 u21 21)⟩⟩,⟨⟨⟨Z165,(R Z6970 u21 21),Z165,Z165⟩,Z1558,(R Z2650 u56 56),(R (R Z4918 u14 14) u78 78)⟩,⟨⟨Z505,(R Z7417 u21 21),Z505,Z505⟩,Z1837,Z2990,Z5198⟩,⟨⟨Z991,(R Z7598 u21 21),Z991,Z991⟩,(R u109 (R u107 Z2129 107) 109),Z3205,Z5972⟩,⟨Z1326,(R u109 Z2326 109),Z3593,Z6588⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7044,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1588 29),(R u113 Z2712 113),(R (R Z5038 u56 56) u120 120)⟩,⟨⟨Z565,(R Z7450 u92 92),Z565,Z565⟩,(R u109 Z1918 109),(R u107 Z3041 107),(R (R Z5348 u56 56) u120 120)⟩,⟨⟨(R u88 Z1028 88),(R Z7694 u92 92),(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z2206,Z3261,(R Z6118 u21 21)⟩,⟨(R Z1359 u92 92),(R u48 (R Z2456 u47 47) 48),Z3710,(R Z6751 u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6844 u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1417,(R u113 Z2549 113),Z3830⟩,⟨⟨(R Z352 u87 87),Z7206,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u16 Z1644 16),(R (R Z2836 u87 87) u120 120),(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R Z750 u47 47),(R Z7500 u21 21),(R Z750 u47 47),(R Z750 u47 47)⟩,Z1989,(R Z3102 u92 92),(R (R Z5648 u56 56) u120 120)⟩,⟨⟨(R u29 Z1255 29),(R Z7747 u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u48 (R u43 Z2243 43) 48),(R (R Z3316 u112 112) u120 120),Z6388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6945,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1489 29),(R u113 Z2602 113),Z3881⟩,⟨⟨Z455,(R Z7401 u92 92),Z455,Z455⟩,(R Z1779 u97 97),Z2970,(R (R (R (R Z5168 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R Z933 u81 81),(R Z7579 u21 21),(R Z933 u81 81),(R Z933 u81 81)⟩,Z2048,Z3176,(R (R Z5819 u56 56) u120 120)⟩,⟨⟨Z1314,Z7795,Z1314,Z1314⟩,(R (R u45 Z2312 45) u47 47),Z3496,(R Z6436 u21 21)⟩⟩,⟨⟨⟨Z175,Z7003,Z175,Z175⟩,(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z2654 u56 56),Z4936⟩,⟨⟨(R Z510 u78 78),(R Z7421 u21 21),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1856,Z2994,Z5235⟩,⟨⟨Z998,(R Z7602 u21 21),Z998,Z998⟩,Z2169,Z3209,Z5996⟩,⟨Z1339,(R u48 (R u45 Z2331 45) 48),Z3614,Z6628⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7073,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1592 23),(R u113 Z2720 113),(R (R Z5061 u14 14) u78 78)⟩,⟨⟨(R u16 Z582 16),Z7456,(R u16 Z582 16),(R u16 Z582 16)⟩,(R u109 Z1931 109),Z3052,(R (R Z5393 u56 56) u120 120)⟩,⟨⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),Z7702,(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93)⟩,(R (R u43 Z2225 43) u47 47),(R u48 Z3267 48),(R Z6182 u21 21)⟩,⟨Z1365,(R u113 Z2506 113),Z3722,(R Z6783 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6851,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1423,(R u113 Z2553 113),Z3859⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z7223 u21 21),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,(R u88 Z1660 88),(R u49 Z2902 49),(R (R Z5132 u14 14) u78 78)⟩,⟨⟨(R Z775 u80 80),(R Z7527 u92 92),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1993,(R u45 Z3108 45),(R (R Z5757 u56 56) u120 120)⟩,⟨⟨(R (R Z1301 u81 81) u93 93),(R Z7768 u92 92),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u48 (R u43 Z2249 43) 48),Z3352,(R (R Z6410 u21 21) u92 92)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6960 u21 21),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1520 29),(R u113 Z2612 113),Z3885⟩,⟨⟨(R Z480 u14 14),Z7406,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1784,Z2979,(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R Z960 u17 17),(R Z7586 u21 21),(R Z960 u17 17),(R Z960 u17 17)⟩,(R u48 Z2060 48),Z3189,(R (R Z5847 u56 56) u120 120)⟩,⟨⟨Z1318,Z7839,Z1318,Z1318⟩,(R u109 Z2316 109),Z3566,(R Z6446 u21 21)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z7008,(R u72 Z180 72),(R u72 Z180 72)⟩,(R u29 Z1575 29),Z2669,(R (R Z4948 u56 56) u120 120)⟩,⟨⟨(R u107 Z542 107),Z7441,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1882,(R u43 Z3005 43),Z5257⟩,⟨⟨Z1005,(R Z7619 u21 21),Z1005,Z1005⟩,Z2178,(R Z3232 u47 47),Z6044⟩,⟨Z1343,(R u45 Z2337 45),Z3633,Z6712⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z7138,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,Z1617,Z2734,(R (R Z5070 u14 14) u78 78)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z7463,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1956,Z3067,(R (R Z5412 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z7711,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,(R u107 Z2229 107),(R u48 Z3274 48),Z6306⟩,⟨Z1383,(R u113 Z2512 113),Z3756,Z6789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6802,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1408 u92 92),(R u49 Z2524 49),Z3773⟩,⟨⟨(R u23 Z320 23),(R Z7189 u21 21),(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R Z1624 u87 87) u93 93),(R (R Z2782 u86 86) u120 120),(R (R (R (R Z5084 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z7482,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1972,Z3075,Z5417⟩,⟨⟨(R u23 Z1165 23),(R Z7737 u92 92),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u107 Z2235 107),Z3291,Z6320⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6877,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1429,(R u113 Z2558 113),Z3873⟩,⟨⟨(R u1 Z414 1),Z7247,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1755 u33 33),Z2952,(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z7535,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,Z2009,(R u109 Z3139 109),(R (R Z5775 u56 56) u120 120)⟩,⟨⟨Z1307,Z7783,Z1307,Z1307⟩,(R u107 Z2272 107),Z3434,(R Z6420 u21 21)⟩⟩,⟨⟨⟨Z141,(R Z6966 u21 21),Z141,Z141⟩,(R u29 (R u22 Z1528 22) 29),Z2628,(R (R Z4909 u14 14) u78 78)⟩,⟨⟨Z499,(R Z7414 u21 21),Z499,Z499⟩,(R u107 Z1827 107),Z2987,(R (R Z5190 u14 14) u78 78)⟩,⟨⟨(R Z986 u81 81),(R (R Z7593 u21 21) u92 92),(R Z986 u81 81),(R Z986 u81 81)⟩,(R (R Z2096 u112 112) u120 120),Z3202,(R (R Z5869 u56 56) u120 120)⟩,⟨Z1323,(R u109 Z2323 109),Z3585,(R Z6556 u92 92)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7030,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1585 29),(R Z2679 u120 120),Z4999⟩,⟨⟨(R u107 Z554 107),(R Z7447 u92 92),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1889,(R u107 Z3033 107),(R (R Z5307 u56 56) u120 120)⟩,⟨⟨(R u88 Z1022 88),(R Z7629 u21 21),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z2203,Z3246,Z6070⟩,⟨(R Z1354 u92 92),(R u109 (R u107 Z2420 107) 109),Z3675,Z6726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6813 u21 21),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1414,(R u49 Z2529 49),Z3799⟩,⟨⟨(R u72 Z333 72),Z7194,(R u72 Z333 72),(R u72 Z333 72)⟩,(R u16 Z1635 16),Z2787,(R (R Z5115 u14 14) u78 78)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z7492 u21 21),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z1982,Z3099,Z5622⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),(R Z7743 u92 92),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,(R u107 Z2239 107),(R (R Z3311 u112 112) u120 120),(R Z6352 u21 21)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6936 u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1467 29),(R u49 Z2588 49),Z3878⟩,⟨⟨(R u65 Z437 65),Z7263,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1774,Z2963,(R (R Z5163 u14 14) u78 78)⟩,⟨⟨(R (R Z930 u81 81) u86 86),Z7557,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,Z2044,Z3169,(R (R Z5792 u56 56) u120 120)⟩,⟨⟨Z1311,Z7790,Z1311,Z1311⟩,(R u45 Z2301 45),Z3489,(R Z6430 u21 21)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z6996 u92 92),(R Z166 u8 8),(R Z166 u8 8)⟩,(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z2651 u56 56),(R (R Z4919 u14 14) u78 78)⟩,⟨⟨(R Z506 u78 78),(R Z7418 u21 21),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1849,Z2991,(R (R Z5204 u56 56) u120 120)⟩,⟨⟨Z992,(R Z7599 u21 21),Z992,Z992⟩,(R u109 (R u107 Z2140 107) 109),Z3206,(R Z5978 u21 21)⟩,⟨Z1327,(R u109 Z2327 109),Z3595,Z6596⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7068,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u23 Z1589 23),(R u113 Z2713 113),(R (R Z5053 u56 56) u120 120)⟩,⟨⟨(R u16 Z576 16),(R Z7451 u92 92),(R u16 Z576 16),(R u16 Z576 16)⟩,(R u109 Z1924 109),(R u107 Z3042 107),(R (R Z5359 u56 56) u120 120)⟩,⟨⟨Z1031,(R Z7695 u92 92),Z1031,Z1031⟩,(R u43 Z2213 43),Z3262,(R Z6120 u21 21)⟩,⟨Z1360,(R u49 Z2490 49),Z3712,Z6755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6847 u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1420,(R u113 Z2550 113),Z3847⟩,⟨⟨(R u72 Z380 72),(R Z7216 u21 21),(R u72 Z380 72),(R u72 Z380 72)⟩,(R Z1647 u24 24),(R (R Z2837 u87 87) u120 120),(R (R Z5124 u14 14) u78 78)⟩,⟨⟨(R Z772 u80 80),(R Z7512 u92 92),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1990,(R Z3103 u92 92),(R (R Z5649 u56 56) u120 120)⟩,⟨⟨(R Z1278 u17 17),(R Z7755 u92 92),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u43 Z2245 43),Z3317,Z6396⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6949 u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u29 (R Z1490 u21 21) 29),(R u113 Z2603 113),Z3882⟩,⟨⟨Z459,Z7402,Z459,Z459⟩,(R Z1780 u97 97),Z2971,(R (R Z5169 u14 14) u78 78)⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R Z7580 u21 21),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,Z2049,Z3181,(R (R Z5832 u56 56) u120 120)⟩,⟨⟨Z1315,Z7822,Z1315,Z1315⟩,(R u109 Z2313 109),Z3498,(R Z6438 u21 21)⟩⟩,⟨⟨⟨Z176,Z7004,Z176,Z176⟩,Z1572,Z2662,Z4939⟩,⟨⟨(R Z511 u78 78),(R Z7422 u21 21),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1873,Z2995,Z5244⟩,⟨⟨Z999,(R Z7604 u21 21),Z999,Z999⟩,Z2175,Z3210,Z6012⟩,⟨Z1340,(R u48 (R u45 Z2332 45) 48),Z3616,Z6688⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7077,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1604,(R u113 Z2725 113),(R (R Z5063 u14 14) u78 78)⟩,⟨⟨Z589,Z7458,Z589,Z589⟩,Z1943,Z3056,(R (R Z5399 u56 56) u120 120)⟩,⟨⟨(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),Z7703,(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93)⟩,(R u107 Z2226 107),Z3268,Z6204⟩,⟨Z1371,(R u113 Z2507 113),Z3735,Z6784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6852,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1424,(R u113 Z2554 113),Z3860⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z7225 u21 21),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,(R u88 Z1666 88),(R u113 Z2928 113),(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨Z776,(R Z7530 u92 92),Z776,Z776⟩,Z1994,(R u45 (R u29 Z3115 29) 45),Z5758⟩,⟨⟨(R (R Z1302 u81 81) u93 93),Z7776,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u43 Z2250 43),Z3357,(R (R Z6412 u21 21) u92 92)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6961 u21 21) u92 92),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 (R u22 Z1521 22) 29),(R u113 Z2613 113),Z3886⟩,⟨⟨(R Z485 u14 14),Z7407,(R Z485 u14 14),(R Z485 u14 14)⟩,(R u43 Z1789 43),Z2983,(R (R Z5180 u14 14) u78 78)⟩,⟨⟨Z970,(R Z7587 u21 21),Z970,Z970⟩,Z2076,Z3191,(R (R Z5849 u56 56) u120 120)⟩,⟨⟨Z1319,Z7845,Z1319,Z1319⟩,(R u109 Z2317 109),Z3572,(R Z6448 u21 21)⟩⟩,⟨⟨⟨Z181,Z7021,Z181,Z181⟩,(R u29 Z1576 29),Z2674,Z4981⟩,⟨⟨(R u107 Z545 107),Z7442,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1885,(R u43 Z3009 43),Z5276⟩,⟨⟨Z1009,(R Z7623 u21 21),Z1009,Z1009⟩,Z2197,(R Z3234 u47 47),(R Z6050 u21 21)⟩,⟨Z1350,(R u109 Z2360 109),Z3635,Z6716⟩⟩,⟨⟨⟨(R u72 Z277 72),Z7139,(R u72 Z277 72),(R u72 Z277 72)⟩,(R (R Z1619 u87 87) u93 93),(R u22 Z2743 22),(R (R Z5071 u14 14) u78 78)⟩,⟨⟨(R Z615 u92 92),Z7465,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1959,Z3068,(R (R Z5413 u56 56) u120 120)⟩,⟨⟨(R u22 Z1112 22),Z7732,(R u22 Z1112 22),(R u22 Z1112 22)⟩,(R u107 Z2230 107),(R u48 Z3276 48),(R Z6310 u92 92)⟩,⟨Z1385,(R u113 Z2515 113),Z3758,Z6792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16219 ok16219)
