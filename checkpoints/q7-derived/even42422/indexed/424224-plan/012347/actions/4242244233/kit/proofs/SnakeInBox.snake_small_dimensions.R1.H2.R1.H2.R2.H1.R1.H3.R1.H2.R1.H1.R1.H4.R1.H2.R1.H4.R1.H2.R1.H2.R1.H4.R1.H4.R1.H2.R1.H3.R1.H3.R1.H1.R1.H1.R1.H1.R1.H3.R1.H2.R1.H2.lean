import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31594 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 66975467) (lf 5639) (lf 5639)) (node (lf 10767909) (lf 6767375974161424) (lf 10767909) (lf 10767909)) (node (lf 33337) (lf 7473268886903872) (lf 33337) (lf 33337)) (node (lf 25475665) (lf 12251141530638) (lf 25475665) (lf 25475665))) (node (node (lf 40704651) (lf 208137) (lf 40704651) (lf 40704651)) (node (lf 12340751) (lf 17341499861020) (lf 12340751) (lf 12340751)) (node (lf 8177644761352328) (lf 15347297571854) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407669449) (lf 13491047004196) (lf 32407669449) (lf 32407669449))) (node (node (lf 21242377) (lf 210267) (lf 21242377) (lf 21242377)) (node (lf 15717393957) (lf 17486992433180) (lf 15717393957) (lf 15717393957)) (node (lf 15187877449) (lf 16386966215788) (lf 15187877449) (lf 15187877449)) (node (lf 34288819947) (lf 13080607617074) (lf 34288819947) (lf 34288819947))) (node (node (lf 5119330265992800268) (lf 26222821404) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 7932237339) (lf 8457466824130606) (lf 7932237339) (lf 7932237339)) (node (lf 126663) (lf 6273007517968396) (lf 126663) (lf 126663)) (node (lf 34022484723) (lf 8389851421921360) (lf 34022484723) (lf 34022484723)))) (node (node (node (lf 9703941) (lf 9024618900871388) (lf 9703941) (lf 9703941)) (node (lf 14963209) (lf 11566088993820) (lf 14963209) (lf 14963209)) (node (lf 5840189336935760900) (lf 14595397822536) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124611) (lf 8314801699702804) (lf 124611) (lf 124611))) (node (node (lf 19364385924) (lf 202023) (lf 19364385924) (lf 19364385924)) (node (lf 32128196263) (lf 27669328924) (lf 32128196263) (lf 32128196263)) (node (lf 5984022775292528652) (lf 15971281588260) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 29153899) (lf 17623904475172) (lf 29153899) (lf 29153899))) (node (node (lf 47000211) (lf 209257) (lf 47000211) (lf 47000211)) (node (lf 32930883221) (lf 13215362741278) (lf 32930883221) (lf 32930883221)) (node (lf 32401366673) (lf 17612085929992) (lf 32401366673) (lf 32401366673)) (node (lf 8460704723606702) (lf 25517652024) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 33311) (lf 26216546344) (lf 33311) (lf 33311)) (node (lf 8740170269) (lf 14042957649972) (lf 8740170269) (lf 8740170269)) (node (lf 65385161) (lf 6907563170876428) (lf 65385161) (lf 65385161)) (lf 8883537143515316))) (node (node (node (lf 3936775) (lf 34560929471) (lf 3936775) (lf 3936775)) (node (lf 45700746) (lf 12392068042780) (lf 45700746) (lf 45700746)) (node (lf 20746823) (lf 17482429022286) (lf 20746823) (lf 20746823)) (node (lf 60132005) (lf 19879981076) (lf 60132005) (lf 60132005))) (node (node (lf 23526186635) (lf 210235) (lf 23526186635) (lf 23526186635)) (node (lf 29646353) (lf 14045636759580) (lf 29646353) (lf 29646353)) (node (lf 31863442061) (lf 16246163167282) (lf 31863442061) (lf 31863442061)) (node (lf 32823915) (lf 12254898578474) (lf 32823915) (lf 32823915))) (node (node (lf 14592727393412) (lf 219513) (lf 14592727393412) (lf 14592727393412)) (node (lf 5588619561984091158) (lf 17338547093534) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 109141) (lf 11700579357704) (lf 109141) (lf 109141)) (node (lf 34557255405) (lf 16248963387448) (lf 34557255405) (lf 34557255405))) (node (node (lf 22051) (lf 16521179750484) (lf 22051) (lf 22051)) (node (lf 8740691487) (lf 14592981903414) (lf 8740691487) (lf 8740691487)) (node (lf 113307) (lf 16236615331852) (lf 113307) (lf 113307)) (lf 66973367))) (node (node (node (lf 19157513) (lf 34560402113) (lf 19157513) (lf 19157513)) (node (lf 18957) (lf 14179586563100) (lf 18957) (lf 18957)) (node (lf 14114132489) (lf 15971274248200) (lf 14114132489) (lf 14114132489)) (node (lf 16270021223) (lf 11704337454116) (lf 16270021223) (lf 16270021223))) (node (node (lf 7259957204161670) (lf 212301) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32662973107) (lf 27674057756) (lf 32662973107) (lf 32662973107)) (node (lf 6020685853485730830) (lf 31197024316) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16524545476812) (lf 34404333610) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 10761) (lf 221567) (lf 10761) (lf 10761)) (node (lf 16257413687) (lf 8458290652551208) (lf 16257413687) (lf 16257413687)) (node (lf 45591) (lf 16236078462984) (lf 45591) (lf 45591)) (node (lf 64875251) (lf 16383181627452) (lf 64875251) (lf 64875251))) (node (node (lf 5299825683971458054) (lf 14587878455312) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25954180767) (lf 28479367226) (lf 25954180767) (lf 25954180767)) (node (lf 32815701) (lf 8319473550413836) (lf 32815701) (lf 32815701)) (lf 34559349465)))) (node (node (node (node (lf 75397) (lf 13378667733375068) (lf 75397) (lf 75397)) (node (lf 14963239) (lf 19352548368) (lf 14963239) (lf 14963239)) (node (lf 67207870) (lf 14594324080704) (lf 67207870) (lf 67207870)) (node (lf 54887) (lf 14312731080718) (lf 54887) (lf 54887))) (node (node (lf 44899979) (lf 214291) (lf 44899979) (lf 44899979)) (node (lf 6319525391) (lf 13768341875740) (lf 6319525391) (lf 6319525391)) (node (lf 20748875) (lf 14522665423892) (lf 20748875) (lf 20748875)) (node (lf 31332864681) (lf 16377276037156) (lf 31332864681) (lf 31332864681))) (node (node (lf 28089589385) (lf 213345) (lf 28089589385) (lf 28089589385)) (node (lf 15719494197) (lf 6766965536346142) (lf 15719494197) (lf 15719494197)) (node (lf 10891858449) (lf 5850244757067784) (lf 10891858449) (lf 10891858449)) (node (lf 32409243343) (lf 34406428722) (lf 32409243343) (lf 32409243343))) (node (node (lf 21381328527) (lf 28505319452) (lf 21381328527) (lf 21381328527)) (node (lf 5660817894048289818) (lf 14179591298094) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 111193) (lf 8595176093132812) (lf 111193) (lf 111193)) (node (lf 34021435061) (lf 17624184446032) (lf 34021435061) (lf 34021435061)))) (node (node (node (lf 18098693) (lf 17419646130396) (lf 18098693) (lf 18098693)) (node (lf 22726658697) (lf 21221620764) (lf 22726658697) (lf 22726658697)) (node (lf 30791799493) (lf 17481623715912) (lf 30791799493) (lf 30791799493)) (node (lf 27576869) (lf 6274520420209684) (lf 27576869) (lf 27576869))) (node (node (lf 27417449604) (lf 211245) (lf 27417449604) (lf 27417449604)) (node (lf 16380782793894) (lf 33317483548) (lf 16380782793894) (lf 16380782793894)) (node (lf 28105348749) (lf 15347303863334) (lf 28105348749) (lf 28105348749)) (node (lf 62773995) (lf 15965226037286) (lf 62773995) (lf 62773995))) (node (node (lf 7400970914441363) (lf 211313) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32796664980) (lf 7190827272011806) (lf 32796664980) (lf 32796664980)) (node (lf 32401363601) (lf 11288263542792) (lf 32401363601) (lf 32401363601)) (node (lf 123505) (lf 31703726136) (lf 123505) (lf 123505))) (node (node (lf 25461279) (lf 26218119214) (lf 25461279) (lf 25461279)) (node (lf 16017949) (lf 17066620928052) (lf 16017949) (lf 16017949)) (node (lf 63069) (lf 6696731814679564) (lf 63069) (lf 63069)) (lf 8883537139837108))) (node (node (node (lf 37556871) (lf 9024756340341950) (lf 37556871) (lf 37556871)) (node (lf 31452649098) (lf 14041341775900) (lf 31452649098) (lf 31452649098)) (node (lf 60658375) (lf 17483234328660) (lf 60658375) (lf 60658375)) (node (lf 27037223) (lf 16237689075732) (lf 27037223) (lf 27037223))) (node (node (lf 27821153927) (lf 209815) (lf 27821153927) (lf 27821153927)) (node (lf 33297) (lf 16519547359260) (lf 33297) (lf 33297)) (node (lf 8317833031813260) (lf 58488888) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29678157) (lf 13079533875242) (lf 29678157) (lf 29678157))) (node (node (lf 28183) (lf 212349) (lf 28183) (lf 28183)) (node (lf 25683644055) (lf 8456229068233768) (lf 25683644055) (lf 25683644055)) (node (lf 6128983214411523092) (lf 7330049980126216) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34557255377) (lf 13494536666172) (lf 34557255377) (lf 34557255377))) (node (node (lf 24337795717) (lf 34142485600) (lf 24337795717) (lf 24337795717)) (node (lf 8471211551) (lf 17479207796790) (lf 8471211551) (lf 8471211551)) (node (lf 128723) (lf 13487825778700) (lf 128723) (lf 128723)) (lf 16271069753))) (node (node (node (lf 27022135943) (lf 17695063007424) (lf 27022135943) (lf 27022135943)) (node (lf 55821) (lf 17065815596060) (lf 55821) (lf 55821)) (node (lf 31325523653) (lf 14521858017292) (lf 31325523653) (lf 31325523653)) (node (lf 16267907625) (lf 8174478674646052) (lf 16267907625) (lf 16267907625))) (node (node (lf 74257) (lf 218447) (lf 74257) (lf 74257)) (node (lf 16654588274322) (lf 17482429013020) (lf 16654588274322) (lf 16654588274322)) (node (lf 32132404879) (lf 31733897276) (lf 32132404879) (lf 32132404879)) (node (lf 122479) (lf 8176266186360874) (lf 122479) (lf 122479))) (node (node (lf 9857679020795912) (lf 13424763366416) (lf 9857679020795912) (lf 9857679020795912)) (node (lf 17068597) (lf 17065010315304) (lf 17068597) (lf 17068597)) (node (lf 6165082517612825622) (lf 8316999112361992) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64874163) (lf 16386402865212) (lf 64874163) (lf 64874163))) (node (node (lf 24606232199) (lf 17336668010512) (lf 24606232199) (lf 24606232199)) (node (lf 34275684015) (lf 34124382266) (lf 34275684015) (lf 34275684015)) (node (lf 32815645) (lf 17623898183692) (lf 32815645) (lf 32815645)) (lf 17144231350488)))) (node (node (node (node (lf 99975) (lf 13378666925963324) (lf 99975) (lf 99975)) (node (lf 14107824679) (lf 7262018771392528) (lf 14107824679) (lf 14107824679)) (node (lf 36419) (lf 17480549974080) (lf 36419) (lf 36419)) (node (lf 120549) (lf 16786641680398) (lf 120549) (lf 120549))) (node (node (lf 7118946179815563) (lf 212253) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14910508559) (lf 24452819996) (lf 14910508559) (lf 14910508559)) (node (lf 61710027) (lf 16383594257428) (lf 61710027) (lf 61710027)) (node (lf 33481396905) (lf 8176265381054500) (lf 33481396905) (lf 33481396905))) (node (node (lf 14313150027912) (lf 220075) (lf 14313150027912) (lf 14313150027912)) (node (lf 8201194005) (lf 6767377853209630) (lf 8201194005) (lf 8201194005)) (node (lf 13040390673) (lf 7327988395808776) (lf 13040390673) (lf 13040390673)) (node (lf 32409231023) (lf 16379155085362) (lf 32409231023) (lf 32409231023))) (node (node (lf 15281266963598) (lf 32263430172) (lf 15281266963598) (lf 15281266963598)) (node (lf 16794286651) (lf 17340694577198) (lf 16794286651) (lf 16794286651)) (node (lf 25473609) (lf 6696319497816076) (lf 25473609) (lf 25473609)) (node (lf 33484557013) (lf 17624190737512) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 43324037) (lf 13449173917023294) (lf 43324037) (lf 43324037)) (node (lf 22726396040) (lf 14177439071260) (lf 22726396040) (lf 22726396040)) (node (lf 28642216581) (lf 16520084242508) (lf 28642216581) (lf 28642216581)) (node (lf 64344805) (lf 8596688995374100) (lf 64344805) (lf 64344805))) (node (node (lf 10611335695) (lf 199987) (lf 10611335695) (lf 10611335695)) (node (lf 24105) (lf 14044563013660) (lf 24105) (lf 24105)) (node (lf 29717011141) (lf 28364533802) (lf 29717011141) (lf 29717011141)) (node (lf 65920747) (lf 14315952306214) (lf 65920747) (lf 65920747))) (node (node (lf 22292997) (lf 219505) (lf 22292997) (lf 22292997)) (node (lf 8470687283) (lf 8950045889560606) (lf 8470687283) (lf 8470687283)) (node (lf 16520779501712) (lf 8596275067897864) (lf 16520779501712) (lf 16520779501712)) (node (lf 15195755089) (lf 15968447265848) (lf 15195755089) (lf 15195755089))) (node (node (lf 17054225) (lf 51167290) (lf 17054225) (lf 17054225)) (node (lf 97855) (lf 24452822070) (lf 97855) (lf 97855)) (node (lf 63051) (lf 8315212942824460) (lf 63051) (lf 63051)) (lf 33353271))) (node (node (node (lf 39657095) (lf 34560932601) (lf 39657095) (lf 39657095)) (node (lf 55851) (lf 17065010286620) (lf 55851) (lf 55851)) (node (lf 60657287) (lf 17486992433248) (lf 60657287) (lf 60657287)) (node (lf 61197991) (lf 8386957150813204) (lf 61197991) (lf 61197991))) (node (node (lf 23529856651) (lf 204101) (lf 23529856651) (lf 23529856651)) (node (lf 29643281) (lf 14183613110300) (lf 29643281) (lf 29643281)) (node (lf 106063) (lf 67151416) (lf 106063) (lf 106063)) (node (lf 32408721101) (lf 16790399774762) (lf 32408721101) (lf 32408721101))) (node (node (lf 48049811) (lf 219517) (lf 48049811) (lf 48049811)) (node (lf 16930540709014) (lf 13216704918568) (lf 16930540709014) (lf 16930540709014)) (node (lf 32939281045) (lf 18269368328) (lf 32939281045) (lf 32939281045)) (node (lf 34557252305) (lf 34409577532) (lf 34557252305) (lf 34557252305))) (node (node (lf 30645766788) (lf 11564209944592) (lf 30645766788) (lf 30645766788)) (node (lf 17062196767) (lf 14183076237370) (lf 17062196767) (lf 17062196767)) (node (lf 128667) (lf 16374054811660) (lf 128667) (lf 128667)) (lf 13237654830231608))) (node (node (node (lf 11564235426948) (lf 203659) (lf 11564235426948) (lf 11564235426948)) (node (lf 28604941) (lf 24174422044) (lf 28604941) (lf 28604941)) (node (lf 28104297097) (lf 28356669452) (lf 28104297097) (lf 28104297097)) (node (lf 6489413298764681256) (lf 12254094320676) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 4464137) (lf 212309) (lf 4464137) (lf 4464137)) (node (lf 8202250803) (lf 17345794844700) (lf 8202250803) (lf 8202250803)) (node (lf 8389164252630158) (lf 32807643196) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 15195741743) (lf 8317828309491754) (lf 15195741743) (lf 15195741743))) (node (node (lf 15480339) (lf 26213891100) (lf 15480339) (lf 15480339)) (node (lf 31748661) (lf 12530323844142) (lf 31748661) (lf 31748661)) (node (lf 126681) (lf 8390116636153864) (lf 126681) (lf 126681)) (node (lf 16808995443) (lf 34421659708) (lf 16808995443) (lf 16808995443))) (node (node (lf 31052357287) (lf 10877029858320) (lf 31052357287) (lf 31052357287)) (node (lf 17480567057582) (lf 7261750335934528) (lf 17480567057582) (lf 17480567057582)) (node (lf 33880910028) (lf 10189557213198) (lf 33880910028) (lf 33880910028)) (lf 33356411)))) (node (node (node (node (lf 13351210519684) (lf 34560404205) (lf 13351210519684) (lf 13351210519684)) (node (lf 27546149) (lf 16512031178768) (lf 27546149) (lf 27546149)) (node (lf 100933) (lf 8458294947518536) (lf 100933) (lf 100933)) (node (lf 124647) (lf 5992633124538388) (lf 124647) (lf 124647))) (node (node (lf 20193805) (lf 213279) (lf 20193805) (lf 20193805)) (node (lf 25681548943) (lf 17479207775260) (lf 25681548943) (lf 25681548943)) (node (lf 14651005509) (lf 15348377084964) (lf 14651005509) (lf 14651005509)) (node (lf 8741766846058664) (lf 17620146364452) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 13380115) (lf 199017) (lf 13380115) (lf 13380115)) (node (lf 5552520258781471764) (lf 12528166399006) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32401366733) (lf 8313288260590600) (lf 32401366733) (lf 32401366733)) (node (lf 32138698415) (lf 17617734106162) (lf 32138698415) (lf 32138698415))) (node (node (lf 8141329) (lf 13423693290526) (lf 8141329) (lf 8141329)) (node (lf 16021021) (lf 24184386612) (lf 16021021) (lf 16021021)) (node (lf 45641) (lf 8314800625960972) (lf 45641) (lf 45641)) (lf 34021427893))) (node (node (node (lf 51714693) (lf 34560931575) (lf 51714693) (lf 51714693)) (node (lf 31182899336) (lf 17063668104220) (lf 31182899336) (lf 31182899336)) (node (lf 8036082504795268) (lf 14596203128910) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62245573) (lf 6697282644239380) (lf 62245573) (lf 62245573))) (node (node (lf 4866635141830415366) (lf 213303) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 17063465) (lf 16518473613340) (lf 17063465) (lf 17063465)) (node (lf 29717011085) (lf 15352405205034) (lf 29717011085) (lf 29717011085)) (node (lf 61707947) (lf 17617730960422) (lf 61707947) (lf 61707947))) (node (node (lf 28635900549) (lf 213369) (lf 28635900549) (lf 28635900549)) (node (lf 15988453943) (lf 14177443814430) (lf 15988453943) (lf 15988453943)) (node (lf 109267) (lf 11425702497288) (lf 109267) (lf 109267)) (node (lf 29678161) (lf 34409577528) (lf 29678161) (lf 29678161))) (node (node (lf 49681) (lf 26894712904) (lf 49681) (lf 49681)) (node (lf 17062723131) (lf 8738942876680246) (lf 17062723131) (lf 17062723131)) (node (lf 114397) (lf 12250872046604) (lf 114397) (lf 114397)) (lf 65400503))) (node (node (node (lf 6977933276680327) (lf 34560930497) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 16012813) (lf 23369112604) (lf 16012813) (lf 16012813)) (node (lf 14114132551) (lf 14522662278152) (lf 14114132551) (lf 14114132551)) (node (lf 64868007) (lf 8601224480872468) (lf 64868007) (lf 64868007))) (node (node (lf 27829018247) (lf 214345) (lf 27829018247) (lf 27829018247)) (node (lf 7933290003) (lf 17069842143260) (lf 7933290003) (lf 7933290003)) (node (lf 14918913551) (lf 27939086396) (lf 14918913551) (lf 14918913551)) (node (lf 34020383437) (lf 15965762910250) (lf 34020383437) (lf 34020383437))) (node (node (lf 12528190825606) (lf 213375) (lf 12528190825606) (lf 12528190825606)) (node (lf 7664855593) (lf 8738940997632040) (lf 7664855593) (lf 7664855593)) (node (lf 8599858840176788) (lf 13074970474504) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17624595026128) (lf 16381571008572) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 7394316839) (lf 19342571536) (lf 7394316839) (lf 7394316839)) (node (lf 17062190623) (lf 17069842143290) (lf 17062190623) (lf 17062190623)) (node (lf 25475661) (lf 17618529454092) (lf 25475661) (lf 25475661)) (lf 33485089513))) (node (node (node (lf 3938827) (lf 198921) (lf 3938827) (lf 3938827)) (node (lf 16539179) (lf 14592710305820) (lf 16539179) (lf 16539179)) (node (lf 31327621769) (lf 14526153000972) (lf 31327621769) (lf 31327621769)) (node (lf 33481412297) (lf 15964957601828) (lf 33481412297) (lf 33481412297))) (node (node (lf 4463113) (lf 210263) (lf 4463113) (lf 4463113)) (node (lf 8201201189) (lf 33855422492) (lf 8201201189) (lf 8201201189)) (node (lf 13040393805) (lf 16247776925758) (lf 13040393805) (lf 13040393805)) (node (lf 6597710796861000750) (lf 17623369175082) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 7612941) (lf 26220194844) (lf 7612941) (lf 7612941)) (node (lf 8471737907) (lf 17065815602222) (lf 8471737907) (lf 8471737907)) (node (lf 108183) (lf 8313288797461516) (lf 108183) (lf 108183)) (node (lf 16808995381) (lf 17623375990852) (lf 16808995381) (lf 16808995381))) (node (node (lf 15828877659782) (lf 6133644954980368) (lf 15828877659782) (lf 15828877659782)) (node (lf 98881) (lf 7262025213843520) (lf 98881) (lf 98881)) (node (lf 48671) (lf 11701385712654) (lf 48671) (lf 48671)) (lf 66976507))))) (node (node (node (node (node (lf 4650039322884967428) (lf 17488635880682) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7661178405) (lf 11976541494288) (lf 7661178405) (lf 7661178405)) (node (lf 99006) (lf 14182007217216) (lf 99006) (lf 99006)) (node (lf 12391577405141072) (lf 19074674702) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 44898955) (lf 197903) (lf 44898955) (lf 44898955)) (node (lf 29122087) (lf 17478939338780) (lf 29122087) (lf 29122087)) (node (lf 8177645701663880) (lf 28357195790) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32407669417) (lf 14315683870756) (lf 32407669417) (lf 32407669417))) (node (node (lf 41489) (lf 212315) (lf 41489) (lf 41489)) (node (lf 15717393941) (lf 17350626701340) (lf 15717393941) (lf 15717393941)) (node (lf 15192072783) (lf 16799283079276) (lf 15192072783) (lf 15192072783)) (node (lf 32409245391) (lf 16241715605554) (lf 32409245391) (lf 32409245391))) (node (node (lf 81439) (lf 26894700572) (lf 81439) (lf 81439)) (node (lf 5658706694147429402) (lf 8950048037044270) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 102039) (lf 10189287729164) (lf 102039) (lf 102039)) (node (lf 33484564181) (lf 17623379136592) (lf 33484564181) (lf 33484564181)))) (node (node (node (lf 18092549) (lf 17626208790764) (lf 18092549) (lf 18092549)) (node (lf 27554345) (lf 11978407427100) (lf 27554345) (lf 27554345)) (node (lf 28642218693) (lf 8458844703336520) (lf 28642218693) (lf 28642218693)) (node (lf 16661580728514) (lf 8596276678510612) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 14038137640068) (lf 207143) (lf 14038137640068) (lf 14038137640068)) (node (lf 32123997839) (lf 28476208156) (lf 32123997839) (lf 32123997839)) (node (lf 5984586550283113484) (lf 16246159497252) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 28628523) (lf 11704606938150) (lf 28628523) (lf 28628523))) (node (node (lf 40709779) (lf 212331) (lf 40709779) (lf 40709779)) (node (lf 32930876053) (lf 21231596574) (lf 32930876053) (lf 32930876053)) (node (lf 32401365705) (lf 5851894024521736) (lf 32401365705) (lf 32401365705)) (node (lf 8953355324464302) (lf 26324531256) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 49695) (lf 14594747181102) (lf 49695) (lf 49695)) (node (lf 16794286645) (lf 14180396604468) (lf 16794286645) (lf 16794286645)) (node (lf 33342990536) (lf 8314938064915468) (lf 33342990536) (lf 33342990536)) (lf 8883537143507124))) (node (node (node (lf 10228231) (lf 34560925375) (lf 10228231) (lf 10228231)) (node (lf 61430955) (lf 12529507520540) (lf 61430955) (lf 61430955)) (node (lf 20745735) (lf 16521157984340) (lf 20745735) (lf 20745735)) (node (lf 29151847) (lf 16237689073684) (lf 29151847) (lf 29151847))) (node (node (lf 27821153931) (lf 212283) (lf 27821153931) (lf 27821153931)) (node (lf 33321) (lf 14183076237340) (lf 33321) (lf 33321)) (node (lf 31867640461) (lf 16797529598002) (lf 31867640461) (lf 31867640461)) (node (lf 15195228749) (lf 12254899627050) (lf 15195228749) (lf 15195228749))) (node (node (lf 28501420676) (lf 199555) (lf 28501420676) (lf 28501420676)) (node (lf 5588619149531696150) (lf 17475986571294) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 15725791765) (lf 11700580406280) (lf 15725791765) (lf 15725791765)) (node (lf 32409246417) (lf 16799258171448) (lf 32409246417) (lf 32409246417))) (node (node (lf 26147) (lf 32263430240) (lf 26147) (lf 26147)) (node (lf 17062723119) (lf 16517131452470) (lf 17062723119) (lf 17062723119)) (node (lf 128735) (lf 16786373242892) (lf 128735) (lf 128735)) (lf 64868023))) (node (node (node (lf 4758337232222555140) (lf 34559353537) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 55845) (lf 14591904996380) (lf 55845) (lf 55845)) (node (lf 5912387943877872708) (lf 16383591111688) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16270021193) (lf 11704338502692) (lf 16270021193) (lf 16270021193))) (node (node (lf 7259959083474570) (lf 218445) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32662447763) (lf 16520352668700) (lf 32662447763) (lf 32662447763)) (node (lf 6020685853350202382) (lf 31703737916) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17349582640332) (lf 8316591358901290) (lf 17349582640332) (lf 17349582640332))) (node (node (lf 29205) (lf 26210220048) (lf 29205) (lf 29205)) (node (lf 14970409) (lf 8458428091505704) (lf 14970409) (lf 14970409)) (node (lf 42567) (lf 16373517940744) (lf 42567) (lf 42567)) (node (lf 65923827) (lf 16795500060732) (lf 65923827) (lf 65923827))) (node (node (lf 24607806119) (lf 19352533008) (lf 24607806119) (lf 24607806119)) (node (lf 34276212399) (lf 32241664058) (lf 34276212399) (lf 34276212399)) (node (lf 24422941) (lf 17623361310732) (lf 24422941) (lf 24422941)) (lf 9024343486091480)))) (node (node (node (node (lf 99973) (lf 13378667733375036) (lf 99973) (lf 99973)) (node (lf 10767881) (lf 13213492084752) (lf 10767881) (lf 10767881)) (node (lf 67207870) (lf 16518473629760) (lf 67207870) (lf 67207870)) (node (lf 58987) (lf 15962004813838) (lf 58987) (lf 58987))) (node (node (lf 53288587) (lf 214297) (lf 53288587) (lf 53288587)) (node (lf 14910510631) (lf 14043220831260) (lf 14910510631) (lf 14910510631)) (node (lf 54368971) (lf 28358768660) (lf 54368971) (lf 54368971)) (node (lf 33483510473) (lf 16789594470436) (lf 33483510473) (lf 33483510473))) (node (node (lf 28089588361) (lf 215393) (lf 28089588361) (lf 28089588361)) (node (lf 7664323093) (lf 11566103679006) (lf 7664323093) (lf 7664323093)) (node (lf 15192072781) (lf 5990982246471688) (lf 15192072781) (lf 15192072781)) (node (lf 32409243311) (lf 13080607619122) (lf 32409243311) (lf 32409243311))) (node (node (lf 25677346447) (lf 25183772) (lf 25677346447) (lf 25677346447)) (node (lf 5660817756472759322) (lf 14591908161582) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 25473621) (lf 17612086978572) (lf 25473621) (lf 25473621)) (node (lf 32947153589) (lf 8390129521055848) (lf 32947153589) (lf 32947153589)))) (node (node (node (lf 18106885) (lf 17626207213788) (lf 18106885) (lf 18106885)) (node (lf 31317118629) (lf 13215362726940) (lf 31317118629) (lf 31317118629)) (node (lf 28641168005) (lf 14183617829964) (lf 28641168005) (lf 28641168005)) (node (lf 28625477) (lf 11702189970452) (lf 28625477) (lf 28625477))) (node (node (lf 27418237572) (lf 198961) (lf 27418237572) (lf 27418237572)) (node (lf 16378768215182) (lf 33855403036) (lf 16378768215182) (lf 16378768215182)) (node (lf 31863445189) (lf 28363487270) (lf 31863445189) (lf 31863445189)) (node (lf 65919723) (lf 16240104992806) (lf 65919723) (lf 65919723))) (node (node (lf 76309) (lf 213361) (lf 76309) (lf 76309)) (node (lf 16791892478100) (lf 7261196016713758) (lf 16791892478100) (lf 16791892478100)) (node (lf 16520780028104) (lf 6907425195051016) (lf 16520780028104) (lf 16520780028104)) (node (lf 15195757161) (lf 31972685880) (lf 15195757161) (lf 15195757161))) (node (node (lf 14865) (lf 16518892544046) (lf 14865) (lf 14865)) (node (lf 32799285) (lf 17341499883572) (lf 32799285) (lf 32799285)) (node (lf 47643) (lf 6907838048785420) (lf 47643) (lf 47643)) (lf 126583))) (node (node (node (lf 39654023) (lf 9024756338244798) (lf 39654023) (lf 39654023)) (node (lf 22053) (lf 14591099686940) (lf 22053) (lf 22053)) (node (lf 52792967) (lf 8883532683341908) (lf 52792967) (lf 52792967)) (node (lf 62771943) (lf 16375128553492) (lf 62771943) (lf 62771943))) (node (node (lf 23529857679) (lf 222127) (lf 23529857679) (lf 23529857679)) (node (lf 57921) (lf 17069305270300) (lf 57921) (lf 57921)) (node (lf 8318658068976780) (lf 26328467512) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32823909) (lf 13491852308522) (lf 32823909) (lf 32823909))) (node (node (lf 14429715) (lf 213919) (lf 14429715) (lf 14429715)) (node (lf 33201942183) (lf 6767928951204904) (lf 33201942183) (lf 33201942183)) (node (lf 29181184661) (lf 8174474916549640) (lf 29181184661) (lf 29181184661)) (node (lf 34557254377) (lf 14319173532732) (lf 34557254377) (lf 34557254377))) (node (node (lf 30783394469) (lf 17074693664880) (lf 30783394469) (lf 30783394469)) (node (lf 17062196791) (lf 25795002426) (lf 17062196791) (lf 17062196791)) (node (lf 108187) (lf 14312462645260) (lf 108187) (lf 108187)) (lf 16267915833))) (node (node (node (lf 22720877189) (lf 17695061958848) (lf 22720877189) (lf 22720877189)) (node (lf 16009741) (lf 17340694551580) (lf 16009741) (lf 16009741)) (node (lf 31327621831) (lf 15346491738124) (lf 31327621831) (lf 31327621831)) (node (lf 6489413298765219880) (lf 8315216164049956) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 4464141) (lf 201041) (lf 4464141) (lf 4464141)) (node (lf 32527967890) (lf 28479367196) (lf 32527967890) (lf 32527967890)) (node (lf 8389164252632262) (lf 31999188028) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195756111) (lf 8317003675764778) (lf 15195756111) (lf 15195756111))) (node (node (lf 79387) (lf 13426105548816) (lf 79387) (lf 79387)) (node (lf 16257413685) (lf 17477328748584) (lf 16257413685) (lf 16257413685)) (node (lf 111315) (lf 17618528405512) (lf 111315) (lf 111315)) (node (lf 65922739) (lf 34420609084) (lf 65922739) (lf 65922739))) (node (node (lf 31052354215) (lf 17474107488272) (lf 31052354215) (lf 31052354215)) (node (lf 34275683999) (lf 17350626701370) (lf 34275683999) (lf 34275683999)) (node (lf 58043085) (lf 17624166620172) (lf 58043085) (lf 58043085)) (lf 17625670865112)))) (node (node (node (node (lf 75403) (lf 34560407285) (lf 75403) (lf 75403)) (node (lf 14103629321) (lf 14038125811728) (lf 14103629321) (lf 14103629321)) (node (lf 101059) (lf 8882980243169344) (lf 101059) (lf 101059)) (node (lf 124645) (lf 34396993550) (lf 124645) (lf 124645))) (node (node (lf 72205) (lf 218397) (lf 72205) (lf 72205)) (node (lf 25681548967) (lf 16517131430940) (lf 25681548967) (lf 25681548967)) (node (lf 54367883) (lf 16795911120916) (lf 54367883) (lf 54367883)) (node (lf 8742248285587656) (lf 8317002870458404) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 27955371148) (lf 197987) (lf 27955371148) (lf 27955371148)) (node (lf 15719492133) (lf 11978420542494) (lf 15719492133) (lf 15719492133)) (node (lf 15192072721) (lf 8313150821636104) (lf 15192072721) (lf 15192072721)) (node (lf 34288293551) (lf 16791473518642) (lf 34288293551) (lf 34288293551))) (node (node (lf 15281266961550) (lf 33337176092) (lf 15281266961550) (lf 15281266961550)) (node (lf 16021045) (lf 17478134054958) (lf 16021045) (lf 16021045)) (node (lf 31769177) (lf 6907425731921932) (lf 31769177) (lf 31769177)) (node (lf 33484556981) (lf 17624191786092) (lf 33484556981) (lf 33484556981)))) (node (node (node (lf 51712645) (lf 13449173914926142) (lf 51712645) (lf 51712645)) (node (lf 31182900388) (lf 14589757504540) (lf 31182900388) (lf 31182900388)) (node (lf 30791797381) (lf 17069842153548) (lf 30791797381) (lf 30791797381)) (node (lf 61196997) (lf 17615041877012) (lf 61196997) (lf 61196997))) (node (node (lf 10615529999) (lf 214325) (lf 10615529999) (lf 10615529999)) (node (lf 33327) (lf 14182002491420) (lf 33327) (lf 33327)) (node (lf 31864494789) (lf 28364535850) (lf 31864494789) (lf 31864494789)) (node (lf 62772939) (lf 15965226039334) (lf 62772939) (lf 62772939))) (node (node (lf 22309397) (lf 205173) (lf 22309397) (lf 22309397)) (node (lf 7664854567) (lf 13765126950942) (lf 7664854567) (lf 7664854567)) (node (lf 43603) (lf 17614233421832) (lf 43603) (lf 43603)) (node (lf 29679209) (lf 16243326221368) (lf 29679209) (lf 29679209))) (node (node (lf 25442833) (lf 25795002403) (lf 25442833) (lf 25442833)) (node (lf 8740697655) (lf 17479207777334) (lf 8740697655) (lf 8740697655)) (node (lf 38427) (lf 8385581687526412) (lf 38427) (lf 38427)) (lf 65400563))) (node (node (node (lf 43851399) (lf 34560932593) (lf 43851399) (lf 43851399)) (node (lf 16012837) (lf 17339889242140) (lf 16012837) (lf 16012837)) (node (lf 8106588688450694) (lf 17350626701408) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64872167) (lf 17617726241812) (lf 64872167) (lf 64872167))) (node (node (lf 27824823947) (lf 209221) (lf 27824823947) (lf 27824823947)) (node (lf 10703754298413072) (lf 14595931543580) (lf 10703754298413072) (lf 10703754298413072)) (node (lf 10892383759) (lf 67223096) (lf 10892383759) (lf 10892383759)) (node (lf 34019333837) (lf 13079533877290) (lf 34019333837) (lf 34019333837))) (node (node (lf 41758343) (lf 221565) (lf 41758343) (lf 41758343)) (node (lf 16929599868054) (lf 22573773864) (lf 16929599868054) (lf 16929599868054)) (node (lf 8600134121530564) (lf 15961199505416) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17624595028200) (lf 14319978842172) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 15692244011652) (lf 11976528377872) (lf 15692244011652) (lf 15692244011652)) (node (lf 8470158879) (lf 26868748346) (lf 8470158879) (lf 8470158879)) (node (lf 8811378329097370) (lf 16786373244940) (lf 8811378329097370) (lf 8811378329097370)) (lf 13237654827085880))) (node (node (node (lf 13763258682500) (lf 206083) (lf 13763258682500) (lf 13763258682500)) (node (lf 10562741394229260) (lf 13218315528220) (lf 10562741394229260) (lf 10562741394229260)) (node (lf 31329718981) (lf 18812270604) (lf 31329718981) (lf 31329718981)) (node (lf 33483510503) (lf 8597240898675748) (lf 33483510503) (lf 33483510503))) (node (node (lf 8719) (lf 214357) (lf 8719) (lf 8719)) (node (lf 7664330277) (lf 17483234322460) (lf 7664330277) (lf 7664330277)) (node (lf 8389164117101710) (lf 67151420) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17074804303) (lf 17620147937322) (lf 17074804303) (lf 17074804303))) (node (node (lf 41760403) (lf 26216517660) (lf 41760403) (lf 41760403)) (node (lf 17068585) (lf 8949360842271790) (lf 17068585) (lf 17068585)) (node (lf 111255) (lf 17623897135112) (lf 111255) (lf 111255)) (node (lf 16271074901) (lf 34422185020) (lf 16271074901) (lf 16271074901))) (node (node (lf 31050256007) (lf 8455126335372304) (lf 31050256007) (lf 31050256007)) (node (lf 17480567057566) (lf 13769690353728) (lf 17480567057566) (lf 17480567057566)) (node (lf 49759) (lf 8313701382760462) (lf 49759) (lf 49759)) (lf 32831035)))) (node (node (node (node (lf 68101) (lf 34560404189) (lf 68101) (lf 68101)) (node (lf 7661177353) (lf 17061789089808) (lf 7661177353) (lf 7661177353)) (node (lf 11428729413) (lf 7473269960645704) (lf 11428729413) (lf 11428729413)) (node (lf 118467) (lf 6274108103346196) (lf 118467) (lf 118467))) (node (node (lf 20199949) (lf 217375) (lf 20199949) (lf 20199949)) (node (lf 32128196267) (lf 25786610716) (lf 32128196267) (lf 32128196267)) (node (lf 10891856397) (lf 28362960932) (lf 10891856397) (lf 10891856397)) (node (lf 8742248285573288) (lf 8319476771639332) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 4938833749578622995) (lf 201065) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5552520258781464596) (lf 6767927609027614) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 28105874065) (lf 5991532002289672) (lf 28105874065) (lf 28105874065)) (node (lf 34288279215) (lf 17620150034482) (lf 34288279215) (lf 34288279215))) (node (node (lf 17055261) (lf 13424767036446) (lf 17055261) (lf 17055261)) (node (lf 32799291) (lf 7472305203609652) (lf 32799291) (lf 32799291)) (node (lf 62041) (lf 17614234470412) (lf 62041) (lf 62041)) (lf 34021419701))) (node (node (node (lf 43330181) (lf 34560931567) (lf 43330181) (lf 43330181)) (node (lf 87595) (lf 17338547059740) (lf 87595) (lf 87595)) (node (lf 8036632260609156) (lf 8458845508642894) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62245541) (lf 8315763772384276) (lf 62245541) (lf 62245541))) (node (node (lf 4866635143709728266) (lf 214327) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 12341777) (lf 17068231524380) (lf 12341777) (lf 12341777)) (node (lf 31864494733) (lf 16385210637354) (lf 31864494733) (lf 31864494733)) (node (lf 8812479994762410) (lf 8317003138893862) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 24198325380) (lf 214393) (lf 24198325380) (lf 24198325380)) (node (lf 8470160935) (lf 14589760677918) (lf 8470160935) (lf 8470160935)) (node (lf 108227) (lf 6696456399899656) (lf 108227) (lf 108227)) (node (lf 29676113) (lf 16244131530808) (lf 29676113) (lf 29676113))) (node (node (lf 49729) (lf 27431583820) (lf 49729) (lf 49729)) (node (lf 8740695599) (lf 8879680366084150) (lf 8740695599) (lf 8740695599)) (node (lf 113363) (lf 8597237677450252) (lf 113363) (lf 113363)) (lf 66973427))) (node (node (node (lf 70153) (lf 34560926401) (lf 70153) (lf 70153)) (node (lf 28604971) (lf 13217510218780) (lf 28604971) (lf 28604971)) (node (lf 14114132549) (lf 28355620872) (lf 14114132549) (lf 14114132549)) (node (lf 60657319) (lf 11429459545124) (lf 60657319) (lf 60657319))) (node (node (lf 27829026447) (lf 216393) (lf 27829026447) (lf 27829026447)) (node (lf 5514450355327091730) (lf 17344721098780) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6020685853485732934) (lf 28374507580) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34019330765) (lf 16240641865770) (lf 34019330765) (lf 34019330765))) (node (node (lf 11797) (lf 215423) (lf 11797) (lf 11797)) (node (lf 14970421) (lf 8950047231737896) (lf 14970421) (lf 14970421)) (node (lf 8600133718083732) (lf 13487288907784) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17624594501840) (lf 34411153468) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 5298136284355380230) (lf 13213483677712) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25954184879) (lf 27674057786) (lf 25954184879) (lf 25954184879)) (node (lf 32817757) (lf 8177086793555980) (lf 32817757) (lf 32817757)) (lf 34559356649))) (node (node (node (lf 11278859) (lf 200969) (lf 11278859) (lf 11278859)) (node (lf 12342799) (lf 24184383516) (lf 12342799) (lf 12342799)) (node (lf 8177645701663940) (lf 16246153205772) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33481412265) (lf 16239836557348) (lf 33481412265) (lf 33481412265))) (node (node (lf 8717) (lf 214359) (lf 8717) (lf 8717)) (node (lf 8201201173) (lf 34124382236) (lf 8201201173) (lf 8201201173)) (node (lf 15187877453) (lf 16246171031632) (lf 15187877453) (lf 15187877453)) (node (lf 6597218146260130862) (lf 8601227433662506) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 16005653) (lf 51147804) (lf 16005653) (lf 16005653)) (node (lf 8202774059) (lf 17478134035502) (lf 8202774059) (lf 8202774059)) (node (lf 114375) (lf 17611281669132) (lf 114375) (lf 114375)) (node (lf 16271059509) (lf 8390124689217604) (lf 16271059509) (lf 16271059509))) (node (node (lf 15829951401606) (lf 6766963657297936) (lf 15829951401606) (lf 15829951401606)) (node (lf 17071673) (lf 14044568262720) (lf 17071673) (lf 17071673)) (node (lf 114383) (lf 6907838317220878) (lf 114383) (lf 114383)) (lf 66451187))))) (node (node (node (node (node (lf 69253) (lf 129661) (lf 69253) (lf 69253)) (node (lf 5513169417) (lf 12388858357776) (lf 5513169417) (lf 5513169417)) (node (lf 67207870) (lf 8458431312731200) (lf 67207870) (lf 67207870)) (node (lf 52837) (lf 16236883767310) (lf 52837) (lf 52837))) (node (node (lf 53287563) (lf 203023) (lf 53287563) (lf 53287563)) (node (lf 16539151) (lf 24442858524) (lf 16539151) (lf 16539151)) (node (lf 8177645701662856) (lf 29967808526) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33481411273) (lf 15964957603876) (lf 33481411273) (lf 33481411273))) (node (node (lf 19499129481) (lf 207763) (lf 19499129481) (lf 19499129481)) (node (lf 8202250789) (lf 17488066179100) (lf 8202250789) (lf 8202250789)) (node (lf 13040392777) (lf 5005819820644360) (lf 13040392777) (lf 13040392777)) (node (lf 32409245359) (lf 16379155083314) (lf 32409245359) (lf 32409245359))) (node (node (lf 16530959) (lf 27431573532) (lf 16530959) (lf 16530959)) (node (lf 5660817894048293930) (lf 13767274434606) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126615) (lf 10189288777740) (lf 126615) (lf 126615)) (node (lf 33484564149) (lf 8390126299830352) (lf 33484564149) (lf 33484564149)))) (node (node (node (lf 5511685) (lf 17626208790748) (lf 5511685) (lf 5511685)) (node (lf 27546121) (lf 12390725860380) (lf 27546121) (lf 27546121)) (node (lf 30789702341) (lf 16519547371592) (lf 30789702341) (lf 30789702341)) (node (lf 30724709) (lf 17614236567572) (lf 30724709) (lf 30724709))) (node (node (lf 14038137640068) (lf 208167) (lf 14038137640068) (lf 14038137640068)) (node (lf 32128196239) (lf 25195548) (lf 32128196239) (lf 32128196239)) (node (lf 28105348805) (lf 16247770109988) (lf 28105348805) (lf 28105348805)) (node (lf 29152811) (lf 8315216432485414) (lf 29152811) (lf 29152811))) (node (node (lf 47001235) (lf 205711) (lf 47001235) (lf 47001235)) (node (lf 24340154516) (lf 17475986551838) (lf 24340154516) (lf 24340154516)) (node (lf 28105347729) (lf 5992631513925640) (lf 28105347729) (lf 28105347729)) (node (lf 8953355323415726) (lf 27938289720) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 17055249) (lf 23379074083) (lf 17055249) (lf 17055249)) (node (lf 17070621) (lf 14592713467956) (lf 17070621) (lf 17070621)) (node (lf 47699) (lf 11701116228620) (lf 47699) (lf 47699)) (lf 8742593090398388))) (node (node (node (lf 10231303) (lf 34291441343) (lf 10231303) (lf 10231303)) (node (lf 31452649098) (lf 22563803164) (lf 31452649098) (lf 31452649098)) (node (lf 5876288089845695494) (lf 17070915895380) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 27577895) (lf 16787446984724) (lf 27577895) (lf 27577895))) (node (node (lf 21378702983) (lf 215355) (lf 21378702983) (lf 21378702983)) (node (lf 21009) (lf 14595394670620) (lf 21009) (lf 21009)) (node (lf 8318658068976836) (lf 21788728) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16806894157) (lf 8597241703982122) (lf 16806894157) (lf 16806894157))) (node (node (lf 77335) (lf 201607) (lf 77335) (lf 77335)) (node (lf 5588619561984085014) (lf 6767379195386920) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523140) (lf 6696731277808648) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557255401) (lf 34421659704) (lf 34557255401) (lf 34557255401))) (node (node (lf 84517) (lf 33337176160) (lf 84517) (lf 84517)) (node (lf 17062723103) (lf 17066889363510) (lf 17062723103) (lf 17062723103)) (node (lf 114331) (lf 34396467212) (lf 114331) (lf 114331)) (lf 8953906156129462))) (node (node (node (lf 22720877191) (lf 17695063011568) (lf 22720877191) (lf 22720877191)) (node (lf 31245) (lf 23379074076) (lf 31245) (lf 31245)) (node (lf 5911824443228325896) (lf 14519710525452) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16270021161) (lf 6696735035905060) (lf 16270021161) (lf 16270021161))) (node (node (lf 7259959083474566) (lf 210255) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 24474904210) (lf 17070110579740) (lf 24474904210) (lf 24474904210)) (node (lf 32132931215) (lf 31730751548) (lf 32132931215) (lf 32132931215)) (node (lf 17349179197644) (lf 17617732009002) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 14952969) (lf 13421542128656) (lf 14952969) (lf 14952969)) (node (lf 16255315497) (lf 14591102855208) (lf 16255315497) (lf 16255315497)) (node (lf 60999) (lf 34395420680) (lf 60999) (lf 60999)) (node (lf 64349875) (lf 34414305340) (lf 64349875) (lf 64349875))) (node (node (lf 23532490375) (lf 16512031143952) (lf 23532490375) (lf 23532490375)) (node (lf 34276212383) (lf 33317503034) (lf 34276212383) (lf 34276212383)) (node (lf 32815693) (lf 8390117173024780) (lf 32815693) (lf 32815693)) (lf 17625670871272)))) (node (node (node (node (lf 71303) (lf 13378667733366844) (lf 71303) (lf 71303)) (node (lf 27546151) (lf 7191375148781584) (lf 27546151) (lf 27546151)) (node (lf 131265) (lf 17068231540800) (lf 131265) (lf 131265)) (node (lf 6381115388755739682) (lf 16236883769358) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 44906123) (lf 218393) (lf 44906123) (lf 44906123)) (node (lf 14910510607) (lf 14180660309020) (lf 14910510607) (lf 14910510607)) (node (lf 61709003) (lf 29969381396) (lf 61709003) (lf 61709003)) (node (lf 33483510441) (lf 34402760740) (lf 33483510441) (lf 33483510441))) (node (node (lf 19498866824) (lf 217441) (lf 19498866824) (lf 19498866824)) (node (lf 15718443557) (lf 6415534129699870) (lf 15718443557) (lf 15718443557)) (node (lf 13040392721) (lf 9638995040264) (lf 13040392721) (lf 13040392721)) (node (lf 34288819919) (lf 14317562918962) (lf 34288819919) (lf 34288819919))) (node (node (lf 15277104901262) (lf 25200156) (lf 15277104901262) (lf 15277104901262)) (node (lf 8740173365) (lf 16516057710638) (lf 8740173365) (lf 8740173365)) (node (lf 31765077) (lf 5992632050796556) (lf 31765077) (lf 31765077)) (node (lf 34022484693) (lf 8601235755161704) (lf 34022484693) (lf 34022484693)))) (node (node (node (lf 37032581) (lf 130687) (lf 37032581) (lf 37032581)) (node (lf 31317118601) (lf 13765120637980) (lf 31317118601) (lf 31317118601)) (node (lf 30788651653) (lf 8458432923343948) (lf 30788651653) (lf 30788651653)) (node (lf 30722629) (lf 11702191019028) (lf 30722629) (lf 30722629))) (node (node (lf 73231) (lf 203057) (lf 73231) (lf 73231)) (node (lf 16380782793870) (lf 34124362780) (lf 16380782793870) (lf 16380782793870)) (node (lf 27567950477) (lf 29974100006) (lf 27567950477) (lf 27567950477)) (node (lf 62248651) (lf 34403282982) (lf 62248651) (lf 62248651))) (node (node (lf 13908501) (lf 216433) (lf 13908501) (lf 13908501)) (node (lf 32796657812) (lf 13215371132958) (lf 32796657812) (lf 32796657812)) (node (lf 16520780028048) (lf 8174062599686152) (lf 16520780028048) (lf 16520780028048)) (node (lf 15195757137) (lf 32779565112) (lf 15195757137) (lf 15195757137))) (node (node (lf 33309) (lf 26219692084) (lf 33309) (lf 33309)) (node (lf 16793233949) (lf 17478939361332) (lf 16793233949) (lf 16793233949)) (node (lf 42571) (lf 7330050516997132) (lf 42571) (lf 42571)) (lf 33354359))) (node (node (node (lf 43848327) (lf 9024755801373886) (lf 43848327) (lf 43848327)) (node (lf 31275) (lf 22573764636) (lf 31275) (lf 31275)) (node (lf 60661447) (lf 17074673999968) (lf 60661447) (lf 60661447)) (node (lf 64869095) (lf 16787446986772) (lf 64869095) (lf 64869095))) (node (node (lf 27824824975) (lf 200005) (lf 27824824975) (lf 27824824975)) (node (lf 57873) (lf 17344184225820) (lf 57873) (lf 57873)) (node (lf 8318657665534092) (lf 31193878584) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 32823885) (lf 16240641863722) (lf 32823885) (lf 32823885))) (node (node (lf 14433815) (lf 215421) (lf 14433815) (lf 14433815)) (node (lf 13081309170838) (lf 12529518537768) (lf 13081309170838) (lf 13081309170838)) (node (lf 32940337813) (lf 8315212405953544) (lf 32940337813) (lf 32940337813)) (node (lf 32408720081) (lf 15968447265852) (lf 32408720081) (lf 32408720081))) (node (node (lf 24203315844) (lf 17349571573872) (lf 24203315844) (lf 24203315844)) (node (lf 8471207455) (lf 17343110479930) (lf 8471207455) (lf 8471207455)) (node (lf 128715) (lf 15961736378380) (lf 128715) (lf 128715)) (lf 13237654830239832))) (node (node (node (lf 27015844485) (lf 17694793523392) (lf 27015844485) (lf 27015844485)) (node (lf 28604965) (lf 17478134029340) (lf 28604965) (lf 28604965)) (node (lf 31325523593) (lf 14522663326732) (lf 31325523593) (lf 31325523593)) (node (lf 6489131342348980264) (lf 17615046071332) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 4464141) (lf 203089) (lf 4464141) (lf 4464141)) (node (lf 32528492178) (lf 16521157978140) (lf 32528492178) (lf 32528492178)) (node (lf 7825252091006094) (lf 32002333756) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17075330639) (lf 17618537318442) (lf 17075330639) (lf 17075330639))) (node (node (lf 15481371) (lf 26210254864) (lf 15481371) (lf 15481371)) (node (lf 14969385) (lf 12392884889646) (lf 14969385) (lf 14969385)) (node (lf 114393) (lf 8317823746088968) (lf 114393) (lf 114393)) (node (lf 8813030826419378) (lf 16386939738172) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 31048683143) (lf 6344063994313744) (lf 31048683143) (lf 31048683143)) (node (lf 34275679903) (lf 17488066179130) (lf 34275679903) (lf 34275679903)) (node (lf 66435797) (lf 17624971929612) (lf 66435797) (lf 66435797)) (lf 17625670340824)))) (node (node (node (node (lf 99979) (lf 34560407277) (lf 99979) (lf 99979)) (node (lf 14963237) (lf 14175564766224) (lf 14963237) (lf 14963237)) (node (lf 102083) (lf 7262026287585352) (lf 102083) (lf 102083)) (node (lf 117443) (lf 8316999917668366) (lf 117443) (lf 117443))) (node (node (lf 7610893) (lf 220445) (lf 7610893) (lf 7610893)) (node (lf 23533014671) (lf 17066889341980) (lf 23533014671) (lf 23533014671)) (node (lf 8247326714725514) (lf 14522669618212) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8742248285587624) (lf 8177090014781476) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 27955371144) (lf 200035) (lf 27955371144) (lf 27955371144)) (node (lf 15719492117) (lf 8948808938970142) (lf 15719492117) (lf 15719492117)) (node (lf 6056784125626454032) (lf 17611012184072) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 32139746991) (lf 34406430770) (lf 32139746991) (lf 32139746991))) (node (node (lf 7824008685366414) (lf 33874049052) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8202775069) (lf 12531129150516) (lf 8202775069) (lf 8202775069)) (node (lf 49753) (lf 7329638200133644) (lf 49753) (lf 49753)) (lf 33484548789))) (node (node (node (lf 39131781) (lf 13449173378055230) (lf 39131781) (lf 39131781)) (node (lf 15965644998792) (lf 21231582236) (lf 15965644998792) (lf 15965644998792)) (node (lf 8036632798268098) (lf 17344721109068) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61196965) (lf 12251945788436) (lf 61196965) (lf 61196965))) (node (node (lf 10615537167) (lf 219445) (lf 10615537167) (lf 10615537167)) (node (lf 24081) (lf 14594320924700) (lf 24081) (lf 24081)) (node (lf 28105345677) (lf 29975148586) (lf 28105345677) (lf 28105345677)) (node (lf 62772907) (lf 16240104994854) (lf 62772907) (lf 62772907))) (node (node (lf 11422415381) (lf 203659) (lf 11422415381) (lf 11422415381)) (node (lf 8470687271) (lf 14040004859934) (lf 8470687271) (lf 8470687271)) (node (lf 58963) (lf 5992768952880136) (lf 58963) (lf 58963)) (node (lf 29679185) (lf 16380765699128) (lf 29679185) (lf 29679185))) (node (node (lf 25461277) (lf 25795003968) (lf 25461277) (lf 25461277)) (node (lf 8740697647) (lf 7261199237939254) (lf 8740697647) (lf 8740697647)) (node (lf 63003) (lf 8596687921632268) (lf 63003) (lf 63003)) (lf 66974455))) (node (node (node (lf 43855495) (lf 34560932545) (lf 43855495) (lf 43855495)) (node (lf 11291149) (lf 12392873352220) (lf 11291149) (lf 11291149)) (node (lf 102985) (lf 17488066179168) (lf 102985) (lf 102985)) (node (lf 62770887) (lf 8317825356701716) (lf 62770887) (lf 62770887))) (node (node (lf 27829018251) (lf 206151) (lf 27829018251) (lf 27829018251)) (node (lf 91699) (lf 27405621276) (lf 91699) (lf 91699)) (node (lf 14919441991) (lf 28371355708) (lf 14919441991) (lf 14919441991)) (node (lf 34020383461) (lf 13491852310570) (lf 34020383461) (lf 34020383461))) (node (node (lf 48053911) (lf 210303) (lf 48053911) (lf 48053911)) (node (lf 16930540702870) (lf 13216713310248) (lf 16930540702870) (lf 16930540702870)) (node (lf 7755433910044820) (lf 16236078460936) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16593399697616) (lf 15969252575292) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 30648912516) (lf 12388846811152) (lf 30648912516) (lf 30648912516)) (node (lf 17062194735) (lf 16519547359290) (lf 17062194735) (lf 17062194735)) (node (lf 113245) (lf 34396469260) (lf 113245) (lf 113245)) (lf 13237654558650424))) (node (node (node (lf 13766479907972) (lf 209815) (lf 13766479907972) (lf 13766479907972)) (node (lf 89647) (lf 13768073439260) (lf 89647) (lf 89647)) (node (lf 31325522569) (lf 28356671500) (lf 31325522569) (lf 31325522569)) (node (lf 32407670473) (lf 17616119817252) (lf 32407670473) (lf 32407670473))) (node (node (lf 21242383) (lf 218453) (lf 21242383) (lf 21242383)) (node (lf 7664330261) (lf 32241664028) (lf 7664330261) (lf 7664330261)) (node (lf 107089) (lf 67216956) (lf 107089) (lf 107089)) (node (lf 17074802255) (lf 8319477576945706) (lf 17074802255) (lf 17074802255))) (node (node (lf 41760395) (lf 26218093596) (lf 41760395) (lf 41760395)) (node (lf 31752761) (lf 13217510224942) (lf 31752761) (lf 31752761)) (node (lf 108231) (lf 17624970881032) (lf 108231) (lf 108231)) (node (lf 16808995429) (lf 34423760956) (lf 16808995429) (lf 16808995429))) (node (node (lf 12530342776454) (lf 8736601314180112) (lf 12530342776454) (lf 12530342776454)) (node (lf 17480567053470) (lf 8458018995867712) (lf 17480567053470) (lf 17480567053470)) (node (lf 48719) (lf 11289068849166) (lf 48719) (lf 48719)) (lf 33355323)))) (node (node (node (node (lf 3412485) (lf 34560400093) (lf 3412485) (lf 3412485)) (node (lf 14107824677) (lf 17336668045328) (lf 14107824677) (lf 14107824677)) (node (lf 5840188786643076100) (lf 14183080959048) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124651) (lf 11289873106964) (lf 124651) (lf 124651))) (node (node (lf 27552717451) (lf 197927) (lf 27552717451) (lf 27552717451)) (node (lf 32123999887) (lf 26862449692) (lf 32123999887) (lf 32123999887)) (node (lf 14649952781) (lf 28362962980) (lf 14649952781) (lf 14649952781)) (node (lf 8742248285049000) (lf 8390120394250276) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 39660179) (lf 202089) (lf 39660179) (lf 39660179)) (node (lf 24340417173) (lf 12528176360478) (lf 24340417173) (lf 24340417173)) (node (lf 32401366729) (lf 10188751906824) (lf 32401366729) (lf 32401366729)) (node (lf 8953355324476622) (lf 17623371272242) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 25443869) (lf 13426109218846) (lf 25443869) (lf 25443869)) (node (lf 16793237021) (lf 13218323922996) (lf 16793237021) (lf 16793237021)) (node (lf 56994505) (lf 11426238319628) (lf 56994505) (lf 56994505)) (lf 32943483573))) (node (node (node (lf 51718789) (lf 34560931519) (lf 51718789) (lf 51718789)) (node (lf 15490603) (lf 17475986537500) (lf 15490603) (lf 15490603)) (node (lf 8036632797480068) (lf 16520352677966) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342725) (lf 8597238751192084) (lf 64342725) (lf 64342725))) (node (node (lf 4866635143709728262) (lf 219447) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 29646377) (lf 17343110479900) (lf 29646377) (lf 29646377)) (node (lf 31867640517) (lf 28366633010) (lf 31867640517) (lf 31867640517)) (node (lf 121453) (lf 17618536269862) (lf 121453) (lf 121453))) (node (node (lf 28493292676) (lf 215971) (lf 28493292676) (lf 28493292676)) (node (lf 5586648824694721558) (lf 16513910226974) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 124627) (lf 8174200038640648) (lf 124627) (lf 124627)) (node (lf 12955629021876304) (lf 34411153464) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 25461265) (lf 27700019278) (lf 25461265) (lf 25461265)) (node (lf 8740695583) (lf 8950049110786102) (lf 8740695583) (lf 8740695583)) (node (lf 113355) (lf 18806239244) (lf 113355) (lf 113355)) (lf 64874167))) (node (node (node (lf 19145225) (lf 34560406257) (lf 19145225) (lf 19145225)) (node (lf 28595725) (lf 13767268129820) (lf 28595725) (lf 28595725)) (node (lf 10890807817) (lf 28355622920) (lf 10890807817) (lf 10890807817)) (node (lf 8671741968485542) (lf 11429460593700) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 6132957785691270) (lf 218441) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 5516420680164066322) (lf 17482160576540) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6020121941324106766) (lf 29985120316) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8882986311862476) (lf 16378081343530) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 14954005) (lf 217471) (lf 14954005) (lf 14954005)) (node (lf 16255315509) (lf 8458015774642216) (lf 16255315509) (lf 16255315509)) (node (lf 45639) (lf 14311925774344) (lf 45639) (lf 45639)) (node (lf 30729779) (lf 15970863194172) (lf 30729779) (lf 30729779))) (node (node (lf 5299825684777029154) (lf 14038120544272) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25954184863) (lf 16520352668730) (lf 25954184863) (lf 25954184863)) (node (lf 25475613) (lf 8317824282959884) (lf 25475613) (lf 25475613)) (lf 34559355625))) (node (node (node (lf 11279883) (lf 201993) (lf 11279883) (lf 11279883)) (node (lf 29122091) (lf 16516862994460) (lf 29122091) (lf 29122091)) (node (lf 7614145052117128) (lf 16795909023756) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31333388969) (lf 16789594468388) (lf 31333388969) (lf 31333388969))) (node (node (lf 21242381) (lf 217431) (lf 21242381) (lf 21242381)) (node (lf 15719492147) (lf 17074673999900) (lf 15719492147) (lf 15719492147)) (node (lf 10892384785) (lf 16383609986128) (lf 10892384785) (lf 10892384785)) (node (lf 6597710796860988462) (lf 17623906048042) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 16005645) (lf 25786598940) (lf 16005645) (lf 16005645)) (node (lf 8202774043) (lf 7472304398303278) (lf 8202774043) (lf 8202774043)) (node (lf 126687) (lf 5850795049756684) (lf 126687) (lf 126687)) (node (lf 16807930421) (lf 17623912863812) (lf 16807930421) (lf 16807930421))) (node (node (lf 15829952974470) (lf 7189176125509648) (lf 15829952974470) (lf 15829952974470)) (node (lf 33343) (lf 8458293873776704) (lf 33343) (lf 33343)) (node (lf 130783) (lf 8315213211259918) (lf 130783) (lf 130783)) (lf 66451179))))) (node (node (node (node (node (lf 71301) (lf 16807942717) (lf 71301) (lf 71301)) (node (lf 14103629349) (lf 12526297312272) (lf 14103629349) (lf 14103629349)) (node (lf 67207870) (lf 8880643780942912) (lf 67207870) (lf 67207870)) (node (lf 58981) (lf 13488094214158) (lf 58981) (lf 58981))) (node (node (lf 40705675) (lf 206095) (lf 40705675) (lf 40705675)) (node (lf 29122063) (lf 13218583964700) (lf 29122063) (lf 29122063)) (node (lf 104011) (lf 16385203297294) (lf 104011) (lf 104011)) (node (lf 33481411241) (lf 16239836559396) (lf 33481411241) (lf 33481411241))) (node (node (lf 28089589389) (lf 211297) (lf 28089589389) (lf 28089589389)) (node (lf 8202250773) (lf 17488603052060) (lf 8202250773) (lf 8202250773)) (node (lf 15187876425) (lf 5216926054750216) (lf 15187876425) (lf 15187876425)) (node (lf 34288819943) (lf 16791473516594) (lf 34288819943) (lf 34288819943))) (node (node (lf 5155429569463331854) (lf 27700010012) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5660817894048293914) (lf 14042152343598) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8670640303869078) (lf 8313701114325004) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34021435093) (lf 17623916009552) (lf 34021435093) (lf 34021435093)))) (node (node (node (lf 18094597) (lf 17626208786652) (lf 18094597) (lf 18094597)) (node (lf 14107824649) (lf 12528165338140) (lf 14107824649) (lf 14107824649)) (node (lf 27567426181) (lf 17069305282632) (lf 27567426181) (lf 27567426181)) (node (lf 27576901) (lf 8314939138657300) (lf 27576901) (lf 27576901))) (node (node (lf 27418237578) (lf 199979) (lf 27418237578) (lf 27418237578)) (node (lf 13080233331854) (lf 32241644572) (lf 13080233331854) (lf 13080233331854)) (node (lf 31864494795) (lf 16797525927972) (lf 31864494795) (lf 31864494795)) (node (lf 6525512327493358634) (lf 22295900198) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 47003283) (lf 209263) (lf 47003283) (lf 47003283)) (node (lf 32796664996) (lf 7050089782607902) (lf 32796664996) (lf 32796664996)) (node (lf 32401365649) (lf 11288262494216) (lf 32401365649) (lf 32401365649)) (node (lf 8953285932850350) (lf 31165806648) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 25443857) (lf 23379084846) (lf 25443857) (lf 25443857)) (node (lf 32801341) (lf 16516863017012) (lf 32801341) (lf 32801341)) (node (lf 47691) (lf 11701117277196) (lf 47691) (lf 47691)) (lf 8883330578753716))) (node (node (node (lf 18632199) (lf 9024756340350174) (lf 18632199) (lf 18632199)) (node (lf 61429386) (lf 13216704909340) (lf 61429386) (lf 61429386)) (node (lf 54366919) (lf 17345794850900) (lf 54366919) (lf 54366919)) (node (lf 29150759) (lf 34398564372) (lf 29150759) (lf 29150759))) (node (node (lf 23526186631) (lf 220475) (lf 23526186631) (lf 23526186631)) (node (lf 57897) (lf 26868748316) (lf 57897) (lf 57897)) (node (lf 7754883078391948) (lf 55343160) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32825965) (lf 22832771114) (lf 32825965) (lf 32825965))) (node (node (lf 15895) (lf 211325) (lf 15895) (lf 15895)) (node (lf 25683650215) (lf 11979762719784) (lf 25683650215) (lf 25683650215)) (node (lf 6128138514200037396) (lf 6907837511914504) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32409244369) (lf 34423760952) (lf 32409244369) (lf 32409244369))) (node (node (lf 13914661) (lf 33874049120) (lf 13914661) (lf 13914661)) (node (lf 8471211567) (lf 17341768319030) (lf 8471211567) (lf 8471211567)) (node (lf 108235) (lf 13075507345420) (lf 108235) (lf 108235)) (lf 127609))) (node (node (node (lf 27015844487) (lf 17695063011520) (lf 27015844487) (lf 27015844487)) (node (lf 55869) (lf 16516057685020) (lf 55869) (lf 55869)) (node (lf 5912387943877872648) (lf 15344344246284) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 15194165801) (lf 7330053738222628) (lf 15194165801) (lf 15194165801))) (node (node (lf 7259959083209862) (lf 216399) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32528492723) (lf 17344989535260) (lf 32528492723) (lf 32528492723)) (node (lf 27836386959) (lf 31703744060) (lf 27836386959) (lf 27836386959)) (node (lf 17349582637260) (lf 7331841249937450) (lf 17349582637260) (lf 17349582637260))) (node (node (lf 29193) (lf 13422884311056) (lf 29193) (lf 29193)) (node (lf 31748663) (lf 16515252404264) (lf 31748663) (lf 31748663)) (node (lf 60951) (lf 17617723096072) (lf 60951) (lf 60951)) (node (lf 65924851) (lf 16248963387452) (lf 65924851) (lf 65924851))) (node (node (lf 31050257063) (lf 17061789054992) (lf 31050257063) (lf 31050257063)) (node (lf 25683648159) (lf 33855422522) (lf 25683648159) (lf 25683648159)) (node (lf 24418845) (lf 8601223407130636) (lf 24418845) (lf 24418845)) (lf 17625670871256)))) (node (node (node (node (lf 75399) (lf 13378667731269692) (lf 75399) (lf 75399)) (node (lf 7661178377) (lf 13763247902736) (lf 7661178377) (lf 7661178377)) (node (lf 35395) (lf 17343110496320) (lf 35395) (lf 35395)) (node (lf 118501) (lf 16374323247118) (lf 118501) (lf 118501))) (node (node (lf 53302923) (lf 211229) (lf 53302923) (lf 53302923)) (node (lf 8468057615) (lf 14592978742300) (lf 8468057615) (lf 8468057615)) (node (lf 53843595) (lf 16246155302932) (lf 53843595) (lf 53843595)) (node (lf 32407655081) (lf 7331840444631076) (lf 32407655081) (lf 32407655081))) (node (node (lf 14313150027912) (lf 218465) (lf 14313150027912) (lf 14313150027912)) (node (lf 15718443541) (lf 11978410581022) (lf 15718443541) (lf 15718443541)) (node (lf 15192072777) (lf 9638996088840) (lf 15192072777) (lf 15192072777)) (node (lf 34288819887) (lf 16241715607602) (lf 34288819887) (lf 34288819887))) (node (node (lf 15281266963606) (lf 51167260) (lf 15281266963606) (lf 15281266963606)) (node (lf 17070651) (lf 17065815621678) (lf 17070651) (lf 17070651)) (node (lf 45653) (lf 11288800413708) (lf 45653) (lf 45653)) (node (lf 34022484661) (lf 17623922301032) (lf 34022484661) (lf 34022484661)))) (node (node (node (lf 39129733) (lf 13449173917031518) (lf 39129733) (lf 39129733)) (node (lf 31317117577) (lf 14039999593500) (lf 31317117577) (lf 31317117577)) (node (lf 30791801541) (lf 14595934693452) (lf 30791801541) (lf 30791801541)) (node (lf 62247653) (lf 8315214016566292) (lf 62247653) (lf 62247653))) (node (node (lf 6316368399) (lf 208177) (lf 6316368399) (lf 6316368399)) (node (lf 16380782791822) (lf 13769684058140) (lf 16380782791822) (lf 16380782791822)) (node (lf 31863445133) (lf 16246160021542) (lf 31863445133) (lf 31863445133)) (node (lf 62248619) (lf 13491315439654) (lf 62248619) (lf 62248619))) (node (node (lf 22297109) (lf 218023) (lf 22297109) (lf 22297109)) (node (lf 93751) (lf 8457464676646942) (lf 93751) (lf 93751)) (node (lf 16520780026000) (lf 8314800089090056) (lf 16520780026000) (lf 16520780026000)) (node (lf 29679213) (lf 67139640) (lf 29679213) (lf 29679213))) (node (node (lf 49693) (lf 26220216374) (lf 49693) (lf 49693)) (node (lf 32799261) (lf 13218583966774) (lf 32799261) (lf 32799261)) (node (lf 42523) (lf 8174475453420556) (lf 42523) (lf 42523)) (lf 31780407))) (node (node (node (lf 52236935) (lf 8989227831901374) (lf 52236935) (lf 52236935)) (node (lf 22029) (lf 16515252375580) (lf 22029) (lf 22029)) (node (lf 54365831) (lf 17349552955488) (lf 54365831) (lf 54365831)) (node (lf 61198023) (lf 34398566420) (lf 61198023) (lf 61198023))) (node (node (lf 27829019279) (lf 202053) (lf 27829019279) (lf 27829019279)) (node (lf 29655593) (lf 17481623703580) (lf 29655593) (lf 29655593)) (node (lf 8318658068973708) (lf 31730751544) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34020383467) (lf 16378081341482) (lf 34020383467) (lf 34020383467))) (node (node (lf 41758355) (lf 217469) (lf 41758355) (lf 41758355)) (node (lf 16930540709030) (lf 8738253802859560) (lf 16930540709030) (lf 16930540709030)) (node (lf 32941386389) (lf 17615038731272) (lf 32941386389) (lf 32941386389)) (node (lf 34557254353) (lf 16243326221372) (lf 34557254353) (lf 34557254353))) (node (node (lf 30648914085) (lf 10877012555792) (lf 30648914085) (lf 30648914085)) (node (lf 17062196783) (lf 17480549957690) (lf 17062196783) (lf 17062196783)) (node (lf 104091) (lf 16236615333900) (lf 104091) (lf 104091)) (lf 13237654830239800))) (node (node (node (lf 27022140041) (lf 199939) (lf 27022140041) (lf 27022140041)) (node (lf 28592653) (lf 12531118139420) (lf 28592653) (lf 28592653)) (node (lf 31327621829) (lf 15347297047564) (lf 31327621829) (lf 31327621829)) (node (lf 6489413298765205544) (lf 12254093272100) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 4464137) (lf 211285) (lf 4464137) (lf 4464137)) (node (lf 92725) (lf 17070915889180) (lf 92725) (lf 92725)) (node (lf 8389164252632206) (lf 32804497468) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17075330607) (lf 8177090820087850) (lf 17075330607) (lf 17075330607))) (node (node (lf 15482395) (lf 16518884679696) (lf 15482395) (lf 15482395)) (node (lf 16255314473) (lf 12530313882670) (lf 16255314473) (lf 16255314473)) (node (lf 111303) (lf 8319473013542920) (lf 111303) (lf 111303)) (node (lf 125557) (lf 16799258171452) (lf 125557) (lf 125557))) (node (node (lf 24607805063) (lf 6766276462525456) (lf 24607805063) (lf 24607805063)) (node (lf 13219822918814) (lf 7191381591232576) (lf 13219822918814) (lf 13219822918814)) (node (lf 66435789) (lf 5991532807596046) (lf 66435789) (lf 66435789)) (lf 128635)))) (node (node (node (node (lf 99987) (lf 34023009005) (lf 99987) (lf 99987)) (node (lf 10766857) (lf 14587881629712) (lf 10766857) (lf 10766857)) (node (lf 104131) (lf 14045642004552) (lf 104131) (lf 104131)) (node (lf 120551) (lf 17620140597262) (lf 120551) (lf 120551))) (node (node (lf 10342375949) (lf 210207) (lf 10342375949) (lf 10342375949)) (node (lf 32123999911) (lf 17341768297500) (lf 32123999911) (lf 32123999911)) (node (lf 105037) (lf 15347303339044) (lf 105037) (lf 105037)) (node (lf 8460291869348008) (lf 8317827504185380) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 27955370120) (lf 209251) (lf 27955370120) (lf 27955370120)) (node (lf 15717386773) (lf 12390737405982) (lf 15717386773) (lf 15717386773)) (node (lf 28105874121) (lf 9776435043336) (lf 28105874121) (lf 28105874121)) (node (lf 34288291503) (lf 8386961177345074) (lf 34288291503) (lf 34288291503))) (node (node (lf 15901) (lf 34142485532) (lf 15901) (lf 15901)) (node (lf 16793237045) (lf 13218315531316) (lf 16793237045) (lf 16793237045)) (node (lf 31765065) (lf 8174063136557068) (lf 31765065) (lf 31765065)) (lf 34021427925))) (node (node (node (lf 43326085) (lf 6885977045520137278) (lf 43326085) (lf 43326085)) (node (lf 31182900360) (lf 16513910193180) (lf 31182900360) (lf 31182900360)) (node (lf 7473132551373956) (lf 17482160586828) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64346853) (lf 12251946837012) (lf 64346853) (lf 64346853))) (node (node (lf 4865508142411944966) (lf 210231) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 57903) (lf 25795002396) (lf 57903) (lf 57903)) (node (lf 31867642573) (lf 15349989276714) (lf 31867642573) (lf 31867642573)) (node (lf 65918635) (lf 34403285030) (lf 65918635) (lf 65918635))) (node (node (lf 28635900563) (lf 211321) (lf 28635900563) (lf 28635900563)) (node (lf 8470687255) (lf 8458289310373918) (lf 8470687255) (lf 8470687255)) (node (lf 42515) (lf 11425701448712) (lf 42515) (lf 42515)) (node (lf 29678185) (lf 16793084132408) (lf 29678185) (lf 29678185))) (node (node (lf 33297) (lf 26222837824) (lf 33297) (lf 33297)) (node (lf 8740697631) (lf 13218592358454) (lf 8740697631) (lf 8740697631)) (node (lf 6237280849675981850) (lf 17615039779852) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 65400551))) (node (node (node (lf 52252295) (lf 34560930545) (lf 52252295) (lf 52252295)) (node (lf 28595749) (lf 12530312829980) (lf 28595749) (lf 28595749)) (node (lf 10890808901) (lf 17488603052128) (lf 10890808901) (lf 10890808901)) (node (lf 62770855) (lf 8388194101403668) (lf 62770855) (lf 62770855))) (node (node (lf 23529856647) (lf 213321) (lf 23529856647) (lf 23529856647)) (node (lf 7933291059) (lf 16520084232220) (lf 7933291059) (lf 7933291059)) (node (lf 14919441935) (lf 29981968444) (lf 14919441935) (lf 14919441935)) (node (lf 32408718029) (lf 14316489177130) (lf 32408718029) (lf 32408718029))) (node (node (lf 48049799) (lf 211867) (lf 48049799) (lf 48049799)) (node (lf 8739122741) (lf 8457466018824232) (lf 8739122741) (lf 8739122741)) (node (lf 8600134121530516) (lf 34395418632) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17624595028176) (lf 16244131530812) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 85543) (lf 12526286288912) (lf 85543) (lf 85543)) (node (lf 17062194719) (lf 17069305270330) (lf 17062194719) (lf 17062194719)) (node (lf 25475669) (lf 8316999649232908) (lf 25475669) (lf 25475669)) (lf 34559356661))) (node (node (node (lf 71179) (lf 220075) (lf 71179) (lf 71179)) (node (lf 12342823) (lf 14042952394780) (lf 12342823) (lf 12342823)) (node (lf 31329723081) (lf 29967284236) (lf 31329723081) (lf 31329723081)) (node (lf 32407670441) (lf 22027464740) (lf 32407670441) (lf 32407670441))) (node (node (lf 4463113) (lf 221525) (lf 4463113) (lf 4463113)) (node (lf 15718443571) (lf 33317503004) (lf 15718443571) (lf 15718443571)) (node (lf 10892384841) (lf 67223100) (lf 10892384841) (lf 10892384841)) (node (lf 17074789935) (lf 8600952555753514) (lf 17074789935) (lf 17074789935))) (node (node (lf 21247108234) (lf 26219669532) (lf 21247108234) (lf 21247108234)) (node (lf 31748649) (lf 23379080238) (lf 31748649) (lf 31748649)) (node (lf 126675) (lf 9776971914252) (lf 126675) (lf 126675)) (node (lf 16808995413) (lf 17620153180222) (lf 16808995413) (lf 16808995413))) (node (node (lf 15829952975015) (lf 8877338803584016) (lf 15829952975015) (lf 15829952975015)) (node (lf 17480430476446) (lf 8880231464079424) (lf 17480430476446) (lf 17480430476446)) (node (lf 65119) (lf 11426507803662) (lf 65119) (lf 65119)) (lf 32298555)))) (node (node (node (node (lf 5509637) (lf 34021432029) (lf 5509637) (lf 5509637)) (node (lf 14103628297) (lf 17474107523088) (lf 14103628297) (lf 14103628297)) (node (lf 5840189336398889988) (lf 8458432386473032) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120515) (lf 11289874155540) (lf 120515) (lf 120515))) (node (node (lf 27552717445) (lf 200999) (lf 27552717445) (lf 27552717445)) (node (lf 25681546895) (lf 27400369180) (lf 25681546895) (lf 25681546895)) (node (lf 5984586550283113540) (lf 29973575716) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 120427) (lf 8601226628356132) (lf 120427) (lf 120427))) (node (node (lf 40708755) (lf 207209) (lf 40708755) (lf 40708755)) (node (lf 32930883237) (lf 8949358694788126) (lf 32930883237) (lf 32930883237)) (node (lf 28105872017) (lf 8313700577454088) (lf 28105872017) (lf 28105872017)) (node (lf 8953355324476590) (lf 8601228507404338) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 15889) (lf 26213924894) (lf 15889) (lf 15889)) (node (lf 17070645) (lf 13768079740980) (lf 17070645) (lf 17070645)) (node (lf 65385173) (lf 11426239368204) (lf 65385173) (lf 65385173)) (lf 8883537143515348))) (node (node (node (lf 51726981) (lf 34560929519) (lf 51726981) (lf 51726981)) (node (lf 5372024291182003210) (lf 11979749609500) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 101959) (lf 17070110589006) (lf 101959) (lf 101959)) (node (lf 64342693) (lf 17616115622932) (lf 64342693) (lf 64342693))) (node (node (lf 21378702987) (lf 220471) (lf 21378702987) (lf 21378702987)) (node (lf 29655599) (lf 17480549957660) (lf 29655599) (lf 29655599)) (node (lf 29715958413) (lf 29977245746) (lf 29715958413) (lf 29715958413)) (node (lf 15195231821) (lf 8319477040074790) (lf 15195231821) (lf 15195231821))) (node (node (lf 28501420690) (lf 217465) (lf 28501420690) (lf 28501420690)) (node (lf 5588619561984091174) (lf 17063668138014) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 108179) (lf 8314937528044552) (lf 108179) (lf 108179)) (node (lf 32409246441) (lf 16245742149688) (lf 32409246441) (lf 32409246441))) (node (node (lf 20003) (lf 28505325652) (lf 20003) (lf 20003)) (node (lf 17062723127) (lf 14043226085430) (lf 17062723127) (lf 17062723127)) (node (lf 128733) (lf 13075507343372) (lf 128733) (lf 128733)) (lf 66973415))) (node (node (node (lf 9808650761) (lf 34560406209) (lf 9808650761) (lf 9808650761)) (node (lf 31269) (lf 14042147085340) (lf 31269) (lf 31269)) (node (lf 14112033289) (lf 29966235656) (lf 14112033289) (lf 14112033289)) (node (lf 119401) (lf 8174203796737060) (lf 119401) (lf 119401))) (node (node (lf 7258857692533894) (lf 211277) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 24609384083) (lf 14596199980060) (lf 24609384083) (lf 24609384083)) (node (lf 6020685853485732878) (lf 31193878588) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17349582640356) (lf 16790399776810) (lf 17349582640356) (lf 17349582640356))) (node (node (lf 14953993) (lf 219519) (lf 14953993) (lf 14953993)) (node (lf 17068599) (lf 14041347037224) (lf 17068599) (lf 17068599)) (node (lf 61017) (lf 15961199507464) (lf 61017) (lf 61017)) (node (lf 31254067) (lf 16245742149692) (lf 31254067) (lf 31254067))) (node (node (lf 5299825134215644166) (lf 14175560022032) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34276212407) (lf 17070110579770) (lf 34276212407) (lf 34276212407)) (node (lf 24422989) (lf 17620140072972) (lf 24422989) (lf 24422989)) (lf 34559355609))) (node (node (node (lf 37558923) (lf 206089) (lf 37558923) (lf 37558923)) (node (lf 16539175) (lf 17066620905500) (lf 16539175) (lf 16539175)) (node (lf 8177095005538440) (lf 34415122444) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33483510501) (lf 34402758692) (lf 33483510501) (lf 33483510501))) (node (node (lf 8713) (lf 218455) (lf 8713) (lf 8713)) (node (lf 7126927893) (lf 17349552955420) (lf 7126927893) (lf 7126927893)) (node (lf 13040393801) (lf 16386402865235) (lf 13040393801) (lf 13040393801)) (node (lf 6597710796859939886) (lf 23906512946) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 8194894349) (lf 25787400220) (lf 8194894349) (lf 8194894349)) (node (lf 8471209515) (lf 13217518616622) (lf 8471209515) (lf 8471209515)) (node (lf 114327) (lf 5991532539160588) (lf 114327) (lf 114327)) (node (lf 6705727163172169780) (lf 8319482677219408) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 86569) (lf 11564224630800) (lf 86569) (lf 86569)) (node (lf 33341) (lf 8880506341988416) (lf 33341) (lf 33341)) (node (lf 114335) (lf 8596688190067726) (lf 114335) (lf 114335)) (lf 66975475))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26d8d7a243611f2ff888e28fa11d882c6ca881cf5e3e960772ff87d681d620304f80312a3ca662a361ff244894587ec8822334aaf2cf8aad816e05a41161f7428a1f33da8fcd87bc07609e50e7193a1e61944007001920a43961eb3178c45879c0760e851eb48891e9472d2ae47261e30168141870c7aa87061df8349251876cfc6848a0a5497cbfa4974aaf29c8aad2a9ca722a9608329ca081497d0a63879095496d25e49661d72f78db241061d33328fa5873cbfa4288f6a4244aaf3c68aad872d16e48361c72f7904d870c3b21a261bf28e9f5986ecbde41452933e8869f1a7929186dcb362f48a660978eee2a4a18b8628fa1864ca66097a19186ce1ae1948f163ce8c4586bc27209b803186accc623361a72f69051868c9162e9469f4a592711a6c69a2c2869d867cfe63bc872e406619b42d880d858cf822fe90aa8586197299a1933bb8a91863c18e08a60e32e08b72838618b3379271861d0c220660b73d6a0b5860c68285fc70e45ca17b4a5918545bd2ae45b6177389a16985ce0d249b616f22091f34ab91f22b4616b3dd8f7e31161674ae91cf49791cd858cff2424615f3cd8bda4125f373d786ba7cd5f5316b9f51856cb2e3318fa5855cb222878c05854c19a7d7614f3fd9049852ca42278614731a839d825e0964aa60872ff87ba82180920c960872ff87ba839a0860b980312abcbda2ab61430679f5d45dd27a45d613f485911749e911584ecf6e3d98c4584dd2964a4901d84ccbfa1f290922e8831d84bd0023ff8c4584ac06a09da1270098151848ca7a3ff8ed9458ca72458611f06689d9846ca722f58aad845ca722ab4aa72118aa5844ca36245898d843cc5e36f490f2438999842ca722a9521f488921d816cbde3548e7e816610709085c9840cbfa1f68e1e42660a733fa0a583fce2638b8c4583ecf0a3c98c4583dd0b283cc7ca20360ef3808e0e31160eb1ad8681839cbfe1eea0e30aa831d837c2ea05f831945fd19645f60db2d08d163f560d7483a0d34ab92a9833cbde36c904d832cbee3d887ae41860c71e39e31830d2964a460bb4a6a0ba2a451e7479901a49e929982fc5ae18c60bb49e91e582dcbee3f8a09a418a0b34a4a0af4a592b182acc964235f637d89291829cf6a2fe8ce63119002380908d828ca723c891e231151234a59121827d21e4889281826cfe240660974ab911d824cf6a823cf2a822cb3e3f360870ba831d820cbd62118aa981fc10614b8e4944ec0c644e928643c4cb332d8cb22c3607b35a8e3d81dcf82424600732da00581cc09a0fc606f01a8151446d222446606b0418141819c06a7cb8141818cc5e34a605f3188d29816cc5e370605731b8dc9055c11a2e9414f053800e05560532d08b0d813c0a60fe604b31e8f411f7c3161f753ff4e8835e4ff60473258e3d190c2421909f81810cf7280fcb423488fd180ecba67cb895a0546037054a03325789862e9602f224890580ad44a809c34653d6023090a01f01a8275806cc9a3116017225803120fc81e2a1883d804cc2e30e83fa00785d9803c01a00983fa30c85d9802cb3a2c3600702b83f5800ceca1734fdb15083f93f2cfca2b88fd97ffd15a48ed26a48e5ffb3548dbd7d0ccae0299f417fdcc3a1755ff32f790497fbcd6a1215feb42f88097f9c52a029848a7f8cc2e0fe50df43780057f7cc7636f5adb041848d688daba132849a1339a226a49ada7f6c1067e55fd73998cd57f4cd6e2e95faf7eb85a521ec8262608879210c81e3168a86210505725e89562e950474118b7e41552672098879492c0ae2c351a33258d2d3bfc81e2108efe468924a4995fcf31d9fcb35783a27f1c00e1235fc301b83997e9c0a60fc522f0fa83ee0069fa5450d28644e50e3438914143acc1a43a922d7efc06e0ea5fbb01d9fb731f83a97eccd563568ba57ebd13a4a191557eac2ae1aa514f4a2914d7e9cc2e12245b708c85b57e8c82601f8c8221c5f9f42190d57e6c82601f8c8221d5f97357848d458cb3e2ac499f4a29161264c99e2de89917e4c91e265519f49a919d7e3c07e32083a17e2c06e0505f8735c811e1235f833b285d57dfcc7e3b285d6373c0120ea4dc73718c223735f7b0e0808a14483bd44bd2ae44b5a8b3258d25072cc6634941c7071801a0725a770218c8a0ef5a6b69d9a6a13f9a8969dc4ee13c9a757ddc1127dccd5e1245f6f49f91b749791b534ecea234dcd3a3078d357d6cbf67d648e714b8701234c8e62348b0d1c0cd6a39046fb1c086fa7635f6b7d1832a242c2ea00c48ff2428ade23f51e33598d622e94ce34848cdf4a591e1302cce23028cdd7d9c2ea0485f634a59211474c92627950ef43b91d17d7cbf6223891628b89d97d6c88e2785f572458989392cd6a1244e473928c2e3915f530b6872a1c35f4f046848d475d19a4a291d57d2cc863528df57d1c29e0b983297d0c5460fe5f3f3188d257cecda636d8c451d2c74a1c795497cdc5ae1a05f332cd86ce3e85f2f040810a2e95f2b01d83a9) (ReplayFast.packedGroup 6 0x902d0c6836640738689d5900c7c638d90998f9d092426a3e68ffcfd64008ffe3258c6231163331e7a3318fec11212263f70f18465344ccfa3448c458fcc3ca11863ef31b8d5231163eb0f1846d8f9d0b287c63e33488fd58f7c7be84b90918f6cc7221c63d72298b0d8f4d1124a063cf3d8a3cb46a92b54a9cc323d0518f46392a58f1cec63d063c303f81418efc6ba3e863bb22389d58edcb62251470314e8701896cdaa89663b33d98ed921bc07221b63af2e789958eacd1a88363a701c8c7a21d63a3220a1498e7cd1a3f562b32eb8b1628288368ac639b06480318e5cd1a3f241af21d8c7226541a306881ae00c6393334a2097d5ca327d5638f42b8f6a3f5638b4288ff28e1cf6a42362a73d8a2a58e0cd0e311637f32092658ded1ce4864f9b32f8f998ddcd52370637302684658dbc8323b7a1098dac7d60c763671b88fa18d8c07221c635f2fb82923d891124af905d859c9b6859905d8d6d27611c635703f81498d4cb0a0c7634f2f082663be8a918d2c2aa3e087d61a863472e689998d0c3d63e18cb98cfcf821f5909d8c9cf5a8c9633b007827544dd1ce44d633788b8ba58cccdde419632f3f8905d8cacace3e86327376905d8c8cb023f5631f01a81418c6c91a31163171f3a2898c4df3a24689898c3cf7a1708ed98c2cb624174ad32b491b62336307311892238189d588ecb361b8a2398b4cf5a3f891aa44492b64a692828b463033f8a2ff3d6905d832e0ca85c9f318bec02609d62f730c8f3d094c2a209462f300680e58bbcfea8bacf5a2fc49d347889d224a62071b3a2058b9c91e26349bb22089b98b8d1fa48d62df31b8dbd8b6c0de347822e08a88fe01ca2d703f815146fc2ae46f62d34178f9a4048dd232f8d7a3aa62cf01c8151338cce22a262cb0378b42348a2798b1c3222c28ba242762c385989b56aac2c26aa62bf45b9f358aec9c285990658adc7da87362b32a38cde4848c0543bc9b639e90ee49862af0a780318aacf5a8a9cfe22fc60a32d08d228288901094c5be0944f5324589d53d1cf523098f458a8c29e094629f32b83f98a3c7ce8a3629b3e090918a5cc6621c62932f48fe61ce90198a3c3c6157628b0f186a97eac3d27ea625f0418151894cd6a123624f01f8c820ea62373fc908d870e25e423614b24489b5829cd22241a0a32c08fd1821e10a845827221c5f6b24589d969dcdde1ea90694abc3c61a652972538ba54a2cd2223f52873dc8fd149ec88e23d527701780662aa409f0278b0d49ac85e84251bf0a8803124fc93e26d91ca46f524f402a251243cbea24352473c1a0a1490cbb688d522b0aaa0853bfcc5a3bf52272ff9f69488cf62870520b42ba0a5481c62a89351972fda14916dc38616d50631099a750edc37e0ed45bb0e185b90efc37e0ef43bb0df83b911fc38211f483b207883926ecbea26e4a932998a912a2ca662a24c072f98c052fccbee418430f2fc830d419cbee419505f2fb905d41bcbee41b49c72fa89c5270cbea27049b72fa89b526fcbea26f518f465918d444d2224445127488912546ed22246e50fb49a90f947ed28a47e50df4a290dd466d28a46651ab49e91a908dd27a08d520349e9275459d27a4594d4f4a58d4d47dd29647d51c34a591c12dbd2ae2db51834ab9181464d19249351ff4649241469d192469488b4828889443d20a44350ff48290fd306d28630651074a19105353d2463534c1b4898c1947ed22a3064b6f4808b6d47dd2062db4ad347e8ad146ad1f62b4511347f8ad1222d1aa222423744482350f0c37e0f061572f9a1552a9cb3a2f58aa541acbee41a5f333d79f3182acbfa82a525f3fc925d210c0522105f7f18f9f7d239ccae23951d32fd91d121ac82621a487720988753b6ca7a3b6425329f82512adca722ad4aab29c8aa92acca722ac492b20b892921bc82621b48732098871276cbf627648a720a88a5277cbf627749d72fd89d5278cbf627849e72fd89e5427cbfa427508f2fe908d425cbfa42543272ff83250c6cbfe0c6431f2ff831d424cbfa424509b2fe9099873cff287361631efa161848cf768485f472ff9f458a1d0023ff8e0e829a0fa3f262830aa87ce0cacbfe0ca5e777a18a8679d627f2248b0d89ec88e28f890589dc91224f62733458fc50c8cbfe0c8626f85c8fa189aca4a23e626730c8d29898c2921a260ab3dfa0a9897cf2e3c3a0ed896cd9e85a62572fd888e2c362534168fe2434901a3458ede3f4624f187862e73b60df2ffa0dd82ecefa82e51c748891c582eca662f4875a82e624b47a92a1891cc6a34b60bb406826a82e624305f818a00c61932cd8bd286462372c9a23588fc6ca3d78fa188ecf5a3f88bd21d68ef288dd292406623327fa1f988bcffa3fd8c4588aca3626262272e08ba241451b349e91b1888cdaa888512b4659129888cd9e311621f3fc87da497621b3e9926e4aad2ae2fb92aa41862173c78fcd82bcfea2fb87963d89061461e0ae46162133fa87967d4620f3c78fc9243ce7a)) (q (ReplayFast.packedGroup 6 0x7366b702285229ab66b31e496f59abcc8e0ef561b2fe8bfe58641bf03f81bd9aad6120ce96a99a9c08a32283bd43ed0fa45666a347f91499a7c09206f669b0cb834652666975268346510669332b9fa519fc60e1859d1519ec67e2b386799a3cb4203a668b1938aa21926687044852a12248737e888720198471238c8e27e85c6b9a19c6a1889cdd9a1c5f617c9c3985fc7c285f621742fa215616cdee419583f016820a8d5583360f983227f985960aca1660a668327d8a0260b582b2818a1e60a583f27c8a0a60f667f3548db999ecb3e2f68f1a8424e13384889a27566772f5891628c8dae99cc85e262666f0699f658cdcbde8cd666b23a8c660198875999cb2227f8c05998c23e0438031997cb22996cbb630163333faa331995c2aa1ee8325994ca063768aba4178abe2b28c068de89b52aed2ba4af91ce48789b62ae8c05993cb2228792a9992c06631988ea21c6647357a64331d8dc198fc06e054663b0d7947998de63659f832e57b66370d1835e51c66331ad978995dcf5a95d662f98b9cf272f841e696662f98b840610d9a7998bdaa61029d514b3d2ce0dc9341499cbda2f7926598acc7231e9045691c432106844a69166277349db21259d09734c49a12f9cd1907cd6a9075b2f6cb9d0a1309b996cbc4ca12f9b2d988cbde36d904d987c65a986c24217665ef986a5ee6d384ae6c765ef12ea5ed986db9e74384aa76d44d798684b21359cd5986db621299b31985c00e0098279984c00a0078279983cb26285997d982c02a00581516dfdd9279084b26df66074e28cc64dc6603018a5ff31d83a197ed3864dc8a024de65f731f839d97cdd061309b9597bc4de73165eb35a9ad9765ca8676565e76cd84d275065e37d38ba5653d94e3e965df53f955216b9529976c35e52b65d77cba55205065d3501835653265cf42a8815972c02e85a65c731d839d970c06a0a04f8b3268f8996fc35e4bc65ab2c1829e0a9a5aa27665bb2ec8c0596dc7ca89065b32ec8a1630165af2ec8a0a30165ab0698031969cede2a962e38b88cd9968c0762ad659f01d807e2aa61c3211a4b11a1d04e87090490e1c37e0e18685966cb5a26d65972d889b5964c3262e78b06279658f31b8f41961e10a961a115962e1168428242961c07a09d65832948d1e241657f0f38cb995ecfe295dcfa285c905d95cce1e42690962b88f7e2df8aaa8458c7a84b656f7d1a56a0ca92262e7889e276656b2c182a6276a5672498031958cb9e0ca60832cea081957cb3a241655b30b8d25955d0b683c655301a80722aa62c337b8882244a2c241b6243944a241870cff2896a1c1953c3ca1536243890890b94483260c882a6242654b85a9099951c1820638031950c0d6032803194fc06e923653b3f9901994dc0fe0706533260822d85dd09285d909594bc0de08a652b28192a9949cfea4aa65232e68989947cae62c18901946c89e06489d9945c34651264b3037a4b191de0ae45fa475944c2e60a7831d8a8c2e68a85f370b7872e3f99f35943cfa21a79021942c35650d650733680c648fd0fe48f62db294a2d9884e212461a0ad940c2e62e964ff2728a5993ec91226f64f704d9b0993cc356503c35e50364ef0d5835e50b64eb09a9c998abc2a68ab617f06583217cdc5ae1e4a17e7cd64e73d78f5a54c64e31f081960c964df2b88ae684c63d38f48fa5936cb822df87ca8d4a4d71f2909185bcbea85b64d33878ea52b4cbea2208ad1933cfe6362901d932c1b60c85f370a69f35931cc3a370513705a91360c35f371e49f35930cbb64a45dcb1e3847a77264bf400909d92ec53a12064b7366901d45ad16a82f64b33478a5223f52933bc929192bcef23bb97495b7d6de12584c212f9b4d5b7d6de6c684ca73164ab12584c612f9db55b7c49e1269b1d586e4aa58687b21e79631586d61a1e896dd92ae4a61e587ae58764a71e9878e1ea9649928c19e08a649f85c8fa5835d06a23be0d630148d723b88d62c34c9f3278c9a2c3649392489d9926cbae2a464972ca9889924c54a275648b922967990dcc6290d641390482d14aad2aa301648f31d83a9922c33e50c64870668319920d40a0cf962d91fcbfe2fe87ed91ee24a826626f3bca09f3f8a26e2fc59874878c0565fcfa2653e09e30159333d68f5e5e452c3003848947ad1ea678993e180997d47ad1ea661862664c51eb17e85f2653517f45f92c145ad1ea45a64771e59f3582fc72e82f64737cca46f85ca0ad91ae0d282b52934a4a19d919d0924258f76896a0ee918cf32411645f38790997d5cdb27d5645b82c8bf1915ce1e42552ab4aa920d0a1cbde36c898909fc286004827d914e37a270644f3bb8fa1912cb4234588f58a1cf6a424a286426644700380e5910c7b6202643f377906990ec11200c5fe70449fe590dcc5e411643306d89e590bcfe282e642b3579fdd44dd13627064273fa879e2fc64234809f31907c106122641b28c89dd905c82e2e9641302d88fd8d9cef28d9640f31f8f3d) (ReplayFast.packedGroup 6 0xa34cc2230e8f3d68fc2c60b39a3da33c68e176469b1a686aa0a885d5a32cf8242668c73f98fe25f468c39eaa2a9a2fcada2e968bb2fe9f860418ba6400848da2dc3c615368b33b2a83da2bcc6e31c8ab56aadaaa72168ab1ef8805610cb1a2cb9841a29c91227c8dee2ae9069225c89624168a33578485a27c9f296e639b42d8819061c1868e6689b31f83a5a25e8961e887b25bb68975f4879a5c9626f3d6a26d908e4224a6689329089dda23cc6e3cf688b1b38f5e48091767cc86823b785aa194688777084be73668833fc904da1fce22a1ec19e27768772fd888e8026873044855d06cc1b200c641320c8a8690463738dc84714f6c3724f6683ba0e928da1bc89232e686b1e792a9a19cfe6a1663738dc80e5a09e82677a68631e8a2eda17c7be866685b1cda4b5a15deca77984b67c367eb28ea7e9a14c9f2602684f1f2819a0c8684b1f290c9a11cfe24aa6843223a7498efcf5e8ef4ce328288363388c05a0fcc7e3d0667f27789e62238a6136ee67e92f8db9a0ee0d28aa683728292a9a0ccef62a4682f1f1a5cd5d9c47a1c4563f31f90511dec69e3e7476f1de876e5d9563358c963e59264fb1d18ef240663b7378a4f947ecb528ed4d873bc8d8a4054d7f3618d7e47e50131a79011a0accee341a12da09dd9a3e49df5a08c48e30883a9a07c82a29d8b0da06e7fa27c9585a05d2c60de931da04cbfa29c8bda3fc9f2d9fec9ee28295c19b3c34a9b35f1b06383de9fe5def7c684a277b680f134849e775680b3088c2e34c675b225a759410e5c60e78c7e410680720087fe797680320087fa1ff9e419ffde8e7238a8679e67fb22580b158fc76e58f5e377799e361bd9ec99fdca662ef91f59fcd31200c67ef4bc80313e7cf9e2af8fa99face228ee67e7834a7c59f8c65a1928eca17653374cd80319f7cf5a3fa8dda85967db1dc876654c67d70aa87ce0c949e30678e36278652f294a52d9f4cb9e0c6563f1d9877258f67cf0db83764f167cb06380ca086657b3d6a579933cbca9334aff1ed8afd9b2c77e9b2583360a98319a0ca069a05a773d89a75925c29e0c6467f187867d8eacb3692562072cda20529bd0ba8ea423729b8235222c8222225a472eb9a4599bc92699b663f041a63d8dac2aa8da634f2c7a34d3b4ced230e8c323908ed64275fbb1919fb99f1cfea1dca2e9965cdda9659065959c9e2277889e95967c33df8f7684ba0ee425600b29ca009862ceee8628a89274c9fe22089b5045cba604589d124fc91224f67bf196864a3b28f3d9eede961fd9e4924ede526de893a79167b72798a559ecdde21269ebd9ebd0c620651e73be91e5661d9864a851e74798a919ead2b283090119e9e6d68aa67a31ed855d9e7d0b27c0c7c62055eff7bf8e5e7c065273d6a5259e6ce3e279660f2eca60d981e6064e167670d1a7659e5cd1a11b67930cb933d9e3c3564b6678b005802a05081520a1ca4e0a167870d5931d136c38a97b84da1354287209882e0a1677b290a7799e0c82620b8bde36c89999dfdb821289b499dec82e20aa405912c82620aa4499ddcb3e2aa67730d793018f8cb428f8676f0d6931d9d9c32e4c7674b0618926276662f42ba385691cb163014b6b28e92791c2da4698b47071c28b6a1c1638333da3818ffcc963588c45408d09a8ff9091405d0162d4902192ec11292e4aff0f18afd91bcb3691ba20564fd8d66529fda64bd93e65a84be64b593f126993d9bfc01a05066f73188fba34c594b9d284be133994921ec07231c8879929d4165fd8a125f94e0b3858e0a31159e32599fa166bd91a6788a8666b562b9bfa6f5586cbfa2ff961a58aa766929879a5d9676b2fd8bfe073c00a00381cd058c1625c467672fe8bfe58aa4a6586963d9d8c482121800e9d0675f0419f71418c2163aa437f0df90619d6c3ca02c675702680e19d4c216050674f1238c3e00c593f125993d9d2d9d2131993d9d1c06e97f674330883a165bc4ce126996d9cfc106120673b31a99f301b83a165bd9f27f6996d9cdcca20fb58d79cd98ee12f98d59cdc4c2132993d9cccc6a117a72f01883a19bcc45a9bc672b30b8dc19c9c34e55b67231538cae38e671f54795461e595e5633c2fa0bd98cd9c6d2e20d1931d9c5ccae0fd67130cb96819c3ce96818670b1ed88059c1c35e59666f79bd832e0d1956d9c0cc360f980319bfc7fe20099919bec09a02485559bdcbfe596835e51566c79b196615d7c7a25d766f3328a6ef02683f59bad4760d195f19b9ccae0fb4aff2be8afe1aa66b302983e95b9c7b25e7562b2fe8bfe586962a9ac96e59b8c346511590f02683e9640d90264366df32883f19b6cb722b6863a18fa1159b5c76220166d30da83624f866cf51a837a4e7434b0d283360d493c558cc78a1df877258c56b71e896b59b2c7ae1e596419abc0869ab66c71e4979d9b0ccae0fc66bf19a83b99aec366596590f65d84f664359533998c8633659032fd8bfe13a84fa141850e654990202980fe073453f029853e))) (q (q (ReplayFast.packedGroup 6 0x1235cfb73e9ce6789860a7835cfb73e9d161799e5973ec5e217c9cf9ab8de521999e1dab7d1ca83489bd203c7ba20363e71ef8f8242c8b3e8f96adb02285020ef6ad7026845203a6ad373c841a72d6acf13184be1309b9d6c7eace1339b1dab3db321329d0dab2ccb28f56ac73d88689ab0cd6e121527b28b9279aafc23e09d49c33e0909d26fc9c226f8aca8c26a3b2c18319a5fce22a915ff77fd848d70edc82722862670e426b09a87526c264c32c9a4c1903e40e19468eb84ba97d342cd0a33ca12d9d6cbb6a6a526b3c88b3e49a63b7034a75958cc9f68ed476f1db96319f3c35a9f364571f1a455926cb1692664972c5aa39610cb2661060130b9a49535ccd72a3a600f1a38526803a01212462d32fba2d1975ca7297562c327ba2c195ac29e95a628742ba2858f7cf828f75f6b7da898daaec3c61a66ab73ac89663a96ab32468d75aabc63e3b28f4d8c8cade8c86aab3a88e962646aa733c889223d6aa31b486b65dd6a9f387a62daa6cdd2a916a9731f8f4daa4c7568365b1f1349b1daa3cd5e36f6a8b7eea8fe41469937eda9920ea6a8720b88262666a833f8901da9fcd1a11c6a1f38daa45602c89a27652231b192215faea1e60297e9a87ca1ea876a7b8e08471625cbb62eb9895915d0b691560db363901d493e0da2d0924da9dcb3e8466a7334588fda9bc02200a882a06e89d9a9ad0c620268332c9a83174cc4be74c6a672c186a9278ca3e278684328fa84133acd0233a6a632eda19d33accea3116a5f24781213cce9da3c48c463cca9d9905ca769056a5b217a12d906ce1a906640f9038649a95ccc639e6a537b784a276f6a4f2eda099a92cdb22918989a91c19ea90ca36a8fc91627768332eba831a8ecbae2a26a3729f8a7a17669ab3f98d8ea6a641b245a419868cbf686852372188aa906cc97625789d506ac1aa06c48cf336883a466923502fc0be2336a332458a2e8ee6a2f3e087be42664072458a329016a2b290a405a89ccea23f580b2879809a88c7325e569f7a7d92b1a87ca065f86a1b2268b0da29cbb2a296853285a851a85cfea8866a13332a209a83cdda55960cf3fc90a68336a0b7cb81518c4cbde29280de2a988463c388fe33ea3123446a0720ca2759f0e7c24246a032188ab5a7fc91694669fb2878a165f769f785e8711602c9fe60269f301d8281a7bc9ea08969eb02d846da79c3d202c69e34649149886cf5a88669df01d8399a76e30ea75df3a414476f1e2876da74cd1e43569cf105a6ad278c88e2785f1b03382ae7c661a73cda1a5875d0a63fca1d5a72c19e3889195486d1b648648c72319f6f7dba159a71e95a49ca0c236169c302983f5a16e0c2a1669bf31c8c6e84263bf3bca3bd8f4c06a09e5f6b31c8dbd611c3460cb984561dcb361b38f5e8f458470d0956d5eeca367da57071e697055eacc2e36f57a35e88a1e27f97b95e8d7a228197a960dd83628789fe61d58376118a0660d69bb3579f4da6dcd8e7b769b3487a665a6bcd7a134a77da61c756a6169ab1cd901d479cbc247969a7292884626369a33c5a30da67c09200c644f2c6a44da66c72255263932cba391146ca4e08b447f146847d06bc1ae263674301b81069d08489a65ca4e26469932178ab5a63cf163b6698b2458a3626569873639015a60c0de08b63a327ba3a1a5fe0fea5447d30f18f821f486a9865cbc2865697b0d495f1805c8462cea01603388f9a5dc84623f69732cb8cc62208a668f4696f03f822d65fcb2665f696b387a9511d0c742555604b2aaa04a84569672948eb58cacac28ca4fab3318b2e4808faa2b2a159a56c6dea56575f1eb975d92be96292b975589fcf8689f6963177a4ae3bd988da57cf323c48c4579ec83679e60ab82a8d25a56ccca3e7695735c89298cad2028ca636f331a205805c82a8054fab48091b23eaa36e23169533e087d2427694f3e087d2917694b0f184612b1cac647d69473478ea9479c26647969431259d195e7cfe23f9979da4fcc5e34968672f2a865167e93e5c6859e5a3693f15c857e5b367bf1968c6e9ef693b3bb90199f2c5665a3418f06383ca9f29fda15569373cc8f1283f40070019145a4cc8a232e5f5b28f9f59a4bc0de2414b6f24491ca2db8ac6852692b08b89ca08652a730792a5a49de5a1889cf971adc6a73b9dfe17f9c81a48cc2a3108f41a47c3fa2268cae279691b32b846da45ccb20fd691330a8c36349690f3278d259e6cc3620a8c3e20ba799a42c6ca5ca47a75e487a65c9662b14984658dfc07e8df486b98a8869a41cc2230b8d29767dd9e1269e55a40c0de11b68ff01da48d987e61e19368fb3088c26401649f3d6a2ea332a49da3dc3ea0fb80aa32c68f37b784be74f68ef2cd828e0b468eb0478491931cc2693168e77e18ba5750c4be75063f3032a3f16aadaaa1e887925e45aab5f487ae5d85a3f68f9aa9a38cae22b986a5a37c81a20187be4326297237a295865cb1a86568db3b19005a35cc2230e8f41a30cfe2a30629b1efa299) (ReplayFast.packedGroup 6 0x52c488b85487ca1f094ba976a49e1d8835e53686ce0a48bb62c98f5e3e38be68aa8fe24ada21a4aa92024459176a228fa21a282563ba8c8a0b488c2109837e021914645291fe3368e5228190ca22299a246a61531f0a49eb1254bb92787c252eac49534c4ba0c054bb1f287c2206ac462ca8bb697687c21d88f623f8a2a64aa92be0d7921e53490c6533a64e96c8a0652e94be85494c1b12c35e535649f2b087c2861a49eb1287c21f2ac462c9a5da3d787c21d8835e52c94ce0a486ce3faa0ae88692b632f8cc645d94bab0d8689927e1862b0a49db11c35e536649f97687c21f28762b12a49eb116c4b0d794d1b11c35e51f649f2c986ca0d794b253694ce3faa49d976c7ba1f0a5d968eec4272082ce68e6c430b182c26a86c3f01880e9b0ecbde8686c370eba901b0ccdda8526c2f1e5ac15b0acd1a3ad6c173d8ac1682b6c270c68b9e8476c234ae91ce8e86c1f331a2198e7cf728e76c1b2e78989b05d17e83ac29216ba0e92b1cdda2b1a2fdb04c31e0c681961f84ac79f78ac64ac612701aa12609e63170aa8f728c568cb1f5a8c9ab2e59e7ed524b492aac9b03ca7e9406c0b3dc8b0d7d5cbde7d54d772df8d75339cf6e3398fd58fbcf6e3d98eb68fb8eb187cc2924885ff33fd9ff293150231f2a4de408a1f1b01ce0235d63df1efa8ca383a3ddb00c02200b82b2a07516b3be82668d386b645a6bff2cf8fd5afecf6a2d08d0a3f56bf710c9d51afce92669c6bef2928995afacbfa9b9a8f62e4a3858d4c7ca915a1022e8a351af9c3ee9b98f7e88d6be30c983222c28ba2935641700a802e0bba415af7ca3a8ee4d3330c8d31a0cc266a0c46872f68ff21a16bdb3178e7e36f6bd702088be031923e3026bd305b910e45166a325aa29580ec07280e4513319a361108cc8a108808a1448cd57decc8a336a6a27de483f014883d0f0c08632284260f06bcf2f5a5a1af2cc3a3726bc70689225af0df8e2ac62bb220a2b9aefc35a53d65a301fa5a1aeee36a2e8a33daedc1969f56bb38ab8b0d8aecdee8ae6baf3fa90659c9e72669161db3daa1d9827ceee3d6a09d92dcbd21d7a4b5aeae66637b920e472a0d28c2e30a27457871e79765549d7865496ba7065a242954927608657870d79785ae8cf2aa9d6b83348ab81ae7cf6a80f6b9b2e88319845e1ae8456b972f68ba5ae4c79eae3d2b2ae2e17a5d96b171349ac1a69cbb227cab15805eb862e78b82292a082a69823eaaf813a805a1adae1cb9e2e08a4a213813e263506f1e78dee3fa906dae0cb422416b7f18ea105aded3f25a3836651f5dcf2368d2d335c3be9a88cd56a4ddce22f9a91addcbd62118989adcc7da06d909e2e68ba22798b060ca694f42da94d978c1a214ca51193ec0a614a83e98cadf86357a5e18afc5ae1ad85ce77f4ac342f88191d1cfe63bc87461b585ae3d7a32a2d5a4fa4a4928e2b0a2bd8cacf5e1c3a1828ca91895eacc1e5ea6b6fa34a2dd814c9763714d2b34b8d2a3dca051731e4aa74384a27316b6b066a655892ceee8a4a24a8656b6783694c9ad8c2ea0c66b5f00485d9ad6c7ba1766b577ba8f927b5692710d841e72e5c3b25d814d481dc3a481a925737c62673745fb17e9cf9180c60217b861a738460373b860277f6b530cb9625918cdaa9184e07381a3b9ad3c50637d614b472a0d28528aca4176b4b3dc86a1836cbd21d7a0d9883d0be8836b4782ca4cd50bc6ce856513722091354f0d3c250b480b1f08809461c79eac991869096b434acab3f85eab25aceeaee8556b371f08805acccb22282a8667d8df6296e6b2f1ee88054f0c35e4f06b2b1f288055d9c2da1cc9765ac9cfe61cd9765ac8cfe61ce82da1c36b1737b89122ae9859ab7e076a85cba28da68af02b83f1930cf5e9306727ab7920d9b4de2a74685e679744af12b9dc19b3e16a88d66bb36b8c4597bcf263178fc9801c2aa0c75e271e7aa15739cf6a4265c7ba2b8ab684589822cea3616c6d0861528e454f7c52a3289fa5396cc6621d462f24c88ba20e462b39689ae28a462332885ff80183f602a8b0d17dc8eaac5434b17d834a17fa7264ed45ff0cc833a50545f717da6d29ae93dd17de6ce51545f317d85fe188862617c9c7917dc62e17d9d161819ce117dc5f618a9ce518bdc3670f85fa711462317f9c6e1809c9917fc62e18885fe78940e3006800e03844d797b84d613884b66c66b1f00383a1ac6cba20ca6b173198d31932c7c293254a35b4835e52865cf1f2a5cdac4e0d28cc65371418679784c09294d5c8f0b983193bfc1b69f54ebb3ae8efd71fdc7e18585fe7845c7f72385e671f6b0f6b288be7ad4a632d08a61ac2c01e00981c1ac1ce6639b9f25ac0c23e0bb6aff2eb8bb22ee95a593acefa93a6afb38e8559653cb2665369c73bca9c5abdc472119aaf302683f99f2c5869f26aef484a0c29d66aeb04484816edcf926ed47930b7829a1e4830dab9cff2429a075ab3cc4e0df883a466913d6c7eace6c76873121a87212366bf104a6bd796cd6e)) (q (ReplayFast.packedGroup 6 0x4cba7de220a4164c1506f834906e4cba5ce9c6512b2fe934541bcfea8c94bcf0d782bd2b1ceee4df42bf4c78c3e0a1938648884da4c3801600b8c362b1906e38e93923fa8f5a376a3264ad82be905827a4df825e1cc9c950afd1b24808b364c38beaa44a60697e937267fa1fa3e988820af91a92b1d30e48882862b1931e0b684da4e38fe61ce93564df8bd69e3938e209882e30f8c2a2f38dbe2624bcf2f4938627a8a4aa44a6064dc8bce049821625da0da36392a26b791260b083012f3c8822cd882620b899a35e901e4a392a24a6929e47291ba480925a87ea20624380b6030935e37893428fa93512b1d31e0b693864dd891227d8bce2b1939241b938e1ce8d8a93392a247181362514ac72fa8fea2b1506f4c7a5ce9e4428748884da4c38bea4b9931e0b6832e0d5933e4b682864dd891244a90c297393923fa8f5a8b09e264dfa7f64ac906e202935144ad38e3f98bce0d592da0cb933e936a5564e4a2aaa1692b10a1d31e0b6882620b8c3e00a8286293938e12387323f98bd244a8bd6936a556262939235ea2aa82c901d44ad31e4e38bd20058c4200b8c2a09e937e3cf8eee864825e47b9c6244a849e0c064db1d8a2c286693918b0c7961e7935eaed9351789de269058ae64dca4e28b093514b9c35e4b953479739345905cb3a789cbda209801600b8aaa905a1094b9d2e62ec8bb64c2a7824ca52e7488930e4b99ccf0dc92c54e6cf5a73352e7005802e00a80224b98f563d78f5a9fb932e1ef90b64248ba28da92dd4b9c8269e1930692c92e61bb9e264baa71a2948b26209801600b882a00a80224e6abb6938a4da9fb8ae64cb879623d8cbe8865e27209a7864c1a4b24b986ee2948b2620aa71a936932e7339e261e789f232f930a23d82862ce932a8279311936ca52209882e20a90b61f2a4da937abe223e88f60828cbe263994e27c93099e1e7864cb90b60d1a0f24b8678727f88822c9801600b802a0088fea0d1a7864aa92e24ba8796aeda7ed9e1cf5a3fa9cce37b8b4e8595ccf2c98feaa1a539b3fa8fe64cba5ce4ca53834e08eee4e652cf76b84be733488b1c292cd0d8c362222836aa05676f0d688899c9c2aa1f4652b281aaee99758770a49875905cf3609d624b77084a27b860931f6819615643630d8888972be76e22243634b683624c75ca32c98bb66c8eaee3015357097a2494d1cff290553371f5a0760aaab194b4c5460704ce32c58ce1136c4da9e18372136c4da4b493334e4835e4cb52d348892d24c7a0f64b7c3464b852cb42c801600b92ca82482754b4d2220d790b20cba0f24cf52cb3da90b22fe88262cf8aaa2df909293587beb005223b118889136ec46136888b9dc936d136e52aabea766488905a4c3801630f802e30d84da38e888a4b492ca4b192de0aa937a2ff8a06376a81e2d093c209e8a5e0979cad222c01600b802a0089ca26c88bfeaed82aa9959356a07815a2818dda9c99345136c01600b802a00884daa9a888a4cc87b64cd652babea76648887963d88b2a3fa930e9e2a52ab1b90c60d792e24d38815b1bc35e4c86afb9d992224168c3e00a8c364b6933e4d4934e065881612390c6abe6c6b27fa725488d05a30d8c3e13a8e4e4c39222b19e5beb18e7664cf65bf0d19ca30d792e1488cdee1e79ca2488829296f5ca32ff801600b82aa1eea81e79a827a0b19ca1488e5be3d8906e4ad91764888f6241b92b285e879e3faac625d9931db18cf6241b92be487879e3fa882620a8b2a9e2835e99992aa4b9930627a8b4234888f596fe5be4d75b230d7a7ed136c35e4b144d713684d537fcdfe732849e6c86c5f1fb8805737dcfab179cde1806c5f73e86121806c5b42c9ce5b13c9fe4aa678b9e2931e2f48bc6b136c4b1cea4cd9e2cbb6b1267839e2a781b15c772b146c4b2ee8baeb1263cf0a4a3ce82b6c533fa8dda4196c4f209938e99e937db12c826005802e00a80229fca67a4ca61cf1f5a1cd840cf6a42ba101b11c3769db6c173ca8275a07cb3e3dca81dad9c2762ad6aaf16b9e0d4decf72aab530f4c39379aabcbfe0aaa81d4c3c35e4c3664f2e48b862c365db2dc8b7632762332c8a231974c13e036822d37fc4c21259b5137ed7261da97d1304cdfa3048dfd927cbda84261537eca10d825cc7eaab59a30dc93c15a3c1e668b54bb0c0a0968aa534f22287c24d2e5d20dc835e4e94d473468ea5222c7c2222968e351a7ae5c74d471f287c222297265bb8fea1ee96e20a4934a4d394ba1d88b361b3a2ea886a26e4ac92b65b6a17a830920244591767ccaac65328eea3b88c8a2f4873a0b6901e1c48d4643a914a0df970b0b48256a22568f1f0888a5c6888a1f096ee1ee96e21f2972652ea0ae4aca0c23faab6552ec88a1f087ca5c9888a1f096ee22287c252e8ac25c854bb3fa888a1ee87c21d896e25c797220a48f6282b86ce2cd92b6886920245d8cbeab183ae20690c25c6a15a332970aa40968d222c88a1f0835e52a87ca1f0835e53687c2976835e1d8ac16) (ReplayFast.packedGroup 6 0x6cc8a7240c84ca65598ba64599d667781f200e91da021913e451919a43f8842508519f4678412134999e467841610084120ff993698098b5467d19e1329955467c49e14798c26508ca24678a7a29d9ca9650d8c26669a32650599b10a843266658c3127851e6309cde75dc4ca13499c973ecb8e29c8b768df9f9a2378995737ca7a29d8d5e31d8c45630cca263084421129999630cca273798c211198b5737cc1e0ffa72d72acd5e87a5c4f1069419508c0c650899a96d8c4ca6635b33127851e6d884d21328a7a29d9b3231f99ca7fb8e0a69f99e96ccc49e6cc851d711cf926775b336cc865170ac4fe9af5ae32bb8af26b85c0b0fc9be70068e496d8c49e1479b321925b4313084ca64e5b3329e8a7e2bb8af27fb85da6b8c52e14d86a969fcd5231b903236f5a331119935686c9ca3a49b19685cc8631284463e49fd53f6ccae3f6592b114a0710eecc8e0ee591310486660ee58db1cd9605147c51e64a9912636806e658ca7229f8279644d9120b19961659d14247658db65984ca6365a1329c8aea2b58902241896a8df58b329c8a7ea7c542322a9f99506cc8aab6440f314840e3228cd9476c506a73451f1479961442c8be9744a2b3548e41147c51e4428a29475c0de053510b0168a7229f827a0b19911020c08207880c528ac2ce62c451f13098d90edc08a14783b520ec05a29d8a7e03fa99d18ad9160b298b9135cad6a2f40ef20e91d628a40373a28e963a89b6213a8e52135852644280ee1339b1e3a89b966bb8e8a6e881ea9cc8c6a35091da0ff9f8e0e8803618a84161049a1918ada126d0893218a51db26b8e526cf8df7323a6b605ce9e237d40ef6ee9bca6d19af207a89ae02280ee9cc9a26105a9ce4519142443915605e834216940ef323808a6cc84029ad9146452910e4648172ad380ee34f848d442c4d63a59b6213484ca6c7852613a8ea23a58e8a31aa73244280760e89ebe75a9ac27b69c1a0ff81ea021941a9ad510b9cc8c6a14984ea3a88e963a291da0e883fe5089a164429caa0b29e7d685dc0a0b29be5442deda02080f207c89ae05c910a438a9ce71382ca755542313a9a226b89a7e68c81ea03c808a26b93fa9ad51db3a8a732088852613a8e963a2807eaaa91da6889ae26b49a3207a893626b94227e189dd476d1da110841675551db01f9ebe07c91da7bd9d7670aa9ce021941b03c89ae4fed1464438171476c8ba24d93fa3479419135ce8a3a58ea26d885561358c6a9cc84560889f8e0e8aaaa01d91da68584d2127a80e7789a9a6fe893607a84424fe5a1768582ca7119b0d6d8c532481d2067119b621269b9d711c4ce1289b4d685da161289a25481c4d212784ca76d51dba6ba77e1279d99467c4c213499453becc1e3088e3d273c9ce27541bb008802a06e49cf2fd8aea2738ba519fc11206e462f6078eee606461b481862e19f9c3e1869c99180d6063be95dd17ec5fa1809cf917ec5fa737462f481867e1828612711462b18b88ba46791da18a601b3dea0199c1c24209e66939f394160d5956d23bcbb62c988ee8c05353834a3014bad3520d792e94b4c0fe08389ca02992d1974c046ab3618b2f0a189930ca4a9746353400ac05315d0b68d4462f315862d381c6ba9304ce32ec8ce1316cd52af649232488e0520fcc5a20f6687018aad5994c536392646720ba46597ee79a0a1411f047a95549acbd649a640b9de82857e9c52a7e98c2e9a1524f902924d960c826a964f332f78f3195ecbdea76655f0a4a889904cb1e9044b6f2fa8b6d862cb1a86264df2f5a9918d9cb368d964db2f7aa49919ea6e0a16417037a581863c0ca863575f1e2975d3d3cc1e30c8f6e33dabfe3d363db016a3c18c2c05a041a7518b0c7e24d387ed6c4c07221e8982957a3d9151c5469a454336c483720d595f14f2d3ca50c835657a53cb0dc93c9899d5fe0d7989d754d4d60d797216c4d43a0d793d14eedb124ee5cbf72f93ab4ea940972fd3aa0d594f54eac3720d793a948dcbd648d5a7b065aae969bdcbe69b84461109a7969bdcbe69b844a7545cbf10484161069aa572ddcb61008412ab45cb772d842aafd5cb772d844672f6193003802a04489097f1c39e0e68c227f1614baba84820ba83216c4c3560d794256c0db066c485ee6c053cb50c835e4f25e274ff83560dc9499728c1961575c976119c96515837651a5c970d6a7056c8cc268995adf429a46567fce36adc4ac72b1938d4dcc49e763535f3bba5794d1e10a1918aa94cfc63a18f8ab54b9e922ad9506f41b933d0a1d2e60a19361417c0b632fa1f92aecbb22448aba852905e4838abe30153433a18e820769bbd4cecbb22448fe2994529f3d8929d4c3cdda3d8905d4b9c2860d792f54a7cdda8c251ef333a1f9471c826005802e2cf8bd6842ac1646ecbd69dd506f4b8836a4ce44db2a19c910a1c4da0a18bcf4e2835e4c942bf2819b210a1cbce0af930e48882864c8906e4ca8a06728506f2818b2641b920e3019a462ea8b4e4c4912a)))) (q (q (q (ReplayFast.packedGroup 6 0x55290b23da828a2fe9ce64c795226d8916a575460305a90b2180834683c9451180c602205c16a1ef90b22054603342830e0a2816a180a0f605a4603180916a0d1944d180d0b23da8ffe18092ca2cf834651b920a3f54d0b05a830e42c8d860a28fde1cb8b2a47983463e78b3e4b28bb63d38ede40692a2487a156301a5b22818faa51694625178d0a21192793ead0b23da8bfa1f29b627394f9f3ff8ba253194668da87ca173951e16ba0c53d3d0b23daa0893d0c3724ec4d879e78169180c346519430f05a833653990b27c094f69458bfa05a833653990b23da92ee0c387ca7399b6209f8ffe4008ff22e8a36a52a92ee53885ce53786c61e394827299e328e082ca1998fca6b39d723d3aaf10c3c16a0cd94e642ca02651287ca79ca02651294e20c394aa1e3aa16537430f809944a0cd94e62e8a17e72f416b18094f6180828a3ff816a57b954a3bc86e20c3aa16173aaae548430f0c3860205a95ee552828a2e88fde1a6a36a548469b1cb86e22cd829216b8f5e1e392922d5a1810c3cffe3fc8f4231b8c620a286023ea816a57b8b363bc94caa8595220c395ea361a3bd0c3d0b6934416b3ea86020a28ffe3fc95ee51a954a1b8828e7cd872e548869a3d0a83e3188c6e05a95ea0c3879a532a3f65268cca1b88ef23e78d8749ca0c2a61485f0cf93c50c3c7be67e9e627998e5679a416b55282de42da94ea8b94ca386879a570816a0c3ab3e44c469b49d8faa180828a55295ee51a9f3654887be3e0828e1b88ef23ff869a095885e57aa94e532879a79b485f5529f36548872e1b88ef279b879a532885eaae9499217c6e23bca95aa71928256a911a2a9a8ee030958d1a6c28a55295ee7cd95221ef8f821cb8ef23ff8ff22dfa04a2ad8b3a563885e57a8cc63e792728308d8656aa58279b879a1a694c9217c7be0b7931e42da5728f7aa2e532885e3748e1a1e695aa570a7fa44d5277180828a55295ee1cb8b363f791e65754fab180833655b4c7b0999569180c28a0cd8ba2180957654d94e6381950e8da9c95180c6020d1ab2a51246031808b2a0a28ffe3fc8ba22e68b7e68c86e20d19b3270087ca1bc831e9448f4231e8c6231b8ae681282769549276266a51e8668ef23ea950a553953e3d7a60d3eace06a98952654595124a68a163ea5c035138e065145b330a28ef22ed90023fc8ba22e6a36a514aa624a8929a48792023018f9e27aa85e51b8cc696c945a6cc945d68ccba268c86b67009529711c34651c5a3368c8ba2700e36a98d5a330a295521cb86022ed8ffe3fc8ba23f78b7e54a834651c87ca1bc8ede0c78ae6812825682f91664a690191bccba22df831e9448ae696146030a28ffe3fc827e3d19a3217386f2700952a97786021ad9e0d700cef21b89c46783951e16b95451bccffe1738ff23d1828a3f794e253f94f25378f5e1b38eee4909e8e783907a1bc9e6d68ccba268c83468da944968cc28a2e89a320d1a36a5145a332ca8ba23f7872e47983468da94650a2cff20a29c0268c5c8b0d19475711c6e20998ef67225c0357c8ff22e883468da947568cda323fc828a555952e16b8ffe1739c020cd957a2e895f20d19476711907642d95fe50c832285f819a53595ce1e38de278b5b43a6f9b41711c28a3fc9c020cd881655e5c033fc828a0cd957a1f2a6e96d0cea65ddcc66318a1090a2c35e0a28ff29c4428b68c83363fc828a5e6872a3fc979a3ff8ba28da85ce5ddaaa264d428b68c9b420d78ff22e88fde1f2ac5a5f398a61ca82da1b89c0285fa36a0c79d525e3828a1e385ae3d7a181700cff250c5b632e88b7e2cfa08a3f58c9649153ef0d5832e4fb5b430d7907642283363fc88166075b33adda2de2a95a333fc95020d797550cdc336680c376aef4cd70228c8a1408cd5650c34251a43371fc9c960d683360dd95490cdc3763ff8ba28da85ce0d6833665095211a6c3e21a659f700b801620982769dd46af7d09d6d0cdd9f61ab833567ed08a41d9ea10cdcff20da83365a047437da8dc51abd9f61ab8ff20da97cd1abd9f60da99f63ff8ba28da85ce3fc87421ab85ae5e346af2e8a36a3fc978e4008ff23f786ae1d99f52785918a42287da45d9e2219e97221488516700a3fa76159f73fc87423ff955667d85ce54b86ae64d59f7a858ff2a5e9475675c2aa06583291d0c71a1d0599b49286a9650c6ae1c8993716b9dfd630c01a7f858b714caae9467d19e3978e7267e519f6808e6a67d519b14aaae90eec5060ee48439ef9032196404b0129b41001c08a001404b6cc849e1478aea2bb884201284ca75d9cde32e845218a9b61012d19a210919e6cc849e1478aea2bb84ca75d9f8e64599d666f8c7673799aa0128e660e88cba0189fa662e990607cabd5466c49e147919a7f39d75508cbae65f519b75d83963e38a7a29c919a3cf903213299e9466c84213299be711998d210dd7631a849e1479cde2108cee7f24843132884267a50ff1999525210c49e147a64624ba42a7378ca29cc919e) (ReplayFast.packedGroup 6 0x8a18601569d5a60d7985d934e9b24af5f6f28086ee7db91ed92ac7ba890635b7e89345859e59e8d64b5b8598b5a8d763e71e8ac5147bcb3203091ed8f7c5d217c63d72ad8b4531ec25a31e619f066a026290a19e8efc22a01682258eae02695082298d3e51a245a2bd8cece1a465c19a29089de4658b9ea8e619f066803295aa7d2946619b7f8a5c14b3cf5e65344a74b3a19e129a199867e19e7414d333098d318bee48e7ed90458bdc41a506c5027eb94198afc00a006815189cc086322a50588ac49671661eb2b78ae232e61df76e850e6fc602720ba0257ffdffe1695cff1329db16dbdcfe77084ca6db5cff127849a6ea5aaf3828551699daae73f84426995aaf10b842a6ab619f12692cd866c49676b5cd7a21849aa5049d720a882e2758285731dcc692a849a1339cd56e0e19a13284ce6e0619b6de84d279461830419fda831de5a4135aab6aa963a59187965a160bf36195497f5c1067f560a30448225812ce0a7fb60470cb967580de8a2ab0904d730dcc273b84967635cc312684be7304f0f2f68ff63c39049809c82a79f82850eedfae0ee5b3780984be1329b35809dbaa1309d19788e12a71e5b6b70f838e5b44e0b3888286382596b788a896589879e5a158ef63b9ba61279dbd63bc4ca1269b69637d8ee65a84ca63758ef127849a63b5fe300980120545fd701681517f3c5027515f6b526832e5855f6349ea0297d4ca72ae55f3751983465755f0301882197bdc34698e5e8fad494c979fca422765e735a19e6f0cb95f55d1cdd2376aa465d15e6b018a48d799c1069d35e630d5943d78cca1e6535e2f4488301788e8965915e17050a3c20408321068c1a22425a83ada82868905a3768d82c20b19a8168dda360b39c55783cf6275c5e0b066a891778c2da3d69d71762c2da75c5d87120aaea760c11a0c65d733fa847a1e7a9f69095c632f68ab5714dc527159da21819d81714dc5271885ea7625c5318785ee7145d53ab2a10973dc4961309b6d71fcd5239fa045712c012093a035462dc7e4629c491ecc7b252c5cf31109cf573ac0260048141736db361279cd972acc7e7ef41570558481729c79e1e8944571cdc861289c55700e5e613184c26f45b63307a2f56ccc01e091a3d5216c85a23f5acf3e082aa1aa9a33aee85460c959873ff8ec24274a27289998567ec2aa3e0a131180cf6a180909167dcbd62cfa10964dc44210b9cf160be0ae1ceab455d2e69a585835e51056b385eab21087d49a0d4948d019cb9e2e0813e28d819a2638066087569f06682255a5c91688a5693037a0a158bcf5a2c9997e2d4a575560e1de39e54ab16585865a453eb09fa70619352e7a0b8485482df2e81b51e72d08f6a42ba27145ae3823f2516718fa899070c112070511b44696961b396b1446c6be1ba969d3d3d5620dd95a937fcc1e9ca436b60b836a5604acf3c08ed91decbde26547171718ed91c3cb3e2c346f32f7898d0cdcb1e8ea416b05a833618dc7c620146332e68b7e99c460305aa79e0cd428b3ff900283fa54905ac70e05a832e05a86f218d86320a286021ce8ba21c5a36a59d47173f7869918dc63209f86f20cd816a0a2860218d967645a963918dc25a3ff85ce1ce82da3f787ca18d85ae5e0869b2c791e518ddc7218d97825b8a34e13c91de460871518dc78e45a971518cc16a0d783362df863218d99f68f946370a2816a18086f20cb825a37f920a1ce8bd21a68ef21b88b3686792a24a6877a4a4911a4598cbe2b382d218d80b60e2847252a469b05a832e37f967d18ccdfe1bc86020a2816a3f786320cb963a589869a59f463305a86f237f83360a286023d38ede18c92cb0cb963918cc25a1ce85ae1ad8632459929a8a44dffaca83351bcc3362df8bfa4b287ca1bc8f6a42cac5a4fa83361bc90b24b287ca180816a2e8827e1c396da5d2825e729878e8da97291bcc6020a2816a1bc835e5d493565d246f372f83364b2870e5b68b7e3fc92e61f286023ff90022e8a36a96d831e0c886f25ca8ae68fea83e1e3a55237f54ab0d7967e59e96163bc86de3328779512c35e0cb96794fad9f66d853e33ff900283ba5494b9c02e00588264b952cb05a927b0cb92794a0c00a8ce527b0d7962d49dc3564f843670d993e9482e39a0cd477b1dea291462dcfe17a9ce944dca167d8a4cd44cc5ce78a4fab0f586a90cdc16a0cd8faa406c35e5ce4fab406816a0cd8ffe2e885ce1978fa9406c16a0a286021ce83362e88d0a3eadc968da835e5db4f9f003a2f9361c32e59148170d594111cbc82a0a1a40a06e8e1a2794603180832e05a460318083361c3979683d9645180c6025cc870f0d78169180c28a05a835e1d68bd22e88fde5f28ef2406929a480832e7cc97628da96450c3c34e4ec416b0c3828a0cd816a54d872e3ff8ba2725a36a8af950d05ac30e0a28ffe3f78d86180954a1cb8816173816a42287ca1c34d0b1ad99351c3c762532952251a86b616b82de782870e462917694d416b205816a0c38602)) (q (ReplayFast.packedGroup 6 0x61dc7da67f81b62c28325426d09a4258b0aac658371f6855960bcaf27cb57c3392a4ba760495325489722e957bb731a41e6c7472f20b872d5edd0ae1f5a8ca6178e1a0a1571730c97155e9ce360a1a0fd5e8e12e8e1467777f9d4e19d9e415e0d7a25f197a25e997a228097b55c5cc3a39056cb066aa415accae60c956773da8f263c2a0fe427855e0f3a12d58cc19a5ee51ef28091ed045cbe204555e306280b12dbc9f6b128de22db54970aa99d60659f1aae192250dfd1420df546706d9f5d50bcbea3d786ce3318a02856888249b9876472a5992dbcb6e4a353e30d786020d698114dfcf7a1a8533ba5b82294c4d6b24ac5093290a87d408e0b28cc4c576bd81ea6ef4a5b3daa4011a2e67e296460331586021a28ac2578468b31595d62ca9546180868a569937e408951e9eb95da96c9836483a46a57950234df8c565758b2a55186021ee909240895e6a9a9339424d5d62ca931242495e698e933b575868a56995da96c933a48395be834ab6a8cc93c2531a3161689495424c7ba0aaab4a1708f7242ca4d6a8b8ba240090914dfcc567cd502342ca549315c35e1808ac25f086024f89782623868a56990223159885408d37e1a295a660b989242c90214f8c60262397c24f89886431880e81153e31ce868a569a4ce4a391ca0d593c258ca045362c16a8a64603180a536362942e4f8a186578542f1808d8a0cd868a56993e257895de576a5b2483a0d250b999657994663fa8f5a82ba2ee8cca3268bf951e1d894c656f8dd259d82aa945542f9739f354f8c35e180513716fa541180cd8a5f0988e180a1866214d8b4f8954650b8d8a1a295a60cd9136547834651996ca0d19466402ab2a4325137577913642d834657994663d699a259dc68a569ab6aaed95be531879ea2951371a295a60cd95da1cd913550bcd8a0cd93e2551868a5699676576942e547834651996cba1995a64a392a2834921e82ba89e0dc95e656fa33a4f056771a295a696c920e834942e547834682b9466aca95e550bc34620394654f8c35e362c68a56995d65f08d8a92b95d65c58d8a42d942e1ce82da93b988a6248f5aaed93e1362d716575873a622937e1a295a62f2900a0cd98864328d8a933928e4a691ca48083564f0a42659d963296d97821b3a206a84a13232f96ca0e480d611c5717575988a1a295a65c5832e59d880e92bd782315e8664a3a0d2315a0ae62457171ce95a64029886362a4ce4a391ca0d593c20cb967658c97821b38dc67a25633aedab6a995971661c815a58c64270cb95d5408e0463da9021424c2aa1aaa5060ca468b424892e1a297c184ccb363d7a4ae9435dcb79484c673b59fb4d388054f8dd725c55093424892e1a298869eb892e1a295d60b693e26249092621988a50b8f5a77290c2623a4ee46199f9772cfea2029716ae4a42567ed7164d3a60d4f8c92e1a2909262195d6315cc561f2a045315d0b60cb967631597168529dca67e9781463d3e29f0509324b868a18047bf0b68bd2463460357586021ef97828119092aca9891424d88a1b395d60b6873250b8796783934e79047bf954a131180d5d618087be0cba0f659d47bf5e098923faa0ae4aca0c28368ac2623460357587323948f7295498921efa16242c988e424860236390027b8a5ee36f65535758fea9c29716914eb928cc62bb432881984ce8aa6245997579a862577542f81195d51a2d5a694d835e7cda55250b951e1a29996576931297387ca5788bb660d95de1b38f5e0dc93c296da1326538a1e281958a56fab86a1361334c48cc6958958960de5ce5788bb64c490b23daa4d6afe983550bd42e9545837ace958950bdf3666595da1a2a16257893120aa99a296da36a938a656adaab86531815a56f98365628de2220a452997468b668868a9549f360aa95e63fa999657693121eea4e2995ab6a890831e531815a56fab861e78a068ae95891a2cb2a5799996576951e9c7a0ae0dd92b255aa0c20dc93c21a295de2b0a1311a2e0ae4ad917648082923d886ce91b942ea84868a32f958ab0d949584ce75a578599795499960d194660aaa6be5798f8242da1319afd99686195e20d194662eda6be5778f5a66887ba4c4abb6adaa56253195beaea95899afd99698ec34651987baa9a59975479f3666599a242d87ca983a14a77294c5665d51e86195e29eb95de3d786ce0a48b2a3f98bb64c48be6579a71e8a9a46e0dc92aa4ad92be4f0920245d868a0eb9996525a1f28e494c698e9589665ccbea4084665629f9a22d88b266591119aecb7e2e6898d019c2e601980319a6cf5a461667308296dd7fac7c27fa663b1f0a561983ca4ea5f828689081968ef518fa6a918eac965e71e3a3323faab8d906c19a90665df431a441974c16a98b65c3341a82a83b89c1967cda29ae54ab15994a9960c9e60a16577291a9458c0cdee8c065733da909d880c13a8806563930a241954c37655a654b1f2860194dc35e551651706da56299f650732b854683e9169617d0ae) (ReplayFast.packedGroup 6 0x12aa7ae1b6480b3e7a8fe01da82289246db12a805e1b6880e6298f5a9b3880a5c8480f12a86da017a23a98d880e44c46db1b684aa017825a72798aa62ba6be3bc9eea50a9fba01a9b351b6c05e0969c9e3e7827e8c79baa04a942650fa67e49a9f2a6cd44ab017825a727827e67a99ee0d6981e6088bd288e8fe260686da6058d8e8369ee24a8a8fe37191267468bd649a8dbe84c8d5e0b59dc212a83011b6c35a0969c9e1b6827e2cfa39e5db86b679746db5aa86da797405f017869b5d6927a0d6973aacb88065ca8f620e3c35a5ce934e7629731017c69a01786022c7832e9ca869a096805e09f86020e390c6271a266471c56e67e49c72c7a42e82e438f3d19c9a93aa962629405f1a6805e431838e3e789c684a8dc64db9206308848d271c32e0e3805e1a690c6271825a471926a48d968259e96862f48fe2aa492a2449936e04983020b69645501ea9a59c52377ca8bd64a08a722ff936e01aa202aafa01284c9a7a731438f1a6805e431825a0cb838e3719c9248ad4068998d9261a438f2cf91c646eaa7648da24e3ee9c3e7209a3a0e385e61ad9c6e48a961658e84661a3880548ad22a80054073638d9a618405f271869a43294069ba805eaaf942a839978f5e398ad017c06a01780765ff822d50ac27600b8bd292aa5fa44c8b3688ea5ed501c25a50a9406629542b43289c61a6825a50a9e629b3a23a3f8986604d8d9a61f9b0a724984e94fa2da6da5e6362a986e3bc8d9a7269c92a35a05550ac69a27190ca0968a4e50aa6ce88e938a798813e92a9131798db0a089849e134819605f9c5a7dc9c9150ad8aa501c6e2720451b01a805e14649c71a689c618083569c749c71a6825a79890c62cf835649d94324f2943e2f48fe2363aa924a3a0d227194068cb90663d8876293ca5120aaa0e2ad2864296154073748dde37694069329429271d0c672489c6371536f7ca9b1eaa396dd271d1ba8939c3e9d484c22609b091a6c25a0d6981e43398224348bd23f8869a604a69293d8f9e72589c65fda12a04d8d9a6e78e9ea3fa779271cf9e9a4835a4db926a7caa77e049806aaafa2428ab87620c6815a065819a08296fe601a29a6168dee5f992b24aea59244891ce27183019dfca4e6c7a77b08996de0659f7193de4f670f84c212584c66c29c5a7f69c9193dcb3e0d6a24e46e8ab25fd9caa93d677704d9b9d9d4dc3e1319c919cad68690b96819c7d43250f8fe21a652770cb92755c4cdda5c466eb9afa6cf0cba63688e96819afc32e5a166a33e7a31d798c356798a67f50ca23a50d57235f39d8a5c8665f309abc998ee73e73558271eaa2a55ffce9e6c757fb5fe8d8e36497fd5fed82636697f998cdfb2370660f7ee9d190a8e58a96182a2ad2454f9c5854d0ccc33250d65fb1b8a631884d0c68e7587f44c97caaedab6a5c7a21261f65ef64c92925f465d7180827e970c25e727659b3f88fe65f64b5b2808b59964c87e22096326014b5b2cc8f622d662131e7a4252d6cdda2208b5944cd8aa5f2975288497893c3cf0e44c630728ea306a1d5f839449f8182ed7d25d68fe682e64cb1f0a4ca06da59182dcbd282d4fab3e18fa9959d1bea1d46af7b986ae709643f05aa96985ceb022e95af73d6a43e85caa115e3daf65e360270a1819a809a5f9958c2ea0ca65530efa9e237c542704a9425952c14e2f5a5d5951c3b219e65378469fa1945cfe2836650f3a4822144dc2aa8379135941c2722f5aa01216c0da2165aaf0f39aad93bc7d26b34abb27c8ab9935c9d69595f9304e9f916b3c7d66b3609f2c6a09d801c82a8014a5b42c8a592b3cf662b363db082a3d9675c7ce6755a7f3a09a7d933c63ea2c556b180956992bc0729a8492328e8921876ce0e3808e1a0a18c456b7cff26b750eb42ba1d937ed0ea37e5ff37fc90451d1c7661d163072c08f7a8c141a700c81a6489647b26b8df71488df591ace6e7b561771f682895ddd7763495f932939f9184dcbf63e1aa1943bc91243b600730a8c428014b671f5a5c1271cb662716093387a09183be12e427468742986850a2c28a85d4cff42b8f6a33f8f2a3c1a0ee974525705aaa9d0f4c2ae0f486a53c8c0de4a24cff2cf8f2233f8fc543bc9ee26e4e7b39e90ee4958b6284d643383ea3956bddaf65f361172cf8f2a845629b291a299215c8562ac599b3dc8b3e29ca042666642737bac22616640301f88fd8c9c9da0a1631b5f4847a5c9629b345a97587dcb3e3c6a1f586fcf72823615b292aaa534bcaa634b61337ec8dbd844cae60c660ff0a1a545811d6468849639801ce0a20ba4320a1542704d94257d9cdeeb1a50eb1e187725bb4deb0958651379cde637a90e91a8c52611843df1f386a21aa85be0f7abc5723c21a7d980d6950a2ae7235f372f7a111212c992265884a8c65f1b2c38cb2a2b5d8384e8fd16bde2125d559a31f3a005665e47a2a45893386a1bd623cbde3fca622413904a369a9369b351371a8913611c588bac78489621c7da61da5120a181a1))) (q (q (ReplayFast.packedGroup 6 0x27b9879961d3e257665831b3976d954c06208b64f376a9c5a2a19dbd60adeba6ae88be7a9513360a913113bc4ee13f9da5739e4f2739650b1279b958c9c82a20ba325739e50a6bb51eb47a8532739650b07a9b95911c01a91164f73178d1a7f264f307e81da70464eb1ed8485937d93a13098e9932c3729a45ba76c29b922a19ba5910dd461419db97fcd7e627b98053c0cf027fc642f7ce814d896e25a88d63af30ba3f934acc6a34aa7354c4c5264c463879aca6e65d163471e7982134acca29b780ae34a62678999e518c8c00a9bf62f38f6846d8a6c52235099ed6fcdc1a1289bf17ebc5067eb91d973ac06e73a827693762670b29c91891c1067e2623b1b39751877cff287153a7500835a4e9612b533835a5c0409f03a8097025809d836c41a1049e4d077cb82b06403b0218039075c1d66bb81de68760bb1079e514b0c39e0e68c224b060572cf8b427e660472dfa3457f4cb828eb5fcf366a775738d6ae0d6949d71bd8160d695e9702c7da0d25ab75bf835a5324d2b02a8d295c8ccae70251a331a91a1535df9a262462b18a998d185cc4220b97a65c845177589dae1459ec1102e61e1734407101abf27534407101840aa499ced101da521019aa1179e322ae0443753584367938406742444f1139eaa2309ab5113c8b622e9abd10fc43a73885ea70f443b179861671b443710694d507bc1ee7429a521139ced07bc1ee10d843a6af41ef793843e6a841d707581ee68b5f2b0fb83ea307800a0e851eb47aa3851c3ca721c354d77599cba10e9d4d529d4a653583b254b5e6357c837655e5e2b006800e03a5c833c1a089615dc826155e231a69579778d006a36a8fa3b586527ef5d8b2ffabb1746e2ae0ca5c9b7269bf213b9bed726c4f67f35c8308081f26e54ecf3b3a64d5c4d7126ae81ea68b5c1f3b585d96f9c0629d55b6b46f86a567bcc8e954591b01b807e266403b00e80c561fc04a63a585768781fa688584f350a47960ec41a69c57ff67799aa2a199155d6d75a6af8442793575b11284466a8568f07f968d5d1e1de13e84f6707573f1319ecd5cdc2067af572320aa58148fc8be48f571308081e2704417332381729ab56db18c9b35530c8f253056170449f95502d40a6b254c33a3936d51ddee21319d19506ce76506542b3a1a37548fc046313808248f9951502c2ce79753fb03c9c4e02293f94dbcc96117a245324cc728d8459f328a2450efd76e5bf83b25aa408f324808e0ef457b16796aa605857a5bf535b5fd981220d97e5426c7da38790994c4dbe63f65283a83957d1dfd2829f6955a1df95094a0d53655f879654347774a0877652c876652b528354d94b61e3950d203c80e1dad2821da8786556528352c8772536527bac39ed51ddc76a1dd9509204c8123768dde5305237b0b94f547acd6e8fe51339a0983a28398553aeceba37797113aed88237897252f2c79a5364a8351b94723319459271c83654e481358094da37895d11abc4ee13d84fa1ab480f52d95361e7957d1b6c81aa01956d1a6d5763bb956919ccbcaaa0433f4f4833e51d44df35c9fd112bcc226b644ab3098c3a36f42f335b900509ae1927e5425b611964108ee0ae1e5931101ec05e402807a67b99ea096826a0bc827e4a08a822f6935a08ea12a01a892e880a2faaaf82427469e2a12a898280c9eb640b80563ae9ee912adee286084ad0bcc25a01e805e727825e12a8bda0bc84de94f86337f69cd5137d0468609caa73542f372782f26ea44ab0d6a5d65cd426b72f825b01e805e0969c9e08e806a09da2fa090a6d108edbaa08ea8fe6cd423b7b89046137a60d01ec07a1a640bb3649b9d01ec05e09a827e3e78a722f6823a99e8f1a42e8b3e893807a962aabe47a80ba414838f7969cc508ec05e0e3826a09f8bda08e902a40c84aa788806a260895eaaf84d692744ab09a838e08ea8fe3e7880d08ec05e09f8bda3e786da84a806a09daabe08e84aaaa29f2a0e68c6a18c8216083831a0cb86725a1a3ea81146730cba6367a39686778964512ad94a7319f867969f5102ed02a31c80b909ac05e0e3825a0d684aa27190be604867240e902a40c881219c991a645826a127a32a71649c7096835a4f8867240c9c9a3bd981a430989a15b971e720a5faaeda63512acbda12a84c61349c3e6c2a24e72a9c61204e53e186467372484c613484a270f826a716806e041a8210e3c05e9a490be19c827e0e346730178bda19c8f9e8c786daa3f880f7e596dd1b6d2066c79e5aaa246739a490be0e344ab72490327189c7a8939b0a1309c3d0e3c25a72086e294240bb415a631017c05e12a86da97580ba5d697563f8838e5d38d8e15ba0da7b896da4a38dc65d1a4428349e5e5caa32e19c90650e3c6da9eb84aa1b6805e5d697523d6927a0e3881102ed40a04a9baa05380ba9a8a08102ed40a5cf80ba6b2880b016a2f205046db12a835a5ce44ab01799ea67b825a727827e12a86da2029d1a6cd84c684a806a7b88bd649aaabe84c44ab) (ReplayFast.packedGroup 6 0x909460f215a565178ca1ea9545cf33d846d10ee00285385cd058dc6a10e860e1789c35057c15e058648b2e48b86327a22d503d40e4eb626f5e4835e54c54374f3835e50d61d32cda1d15d4e5a6516543f4f5835e50f53e792283464f946df1b8a26d1acc6de5d486b25e2475b1d695f15e3d78e57c560f5839555137c4de124688b54286ce554688770f9d022a19d15841c5fa8418619a1fd4de1b394fda1aceeea3048970348895a0bd532556a82e541523748d95495bbc65a090864d1ecc7a21ec47a71e987aa1eb96251e9c7a65a154135bb941205796451b7c6dea425af7511946e5139af651e61cb872a5b9a18cb9288b8caa762613f2ed8b2a84f53e70dc93e5a16c346b0b9479a13c35e1d6683f2cba2195ccd732526682f3819609913cb2a2cd95ed81ec37257b5aeb5d594ae1e79531583d60e54bac2e54057575d5878e1ea95595d5d4b21e594d95ccd5f657c952249d94c91d6c07a1d697ce1ca97551d6c75a1ce9731226c9da277889a81e41cf036821a08b8a3e073535f2c6935d6b5cf5a86d5a436ba9ad62a19a418d9cb1e2a443eb0fb83ea30c801e17454733d6a365404cf5a3f88eee404a44d49de1f21ea917e8a9436787c87aa45d92b68aa434f1d6805d0ccc34e0d983310d3d5ee4f3834e51c485f49d83460cb885d9aae6a251252779aa927651a682317485f99b3cf729b386a9382c65a382865194dc63a94d8ab1185c2860678615382c63aaf045c33828f1617092ae4394d8b42d8d89a07c18208942a32cf82a1a05c486731680f2f7a9d5185cc2a18567fb42a88199fdd0b220667ef43694096d0df9e6d067df066ac259b6c7c20686183735a1826cd578761692b285e97859b2cbde58c8aea868658301b9cc5760cf1e3fd8ffa987a3820e59d8195bd1825e1605b3fc90a28e2904a8168fc9938c35a1d7a4e195acf367189f8e19664e31cc97994dfc5c24df5b8b6e28f926f664cbad59e5d8e1ceea3b88de58d3df8e4cf617f1f0a4e29b2a17d48bd22e8e160ef0f3852e83b626327dac31896c6ea9604d2b1158d29856d0a689653fb07693f96cccb8a6cc58338c9a5690b8e32695b42370b882355e1cfea5e146d30d686d124fc9ee24f53ef1b3a2611b9c6e64fb513344c9831182c1d2932443b182843947ad0ae47a476b0d6876948fc44a48f42af0aba9e5720cb428565a338d3a3213cbc7d668c48673cb88656f9c4526f94f673d99c812bfcafe58a4c932608c912b3cff62b363ef9b6993d212ea862125c4b0099c493eccfb28fb54971f3949589cc42689c5b3329f9b316a0c7ba6a04cd71068cd59f6d6de7e59b1d9f4e3268efa241951c6ca9515d730b6873275c5af71ea9af5179cd221795a330aa9a319f0c36e4f148772f79f86a288875019c91628da51a86882ea019487712184829cf811a2668c220039f5221d48672199c619e7ce22465672b3faa72978cccc678c679b2458a36a62a51a88067935a0832e57c43330cc967d205c81655242df0b791859e3cb8e384678b5db835a548569f290969d9e1c97e80e677f0d194513d0c35e3d061bf0d19479736d0c686f5c03736a8a27005cf73938ea9736dcf6736677b32b8eb1958c35e0dc93d5588eaea958848116cc772588423716c82359ddd65a0d694699d5e0d2a18a6359d4d54a0d697954d4e51637793524a3672b27a92a99c8c35e583671f0d1946d534c2da534a60d874c6ee87466ff332a46d9baca0651866df15b858e5a266d390e92259b3ca722cf9f199b2cb822b9aba59b1c0c2557479b0b787999accf2a2cf92858c3cf0a8c366af0d1a6ab0dc835e4e7667f0d1a67d9a8c3460d7946d9a0c35e722667f0d7945198cc35e0d18c0651b8a1e516650742ba3952dbc2da3f98bd22db645f3aa90863ad613f0b4a13e301642393293b70d793b58a4e4228a457df2888a1a5f75943650956d0afcbb60af43670ce83650c3d4520c39549289cbb6289a7597a2cede3bba506180485709c8b3a215479b1e6ab256d0c19a58c8b060c94bbf42d8e1e91587c6917828a2df9b4124fc8362ef893d2abc2562ab8c791b4c6be1b494dd603cfe23fa955524fc88224f55cf573835a603469f3bb8bc2913869e94e575f84c9e891dbc76e5d752834a0957159bcd8e366966d983cfea1c465fb9c88559956c1ea4f05e2f78b92b18f3ccc6544564f593835a51661ab2cba1a9682cbee8f3577388089914fbc6ee1b197710cfd3ee0cf577b21f89b55adc1fe07981f668256231e8879e58856a3308a559584d6125ad96a15d7d75e9b197795d7d75e97e6567a10a5652facbeaa5c41a394481a1914cfea91465fb9b296358c1d84651b62633d7a26119cd2b28308671214c8528c159972f0999597bd3e255a63df2f0a93960ac01201aa3dd113c44e60a6593307a5916d0cae26d065d70c98349512d44a57a659330b8dc97fccd5e31d98895f8dff228289f25f8658b00a8491784c452086587b0d6a6a94fdc35a4fd584b0829e1160cd8326129862)) (q (ReplayFast.packedGroup 6 0x30f802e20a802a0088a32298a4060524a630a1882e298a7ea4ba856a4b14a634c181a6180932e4b1918a4bc4a330a1882a902a9ca809a5bd275c25e0de9329052c14a37289d5097c25e0de835e4e3875e06e938a2b18c4230a8f3e30f9eea42d938636fa9b5097c37a0d7938e1d781ba4e286022c68ac64cc825e665437b298837a28c4a630dea7191bcc28630f8c36a8c946638f437b29881ba0a18826005882e00a8c3630a837a1809332222814229d835e4b6812a02e9f561bc936228b87329818d266e640bb04a835e30f8c2a4dd93621cc9baa430938637080b929dc01600a81424c781a64bc92c629d882620b89ea28686f24c2488b0a1801630f802e20a802a30a802258ca186222518b2888a77691920e834a0ae4bd437b72b8a6206e8286005802e00a80220d7932e4c9a7f24c08f5a2c98bae0de92c6066a026aeda3261dfa72a4bd4a63298918a4c7930229d82860de98764b192ea902857e4c8518b9738a779c68a639dba5ce28cc35eb1848031ff8802794488b370a60a27541bb06ea60a2228c3e30a8dc2005802e00a8022275e74e48141bb48881ba0a18a36275888a30f8c36005802e8c997ae9fd8e3d222c82a0a181baa72a40a809ac650dbcb2296b41bb06e836e4b1835a4b5436f0d581ba0db930106ecac230a81ba30f8dbe30f802a28c848a005888928cc01600a802e008a74e28c4a5b4b1859a4c84a3321781ba30f8c2a28c8dbe005802e209a67a09e828642f81b61f08c4299583261768ae62c2a21630a80160ea918a72f4a33005802a222c14248141bb06e872f801885d06ec01600a81420a1882e30f882a122872e91981ba29689e51cbea6a30f802a122872e005814230d8c2a00887ba0fe8a32296a44a039a7960e8920671f8889296ce864814a33005802a050828620b8c2a008abde039a7960e8802a9f6472f0a18c4230a8a5a28ca1da1cb87cab164a330a18a5a3da8bf629d802e00a8a329738ff285882ee919ac3a298ac0128cc02a0a18a5a12080160508c3e30a8dbe481478baa1898e28c8dbd1e1c91a7ec89891e0c78258796f61e296e91e0c7861e096e51e1d64a1e19641865d7ae08646e31b88ef249061732c9a525477e1724774a8b27a8eee299a1962a282b622ba2d186fd20e85ce0d29e9614f3bba471816cf1e81660e395793ee88182560eb8cbea7a82d181acbb6a115c477119efd76fc4ce1289db276f8f927635dfb892849a1339df97c5dc6e3649f0b5fd835a56a55a30d695a15ced73a1ca97951c9c7521c9873e54d477b04e891e1de547f5a2835a51f5eff7bf8e6a39c9f15711ce6639d9f096d5c3d6a385aff1269afe2a19b55069c35e0695a3fac0a031069eb2e069a70a9b841a7acb81a6861856e9a856f31eda761511cbda29c96de731992e04e903240a895e85c9c79069eb2e069a6814dec27e1864d8b68d9a3e12d9a39069eb2ea2a81a6180835e3629c463bba77e7bd88063f987363d68762916aa4d362e7ae0d7a71e9df9ef69c287b39d683465bc928d1c1d7ae15645c33a08819069eb2e362937a0698bb60d7a6aea179c462c9a06a83883960e485c286fa2aa3f88f5a9df92b24aaa70a1cda17a830aa4eaa0a8663b78d7a0d189ea4b89446517847a2f5a1c27e48706516848216a89fe48186525189a3286b45c3a1787621ec83c64ab85c215785be5eb60e381a937a9aba85e069835e7118b262eda77e7bd974a201a70a3f987363d687629d88bf24aa92b227aa0c2a19901e35e920667ca73a3078c225d68eaa64a820a3939c9a99d94bd81ad37aa1781a60d79c462eda6d686fa2aa9df92b29c28736830aa8235ea02b6c78bcb9cf9cc51ecc7b251e8bca5565f8310c9e4d2aecfe22ae4d8bacb8d8973adcea0534d8b4de835e36281a67119ef6201876283fa029754c39a9719fc6736c06e4815ca71d5873653844df04484dd700e24e293a9963ad8d067ef5a8b6c7a06a731599b18fa5355b8dcc66c781069cf848e7968e26a54539f7e393454dec1a6402a8dd382c3465164d2f968ab65289cc6a6a242a38939d51069cf7206990c68229cda2cfa21297da5de98e9c01069ca261ee82aaad281a67e087ba83882a1289c35e9c2834651b856e511460f49a8d2d069cb3e3dc8a723caa6b21838bfe1ee82aa4deab4a1aa8b0e16f80ae289a6ce34a999a19682720694a272cf937a0aa8f2a3dca3160f78272382460f3ca835e3dc83462eda71e4b894522caa75a28982be4a8939e5b8921e183a6311ecdca61ec94511b7d54a1e886dd83fcb261b75aeb54a95125458b26939a83553adaea5d59509520c3da11852ef2c9950653894de4bb94fa3faa6fe82b87961b3ac1e52092be53aa312487a5b253b6003b0b954d70de85a5145af70d19af55cae23a5ca57db2caa6595f5d54e285953d5afd77e5c392765af57bf2118a4a3c857b3004802e0909b695ebc19e83f56f3ac494455b8c3465184ddf3f8a2a6419952637796e133dd7d65f697b25bc97ae5efa59a) (ReplayFast.packedGroup 6 0x3ce99a65d740ef098805e9a08346152835e39480ee18086e29a589aa4809f328e4975126ac05e4ada7a51b8cb2620187628aa879a4ad454b069835e513451b017a6823d682b73f886e1017c05e9c898ad017c0160ad95f61d78f8e017854a8ae803614696d60cb96869b685625c9478b1d887be5f4454b0ad95f61d78f8e017854a4329c9e0b19e5d152d5f63e380365b5878aacba70a152478b1bb95f664ca1b618080160cb9686158a17e5c942b70d1835e00582b60698bb651e953293986ce5568fe61cd869e49086023b79e8a29c8bd62a9959e78c96022939e4a27f95d2019819a60cab990adc1a63e3835ea0b4263098986e0d795b9098d182488826261895aa1e2801656a80225d08f8eacb977e1b39ad6180a17e00d96bd098d2223d68fe21b88346098835e56b945e03b860200581a62cd835e85f951652f82920d987aa609911e52442630d794ed03bceee2998bb62cd81d286f91de5f6a49a9258a8a27a82620b182b68b4935e40489aa36580ed1b8c7561b852233948f8e8ae518361a835e56d512f0b39e51449cbc2a1a511f44792b50a3c03620195ea57b95f6913828e548a70a15b94c90a3c7620a4911e4ada0ae55240372018762861803657b95f257da44e8aa92b24ada17a0a3946a1ee95221e6c292447428f20187620a3911e548a70a532879a552511f45d911648086ce8384037861880600d98a662b8f5a9c487134d39d725f34037201875e00d854a1ee934ea31879289b98aa8c686ce763a8a21c447931d787920b69e0e4618f5a5e247932f4875e1d897625f286ce2cd982682da21a4ac8ede32fa0c24078d7a76f87139cf9b81152e6be36182da98da69a7a34303834a2a64b240372f4875e20688061d887c29c28d860b6871200d8126152a53a3b7879244982569af8302488911e9d5967d449c65a9cc9a391e4c75e2f48d863f987620b6854a4078d7a94e8ede3aa853676fa635152cbd24a8929a44992ca0c08256957a63500dcfe61f08bd21d787620898036056854a3aa8d7a407928e44ba0d24b287928a996851c4c81a9c288061f08d863f982da1d787623a78ea229392c6085920611d871285e91824ac928e4b2a8668a9986d4b1cd860b6875e1d8846e1499206049a636b1092232f494ba9af51bb1d78079462e2c206994c944ac49aa0950e714da41d410e046410506f41b973e742506f12f84ce74d50631269a49406d01a104a0da10684ce7a0501b4069d7e1119d55406c4ce1289d453b0c0165dc4e3f57a80ba5534deb16385625c643f314983f134bd52a57ba59a58295965728f62b134c4369b8e4e4184c3f74584ce74f4c371d79ca530acd5e3a7a0a21234bcf2c18ae689a402317780212b1c5de8414a83594835a51745b316c97065984a775fa97e66018a026054a639f3a4229a4421f61e821e5104a5b6f69bb22a19b1528ccbd646ea58e2ad49d75f9835a56348df92083464f6488b1cd943120bc34659ba68117bc5ee20b9e061819e8520bc5ee18785ea78f45ef72c9c7617b9c8520ac35e53748272a78be11e2c32e59a443f73f9b5d058c16210f47530058d52329a22e3118ec2412472f5d386f30d794f9185cb7e948437b005a4390d8c35a40642879719cda0e641bb8618bda069880606e828673a9fbe72aa24e0a892ee3078c6a34b9c622b9801e08f834670d87c20c683fa8bc4287861880606e828658081b67bd42871d88b2601b8f362b082862ce8aa6927814e8b580de08a89ea237a9020eb836287293ed0d8c346517953e075934d0a1c3460a194522a0a46d0a1d34e075825f15b954d075c56e05141bb06995260d1944e06dc56e4d3414b98790e6ad783a1051cf8e02e82921b38f5e2cd83769a8957297396021e5a0ae91da46e91c92b653e8ede44591764fb868216a814637a82d1051c3ae32f80b6109846e52740bb9c78016069952657e95fe38194fa3f987363d786ce49093ca02e9e8a96d90ca79740bb57f8dc656b8d9a794402f0d199fa51b402b54a955282b9609005c1ba48880164c7a7664b8888a73340170d78016b1840231d48079005c14a00b81ba2f6922244a93923d681460a1801600a8022222936205092da75c873202e92ea1bc81b603981d5051c1ba861984620a828620b8146a8aa9ca80981ba861906d051c1461cb8c3e9624147005802a06ea782051836206e90c26db41bb48881ba0978c3e30a8dca982938e4c793761d79fcd06ec25e0a1801620a802a06e814258cac61097c1a60528c3e30a835e4bc825e06e8dca1b39b8106ec02e0a1882620b8c3e30a81b9097c286005882a00aa60a05096324b741bb2f58789052c1ba2f3402f00b814a9dc8376052dcae00bc25e4c7825e275802e0528d8e4c8414b30f802a052837a06e802e30a8dbe29690ca185848a3108f3e28c9df61269edd28cc14a30f837a06e802e30a8dbe29690ca18592ea15b8a31296cc3e00a848e77e4a330de81ba4e09395052c02e0978a5900bc25e30a837a0a18016))))) (q (q (q (ReplayFast.packedGroup 6 0x7ab51234d182a1410c4ce6f0426709994f53d0e636332a6a937ad69a1b396d112cdaca6a784b268a4d3b7e5a0c5219d7ca1cc95ed1e4de523e49ecd12ec49a1339de9107c6020bec79213284ce6eb9bce2a19b0d075d8ee0759ba61279c5a2a19da9075c4ca6bf41cf20681ce201934e973886642f90c215894a20be835e52181d652242fb5a696a65b3949a97996d5073c1ce0bea72e31f904642a886637aac5d0bed74a2198dea7ca82fa01d83a231a9a6d0becdea9d88dea12e9f625d288667ca82fa9ce9a6d0bee7fa95a9022180a1865d282fa68e41cf2198dea7ca8c76971a7467fc83a29cb80762018f42861801220690be40e902a40c8652086822e9da81cead68316a8d929693141cf08b974a0738d3a69b42fb41082fa0bd9b066be841e683504341095220ec86c668d84b26ce50432b08b166bda635408de8e0d7a6e1405e77e5524f4321787ae201934e11e9a3537ac80620690c21f0974a2d5c58e9aa48672198c760e8800e7e580769cb8b55377c7324f14b57069a70a20187ba7a39a3611ea0bd219c86631f99f248196f22014867889a0e641190c2069974a9c28de912ec5de0e7839aa778c26004886618085d6177a5f6a779fc29719f8e7f185ee71484b612e9ba52d2df8e9719fc2410481704f89091ebcf4220547a7093a7e217247936e984d27249eae2a19edd0a1d2c20a1478b7af84c6741471335a80ed1aacf7236586a90c0c2de79b83020cb95f257a871255243030c0832e0b743030b795f257a954a532980e36387361e292b2830901e2d28bc20c086011e2c7a28f99066aa695c10c0d54a57c873657a8d8e4aca0c24058ede2a9958e9c28b32603954a57a95226828b5a201887e5708a36245a4910b7c05e0b7830257d95f257a878a180954a1c4933253247131c4879e8cc8b56ad0478b57c95ea57d8bc2acd94ca5528713408a9a90c0c05e51a42df017a7ae57b405f01798aa62b9686acda7ae5c998a21e28805017c05e0b783029eb98a50c0eb3646ea7aeacb978a5c786ee49d94a10b7e7ae59f405f017ab365a0967a945928e83482de9c296390b7cfe23d8a32e4c39405017c05eacb967a15b9625017c05e5a0967a58ea5161e983024a3405f20187624d380ba017989d02ecfe237792b285ea0c25d9a5165f1405f91497cd008c26202e82de0cb80221c482de1e4805e1eb82569b5875e3f88f5a2fca0b64ac8ede85e865216aab2259147af01787120b7875e1e48bd23f88f5a9b58bf24ac912285ea0c240794d259146ef00da2b90b7c79201787123f8802251a8b364e4949a1bb82de54887ae832a09e8868ede1808cd22a9958d0b7c79251a805e1c48f5a201a70a46282de55253933e3828d1e4c0223e3ab36acb87920a397311e4c05e1c4ab2eacd8fe23e388061e4934d1c4c05e3d695f29e487122014017005a48906ac01606a538f005a8614e2c016a035387005a6d94e0c016a3a5377005a6d1019c0160195363005a0ed4d7c0167605333005a17d4cbc0169e64bbf0058bbd068c016068485300588514cac01690b5327005a1594c8c0166da531f0059d894c2c016746530700597a14c0c01690c513700591354bdc01685d4b670058b6533fc01633f52f3005abc54bbc01672343df00583dd4bac01684552e3005988d4b7c01659d52db00594954b5c01688052cb005a59d4b1c01661752a3005a13945ac01645a518f005918d0a2c0160a2529b005a0193ecc0163ec52730059add491c0168885237005a5411a1c0161a141870058185489c0168055223005a95d477c0168ab51bf005a5e143ac01643a5187005a5b533ac01633a5183005aa793ccc0163cc517f005a935447c01695e4eeb005a3113b8c016a0a4d9700591bd360c0168ff4d13005a381311c0168cd4a8b005a66126ac01696a490b005a24122cc01624248230058d111e6c0168a1475b005a22d1d5c01683e46e3005a1ad1b7c01686c454b0059245146c01685a4387005a12d0b5c01648942b70059f3903bc01631140330058031008c022197805e5e391ba48d40231d691ba53d8016017875a0088ef251c875654892728309016a618d7a57a8a4e03b946a92aa0e604f9fd103bcb361b740bb03b835e2ff82620178f5a06980ba0ad88061d887c24d3960e83f86ce827838630d94e2180998e461847a1408bd60b59d8e1379c050adcf5a54b82b653740bb03b826201780ba20143878aa917e4fb40bbacd81a60d78b263d687626038bf24ad917602e952e4fb879a52940bb0058f5a1d8835e6038bf24aca0c24d381a63e38bb60e1950a1cd91869d680ba8f7a53a40782d61808ede7a28d7a2f58aa67e495128ababaa0c6819a54643871d88f5a2c9a06a2ed8bf24ad917648092b28308bee0a486ce0e19f3288193ee87c8eea3b88c8a14687361b89489146d01e3608d8e66291aa20888b28b840ef098851a7d88016098a6822ed805e3d68f8e0d1854a1b3835e03b90ca9a88d8e78c901251686022a9a01629c8bd6) (ReplayFast.packedGroup 6 0x7dc803625e89863688c762f58bde2ea8b7e0668a4e24b869a92c822e018a73211492360ea8b5e63b862e0cd8e828e5881a23343373ac83364a892c21c58ade32e80ed0cdc90a1d8833518be556941862d1a6c036048898631d8a4e9cb822d048ca4e1a681227e38992205a73a917412300d8bd60628bde1a681222de8b76066817e2ff83960e491de00c890a2d798b694192068d4a3da25fa5ca92c8b464c7924a229a5da11b469b00d8bd6293869a25f9f8ea609f991a6c12229380362f78bd62ea8b82066819624b899204fa3da205869a67ca73a3078c2273d469b1d8819a065815a92c869a92e86de11b9f428398c9e512835a5e7898d358c5666ad4c9f1be8ea60dd95f11bec35a05146df3a29df91a6ceaa3ab8d1a0cdd0ce0cd9a8200886ee0d78c9d048c0362e08a4e89389927ef9fc23088c6a3598ea900dc036048801297f82e629f819a0658a4e2ff9f8e0e887863078c6a3aa8eb63588909048ca4e06292d605fa55200c403705f818a293812200d803201f8ec100dc12229386de3aa8c6a373812229386de3aa8cee31a817e0628bfe0e4803229f82e600d8c461d6891a488905100dc18a05f869a04886de95d8a4e3ab8eaa31a8cee06688a60e480320b981962ff8a7e13792061be91de0c7845e24b8e3e517aab280e944e2b88f564a69122433a2c200880360d7960a56595ca625aba9517c17e0628a4e1859f9a1b88d89513eab21c580ed1bed1de00c82e60c78a7e2ff90820e1a0ce4c7a03a38f8b461b88ab51b7c69a048819a065817e0628a4e1b786fa0e5839292e8032481a3da3f78e4e03b851a0e1a0ce1718e3e3b64fdf33ba9191beca4e1b781221be8b9e359c19a065818a293a24e70089923b09fbe0a78c1e0c78d634218e4d1a6c12206681962938d1ab0a8eaa42b869a1b78e4e307a24e7ef89911beca4e89389891b7c17e0628d6635883291a6c19a065817e0628bfe0e4a4ba00c920629f82e68f691e2a468e4d048c19a065817e062815a2ff8db20488ad62b78ae22b986de2cf8d1a2d0a0561be83929eb80320b98b5e9418fca3a0831e1d8869a80c8fde263944b3a985663b3c3766ad4ea755a956e55794b65599f6655f498f0d6835e5bf97966019786608469b293898e08b8b9a11486991bcc6f254d873655e46fb29386f91b7ca4e1b786fb94fa55292346df0488da205f818a0e480321be8cee34792ca17186de2d146fb36c817e062839200c8e3e04886fa260a4b28f5826e2d146fb293a9820488db205f818a0e4803238f8c7629386fa114822d39fdb8e1279da538fc646933a2a11bec17e06280320b98ae22b78ad63688db22ff8b461b8a2a22ad85c641580ee4018e0e32e469b32e87164b24123065817e7dc8da236c8c760628a4e24b81220ca8b9e257895692c91221be80629cc92360ea91de0c787622d798ee4b08e3e955862f1a6835a0d7862e4f8469b798869a57b8eee575469b0dd869938fc33606688ce6a0802200d835e6258c9f34b96052d7c646825a2a1233d0ce6db46fb062812205f8a4e1be832a257822d1beca4e261822d0cacbfeb0381af00c92d623341232938122037a53292c41232938b162e6812239fa73233b9e0a1be91de04e817e08841232938b1604891de04e817e089412331d8ba236c812292186f9048ca4e2c58ba22e68b922df8bfe30c8cb206b813a05f898e048832a81282f241eaab52c5cb9a2df806e233c07e26341af2e88b9a2df83aa00c846e22b81ae8f6831922bc6e2666a2a11bed2ca2298ecd1bcc74e1c795551a0cc4e22d8c86233435331388be89c433b3b88ea50b1ca827c2833a0d49561051c35e607402f32794061bc8602580805e069952605195fe0a48bae2c58a663d88be638f86821b1949e00b87aa609a06a4ac92b64f282c633791aa2a3a36620c88ae3b7969256446830d1946e1a0ab36533468306995260a48f621ea98264ad93ca45d8682ab1954e1cd9e0e1be850269e9c051bcd40601781a65498b5e1bc8c9e80096014cbc3069aa4b5f9aa8c9e580940601781a65498b2a05195fe3f88bb638f954e1cda0ae4ac92b64f2880683091764d3a866407a1f278395ae35e949e2d78bd6ae897be682826e56488824cb95c538fcc9e38f9405051d4060178c9e06995262b095fa051954d510c7ce06854074f193db55c8c9f0d7805d005d26a3ca8b3e29c82aa9ac8016327911d4f1c3760174ef35eb855502ed1124af9069017dc6e0179526acba6a9017d5ea1978ab26279c6e1d7a6aa4f2805e6188dc648a81366e78ef224291864e187624d380ba6284ef3016806a8999ac1017dc6e2ac989e9aa93ca0cb805e46197c683d989a8a48ef27a2872d017c92e008805d4e5c63e18e81d52accab25f14553a1c85512acd44a71ba5ce62895ea0b69c6e1ccab2eacd9526783971924acba67ec8929107cab21075393ad880314c3cd124b0d2a23f452774f895da5778cc656251bb147849a1259939462d06e25d9b2d136e4f212884da)) (q (ReplayFast.packedGroup 6 0x8488a7a971a746adfa34e8ca81d64f895d5243d17e97d48af4c28b822e788ad12cc036005877a017889a0a284b2754428b1f6828a31a823a91a9ee112cc0362269f8e005877a1f681967d18e2638b907e436875624388ae2e0831e2b982a63b08a4a12c490f1f68b9e247930a01b848e48148af00587da06588ad23bebb61de48af64688b1205e4ba1bc477b00d805e15b9ab51d2c74aa88956d08ec23a57ca99a55b475322686f3205920512cd1a23f4439f93886f108ec35a5e5873a607418f2458a3694680162f78ff29b282ea0ca401700d80160e7802e1d4818e0d7877a08e8a36245a11e0d697961ce940a7b2936e39d9ed508ec77a063835a0e7801600d835e608875200b980639181965e5873a502806222c81961ce9c2667982da0d684b23f88bee2f487621f38536419a78a4ac8b5a08e91f65f985aa2698a4a78d477b0e7801600d802e063835a0d7982212c87521d79ee512ccdd237696ca601418f00d802e12c8dd25b2818e0e783764a044b300d802e0e7877a12c956e22b8a1e281955e850956522bc7520e784b255b957e22b950e3d8a32e4af921e5f648af00580360e7802e1de84b255b957e1d48bb623b957622b9f124b6a316557948e4688cce7c148af28d8a4a559955e855920e48591ca83491b24a7950e8c591ee52344b31d4803600b801612c88ad1dcc77255248af363874e7b99ee2226cc767fe477b00d802e0e7877a536857e55f477b1d4803600b80160e784b222b956e2268e465598a061de9f122c88a4a557489b55b802e28d819aa8f8916226a11e3be955e2879ffaa15477b2ed8fe2281877a30148af00d839e0dd956e00b857e532477b483a0d220390651d4c4b200d839e1be894e55e470f01b9b6d12cc03600b85960e784b255b870e12c839e55b8bde00597961d4904a4118ff63fe8c761cc940a9cca72e45aa4ca606475312c839e005956e5e586463cd93e255b873297044b30e7835e55f875212c877a2f7839e00580368938b4a22b813e8be48af0d794e67cd8b4655da67a2ab827e6c5849e71944b30e7835e55f84b21d4cfea54d44b30e7835e12c95761de8bde005803624383920e58b4628d819aa8f891658ca51a2b78b021d4a66e2c5475358c8ade245a11e28da51a04e87524b588ae7e64b472c9957e00b9282559a2fe28192ba4af91ce4879a46301956a2d38eea274955d1d4cbde28d819aa8f891658ca51a5a587522b78b174e38329243d48e163802d12cc77a2f7839e00580363c78f0241290460ad8ffa31d916a7e3948e9d1a72e720a6c612c477b1de8bde005890e2c58ba23fe99d66b68d3a0099c1e2d18b5e98586512d7cb162d78bde1de81962e8a1124484b5f2c580162f7877a065890e3fe9ada2d1904625982252d1cb9a2f7902e3cd899aafb9f992c5c0162f78bfe4138da66b6a32a67a84ca63f490f8be800e34e477b2f7801680d439f206801700d80160b7d1c600b407b24b80220b74017005803600b839e0d6835e01e858e5aa407b0d6839201e439f00d90d2005802e435839e01f83a601b9f361a6890e2c5877a55b957e559955e6918882333920e52391ca834929e965950e8c5880d2c5c036253c59600b490f00d90d2005807e0e9839e00b890e165956d243c07e01b9f3600d802e2c5894e1a68bde165877a557928269188828de890d2c5c596559494f1a69252834894e55b95f6570ac56552494f498921e49491ca69195e656f958a376a1562d389d11a6c69a5708a02563469b2878a06561439f00d90d2005807e01880120028a4aae18bce2c58ec223f90d631d8cf234882b60e7a30eb04418f57d8dda570401700d90d20058a4a4358b420638f1e1a69f8e037a0a51a6ca4a0638f1e253969297f418f8938f220e6401700d8016435818e2539fb62f78699253cbde3c7869b414a226185a046083813a0abd1de0c6418f00d801643583a631d8da640c902a92383a20ab818e257891e253869a00c923606282211a6c0369238c760e88da64a882ae0638716344869a4b04acf1afa7891ded56a0d79811063cbde2ff818e2e982ea0b980310abcad629e930d063cda62f78bfe062a61203286520ab818ea8d8ba5063c01e2e585da30c890a01987e238e818d0abd11e22882ad1a6cc760e8a48e2b9a0de2b8890a2e7831a062819600c87160ad82529c19b561f8425309487e10e9e67a435401700d8bfe7e68a722f590d2435801624782ea2e9902a2d18779005c0367e690d681590d23208bfe47783a68939f8e005999a4d78ace86982b636988a21a64b47259a0562ffa24e7e3a1a6005935d0e9df9a00d90d24358f1aa9da0562f58a723208bfe4ba80320e982e60908ace1b7930d263dc4639b9efd1c3c35a0d7807b5ce80791b7cc2e2468c451a6d2a21c3462f2f79f8e0e8861658f433704e82eaa97403729380360cd813a089433729380360cd91de08981220c6a7467e381dd048ca4e089813a048433701b80620884123804a3a900dc19605f8122) (ReplayFast.packedGroup 3 0x29e800a8ca854d1dec01638987da065877a04e813e22b477b00587da481a19212344b306580161f68e267d1803623b889a2439ada7c0801606587da22c428b00580361de81961f6aa1e3899f4601784b223b889a0a290da8c5890e239894e6b69b81253e78a2b3956e607875e3639e9e19a9d69243d20695392d523bc0163fc8bde38b88ee4148c7e45f83aa72a991a7e1920523bc0163fc8bde1f681967d18bfe31d82b64bd8a7a40ca12223b85ca8caa8b523bc0163fc8bde1f681967d18bfe0e4a32a0cda54e00c44b3005877a38b8bfe23b84b22f78ff27e3890e4e29052))) (q (ReplayFast.packedGroup 1 0x5908a7fba1c60e7a2490cdc17e0cd44b31b494e61ad950d002c4b20058e2638b87da06580362ff877a31d889a97197a60e183a22f78f32) (ReplayFast.packedGroup 0 0x54f005a1de153800a0a2835e00588160e793361dd9ea1153c00a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,2722085075703178204164),(2,8423175953399441),(5,17482305060497),(8,8954173760795212),(10,13457918218792988),(11,66707568),(12,19632032900),(13,16588951862929),(14,4758337235311401481),(18,28367464461),(23,62972000),(25,4511354648157044369),(30,4584537796609622046),(32,9293627406422532),(35,20213067698215),(37,8670640303837831),(39,2272956331817728807556),(46,600830886122019163241494),(47,3027142627265470812689),(56,22586398345),(59,32542149860),(69,1192346509959135426065551),(71,27702433451),(72,8493543890690702),(81,17343110479901),(82,8601647552490152),(83,53551245),(85,4511425704497863851),(87,7259950732288527),(88,12254117392949),(90,66975412),(92,1035021001272032513545),(97,14244565556868),(99,8915898628128401),(104,25547325060),(105,50687585),(106,14248458133124),(107,1040842787685283693663366),(108,8390194910039181),(109,25954172529),(110,615331043145377919940215324),(111,7258857692535430),(112,7259960828305030),(113,14179607584911),(114,8742248285573317),(115,34007765157),(117,8598478662998101),(119,16245767637147),(123,15964965992489),(135,25813924904),(141,14816682486278163),(142,33873248317),(148,2346201994551622183059),(150,25811255354),(151,32227483164),(152,4584537727890158156),(153,12382413010965),(154,31859496607),(159,55666837),(161,24204890277),(162,4312667256371618400),(163,2347210871236223877148),(168,15147331840165),(171,10947103626372),(173,17418570550477),(175,4405824854203963),(177,27430829132),(181,6695977263631492),(183,34154316447),(184,7332599869283460),(188,17488635880619),(190,8601230931728469),(192,2347284584148238659680),(195,21244179484),(198,21381065870),(199,25543128214),(200,25543128206),(201,25543126158),(202,605503752594999872791581830),(204,33327489144),(205,14110351499915),(206,4620675314307684521),(207,33864360060),(210,50412688),(211,4584536069483031069),(212,2021311739013894660),(216,25817016349),(217,4477021444660777),(218,14045636759617),(219,47270107721),(222,11770663865476),(223,26745981390345),(225,34291436772),(227,33750599818),(231,66158653),(233,4638654665743239360),(237,10348541979414031),(238,1035019521879137340944),(239,3465180049303437351),(240,20217633197577),(244,16929599869575),(247,4437993235179973764),(250,6415949296652455),(252,8105553995845254),(257,11429480527913),(258,16800080815780),(259,12674084645129765),(263,4403831617890887820),(264,1108825958294313782799),(269,15965241767977),(270,9024614858057907),(271,15965772369962),(275,8177094318133820),(287,5372203513187933706),(297,27961935952),(298,33886691565),(299,60118669),(300,13218614374940),(302,16248979640381),(309,17209454072986),(310,2254761082879938439740),(311,4006951485453448335),(315,13079533346343),(324,16039071025805),(325,4294756899263379503),(326,34290390244),(327,55399466),(335,7261128526208650),(337,32122162831),(338,2301041589711925258906),(339,2365497000303707635345),(340,16386692308646),(350,16518489919584),(359,8460287827070629),(364,4582424599261642299),(365,10770410850248213),(366,10774259140945426),(368,32409246401),(371,17142198389896),(376,6633563740605301321),(377,9024338374513288),(379,8601228515792949),(380,16791486146613),(381,8741766837915785),(382,32795871285),(383,2273100658525699920039),(384,55673428),(386,98321),(387,2301023610705018198696),(389,17280318675652),(390,32792193077),(392,2273154701721228365991),(394,28358807612),(395,4565960655921826436),(396,34421950605),(397,66945711),(400,64317077),(412,13484358689135164),(413,6697285059637303),(414,10911423485731878),(415,6133853018201734),(416,1035020966297852989444),(417,34291966677),(418,4331843912636899470),(422,14183085416988),(423,2256065243030517304),(424,6732263973013640),(426,8773989956129924),(427,17616629423659),(428,8738255407182377),(438,67158044),(439,4565926848232004250),(440,14661581083782),(441,17068247773737),(443,2347284864796977341024),(444,8317624851709585),(446,33873262621),(448,8460704180426383),(449,4294123924717380228),(450,15965241806889),(451,34404387461),(452,16662251817131),(453,8813030826404499),(457,50362933),(459,32259498036),(464,2328621563735804318860),(465,4406370307436085),(466,50380861),(468,1192254275639115345378961),(469,17144094510261),(470,34023001316),(474,34136949311),(475,17480564685887),(476,8740275519004),(477,13218612805148),(479,17480564637212),(480,8950048045432378),(481,2171499380150898100378),(482,16245756829756),(484,8319471002638396),(486,17556950056117),(489,12531012810388),(491,73786),(492,1607717486397611079196),(495,4405820148964893),(500,17548074373782),(503,6768549334431375),(512,61921345),(514,26881366665),(515,17480562540060),(516,4584115650305515036),(517,4313758868615013007),(520,16661581501097),(521,17350249519253),(522,12531129412660),(523,8882981862693473),(526,28357499529),(527,22280832846357),(528,4638442456232577172),(530,2236315538518929937036),(532,2226983481062397931158),(533,16796193483397),(534,8178539054834309),(535,81040),(537,33317503037),(538,9024613790093509),(539,14595962014349),(540,8178469798251177),(541,4566454199212137643),(542,31865277069),(546,33860647483),(549,8177645701649031),(550,17349583166117),(553,15833181032070),(556,25543122052),(561,293118331709358220108138552),(563,8954181155116172),(564,4439755275991616150),(565,4439755275993715350),(567,24200683572),(568,14389802781321),(569,16524806543015),(575,15970888681608),(578,25543123588),(584,32408182473),(586,1182781566841635642356874),(590,8316999641102392),(591,3877714062514761),(596,4511425017169654925),(611,16386971770993),(612,16245767637132),(615,201523),(618,7332601479900804),(621,11759150178276422),(622,11757088458445326),(623,6893260553058295310),(624,17557083487415),(625,7042725926171676),(627,2310138190942297470095),(628,11759152459977801),(629,26893926472),(630,14321487285390),(631,16383207117966),(632,17551302418065),(633,16383071587470),(649,8742249091666085),(650,8460705126259886),(652,2328657591087697848468),(662,4620284494135470604),(664,98448),(667,17419511098025),(669,8458432407446080),(672,14044584515614),(674,10671554890884),(675,11969020535539732),(676,11970670340647444),(681,32805067465),(682,15147331848340),(684,34020057184),(685,16797136160916),(686,4477019979292237),(688,66450113),(689,32796919861),(691,13218592358969),(692,558200063828146558086152),(703,29978615465),(725,62995497),(726,4476814218793527),(729,4602202830678086303),(730,8495405637407428),(731,2255781086920203805),(751,17555868975791),(754,31721080973),(762,1118157697169370673174),(764,26267917806654),(769,24202299093072),(770,12674635349135400),(772,12886153900104750),(774,7011619336587609122),(778,9058976875225740),(781,47249981),(783,16799270758436),(784,161290541498617498616967083661865),(785,2337664474302238790810),(789,9021512001528332),(790,33885641449),(798,14594315676181),(804,31862131341),(812,8142874722520726),(821,4229835351150095),(823,213845),(824,7984500742729),(825,17625669553880),(826,16662521303753),(829,615326643832337383469120570),(831,17556951130837),(834,12240135417397),(842,4331668884927631013),(843,315037371840468351246846163996),(844,17075106320552),(845,17074703667368),(849,9024342813431977),(851,7516304245514867754),(856,25815466049),(860,53304491),(861,8390129952855210),(863,3626842835252187268130),(864,17281132122852),(865,21231596573),(866,31720024200),(869,24601498756),(878,2356508169702435035326),(881,33885903564),(887,9908505572880),(889,3756204266270320526370),(890,8738253796569640),(893,2021525393107865103),(894,17478126174783),(895,32274501324),(897,4406374602403381),(898,13765127213084),(900,16592452820682),(911,4548371009276034707),(913,17487022103726),(914,32123737738),(918,16040144767620),(926,302766098836366164282346556),(927,13079554325564),(942,8951010106334816),(947,25815450158),(948,4602237942708659886),(950,17212950832818),(952,17557218513577),(954,8916310954431121),(956,4293595815001793156),(959,27831131807),(963,4620602326289250354),(971,17548072537759),(976,17074683957801),(977,17350658468020),(979,27430787100),(980,16383207119558),(985,34425136853),(994,8953906156130998),(998,13245351814817880),(999,47262347),(1002,15899748553366),(1004,9024343620575952),(1010,34425137384),(1014,16449638321798),(1015,16593532572296),(1028,2292234986791676472),(1029,41448476),(1030,16248979672105),(1032,45693998),(1040,8319473549343244),(1041,34426185964),(1045,4511953607518947994),(1047,5916930096207273545),(1048,5992631518906376),(1049,26267917802558),(1050,26267916753982),(1051,31736285288),(1059,17626477227246),(1060,16589230005905),(1061,17626477223102),(1062,9024755113737870),(1063,17557085609150),(1079,7081983121665035268),(1080,203559),(1081,32128194189),(1082,8989158844772530),(1083,22962928652814),(1086,156425),(1087,8456771293439527),(1089,199439),(1090,3699591022661129),(1091,207631),(1092,7732335187937758230),(1093,215833),(1094,8738942889259560),(1096,15147331848357),(1097,4477021458573886),(1098,4403832713893959741),(1099,31703726089),(1100,16520376848465),(1101,1163845406285400875548305),(1102,5316783586016496644),(1104,199463),(1107,201515),(1112,17143954770068),(1113,16860340898436),(1115,211767),(1117,215863),(1120,8777570214824072),(1121,17549412344452),(1122,15971023931496),(1123,17626474858686),(1124,208751),(1125,16593392058001),(1126,44912271),(1127,16386966265969),(1129,208709),(1130,7588219999861902358),(1132,215881),(1133,217929),(1134,55399588),(1135,12048901414532),(1136,213837),(1138,211791),(1139,217935),(1140,16383070510219),(1141,14045795392137),(1142,39489129993),(1143,21380273284),(1144,8425243860378778),(1145,17556950868681),(1146,8989158441309839),(1148,7444104811786046486),(1150,11689678545656332),(1151,208745),(1152,215929),(1153,61953164),(1154,4511425704498375309),(1158,181065),(1159,220001),(1160,17418972417205),(1161,14664815949457),(1162,17349573925472),(1163,6415535501506607),(1165,11633225438345),(1166,203625),(1167,7641972874761),(1168,1155123526658519496760),(1169,17418571602662),(1171,1796800323162938719647804),(1173,17556950050991),(1174,217969),(1175,17557486927023),(1177,17416687291012),(1178,33480354509),(1180,17557486927029),(1181,8742245459087956),(1182,9023168515707452),(1184,4584115652720885788),(1185,17143959761079),(1186,8775229330510472),(1188,1155105404916419293237),(1189,2310120247737570400922),(1190,17005178898615),(1192,33485083876),(1193,17350658477748),(1194,1173570163732780195902),(1195,13081309175465),(1200,8777707670325464),(1201,34290918078),(1202,16662522088653),(1203,2183408072502833207),(1204,16452050296461),(1205,14107126602374),(1207,2356454087879030559374),(1208,9024756732226223),(1209,17557485093547),(1210,8776055570896006),(1211,3644901477140733068),(1212,3428903928484924548),(1213,17626471423647),(1216,4620463519938734761),(1217,9024756204031204),(1220,16449638323879),(1224,8667955132437636),(1225,17557486951661),(1226,8918308121813133),(1227,62971935),(1228,14663198523025),(1230,27955369608),(1231,7755225462302373),(1232,4349895411041837583),(1233,7755433906367141),(1234,45686830),(1235,25954172462),(1236,4477021459865117),(1237,8606197249565),(1238,3826243865606654528),(1240,2356399446548370248359),(1244,22832771085),(1245,3428763190996569220),(1246,16796053751861),(1247,16724382280342),(1248,8988675925962415),(1249,25949978244),(1252,5604642716716164),(1253,3537202802853222485),(1254,2292092597885236783),(1255,7755433902428325),(1257,13217531190288),(1258,24196966416),(1261,13213492346896),(1262,27418204176),(1264,28491950096),(1265,62971969),(1266,62988400),(1270,32262643776),(1271,16034633436815),(1272,55617565),(1273,32253747312),(1274,16796049549956),(1275,21319294414374),(1277,6766963651000848),(1278,3699725372759565),(1279,22586347536),(1281,63012976),(1282,67178556),(1283,24465402896),(1284,6132957773329423),(1286,1894366181060255759),(1288,2183901960054546488),(1289,14038125787661),(1290,16455824417484),(1291,4265089108316727),(1292,66134140),(1293,33323806736),(1295,34129116176),(1296,24607800964),(1297,2374971764676184063121),(1309,34421688380),(1311,13217537481768),(1312,15896924983431),(1320,33330098216),(1322,32257953857),(1328,16455282543241),(1333,2180686441777914810533),(1338,17479220362780),(1353,32260022326),(1370,28476211228),(1376,13483394603208784),(1384,14183613110337),(1385,28507678796),(1395,17345007384654),(1400,3572702457211719815),(1412,4582424186944781864),(1413,62215823),(1414,29978352703),(1416,13080099372694),(1418,114368),(1419,2292093905975681080),(1427,13769706606622),(1443,19094599697),(1444,8777703231672977),(1447,16589218718348),(1448,17074704208584),(1452,29175135886),(1453,19095687185),(1458,16383072353937),(1462,67230372),(1463,44648588),(1464,34287480484),(1467,32796657811),(1474,1019239474343902649006173192),(1476,14312745760785),(1477,16731107859630),(1480,16447353737383),(1482,8738255407182388),(1485,16245742139409),(1489,16378089732143),(1490,44121128),(1493,17478117518876),(1494,31174195241),(1497,11056284949044765),(1501,2291727934576021056200),(1502,11765270238502474),(1504,16520375738938),(1511,17480549725760),(1514,33885903591),(1515,12045542301316),(1516,8667953517373066),(1517,17556950052511),(1518,32139992228),(1520,16447353732758),(1525,8458281114956828),(1526,47277458000),(1527,3681987377532010513),(1528,7261750336723520),(1534,8882981871606336),(1535,8599512944781884),(1538,15902170780814),(1539,33856222748),(1545,26267918560815),(1546,2254868677379134655029),(1547,8811378313599627),(1548,7332595706436740),(1549,8988393650863758),(1550,5849965724193288),(1551,27417975433),(1552,28506649177),(1553,98335),(1554,14179603651209),(1555,2021525599668948495),(1557,14312477325329),(1558,13449173906783279),(1565,34279874207),(1567,14524141869116),(1569,34271477380),(1570,8248834508279973),(1572,17555867406990),(1580,28367211157),(1581,50157199),(1584,16173550358155),(1587,15344344267293),(1589,58542220),(1590,8883520318764572),(1591,58545292),(1595,32793761908),(1600,8389227854764591),(1603,12530342776457),(1604,10351222444547111),(1610,15828877396617),(1611,58545316),(1612,17479206497888),(1613,15964957594121),(1615,114340),(1616,25811271708),(1618,61980324),(1619,2183901135422660664),(1620,12674015933009960),(1624,55388804),(1625,52239814153),(1626,17478142443583),(1627,15349981674557),(1631,2183901960056381496),(1633,17556413734078),(1638,7614488510817957),(1640,24607800986),(1643,8600337578502716),(1653,12599194104977),(1656,16314620021413),(1659,1164166402032514649606),(1660,30645766797),(1661,17143954774724),(1662,50675246),(1663,17556538482335),(1664,47219252),(1666,4474473593468471),(1668,8177301155289736),(1669,24754744250937),(1670,17693038444175),(1672,27952979976),(1676,27971623559),(1677,22855880746),(1678,38867004),(1679,1182781566489441867209354),(1680,4620284494134422024),(1681,47270111824),(1689,34402799657),(1690,6696735323741704),(1691,31182098473),(1693,26267915415087),(1694,22992986767),(1695,34558303981),(1698,31718449284),(1700,1921998196476869644842),(1706,17479216185407),(1707,2236405646243181450409),(1709,25815466030),(1715,34273579167),(1718,61429389),(1720,16452322942635),(1722,161299129546616553479378434550812),(1728,4401786243832358924),(1732,4277589541349825160),(1734,9058908433383055),(1735,61950092),(1736,17075108172456),(1739,31181576296),(1740,4439649310021334675),(1741,67192972),(1744,1215939914241598505959057),(1749,15903372436649),(1752,17350658477780),(1755,67196044),(1759,13079554325560),(1760,61937720),(1762,9023985629319692),(1773,2143574241583153836556),(1785,22457688201),(1788,16240650778638),(1792,2365533029099117038225),(1794,17549286530704),(1799,33736451730),(1802,20217232912935),(1806,31864463501),(1810,4511953607512106637),(1811,39487557135),(1816,17418832677012),(1818,12254117392437),(1820,16240652349460),(1822,8601302889474189),(1826,17338547094044),(1829,98462),(1830,11704628443183),(1832,8386960789421713),(1834,32930613901),(1837,31182112809),(1839,47259700),(1840,44648504),(1841,61953188),(1844,15965778661437),(1845,67196068),(1847,16317441463973),(1848,16518488317992),(1849,14312746809361),(1850,14661451063437),(1852,8314796313430025),(1854,8319551822711436),(1868,17620146364477),(1872,17623904475197),(1885,61974029),(1889,23398792854),(1893,3536811502715556885),(1895,31988440120),(1903,16798735463021),(1906,31718406200),(1907,4331669437105918089),(1912,4584540963213748365),(1915,8601235769321576),(1918,67229866),(1922,8495816744976017),(1924,5957657219636364),(1925,13078079019652),(1928,4548368742997065756),(1929,44113960),(1930,26887657097),(1931,6902755718431516684),(1942,65885834),(1945,11770663341188),(1946,31856872073),(1948,34132786272),(1949,4403830231661834261),(1950,9020679700910648),(1951,8493685769052814),(1955,23395352622),(1981,34132786273),(1986,27430797388),(1989,16520105220704),(1990,2272956331814239162006),(1995,8811378329066123),(1996,50497644599),(1999,8742592823282888),(2000,32125832847),(2001,25543124622),(2002,6597218146119605291),(2003,61429403),(2004,8918855859934362),(2006,16383071298190),(2007,27836912270),(2008,47266868),(2010,22590046248),(2011,4265433108353577),(2012,31855302282),(2013,31855302287),(2014,1034912703362023575055),(2015,64317093),(2016,15950986367525),(2017,104107),(2018,22183746186),(2019,51728549),(2020,8495681051632267),(2021,62215818),(2022,28506688165),(2023,9059458332065983),(2024,27432946341),(2025,22995357327),(2026,16930540704391),(2027,2021522501789294601),(2028,8354875116201114),(2029,32930613892),(2030,64309909),(2031,30648912525),(2032,24203315853),(2034,16317162541221),(2036,16245767616140),(2037,27425315465),(2038,62215821),(2039,17349582640293),(2040,53552781),(2041,24472538767),(2042,17419498512031),(2043,62741675),(2045,12393575687306),(2047,12709263507476496),(2050,8670639898856598),(2051,25682597543),(2052,41756302),(2055,24198325389),(2056,24206191245),(2058,61955236),(2059,8178677569393288),(2060,4511953607518925965),(2062,4511425704496542861),(2063,17144231334569),(2064,17143951617705),(2067,15829952974479),(2068,17349582627469),(2069,33477200549),(2070,34291970741),(2071,8742592823282856),(2072,8742248823245992),(2073,4511425704483954829),(2074,2292234779155800126),(2075,27419548298),(2076,15828877659785),(2077,17626477194911),(2078,33317468177),(2079,32122949261),(2080,28642218644),(2081,2254617815286635663541),(2082,17625670871253),(2083,17625670855349),(2084,8988599809293969),(2086,13378805574973500),(2088,14316640475275),(2090,2365785726222466402504),(2091,51304494647),(2092,196477),(2093,2292234987857541149),(2094,8310941580283401),(2096,213885),(2099,34291966669),(2100,211839),(2101,1173497824663765557310),(2103,21380014731),(2106,10915272582786613),(2108,34426684063),(2109,34290893471),(2112,17556950048415),(2114,16797136956100),(2115,17349582640361),(2118,16796599294612),(2119,14252096437905),(2121,28507712141),(2122,16518489890862),(2124,2328621563323759043738),(2125,8142461599575702),(2127,2255218202857973768),(2129,31320002725),(2130,25547069087),(2131,4477021452531255),(2132,2328621563667356427418),(2135,17626208774837),(2137,8177921656443525),(2139,7444104398663094806),(2140,2292092597885238331),(2142,213819),(2144,34426173604),(2145,66446017),(2146,4406377427798072),(2147,14317183640199),(2148,25546276491),(2149,6167317657489540),(2150,14595956746893),(2151,8493679984059018),(2152,8811239547181722),(2153,17419644021429),(2154,5912987796190301192),(2157,4406377427791901),(2158,17419646130381),(2161,17626208786637),(2163,17557489020575),(2164,25854794588713),(2165,17557487739597),(2166,17556010557156),(2168,19364385929),(2169,30645766805),(2170,16386434642598),(2171,28497488530),(2173,34291970773),(2174,5912387943879447048),(2175,5984586550283639308),(2178,13237652943826473),(2179,17419508744885),(2183,17557486919327),(2185,34021169307),(2186,11702191016468),(2188,11547633910583816),(2189,17626478013678),(2191,13237654554439209),(2193,22994559117),(2195,51734693),(2196,62740106),(2197,8670227180917398),(2198,13218598928441),(2199,27425315460),(2200,14539889450458701),(2204,1034912703361480397316),(2205,5984586550283639364),(2206,8177645567419016),(2207,4169151857939541654),(2208,12599194104974),(2210,8668436842238614),(2211,8386479753870990),(2212,4406377152540189),(2213,16039743163012),(2214,1164166402237867499014),(2215,16448428265094),(2216,23932512403),(2217,26267918564407),(2220,6677217972756),(2221,17557489016479),(2223,53549703),(2224,17480430476334),(2225,8988395661241998),(2226,17138985554577),(2227,27432131210),(2229,27417975428),(2230,16588827087505),(2231,17350254516970),(2233,7754883076790411),(2234,26267917808190),(2235,26267917515835),(2237,3947873819172879),(2240,13449174320455215),(2241,16518485696540),(2242,28096404105),(2245,17135757513375),(2247,20036262538),(2248,37821063),(2250,8812409392309419),(2251,26267918593134),(2252,26267915417135),(2254,17555867385489),(2255,17557083483807),(2256,8389854532038313),(2257,4582419226525726255),(2258,34273584287),(2260,8988608013636778),(2261,14038138165892),(2262,3970782161138707109),(2263,2292128675074182199),(2264,15695473642125),(2266,34273574554),(2267,25854793257527),(2268,8176540945817732),(2269,16524814698700),(2270,181071),(2271,28507736741),(2273,1923176782841803964187682),(2274,34291970798),(2275,17556950077656),(2277,17625670345385),(2278,66970305),(2279,9024342807637673),(2280,22967089928777),(2281,16864778488461),(2282,4348800023405075594),(2283,31049995919),(2284,17213353486002),(2285,7084107420474503),(2286,16383207118025),(2287,27955371141),(2288,19364911748),(2289,8883743705385140),(2290,6903672856501586966),(2291,3609291587867405340),(2292,28493292685),(2294,37558921),(2295,13378667734673980),(2296,17625670849193),(2298,15967526408840),(2299,29986482867),(2300,12048634290823),(2301,15967526408868),(2302,31452649103),(2304,8177094996856965),(2307,4548370807282558100),(2308,1324406191591051335331862),(2309,8494304110138001),(2310,8988604113436305),(2311,32123737741),(2313,2292126543291644975),(2314,17349582608037),(2317,34426180325),(2319,17555861104815),(2320,8385585164082730),(2321,26881365641),(2323,65057308),(2324,8742555639325),(2325,17557084275375),(2328,17626206423733),(2334,2021525393510518287),(2335,29980716206),(2339,31856872068),(2343,17418833472196),(2344,14321480180360),(2345,3681987383844184640),(2347,31327619725),(2348,16588423123601),(2349,26130210396701),(2350,62740111),(2351,17556546639550),(2352,27567399557),(2353,32677944012),(2354,17624996049468),(2355,17350658451109),(2356,26332602867273),(2357,8388202029718660),(2358,8918235100058308),(2359,28363003964),(2360,33873230365),(2361,17479206497820),(2362,16106311741099),(2363,17548074368662),(2364,4402421075440597034),(2365,8777501914781349),(2366,12529940123279),(2367,8460701361315983),(2368,4511425704497856147),(2370,14312462645291),(2371,4638196294064085128),(2372,49888915),(2374,14321487258247),(2375,15969947823752),(2378,4405824851841595),(2379,16588416033422),(2382,13378666921752635),(2383,31856872077),(2385,5588725114964827689),(2386,8811377792983181),(2390,14587878482447),(2392,34129116257),(2395,28398205034013),(2396,17557086395582),(2397,8495820638098089),(2399,4439931887864602281),(2400,31720020613),(2401,32267886676),(2403,8883537143519924),(2404,33885114060),(2408,16797136145029),(2412,24204447887437),(2414,24202298040397),(2417,31856873637),(2419,34291942047),(2420,17556950080692),(2421,13219680297102),(2426,62740109),(2427,55617600),(2428,14315699609660),(2430,2347068200328217056398),(2431,31853726340),(2432,31853726345),(2435,5660993815908733978),(2437,55650955),(2438,32528492181),(2439,16800080816804),(2440,17626208783053),(2441,31183161448),(2442,8175923277681316),(2443,17557086397166),(2445,65092728),(2447,27425327757),(2448,16524545464485),(2449,16524537583269),(2450,31326309001),(2451,17281662946454),(2452,32128194186),(2454,24206058500176),(2455,33886689996),(2457,24202299088457),(2458,31328406153),(2460,11704360836745),(2462,34022468292),(2463,41468474),(2464,33864349793),(2465,26887408265),(2466,14663736976548),(2467,8775843361131652),(2471,7258857692533897),(2473,10351427123695119),(2474,62995568),(2476,17142344150709),(2477,20218434833935),(2478,17276559788172),(2480,16447352950406),(2485,98879),(2487,13217537516096),(2489,16448428265639),(2490,3716533002084563996),(2491,15829951401609),(2492,31320526473),(2493,9059251231756456),(2494,16378768200327),(2496,8139638313653380),(2497,28501158532),(2498,50687663),(2499,9059457927859368),(2501,16448426692230),(2505,17548074373791),(2507,30645766793),(2508,61164169),(2509,16036111405223),(2510,31316855437),(2511,45700749),(2512,11980184308365),(2513,31853726349),(2514,14321486209675),(2516,50380858),(2519,31855302285),(2520,23398797477),(2525,25811271710),(2526,9023791847809191),(2527,21231858716),(2529,4511425016630686861),(2530,25817563190),(2531,16592453607631),(2532,33864349792),(2535,16589222919825),(2536,8387168023956622),(2538,13484220849641564),(2539,65397441),(2540,16245758416976),(2541,2217904083270107237518),(2542,14319173534268),(2543,4548370463685167252),(2544,19352551964),(2545,26267917517371),(2546,23397974081),(2547,73793),(2548,14319194284686),(2549,24607800974),(2550,43063434),(2551,14251951205521),(2552,12531281242258),(2553,28398221296187),(2555,8883536459272252),(2558,66976449),(2559,9023993152580152),(2560,97345),(2561,131137),(2562,17074032578728),(2564,17557479561867),(2565,31736814756),(2566,7261737586039324),(2567,14317177346187),(2568,4404040385506124853),(2572,23380887906869),(2574,26199199117886),(2575,2292129433133546552),(2576,27835835019),(2578,4638583953396432543),(2579,34157455389),(2580,4330716830105901632),(2585,51035544123),(2587,8671741968487078),(2588,16386692306598),(2589,16933634019990),(2590,8388202044415633),(2591,8738255396956188),(2592,17626478008540),(2593,4402420663123736612),(2594,17066873090588),(2595,8883537143519956),(2599,24202298039885),(2600,62217387),(2606,8987161398162573),(2608,2292234987869616190),(2609,34124133984),(2610,17626474049183),(2611,16655795965586),(2612,17350658479828),(2613,17350658479796),(2614,17488635882218),(2615,17350657147575),(2617,8811378329081498),(2620,16799270758508),(2621,4006810749039628455),(2622,34157491941),(2623,31856872085),(2624,15969940753553),(2625,17074704208552),(2627,1173364702432691474763926),(2629,2051487103507484191878),(2631,3736100264967216262),(2634,16451776092296),(2635,4186954599251923601),(2636,8671741968469127),(2639,8742248823246024),(2642,12599196731528),(2644,17557083483823),(2649,9023792384938641),(2650,17557084270255),(2656,14320673301132),(2659,8813030684322482),(2664,17212540022453),(2665,2292127780511710255),(2666,26130208045115),(2670,62215835),(2672,15829951401615),(2676,4638654321203183785),(2683,19498866769),(2686,3681987379683697216),(2687,14321488044679),(2689,5987719060522049101),(2690,4511425704498371204),(2697,8495335842613384),(2700,31998188233),(2701,55405747),(2703,16383207119502),(2705,16383072362129),(2708,16799272331324),(2709,6633563740605292617),(2713,16931750506150),(2716,8777498014091400),(2719,17143540566152),(2723,17349582637227),(2725,8883330574543013),(2730,9058976347293836),(2733,9023792653376197),(2735,24199899780),(2736,65887403),(2737,5588936221332884502),(2742,20217226874383),(2743,34426678943),(2744,8315758391094823),(2745,17557486923423),(2746,45700751),(2748,15829952974473),(2749,8178604277584548),(2751,28507685469),(2752,21247109770),(2753,17624191787625),(2754,14179604701327),(2757,16236065856008),(2762,66945695),(2763,50687647),(2764,8602973934139),(2765,50683551),(2774,8527906587098770),(2779,8883537142995668),(2782,11979775302696),(2785,14114511200901),(2786,14680275274194461),(2791,17556950848169),(2792,17139791915668),(2794,2291987044768715311),(2795,26267914632251),(2797,24607800977),(2798,34288004767),(2803,16796194523781),(2804,5315868105148994566),(2807,16593392080073),(2809,4620675443810980007),(2810,2365785688831270932647),(2818,4493411031109430934),(2830,8918854247750298),(2831,13766487249542),(2839,17480698911902)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31594,get4 s31594 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31594 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc80e604e920640a90562598a8a08945e33d1846e09b81667ee8c2e217a63648d85e2085944604ea64276fa7b1178cf4611b81667ee863a09b885e48d8806432802e0e48c2e3079206370925a1fb85e25eba9ed496cc2e3078dc26d5a3429c2a49e39189669d245e34818d7a21788061d8a63605983921fb97ae089855628d8dd217899320a38e0a5e4988250b9851382d06a4ae925aa95832e59945e37bda67e3d6906a85c92ba2ee925a1788e09511c9ea20292369d2813a44c4f470f383d6b174aaf132849a6d44167731816640c8aae42d90c63d19446964892e4edccf22174f477318aae43190b60598c6e40c91ba5b7992e3d18f3e4ed8ec6261941a819a7bd511dcc62ab90c6059903246e96de64b944651e8f164b29cc664b91ba05990322ab944643190b631b8ede35e8dca7ec8baa521948e79ca792a30a635523d96a9c29aa9521dcc605990322ab90c664b96de46e944651e8c6e3729fe27ec8a9e069a7e151ecc6e963a3c680ca65d511c85e51196de0409fe20bb54472ab90c642d9cc605990325064aaf731816631b903246e96de64b8dc65ea94722ab94463ee9f3e489ab6d511d6de731816640c8dc625d84a698993e739da6a92abd6de731816640c8dc625d84a68b78d565ea946646e992e81993e6adba0827cf8aad4f9dcc605996de40c8dc625d84a63ee8aaf9898e764f9416773196de2ab946651191ba64b8806059a0662e8907a40aa8fa51cd4667eca132370902a80c4aaf73194465b7814e368898643090b646e992e51c865a1938aae81954735128829513c65a1868829511d44e196944e46e96de64b9cc6201864e51190b64308e9651ca65e987868e069846672d9f6951cc13a3689471511d6de01a93ea731992e46e946e26099f6513944612aa8de98754732ab9a3d51bd466371902aa82544f5139f61519d03a2618dc5517e4f2125a885513d6de512c5de17ea022186541b24b8cf11ecc02e0c0a67e0d79c8a1ec9ef54ded37a7d84f4398588421869f61237cf425d2416718688dd057c15e589816659c54171b8a7e148ac24e176482f20b9229237c65a237414b1238c2230e81494fecade2b980b1395db9e3959ba14f5c14e05089860409f2e40aa1314f4cc7687953cf6e29bc54efcac620aa61e30ea65ea0553b7997a88d4eacd5e31d8dc94e7db4a1269b79055cd72ab081554e3d7aaa4f538b68094e530dcc36735536f12f9cc94d7c10687853377dc800e923531fa28a02920ac82a0749cbd4c3da020d8482b680882a0d8c3625394f7b27ca27530dddfa94f9b6d20ad3aa861881a43190b6a1394fe54094e253d95060088d9a30d81a60a9882933adcd67ef9b6d2dad1ba94f91f524fcd7a24f48532488a722cea87684d8f7a2148cea2da530b837a01248d4e6303589091a0ce621a046df30886dd2b3c7f22b343372cf83354b6c0265ec529f1069419492c06e492435301183514a5d39e0a850132f09011498c5024fe42973b582f108dc29608d52533b280ed492c5de60a511b29f9c49204c81200b43df0aa83dd3eccfae3ec49c727195453f7cfde39346e71b9911947dc51e47bc49a12899c9212cc2e30e8d5e21251c77e3a5fe26451a34819f8a731517f30c8c1e6ab434f177834d45ad59a0d697ed447d206a3f96dd43ac63aa3f4f33328a7793c8eb0a34e4f1b7159d967684f033c0994613399393c0c4be13199c93becefa13184ce6944efb69784be6b04ec312f9d213a9c4be6954e4312f9d1d38ed3d24f393d644993c138bc24e1944dcf1339bb9359c35e523447f35280fa11f4d3b03f80a600c4d13021913a4764cf3008a635327d8e2134999d1c4cc961c446d73c786590a2c7260a287321c794e51aec6d61ae8bcd2c5cb164824bcf5db835e5434b5f4ed94152d3e4ba0894b4b606835e55d4b4758582212c5cbda8664abb2ae8e6a39c9f252aedf0e3979f112abced640143eb1a383e9286e68e4a149fb56993c228689fa61c49a7a068a1a27ca4164ef494f55f957a558956e2ae9565243ce828cf90cd1e0d0ae46345b316c878123bc16a81d48af5eb8349205c96e4a5477b156868e155468b08686891d4c44a64d46f73948a1628195a21bd470f29d835a1a646f7a148a065fc46f35969656281965d19cdfb231c8dc9153cbc282644b3294a9810cdccfe43a42a719ca0ad0a2d4e20d6972d063cc6a7ef9205002c0160cd908600d800a7fb875200583364218036002854e7fb828a0d7818e5c582a6205a48e00485d612c42a700280160cd90861539fee0a2835e7d182a60c944b38d2877612c9e427649e021c986f653842a70a982aa4b584b21dd9b7d153c00a7fb80160cd9086153839224246b71ad84ce1269dc51adde9e1289da5153c0160cd9086002828a1bc9f8e0d7803631d889a40ca7460e88bde9688076075956a961857e5314337002801600d854e31d8d522268bde3fc818e3909fee32a8cae41283367ee9f7e8a886b61b4d2369cb46b71c391de5788031) (ReplayFast.packedGroup 6 0x29c93e1327c04a6328a8663c441f29c8ad639f98b23d280627eda48e32782fa10793e24e24c9f32791d613498ca18798f90bfd92663e82fe6774f4b2b58aea2408c6a62c8e7e2668a7a29ca14637a8d1e348851e3d2a6460be862a4f8a5ee1cf94f1475cc9e647861e6814e7f2668aea2b59fc27ef8c6a475890128bcc6a7ef499b3618a4628b8b8e2ba8aee2dd8ad639f899a31d91fa240a72e37a84521479cde357a42a0caccba0ca92e6391853620151fb31d8dea1479cde33e9fc939fcd8625d8a4a89191f538fc51e37ac49e12698e9361caea2b588fa2efe73223d432b2e58b922e38af22dd8a627258a4a837831a06283290a9c2a693742f329ca8a28ca8bbe0bc45171d6a329013c04e3a78e963a0849e13281ba76c851676e443f127843d184d39e184861e6c24afb58186ce54b4aaf12784ca76a49cf4e596dd24ddb5e1269b99229c8a61269b9a3999ba1229db663999b5d1edcaae39f43ab582835e62a42a712f98d1090ce667b040eb51396ee09085fa20a402b0a98dc603a802a0ea8e9ea289f9600381124e18683089885d145c9361a043ab00a8d5e0a98dca31d80ea6cd433f9a0a7910a9c81a00a8d5e8618dc2317a64637f80ea42f9b2e0a988de09ac26a0c3c7c2a2842a73178d5e098c80693aa62aabd40a712f9b2500ac0a6861802906ee50a76b41370cf87361d7830d00ac0a62068e9e3a588a631da59206e80ea35e88061d8881a431a39a00a826214581360698516201849e7639db276e84460a9ab364d39746141a04e751413704d83a9145c8064e79b9a6e89b4e11184fa4d382a75d284b22174263201876220690c68e69fa20a983aaa1381366e89b4e14584faacb87b67a3413750981360989865145d39e6e59b9a6e4820611188b637a86ee50743ab57c954a57b95f656aa83aa1942a70d782a656c80220dc93b90a9c35e06987620ea934e145856a1eba56250c82a64eb451708ba6865a7a81a14543ab2eca67e7bda6823f882a66ba402b20690c68e6888a08b80629cb83aa12c86ee069835e2be8b2a00aa67e1cda68100acbb2089822e02480625a7817ea0680323018e3e48398ee834802a1329bb64e7488b22287ad170ceee63b41bb17080a706e8dfe9318dc603a96de6db8c76073903a40a903203ba376356885e36191d202989cd474d6de968807e01d8e2f0758601029c85e5b783aa0298e2e093823e1944e2f5b789e6180827a07549e70619121029c8e28a5821a11b80a62a241872b78b3a29581862794d8703a98de9318dfe5b78c7603b8d5a3719fb27d48a7e180a37e87b81d5273e4c637f96de31d80ee356a376089822e024806203783aa2a2852227391312a2c10e2a289a738b82ed148c52266e99b67ec48a703a96dd204c02e204835e3ae41bb371a5ce0b740eb05381ba016815203a89a62ffa0de2bc88a5269c14e06e821603a8dc637fa4c601681520409fd636189a6037a7465174d871298c7694fa73203ba20e206903a40c852236149a706e805a0549e2a03a9fe244c94462fd8aea229d46e20640eb06e805a054810a05382168f69fd68af812635ea186964881a42d8e8243189de20180ea94fa74611486ee037855606988a626987ed361dec67ae9e4a3e4a635269c1a61d8a0de4d3835e2ca8ae65d18afa2698bb2301920e484a0d2470802a47e894693992aa24495d103ac14e06e805a7f5881a20190c63a5a186997a59205482167f8a2be05987ba4e1a0dead6aaf64ef8ae62c180eaa23a58e9a288f506ec1ba2064afb54f873656d41bb2be81ba053806e0548e9e4ce41bb0538afa9d1806e054a2d694f8c7698f9fe2371a4c68dd8ac2206903242a880608a93d64748a5649687b615585da1158652684a12651b8d8698d835e06e4d870a38d8666482ce62f4d871cc8d85523d97612699d9474c1022fd91d2521caea51c53d70408bfe8378af251c525b2be806e8b58dc631d8dfe8dd881a42a875a0548102042a63eb1781a6496a1267d499027a3525b2bea63e21f4afb7f6925a371992e46e881a40e902a40c946e4829c7a01c8afa180525b9eba186964a65e4f5925aacb945f05988194f5cd5e89780ee01a8c6e513525b861814e7f8992e46e881a0598e9e4ce880608aa06e0c5944e9f89479418c5f27d84f8712f90612bdcf8612f8af60b090613e1ce323d182c288a4f471259a8538cdc3e0b09a512bed45e12f8af60b09a622a19a552bdc49a70c487f68e849a68d45e32bb8afa51c45230a69fb212699710a6c49a14742733e1aa6632e41af14893ed02ec7e642f8a26073806e37487ee27a802e31da53e354a376519902a40c895e02e869a2fd8e322769a3203b8b022ba87164f59f2e06b40bb25787e61808a661fc876227a835e09c97825f297625f49646276984264c829a2fb887e02e4273257846e1cc880a07480ca04e803229f82722e9911aac0865109cd95a642929e67040e705983964328f362f6826e09c8a723d185e211b8ade2bd88a2927a086)) (q (ReplayFast.packedGroup 6 0x43184aa201840a0598d5e460440b1ee8409460c80693a840944cc1068b94c3fa3c84c630f508f1109dc9405dcc66c7931e6b68c3a9c284093b4cb4e3aa4e3701b890a8f04e271248e4a92f4dfb3faa9a5376d066aeb979e5e64673415867136ecdd25de492724980312f8d8469dd4ac36a98432693491f2479f51270c35e55a400b00289c20054a2b37e96fe8d19795175eabe3e782ad0dfc08622f80460d480c615b837e43c43c3021913a0f041172b08a2a0e4918604585d52b0c1962f84a2b81682fe36e97ba12a97aa843918228a846603280d60668ac136ed0ae38393012f8c5d61f6a2b6840a31638992de9878c2636f8b5b7318b5397a9b1d175cf6a0e58392461a05a17587da8408e36002839e4b78dbaae78a5644c908e5fe9ebd2b0e29e1f586370aa82d5175dfee8168392461800a0e7890a81683923da8bfe421908a82399ea2f8aa0a6db41171758f6a2ff818a05fa4ba7d086360e4800a00c890a8168a7e0b99086422a08e045463799c8461175c7d68d2a3160aa890a4b1a51239883260668ed217583920bf9181097cac20d986362b0836652c8b5242d825d2d4cac20d9954a83ca67d2b0d0165528ac2555a7ae55381a65428b2a83d955a2d48f625f5a06aacd94e9107cdb200a43671eb8dda2d6953e55295522c9955a069950a3d8a186555841e0d1860251493325d594b281a8366282948a8b69539376d54a5548b2655681a65428f62553925a4eca77ea22929a49195423768a0650b962e54e8ede2a986022eba6d6835529b5538b26069950a54fa5b2483a0d269d99f9496c1d21eb4b5b554892e1eb802386180212d4c7ae2d4953a5528a4a9df8b2a4918b5a93093852d6d54a5508a065568dda39481a65428f625d58e4681a9f1242f95552d4d55a55281a65428f621eba77e49195422d68b52603abaa7fa94b1491c91628d819a946a0124b5822543fc0f205b48c73318b2e23145ef0dda7890fcc35a17b401f00783f27d143bf0f483be0d790fd47ece9690a51ef006801e7fd51d79d495f657b958e3faa83d3b6c19680446a74a68d961a98eda32880ed469c51a427519f08f8ba52a0e7762858a8145acd22a7445ef0dd95ed17ac5ee13485ea6c0510b9f9a75143fd50e0ec94b5423ca5644ca7b91cbc82a1cb461f18784d21329ee1187dbd21339ba9181c60613184ce74446077b684be74e42a32f582a117ac6066dd85ea6e1460718786066dc506b017932e0dd965d404dcaa4814fc7263802d39fd1be8044deb5aa835a5264d87355900502bc0ae02aac0aa3d4d77114a6ed359d5ce28091691e2c78a13384be74b4c9f414904a49190d52e3d58241a441f3d886ce3bb901286289321074aef2fe8c6e1e0a1312b5c062900499b7089c0e2a19be106ac1aa935499701ba355192c1621928829241d02640149034fd93a123ec0eaa088829108dd6a76d9c1a1089ecd225cb0a975484b0e1a352146908d20fcb423f1a86e1d5483b2de8d75207c06a8198bd69c14713041a31e513462f01b862d191c64e20a462b5f7a4a5107cf5a50843d335996a90e0dece4429ead0cac4ba1369ded058c16271a42a70a984ca93742ff35a8d52731429b0248031034c5664e940070bf80d20018a7299aa24e7ee881e18f862a1338299034c3821918aea2b58906001807e29ca37e3208b8e29e8a7e2bb8b767e383d20348452107837a891884a7d7899603b8db20ca46472ba8ad60e089060bf800629ca37e3208b8e29e8aee2dd8f3e3f59f8e0f48452107a246212899603b9a7e32e43830bf8382191800629ca37e25a896620e438389380050bfc2fe1c483820018a728dfa24e7e3863a0f491f6001a24e891883b75d883e61f43831c4838229c80068df8aea2bb8ad625989067e3841e1149cdea289ae232e47131c4881f0019f8e1078cfa737471329f8382001807e2bb8af273e91f69cf9f8e799a3b662da289107ca7214791f621e8de90f4caea2b58a4aa4b438329f8a7a17682ff001a24e194807e658429b0019f8e01f8a728df8c8229e8a7e2bb8ad6667998247d9d7663d896a04180320f4889634784561c4995e46790fd03ec35a56d405375d883e63a40070018076658404b115a739001c41e0bf863e0a6804a14788fa47b883a0e0a746126a732114991666a99be65e99066558052207823203e800671348fb38f804b0a6841e01282fe31f899a2ba8aee2b58c9e61f84ce63d9cde9cca72e23d845250a8cb90a6c41e012899a2ba8ad624088fa0a68c9e61f858a20fc4ce63d458b3a6a6450a6c29a18a42ff16282fe327851e12699dd162c2fe327851e162849a66a458b0bf88aa2e58a722bc8e7e64597fe20f805246991021628d86083831a3d2c602725458b29c8aea2b593c216288fa66d883a07a9905162ca724f08c9e01b899a22a91f68d5859215a858a31d802a50a99065be80821559be662e4e7f0bf829a327c99a98f42ff10782fe39f8c9e01298f939fd87e29c956a1c795450bfc41e0bf8c9e) (ReplayFast.packedGroup 6 0x24d402300881b20a382dd06dc1b600b428faca81b30089fda00a895e26189820498012059885e9aaa53e9d1813a201876206c90be42a902a40c8652095ab0213593468f48a7e868851e0d1885e0cb828d147c60298d885e147828e59196860b68bc61cc9e2e8bb451f180a67e7bd835e2eba6ea85c44b33d688122e3440b0a399325a196663ae96722808e090f8c3e29aa41b300a885e7f68166008a6aa0cf889a06c90b23e382f31ec8302a918b2a0d1840906cc0227f681662269fde0cf84aa201876200a885e04ea53e9aa8976261898200490ca1f1807a148ab0290393462b78b1206c83e20bc840b99f835e0af946101ec76201e83e30d1856e7a3407b0cf807a0bcd6467a387be51a407b281835e2879462a8c9459008c02a24b90b643190c24ed88063a090c27f6802a008806e02ea3c20cc40230049fda43190c22ff87ba0bc87620c1802a3688e8242d8976261892e46e84a61929cc2193a8da819a032008919601e823e300835e2caa3d22be922634b42f32daa53e20a864a2b1806aaaf9479093c65641841bf42d8021057c60250f943638e91260d7943904dc01200a9f8630aa42a40e902a40c815e25981be04da48d06fc6527e5a61604684d64d1415f5858225013ce963a0a9324b24013013824e019801201b810200c802a8c882ee02ed186005404f004806600a82f243a898671e8982257a53e9d18c7602e85be7f6804e18082ca51c8ba67ec90b64309de1013dfda00a898671e8976260804e006a32248d887d013cafe2fd8bfe4b581be0f88602069804e504815e37743e366b990a95699b902ec012019802a0bc90ea2619c7a2608c761809fda0b283e251c90b602e43e32fe80b90b2c51e12697fd02ec06600a82f20049fda43a898625d895e01ba74631d83e202e8f8e42f90c622685e200b9fde80f8d5614884d61a68fd20d784569cc82ca15583028f042cb3ae948e8549d9e63182ca64843e300a801225d895e0198c762fd83e2a8f89da3a094850f8c06e8f6a3c2005a4a2b1740bb019802a0bc80127f690ea2619c7a1808976260806e9d180ba03fa3da8f08016201853e11b8e9600b90ca6c6902a1fb97ae44699ae523849a39a997102ec0127f68012019802a0bc90ea2619c7a1808976260a7460f8801604e840a430902a36984b208a8452037923644687ee66b855612680ba65c44b300a8012260806643a82f231da5faa8d947266b961a65b440b019802a00594190f8c3e24328e820cc43e3004806631d90c22178bfea8d94710ccc85e20185d24d3404f013849a266404f6fd9bfe2a19bdd004c806013806600a82f2004903a43a813692390aa1d88da640a81ce42f830e62da4eaa8da32a8fb86021a089ea25999ae217a636633825e0a39ef62eba17104dc00e7e591d1013c01240e806600a82f2474a48e01381362738601013c02a00490c242a802e38f98de40a8966415824e06d8409004c06600a82f2004863a013897a7e383e243183327f784aa90a8d566378e3e48a86710f8c066013802a25e83e27f784aa90a8d566378e3e19c824ea3785d90f8c806019804e7e38e820f88a7a3b585c67e684b2184830e217461300a897a637885e19c86124d345c70f88ed600485c629e806600a82f218e804e2018e8242d8966255897a846a3ee135a32a10286434d38016184c316174c88a5d1440b0bb810e1a043e3019802a0bc801218e804e7e388063a58e8225989564b28e12102a11a87a845208b83e1102c0667e39f9a12c83e321787c2ad6ab0a8044333ae8a0427e641d7615943650386ce763849e4e7404f019802a004813618e82f231d86020758d5e90a804e03b8e820cc8d5e93aa8a20f885510ccc5da0099f9504dcbd64cf404f12a8e9e43190b600a8d7a7e5811244c8baa2f5860220187620c382260cf833204d8eeea309ce650f4013019802a0bca24ea3fa5c692383fe003801212a882a7e598ee184804e2ab401300a80660bca48eaf38012a3fa24e1748e2e923806297191fa8fa93350bcdfba3b2863e40caa968938a31019c06610296de6c78d5e40c802a31ba2de49490c63a79b620bc8bd644c9f95102c0663b2840a40c880664f9fda05987caad68d86446440b2019cc60418f0265280663b29ada80398b69948d6e9cf86429e887a61769fe235a891a3088ba61b789522f58f3e3ee90b24318fc50bce9ba357802a2f58a72260895625998d62e9902a3b582f21d04067405802a1028bd629c92460198166357881e8428ada4608ed68ca481fa6e898225589666358ba6217a0a2796406700a8bd6019a9ba0c383220c7a14a46f8ae6218a109019cbfe00a8aa62f58a7224b96de257898225d9c7a84284a6808806aacb9386986880630c8c3a3b587ca4d384d67cb881e0c586e2019822a393aaf2032974634c9cd272d8e76528802200b440b40592464a688065129fda0599cc21ee840a49685c64aae3d2196529b49190165b788067e5830e3d0525b5ca835ea1f524740590be))) (q (q (ReplayFast.packedGroup 6 0x85a7b201e84ba07590c24f9407b7b39c1a75a82064a7402b0cf88061d8814e98d802a42d81be1bb8bb2366a8c27bd402b0cf8806004a6aa432882e039908602e40230049206731806e008807a054802a8938f9e063916204d80a298d402b00a88060049206731806e01e81520429fe209a80220e581ce9cc933a3a8a4ae06981861f281b5069e1a62f68ff636089e5061c1ce0049206731806e01e815209aa7324ce8ea200a8396201810a7f8a2be00891f60cf81a6a3790ca0ac8bfa42090862358186a4341a7481a4ae3a89cc69cc84560e5806e8b590b22cf85ce3489346295999a2dfa3b203980ee726883a38a9e8e06987ed073c02a2018012481807a7f8a2be09a802204d80a298d90be4318b3e4a18fd20cfa6aa20b8b02073846ea408216511a7b1073cfda03980bb7b38e667b640a3004813600a88061d89206731806e01e815204281028b5a2be09a80221f087ca1ee934e0c68ae62c18b0a3f483aa028846ea47a29e5d188660d783665728dfa56c40a301ba2d6054845203782167269fa29d288669278cf60d798d900ac8060049206731806e01e815204281028b5826a67c81ce9ce802a3078c2204d87c21f287ba0c683ee2b98b062c28fd209894a279f8c4101ec26a00880124819cc601b80ba01ea24e06399f604da63501ec0222f58012731826a481806e02e813a01e802a9cc80ca04d92ea98d407b09a82a20088bd60049cc6481806e02e813a00a807a98d90b242f90c64baa18e1ec407b0049cc609a920601b80ba201802a0a8822a0088aa604e892e47d8f8e06f813601e8d8a0e58d26326845618e86e22a5932286380a291fa90d01ec0127318f8e24b826a06f80222a98136289920601b80ba9aa880600a8bd604e8ab618586e2414a18e0cf807a363a7b10a8c0222f58012731826a481806e02e813a25a820e4d199f62ada6361b893fa00a845604dc13676f912a1e4426b0088012481814e2a98012481880a2178012731920673a9f8a04281020538bd601ba3c247d8bfe78587c21f2934e0c68ae64d1929625a89aa09a856e4f2426b43083324788fdd008c012180880600887ca1ee934e09a87ae15b856a00b943e50390c64309432853943509ac6024819cc601b80ba0a84023008880618080127319206217813609a833e42f90c298da6aa3bd856e7d890220e582a22f790522e6875a0f382de11ba90208594d50b7c3ce3258cfa1559f9a08389890a8c1367319206849a37e13684ce1269dd62a19c5d09ac1361d8860273192063bba63642c90c69aa824e849a37e03984d9093c6022f0900a0c0826a99f9ef6374a9aa82cabad075c0e60cf415f1d6a1b904dea52133849a77d40230049cc61808022201920667c8c1e9ce802a1f087ba0fb813669b806e84980ba78941378f6a0128f4402b4819cc69ce974a00a813679484467b3413712e849a1119d99039c75e1cd825d00ac4ce1289db21119d8d008c01273192069ce9f8e01b832a2018022468815202e974a1119c723c684a279d40234819cc601b839a19499f2309a73a009a8cead6901a5d2401305780e6201802a7e5a6160c38d5e00880122178136192a2de093415f201802a0c39f96039802242f903221781363d0402b201802200a96de05781d642f90aa430a63600b934e0ea80161eba45281e9435075c15e00896de20180e600a892e35e81d60a890b6431803633c42a335e81d65b7802a226826242c80160cf826b0bc802d098e84a98d41d7180885e50c87ca1ee934e2f0888a1eb8fe6407928e15aa0d250f9826503415f00896de2018762039802a35e8f8e07587ca4d3801615b856a4f290c205741d7098802220180e6075885e3e3860200a892e06f833eadb85c1075d6de31d81d6004802a40e90aa40a8da640c91d263ba48e3e4865206ca6161a987ed098cf8e00888060758e3e63796de039802a24b80121f187c24ed885e40e902a40c91d263ba48e3e4865206ca6169ccab02205822d075d39e1329371039c1d600a8bd600880e63579f860a882de36f97aa1d0a10e49a918a09a826223742df00882a2635802a0398bd629c902a8ca42a300a80e60758bd629c802204da42a217902a2ffa329039c1d6008802a5b78c76039a48e0a8abce2cf9032a358dbd039c02a00896de63781d600482de9aa885e039822e089a732018809206c8346226828d0d1d02a40c86522a2891e1b840e700a80225b782de21781d69aa8c762f5801235e89ea2598a4a28d93462b88b3e98d834642a902a36990320739c62a6391d2201826e03b87620399b5632fa73286583e210284b27bd43479aa96de226938e0a381b10b7c1d60d190aa0b7434700896de31d98de075802a2f58a7284cab2a00896de226802a1908805075c02200a892e42d90c64308e963a78e820d196de4ed80161eb888a10fab2e1359386201a2c2075847a6f9a441135c0620e4975a789443f5b7a48e447806268e434700a892e09a93b50a3c8a61278e661329db906cc43e) (ReplayFast.packedGroup 6 0x7499ca6748a4e7b89ebe1199d0e1209ac212c84860f69cc61358e8a0878d1e20098469dd964e22e89fe7ab965625faa46055421f1199d0e1209ac210b83da08784b3119848212c44d70109ebe3949ece3aa88c2314a27281f9d6912cca4e7319a7a08a44831199d0e2939ebe3948482121813a8f69cc6706a7d28949ada9cf85267b68d3e75a840291e44871199b1d120c4821199d0e0f6821e10a9dc9120c4660329b1e4b5a3da80483ed119c0360fbc3da72543bb104866a0ee43e70188d761148c1e0e843db0049ee102bc0ae97c43670048819059dfba01396de35781668b79b363a78c6e372a7da9858aa22a791310a0df7608941677ee804e5b782a6635902e40fa32902bc4be1329b29013dfba31b806a01380ae40b903e0598dfe37080aa357992ea82426f041810264b91ba80c416702b8da640c9fba6b69cd502bc04e01a9fba7f68dc68b7a05264b91ba12989822618d561e19f2e08f803273591ba64b80120d98fae3ef8fba7308096989844611c8e7673840ab29e91ba35780ed013c04e7ee8631013c04e40c9fba7f6992e46e83ee0a083e631b8dca2608e963a792a66d88a9a02b8c6e40c83ee372801202a40af09b91ba64b806a4b580ae32d8cb223da372a3d82aa059834902bc46672d9e25013d0327f69fba64b91ba0fb82820f9804e42ba8d9013cc3240c8c6e0fb8dca261806a80c9f2e08f801200c80aa3eb8fbe01383da02b40ab2288c3240c8c6e6d890ce2a6851a2c380aa01343ef40c8d563688826482428300490327f69fba31b8dca25791ba261992e03b8ec62e9a0667cb8282433848208f8e823a58e9e01a839eac0818e24397468ea83ee72d947d120e092ac0428301a80ee1d58ec63c1919e0a043e730b83e6964898630c8c2e3a09fba7f691ba64ba88e4a9826e120806a8c7a7023bc448303f9f2e156907a40143e730c8c6e37289862578e9e7ee9fda46e992e01a8fb242b83e62419f2e2e9823e00c43e70f9804d10fd62a7d4441f36c806e0548102107962a053a74636a8006347a4b20378a524999b1280e88921d6440b126936d0f8d4aa9b7970215896ad0f7e4ba08a43ab4339cd50e6d0d273543674369cd50d1d0c6298433f94485d90cac32a6c7433317e86450cac712731430334682f29ce944e03a83023ed994a7318f028f481067968d1a9ce944e01a80ea00c832a20a91ee17e432b041806a81b99f62f5a7860bb814a0f781550c0c2f2346a73a0c0a08a3d98f720c3e61e23e43030bc8d1a9ce944e03aa3d10bcdb1e069e73206942df2429e150acd81260089f256942a31d48ac10a6e37a0db426b01680fe0a64263944a69d07cda4207c8a59097e4ba0c985365f0424fac19f223979f1d075d7e20d6a81906fc65217a882905ee4ba94341778f39525039d0a641140e31df835a0d78bce60887969d4406736b918d008c30a597401300880e605d935e0049b1e03980669cb8c2205d8022038848d05dc066004802205d9b1e039806205e974a9cb8c22123811278a82262948b5505ed3869d8417701980e6008801208588066b68c2235aa72e7f581761f0931d05dc92e05d90b643190c24ed417730ba6aa263a9063ee860e093400305d800205e4067039802200487f220180669cc845209787c214c8536075826206f82163aaa6a906fc0e69cc80121fc81bd098c98e08581bd075c806075825f0398066114a73209741bf09884d21339b9a6cf9aee39b81bd097c02200487f29cf9feeaba825e098c26207d84ca02e9d6a7b3a2f670642636bc9b466f29bc20798e668bd425f1fc84d21339b9a6cf9aee39581bf079a2f5019c0224c7802220180126c79ada30b80e601681061f0852611980663ee814205480de24ba63606f9f3d019c8061f0806619385fa7d8424f019864e4de40e700880e6093825e00880e64c7425f1a88805093c24e00880e6acd931d093d74a00480e63be908e073c4ce10b9cf1039c02220181ce03998b608640e707380e620187620089ada01b8c2230b83a211b825e1f185321f0822a3a8a4ae0988a4a25ca6aa3498f8e42f8fc20cf9122093426398f8021097e73e00841cf008a24600481a76e082ce07381a5075c7c221741cf0b381b713384ca68941a7ac59a1d039c80600898b6039821a008880621785261ee84826308485039c02220185269cf40a3731920667ca73a31f813500ac49a6a640230049cc6008920672a88067ee863e01b802a4d3a2a203980a206384ce726418f03fa3c20628031028c01273192060089fba31f80a267c40e70049cc648180227ee802a201934e31f99f203980a2481846e8f69c9a01e82f6097847a75285026fe402b0049cc60089fba00a80e79cc8d8901ec49a717402b0049206731802231f99f272a8ede217807a039818e9aa90b643190c25068029063c4ce061ce7239b9eb9039c85e0049cc600892067ee8216362407b0049cc60089fba4818c7e67c885e01e80a31148d8901ed2067318c7e67c87f211ba3da)) (q (ReplayFast.packedGroup 6 0x16d85ba3038c163af8cd66548df637c8f9622082ba47c911245492be139a7c607685a5012c04a07d81e66e7a3da706404b0108022240404300e80426b09e52111a7327b3403b0f09b1e0169a8a008c0220128056118805600e802205b9eda047821639a9ebd015c0220ff804a01f9d6900ec04a75a80220ff8039012c3c2008816e116845202e811d00ec07e6c74023008803a7b880120f84023012816e0089b1e7b68e6a0159ebd008c04a00883c2047dcc66c78106087803a48d9ee2804801241a40230129d0e05b9eda0879c1a00e80227b384320479ebe26b96c67d6aa3e5ae96c2282805d047db1e015c2160f04023008803a7b8801273840230129cc6743821e706803a100842e75a9ac2149a6f27a7abb67b88012008404b0129d6a015807f05b807e02e81a69cea73204741a711783c1047c21e086407f0879c1a05b9eda9ad9142455850e0748802169404b00e804a0d481a601f811e5ae859e7b3837e9a19ac10dfc8be7e39ead047c04a0879e1101fc04a0d481a6481852601f84560df407f087816e7d692067069eda00e96c626b9ebe292807e0478689069c16e06980b90d4c16e7b6803a0ff83ee39a80ba7af859e23c83510fbc04a481852601f83530109ac101fc21e00e806222c880641a404b0129ece01f816e01280ba7b3821e7069eda143803a07483ee1039ac248f9eae7e89f8e25a83c67af9e5254988c20d4440f00e82161149ebe5ae9f8e22d9ead0fbc16e01280ba7b39eda0879c1a00e9f5a0df9f8e5b19eae26b923e7af82166b0437f22a816e02e9ece0879c1a7b6850e00e81d20f19e5254983531b38c0a1af9ffd05bc03a67299d205b9d6a0d4837e34a845614ba73a481437f7b3835205b9d6a32b821e706803a0df92060f0821635d992a7af9ee2aed854239d80127a780231fe80210dfccae14b88e6907992aa4a435305b9d6a7319b1e04182fe14b849105bc16e44b9ac29cc8b59091cc62494416f7b3816e4819cc609182166b09ece10683ae074837e7ab846e7e342470879c1a00e81d20d4416f0879c1a7b3803a07482466b0816e08583537af929e39d93c505bc21e7069c4e451910e140808a00e81d26e780f2498816e268830a7a7853639190867b8424702d821e086822a041841a074837e7ab896a8b3421f08782120f0421f7b880127af803a50183520879ebe00e9ee2004940639d9ece3198e6a7b68c9667299d223a933a08b807210383ee25690d64369f9e0b7907e31188d209182ed103c21e7af803a7b880125018e767b3a64a0f0d12e6b0421f0f09ebe0878e767b38e6a7b68c967b8801200e99ca0fb90d64369f9e41d9e9e1fe9846103819a1c0920638d9cc5103c6f22a081deb0e43ef3488546794880275a84120f443c37af821e7b8801200e83531c3819a0fb421f7b8803a028c012501403b794803a0b39ac1020c03204180a1010c442794403b010809a00e80822948216b0f9b1d020c0823aa821e9cc9b1d087c0823aa821e00fe73200f4083010809a00ea6c29c5854214b8e1e7a79206731806e08594421fea7327b38eb6004961201fc446794404300e821e39481d275a80426b0807e7aba64a7b380823aa83520829c1a8bd9f8e1fe9cc64399e9d0d4c07e7ab803a05edf8e6c7408308588e26c7407f75a807e7b380426b08082706820a0848ed248140831068c4e32280426b08e52074808a1409c4e8bd914645287f244391fe33688b67af82166e7984643f407f75a80426b0821e01f9cc67f59b1d01fdd6a010a7326b040571049e51010e0ba00e821e010805622a807e7ab9fa27319b1e12ba36101fce52074835222e9ece1199ebd010c0460109eae7e39d0d015c08600e8e5207480c644091fe0159ece0d4840e89c83c27ab9d0e312807e7b79166ab840570749ee23a28d127b6403b00e8802015403f7f59cc500ec03a05e9ecd00ec0826b0803e4819b9e0ff821e0748d1e1159fa275a9eae1199ebe08888ba92e803a7b6996643c44673a89ee105ec0826b0803e481821e32f846e4669c1a0888a527b89fa205e8485020c03e4818e5207484521179d6a7b388028bd9c1a92e82123aa403f39481d212c9ece00f9ac208284527069d6a200a2f500fc4b27b38e52074803e7ab83521209d6900fc80212c821e39481d27e888aa2948eaa1199ece0ffa2f675aa07e76d808213d803e1699c924569fba48e8136302448312c9ece135820e7b89c1a3a48481135c04612c9ece22f88020ff8e520748eaa81f9db602084671199c19020c4f602044b30ff821e0748d1e9cc84561449ac275a9eae02180467b88e8a3a89eda7af91da22e9139015c0567b39cc66c781060879fd605484666b0846a01c9c1a81f84877ab848348f9ed9015dcc66c79d0e0ff821e39481d23418d1e8d89eae0159fd66b084667069ee23a28ea27b69ebe14388ba020c5a643e8081119c21e1199206731806e8b544670ff821e39481d292e9eda4669d6a7eb9ac27f582126c7845e3b4421f) (ReplayFast.packedGroup 6 0xd995620d79f09108c22e9cc8ed1105c65a67d93e90dac366a7e8a162878369104c3667c5874a00843530d98351100c36629843fb0d98be207dc36610384020fe81f69d4440f0d9877255b43fb100840e065836655b8f8e91384120fe840e105954a9f583669f192b645d911637a8f5a9e2a0ea0a493ee68084265c24417065a52d07dc36655b840e065877241684123e381f610581227c244170d9905a104956e10381961dc8f8e07d958e91383fa3d6a7c64ad92023e88c4a4ae91ce45d84ea10595c24c693168e890ee374a28e9e2888233493ee682a6a629a8de645244170d9905a0668402290841610887e27d182e2003a19d108e79e1004417066840e8a08b9e42444130d986ea55b44034168401103c366358956d100c3663e390d61b643fb0d98f5a55b8fa6442926d0fbc36661143e30d987490f6c36672543c305983310eed6da0ebd4761339d410e2c3223cc43833f28fd63db8755034c4ca034407b01e80221289c590dfc4a2763402b133802901ec4ce01e437b0de837e1349b950dfc4e2373437b00884ca6ee42bb363802109bc49a1339d9909acbde1d6826a3c4904909ac75a0ada1c5004c366004826a3c796ee5b78012731826a260a67a3c792a909adcc636d82ba0048a62735903240a826e5b78976260813e04e826a0de88fe03380310dec0120ae9cc636d9cd640c902a5b7826a29889760de84a64b59a321c38a760d6a30509ad93e29f826a51c437b25d84a60d49b425b2436329f82e651c43531c394050cecb4a331832b5f9835e55742770d6835e601426f7319cd640a903229882ba004993e5b791ba09ba03209a92d609d8d36a4f9236520427740c902a09a8aa68f4884109ad93e08f911a19542632459809004c26200482ba00b401373596de731801204f8e5209d8db640c902a64b91ba09a94710c8d6de25d9cc50aecdb273140130048a6109dda020d880130049cd5098e7fa3fc96de73191ba0989cd640c930e04f8bfa80c826b09a8276186426b446823e17c42630d296de7318ff2098a0764c390325124263731930e73590322b142339448d3a22c421f1da85b1080c68e19241f737a95ee5638cd247541eb74c9ec9079c16e071c1a622e849a6a741c305b81a622d849a77c41a71269dd905bc49a779411f1d6838643340f38eb83f902ec7760d6835e2f39ab61e3a751022ce1e380808a8fe8e1e02e90b63a49086022a41e7398e1e90780d26bb9b7a03c9b8d034c4d2008408b02e90863a490b6387802202284a26fc86b60349dad03cc50a1fd9401022ce1a387920602e8e8a01f806e3c8808a03c846d02ece1e187a41e77e408b387807e02290b6187a74277e408b3868e1e02280ba15180f2047844a60e411f047841675b8e8a759411f6b28e8a6af40bb0228e0e387807e02e8e8a3a49086047816e4e985722d7416f1069712079992a6fb411f7059eba7a680d307a850a1fe940102ec08a3838e1e01f9c2604780ba7b58e8e7b281ea4e940bb112841a6b2992a75b408b387808a0349c2602e811f387850213d9d6e5c89dc1034ce1a387854607180f275b9aca03487d692e9dc207f86ae4fc40d33879ea213fab79022ce1a3838e1e01f8e9242180d215180f2047a742ade9a6a4ff84ee022411f03c98564ff40f3024984a0709205034c90273997129d0992a72685925a240bb07993f1022c202758407f6c78bca6c79cc6041807e3c09e5a915808a7028e1e0419e5aa548bfa157909e2b88b0a8c8a915022ce1e7319b1e0419e5aa54a62e0ca807e2fea4fa14c925e4278ae2952a8d2154407f2fe9b1e80a8e1e01f9cc6041808a14a8532497832a79699864278ae202e8d069528f3d02ee3da11a408b80a9cc6387905a00880ba149860602284c66fa408b0ff8e5202284c672e408b022a29902ee02a38780ba0ce909502ed0b680a8e1e02e909e2e883220d240bb42d889501fd0ae351403b1b99e5d008dee2004880200e80222d740570348b5d012c0f20228502af49c4d00ec04a00e9eda015a4ba731405700e9eda92e9736008803a7b69ee23a4a4fe481896a4b49d6a03f9a1a7a79db613c89ca24b80560e09ac20988269015d73600e9eda53081fe6b0404b0799c19010c5061fd83b900ec3c20f6803a01292060108022018a3c1010c04a00e80220109be675a40437069db613e8d4a010803a37499c667383ae323aada44f914a9cc899e45391fe4649ece02e847e7d29e5237c89b26859ede7ee90127df9c921779e1e19982321bf85ba3038ebe0ae9f7a1088b2e8f2a2ed012c47600e8062374a7327b380ba321804a1149e5275a8056706807e7b79a1648c914270a98b67a7407f00e806211da7327b39e521149d6a0159c1a04480920de850632180227ee9fb672485de18f9e1e8a89912199867e9a7913e4528532268899e4649e9e4ab8c1216d87f61e89635015c506321804200e838a67199ce713913e452914226791fe46491566859ede7ee9fb672485de18f9e1e1998232)))) (q (q (q (ReplayFast.packedGroup 6 0x2e8909e2b88f563dd85da05a852217b416b0d9808a7909dfe1bf9d8e02e831e2e084862f3869e19da5ee14a83ca85982d5022c3661ba843901fcd063468ee24638e8a3a5909e3dd808a0c39cc601f9b1e3cf8106588a3f29449415022c392621836602e96221ad400b05d82660aa87d65ed833e0d4800a6b3833a0fc400b0d984aa09981765ed83521f5816a90f88ee8cf808a2438e923a280225ee9eba7a6800a7e89eaa24c87fa10944ab0d9832a09981765ed833e0d487d632f8cd213683f205aa43e23ba33e022890e3a48e625ee844e0029fa10fcc3660aa87d63ea8f829c99faa8d285be13997b60fca4ce0e5a4ca04d838624343f30aa87d64df8faa3e0a7267eaa34a16f84e65b796e244d83d34b2814d0d4c3660e7433f0d983f22d2433b4df8b6509fce1aaee41770d9826609f81760dd823905dc366099827e13d8f8e436aade0d9826609f84f63e390da05d852e0d6854254941770d9826609f84f63e384e202d90da0ca8b2e0d684fe1f698767a883521d9a78a54b8176546a65a486a23109fc36609984fe14784ae1f685522f3855e09f930e94485ca342427f0d984820ca84aa33383d232f84fe099851e12b98760d4833a154855e2f387da15f8a5e09f859e792866a758833e3da8ffe3c2909e3f49f425ac457f1f6811615f8ffe95c459f61d8a5e1679e4915fcf6a1f68196045983672892de15f9361167d876297827e1989e1912ac36613f832a1208266121851e12b98760d4833a157859e55b8bd23da827622087da12a816a4278dd23638e7912ac36609984860ca84fe120851e12b98760d4833a154855e167956e2f4827622087da363802239e84aa374a5722df8b922e890022bb9fde987459f61da52a09d455f1cd84850cec3661548bce14784ae61d82760d487da099848612084fe0ca8b4a0ce8b2e3d787360d990da13899e67a89e5e02d866e2b445530aa851e93b84ad147c56e120443b1b38bcd099c43a147848214f836609990a210e8b4a1548bce3d7832a147848261d82761579f6e136457f0e5a61d157c36610e855e2d7851e1668481157c3660ca843a61d8276220851e0d487da09990a22d285522f38f5e1208ff294486ce8db829250b88c649f8bea374883246da5ee4279ca286a8bda2b88b0a3df83ca02d8aaa5dd92f201d8471154c36610e851e12082aa154855e1f483d1157c366aed85a22d74553147843a14f8481150c57e52b45231d9852110ec59610e45231b09e4110ec51e0dd8ab1099c3661478ff213f832a81d826687d8bda85785424c3843a154835a13d871a7b585223c345530d98bce1208b4a16b8cc678e42670998ff281d851e13f832a3e385520d6855e331817649d86c2167886a79e95ad167c3663fca6224bd856684a455f3e385421c79ed5154c3661478f8e1508ff213f8bfa0ca84823319ed6154828a4b884ae21d847a77c45530d9832a21a84267bc85474d6883627045433fca43682a42670d9851e40282662d284828ad853f15b84ad148c5ae05d451f0d9a21e402851e0998b4a12b816229b8562136451fab990a6833868621a832a14785220d79eb614f956a14b951d14fc35eab9a0ce4298836109951614bc6c27974523147835e13f832a14b85221c7956914be0ce13f871e10945231c783660a290a61488dd23838e02386922209d893e4114523429a462887932688da8822c28f7e2de9d86212451f0d9832a13fa0ce429868621a851e55b935a1cc9eb5147c3661a1a0ce7c290a60d695d620d871e7ad42770d9827655945130d995360d7a75113fc3669d4835e0d9837654d44f70fca7ce13b816213d8116136a10215c83b113dc3660fc84ee42b8266402a8ca0dd823a2b39e5d13cc0c275b990e6b244ef16593c50ecc3663b3427f3da87da67f8a5e7a542670d6837657b835a57ca7c20d9a7520d6a1ce548a2b6532a1f6575a38a4288ff20ca82663c7811641284daaf98bde0ec95aa21a883675e42670d695d6680827e099871a72744e74dd800e389432b13983760ca44e70d989d5138c3669fb408b0d9a0768cf90da2438089136c366136837637a44db0d983d1135c19608a44b33a58e9a09144af0d996fe0d794b5123c05a0189b1d121c3661be95790cac3660ca44830d993d90a5c3665b79b1e35782a66358b7e0a58156123800e6cd902a62190cd0a5db1e5b696de6c790ba42b82960f0c3c2192438b3a7a0510ccc4a698988c23e1844d059c1667f896dd059e65e176816699785da0cc8dc5059cdc60598649092c2025b791ba64b830e059864a176824a7f892ca0e28fbe32c4203080868e0f0438b0e292c911fdb1e6b69cc5112c44a0ee44670d98609116c54275b444b112a48e0039f9630d444b30d861e98fa2467009fc10a1c4ce71042477ad9aca22e9ec9058c44a42b8f6a20aa5d24958e0e380a38e3f38d1a0918cfe09f8286058444b11290aea01444b0d98b3e42b882a09f8c7a1c99c9d10cd1e63838e021d544236c784224814427) (ReplayFast.packedGroup 6 0xe3c36655e43830d995710dcc366433434b0d990d10cec36643543030d987e90b4c3661f842970d9945509cc3661f942370d99821052ca7e05541433e18f4669441234948649047c70a11a84d9044cf5a3bb8bc23f8a7aa8cb40f308fa3d103bc0f22e08b962e28ba203b8982044a32a5b7411303b8da231c89668939f8e0448d1a81583824a883723a08f2a1d59f9a224a02e1148cb9044c36603b8db226080b203c8ba22e28b962e0a32a23340ef03c80ee7f48a4e10040ef03c8b8a2e58b8225a80ee7318402044811e3aa8eae0f6815611f8c2e13588ea17da6f60c0411f731810289441130d980f2100807272581220c5890903bc0f201c80ee040814102ce0ce03c8ba22e28b962e080b27e381126c79cc625a81027d38e0298b8eaaa028846a3481562e88c3aa5a814a23e411302c9f8e03c89823689f4e5b740b30d980b23688e0295d800a72540ef0d9803672540b302c8dae0ce40b303c9f4e02c9b6e2609df902cc0f27d3811201c89820409cc689380b28768e1e42186b603b80bb0d980b903bcd964df40b30d980f27d381122609cc6893810225a80721468ba23aaa576427845e1158cee7e680ee3c5a98ea68871666680322b78ae602c831622b87dd044d6de0f6803610040f30d980f208d834a2598c723688db20448e823a582960b4839204790ce41e838e45f83661ed839e114827202e439f0d987b611b83d602e4393893a0560dc8f2a1d59f9a0d180de80b438f41e9072a289362a1c429708d834a04480f20a596de3a5a8a27e5a3f60099c1e0f041130d281120e382d30d982d258a90550e3c11203c8295044c34a5b683660d2897a36c8c72259823603c84020e3aab6346845e3b888ce0888112796438f0d98b860e4838e7e6839e2d388cd0e7e0568e58ce6152438f0d980de088a4ba17988cd0e1d3ce132a4c90d2c3660d2838629180f208d8a4e25882d258a894a2e9838e18743973cd90450e4d08a463438f3208ea248183460d9811eab09e5a0f3a44611b438703c8422100434b03c9b1d08dc0f27e382362599b1d08ddf8e03c82360a5d8d66c782a6415423708d80f27e383660a5834908dc2367e380f25b78b862e48b7e137822508dc0f2a079f8e9f680f325f898208d84027e480f27e3838d03cc98203c8c220cecc8211f40f3100897e2609f9208d838e0d98982100897e7e4823625aa24e00d80f2815833a3ad8eaa04790763859e5a1fa821e1ad40f30d98b862e480720e1833a3ad8eaa04791e232a8e16329a64e365907612280f10cede5a0ce43873468eaa47892c23ca87568e98caa905437334692c10cec36633b811e77e433304d833d08dc98208d8f020b4ca720019f9908dc366256897e58a8ba503dc36610985460ca40bf32f8d1a02f84d9031e4d261640470d9835e483a0d2011800a03140470d9920e834835e01180c70cc8335011c3661b38f5e2c992164808fa632f9f323b7911648491c20a48a620d78046120a33a2948686039a1d609d956a35e84269048f79011c3661b38f5e2c992164808fa632f9f323129212298a1d233084da037804609da7de2b9a279011c36629884da0378ff23b791c21b382923d7860a2c9835e2f98a060ce956a2998ee646a888601182c22a180c63d38a4a68840c73648f79011c36622a911633791c20a492fa4bf82d22a3a4120118a4a031842643c90f654d89123068d7e08d8fee3758d4e25180f6437433b2f68b3a2a99052927842635eaa050cdc36655f835e608433382b9535051c366051431f0d9930d0b5c74e00842671d59285062c332045c8fe0ca40f30d9876e1f986b5030d89200240578ee8329002c00a015807f16184d9002c36601584da0028176099832a1218bce01f8bb6030833e33486ca4b38a2227f8a0a2d782769068425030c36601f832a05d82661218bb60028bce01584da1b182920dc8b5e8ce827627f8882030a1020ef84fe02e8b225f6a13e4839212485916e83091b219e88ca16a83362708a860e7a53901fc36601584da0028176099832a08e807e0cfa10242b83be13c407f0d9826608e800a2f3805613681760ca8b2e3348f5e88286ca49b998a0a4a16e298a33a09d40570d9800a05d826613f832a015930e058833e2cb86ba01f84862f38f5e38192922f4956d01fc366015930e0028176058833e09984fe0dd83660d695f21d1a789015c366099839e03c807e1f6934a0d9856a01540f301f87da002817603c816a04590ae421831d045c6ae14385027709ee64c49d6d03cc07e1f6800a05d816a0b5818a045833e0229e5e4219e5613e850676380f2753411742b81161ab91ea77042d7002817670982d6701431f0cf808a1439e550c3d27a3a7844d0a7c36617b8bcd05ac3b212b407f0d9800a05d807e2c18b0a0a7830e05a80b90c3c00a05d9ea279082d742b808a0cf416b387909e3ff8ee2176a57e0e183960c384721928f3a31b848e09e407f0d9800a05d826613f807e1e6833e0229e4202e8e1e944831e)) (q (ReplayFast.packedGroup 6 0x74808622e9ec21e284567929d621ba9fad021c32a0ff81d27a99eb27408d421159d5e02185067eb817267b835a27f83f908cce520ca810e00783fe074802208c8ea23a284c612883c20a383127a99eb27408d421159e46757850605c804291e89ee27f9e9270385325c3431322e82ce792428f131a63e69442330ca810e00884c6134823103ec0fa135412b92ea3ba0678d71043c10e008846e0b39b81043c3825b785e604a99e204a832a0e0810e06c85b222f849d04ac382179812a29496de31d8a4a50a810e06c828e017410f179838238f98de04a8e9a04385922928d52371940a1669fb20c4833a08683da17ac1960c5abba02e87b50c4c5e604383823a6812a2928dc616698de1648e3e7ec940a3ed88d608683120f6410f1798e9a0e096de04a810e08685ea50290a217b8a5606683d917bc0160f645eb179821a0438e9a0e096de31d8e3e63796a2a4f8a263708c9a502833a40a909e20583160f6410f1798e9a0e08e3e637812a3718c5a84397aa4e3896e28d8d567ec940a0d28fb63f0a5726cc821a04383160bb45e708b8129177ce966db449f687849e6a145b36e4849e76a459b40e9409164cc5e3a68a4a3704383585821904ccbde796905104ac3ea07f9856687846e164859a04a813200883920e089663a68e9e16c41e30fa9aca0ee81e22659c2516cca4649e832916bc4a239b9db1163ce5e39b9ed1134e63e00884a26a19db222f9da911bc4d2687444311b801d10bda726b19aba6139a2d086c21a5ad83e9101ce723979ec10efc3be110842a69443bf6a8842e73b42333be906e22f9d01082c01a03f8511007c01e10041ef4b682d1020d1de144401f136801e020409f14483d9007c01e163848e01b81ee1019cc63a893de8ef40831638082082a2be136801e054a2d60419cc647da73a0e8848a30783da1448ae62c18b0a0aa85fe02782162948e920ca855616b85860ef409f4ce88f6027420b7e38072025e25e7314083007858e100813a04f8a4e0f680ee07780361369cc6477831a8f69fa6101401f100805e007858e00884da5d68216061401f0f6858e007833e34d8096016820a033a01202040979ce801e136858e0258ae60ce84e21018ca23cba05ea70a2260c64097136823216c8b0a025840516cc4da08c801e6c8858e73184064f780960c986964208f8908cd93a10b98b9025cbfe18882aaaed9f19007cfb63f08bfe163801e082a0129cc803e3c080964b5401f3ee858e9ce84da73184064f78ca200782328079a3908cc65a193806a8038231163c5b2136858e01744173ee8415172e25e0549466371992e46e902a7cb420708181fe6ae45b31368e9616c8e969d19d0a1119ced16cc4da10a9f8112cde4679288b6793430f12c830d16bda7275788be759444f23f844e0ca457f2948329144e0124e4448722383290fae7ce16c42d736382d5015c9ea28380550e7c05e121aae60f6425f0e7835e09743c376a9dae22e88b66a19db29cc8e96731425f097800a0fb8295097c05e29483da1f582aaab7abba2428e823a2825e2b59cc50e7c3da02cc00a0f0851201780b20f0805e17283b20e787da12b85aa0ef83ea10c857e16b823a48b9d4d16bd0a61cc9e5d0fac4da1cb81621ac872a16b9d4e0fa9dfd172c39e1f6805e0f084ae16a87620d785ca13685de1cb816216b833e9518e0645c84863378686a0c9569177c3be13685aa29486c610c833e4fb917a45b921e49b85e6177a73675645e70cf8b2a0d790a688f838e3b7855e5f68aa612aa33a178c9f209d45df0ef9d5a9b98eb110ccd1642b91e63da8b42afa84323c9883e30b9305172c0b201743c30d6839e1f6837615994c902ce2da02ca4b10e7c05e0e783c20d685de0cf851a0f8852255243c30e7805e14685de0cf8f5e0ec83c246390a61218bd2242808a2cda1b615ea5ee8a492923b788561cb43c30178a52340885a242439f0dda512017890a0d7839e177833e3d783c202285e21cb85ca0a28d09178c5de0cf83c249c838e0d48fe64908ede215855d177c1624798f261e0405f017837612041fb31581fa4d09c2d0d9c36693842b30d982b1174c36618a421f0d9821d0e9c3660e9439b0d983990eac3660ea40e30d980e100ec36600e443f0d9843d075c36607545cf0d98a81171c36628a45c30d9916916fc36637643bf0d983bd0b1c3660b145bb0d98d6516dc36632745b30d98b5d16ac3662f345a30d99389167c366253457f0d986e50a2c3660a242530d9825115ec3669d4456b0d9a775157c36678845530d9870d152c3661bd45470d988cd08ec36608e45430d99f0914bc3667c5451f0d99ab5146c3669e2450f0d99941140c3664a044fb0d9876d13dc366896425b0d9825913cc36615e44e70d9880d137c3664d644d70d997f912ac3663d3448b0d9962911ac3664da445f0d9936510ec3665fd44230d995650fcc3665da43d70d998050f3c36660443cb0d990d90f0c36654d43b30d9956d0e7c36654343930d99561) (ReplayFast.packedGroup 6 0x51412357c83760e340eb33b8d0604880e9058d0ba0588f1e112416342e90460ee81626dba4f63f2416394f8a6e9d140ab0878302102406b058a10210c8009013c04e0a881960f6404f01382fe60d83d9013c2a27318d5a0bf8c3a30b80aa013805ea1e9cc60e684a60ad81fd013c06a013828e30e85da19240ab0a8828e0bf8c2e5b79cc625d8216083855602a8d9e8af83aaa9f83f502adcc6013828e3558c3a30b80aa73581675b79cc625d9032172946649285b61b5831d02ad6de8149cc501adcc65b78c2e30e816608f82a2017828e0bf80aa2618eda09c84fa156820e067806902aca7e0a39cc63558d5a02a82722ffa50102adcc65b7823e30b8c3a05982a20a382fe156820e067819613e80a908fcc3a30b92ca7f841670ad9fe102ac05e0c4806b0d281fe7bb404f013823e0a79cc65b7804e2619fe1013d6de01a82a20bf8c2e3089cc65eb824a2fe983601389820c8898604e80aa0bb8785013cc2230b8c3a7318d560a3824a013828e0599cc5013cbfa5b79cc60ad80aa2c5804e987424b5b7806a7318c3a30b824a36782b60cec5ca735424b09283a90c4dcc63688399092c2fe5b7806a0a897ae155870630e9cc609283990a8dcc65b782a230e8c2e4ca8d560bf9cd60d283ca95c87da21742a330e8c2e0f4429f7318d563568c2e30880aa64b8ba50a3cc3a30b8c224e0828e0bfa6fa5b7a3da155855a0f196de016829e9a386961a49cc630e8c2e30880aa64b824a2c3802e77396de016a68e7318fd6286a62640c838a39d84a50a7c4da30b9cc60cf820200ba062332a6250a3cc3a30b8c224e09cc6098a94a0a7828e8178d9e0ea429f0bf96de0a7864e5bb865a1de806a03f97ae8c7429fa5284da0a283bd0a3c2621368fba699426311c84da0a8844664d842a69641cb48da0120f6411f01783ee17341077319b1e041811e3be848e7f5a30a8f681ca03b81cf07782ae0f641cb6c7811e3be9cc68c2805e0728b5226341cb6c7811e3be9cc6041a1e28c2878a8f69fd612381ca07384160eb41cf6c79cc60478efa8c29fd60779b1e731811e3be9fd63c081ce0a78bdea2e41cb017a66a23a897e154a9fe09892ea072411f02d80360478351073c3ca0eb411f7319b1e04181ce047a06e7f8a7e1047c0b66c79cc60c4811e11f8c2e3089f8600d8f0212280ee09a86de077828e9368ea20ca88be41b41cf7319b1e9cf80b6a5284da07380350c4c1067968f1e86ea06e196411f047829f0ce83ad047c47e3088c3a30b9b1e731a73e4e0833e0419e5a869811e32fa9065a8831210080360f8822a27a8a4aabf808a4b3829d0c4c52a118411f11f8c2230e8c2e6c79cc69cf9382041a2520479fe6149909e2c283260f6428f133828d0c3caea001a7b50a0e75e0a0428f12f9d25075c8aa07589ee078417323088b66b484b66a3415f03ba6b9043cb262c695d5025cb062b99f8e2ef40430d2940900dc10e00d804201c898231c887a0538152040810a03e80964ce40fb3718dfe1d6843d025c10e00d80423248982294809503cc0f205c4043043803605780fa502804201b8c76122827b0f682475198362063822a25da0528af815240a982e144404300d810e7f6803603e940a010902a043946608cd1ba64b80124828af5081c6d6186831d07fc54a15089f6078c3d60d695c1010c10e03e940a007803681483ca113928a343832aaa3804105cd032269414301b933a054404305084a601088ba1259d0103ec15e00d810e0c3832a294aa26a9c80fa92c844e9c383b9057c3ea081803670e810d025ce9e078403700d83ea5a3810e025806e00da3c1025c0360fa81fe3be4037008810e025803608c805e1018186325827a04f813a05c8c66396897e072815e28b8b59057c02206184063258d8e4ba8f2a68c815e16e84a28949dad05cc09608c832a05c824509ec0360178096008810e39c808508cc27a008809600d810e017840604ea25208c82ce0df427b043809600d940a0078022017852e10181861708086152a8422788152907a581021c0221e284a298f9dad00dc096043803603b808609183ba03e8329021c09600d80ee043801e92c808500dc096043803609e8eae3aa8d1e007427b09e9cc602583dd09ec036025810e03ea2da7e342331289a8503ec44e92ca739025c0fa2938a5200dc10e0258036074c3ba98f9df9025c0727e8809503ec0fa008805e163810e502844281f85ad03ec10e92b80220178d8e36481d20a39fe203e815208c827a3e7a8120e983950a3c10e92b8a4a05c940908cc1520418d89074c022043806e01a84c638c417300d805e043802239781720dfa5ea795417300d82ce04380221289a86041805e397a2526b1408700d80220219aba39c805d021c10e0ca8022128804204180868948405021c036017404376a88ba76b4037394832a043801e0ff81d20088232293844e3468e8a13184a20cf83c20219a526b1845600d9aa210b9a7214180426ac8532408408700884c60ca83fe))) (q (q (ReplayFast.packedGroup 6 0x6383d9025c02601c822a00d848a04f8056025814a39f8532a0083ee09687320a5409701c8036001802b00a82ce09b4073001801a041802604e82168f681ca18b401b009813a001805601c9e5a006904e00492360a2801d01cc026001805673190128939052185828a0858035006c02604f805629f800604e81327ed994a0558e7e0f640130a28035001c026006813a7e5801a009813a001a3da00481ca9d1401b0098006085805a054a25e0068c769d180de9cc887294f848a040810a8af9fe28f6805601c902a40c9f2e10f8af28f485120b28f4901cc32a070a80601c80f67ad401b015992e46e9f2e40a9cd5001c0267f680260018c92006809636c815201b83ba3a58e9e06240970098006324832a00d809625d81e6025802604f848a36d8279025c05e006800600d8026054a06e37f806e7359032081832a0cfa93e3319cd1006c026003813a006833a009813a006933a04080fe042805631d848a990942a0c39fb1006d33a00980fe04e800e006800632480360158daa3a78cea73581a601c802604e80f60d6871e27184a901ce35a2b9809d001c026001898221e807231c815204281024ce8a5203e40070099fda02a80260018ffa3fd902a73588229d1400702a8c5e0098056046806e9d1a53e10780060258cfa122813a80c8eea09a824603c411b015823200940ab015803600988fe947820e25d8a5237f811a9d780aa025826102acba23fc875a0c68c7602a411b00988fe25d8a5237fa51e7f6811a40a875a31d9cd5046c02625d8a5237fa4c6015811a025c006025411b0098a52083805664b91ba735920a0f683269f587da059405312f9d29009c12a481805204780560f68bfe009905231fa8e604682e669e86d208640270f6812a187920604780562e88ff2ab09e5a40999d60059a7a009a0de70782260868ae6238912298582fa06f84120dda5ed04ac11e050812a36c8a4a028c0a20f6412b050812a0478c76015942a0518a520018dc29918ffa35698de2e983da05380de9cb414f00d821a0f8831617a835e13987b5051c14204a83da0478c760518e9e370a6462958d5a06692ee9cb8219051e8a26db414304a811e31d805608b82260a080629cb80de6379b6e38f83da40a819a05f890a0028316005892904ac3da0478c760158bfe065abb6089821a0f9a732018a72e621930a0058af22c18b0a50a8cba1458555047c2a66359b1e5b780568ca902a86040d37c79ae622f9ef9028c176005409701b848aa82407b1c7803501dc0d24109b99015cbde01e814601d84022de809648189ea3b48226015805d025c1462f7807a0288bda8df8076047848e10089ea054812a0ca80de025820a0f6412b2f781460749036028a63e01e807622a80e601781620cc411f27a803623f832a04aa63e05c84b901dc4020518bda2f780a28df807a9cc80760ca811e04ac03604a88ba06d412b034821d047e73227a814101dc0a21008bda2f7a37e01e8b7a01da4b201781fe847811d01dc0a29cc8c6a10081462f68bde8df807a27a84da9ce83a21879206088807640d812a0be85860ac41472f68bde028807a2de903a40f81460fa814e05b832a0faa37e27a9b6e991819e3acabde9cc8d1e4f481f227e419f6dba4ba07e416f2888a121504147028903e40e8bde01e81466dba646058833e05ba7320e1416f6db89ea2d141470288c7640f903a2f68bde8df807a2de806e98fa2d60518162107833e0ca89ea05ba732070a4c905bc1c600d414727a805e8dd89de07f40a301e89ea2f78b7e2de8b762dc81466c783ae0419cc605390362c59fd608a805651380a1051d03a5b640e70ca836a2838541015c1fe92e819a01582c501ec07a034807a0498bde40e903e0399b3631da7326dba72e991a3960e1833d039c07a132803501ecbde03981460f6807a02180e605183da01e8bde40e816d01ecbde0538bda2e08216083831a849807a40e903e7f6887a0aa85aa849803605381a673580f69d196920cfa5ee1b3a7fd01ec0362f781d240d819e98f802a0b08079067c0363be8c3e04182c20c786260a1416f7b2816e98f81e9021c0861e2a63e133a7b1051c4020678bda2f79b1e8df821e07d805e0de80e62ea823e092956a0e483b20519a460ca921228f91c287f8421092c19e2f78bda0399b1e8df821e07d805e08f80220d783e108fcd92109421f6eb84ce6e441f72f68402067837a29480e62f780f5067cbde40e903e6ef9b6e6cd858a99181624f3833d039e7ce039a8060d68bde40e819e7f5a63e00d81061cf85a1067c19e9ec84ce021419f085810f1ff8035039c4ee04390a6039903e187410f2ea8bda0d684ee058833e043819e301920e83481f61ff9b9507dc1620cf835a2f68bde294832a07d8146579a7c655141f70d695ba9f1953d051e2b233882563b78145067c4ee0d6819e14340e742980e66ef8e864c9419f058833e39481f657daae602c41472f68bde051903a6c7a37e0be41476cda37e2964123048835a) (ReplayFast.packedGroup 6 0x9cc818505ec17a9ce800b041828a002417b05e899107cc61e0469b35006c0ae00688b66cb41eb0479b6d039c0da0398115050c89e05089d9079c0be01b41df31c8c66066409717583d9023c08e39d8e6a7b4403f0f684fe0488722792857204884fe1c8816a05198761f68e1e701852279589ae025402b045803e00a41db0fb809d000c00216741d3000840d072c00215741c70008501070c00212a41bf00083b1038c00257d409f0008295026cc72042408f0909eb900ec1220a282b9003c0be007400b00783b9000c35e001823a00e800e0cf80060cb856a0d681b60d58146026800213880ca0359e5e13d87ce18d400300e835a06d835602699e60cb856a0519c260ff800e0cf8b360018122117846a0028e5242685a60cd915a455915e3f890e24418002027a2ea7a8a0b64ad87ce8e1917616aa35e02393ed027c00a0ff835a39485a645690e20519c26027865e0f183b675b409f0229e5d026c35a06d832e15a800e001809900ec3560f8800e001832e15a835a06d81469f5803a026c3ca0dc8e1e063400f0018122027832e15a835a06d80e214687ce668a5120ba800e02640e3038800f018805a003a7d9038c65e00181220698bd20cb856a0d681b6119988613fa8c603881460cd82da82b92b285ea0c2983a866a6a901e11d84260178d7a03b816648181de04c82ad026c2aa0d681b61f392f202686a906ecc7604741ab38881a906dc51e00283b1069c75e1d383b1067c13a05c4153054805d066c98e065ceaa01740c7031805d064c1469f540f33ac8dba03c418f05181821f6a2c505bc16e045418b05b805d061c10200d41831f681460c9417f12189d905dc2260fa417308a83e9037c0de0fa40db03683e905bc57e0fa40bf02f83e902ac0aa0fa413f04f83e9059ca4e0fa415728d83e9054ca420fa414f08483e9052c2160fa40d703583e9051c1960fa40cb03283e9050c1920fa413b06683e904dc17e0fa413304e83e904bc1820fa4087021837904ac2e6094406b5ed8069012c1da012411f001aa8d046c0062264113001a10d042c00636f4103001835103fc00637140fb001a59103dc00631640f323d8329039c84e0ca40df2928329036c0da0ca40cf3478329031cd160ca40bf037832902ccd020ca40ab0338329028cb3a0ca40970fc835a546402f0018545005c74e00d400b0f680060d6802e0488016120800a0cf80964d48335025c3caab7400b005835e13a809613c835e15e835a005848200281e28b2a45202a40970d6801612085820fa4017048800a0d781e200b84ea0d6827e0cd8fe215e85c6ae2835e048800a078802e09f834e20a809608e84ea17180160d683363f891ae4ac8bf216f8abe2b28dd202880be02c84263d48ade02f83ea03183468e740c715d84d902fc4ea0669e0a35c974502cc92e0ca835a0fa85d202f812e9ac9b96137886e7a940a329083560fa4097002835e078802e09f833e048835a0cd8fe213a80964aca17a15e85c65d940973f8827e0284017048835e00281e200b827e0d3882a0d683363f882aa13a885200592b2025833e028c5c68ba409728e89223dc8b4234582669e3a255005c1223f88bd20d7a0c2025823a0054097830835a0d783ce048833e08ea3dd005cf72493400b100835e0d680160178de2268802e13a83da15e8006048823a2db809610e800a1f5a36aae18909025ce460d29ee5005c01602883da15e802e0d697b60cf809604880b24d583cd02cc02e02581221ce87d600282aa3e08bfa13a8a722cea00a89f809e588847a037a0722369db2751841a13640a30058e520d6825d025ce520d6900a0e7401702c80162ee80960caa666483a0d247289fe37b89be2748b6214280c5005c3da0d6823600181220d38fe220a80164a3a56e15e4097025835a0cd80e64f8900a00b8fe20d7834e20a83da03c833e028a30103ccd169ac40e702c80e62c78d162d08fe237b802e4a18ede03c90661e7835e15e40f32f492b2337a0c22a482f615340e737b900a0cf83722c68eee3d6a30204492b635e92023e6a96502cc35a0cd40ab0d6800a0cd402f00b83da15b835a0cd80b2100406b002806a42b8f6a8f8402f00b8095029c2d20b8402f0f6835a0d583ea15b905a00b85aa1ea835e402834e3f8a2a620a80a34aca0c2005cbd2402835a0d9a4b6407842635e8016041409f1d78035025c0060484073061802101bc2220fa40070018401015c1ba132849a6d640533a583b900fda9222d88c26a3402b7779dd222e9a95009c8fe0ca803600980523b088ba12f9a59009c8fe0ca8036009802a2308e4100acea600d402722d88be688401b00684ca029401b6e484c27404007009800601c801a085802a00d401b02580260018072731806e00681524ce8086027805e058833e00f9cc601b91f601583da2ff8136409aa09027c0e6a1081fd025c01a00181d2009407300180260069fd698f80360418289006c0722938a4a001801a028810501cc072009813e08a8096)) (q (ReplayFast.packedGroup 6 0x8cc8001005ca16000400b0028425004c00a000802e0b5400f3fa84fd000c4660f680160028046006814e13f800e0098002048872200487d600a833e00c808a00f9e4a13681c207580bd006c00a01184fe003802600081221c880121f587da421801e00a833e05d801a6c788e2022893a070401f002983e016801e80480ca05a9e665d140130028046004983e01688b1004c0460038012018809222c40136c796de3578012864818e1244017a018001003c3da00380160008146159851d005c00e038800a0038bee150803a00581e224480369f584fe146a0ae3d892b64ae92be46c9176473802227a818a01089b9011c10e000404306284fe000a7d600581e2074807a22089ea1468f620c18bee02d814a2b382922ccaac6444a1fa01287fe6394023002a7d614680160788542000829200881d62208b3244487fe66c4023000802201f4037002800200581e2074854214780060488fe290980229f24017054803605d805a60c80160c68b9e050403b00380020d08569008c18a02f8171005d832144400f0dd80030f6800a06f8b2a00585aa109800227a8152062a5ba09d920e2448022220916e472a0d226d8dd20158336019818e0cf80ba06b84ad000c00a06f8b2a01081261098016000800e09d813a00d8032804805a01480a5003c36e48591b248491c248391ca2828bb224480228e889460568dd235e81724178199000c00a06f8b2a1098bb2010812600585aa01382760178912a27921248591c2480894635e80020cf80460039f3202881c9000c00a00e806603180023748195003c00a06f804e1098b2a09da89e2ec801616a808a0038046048404f010813a00d817e804805a02a8925003c00a00585aa3d7842606f8bb2010812609d805e244a89e653997e483921232f91ca470894225188324038116003804d015e0ae13f40430028426001812206f8042062ab3213f404306f8176015805e04e83d9008c29a43b4017008833e07684fe0aa80160cd819212b81be00284262ec939a0178a0a04e831a2e789ea05f401700281da0aaaade060abba01081b600580120178085008c00a10981be00884fd00dc1520674023002803a04881861cd8d9aacc802203680be03180fa98084da10d83da81c8036068405f002805d00cc13a00c405f1788425015c00a001805602b93aa0de403f00f805d019c06a017405306a805d013c0f2017404309f805d00ec1620174037080805d00cc0c2017402f39480fd00ad0ae0174027429805d006ce9e01740173a4805d004ce82017400b119800600280de059805e00584da3338012061918a0528019005c10200b801600a802500bc00a052803500ac02a025821900ac0d604740170098122004800a059805e0d2802e00580427b59baa05380d63999c260f69ee60c181a20128459005c12200281660d2802e055801607c802900bc012002816601780de25a89760528d8e034402b004800a059805e09389761329bd5009c00a0598081006c1b206e8075005e80607140130028166017807207d800a0139b1e041814a004400b0058066002801a017803a0098aba07781e9009c01a019803a00281f1005c00a2648066006801601b803a6db401b019800a00580260f680ee2648dae368805200a801a023806279aa602032845205d81367dd803200b812a4a881ed014c00a03b8992009aaaa0149b6e9cc809d023c00a03b89920f68016009802a00680620248175019c00a023815e03b899236b8da202680663a091a5026c08e00280ee26483da01a833e00580261f58102a2885de02284b1024c09204da51200c406f35781ba044809a006402b01b9f7600a409f7dd806d00ec0060d24017002802602380ee26480165b79f7605d4017023800a03b89923688dae00980166dbaaaa039816e02f91c5005df760799889002c01600e808e03380b267c8052002408f009808100ec016009803a02081869cc80521e2403b005813204f803a03b808e05ca73201481cd023e3da061403b00181220178a1e00ea3da069803500ec05e2808a1e00181223638016009808e1d3802203d8039023c05e28781b5005c02600580830178073165853d005c13200980ee01c802a8f680ee009813201c802a04f8082005402b00d849a00a40739d78e4a3aa401700181221368072005856212b407303a8102007403ba8f81e1009c02601c80ee264803a04b817500ec1869f69f969809b6e1148e820258555009c07200e813e04c80263ad8102023801d009c13204f80269d1808f061a3da020c0ca020402704c813e01c80ee00e96da0098e828f69f969be808302083d901cc102017803a01c808e046809e0428e766cb410b00e805e001813e042834a047d8860f6409f00e808e12980ae165853a14d813e0b7809e704830a7a5410b7b58e767b240eb3ada6020ee409705183d900ec03a07d804f3178052042811e013403b001817a0bc813e04c81f6041801200e831e032a3da017944a00c8d1aa35809603a41f7) (ReplayFast.packedGroup 2 0x48006000812209d81be2ca802213f400300283360769876000400b0f6800a06f80162caa5ba483a0d200684ae00380260078275006c01a13f40273bf84fe82b85a9002c00a004c0060048121000c07200040230af8001007e262000401b))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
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
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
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
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z519:=zu 10 0 [11,14,42] (by decide)
  have Z522:=zu 10 0 [11,26,42] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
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
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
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
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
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
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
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
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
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
  have Z2246:=zu 43 0 [42,41,11] (by decide)
  have Z2249:=zu 43 0 [42,47,11] (by decide)
  have Z2251:=zu 43 0 [42,35,11] (by decide)
  have Z2252:=zu 43 0 [42,59,11] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2450:=zu 47 0 [45,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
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
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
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
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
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
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  intro h12 h16 h22 h24 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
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
  have good : Claims4 f s31594 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk109.2.2.2.2.2.1,bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u24 Z990 24),(zp true [7,22,31] [] 0 0 (by decide)),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 (R u16 Z1642 16) 24),(zp true [31,38,41] [] 0 0 (by decide)),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u16 Z2450 16),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 3 5 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u24 Z1154 24),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1887,(zp false [6,20] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2666,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u24 Z372 24),(zb 44 0 (by decide)),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1316,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2055,(zp false [53,54] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨Z2815,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z2815,Z2815⟩⟩,⟨⟨Z696,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z696,Z696⟩,⟨Z1483,(zp true [22,31,55] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,9,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2973,(zp false [39,51,54] [] 0 0 (by decide)),Z2973,Z2973⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zl 61 1 [60,63,57,53,45] (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u24 Z1006 24),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1756,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zb 18 2 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1192,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u78 78) u93 93),Z1192,Z1192⟩,⟨Z1965,(zp false [17,51] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 51 5 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1343,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1343,Z1343⟩,⟨Z2085,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),Z2085,Z2085⟩,⟨Z2836,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),Z2836,Z2836⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1531,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1531,Z1531⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,18,33] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zu 62 1 [63,58,30] (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z329,(zb 28 0 (by decide)),Z329,Z329⟩,⟨(R u24 Z1211 24),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1988,(zp false [24,53] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨(R u22 Z2743 22),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R Z510 u78 78),(zb 59 4 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1383,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1383,Z1383⟩,⟨Z2155,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2155,Z2155⟩,⟨Z2868,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [41,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1580,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,bk107.2.2.2.2.2.1⟩⟩,⟨⟨⟨(R u12 Z161 12),(zu 63 1 [61,55,31] (by decide)),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 (R u22 Z1107 22) 24),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z1856,(zp false [3,51] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2633,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2633,Z2633⟩⟩,⟨⟨Z349,(zb 37 1 (by decide)),Z349,Z349⟩,⟨Z1284,(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),Z1284,Z1284⟩,⟨Z2021,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2021,Z2021⟩,⟨(R Z2783 u86 86),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(zb 62 5 (by decide)),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1420,(zp true [19,37,55] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z960,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1606,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1606,Z1606⟩,⟨bk45.2.1.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 59 1 [63,51,43] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u24 Z994 24),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 8 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1160,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨bk45.1.1.2.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2670,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z386,(zb 47 1 (by decide)),Z386,Z386⟩,⟨Z1320,(zp true [14,19,31] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2062,(zp false [3,5,18] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2819,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2819,Z2819⟩⟩,⟨⟨Z761,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z761,Z761⟩,⟨Z1490,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1490,Z1490⟩,⟨Z2242,(zp false [5,9,57] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z2979,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2979,Z2979⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1018,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),Z1018,Z1018⟩,⟨Z1771,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk49.1.2.1.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zb 21 0 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1973,(zp false [18,20] [46] 0 1 (by decide)),Z1973,Z1973⟩,⟨bk113.2.2.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z455,(zb 55 0 (by decide)),Z455,Z455⟩,⟨(R (R Z1356 u92 92) u94 94),(zp true [14,31,37] [] 0 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2094,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2094,Z2094⟩,⟨Z2840,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u22 Z1536 22),(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk45.2.1.1.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zl 62 1 [63,60,58,46,30] (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z333,(m.conC 5 (by decide)),Z333,Z333⟩,⟨(R u24 (R u22 Z1215 22) 24),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨Z1992,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),Z1992,Z1992⟩,⟨(R u22 Z2750 22),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(zb 61 1 (by decide)),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1403,(zp true [19,22,55] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2178,(zp false [3,20,39] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2874,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z2874,Z2874⟩⟩,⟨⟨Z923,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z923,Z923⟩,⟨Z1584,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1584,Z1584⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩⟩,⟨⟨⟨Z177,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112),Z177,Z177⟩,⟨(R u24 (R u22 Z1111 22) 24),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z1866,(zp false [5,17] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨Z2648,(zp false [17,20,51] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z353,(zb 38 4 (by decide)),Z353,Z353⟩,⟨(R Z1304 u81 81),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2038,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2038,Z2038⟩,⟨Z2787,(zp false [20,33,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z589 12),(zp true [7,26] [32] 0 1 (by decide)),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u12 Z1425 12),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u43 Z2225 43),(zp false [3,33,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z970,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1616,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1616,Z1616⟩,⟨bk45.2.2.1.2.1,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z998,(zp true [7,37,38] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z244,(zb 13 1 (by decide)),Z244,Z244⟩,⟨Z1167,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),Z1167,Z1167⟩,⟨bk109.1.1.2.2.2.2,(zp false [9,54] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2674,(zp false [17,33,51] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨(R Z402 u88 88),(m.conC 10 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1324,(zp true [14,22,31] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2067,(zp false [3,5,39] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2823,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z2823,Z2823⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1523,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1523,Z1523⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2986,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z2986,Z2986⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1775,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk113.1.2.2.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z309,(zb 24 1 (by decide)),Z309,Z309⟩,⟨(R u24 (R u22 Z1202 22) 24),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z1980,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1980,Z1980⟩,⟨bk113.2.2.2.1.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u12 Z474 12),(zb 55 4 (by decide)),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1361,(zp true [14,31,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R Z2101 u112 112),(zp false [3,17,57] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2846,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u16 Z791 16),(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1572,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1572,Z1572⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk43.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zu 63 1 [62,61,59] (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u24 (R u22 Z1099 22) 24),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨bk107.1.2.1.1.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.1.1,(zp false [9,30,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z340,(zb 33 3 (by decide)),Z340,Z340⟩,⟨(R u24 Z1220 24),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z1996,(R (R (zp false [27,63] [40] 0 0 (by decide)) u64 64) u92 92),Z1996,Z1996⟩,⟨Z2763,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z2763,Z2763⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 61 4 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1409 u92 92),(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2201,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2201,Z2201⟩,⟨Z2883,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1588,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z1588,Z1588⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R Z188 u76 76),(m.conC 2 (by decide)),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1115 22),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1876,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1876,Z1876⟩,⟨Z2654,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2654,Z2654⟩⟩,⟨⟨(R u24 Z359 24),(zb 41 1 (by decide)),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1308,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1308,Z1308⟩,⟨Z2047,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2047,Z2047⟩,⟨Z2797,(zp false [20,39,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u12 Z1429 12),(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨bk107.2.1.1.1.1,(zp false [3,53,54] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2947,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z2947,Z2947⟩⟩,⟨⟨Z980,(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),Z980,Z980⟩,⟨(R Z1620 u93 93),(zp true [31,35,38] [] 0 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zu 61 1 [63,57,53] (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u24 Z1002 24),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1731,(zp true [35,37,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u22 Z263 22),(zb 14 1 (by decide)),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1188,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨Z1955,(zp false [17,24] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2678,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z2678,Z2678⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 51 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1330,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1330,Z1330⟩,⟨Z2078,(zp false [3,6,53] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2832,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z779 16),(zp true [14,22] [32] 0 1 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u22 Z1527 22),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u43 (R u12 Z2251 12) 43),(zp false [5,17,53] [] 0 0 (by decide)),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(zu 57 1 [61,49,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zu 62 1 [63,60,58] (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1780,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1780,Z1780⟩,⟨bk113.1.2.2.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z323,(zb 26 1 (by decide)),Z323,Z323⟩,⟨(R u24 Z1206 24),(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1984,(zp false [20,39] [46] 0 1 (by decide)),Z1984,Z1984⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z505,(zb 59 1 (by decide)),Z505,Z505⟩,⟨Z1367,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1367,Z1367⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u24 Z2856 24),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1576,(zp true [26,31,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,bk107.2.2.2.1.2.1⟩⟩,⟨⟨⟨Z139,(zu 63 1 [62,59,31] (by decide)),Z139,Z139⟩,⟨(R u22 Z1103 22),(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1843,(zp false [3,20] [40] 1 0 (by decide)),Z1843,Z1843⟩,⟨bk113.2.1.1.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z345,(zb 35 2 (by decide)),Z345,Z345⟩,⟨Z1266,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1266,Z1266⟩,⟨Z2015,(R (zp false [29,39] [40] 0 0 (by decide)) u94 94),Z2015,Z2015⟩,⟨Z2774,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R Z559 u76 76),(zb 62 1 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1415,(zp true [19,31,59] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨Z2205,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2205,Z2205⟩,⟨(R Z2891 u88 88),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z941,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z941,Z941⟩,⟨Z1592,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),Z1592,Z1592⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 59 1 [58,57,51] (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zb 3 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u24 Z1150 24),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1882,(zp false [5,33] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2662,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u24 Z365 24),(zb 42 0 (by decide)),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1312,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),Z1312,Z1312⟩,⟨Z2051,(zp false [30,53] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2809,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1467,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1467,Z1467⟩,⟨bk107.1.2.2.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2959,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z2959,Z2959⟩⟩,⟨⟨(R Z985 u81 81),(zp true [7,19,22] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1625,(zp true [31,37,38] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,bk109.2.2.2.1.2.2⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z991,Z991⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R Z2456 u64 64),(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 6 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u24 Z1155 24),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1888,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1888,Z1888⟩,⟨Z2667,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(zb 44 1 (by decide)),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1317,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨Z2057,(zp false [53,57] [40] 1 0 (by decide)),Z2057,Z2057⟩,⟨Z2816,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z2816,Z2816⟩⟩,⟨⟨Z724,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z724,Z724⟩,⟨Z1487,(zp true [22,31,62] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2975,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z2975,Z2975⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u24 Z1007 24),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1768,(zp true [35,41,55] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [9,17,57] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R Z295 u78 78),(zb 18 4 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1193,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z1193,Z1193⟩,⟨Z1967,(zp false [17,53] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 52 1 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1353,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1353,Z1353⟩,⟨Z2087,(zp false [3,17,18] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2837,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),Z2837,Z2837⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(zp true [22,41] [32] 0 1 (by decide)),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1532,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1532,Z1532⟩,⟨(R (R Z2294 u76 76) u112 112),(zp false [5,18,53] [] 0 0 (by decide)),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zu 62 1 [63,54,30] (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z330,(zb 28 1 (by decide)),Z330,Z330⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z1989,(zp false [24,57] [46] 0 1 (by decide)),Z1989,Z1989⟩,⟨Z2746,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2746,Z2746⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(m.conC 0 (by decide)),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1384,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1384,Z1384⟩,⟨Z2175,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨Z2869,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1581,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1581,Z1581⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,bk107.2.2.1.2.2.1⟩⟩,⟨⟨⟨Z164,(zu 63 1 [59,55,31] (by decide)),Z164,Z164⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1858,(zp false [3,54] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2645,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2645,Z2645⟩⟩,⟨⟨Z350,(zb 37 4 (by decide)),Z350,Z350⟩,⟨Z1290,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1290,Z1290⟩,⟨Z2022,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z2022,Z2022⟩,⟨(R Z2784 u86 86),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u12 Z1421 12),(zp true [19,38,55] [] 0 0 (by decide)),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z967,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z967,Z967⟩,⟨Z1607,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z1607,Z1607⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u24 Z995 24),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 11 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1161,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨bk109.1.1.2.1.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2671,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2671,Z2671⟩⟩,⟨⟨Z392,(zb 47 2 (by decide)),Z392,Z392⟩,⟨Z1321,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1321,Z1321⟩,⟨Z2063,(zp false [3,5,20] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2820,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z2820,Z2820⟩⟩,⟨⟨Z764,(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),Z764,Z764⟩,⟨Z1491,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1491,Z1491⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2982,(zp false [51,53,54] [] 0 0 (by decide)),Z2982,Z2982⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1019,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1772,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zb 23 0 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1197 u88 88),(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1975,Z1975⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z459,(zb 55 1 (by decide)),Z459,Z459⟩,⟨(R Z1358 u94 94),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2096 u112 112),(zp false [3,17,33] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2841,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(zp true [22,55] [32] 0 1 (by decide)),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u22 Z1537 22),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,20,33] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.sepC 58 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zl 62 1 [63,60,54,46,30] (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u24 (R u22 Z1096 22) 24),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨bk107.1.1.2.2.1.1,(zp true [41,59,61] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z334,(m.conC 11 (by decide)),Z334,Z334⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z1993,(R (zp false [27,33] [40] 0 0 (by decide)) u92 92),Z1993,Z1993⟩,⟨(R u22 Z2752 22),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(m.conC 7 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1404,(zp true [19,26,31] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨Z2196,(zp false [3,20,51] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨Z2877,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z2877,Z2877⟩⟩,⟨⟨Z924,(zp true [55,59] [32] 0 1 (by decide)),Z924,Z924⟩,⟨Z1585,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z1585,Z1585⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 59 0 [51,43,27] (by decide))⟩⟩,⟨⟨⟨Z179,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112),Z179,Z179⟩,⟨(R u22 Z1112 22),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1869,(zp false [5,17] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨Z2650,(zp false [17,20,53] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨(R u16 Z355 16),(zb 39 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2043,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨Z2790,(zp false [20,33,53] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨Z618,(zp true [7,31] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1426,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1426,Z1426⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z971,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1617,(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),Z1617,Z1617⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zu 61 1 [60,63,57] (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z999,(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,55,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z247,(zb 13 4 (by decide)),Z247,Z247⟩,⟨Z1185,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨bk109.1.1.2.2.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2675,(zp false [17,33,53] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 48 0 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1325,(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),Z1325,Z1325⟩,⟨Z2069,(zp false [3,5,53] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2828,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u22 Z1524 22),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,17,33] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2987,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z2987,Z2987⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1777,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z1777,Z1777⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z310,(zb 25 2 (by decide)),Z310,Z310⟩,⟨(R u24 (R u22 Z1203 22) 24),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z1981,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1981,Z1981⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u12 Z475 12),(zb 57 3 (by decide)),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1362,(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),Z1362,Z1362⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u24 Z2847 24),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u16 Z792 16),(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1573,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1573,Z1573⟩,⟨bk45.1.2.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,bk107.2.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zu 63 1 [62,61,55] (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u22 Z1100 22),(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1833,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z341,(zb 33 5 (by decide)),Z341,Z341⟩,⟨(R u24 Z1226 24),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2000,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92),Z2000,Z2000⟩,⟨Z2768,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 61 5 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1410 u92 92),(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2202,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2202,Z2202⟩,⟨(R Z2888 u88 88),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z933 u81 81),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1589,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),Z1589,Z1589⟩,⟨(R u109 Z2328 109),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R Z189 u76 76),(zb 0 4 (by decide)),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1120 22),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨Z1877,(R (zp false [5,29] [40] 0 0 (by decide)) u94 94),Z1877,Z1877⟩,⟨Z2659,(zp false [17,24,57] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(zb 41 2 (by decide)),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1309,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨Z2048,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),Z2048,Z2048⟩,⟨Z2801,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z2801,Z2801⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u12 Z1430 12),(zp true [22,26,62] [] 0 0 (by decide)),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2949,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z981,(zp true [7,14,55] [] 0 0 (by decide)),Z981,Z981⟩,⟨(R Z1621 u93 93),(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,9,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨⟨Z35,(zu 61 1 [63,57,45] (by decide)),Z35,Z35⟩,⟨Z1003,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1003,Z1003⟩,⟨Z1742,(zp true [35,38,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u22 Z267 22),(zb 14 3 (by decide)),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1189,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1189,Z1189⟩,⟨Z1956,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1956,Z1956⟩,⟨Z2679,(zp false [17,51,53] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z429,(zb 51 1 (by decide)),Z429,Z429⟩,⟨Z1333,(zp true [14,26,31] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2079,(zp false [3,9,20] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2833,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z780 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u22 Z1528 22),(zp true [25,31,41] [] 0 0 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(zu 57 1 [61,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zu 62 1 [63,60,54] (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1042,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1781,(zp true [38,41,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.2.1.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z324,(zb 26 2 (by decide)),Z324,Z324⟩,⟨(R u24 Z1207 24),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1985,(zp false [20,54] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨Z2731,(zp false [18,33,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(zb 59 2 (by decide)),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1371,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,18,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u24 Z2859 24),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1577,(zp true [26,31,61] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,24,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,bk107.2.2.2.1.1⟩⟩,⟨⟨⟨Z141,(zu 63 1 [62,55,31] (by decide)),Z141,Z141⟩,⟨(R u22 Z1104 22),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1849,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1849,Z1849⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z346,(zb 35 3 (by decide)),Z346,Z346⟩,⟨Z1275,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z2017,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨Z2777,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(zb 62 2 (by decide)),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u12 Z1416 12),(zp true [19,31,62] [] 0 0 (by decide)),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2206,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2206,Z2206⟩,⟨(R Z2892 u88 88),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z957,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1603,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1603,Z1603⟩,⟨bk45.2.2.1.1.2.2,(zp false [5,39,51] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 59 1 [58,63,51] (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(zb 3 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u24 Z1151 24),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1884,(zp false [5,53] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2663,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(zb 42 2 (by decide)),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1313,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),Z1313,Z1313⟩,⟨Z2052,(zp false [39,53] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨Z2810,(zp false [20,53,57] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1471,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1471,Z1471⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2962,(zp false [33,53,54] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z986 u81 81),(zp true [7,19,31] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u24 Z1630 24),(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,20,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,bk109.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.sepC 61 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z992,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Z992,Z992⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(zp true [31,38,55] [] 0 0 (by decide)),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 6 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u24 Z1156 24),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1889,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1889,Z1889⟩,⟨Z2668,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z380,(m.conC 4 (by decide)),Z380,Z380⟩,⟨Z1318,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1318,Z1318⟩,⟨Z2060,(zp false [3,5,6] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2817,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1488,(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),Z1488,Z1488⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2976,(zp false [39,53,54] [] 0 0 (by decide)),Z2976,Z2976⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u24 Z1008 24),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1769,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk49.1.2.2.1.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z296 u86 86),(zb 18 5 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1194,(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93) u112 112),Z1194,Z1194⟩,⟨Z1970,(zp false [17,53] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨bk49.2.2.1.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 3 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1354 u92 92) u94 94),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2088,(zp false [3,17,20] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2838,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z2838,Z2838⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [22,47] [16] 0 0 (by decide)) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u22 Z1533 22),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zu 62 1 [60,54,30] (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R Z1091 u81 81) u86 86),(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1807,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1807,Z1807⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z331,(zb 28 2 (by decide)),Z331,Z331⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z1990,(R (R (zp false [27,29] [40] 0 0 (by decide)) u92 92) u94 94),Z1990,Z1990⟩,⟨Z2748,(zp false [20,24,57] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z512,(m.conC 1 (by decide)),Z512,Z512⟩,⟨Z1385,(zp true [19,22,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2176,(zp false [3,20,30] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2871,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),Z2871,Z2871⟩⟩,⟨⟨Z883,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z883,Z883⟩,⟨Z1582,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1582,Z1582⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩⟩,⟨⟨⟨Z173,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112),Z173,Z173⟩,⟨(R u24 (R u22 Z1109 22) 24),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u112 112),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z1859,(zp false [5,9] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2646,(zp false [17,20,30] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z351,(zb 38 0 (by decide)),Z351,Z351⟩,⟨(R (R Z1301 u81 81) u93 93),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2032,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R Z2785 u86 86),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u12 Z579 12),(zp true [7,14] [32] 0 1 (by decide)),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1422,(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),Z1422,Z1422⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z968,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨Z1608,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z1608,Z1608⟩,⟨bk45.2.1.2.1.2.1,(zp false [5,53,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u24 Z996 24),(zp true [7,35,37] [] 0 0 (by decide)),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2505 49),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 11 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1164,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨bk109.1.1.2.2.1,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2672,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2672,Z2672⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 47 3 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1322,(zp true [14,22,26] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2064,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z2064,Z2064⟩,⟨Z2821,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1520,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1520,Z1520⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2984,(zp false [51,53,57] [] 0 0 (by decide)),Z2984,Z2984⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.sepC 62 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1025,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1773,(zp true [37,38,55] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(zb 23 2 (by decide)),Z300,Z300⟩,⟨(R Z1198 u88 88),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1976,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1976,Z1976⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u12 Z471 12),(zb 55 3 (by decide)),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2099 u112 112),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2843,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1538,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1538,Z1538⟩,⟨bk45.1.2.2.1.1,(zp false [5,20,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk43.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zl 62 1 [63,58,54,46,30] (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u24 (R u22 Z1097 22) 24),(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u112 112),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z335,(zb 33 1 (by decide)),Z335,Z335⟩,⟨(R u24 (R u22 Z1217 22) 24),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨Z1994,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z1994,Z1994⟩,⟨(R u22 Z2754 22),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 61 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1407 u92 92),(R (zp true [19,26,47] [] 0 0 (by decide)) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2197,(zp false [3,20,53] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z2878,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(zp true [55,61] [32] 0 1 (by decide)),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1586,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1586,Z1586⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩⟩,⟨⟨⟨Z180,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112),Z180,Z180⟩,⟨(R u22 Z1113 22),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1873,(zp false [5,20] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨Z2651,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u24 Z356 24),(zb 39 2 (by decide)),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2044,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2044,Z2044⟩,⟨Z2795,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z2795,Z2795⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u12 Z1427 12),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2942,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z972,(zp true [7,14,25] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1618,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),Z1618,Z1618⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zu 61 1 [60,63,53] (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u24 Z1000 24),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [35,37,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,33,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u22 Z261 22),(zb 13 5 (by decide)),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1186,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z1939,(zp false [17,20] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2676,(zp false [17,39,51] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 48 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1326,(zp true [14,22,62] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2072,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),Z2072,Z2072⟩,⟨Z2829,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2829,Z2829⟩⟩,⟨⟨Z776,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),Z776,Z776⟩,⟨Z1525,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1525,Z1525⟩,⟨(R u43 (R u12 Z2249 12) 43),(zp false [5,17,39] [] 0 0 (by decide)),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1038 u88 88),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1778,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z320,(zb 25 4 (by decide)),Z320,Z320⟩,⟨(R u24 (R u22 Z1204 22) 24),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨Z1982,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1982,Z1982⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z478,(m.conC 2 (by decide)),Z478,Z478⟩,⟨Z1365,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1365,Z1365⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,18,20] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u24 Z2850 24),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u16 Z793 16),(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1574,(zp true [26,31,38] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,bk107.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zu 63 1 [62,61,31] (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1101 22),(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1837,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk113.2.1.1.2.1,(zp false [9,39,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z342,(zb 34 4 (by decide)),Z342,Z342⟩,⟨Z1254,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),Z1254,Z1254⟩,⟨Z2002,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2002,Z2002⟩,⟨Z2771,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2771,Z2771⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 62 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1411 u92 92),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2203,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,⟨(R Z2889 u88 88),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1590,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z1590,Z1590⟩,⟨Z2329,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2329,Z2329⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩⟩,⟨⟨⟨(R Z191 u76 76),(m.conC 5 (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1148,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1879,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨Z2660,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u24 Z363 24),(zb 41 4 (by decide)),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1310,(R (R (zp true [13,47,55] [] 0 0 (by decide)) u78 78) u112 112),Z1310,Z1310⟩,⟨Z2049,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z2049,Z2049⟩,⟨Z2804,(zp false [20,51,53] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u12 Z1432 12),(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2957,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z2957,Z2957⟩⟩,⟨⟨(R Z983 u81 81),(zp true [7,14,59] [] 0 0 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1622 u93 93),(zp true [31,35,55] [] 0 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zu 61 1 [63,53,45] (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1004,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1004,Z1004⟩,⟨Z1754,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk113.1.2.1.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z277,(zb 18 0 (by decide)),Z277,Z277⟩,⟨Z1190,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),Z1190,Z1190⟩,⟨Z1962,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1962,Z1962⟩,⟨Z2680,(zp false [17,53,54] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 51 2 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1341,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1341,Z1341⟩,⟨Z2081,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2081,Z2081⟩,⟨Z2834,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z781 16),(zp true [14,31] [32] 0 1 (by decide)),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1529,(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),Z1529,Z1529⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 57 1 [49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zu 62 1 [63,60,30] (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1044 22),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1782,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk113.2.1.1.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z325,(zb 26 4 (by decide)),Z325,Z325⟩,⟨(R u24 Z1208 24),(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1986,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1986,Z1986⟩,⟨Z2734,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(m.conC 8 (by decide)),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1381,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2861 u64 64),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z797 16),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1578,(zp true [26,31,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,bk107.2.2.1.2.2.2⟩⟩,⟨⟨⟨(R u12 Z159 12),(zu 63 1 [61,59,55] (by decide)),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u22 Z1105 22),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1850,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1850,Z1850⟩,⟨Z2626,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z347,(zb 35 4 (by decide)),Z347,Z347⟩,⟨Z1278,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z2018,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2018,Z2018⟩,⟨Z2781,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z568 12),(zb 62 3 (by decide)),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1417,(zp true [19,35,55] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk49.2.2.2.1.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z958,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1604,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z1604,Z1604⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zu 59 1 [57,63,51] (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 3 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u24 Z1152 24),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1885,(zp false [5,57] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2664,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u24 Z369 24),(zb 42 3 (by decide)),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1314,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z2053,(zp false [39,54] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨Z2811,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z2811,Z2811⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [13,31] [16] 0 0 (by decide)) u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1472,(zp true [22,31,41] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk107.2.1.1.2.1.1,(zp false [5,9,18] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2965,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z988 u81 81),(zp true [7,19,37] [] 0 0 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u24 (R u16 Z1633 16) 24),(zp true [31,37,55] [] 0 0 (by decide)),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,bk109.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 61 0 [57,53,29] (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z993,(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),Z993,Z993⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [31,38,61] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 6 4 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u24 Z1158 24),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1890,(zp false [6,54] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2669,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2669,Z2669⟩⟩,⟨⟨Z383,(zb 47 0 (by decide)),Z383,Z383⟩,⟨Z1319,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1319,Z1319⟩,⟨Z2061,(zp false [3,5,9] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2818,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z750,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z750,Z750⟩,⟨Z1489,(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),Z1489,Z1489⟩,⟨(R u107 Z2241 107),(zp false [5,9,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2978,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2978,Z2978⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1009,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z1770,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,18,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(zb 20 1 (by decide)),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,28,55] [] 0 0 (by decide)) u78 78) u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1972,(zp false [17,57] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨Z2705,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2705,Z2705⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 54 5 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1355 u92 92) u94 94),(zp true [14,31,35] [] 0 0 (by decide)),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2091,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2091,Z2091⟩,⟨Z2839,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [22,47] [32] 0 0 (by decide)) u112 112),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u22 Z1534 22),(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zl 62 1 [63,60,58,54,46] (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z332,(zb 28 5 (by decide)),Z332,Z332⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z1991,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z1991,Z1991⟩,⟨(R u22 Z2749 22),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(zb 61 0 (by decide)),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1397,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1397,Z1397⟩,⟨Z2177,(zp false [3,20,33] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2872,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u22 Z894 22),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1583,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1583,Z1583⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(m.sepC 59 (by decide))⟩⟩,⟨⟨⟨Z174,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112),Z174,Z174⟩,⟨(R u24 (R u22 Z1110 22) 24),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1862,(zp false [5,9] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2647,(zp false [17,20,39] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z352,(zb 38 3 (by decide)),Z352,Z352⟩,⟨(R (R Z1302 u81 81) u93 93),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2035,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),Z2035,Z2035⟩,⟨(R Z2786 u86 86),(zp false [20,33,39] [] 0 0 (by decide)),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(zp true [7,19] [32] 0 1 (by decide)),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u12 Z1423 12),(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z969,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨Z1615,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),Z1615,Z1615⟩,⟨bk45.2.1.2.1.1,(zp false [5,53,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z997,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z997,Z997⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 13 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1165,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨bk109.1.1.2.1.2,(zp false [9,53] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2673,(zp false [17,33,39] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R Z401 u80 80),(zb 47 4 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1323,Z1323⟩,⟨Z2066,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2066,Z2066⟩,⟨Z2822,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2822,Z2822⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u22 Z1521 22),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2985,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z2985,Z2985⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1031,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1774,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk113.1.2.2.1.1,(zp false [9,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z308,(zb 23 5 (by decide)),Z308,Z308⟩,⟨(R Z1199 u88 88),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1979,(zp false [18,53] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.1.1.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u12 Z472 12),(m.conC 9 (by decide)),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1360,(zp true [14,31,55] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R Z2100 u112 112),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u24 Z2844 24),(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92) u94 94),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u22 Z1539 22),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,bk43.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zl 62 1 [60,58,54,46,30] (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u24 (R u22 Z1098 22) 24),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z336,(zb 33 2 (by decide)),Z336,Z336⟩,⟨(R u24 Z1219 24),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1995,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1995,Z1995⟩,⟨Z2762,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z2762,Z2762⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 61 3 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1408 u92 92),(zp true [19,26,59] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2200,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),Z2200,Z2200⟩,⟨Z2880,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1587,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1587,Z1587⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩⟩,⟨⟨⟨Z186,(zb 0 1 (by decide)),Z186,Z186⟩,⟨(R u22 Z1114 22),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1875,(zp false [5,20] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨Z2653,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2653,Z2653⟩⟩,⟨⟨(R u16 Z358 16),(zb 41 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1307,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2046,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2046,Z2046⟩,⟨Z2796,(zp false [20,39,51] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,55] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1428,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1428,Z1428⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,51,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2946,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z979,(zp true [7,14,31] [] 0 0 (by decide)),Z979,Z979⟩,⟨(R Z1619 u93 93),(zp true [31,35,37] [] 0 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk109.2.1.2.1.2,(zp false [6,9,20] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zu 61 1 [60,57,53] (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u24 Z1001 24),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z262,(zb 14 0 (by decide)),Z262,Z262⟩,⟨Z1187,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z1943,(zp false [17,20] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2677,(zp false [17,39,53] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 48 5 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1327,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1327,Z1327⟩,⟨Z2076,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨Z2831,(zp false [24,30,54] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1526,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),Z1526,Z1526⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 57 1 [61,49,41] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zl 62 0 [60,58,54,46,30] (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1779,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z321,(zb 26 0 (by decide)),Z321,Z321⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u112 112),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z1983,(zp false [20,30] [46] 0 1 (by decide)),Z1983,Z1983⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z495,(zb 59 0 (by decide)),Z495,Z495⟩,⟨Z1366,(zp true [14,37,55] [] 0 0 (by decide)),Z1366,Z1366⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u24 Z2853 24),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1575,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,bk107.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zu 63 1 [62,59,55] (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1102 22),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1838,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),Z1838,Z1838⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,39,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z343,(zb 35 1 (by decide)),Z343,Z343⟩,⟨Z1255,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z2006,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2006,Z2006⟩,⟨Z2772,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2772,Z2772⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(m.conC 6 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1414,(zp true [19,31,55] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨Z2204,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2204,Z2204⟩,⟨(R Z2890 u88 88),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z936,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1591,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),Z1591,Z1591⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 59 1 [58,57,63] (by decide))⟩⟩,⟨⟨⟨Z194,(m.conC 10 (by decide)),Z194,Z194⟩,⟨(R u24 Z1149 24),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1880,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1880,Z1880⟩,⟨Z2661,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u16 Z364 16),(zb 41 5 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1311,(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),Z1311,Z1311⟩,⟨Z2050,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),Z2050,Z2050⟩,⟨Z2807,(zp false [20,51,57] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u12 Z1433 12),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2958,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z2958,Z2958⟩⟩,⟨⟨(R Z984 u81 81),(zp true [7,14,61] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1624 u93 93),(zp true [31,35,61] [] 0 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zu 61 1 [57,53,45] (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1005,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1005,Z1005⟩,⟨Z1755,(zp true [35,38,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z286,(zb 18 1 (by decide)),Z286,Z286⟩,⟨Z1191,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),Z1191,Z1191⟩,⟨Z1964,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1964,Z1964⟩,⟨Z2681,(zp false [17,53,57] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 51 4 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1342,(zp true [14,26,62] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨Z2082,(zp false [3,9,53] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2835,(zp false [24,53,57] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u22 Z1530 22),(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zu 62 1 [63,58,54] (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1068,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨Z1784,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1784,Z1784⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z328,(zb 26 5 (by decide)),Z328,Z328⟩,⟨(R u24 Z1210 24),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1987,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z1987,Z1987⟩,⟨Z2737,(zp false [18,51,53] [] 0 0 (by decide)),Z2737,Z2737⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(zb 59 3 (by decide)),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1382,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1382,Z1382⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,18,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2867,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1579,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1579,Z1579⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,bk107.2.2.2.2.2.2⟩⟩,⟨⟨⟨Z160,(zu 63 1 [61,59,31] (by decide)),Z160,Z160⟩,⟨(R u24 (R u22 Z1106 22) 24),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1853,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1853,Z1853⟩,⟨Z2628,(zp false [17,18,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z348,(zb 37 0 (by decide)),Z348,Z348⟩,⟨Z1283,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨Z2020,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2020,Z2020⟩,⟨(R Z2782 u86 86),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u12 Z573 12),(zb 62 4 (by decide)),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1419 12),(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk49.2.2.2.2.1,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨Z959,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1605,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),Z1605,Z1605⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 59 1 [57,63,43] (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(zb 3 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u24 Z1153 24),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1886,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),Z1886,Z1886⟩,⟨Z2665,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(zb 42 4 (by decide)),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1315,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z1315,Z1315⟩,⟨Z2054,(zp false [51,54] [40] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2812,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2812,Z2812⟩⟩,⟨⟨Z688,(R (zp true [13,31] [32] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1477,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2971,(zp false [39,51,53] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z989,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),Z989,Z989⟩,⟨(R u24 (R u16 Z1639 16) 24),(zp true [31,37,61] [] 0 0 (by decide)),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,20,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,bk109.2.2.2.2.2.2⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
