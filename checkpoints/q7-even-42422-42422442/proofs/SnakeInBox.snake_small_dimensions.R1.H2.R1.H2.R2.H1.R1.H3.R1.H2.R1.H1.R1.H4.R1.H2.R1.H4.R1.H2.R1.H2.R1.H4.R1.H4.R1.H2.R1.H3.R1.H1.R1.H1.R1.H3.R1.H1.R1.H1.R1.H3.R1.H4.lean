import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s38387 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 1044912086343680012) (lf 90117)) (node (lf 8412526037914533249156) (lf 107214598144054) (lf 129757942218856) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 9150359766565317345310) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876131) (lf 8265069192104676802624) (lf 1876131) (lf 1876131))) (node (node (lf 756688309476966532) (lf 3227973) (lf 6567833605142233874452) (lf 756688309476966532)) (node (lf 59926403964965) (lf 954846689523630104) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 7084369471799921393704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 1004396184921784334) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 3375481) (lf 6494001601647080685604) (lf 1204243)) (node (lf 62126769446953) (lf 864774696439644184) (lf 62126769446953) (lf 62126769446953)) (node (lf 131956429430984) (lf 8855337969871575646252) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946225) (lf 1071979320820219984) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 972861642219094152) (lf 810737553727979550) (lf 11408965674) (lf 972861642219094152)) (node (lf 105015642742935) (lf 900819985864507420) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 864791189114060854) (lf 1007709) (lf 1007709)) (node (lf 16712130791) (lf 639588116658765836) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 3490073) (lf 134149814779916) (lf 1597587)) (node (lf 22542605918217) (lf 15033720928) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 7600878300367170224158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 8855392028460266979400) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3408207) (lf 747687708834709540) (lf 13624500363)) (node (lf 95119232770189) (lf 9150296712871999160344) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 9150449844055423057960) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 129757338665068) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3539327) (lf 8781442902787499622436) (lf 46732801187861)) (node (lf 11289920812058490978322) (lf 9371900836136794882072) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9002984002601856041108) (lf 9150593961442522431532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 720654014831771656) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613777399822) (lf 1116982328389730334) (lf 7674701315354766327856) (lf 10551960982613777399822)) (node (lf 66524279136297) (lf 105558217064476) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826971) (lf 9150593966940080570422) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 765699906978791436) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 792711603501269006) (lf 11074117765)) (node (lf 57727649128457) (lf 954870336271843392) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490512007) (lf 7600923336363444011038) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 9150593983432754987092) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080497675) (lf 3318163) (lf 882798996190953514) (lf 2080497675)) (node (lf 3288653839) (lf 7822194189957278826520) (lf 3288653839) (lf 3288653839)) (node (lf 8191291231262545068174) (lf 9372026945722454507560) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 1044957720237375526) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080579607) (lf 1080947480969371672) (lf 129753378816036) (lf 2080579607)) (node (lf 64324987412501) (lf 1080950779503951900) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 123157382692916) (lf 1777815) (lf 1777815)) (node (lf 16577880243) (lf 90169080578056) (lf 16577880243) (lf 16577880243))) (node (node (lf 123708011454623) (lf 11543085091) (lf 11945836594) (lf 123708011454623)) (node (lf 4362510365) (lf 954876376337989660) (lf 4362510365) (lf 4362510365)) (node (lf 1843421) (lf 13825065036) (lf 1843421) (lf 1843421)) (node (lf 17114816755) (lf 90169349013516) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13356032135) (lf 3178809) (lf 114358739402766) (lf 13356032135)) (node (lf 1044931881915957384) (lf 1008919572671742019) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 110514274869385) (lf 8855392005370522796062) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 1071979315988381704) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739465) (lf 3244397) (lf 114359947362360) (lf 1006739465)) (node (lf 11142328850567661928462) (lf 7084369463003828371480) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 5436448841) (lf 7822239236948668891180) (lf 5436448841) (lf 5436448841)) (node (lf 8523735119) (lf 1044957720908464176) (lf 8523735119) (lf 8523735119))) (node (node (lf 31337759301641) (lf 109962102112284) (lf 11140530214) (lf 31337759301641)) (node (lf 134152566751396) (lf 94563100622876) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120967257) (lf 8855364995867386429492) (lf 8120967257) (lf 8120967257)) (node (lf 16712114357) (lf 8560145008904202862600) (lf 16712114357) (lf 16712114357))) (node (node (lf 1351717) (lf 13087703092) (lf 16375513144) (lf 1351717)) (node (lf 8523341855) (lf 7600815249972386922526) (lf 8523341855) (lf 8523341855)) (node (lf 123709890896033) (lf 136354475212896) (lf 123709890896033) (lf 123709890896033)) (node (lf 140204578824383) (lf 792710503989641228) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 8707718963693170966540) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1116999922186387510) (lf 134156391448686) (lf 88859811120682653817520134)) (node (lf 106115624206496) (lf 7084360459103108497438) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892515) (lf 8855392024062220468288) (lf 1892515) (lf 1892515))) (node (node (lf 900812294652502150) (lf 3375433) (lf 96766955749396) (lf 900812294652502150)) (node (lf 3288703013) (lf 6198817661073102192664) (lf 3288703013) (lf 3288703013)) (node (lf 7181279307) (lf 9150404808059149271080) (lf 7181279307) (lf 7181279307)) (node (lf 132506789159081) (lf 1044957718626762766) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10134659219) (lf 3473785) (lf 8560036937906308562980) (lf 10134659219)) (node (lf 132503030833321) (lf 9150449835259330035736) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990867) (lf 1008900880974053420) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 15571083368) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080612379) (lf 10940039198) (lf 114360618450986) (lf 2080612379)) (node (lf 1107989974220161174) (lf 1080963973643681820) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 679963) (lf 9150449851752004452406) (lf 679963) (lf 679963)) (node (lf 17114783975) (lf 78074720927756) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 855771899660582926) (lf 2483101701)) (node (lf 57727649128487) (lf 16107044931) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026937276696404162) (lf 9371765731446508404766) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906709733) (lf 1008919572671742028) (lf 15906709733) (lf 15906709733))) (node (node (lf 1946263557) (lf 3539279) (lf 90170691354660) (lf 1946263557)) (node (lf 130304007577765) (lf 7084306412609045069848) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 954855485617045544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 1004393987374891044) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283283) (lf 878288798956634136) (lf 8707664933691781955620) (lf 117110136283283)) (node (lf 1089971177462849698) (lf 9150666008041444212760) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 729111) (lf 7084369478396991160372) (lf 729111) (lf 729111)) (node (lf 1085498367919587536) (lf 78074452492296) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88521357615247) (lf 878301994170105896) (lf 8707746005082144538672) (lf 88521357615247)) (node (lf 66524816023605) (lf 1080969471201902620) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056395) (lf 12885524544) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933528) (lf 1044923083876270092) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 7010564466812788293646) (lf 13221798021)) (node (lf 128104447402149) (lf 1008913531800387648) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 9371810767442782191646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 9372026976508780085344) (lf 15638257863) (lf 15638257863))) (node (node (lf 253967) (lf 3473761) (lf 11409817642) (lf 253967)) (node (lf 7449485327) (lf 9371720692151699734552) (lf 7449485327) (lf 7449485327)) (node (lf 1712209) (lf 7379508371979579588652) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 122606955462698) (lf 16175177901) (lf 16175177901))) (node (node (lf 3691241495) (lf 94568939094044) (lf 7231889380094826070054) (lf 3691241495)) (node (lf 31339638464533) (lf 819747494782369820) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023647) (lf 7379562419573154644020) (lf 2023647) (lf 2023647)) (node (lf 66528306159701) (lf 91268592222216) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1008911880453079192) (lf 900814488306286627) (lf 104465550524466) (lf 1008911880453079192)) (node (lf 173727132581932) (lf 1117009263874179100) (lf 173727132581932) (lf 173727132581932)) (node (lf 1040479) (lf 16643981388) (lf 1040479) (lf 1040479)) (node (lf 137455329968348) (lf 7674593209172499939340) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 1677795333) (lf 3244349) (lf 801728704534691860) (lf 1677795333)) (node (lf 129204227498123) (lf 1117015865977405536) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035269) (lf 9150666011339979096094) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 1004393985764278284) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435940873) (lf 3285391) (lf 936853186835775550) (lf 5435940873)) (node (lf 401453) (lf 9150404799263056248856) (lf 401453) (lf 401453)) (node (lf 62128917192777) (lf 105564659515436) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 122609505796152) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560988180) (lf 116559171977244) (lf 8707908129171172032550) (lf 10330573028832560988180)) (node (lf 1499191) (lf 1116987273641295900) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 9371954894725486215220) (lf 8120901657) (lf 8120901657)) (node (lf 16443547861) (lf 107761266884616) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274378863047984037892) (lf 1008905283517022260) (lf 8560226103384309628990) (lf 88255274378863047984037892)) (node (lf 140200551833759) (lf 9150341752166807830558) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764448) (lf 139654620758136) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555359906676926) (lf 8560081960708442816524) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 107761535320076) (lf 1138823)) (node (lf 819747502366670982) (lf 13087801408) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 581699) (lf 7822230222052832739358) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 9371954901322555981888) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3490121) (lf 936830091722686484) (lf 9597722763)) (node (lf 59926672416781) (lf 86871619387416) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 11274911784) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 1004399483859370004) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7010528450110397169700) (lf 7748434236364146507923)) (node (lf 1080969475564863656) (lf 9150485864056349065240) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 64327135043605) (lf 7822347323339725979692) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 5239505895649074839560) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671579275) (lf 878307491057238046) (lf 801737494453698608) (lf 10671579275)) (node (lf 35737953558581) (lf 13422362652) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 1080963973643862070) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 6493992582353198022670) (lf 2483200005)) (node (lf 31339370061861) (lf 16643981379) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276495052932) (lf 113260301500446) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 1117015860944044108) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3473749) (lf 765703206855852070) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 9150341748868272947224) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644899552838074382) (lf 1144006672785178664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 1004407181514620964) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283269) (lf 878301993096364056) (lf 1098968476816965668) (lf 117110136283269)) (node (lf 1482805) (lf 774706000279355420) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 8855256909476329340980) (lf 974919) (lf 974919)) (node (lf 1085498367650955440) (lf 81372987424776) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 105014031999119) (lf 13087604776) (lf 8781713125362212110384) (lf 105014031999119)) (node (lf 35737953443865) (lf 927851479636181020) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 131954281152576) (lf 1810525) (lf 1810525)) (node (lf 136905708339416) (lf 10738565132) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 936826793187803150) (lf 9597689991)) (node (lf 97318121808009) (lf 954873085252239432) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 9371846796239801221150) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1004380791356112904) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3162467) (lf 936845490254381104) (lf 113810124955787)) (node (lf 4228210703) (lf 7379508360984463310872) (lf 4228210703) (lf 4228210703)) (node (lf 5436465229) (lf 8264952087519248678956) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574827) (lf 1071979318270083114) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282175639) (lf 100066497314844) (lf 96768163708966) (lf 12282175639)) (node (lf 7852171301) (lf 1008898681950502940) (lf 7852171301) (lf 7852171301)) (node (lf 2023575) (lf 8265006135112823734324) (lf 2023575) (lf 2023575)) (node (lf 13724904574675183108148) (lf 7010555456314998652936) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 303139) (lf 1008913530458210348) (lf 129754318340146) (lf 303139)) (node (lf 35738356211743) (lf 1117024657037197340) (lf 35738356211743) (lf 35738356211743)) (node (lf 2089183) (lf 131955220676686) (lf 2089183) (lf 2089183)) (node (lf 137455329968348) (lf 6494019602851450667020) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 10738630676) (lf 40134926082057)) (node (lf 1053936882281627786) (lf 756688302966538264) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 98967321215016) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 1004407179904008204) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436219405) (lf 3457393) (lf 1044949473497514064) (lf 5436219405)) (node (lf 7583703081) (lf 10201169944) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573321) (lf 116559775957036) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762366017742) (lf 130856849883192) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 88520954929301) (lf 136350381572124) (lf 7010555475006696325162) (lf 88520954929301)) (node (lf 34638307680295) (lf 864790088797028380) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 109963377180726) (lf 14564368537) (lf 14564368537)) (node (lf 2023543) (lf 8781695088973470040072) (lf 2023543) (lf 2023543))) (node (node (lf 125905692598437) (lf 1116999922052169780) (lf 8707800059272789360708) (lf 125905692598437)) (node (lf 139650863194270) (lf 94568603549726) (lf 139650863194270) (lf 139650863194270)) (node (lf 942183) (lf 8855337980866691924032) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 96766418878476) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 127552744914956) (lf 1204363)) (node (lf 1035927981061849222) (lf 1597516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 100066161770526) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1008916274136842312) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403045515) (lf 3440973) (lf 107762072190996) (lf 10403045515)) (node (lf 7315234829) (lf 7600770210677578252312) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 131952670539816) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 122607358967856) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 3408255) (lf 792723698129174564) (lf 29139004497941)) (node (lf 1080969475564863656) (lf 1143997876692156440) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134704470204565) (lf 9371873825534146887724) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 630578718380752904) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164980977407000588) (lf 954870333990141982) (lf 1062946276330897456) (lf 10478164980977407000588)) (node (lf 35737953558569) (lf 15033171996) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 8855392018564662329398) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 8707529812508821061644) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 7010510423617259749390) (lf 10000343173)) (node (lf 57728185999397) (lf 900827140743299136) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528711) (lf 136350046027806) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 8855392031758801862734) (lf 16443547813) (lf 16443547813))) (node (node (lf 11543879818) (lf 3539287) (lf 1071947981517602854) (lf 11543879818)) (node (lf 3288686631) (lf 94568200896536) (lf 3288686631) (lf 3288686631)) (node (lf 131405666967695) (lf 9371900844932887904296) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 1004396186532397094) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954862087049461892) (lf 13087473688) (lf 8781505953182282924068) (lf 954862087049461892)) (node (lf 3557187621) (lf 864777994168942620) (lf 3557187621) (lf 3557187621)) (node (lf 1777875) (lf 109963242962996) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 10738532360) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140627843072142) (lf 1080971124227833896) (lf 134152230699056) (lf 8191210140627843072142)) (node (lf 94298575369917379513745432) (lf 116553870311452) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6241820749) (lf 123158724870216) (lf 6241820749) (lf 6241820749)) (node (lf 8523833451) (lf 7010501415318493364236) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10134610055) (lf 3326259) (lf 104463134605326) (lf 10134610055)) (node (lf 792726454291169416) (lf 123158389325900) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135164195684672269221896) (lf 8855364983772758523934) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 122604673761288) (lf 1908841) (lf 1908841))) (node (node (lf 113259295359110) (lf 3342691) (lf 97867272749106) (lf 113259295359110)) (node (lf 7449600039) (lf 8855247886883911794712) (lf 7449600039) (lf 7449600039)) (node (lf 6510223439) (lf 100067101294636) (lf 6510223439) (lf 6510223439)) (node (lf 8523751535) (lf 122607358115888) (lf 8523751535) (lf 8523751535))) (node (node (lf 12282224791) (lf 548892) (lf 8707664934791293583398) (lf 12282224791)) (node (lf 134702322573477) (lf 810742494416699420) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 9371846808334429126708) (lf 5973385289) (lf 5973385289)) (node (lf 16443662549) (lf 1044909887320424456) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351843) (lf 878301994975412276) (lf 13959299128) (lf 1351843)) (node (lf 69823350956063) (lf 6715371534432717832222) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 131955623329876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 7674611223571009454092) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 110512261111943) (lf 3506497) (lf 90169885884436) (lf 110512261111943)) (node (lf 3288703019) (lf 10200776728) (lf 3288703019) (lf 3288703019)) (node (lf 8560262142083443769540) (lf 7600869298665473605672) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 14966423564) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10035389090457404407816) (lf 3195253) (lf 15839002732) (lf 10035389090457404407816)) (node (lf 3288703017) (lf 131951596797976) (lf 3288703017) (lf 3288703017)) (node (lf 123159329751240) (lf 139649520484396) (lf 123159329751240) (lf 123159329751240)) (node (lf 1144046262788341966) (lf 1004417078864248894) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 119307817394313) (lf 774708756708950046) (lf 7674647268860702900266) (lf 119307817394313)) (node (lf 93696104703966975552176150) (lf 1116991671687872540) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885001) (lf 123157516910646) (lf 16711885001) (lf 16711885001)) (node (lf 8523800679) (lf 5460875833932270125068) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229502117) (lf 12214362166) (lf 8707908152260916215888) (lf 125906229502117)) (node (lf 4362592313) (lf 7600833264370896437278) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 1080969471202000960) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 9002812825677532119052) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 1062926485121597452) (lf 155653)) (node (lf 8412526040113556504708) (lf 954870335600754742) (lf 130857453863016) (lf 8412526040113556504708)) (node (lf 106115624206496) (lf 9371720695450234617886) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 8855365002464456196160) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3260741) (lf 792714902036152340) (lf 900803497552822404)) (node (lf 3020251149) (lf 1080947480969052184) (lf 3020251149) (lf 3020251149)) (node (lf 8560262142083443753096) (lf 819747496258879528) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1004399483456716814) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1543675923) (lf 3408249) (lf 6567788577942053109796) (lf 1543675923)) (node (lf 7583703081) (lf 7600923333064909127704) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 9150485875051465343020) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 14966980688) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972865490711134344) (lf 878300893987373086) (lf 8707718980185845383210) (lf 972865490711134344)) (node (lf 135802505322663) (lf 100060658843676) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 7600923349557583544374) (lf 761883) (lf 761883)) (node (lf 16712130743) (lf 7010402336126691033100) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 747685508603494414) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 7822239229252087496734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 9150539933640156676168) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 765702107344224292) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 9371657641756916432920) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 7822320299542938452008) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 130856850292846) (lf 15906726091) (lf 15906726091))) (node (node (lf 83417800140907063963435012) (lf 89620398440472) (lf 96768029491236) (lf 83417800140907063963435012)) (node (lf 100617462112403) (lf 8855446045267516456984) (lf 100617462112403) (lf 100617462112403)) (node (lf 9003002017000365523092) (lf 9372026947921477763116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 6051171642093026263048) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613777367054) (lf 1116999920575774750) (lf 8707718983484380266544) (lf 10551960982613777367054)) (node (lf 66524279136281) (lf 927847081589604380) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 9371954895824997842998) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 792721504743063564) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 7674638246268285353998) (lf 13221601413)) (node (lf 57728185999369) (lf 1008911876090232867) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 7822284265248361283614) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 9371954912317672259668) (lf 6912794663) (lf 6912794663))) (node (node (lf 122891) (lf 3375457) (lf 1062942981286101034) (lf 122891)) (node (lf 7449485351) (lf 8264916047727113371672) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092566125297806) (lf 9372062974519473537064) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726061) (lf 1071979318001647654) (lf 15906726061) (lf 15906726061))) (node (node (lf 1677910023) (lf 89620801110044) (lf 130852890460196) (lf 1677910023)) (node (lf 3825639461) (lf 1116979577059786780) (lf 3825639461) (lf 3825639461)) (node (lf 1728711) (lf 131953475846196) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 6494001586253917896712) (lf 16846315699) (lf 16846315699))) (node (node (lf 123708011454617) (lf 11544059948) (lf 7674701316454277955634) (lf 123708011454617)) (node (lf 4362444829) (lf 1008919572671741980) (lf 4362444829) (lf 4362444829)) (node (lf 1810645) (lf 14227767372) (lf 1810645) (lf 1810645)) (node (lf 17114816747) (lf 6272640659568023879692) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7305658333200028598407) (lf 3211577) (lf 130851414065166) (lf 7305658333200028598407)) (node (lf 1044931881915941000) (lf 1008922877850550356) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035271) (lf 9150539910550412492830) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 14966390792) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3288457229) (lf 3260781) (lf 129753110380600) (lf 3288457229)) (node (lf 1450033) (lf 819738700165857304) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 8264961094718503436332) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1071979318672736304) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759285257) (lf 109964249595932) (lf 104464745218086) (lf 31337759285257)) (node (lf 134152566751380) (lf 927836086473162780) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510288921) (lf 8265096207105371308084) (lf 6510288921) (lf 6510288921)) (node (lf 136905641205973) (lf 104462731952136) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29140078370853) (lf 864790088998453300) (lf 7674728344649111994430) (lf 29140078370853)) (node (lf 106115691372703) (lf 7822176178857304195102) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709622460577) (lf 139653010145376) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204310388927) (lf 7010555458514021908492) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 104463000387596) (lf 1204357)) (node (lf 100616656707719) (lf 12885426211) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624206496) (lf 7379508364282998194206) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990891) (lf 9150539929242110165056) (lf 1990891) (lf 1990891))) (node (node (lf 900812294652502148) (lf 3408201) (lf 801722101290909716) (lf 900812294652502148)) (node (lf 26941055082509) (lf 6346391613663047041048) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 9371765736944066543656) (lf 5167996939) (lf 5167996939)) (node (lf 136904835670185) (lf 1071979316391034894) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403094675) (lf 3506553) (lf 91270471270436) (lf 10403094675)) (node (lf 132504104607917) (lf 9371810764144247308312) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728659) (lf 1080958476085723180) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992464) (lf 1071986468652433516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1946378259) (lf 10603749406) (lf 127554758180906) (lf 1946378259)) (node (lf 1107986125593821334) (lf 1116992771199516700) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007691) (lf 9371810780636921724982) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 720657313635139596) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630585349) (lf 3473693) (lf 936836692953399310) (lf 4630585349)) (node (lf 31338833174537) (lf 16107724912) (lf 31338833174537) (lf 31338833174537)) (node (lf 954873085387358340) (lf 105563719991326) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443580645) (lf 1080977167783411788) (lf 16443580645) (lf 16443580645))) (node (node (lf 3020136461) (lf 3375445) (lf 1062939682751217700) (lf 3020136461)) (node (lf 130303739076749) (lf 7822176175558769311768) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 1008898681950797864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 1004396186398179364) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 774708756306296856) (lf 9002812838871671652388) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 9372026936926361485336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680007) (lf 819754093328646196) (lf 680007) (lf 680007)) (node (lf 1085498367919587504) (lf 720657313366704136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 105014166282395) (lf 11274616867) (lf 107763951239216) (lf 105014166282395)) (node (lf 31339638497305) (lf 1116998268757737500) (lf 31339638497305) (lf 31339638497305)) (node (lf 1663131) (lf 113262583201856) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 1062937482385784844) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 7231862348606289805445) (lf 3162411) (lf 8781451897892126474254) (lf 7231862348606289805445)) (node (lf 97318121824393) (lf 1080971125838446656) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 7822320294045380313118) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9372063005305799114848) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301854223) (lf 3490145) (lf 801737501433020464) (lf 5301854223)) (node (lf 4228210727) (lf 6715425574329711493144) (lf 4228210727) (lf 4228210727)) (node (lf 44535523156041) (lf 810742496027377708) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676909) (lf 1004407181917274154) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893331) (lf 107213926793244) (lf 8560054953404329705510) (lf 10268893331)) (node (lf 64325255864357) (lf 11274616860) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826967) (lf 864790089602433076) (lf 1826967) (lf 1826967)) (node (lf 66528306045013) (lf 6494019600652427411464) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 123158188531870) (lf 94568939356204) (lf 8707800049377184710706) (lf 123158188531870)) (node (lf 1423172670111186972) (lf 1080987063388209180) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 778271) (lf 17046683724) (lf 778271) (lf 778271)) (node (lf 16779215084) (lf 8560036924712169029644) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 2751668233) (lf 3277117) (lf 87970862792724) (lf 2751668233)) (node (lf 94569476931722) (lf 1117024662070427760) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912455598217) (lf 9372026940224896368670) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 1004399483322499084) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436219407) (lf 3375473) (lf 12751994942) (lf 5436219407)) (node (lf 7583703085) (lf 9371765728147973521432) (lf 7583703085) (lf 7583703085)) (node (lf 6510223433) (lf 109962706092076) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735759) (lf 127557509644344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252196339615170568) (lf 116561319460892) (lf 127554489745446) (lf 84628054252196339615170568)) (node (lf 34638441930803) (lf 1144008871808172060) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272277) (lf 9372026952319524274228) (lf 15101272277) (lf 15101272277)) (node (lf 16443547829) (lf 8707800026287440527368) (lf 16443547829) (lf 16443547829))) (node (node (lf 88255274414894044026257412) (lf 1008905279020490804) (lf 114361960628286) (lf 88255274414894044026257412)) (node (lf 105565935550622) (lf 9371702681051725103134) (lf 105565935550622) (lf 105565935550622)) (node (lf 1013431976714698912) (lf 900825483691229248) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148553160883421374) (lf 8707655913298387664908) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 8560226075896518934540) (lf 1204359)) (node (lf 1035927981128999074) (lf 13423370312) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 8264952079822667284510) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 9150666030031676768320) (lf 1597603) (lf 1597603))) (node (node (lf 10403029131) (lf 3539273) (lf 1098959680723943444) (lf 10403029131)) (node (lf 3020201997) (lf 7084261376612771282968) (lf 3020201997) (lf 3020201997)) (node (lf 1053955576127045770) (lf 113260972589096) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150634525732254580904) (lf 116008409301012) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3416479) (lf 7674611236765148987428) (lf 1220629)) (node (lf 131953275011240) (lf 9371846792941266337816) (lf 131953275011240) (lf 131953275011240)) (node (lf 102762974726248130400632900) (lf 8265069181109560524844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312604388730732592) (lf 720652915320127496) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 86871821664394) (lf 900827138461597726) (lf 855780690384846896) (lf 86871821664394)) (node (lf 31339772813353) (lf 622620) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 1116992771199696950) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 666609714423037964) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 7010501416418004992014) (lf 4630683653)) (node (lf 26940786647049) (lf 16644595832) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 116558836432926) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1144037459110920268) (lf 15906676933) (lf 15906676933))) (node (node (lf 94567463469188) (lf 3539285) (lf 792724804620124198) (lf 94567463469188)) (node (lf 1062946280693907596) (lf 9371702677753190219800) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131405666967755) (lf 8265096200508301541416) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 1044957720103157796) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 10200834072) (lf 11006312484) (lf 810731505810817156)) (node (lf 3825639475) (lf 810734797835190300) (lf 3825639475) (lf 3825639475)) (node (lf 581655) (lf 9150404814656219037748) (lf 581655) (lf 581655)) (node (lf 1085497268139327664) (lf 792721504474628104) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8191075032088930599054) (lf 878307491728326696) (lf 9003074054247129382960) (lf 8191075032088930599054)) (node (lf 66524816023593) (lf 954873077803057180) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321749) (lf 136352327729216) (lf 6510321749) (lf 6510321749)) (node (lf 136905574121688) (lf 6272631652368769122316) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 10134560903) (lf 3227955) (lf 1071934784022183950) (lf 10134560903)) (node (lf 128104984289445) (lf 1008916274136809539) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 1080950779504328734) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1004392885984198664) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124955783) (lf 3195235) (lf 1062946279820984368) (lf 113810124955783)) (node (lf 7449600043) (lf 810731500911099928) (lf 7449600043) (lf 7449600043)) (node (lf 53331750412361) (lf 8855247897879028072492) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574823) (lf 14161362986) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546515) (lf 107214597963804) (lf 801731996895559718) (lf 10671546515)) (node (lf 7852171285) (lf 1080956277062172700) (lf 7852171285) (lf 7852171285)) (node (lf 9076798002143725928598) (lf 8855301945472603127860) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724918087123332661300) (lf 8560081958509419560968) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 319523) (lf 1144008874291871788) (lf 134152364916786) (lf 319523)) (node (lf 69823350956087) (lf 1144046255204073500) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826975) (lf 136353267253326) (lf 1826975) (lf 1826975)) (node (lf 16376496348) (lf 6567806579146423091212) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 6567779561946705330196) (lf 79791760605869319544422404)) (node (lf 128654337392778) (lf 774702701744455704) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107668971721) (lf 7084360464600666636328) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 1044957718492545036) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219401) (lf 3482023) (lf 1098992669026058320) (lf 5436219401)) (node (lf 532529) (lf 113259898847256) (lf 532529) (lf 532529)) (node (lf 132505178595529) (lf 123156845821996) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374758) (lf 1728568) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 88520954929289) (lf 136352529055772) (lf 8707655929791062081578) (lf 88520954929289)) (node (lf 93694038668630720082395158) (lf 900818886352863260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272265) (lf 12214435894) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 127552476479496) (lf 8523817079) (lf 8523817079))) (node (node (lf 99517145063557) (lf 1144013272338382900) (lf 114362363281476) (lf 99517145063557)) (node (lf 1144019871287656606) (lf 7084324430306089467934) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942187) (lf 9150485886046581620800) (lf 942187) (lf 942187)) (node (lf 3227907) (lf 7674647252368028483596) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 9003074034455920082956) (lf 1335435)) (node (lf 1384489) (lf 13826023502) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 7084369466302363254814) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1080973869248512072) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3457357) (lf 114359142055956) (lf 11476787339)) (node (lf 97318390292645) (lf 7822131139562495524888) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 136350717116456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 116011228725310) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 3441023) (lf 7010555471708161441828) (lf 46731190542357)) (node (lf 1466419) (lf 8265096191712208519192) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 8265096202707324796972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 7674476113383164837896) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 1008895937332641822) (lf 1071953475719856176) (lf 1302559)) (node (lf 35737953558553) (lf 16107044892) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 9150539923744552026166) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164280) (lf 81373255860236) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 8781397854696597929998) (lf 11074084997)) (node (lf 57727112224777) (lf 105564055633984) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217785703672605851654) (lf 139648580960286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 9150539936938691559502) (lf 15369543845) (lf 15369543845))) (node (node (lf 94567463469188) (lf 3359067) (lf 11141382182) (lf 94567463469188)) (node (lf 4228259883) (lf 7379472332187444281368) (lf 4228259883) (lf 4228259883)) (node (lf 113813078204559) (lf 8855446054063609479208) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148749317144620) (lf 1004399485067329574) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 954862087250813060) (lf 864780748853870616) (lf 104464611000356) (lf 954862087250813060)) (node (lf 3557187605) (lf 86866519113756) (lf 3557187605) (lf 3557187605)) (node (lf 1827033) (lf 12080218164) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 6125057697579801018376) (lf 16846332147) (lf 16846332147))) (node (node (lf 8191210140077751713934) (lf 1116999921246863400) (lf 855781789896474674) (lf 8191210140077751713934)) (node (lf 94300641436780481776877592) (lf 123151745384476) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 6241820701) (lf 131954818023496) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 7674584201973245181964) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 7674728318260832927758) (lf 11208351879)) (node (lf 1044931881915957412) (lf 131954482479180) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485877768) (lf 9150512888952648220702) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 1004417075240370184) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113260302033034) (lf 3211625) (lf 1098976176351641650) (lf 113260302033034)) (node (lf 7449403407) (lf 9150395792063801491480) (lf 7449403407) (lf 7449403407)) (node (lf 7583965263) (lf 7379517379178834346028) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 950363986791481392) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159239) (lf 1597468) (lf 97867675353126) (lf 12282159239)) (node (lf 134702322573461) (lf 819749693805658140) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 1008905279020564532) (lf 8120901717) (lf 8120901717)) (node (lf 16443662517) (lf 1098953083654176776) (lf 16443662517) (lf 16443662517))) (node (node (lf 1368227) (lf 12080021539) (lf 15570108472) (lf 1368227)) (node (lf 4228309023) (lf 92369580261406) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 136353669906516) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 8560054939110678544396) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 92919001325701) (lf 3522881) (lf 8560036929110215540756) (lf 92919001325701)) (node (lf 26941055131661) (lf 864774695634042904) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 8264952085320225423400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 122606285078542) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1225023082331226124) (lf 3277173) (lf 15973220462) (lf 1225023082331226124)) (node (lf 4362477613) (lf 136349643374616) (lf 4362477613) (lf 4362477613)) (node (lf 131955422773448) (lf 900814488574951468) (lf 131955422773448) (lf 131955422773448)) (node (lf 1144045712696983758) (lf 14161526846) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 720660063086346376) (lf 774706001822973982) (lf 8560090984400371990570) (lf 720660063086346376)) (node (lf 93696104730989123407757334) (lf 1144013269854748700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564270233) (lf 131953610063926) (lf 14564270233) (lf 14564270233)) (node (lf 8523800631) (lf 720654015100207116) (lf 8523800631) (lf 8523800631))) (node (node (lf 6641602578041397330052) (lf 13087719478) (lf 127557308317776) (lf 6641602578041397330052)) (node (lf 4362592305) (lf 7822194193255813709854) (lf 4362592305) (lf 4362592305)) (node (lf 1925349) (lf 1116998268757835840) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 97865930522636) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 1098955282677432332) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008913531129298998) (lf 130857722298476) (lf 1368103)) (node (lf 12953567408) (lf 6715425577628246376478) (lf 12953567408) (lf 12953567408)) (node (lf 1990887) (lf 9371873836529263165504) (lf 1990887) (lf 1990887))) (node (node (lf 900812293645844612) (lf 3342661) (lf 8707655917696434176020) (lf 900812293645844612)) (node (lf 7315234859) (lf 1116976278524887064) (lf 7315234859) (lf 7315234859)) (node (lf 1663051) (lf 7822239234749645635624) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 122605076414478) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3422724115) (lf 3424633) (lf 747687701855387684) (lf 3422724115)) (node (lf 7583834161) (lf 7822284261949826400280) (lf 7583834161) (lf 7583834161)) (node (lf 1745107) (lf 9371846803936382615596) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 1062977070374420584) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972865490711117960) (lf 878301993499017246) (lf 104465013653546) (lf 972865490711117960)) (node (lf 855784546461073558) (lf 927841584031383580) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 7822284278442500816950) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 7674485122781442850828) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 3375389) (lf 792721504877281294) (lf 1089541)) (node (lf 31339370061863) (lf 16107044899) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377215173) (lf 8264961087021922041886) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 8855446071655795523656) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3457359) (lf 792723705108496420) (lf 1155085)) (node (lf 130303739125901) (lf 6715371531134182948888) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 8265042157312772997160) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1728672) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 107212584484888) (lf 801730897383931940) (lf 99516071190675)) (node (lf 133602945179827) (lf 9150593950447406153752) (lf 133602945179827) (lf 133602945179827)) (node (lf 729159) (lf 9372062976718496792620) (lf 729159) (lf 729159)) (node (lf 132507057660081) (lf 6493893499862860808200) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86441664369572064459407374) (lf 1144021518340046878) (lf 8781505959779352690736) (lf 86441664369572064459407374)) (node (lf 35737953542185) (lf 954868679756480540) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 9372062982216054931510) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 87970325921804) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 96766553096206) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 1008911880586788928) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893165191) (lf 8265006123018195828766) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 9372026969911710318676) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080497671) (lf 3408225) (lf 1071950180540858410) (lf 2080497671)) (node (lf 4228259855) (lf 8855211858086892765208) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092566125265038) (lf 6715425585324827770924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 14966636582) (lf 16175177957) (lf 16175177957))) (node (node (lf 3691192343) (lf 107212987154460) (lf 134151425392676) (lf 3691192343)) (node (lf 3825639445) (lf 1144001175226662940) (lf 3825639445) (lf 3825639445)) (node (lf 2023635) (lf 136351522422836) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 747672308692598792) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105563922088088) (lf 11543273516) (lf 8560145031993947045938) (lf 105563922088088)) (node (lf 3557138461) (lf 1144027563506122780) (lf 3557138461) (lf 3557138461)) (node (lf 794719) (lf 15033172044) (lf 794719) (lf 794719)) (node (lf 16846332141) (lf 6567788564747913576460) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 1122313) (lf 3178813) (lf 738678309751390228) (lf 1122313)) (node (lf 1400875) (lf 1144030866671910996) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 9371900839435329765406) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 1004380791624548364) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435940877) (lf 3309933) (lf 134151156957240) (lf 5435940877)) (node (lf 3288703017) (lf 7822239225953552613400) (lf 3288703017) (lf 3288703017)) (node (lf 6510223437) (lf 9150404810258172526636) (lf 6510223437) (lf 6510223437)) (node (lf 132507192090831) (lf 14161412144) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330428896601853558792) (lf 10939367452) (lf 8560172046994641551398) (lf 10330428896601853558792)) (node (lf 1098977826827436180) (lf 954857684640038940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901705) (lf 8855392017465150701620) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205941) (lf 7674728314962298044424) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88253503491431971867082756) (lf 878307492533633076) (lf 8560172060188781084734) (lf 88253503491431971867082756)) (node (lf 140200686117047) (lf 8264898036627138740254) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764496) (lf 136355548954736) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678942) (lf 7231916387398939181068) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 7674728317161321299980) (lf 1335429)) (node (lf 127005875314855) (lf 12886237248) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953452704) (lf 810734799445983262) (lf 12953452704) (lf 12953452704)) (node (lf 1925315) (lf 9371900858127027437632) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3424585) (lf 9002812830075578630164) (lf 1006739467)) (node (lf 3288702989) (lf 6641539518842936737816) (lf 3288702989) (lf 3288702989)) (node (lf 7181295691) (lf 105564391079976) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063176) (lf 14966439950) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 3539321) (lf 6494019616045590200356) (lf 12013707411)) (node (lf 132504104607913) (lf 7822320290746845429784) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 1116987273641558060) (lf 1744981) (lf 1744981)) (node (lf 111225344864161882050265136) (lf 15839518828) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1946378251) (lf 13087522846) (lf 129753781469226) (lf 1946378251)) (node (lf 1107989974220062870) (lf 1144014369366392860) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 614427) (lf 954863182198439990) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 6051198665889813790732) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3522845) (lf 1071944681774759950) (lf 2483134469)) (node (lf 57728185999399) (lf 16643981347) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026930679425286276) (lf 109961766567966) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 1117009263874179148) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167620109) (lf 3391829) (lf 1098968479770247204) (lf 5167620109)) (node (lf 792728653582860428) (lf 8264898033328603856920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644900102929465358) (lf 1080956277062467624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 1004399484933111844) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235077) (lf 878296495538143256) (lf 97867541135396) (lf 117108257235077)) (node (lf 1089970077883973778) (lf 9372062965723380514840) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 778311) (lf 7822239241346715402292) (lf 778311) (lf 778311)) (node (lf 8892402629997261095088) (lf 7231790284410349322248) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014166282391) (lf 11275624488) (lf 114361021104176) (lf 105014166282391)) (node (lf 66524279119913) (lf 1144019866924613660) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056347) (lf 116561118134336) (lf 2056347) (lf 2056347)) (node (lf 136905708437720) (lf 1071944681640542220) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 97866064740366) (lf 1006706695)) (node (lf 128104984289447) (lf 1116999922857476160) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 8855337962174994251806) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 9372063014101892137072) (lf 16577847527) (lf 16577847527))) (node (node (lf 647183) (lf 3514795) (lf 96767761121328) (lf 647183)) (node (lf 2886000655) (lf 98966247473176) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412365) (lf 7600869300864496861228) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152620) (lf 1044957720505810986) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671562903) (lf 98966985670684) (lf 792724797640802342) (lf 10671562903)) (node (lf 64325255864341) (lf 900812289282998300) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023623) (lf 7600923348458071916596) (lf 2023623) (lf 2023623)) (node (lf 66528305913909) (lf 93467615510536) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1008911880453079192) (lf 107213927055404) (lf 114361155321906) (lf 1008911880453079192)) (node (lf 1564735) (lf 1117015860944044060) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 116562057658446) (lf 1843423) (lf 1843423)) (node (lf 16779215068) (lf 8707610877302113878028) (lf 16779215068) (lf 16779215068)))) (node (node (node (lf 4899151881) (lf 3326269) (lf 882793497827508244) (lf 4899151881)) (node (lf 128654404575394) (lf 1144046259834699888) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107668906181) (lf 9372062969021915398174) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 122604942196748) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288440841) (lf 3408241) (lf 936856485370658884) (lf 3288440841)) (node (lf 4362477609) (lf 105563317338136) (lf 4362477609) (lf 4362477609)) (node (lf 7583965257) (lf 11543347244) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 127558314950712) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10330573028832560988168) (lf 123158389325852) (lf 129753513033766) (lf 10330573028832560988168)) (node (lf 31339772796967) (lf 819754091852234780) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 9372062981116543303732) (lf 14564368585) (lf 14564368585)) (node (lf 16443416757) (lf 114358336749576) (lf 16443416757) (lf 16443416757))) (node (node (lf 99517413531813) (lf 1080962877555081268) (lf 127556100358206) (lf 99517413531813)) (node (lf 139650863194294) (lf 6641602572536254922782) (lf 139650863194294) (lf 139650863194294)) (node (lf 1013431976446263456) (lf 7600959383852160712768) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9408965512754617893054) (lf 8781442889593360089100) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 8707800028486463782924) (lf 1335431)) (node (lf 1035920284480454790) (lf 622627) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 8855247890182446678046) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 9372062987713613070400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3375437) (lf 9932570644) (lf 11476770955)) (node (lf 7315234853) (lf 7379409281792660979736) (lf 7315234853) (lf 7315234853)) (node (lf 42336231399437) (lf 116559507521576) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 14161182740) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 15944596496403) (lf 3359103) (lf 8707628904894762926116) (lf 15944596496403)) (node (lf 131954281685164) (lf 927825091357147160) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762089264516544363790356) (lf 8855364991469339918380) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 6272523563778688778248) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946378261) (lf 107212987531294) (lf 936845484885475376) (lf 1946378261)) (node (lf 31339772813337) (lf 13825064988) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 7822347328837284118582) (lf 1810643) (lf 1810643)) (node (lf 66528440295481) (lf 7674512144379207122956) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 8707601871202370748430) (lf 4630814725)) (node (lf 57727649128485) (lf 17046986878) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 123155906297886) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 1144050653250650188) (lf 15906676901) (lf 15906676901))) (node (node (lf 9463480452) (lf 3359063) (lf 91270202982438) (lf 9463480452)) (node (lf 1062944631225090188) (lf 6641602569237720039448) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967751) (lf 8855392010868080934952) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722712141) (lf 1071979317867429924) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 954846693886673028) (lf 10939990040) (lf 8560145024297365651492) (lf 954846693886673028)) (node (lf 31339638579221) (lf 819741997224149020) (lf 31339638579221) (lf 31339638579221)) (node (lf 974871) (lf 9371765743541136310324) (lf 974871) (lf 974871)) (node (lf 1990771) (lf 87970057486344) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140627843104918) (lf 107213658619944) (lf 129754184122416) (lf 8191210140627843104918)) (node (lf 66524816023577) (lf 1117002666804314140) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321741) (lf 139650862661696) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 6493992581253686394892) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 9529917454) (lf 11208302727)) (node (lf 128104447385737) (lf 1144024269602144328) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 1116979577060163614) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1004396184519131144) (lf 15503777959) (lf 15503777959))) (node (node (lf 86871016292486) (lf 3260771) (lf 1071953479075741744) (lf 86871016292486)) (node (lf 7449436175) (lf 7600869289869380583448) (lf 7449436175) (lf 7449436175)) (node (lf 5436465225) (lf 9150395803058917769260) (lf 5436465225) (lf 5436465225)) (node (lf 7584211047) (lf 14966669354) (lf 7584211047) (lf 7584211047))) (node (node (lf 12282159251) (lf 286748) (lf 7674647266661679644710) (lf 12282159251)) (node (lf 64324987297813) (lf 1116985074618007580) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 9150449850652492824628) (lf 1777753) (lf 1777753)) (node (lf 16712114419) (lf 96766150443016) (lf 16712114419) (lf 16712114419))) (node (node (lf 352291) (lf 1144021519279570988) (lf 12751192120) (lf 352291)) (node (lf 4362592287) (lf 1144050653250650140) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 139651802185806) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 765688906225369100) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325703) (lf 3440961) (lf 738671706507608084) (lf 92919001325703)) (node (lf 1417261) (lf 810731499300290584) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 7379508369780556333096) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 1071979316256817164) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1225005487863463944) (lf 3506545) (lf 13959954512) (lf 1225005487863463944)) (node (lf 7583834161) (lf 116558433779736) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353743) (lf 131952938975276) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080995317913796814) (lf 1826872) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520954912905) (lf 139651063988252) (lf 96768432144426) (lf 88520954912905)) (node (lf 93696104730989123407855654) (lf 98961147199516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950553) (lf 113261912113206) (lf 16711950553) (lf 16711950553)) (node (lf 8121147447) (lf 129751499767816) (lf 8121147447) (lf 8121147447))) (node (node (lf 125906229469349) (lf 12214255651) (lf 129755526299716) (lf 125906229469349)) (node (lf 139650796011678) (lf 7379472335485979164702) (lf 139650796011678) (lf 139650796011678)) (node (lf 942115) (lf 927847081589702720) (lf 942115) (lf 942115)) (node (lf 3260675) (lf 8560090967907697573900) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597579) (lf 3424537) (lf 129751768203276) (lf 1597579)) (node (lf 26940786663461) (lf 14228414548) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042086981) (lf 7379517371482252951582) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 1144024264971223112) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3490125) (lf 129752305074196) (lf 13624270987)) (node (lf 97318390292621) (lf 8264852997332330070040) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 139649252048936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 116012436684880) (lf 7449960523) (lf 7449960523))) (node (node (lf 46732801155093) (lf 3473791) (lf 8560081973902582349860) (lf 46732801155093)) (node (lf 11289650596080848748562) (lf 8855392002071987912728) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 8117540287063797563540) (lf 8855392013067104190508) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 8559919828922833928200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960965571011592206) (lf 1008913529518686238) (lf 1098975073886732336) (lf 10551960965571011592206)) (node (lf 66524816023607) (lf 16643981340) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827019) (lf 9371900852629469298742) (lf 1827019) (lf 1827019)) (node (lf 13872496543863466033208) (lf 738678309214519308) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 91268994875406) (lf 13221568645)) (node (lf 31339370061833) (lf 107215269232704) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893181639) (lf 7379562407478526738462) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 8855446074954330406990) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11543879812) (lf 3391835) (lf 792727003643379754) (lf 11543879812)) (node (lf 3288686607) (lf 774702703892070424) (lf 3288686607) (lf 3288686607)) (node (lf 131405532684431) (lf 9371954888128416448552) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429720636300764741676) (lf 122606687027238) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 878307490654584856) (lf 114360215797796) (lf 1237015)) (node (lf 7852171315) (lf 927828389891653660) (lf 7852171315) (lf 7852171315)) (node (lf 1777863) (lf 113261777895476) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 6493992579054663139336) (lf 16443662515) (lf 16443662515))) (node (node (lf 106113677910169) (lf 810742501865848876) (lf 1044932977064607794) (lf 106113677910169)) (node (lf 94300641405253634983526424) (lf 131948912148508) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6241755165) (lf 136352864600136) (lf 6241755165) (lf 6241755165)) (node (lf 2056435) (lf 8560027917512914272268) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 8560226076996030562318) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 136352529055820) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 9371873817837565493278) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642341) (lf 1044957718224109576) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113260302033030) (lf 3342697) (lf 11946688562) (lf 113260302033030)) (node (lf 7449600015) (lf 9371756720948718764056) (lf 7449600015) (lf 7449600015)) (node (lf 53331750395977) (lf 819749695282135084) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735147) (lf 950373882396278832) (lf 8523735147) (lf 8523735147))) (node (node (lf 6715326495144419672198) (lf 105564055535644) (lf 855775192826708006) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 11543085084) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 1144013269854945332) (lf 5973385241) (lf 5973385241)) (node (lf 16712114405) (lf 9127264264) (lf 16712114405) (lf 16712114405))) (node (node (lf 1400995) (lf 12080930868) (lf 15838576696) (lf 1400995)) (node (lf 8523341879) (lf 7379454321087469649950) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 139652204838996) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884494345342271550) (lf 8707628891700623392780) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 6494019607249497178132) (lf 110511187370117)) (node (lf 3020251173) (lf 900803493189877784) (lf 3020251173) (lf 3020251173)) (node (lf 8560226109437932765320) (lf 9371756729744811786280) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 1004392886386851854) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1225023082331226120) (lf 3342709) (lf 16375873652) (lf 1225023082331226120)) (node (lf 7583703085) (lf 139648178307096) (lf 7583703085) (lf 7583703085)) (node (lf 131956429430990) (lf 7600959372857044434988) (lf 131956429430990) (lf 131956429430990)) (node (lf 1974385) (lf 14966833214) (lf 1974385) (lf 1974385))) (node (node (lf 7969714099905612644488) (lf 878296495940796446) (lf 8707664936990316838954) (lf 7969714099905612644488)) (node (lf 105015642841255) (lf 12214255644) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711884953) (lf 136351656640566) (lf 16711884953) (lf 16711884953)) (node (lf 16712130803) (lf 6051171644292049518604) (lf 16712130803) (lf 16712130803))) (node (node (lf 8412526040113757855906) (lf 864791194952532022) (lf 129756331606096) (lf 8412526040113757855906)) (node (lf 4362543153) (lf 8264916051025648255006) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 1144019866924712000) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 882782497342423052) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3211529) (lf 9395699724) (lf 1106053)) (node (lf 3691323431) (lf 1080971125167358006) (lf 134156257230956) (lf 3691323431)) (node (lf 12953567392) (lf 98966650126366) (lf 12953567392) (lf 12953567392)) (node (lf 1892547) (lf 8265096213702441074752) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793297612932) (lf 3342663) (lf 8781442893991406600212) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 1143997876691763224) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 8264961092519480180776) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 1004407180038225934) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3422773267) (lf 3449251) (lf 7010510435711887654948) (lf 3422773267)) (node (lf 106114751766697) (lf 8265006119719660945432) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728707) (lf 927836086473424940) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 1071984269629177960) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 10603487262) (lf 107763548586026) (lf 1269787)) (node (lf 1107989974220161190) (lf 1008906378532012060) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007699) (lf 8265006136212335362102) (lf 1007699) (lf 1007699)) (node (lf 16577880247) (lf 8707502790911056789516) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 872488965) (lf 3391773) (lf 87970460139534) (lf 872488965)) (node (lf 26940786663433) (lf 16107462768) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 9150404802561591132190) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 9372026963314640552008) (lf 6778560549) (lf 6778560549))) (node (node (lf 1946263563) (lf 3490127) (lf 801730904363253796) (lf 1946263563)) (node (lf 97318390243469) (lf 92369177608216) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556295) (lf 9371846801737359360040) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846282987) (lf 1826976) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235091) (lf 734173610880778264) (lf 7010564478907416199204) (lf 117108257235091)) (node (lf 819754100241744018) (lf 9371954879332323426328) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 974937) (lf 100067638165556) (lf 974937) (lf 974937)) (node (lf 132506789224625) (lf 7674485120582419595272) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88521357615255) (lf 810740302842593320) (lf 104465416306736) (lf 88521357615255)) (node (lf 35737953542169) (lf 1008911876090232860) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 109964048269376) (lf 1728667) (lf 1728667)) (node (lf 136905641238745) (lf 882793497290637324) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 801718802756026382) (lf 13221666949)) (node (lf 97318121824421) (lf 1008911876090257472) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503777927) (lf 8855301933377975222302) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 9150666047623862812768) (lf 16577798375) (lf 16577798375))) (node (node (lf 122887) (lf 3440993) (lf 1098971778305130538) (lf 122887)) (node (lf 7449600049) (lf 9150359763266782461976) (lf 7449600049) (lf 7449600049)) (node (lf 8781650092016033906830) (lf 98967589650476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 1004399485335765034) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3691175955) (lf 107213658325020) (lf 6494019617145101828134) (lf 3691175955)) (node (lf 7852204085) (lf 810740295393411100) (lf 7852204085) (lf 7852204085)) (node (lf 1728663) (lf 139650057355316) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 123156108132504) (lf 13087637548) (lf 8707718984583891894322) (lf 123156108132504)) (node (lf 1423172670111186972) (lf 1080980466318344220) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 778319) (lf 16107044940) (lf 778319) (lf 778319)) (node (lf 16443613405) (lf 747674507715854348) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 1677795335) (lf 3195197) (lf 765699907515662356) (lf 1677795335)) (node (lf 10994736873683535806474) (lf 1080987068958376032) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595147913) (lf 9371954882630858309662) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820840) (lf 122606285062156) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3288457225) (lf 3342701) (lf 1310776) (lf 3288457225)) (node (lf 4362477613) (lf 8264961083723387158552) (lf 4362477613) (lf 4362477613)) (node (lf 7583965261) (lf 9371765739143089799212) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 14966718512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330573011789929414664) (lf 13086851100) (lf 114360350015526) (lf 10330573011789929414664)) (node (lf 134152566636692) (lf 1080958476085461020) (lf 134152566636692) (lf 134152566636692)) (node (lf 5973286937) (lf 8855446060660679245876) (lf 5973286937) (lf 5973286937)) (node (lf 136905641074869) (lf 8560172030501967134728) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88255274414894044227608610) (lf 1008905279020367907) (lf 107764890763326) (lf 88255274414894044227608610)) (node (lf 140200686117023) (lf 8855193846986918133790) (lf 140200686117023) (lf 140200686117023)) (node (lf 8302034753247350751392) (lf 139654083887216) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1148555360443547838) (lf 7674638245168773726220) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 8707745985290935238668) (lf 1597573)) (node (lf 127005875298439) (lf 12885450816) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 7600869293167915466782) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 8855446067257749012544) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3457353) (lf 97866467393556) (lf 2885787659)) (node (lf 7315267629) (lf 6715326495137909162008) (lf 7315267629) (lf 7315267629)) (node (lf 15772278987) (lf 109962437656616) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063144) (lf 950356288330924052) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013756563) (lf 3187075) (lf 6567806592340562624548) (lf 12013756563)) (node (lf 105564995944616) (lf 8855337958876459368472) (lf 105564995944616) (lf 105564995944616)) (node (lf 64327403610181) (lf 1144008871808434220) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488510795824) (lf 15973736558) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671579283) (lf 864780749256523806) (lf 134151828045866) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 12885426204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007643) (lf 1008906378532192310) (lf 1007643) (lf 1007643)) (node (lf 9372063017957968363702) (lf 6272559594774731063308) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 10738581518) (lf 4630618117)) (node (lf 57727112241161) (lf 16644333688) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 10603823134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1080987063388209228) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167751181) (lf 3424597) (lf 11007164452) (lf 5167751181)) (node (lf 1062946280693907620) (lf 8855193843688383250456) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929432590) (lf 1116985074618302504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 122606552809508) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136316053) (lf 810737553325326360) (lf 1044925280483213348) (lf 117110136316053)) (node (lf 1089971177395601554) (lf 756691601501437980) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778263) (lf 8264961099116549947444) (lf 778263) (lf 778263)) (node (lf 1085498367919390896) (lf 8559955857719852957704) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 105014166282383) (lf 11274838056) (lf 127555160834096) (lf 105014166282383)) (node (lf 66524279119897) (lf 109956263641116) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956932425629850) (lf 123158187999296) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933528) (lf 1098966279404814348) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 855761998687174670) (lf 2617319431)) (node (lf 128104447402121) (lf 1144021520621748288) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 9150485867354883948574) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1004379691844468744) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301854223) (lf 3539297) (lf 855780696961564720) (lf 5301854223)) (node (lf 7449436199) (lf 7084360455804573614104) (lf 7449436199) (lf 7449436199)) (node (lf 62127843434573) (lf 7822230229749414133804) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 1062972119015325738) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 107214463729692) (lf 8560081975002093977638) (lf 10268893319)) (node (lf 3557072917) (lf 92364077334556) (lf 3557072917) (lf 3557072917)) (node (lf 1630359) (lf 7822284277342989189172) (lf 1630359) (lf 1630359)) (node (lf 13724918087124272316468) (lf 792708304966385672) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 123158188531864) (lf 954870334929666092) (lf 127555295051826) (lf 123158188531864)) (node (lf 4362592311) (lf 1144037459110920220) (lf 4362592311) (lf 4362592311)) (node (lf 1827023) (lf 123159127523406) (lf 1827023) (lf 1827023)) (node (lf 16779149532) (lf 91268860657676) (lf 16779149532) (lf 16779149532)))) (node (node (node (lf 4899282953) (lf 3350935) (lf 1098966279941685268) (lf 4899282953)) (node (lf 1053936882281627786) (lf 711652306021744664) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119310502109321) (lf 94569274638376) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 950363984375562252) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435924489) (lf 3441009) (lf 13154648132) (lf 5435924489)) (node (lf 401449) (lf 109961363914776) (lf 401449) (lf 401449)) (node (lf 7584096337) (lf 113261241024556) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452495) (lf 129757338239032) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573028832560971784) (lf 131954482479132) (lf 792726996664057898) (lf 10330573028832560971784)) (node (lf 34638441930791) (lf 12080021532) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885013) (lf 105565330604086) (lf 16711885013) (lf 16711885013)) (node (lf 9150688575524852891828) (lf 8707908112678497615880) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 95119098552453) (lf 1116991674574110772) (lf 130854635290686) (lf 95119098552453)) (node (lf 1144019871287656606) (lf 6715389548831227346974) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876645) (lf 8265042170506912530496) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 9002803818478277361676) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 114358605185036) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1335372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 9371756724247253647390) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 927851479636213832) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3391821) (lf 104463537258516) (lf 13624254603)) (node (lf 59926403915789) (lf 711652309108768792) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 123156577386536) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 122606956314666) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46731190509587) (lf 3383707) (lf 93469494558756) (lf 46731190509587)) (node (lf 131954281685160) (lf 1116976278525280280) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762974726248130400632852) (lf 9150512896649229615148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 6493884492663606050824) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946329101) (lf 954852741804097566) (lf 1044931877552980016) (lf 1946329101)) (node (lf 66524279136309) (lf 14227767324) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810635) (lf 8265096208204882935862) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 8559955859918876213260) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 90169483231246) (lf 9463472261)) (node (lf 31338833158153) (lf 17047249022) (lf 31338833158153) (lf 31338833158153)) (node (lf 6912811079) (lf 131951999451166) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 8265096221399022469198) (lf 16443547845) (lf 16443547845))) (node (node (lf 94567463469188) (lf 3424599) (lf 855775199403425830) (lf 94567463469188)) (node (lf 1062946280693858444) (lf 6715389545532692463640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858267791) (lf 9150539916047970631720) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722662989) (lf 14966620196) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 954862087250813074) (lf 10201096216) (lf 8707718976887310499876) (lf 954862087250813074)) (node (lf 64325255864371) (lf 10603446300) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038938879508502) (lf 105565196386356) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 882793497022201864) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140627843104910) (lf 1008913530189774888) (lf 130853695766576) (lf 8191210140627843104910)) (node (lf 66524279021593) (lf 113254932774940) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321693) (lf 116561655005256) (lf 6510321693) (lf 6510321693)) (node (lf 8523833459) (lf 6567779557548658819084) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 7674701296663068655630) (lf 13355786375)) (node (lf 128104984289417) (lf 116561319460940) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 7822347315643144585246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 1004399483054063624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394254614662) (lf 3309923) (lf 11812470832) (lf 927828394254614662)) (node (lf 4228177935) (lf 8264952076524132401176) (lf 4228177935) (lf 4228177935)) (node (lf 62128917192783) (lf 9371756731943835041836) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 116010288349232) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546503) (lf 1335324) (lf 8560090982201348735014) (lf 10671546503)) (node (lf 99517816152213) (lf 1144006672784883740) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 9371810779537410097204) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320629) (lf 97865662087176) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 417827) (lf 819754099167117364) (lf 13153894456) (lf 417827)) (node (lf 8523358271) (lf 6641584558137745408030) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 123159530176596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 7010528436916257636364) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 110511187370119) (lf 3473729) (lf 9002749779680795328532) (lf 110511187370119)) (node (lf 26941055131685) (lf 819738698689249304) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 810740297004122152) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 14161117196) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1225023080049508360) (lf 3178869) (lf 15570567272) (lf 1225023080049508360)) (node (lf 925745) (lf 123155503644696) (lf 925745) (lf 925745)) (node (lf 132506252353737) (lf 136350985551916) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374734) (lf 950373883335802942) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 119307817394325) (lf 774706000279396382) (lf 801734195918815274) (lf 119307817394325)) (node (lf 93696104730989123407855638) (lf 1080962874132037660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 116560447045686) (lf 15101272217) (lf 15101272217)) (node (lf 8523800691) (lf 134149546344456) (lf 8523800691) (lf 8523800691))) (node (node (lf 99517413499013) (lf 12215148598) (lf 130855037943876) (lf 99517413499013)) (node (lf 1581121) (lf 774706002426953758) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1008911876090331200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 8707664920497642422284) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335443) (lf 3473689) (lf 130851279847436) (lf 1335443)) (node (lf 31338833174565) (lf 14228676692) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412128261) (lf 819741998700740638) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 8855365006862502707272) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3359055) (lf 130851816718356) (lf 11476885643)) (node (lf 130304007577771) (lf 8855148807692109463576) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827885064449117683724) (lf 7379562412976084877352) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 122609506451536) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 3506559) (lf 8707655926492527198244) (lf 46731190509573)) (node (lf 92487031301390908245950482) (lf 9150539907251877609496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 9150539918246993887276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 76974940848136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613777399830) (lf 1080971123556745246) (lf 11811618864) (lf 10551960982613777399830)) (node (lf 31339772715033) (lf 17046683676) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 8855446061760190873654) (lf 2056415) (lf 2056415)) (node (lf 113643491687329514818043960) (lf 747685508469276684) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 7010528438015769264142) (lf 10000375941)) (node (lf 57728186064937) (lf 927847087293972544) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503794375) (lf 864777994974527518) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 8855446078252865290324) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 3440987) (lf 93469226237994) (lf 1171471)) (node (lf 7449485355) (lf 7600833261072361553944) (lf 7449485355) (lf 7449485355)) (node (lf 8781650092566125297862) (lf 9150666016837537234984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177963) (lf 1004417077253636134) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677910035) (lf 1080947480969109528) (lf 127554355527716) (lf 1677910035)) (node (lf 64324987412517) (lf 1008893184392282140) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 116560312827956) (lf 2023641) (lf 2023641)) (node (lf 16846348531) (lf 8560027915313891016712) (lf 16846348531) (lf 16846348531))) (node (node (lf 123705863954585) (lf 878300894926897196) (lf 1098976173398360114) (lf 123705863954585)) (node (lf 4362510381) (lf 136347495530524) (lf 4362510381) (lf 4362510381)) (node (lf 15101305045) (lf 139651399532616) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 8707601870102859120652) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 8781587005880947834894) (lf 11208417415)) (node (lf 1044928033423917192) (lf 139651063988300) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 8265096195010743402526) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 1062972116733624328) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927828394254614662) (lf 3178861) (lf 104464342564920) (lf 927828394254614662)) (node (lf 11142328850567661961254) (lf 100065759117336) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 62127843418185) (lf 7600878308063751618604) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 1004417077924724784) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 107215269134364) (lf 1044926379994841126) (lf 1253401)) (node (lf 99517749035156) (lf 900814488306286620) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288969) (lf 8265069185507607035956) (lf 6510288969) (lf 6510288969)) (node (lf 16712114389) (lf 7231979435594699227144) (lf 16712114389) (lf 16712114389))) (node (node (lf 1466531) (lf 12080144436) (lf 15972810808) (lf 1466531)) (node (lf 69823216672799) (lf 756691603917439006) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315920) (lf 131956428636256) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 115457101795695841518534718) (lf 93467883945996) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110512261243017) (lf 3195205) (lf 93468420816916) (lf 110512261243017)) (node (lf 24741897609229) (lf 83567984214040) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 100066832859176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 1004393985898496014) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1225023082331209736) (lf 3252619) (lf 6272640672762163413028) (lf 1225023082331209736)) (node (lf 4362477609) (lf 7379562404179991855128) (lf 4362477609) (lf 4362477609)) (node (lf 1080987069898670280) (lf 8265042159511796252716) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 1044957723055947856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972865490711134356) (lf 810734797835231262) (lf 97867943788586) (lf 972865490711134356)) (node (lf 105015642841239) (lf 864791188308672540) (lf 105015642841239) (lf 105015642841239)) (node (lf 761931) (lf 139650191573046) (lf 761931) (lf 761931)) (node (lf 17114800375) (lf 6493893502061884063756) (lf 17114800375) (lf 17114800375))) (node (node (lf 8412490009117514285188) (lf 878307492667850806) (lf 130855843250256) (lf 8412490009117514285188)) (node (lf 1441187619047669808) (lf 8855211861385427648542) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 7822347334334842257472) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 936825693676175372) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p38387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21729c1c5b70ac64ce40b49381918e4dfe483881ca6fb1e043be8614a6f721c443c8917119a20bc465819f0b06176a982d30512294de637584bea6ef17441f381b50b5a1f9a9a9d353105d4dd63e187c10c294dce28487c10e894dc6282851ea6df435485e82cf2165433e86f83fd219d4db6282851aa6d7233446553698d3e4af638a92bc864f0434193408ba47605a2044c089000e022a9b3c5c10f994c6633c931891fb191431488fca6cb172c06481a2a6c71b3c38853618a52176a9afc8db0cd54d763ab87650c294d6e17a83fea6b31dfc2e887550eba1eec3f293578dc61b9c30a53558afa05fa991c5c926454d4e48b88c2a6a3174c1f1934f82b206d2991c5db1186245c417891526454d362be9316a64f15742819326a697232c4668878a67f16cc99f53498af21a143d8534791864d1648b8914a657140c3a3932aa68703840cc53418b921dec1e987d8a67f0474996533d9186487299dc5c90ef60f7c3ec53398ac6176a99bc6d90fb54c7e2e6931ea66b10f42405333815a01b4789533188ba22b6456888b9226222a98ec57d263922be48388aea65f16ec996c5030aae4cae28b9329a4b24872993c51702d24c96456891310354c8e0cf85350fb14c86456891310614c7e2ba930ea63b06f40a6817ea63719143f253198efe174433686150f861b8c3f2531782a205fa98ac0cb01f94c4e3aa875d0c2920de4668836a6231e0c3d648279226209a987c5c10bd14c362a887aca6171e74984c8cb119a242a983c82f260b245c43853038ba21dfc3f35301905e245c41252838b9a4a0a97fc77f25fb1d9c97dc56f0f594be60c881b4a5ef0ed42b4816ca5eb124492052f3812a4a12978c6550ca6154a977c6ab0de54bb63c587e68c1f182c307810f06594bae307860300aa0852974c03f01754b9e48592e5919a2082971c6290d1d4af631486cc84e31a9404a82a504e14ae632592bc817b027c2d740b98172002405e483da57220f2970c5790aa54b7e352826ca5bb15440c052db8e4618a4325824d0d1d4b4e0ef92d2a5b31a7c15a48e98c96093495445e38a7a14fc2f1486b91d221aa96bc7bb0f994b5632286f2a5a704341ad9288a5a316fc28f52cf8f064b362bc868b0f5d4b2e04d826ea593483c05d52c790d20f22962c84310754b0e21f8480a5631bfc9584423881e144421152c183be180c305821900260cba95fc56d0aa5497e315869091fb1c5434847fd808e497a3d9c7fd11f91eae3d5853f0f654af602d8218a577182c37947ef8fde00123f8c7f100094ae647f8868a56f1ab42d748e191fe238295ac56d0a3d21464878850a56705b4401c80310454ac634d863f0d76237e2fb88df121e23423e5c7cb0b321f4a957c15f038910c62098430a55b01842a952ab8c8a1a4247dc6450d1d220e44188e911f54aa602d8214a54f084410980110c0609ca952c01302714a1e0ec9286a54717dc422891111a5239e3fe88e69087243c42148d983b2012431d82008d4717dc3fe88d8897b105402e84bd0c9e1122350c6a10d4616ba950c6150046083c30a80230f1a4a7e0ad838ca53b076431c873d0406002c1955297848e076494e81ff0bf217ec94b529d800e002410a860304dd4a6e352826e90ab041418e47f78fee215294cc413009218ec216484b921e212a94bc215002209ba94ac54107194a4e47f8880a5230764024863b03fd4a3e470928d91fe20f2945c6af014209c2944c73d06594a1e31c873d065a002c10152858d5609ba941c5bf0ad6179a940c80b24ff245c41740dd8c661f2206dc0db0022037293ec73d06b21dba93bd27724fa386c2688e1ea4fb139c26d8e16a4f70ecc1ce83b5154949e61d083b715c149de27684e109aa38aa93ac0a10b5d49ce30a86e90d9949c604d86a504e549be328869f0df5313e3b987a1189b0ffc400c905120e21d22f1c5cd0bc61f942d484be8d2f1a5c5ee8c4f0cc231323ffc90912161ffc400888f1042116c299816aa4db2424935c8f3111d1a5e34b8be90cbe2f9a34bc6630cca31a234ac6970bf21a52934c5cd0a0a15ac2a94f3f8452087479f52678b9a15d42f452438b9e490a236c095053a02ca22fc46d08be154a932c6ab0de939be7378e710aa5498e356826ea4c348cc0dd84838322008a23ec4830a7a11f292fc4130a3218dc21846a78d521a9c2d7525d8af6060292dc57b030549664629257922622b292ac5bb0a2a0664929c8af24a3241c414524f8b6e06642ec924d904e244c462524b890e1272924c1d903b6097a453c801114d491e2b985cd09e249042cb85e4a48b04bc0c0452f8a6a14bc3ec5243887a1312920c43d0b9a13c4260523f9e863d3c1168f528df31aac13946f78df2180c37b523d82da48ee4178917103148e63c583f0a46f15f40c152358fb2061641b88cd123d05ee0c2854102f548ce0a9818f037548c637680d8a45f18ac346522d97320f0c679522b860a139c914c0ad01f5489e2e58189243d489636186cb0c29488e2a6853f00fe11fa910c56907461e7290fc3d1243148762e285570b66176a90dc1b5031e04ca56dcadb243636241ca8d5495b72c24574839115b5486e1d3839b1a6548660a4819ea42f16d4272849ca42b171427785630bbd484e2da85c509ca48462b185d6a41f024c04b85aea41b043419541e983a207a2905c03f0169) (q (ReplayFast.packedGroup 6 0x20843dd853f0a761f942aa94811112517ca3f856b0dd62ae46758cf119de01c408d843519da0594265841b1046116443e889291131eec29f853b0fca1bac36785550aee15c467f8d211a36344c33285c7086a34242658487083612a44448456a8ff33aca3f8cf2904320842b9857b0ada520a416c87d1059520ea2f8ab919e633c408d947da43a231c483881d243f01ac0b24821a43e51f4a2f855519ee33e455c8ceb19e61dcc03886650ad61e84678890b023623344108164a43f15dca3e8cf297e733a46378bf3290a5144679921f282733dc3dd941325da520a90fd45119e61714a2f921f19ed52166378ce917e6517c6378ab919d601c41768089061e3d3aa0ad45702d92fce6748c6f17e65054a42948d28a233caa46d41319ed522e35f8614a82717143dd93af1186245c41783b30ba22fc49138cd90f16504c3f35485a84a33cc6748bf3282a1eec9768c6f19ee520e2e283b3275e232c466887919b20bb41e783fea82b31bca0a94518b824f1aa0accf719e60ecc2e2921fa75e232c4668879280e33e25f9cceb290a17446748c6f290617042f2942509ea2fcc67b81890b9613241d9866529161e2c17f9415243e20bc48b9450a82b505466f548b8f7617443f2871b0e3e0bb48cb548398de33a4a418cf2a90b31bc674948319d631bca428ce8a82b032ca0a548599ee33e4a4283b30cca15941ec82ff189d52263d08901122b245c2e489150fb1521e2e6930ea90b33cca128bf0a90751f4a40c7bb19d651fe2af85d10b8a33dc1d993af0cca230c4658917119a20bc48587a128de1dc429a8cd90fce4bb41e68bf10312067aa3ed47d19d5214e47f8852a8fb157c2e28cf719f20ecc9d786650ee651ee98487a0a8f31e0ca3bc7610f5951d62be87aca66f172499b5323a64614a42939234a8e71e0c3d854718ec21eaaa0ac06f282951be1d0946d8eea1e82a35c2ef040e42caa34c66500de106c22e53ad8ae24eb2976c5d307d24bb2a33c487099a15842e28665083610d422b84ab1113227c44445158a061452a32c0ad0a37139480b44258a36109436654638e9a4c9aa30c5cd038a17a2a2fc3b307622b1aa2ec5bb28b7046c993545980de03fa9eec5cb27b9515e29a87a090bb20cc483885d27f9515634f93cea8a70ecc1ff5415a82a03f44468907101d514603788891016505407f80ad1a0d513e44f880aa89b16f49f5544b8e26241448388eea72715bc9c95369a6d21f2aa24c39906020ffaa23c1d906c151163d886490aa5510e3bf87aca863106c22b48c186c250c41b1485790ae1fe600288c10ff151062db81892717172c9c553ad8eda4eb2942c1dd250950fe0a081688a3f14142e1851ea87b1c543e5543b80d605b2a09c3cd282550e60568d0ea86f02b466e52198b960f7c90c543584863d02a19c5030226145aa18c04503fd4ec62e593b0a6f310f49bc542d8d2a43da5f9cc0117e6173463785770bca0bfca16831917ee50be05c80ad1fe150b626493c709ea2fd45fc8bf700de5054056889301fe205643e8814a8574dfc407542980ba036244fc917113d508e01b80b2a53717243b9942282df077494d416582de14a40b2542787ba4ff2a12c5c127af17340df93d6a8471b6438887dd268a23aaa10c85b10e1507e9bf8874a72714149c9541d89b216dc2e28487282e202c408891711e6227c46484ab0a4a1762a0dc5290a4e0deaa0cc5030ab604843a685bb0a2d505e05684d101f55056332856500de10d426a845aa8270bb49fc48f191e623c2986c541261950463c0866d0f51503e0a29382a81b19843d053f98b8a4fe2a05c4250a354ad628285c30eda4ad2a04c879280f0bb41eb83fea80b1d84a00c7cb28021eb29c9c75f2725500e43883fea76f15749db53ad8a0a170c9d6523fa29e090c91f54018d8a1afc9be53ff8dae1c429fbc3b327ed4ff6103837aa7f713cc92153f9a7964eba9fbc2ed07fd4fd648e884f91e6213a9f9c14506f208bc0b652358b9248d21c3c569070d49462de80ad103a49440cc53f1a7aa1e729f7c7470f994fb62e187d0a7d702b40cc53e9824e008a9f3c7590c294c2e2b0921d0e9a4c2a9f2c12b00450e1e0b492e70f390e161c28551070d48d691a819ea7c71e2c9df53e182a24f7e2b8817ea77f17449df53918ac217142db93910bb54f760cf9307a60e0ffa9edc5cd27ad4f6625c80daa7af15dc2f4534f8b36164c9a753d5a4ae240a9e9c74d0f394f46281841b0a25216e48b885a916b245c45a8536a79f1e143c48614a79b163c9a053cba6960ffa9e4c58f2675147e2b8851ea78f173427b85730bc94f1619c90a890f721f443d53c385e60ffa9e0c91d114b23cc45253bf8f761f9a9dec06d02d94eee3b693b98b861f329d9c1890b964eca9dbc11b02d14ed60568fb0a76716dc2ed88c3122e20bc9d8c3db24314ebe2b085b70bb54eb6097851ea75715949d4c65f0f414e9e2e483e1266d175e2af84e90bad4e963258690a747483c0114ea38dee3a8a9d0c7bd0f994e7e33c93990c294e762998166a73701b40b353998d7e1efc3e453978c5e07f29cac55f09d617629c9c5c30a3d4e464618917122a1b643ee538f8b6e4ce29b0c87110f2245c466882f11964d840cf538d8db21c42968c50525a14e2e99c8141119e067c41cc87d10714e262d687cca70f0d448965385920e) (ReplayFast.packedGroup 6 0x126ca86c89b1161542e102825caa1312bc9e087daaa0f145492b9505918a1762465c5b90836232c28a48a7914e23d2a81c153004554062b18320a0db106c83654c58af21a2ca62847ea9ff028c01154fda4ae1fec226851482230c8c08854fb8c6e10b2a7cc5c10bd553de24384aaa9eb163425554f38bb2496428b54f182a60442a77c52325320d9aa76c6b30f9553ae3dd87e8a8d316f408d93b7083651a2a74c7f91175539ea2f8837123e539636c87dca9c715cc2f254e18c5a10b2a2bd37f116e15a4a2b93b6a9bf4c940b3529f84164a7aa6cd4d90f3153762df856b0bc9534645b94d129ae10643a38522a9b7012431d8202a9b314c422b54d78cbe1e8aa6ad27f29a7230c19054d1911a22dc32f84570a621e82a67c6eb299b1eec3f25497a92e1f92a65c487095153261ab82490715531e2db94b8a98b15343d754c3a6da4dc4098842ca98315343d854bf808e10b2a55c6d90fad529636c83dd0fb951a69928514a84f52ac22d53f38c5a10a29d7c7830f5d4e563f88806a70710f423c537b8b7e17a2908c39f24214de601c803d0a394d860ad932d80ae154a96fc6db0e1d4a9e0228520a4f305540115273873e4fca930c5c7294910962828424a4ab1a7c939524f8afa1d5a922c5c52705486e2e2937a9e7f17149b047ff8ace1ffa48bc5d324c1244e281925492231714927490f8ba6486a483c55928d124163bd942691ff16cc99648f989e64de2479c5c5272923762e293ae91af077495348d583ba4b7a469c3b324f123361138f3e90ab075c42a45df8ae249120d0c5cb03410c862e285de863f075c18f431d83ae0c82133c1d7063907560ea82668843103c21041e783a2079a0f5c1d103d512ae2e384aa8a2f140c28b45138a06144a2eec5c50bb91f662e487d8834b172c0d2419d8b9606720d1c5cb03451f6e2e487da8faf17243eb47df8b921f7a258c5c7096112be2e384ae8953171c25444ad8b8e12b20f2c1d103c9204e46688129123233444847f391fe1fca45cc91111711fc648887f091a3244447c487f922221fa433c91110cd226e479889a902323cc40847fb920e1fea424c907109122de4838904910f244c44348979226225a437c917116d213648b884c887721bc21d48bf90de2372442c86f110922f648788bc8fdf243c3f745f791aa17da45ec8d10bed22ee46b85f69173234c2fb4591917e164245bc8bb0b21221e45e85908a6f22e429b47fb916e14da21dc887087500163fd80048feb1fd400247f38fe60012a5ec6410413074c10445d78b8a175aa5dc149033f172c0cf54b98ac617662e285d8a96f09b4305826b296b006419654b3829a06d23eec5c90fb948863ba9220a817170ca05531b8ba24c6aa39c57d28e54be62e992f8864f077c193530f8ba24c3a95cc1db25714b2e0ee92caa553076c95452f383ba4bca938c1dd24e149f631c927ca513077c944528786b24a1a94ec3592539498e0ee92628df3077437c420383b2080a100c1d9040110a62098428885f104c21747458a121d12088c50b022107f60ec81fc83ff07640ff41fb83b207ea10bc1db042d08660ed821884d7077413545eb8b9a17aa2f4c5cd0bd1179e2e685e68bcb17342f2421583b60852109c1db042508460ed82108a471414291451d8a0a1472290c5050a41124e20b84928857104c21554b18126482a216c413085913062e784c08bdb17342f64449882a1122139c1dd04e509b60ee826c84df077413744c38b9e130a25fc5cf097d13162e784c4898f173c26347ed8ba21fb23f2c5d10fc91fa62e887e8865b077c196432f83be0cba195c1df06550ca60ef8328a41b077c90654af82a248da0dcc5d3037106ce2e981b2836b174c0da41b78ba606da3f3c5d10fcd1fae2e887eaa6071eec98143e587ca4f8a9b9c78526e509c60ee827091d3076c474528b83ba4a2a94bc29b252d48ce2e99232a8d31384a3454ad807a0202a55c6590f554e7e3d687ab28221df49cf54a98f861f04373931926ba1eaa0ddc5d30375529e21f8552a94b06742c684aaa42305142b185c502da4e0490854a38ac64874959d2b3119d52862bc949f8d0a1ea2a4ec3e9269d526e302868ea93305141bd540b8a0a1da4a05531b8f124c6aa4bc7690eb24d5aa4ac7bb25d9518e08e9462a9271afc9e747d38d8a1dac3e954918b9e10f42a9548f88ce154aa46c5cd0af213dc2f6540f8b8a0e7ca0748e186061c42440c8e111012276466889c911710d492584591116225aa0ac62f0d214ce60a881808eaf1dfc3d687b10eae4c62465c8ad08ad20762e293391196231c466890712162074a0a538f8b8a4e3a447c8f30a62223c22d548ba7aa1e7aa0ac569076e01c43329414905f245c41793b08bb717142ed548583124ec2a41c3a10eea1e72a40c16d25ce1e82a3fc12f27c1517e2e58141033d50be2748710a72f07649cb453b8d3e1b3218ccce90a7631bc67a8301063250bc676543d88ca0222a09d30507fd3426089937091271efc3de86149043166c2d687d08a7731bc67488210a7615f42b785790aea224c679488d920e22325f9d43d0f55224e44983b11571224e2e28ab919d633c4038811b271e22269c0816490fb1b14a4548218a76208467448238ace05b2410c9c713860f04a028cc68a7733a46378bf3104214ec2b9941319e514ee6378ce917e6))) (q (ReplayFast.packedGroup 6 0x4c0c45d83cd0e8e067c9908516887715d4b1140a7814e33c20a1c119075e4912053cab919e633a45ae8ac32cbe0f9421d85bb0236487446292570a2e14543128749014e1e5c67c921d119223c409fc4ef2719029e90e88c524ae5064463937f104e230c08d924502ca515c29a813f028600ac32d840f268a16ec67c89c10da206641e480a70fe91b462c7818d0fae1fe4368443b887633dab32c0410165597e21d965f16b9598e32c938d85ee4e32b30c14519b1597e6798ab92c574874463937f19ee55ec66c55a79a4a55ec67354c58c521f2a45dc7ab0f9618a43e587bb0efe14ec3f2443b99d22d74561843b1176487467948bb9572231c9bf888d118a495c3c185bb0236145c3a387ab0f5a19642bc962b19d622ec9ce443b838e33cc2dd921d118a495c21d851702362ae221dc7471572019c21d8cd89393196417187128877487446285bb0236232447888c726fe209c0a2843b02ce06643d587cb0cb213bc07695a680cf0f9c98140058d46019c00248bb80d601b463792cf19d51b4636888ba887706340c5858f023616ec9c788c524ae145420785170e8e231c9bf88c3268a17142818145281e49140b38c6f0056531403680671a0a2724002877b0fae22d436986d7087520be41788c2acbb0f8467c565b8b2e1792b2cc3af2615595e3b084052cab59143e556538f764d643bf8bf30fc9509e46288c724ae22349bf9426aca30e540b4543b876e50eab27c747116e4882b26c09504dd592e90e9649aa8a230ab23c85b1031591639187aaa6cb05049b25643807a10c2b20c4170b5d58fe1868404ac7b0e7c672563b879a1012b1cc06f01f958de4679635902a03f2b19c3e126c958c606684aeac5f16cc2ec562d8dd612fab15cceb09d633cab14d27f118623cab13d353243958960c287dcac471eec3bf87e528861ec43e7875d0eaa1914b05562185ee587e06480fcac3b01b432f92e6ac371f9c3f594430f621f0c3e086450c5618529e4d34524fe4f2467c561987b64d92b0bc2f7233d217e42f9385106e246c9e456158082080ab09c7730f39584633b86830c29583e318876eac1b18c4b05c69f0c29582634587b0ac0f066c0e35605819603da68cc0cb1a315626065819ca98b01940b195892989580e463937f1186216c0a2816902da044c032836304c20c6c10283789a3708cc8cf4ac395862b042b18d1a958715742ab8ac2ac0301ac90855ffa356144484455fd8dde1bb430a55fba6e24db43e4812d2bf318cc21655f78836048448955f58fca1f9c36783cd2bca12baaf9c19101a206ca90cc189243157c605f83cd037157be0c4819ea4db115c9368798889311242a955ed8196549aa86c5b924965434289489d913a247aaf5c5132bd34f543cc55e788363e9aaf2c8a910720682ac7d58f0339578ea0b87010941578606481a0abbf18dc21455dd8d1213dc24055db81924112aecc8391219493692685daabaf053c04255d58d8a10b2ae9c3970f3957460a88182ab9f10f425f55cd91261f22ae5d57d1189572633083ad0f45571e2c584a0ab8b22dc44694d8ab874dac2ee54938d8a524aae0c043085556fe2a8817eab7b1a1ca3855bb8afa4e7aadcc435299556de2be95b58d0e1ec2ad9c5b30aae137420d9506aa23544428b55b180b60862ad7c66528dd56b606684aa8917122c24494e8ab5702b480355a98efe1ec2ad3c6b30e2556969a985d891bf237c35e55a38f7656863bf87e4ab3f02b4806559d8a7a153c0c0559b8d0218529b1c0bf01ce4d8c26355998afa0602acbc63b086156562a88182ab2722944645591829a060aac7c5330955563625784ad0a6616340ce558b887a13f2ac4c4190a29561e1e686cf0fd95616056841b11154dee2b5937aab0715cc27b85ecab0355f440d557f904e0662abec0ad2aa155ee0a283a3276d55e61f481b4aaef106424e5331883616e49988514a7e34fc428b5575808610b2ab9d37f114555c692b8516aadf15440da552b89e654aaab6c6870f5555ae21a80cb2ad6228aa6fd4df0a2d55ae446845aa73b117422d851127391fd643587f4aa6b159c3a3852308321174a9a8458aad308343c68656aacf1e2c1f487ecaacb02fc0dd55638d161a04216449b8ace106c08d849b0b1a244aab0c0832abf004c099555d819a4112aadc8a5106950ce3a39432a84f145c0b387470a66509aaacc3af02d2555e29a879caaab530423f55538b821792aa8c5bd104e225c0cc858d0939553e9928164aa9b50643a693f0aa971e1c1928744aa93162c3eb55478b1e1f62aa2d27f268a4f269e49218aa871854aa0c48f0dca12faa9fc7730fad54f606483e1034606143ec52e7aa524b9ca36553b8072020aa9cc3dd0fb154de00c8132a50b1174456c8ad0a2504460aa8110a4c3026c94248a39066228c930551faa524b9c910533b87be547c99d55358a661e5c0b65533a79e1f92a98c037016e0044041552f8ee61f62a96c6e10fb934263a38d08a8db0e8ca36552b887a130282fc6db019a417aa94c145074605b2a93c4350955199e33388b911b5549601e842aaa470bdc07e5521812202ea93cc15b24f1547e48f8837034554762ba85e4aa3714f42f2551987c25102a8bc14103120672a8ad2590a25544e2db85db0312230c93f819ca6034c040ce5511a4ae23142ed550fa78212a224dc41b0a2a) (q (ReplayFast.packedGroup 6 0x20cc2e580cb086a1fec2c2c585095555feabf8830adcb15a40b4561d8ad25872684c5691a124882b71c58b095134266848168913b121c36b84a1113a1f5ab6ed36d2dba4dc2b70d2250f9d1d0e19487430e821f9ab6fd37126da0434b6ec047026558961ef96252431153e00380b482af153c0ab84c12db7124401156d9858242e2b6bc6030d195b5601f80430a39543e3708435090e543c3ef54978f76524ca4b56d3a79e1faab37c0412cdd5b4604880d8ad9f13cc3758730ad9b158c2ed5505883616cc92588972a095b2e04d86f8ad9315042a7847eac4f589ca5d56c7a4424c249c7550b8cb2542ab62c18f02a606d2a88c5b32a2153c60c794f0ad870ca43a1873d0f995b060a09244ad7f155c2dd84e5015a176448888c50b1a225c92b84a11a0a145ab5ec14524895aee01b80b4ad731334b5bc48709595ad615796b3856e5ac604a8272aa9b156caa656af8d921f3aaeec5732bb95ab62e0960ead57032417b80faac1f4efc3dd87850f9a583c3e7550382ae540ab54c06d02c955be3ba8773171917a6ab785e92d4f14fc2a09376aadf166c2cc83e72ade0f9c3f3548b8ab6522c28b545b8b760514a2d56a58312517ab51c6c90f955a862b4806d2a515a7e20d90eead3b182c366569b892616bab4cc26b2d2549c61569271056d5a5e2a085e8ad2b1b2415b5693ad260a2413e82931fa15a4eb498fb505064432b49c279051a3ecab48c0452d1f18e4101568dad065a2e1f08c18ad131b648f756878cbe4a6ab42cd7d2d070f6c1ee8c3a88e7158423956818d920aba045c1410116517ab3fc047086159f62c085daacf71dec9a3c7dd268e1762239c55b0ad22c6a231c47308c6154ab3cc6490c8e154ab3bc5b30a2d59d658f85631c81531631594c4ab9b09f41449174a70f573419e9386ab9b57348a256738d9202dab38c77b26574cac2ec566f8c6a0aac101566d8ba617441fa566b828a05a2b34c74d0b724fc2b33c41b0a2959863ce965fa6121762b29c7730eea2baab21c569116e4dfc3d0853502d158ae004826eac4713d42f556198b06160491a55cd8672474aac2c307056d53b62b985e8a9cf3dec79080ed204952a621e84f3090151f627785dca8d301fc0a8925a814f029c67853eb81123c7a96bd64308f12b0e3f387e90f0a524c9ab89d58ed61f2a4bec1192ca1029e0538ab892f3106c80848bb8cca3dca24dc1492c31029e6748ac303822d742dd80a70236157467a85c128a222ec1f2947d13aa300c600897912fa2fd43b9806d0936337c28b88ab11664d144018165075e0edc5f68c6f0fa60c34b1f87cf11260f343da86710fbe1b3c3954cdf8e8e1f2a24dc5bb0d662fdc05684e109352756a2881410312157408d85bb19d601b40b3881b104e4fac67648bba8a215740e089d519be22ec96b4cdfa8a217042ae81c10b76547426484f519be2fd45fb8bf900da561266fc8bb13ab51442e0855d0382275466f92d797de30045fa8145074651a45fb4cdf92561d1c67b8cdf25ae339a4eac5c1038215d4a8e94a912561d1ca0887ab288619e439089d313aa5732a3ec55d023615d498087830e8e4d243d886590d0e31bc4958bf717ea01ac270933095872b0c55c54658f064d22995c9151185496633687aa99b74964a0c4ac395862d7467494e72656336aa13c3b7243d4cae679811b158616ec99594268277046c84a41378276002c09b5427a9da0f8ca13811b2c7e5194a3e8c6eab4f0ebc6635465880a58fc3e5872518de0edc05c94651a1953b6b038bf0a84f1e0c9a4811b0b76509c6754cdb99e633a466d962aa9bf13940568910a493046c9224cdbacc2046c2dd942719b61d1c28b94df24ae019403588c518de176418686870992139492487310e660984328869f139a4c4a66dc7ab0d0e1a146378cdb00d648442728cfaa9cf029c67a54a9980625e44be9652a84f01b447984eb284d4f262bc868508f14d0e3bf87e729521faa68cc64b0431029e0538cf08feb0f84a7346d18012020a053cce9014e2d7455c86d103821fd468c85c117e21dcc0a0892b0e8e1f343da953c9a332ae468c8bf08da31fd41f281c10dfa2b24601892b0da234942e087470f9a1efc3e583e50dfa50e405c86cd200e18a43cb9018a60315d4988492b828206242ae811b0b7624aa68cccf7028206242ae811b0b7615d43c187ad0e8e24aea6f8517115622cc93f882d268606723fac1c10fea2adc545892b159224b690c8837123e24b2682c74729d924b61ef877b29c924ae0e087f515162adc496892b08762b1c3ba855b0b76341455a8d0f82421d341cb93f09a0b1dd43dd81890b821f343e787470ed61acc6828abb09da197c3cc8901121249fc47894bb0e160f3436787e89a0b1bf42b985e5157a02e436684f1015a1a7c55f86db203d337e0a0811b0b760e8c993874725ae33e23fac1c10dfa1fd45f888bb8b8233640a081890aba046c2dd877b24320f7c418923524ae1ed49f785168feb07043fa8bf08877170421d47f591761e443fa87bb19ce569c9e488188feb05042ae811b0b8216ec68287f519b601b49f794de8feb05040c485730bca50dc27881990fea337a682c55d023616ec1d1877527de4fc245dc6d119ed1fd606593008da305040c4855d023617042dd951d0da250e468781991226106c4128d0524fe13c468c819c8da3) (ReplayFast.packedGroup 6 0x43fc01a914880071f3c429918480030f949df87850f121eec04787cf052e27bc2f793030d924b8c3e689a70d961db43f4869f2e2210c413a833107ee000c429800103aa44d2000c27500025c342f940038006442c000c61d0001000e8b28003221107568f280038c4e00061e4800310d22194946884b03d600040ea485386e217ce4fb89fb244917be0ed8217002e4892001c5f30bde0f24434928d10a607ac001831c93df0c1c20240358792187401a8869251a07aa4d3c2a90809023e13a829706620c6c9df87890f0a153429f87bb0fd24c0c1f283f70b8617044d389ef03da07dc0fc84311a1e4d5c9e795fd23761a643558213080a0a9c27e847924ee47ac1e48865109646240ea808f05963f22687c29713de07b42e085b1277e1dc498183e5080a0c2c4d88a2b146627ec7c68a2293df0a5c18d89ef0f8e0d824f7c31b052e4efc3dd87e90f961dac4f797110d560ad401f835e93df1eec3f489ef055e0adc671c6ab2d6127be14b87cb0ed60c6c4d387bb0fd24efc183830b13de0ad435586f919c300749e749ef87ca4efc3c48213260646ec14b87cb0ed6170c21885c10f0a153429f87bb0fd211b405a801d012257f427e847913dd285e2ab94f293df49dc27e918922ce0b3483049a7803600340ec81dd288e1f1c300c0b505690a5e9df87850ee24c0c1f28d99142e16c42e185c1052e18043b787cb13861b24202830719c227bc4eb89e9134e3e344f64ce183b20c6c9c34297942e17042e18d99277e1e142a6853f0f761fa498182970dd658fc202830b0e321c7438f8c6f0f961dbc31b847919c233466678cd119aa332c6668cc9019a519a670cb5d19da33ccb928cf0852f285c2e085c31b324efc3b8930307ca343c2028307198e367c14b8b5b19ba3384b928ce2852f0e5c14b5437a86e2d6a6cac815119d343e50b85c10b8616c49df877107ca3654b2f8d0f2e41365650b85c10b864c0c6f08b9d1b2a3512b2fd303277e1e2450b85c10b8616c46cc87850ee20f94b8b965f072e0eb463f5733837a06d2b2fd65f2e66522c19d9716ae671d1c3a687cb198e2784912565f9bae37648948c949b3f37845ce8d959b925c946ed4d918ac2597c3cf4b898b82170c6c88b891b3e5c946ca57179a4e35146a18c711f1a3502964c0ad01fd3e361d09128942f1eec3f487cf142e101414f9718942f4efc3dd87e90f9e1a7c29f93032c1e0374b8b85450ba2285ca2a8355003a105c2d78193037a101a50bc9dd03b2006c9df87bb0fd21f3c34f853f2606583c06e97111b321dc41f289c30d9202d47c682ad2e6e0c1c4fb8a2f2e6626b4b9a8a17072e16d48944f8da606583c9df853f0f761fa43e7869f01ba5c5cb8881330a3a0f946cc89c30d92076400d80150f12153405a842d055a0c1c97180810dea120427889f70f761f343a39303145e5cd449a96c712ad366613a8f8d0f761fa49df85450f9e14fc981960f01ba366434f971125915cde0e19486ae6b28845119454ae67289c5159454a5931a7c13a85d10d9a1c64b8c92c92d255cc631c81fcae5302acb944d0f9a1e198463857219a862e6c6ef8dd92e4a371a687c661192e31fc5a58c950ac2343a8ddd4c50d1d3e362e085c30b625c849df87711f1a044c8dd83c5067a0ccc5cc8b970ac24fc28ddcb6f1a8234fc7c9d6bf1a753e3613a85c30b8202e48dd859b277e15447c681b5037a3e4cb97cacd16de350469f8d3b2e5b046cb5f4f8d87ca1eec3f482752e42170405c91bb080a16c49df85510a7e5cb41868407038e0604128825700fe3e3469c8d27180e350c32f83db23d95cb63b8972d1f270cec1998f92ae5b349c6a08d3b18e213941d091291ffe1c7c6a1572b9f4209f47ce4f8d86760ce47c651bba3760f14b94c0af17255c9e17c8c70ae434c0cb908a2f14662e74a2a85c30b82376c6f08dc92e4b0484b5f5723808207eaa2ad3bf0a7e1eec3f493032c1e1f3c06e9454ae434c0c6a2571f81562e72b8ed5a5033946ee0558b6e9b331a7c31a971104050d5629f87bb0b860d5406ec5c30ed203749b64d959b321bac6ca4355a37600741aa4291a2463f041489140850f3ec487c828721915c6eb2f87a0ae331aac136570da2760dc488551d3840e45828dfc075004546ee2e187bb279e1da4b8c87c8a25708bc88051298ac21984a3d85da9fef09440fd429799e64c2c6784281852e44a4140827f1fed44a689482871f6d0a5e8be910f052e3f4a846c019027141ce090948aa08f1dbc823871d23a5411e3b7868f23a50d361a691ba86ab14fcb889717279e005cb86434d85960b448a995b1208d0d2e1aa834b22560d34839434b86960d248464355a37e422c1aa9124a3a747048e98797239d5c6629f96dd26da18ccb8bc01f00424f3ab8ac63503f95c4e01f8138ae23003400793ceab631944ad8570f8c8e1e3ab86c1330046104c28e570b8ac2176ab84c5c30d8a1da43e45707895a15fc2ec57058d1252a2b81c5b50bb15c062da84e30bb15bfe06980d100455bf602196fb812202d2b7cc09501695bde2b184eb00da0c849c09528adeb0114024851cade7181c30686f4ade308643c486510fd958660a487750ac20f7cb0c9649ac92176aa4bc7cf292e1f32b77c3cd2881342645b937f1a115bb60e981d706f15bae478870eadd315b4a5455d9abb24882b73c835114a)))) (q (q (ReplayFast.packedGroup 6 0x187405bc0b703ba0764006801b060e02d415640b783ba0764006801b03be000405b886d139625240568ffa8c3b00040ee81df03b2076c4d6861d221e449c16591028c3b18740ed81df0446348230ec1dd03be076c30e484b8c6618dc3e547438e8608d411482411e751d0e425823b04463d0a354c6a90e85212e8958f3c8e87448c1498ff08d530a241468fc0869b0d342024627801602d2300c6011fd20a247de460185260a3488e43718dd613e4399434d86e200049df87890f0a1dc429f87bb0fd24c0c1f286270bf6531406e86a90c0233441a69225060e1f3c3e586f50b6217043a3876b0c6e18e425282b50e862d4c5a88ca9109632145a48121196602b46578c83072e522a659cff5241a3e5a654cc77168e2e26056901896a7455c7e5910922d24594906849920f6065c1a78b7496a317042d88b51040e2e246984b5196a632a45a88cb3040e364a659c2071a665c946d04ca9840e32cc6549019227e34ac6c68343032e522a659cd2f1b2e0eb48394ca989c6364410f913e96a72d4c1038b6d170e2e0c1d684e31b212d4e1038b8a96a3081c6cd4b4f815a081c7e74853815a214c7e7836f20152d265aa8b49169e2d4c5a84c85996e32a46428cb316a70e5c429484b96a632ec65a8cad09ca048450b47438f7600043f483e50e861be400480190272212c63890092259212e42591031a4308e48a9484b844608b4892461da2f6455c16591c4869b0dc431386a90c0233449df878507ca212c7db861d0f764efc29f80dd00021fa498183e52d5a331c6908ffb286e0e5c1a691769a432da46868d212e4a347a7dbc3710c4e1aa43008cd1277e1e141f28329277e1e141f2861d8ed61f2c31a861d0625212e3dd884a99a31eec9df853f01ba5314000854d0fd24c0c1f286eb2c7e1c64185871f18de1f3c3e585c10ed618dc31c847919a21d0c7e28d0f1f6d3f161a18fc5044646f27e2cd0f1f891806300830b017118063dd93bf0a7e189c06e85fb06e21e243f48fd30f961dac31c80b9060e0a7437a860109720f943a1800122fe0f943a1800122b60b34826460180020f943dd87cf0e8617042cd8597277e15342a884c101221804003803f01aa06d40de912d2e5e40261a7834321153f4e36580b88d53189c13a80b90d5121b6436827d05263f4a436d10f05063eda354c6a90c6a21b47eccfcd222e0a4c7ef4fcd850609f47e04fbb850609f47dd4fc99fb20a4c889461d8c3a3efe1b38ce1821a0cba436c7bb04ea212eb8c87e88d5309d400087bb0fd20f943e5876b0c7202e4b8c87430501189e1b88001277e1e243c2854d0a7e1eec3f4930307ca4f3cafe93570d321a7c35587cf0f96170c2e0876f0c4e1a3c67086a9065e006400586008e0b1c14141829322291c167ee827d1f7d180630083128d531dbc67083f7109613f435491cf06620f2443688e70e0a471c8ac82cb22f91c1630b87050d75212e13a884a99c349f46704fc3814e3fec14c828322f9338618984fd03ee10c423c92770d53470c8aa82cb22f1189e9df878526061eec3f493cf0d3e1f3c2e187cb0ede17042cd93572bfa0dc4000854d0aa214fc1f283f7060e13f405c84070c4e4a741ae825104a612040c09277014e3fcc14c91ca8c4f101c05c86ab0d3e1aa41fb8ce10c4e0a041af8fc90256029a313c0b909fa1aac34f835b065e006491881bb038e060403f92771f9a219405c97291f863ffc1b786269f9b33dc6768cf11a1e33bc6798ceb0ab654127e4c3f705020d7c05381bd024a036ca7f4ce187ee004c1978281014e06f403a80db00c50dc600093bf0a9a14fc3dd87e907ca338437186ed0d3e1aac1b887cf2de24b042e08007002201544f780bb080a13f4126824709020a0493b8d0f1fe533869df93cf0f764efc29f80dd0fd20f94ad887890f0a101410996f10496001c0098ce1065e1872670c407277e154429f930328aa5ab409c859b030206ec0e3484b81720c4cb4942978012006409a408f800e004c09a400186361eec3f4800110961eec14b8001277e1e143f487cf0f9617043b580b9011e343c4e189c719da33ccafe935709ca13f480b408fae5200043dd87cf07ca4efc3f482972776023c3e585c106361dac05c8ce10b361e142a88fc303b656c41b881bb2c7e101c20281c7048e09341af96f12cfe005c91195fd09fe49dc80a82951f753f0e7e682851f85214e2b084e32cc10dc63c48212811f1eec14b8001277e1fa41f28853011e1f2c3b58ce106e2189e05c8cd92e520b2c7ef408f80021eec3f4869f257a1eec3f4869f052e000418d808f2c7e189a047d3bf00021eec3f4869f011e214c1b8930307ca5c647e48cd9231609f489f4fc986e231fc4fb89fb1afa524c3308d7a9b3f1c549714d998e321b32670c1dd0d563384137485380021eec3f488532e3202e443280b92016343e5ae80ad19d92196432918305064022432c28505323f5a425c4050d3e1c6442548538f761fa420287190d3e0c6c000884b852e0c4c313c6cd0c3b07d43b583608be75bac41a45ef82ea02020ead17104fa446a047c6352e2207fa01ac03505120a3c89b4035a2360a548d140038c6a07fa000c7bb011e1f3c000829f080900061f293bf0f0a1e243dd808f0f9e0a5c4f785ef26061b2497187cd134e1b2c3b687e90d3e5c44218827506620fdc00080032296) (q (ReplayFast.packedGroup 6 0x2d4410d8ead1d5e089411e8ea9107e394a6c8c21b043a08c41198ebd107e3962668c21b16a23aec41f8e569967015410a4c8380aa08425c4c21b1dce3bd411e823f044a398c7848ec5107f01541e3c64b04290aee15d85cf0ba633446c842bb9e860aec0528275066207b4ac28307055a32cc5c48e8d078e0b2478743c79d6e320c41f886b078e038472b43c787ee0f1c0cb8e991d2205d46c64b8981362e227e1c1850fbd34ae2e88d2b1f7b0f8464e4fb79f2e3a0416e8ed09f2f0b4c1688e8a995315242a5838906460c949504b898b9e174c5c48ca904b136362e685d3038d32ce6c68cb304b53d0e6578ea69e770f641e98c189d471c2477e4e6b842a005c30a420f8046083c1c54e6987e20e2270bc24b1b270154671c651042932be2e685d303951c262e885d307ae0f5461d42bb9b260aec2e785d301ce364223ac04f04110aee70b8d9305c60aec23a82af1b42173c2e8870924de32bc74082b91cfd32be15e8cae8e133b4415e8e8a88eb385c6c98475054a39d43848e4e97c332cc73447098b9e17442e9926f1cd20b04732809b195111d670b8d9305c60aec2e785cd056e02546718e611e1639ac7458be10dfa1c1c3848f0708ea3c025f0c2c11d860b8c2e785d3019203345f0824f0e563162735c5cf0ba632a223ac47509fd387e2e785d10ded385e6c985cf0ba60b246c84da18b9e174c06d4d939dce364c14e8e789b273b9c6c98efd0b9e17442e98d9f0616100406d8ea31daa0b547464d9f8ba2174c1f84d938576364c6cf829f053a17446d08e17193a0f54ac28db49c2f0f846d0c5d10ba630ec5ed83d72b0a30aa6cfcd931cd6025437c8ee305b23aec5c482dd1d05364e76a82d11b25366e2e785d10e321bda6c9c5cf0ba6364606d8e8c9b1b173c2e887150ded34ce2e885d32d1932ce2e785d10d5632ca698c5cf0ba21aac32286fa85770aec1508e789a4306242db8198857739e40f68cd1054e0aec2e785d301b63a0a649c8c314d50aee6908ed5057634c21a6c767069929ae2ab962e857707b42e88c9d03da173464b82ab03da0aec2e78a6b0a6a068c93f88c31926149c26c832094d7173c64984d90b3e164c3e887610eda326c64a85610b6629ac2c7932a9a6307b4695c5d317b5348615e8ed499a3173c2e98cb797b6032c6494cb38ca21bea657c2c11d7132a602880d6990b19449544c83805a07925c4c5cf0ba6026c02d80de96a32d447768ed9046a3aba5a9c57d0f612d465a88ee104723ab25a8c231047e3aca1bac3e117e10dce1ba853506e507a61b0851906bd00a601481e8969f1a9414f92ca969311ac94c4a6b81961364a6a81a094cf1b843ed4a5d8db6135c2564a5b8aee070c0bf4a598e7a0caa504c0372df528165028e1b09a638aa503c4e309ae13a470b4a05899a137470f4a018a0212fa4f8d09b227a0d248ec49d18ade170c3af936c939f1ba422184be869b15f4097834d0a41272e26896049377145c929944c9373157c26985d8936f042c04c8022936b157c19049a98c2e4ac24d3c5250a6617649a9819e9347159432f95c492e7564c2544853923a247c452936b095214942ec4471ad6609b21aac6810f5d0d363c181510f5e06041a5c03d0c5a11c421642818d4a18d415186cc8177198432f8ca4816f0a84b32400187ca4c0c3dd93bf0f0a000405b834d0bfe0074010860d001e0d2c3e787cb0b8617043b783552c7e101418580bb03fe09bc197828106bd0d569df930306961f2c05b834d0f761f3c3a385c1002e1e243b883e506aa085c8dd85b1001e007405a89a710a6282452e8973169e26ea429c01d001e02d44d189a91372251c42989b49347007400780b51346281c50089530cc22e224d1c01d001e02d47c683a114b6268c4b749a794ce29a450289b70cc20e84103915e86ab4efc3c2834b016e0d343dd87cf0b86003c3068021003a00041f283f713de02ec203826f065e3f0c05b834d00420f949df87850f760d2c3e785c313de183400e840504de0cbc3c487e90dea003c05d85c10b36104c20b8017000215342a8973301aa1304280922300fe094c92e82818502044c4e6894b139e5afc4e8434b816e0d3430685ff13961b344f793030f761fa49df87891b3e0d5405b834d0bfe18344e586cd0aa2166c4d397330f8e17042e18413082e007400b80010f0a153429f83e50dea101406a84c10a0211fc20381750695269e1aa85c3016e0d34007860d003a17fc3dd87e907ee101c4d386cd0176029c38c963f04de07fcb4949a786aa170c05b834d0042003c09a87c700024efc3c487850f761fa498183e5069610122f9c11b281d0d2e01085ff060e0aa41b3832f208e0d2c4f84355a77e14fc1aa97370ba202dc1a684170a8a1eec2d781870d66003c306801d0bfe005c3f486cf0f12153498183e5080e10140de82e30e3202d436689ef042e367c37a80d5098213242f98a0714d6296c4b789b90742268e05682071f8d17ce00e800f016a17cc4368a0514b225b44db80ad0cc20e8480045f39412268c2f993b086ab02dc1a693bf001e183401085ff0f0a4c0c1f2832f06aa583c4e586cd134e04d41af49cb8f761fa438c840486ab02dc1a693bf0f7618349dd835490db15844368320935b23c4464486dadd6232230ec5c3086102de9df87890f761fa4981861d016e46ec38e84048c3b) (ReplayFast.packedGroup 6 0x25f60a2897ca02b15a4a1d50098ad2547a800c55f27513fde2b492e69feb052499d4fe98ab24cc2465c55911953a362af94d68f3f15a43cf4a078d4a3a32502ca07140917be01c85ee9fa71deca524a178b66285a7e5c4732ce93f26b4587d52d053f162b4946c9f7715a4a944ecd8ba23b3228cc6370a313ede0a69732816f025405b4f9780763fda7a1c09b04d53c362ba94429e170564abc48f98ba223e2784c29f11a93c1e2ab85b32a0d399e2b58e669e0b15dcb9b45e9838217a277fc35d2d213bd62e0951c9de315b4a054eefa4d2537425b84bd0c9e13dc37a4a5b82a2296a776c6d72dc61f6a774c4c509861114b6d4ee38bae13a4770c8c911e21c4a76cc1c326f51fa63c4878526ea4d5c3f44ed18a0a4afa254c4d3086a12a22efc07f0bbd1e7e3ba83a30f3d3ad627284a31d6a29aa767c06d2a453b3628384150afa1dfc2a943fba19e0fe41fd90cc9d971d843e54ec9842a0e2a44ec4cf11393b1e2b585bf26d93b0e3bf8b529d5f1bcc26348cd84a207fa3a1c5ad0f9d08ce3a18eaf119a44241198f469d83104c20a857b08fd3af67dd8fc89d7714d40cf4eb9861a1a1c1304eb7861a10320f0c1e1052a1c1274bc78b1d2d3ad644d88c89d67105c20a962c9d5f1d0c7a9911d0442453a756c413082a4f22755c57d28f13aa612988c09d4f094c72f4ea18ade147274cc57d0a0e10543c18e9782a2154a748c15907193a3614f86cc9d1707b418382629cff1d8473ec57d288539ee15487ca94cb28f420d8a4094bf297c52a841b14c939d61da96e49ce707b41b04e6d8ee65962735c4f32705399e2df851c9ccb02ac0568bf68a3314642174e638cea566a72ac5750efe586a689c577261d2ff62e785cd0ba62ff40678d1299ff06249914cfd8b9e173467e8d1309aa33fa67ec4d909d633f2727c5dd26a606826f7c839124254b26d0c773028254f46c9c5810b1e4e2a6c8c70918dd34ae3198430980737dc2708dee8e133adc1448ee6864b32bc0f58e8119d20aec74c832504f20a3c74b82711d410c9674c828d1ccd0b6603280fe8577173c2e882d91b261c246d082bb061a1bdc7db42bb9b260b641e682bb1cc636840ed85490a960e241928c031a56393c72882d11d923aac11b8e8d0472395476692eb1b21393e6c982d9079a07ac15d8e631b4239947db4d9bad0635fa6c9cd931b36367c20085cf0ba6036c73d4d9b8b9e174c06d8e869b27364c16c81eb1b3639ac16a8ecb1c9e367a6cdcd9305b2366c7394e6b9da20b34141827d050a3b0c73a8eb51e16091c0014d9385b23a040f58ce91b263c3c16a8ed49b27173c2e886f7061a1c746378d931cd60b34764822d1d99364e7368d93188539ae7628e658b9e174432882150df6001c73542d983d6235416c4be184a607fa16ccf0d1b423a4460181eb05320a545f08e7d1cca4a5c9798e7f05b23a2a5f0c2dd05ae3a9c9798be09d4f3ad494b8ec29d233a4477e4c0383d617442e98ea706ea300a753c1eb0ba25972751c26b04da00247354e918ba2174c753840107e13a3613e82951d9d3a26301826e9d0b0ffc98287dc9d07486c1ff4e8187ee17442e983f11d4539ce76a82851e1939b67368e731d66087c7604e73845a08e47544e6d9d7a3bb41118eae800701040014e6b8bf607fa730c09504d5397e3178e5b808207fa72cc64b0425395e39b831c9b23192c3148e6a9a6718bc12a8d31807607fa10bc24f042d310e6c88c431d5d32a61be83609887396411d8eec987b180c3664b899886106c61e48e791ce3b64756821f1d75239e4738ea904623af2473c225043a3aba10bc64b00aa085a15dc5d10ba65a0c6998d7e83d70aec0f582e3171121060a0948083d707ac6cf81eb0e123bf2358c84111ce1aea24bc651042507ae7738d3103b6368415d821b0662173c2d0859d0ba20c2c37b81eb092e396c7788eb503ee0a9c35880a31e0e090c73080550422085404086070046049408846b18576086c3258215002e004400382130b9e174437b81db0b3e16740fc82a90d1e1ac49ae8e6b1cae32a272dcda11a620cc415d81eb0b9e174418586f71cb63a047cb8e8c9cb70cc415d8d3103d60b7416a8ecb1c9f100474b449786620aec0f585cf0ba20c2c37b81e11ca2125c7278e5b04720b547664e4f8576173c2e8830b0dee125c10d864b042a015472782371cb70b547644e4f85aa395224bc21b092e3bc20f5c5cf0ba20c2c37b821b04ea0a6c14f829d03d63bc475a8497847208dc783883f1cc107ae75b85cf0b9a393c7778e6d0d36188c01681eb1082239c35e849709fa3ba2727c21b0b9e173411c82371c9e015410a864b1ce63c14016869b0c4607ac42088e70d7a125c27e8efe9c9f173c2e68e4f1cbe00b434d862303d6210447386bd092e13f472d4e5184363a1473e8239046e3a2441f8e509a63368415d85cf0ba234c418586f71d053a3673d84011d0d3a0e7418e8d1d163b0c1668ed09d1b3a3416d82cf1d013a3673f82d51d713a0e14d8e831d8a0b6c742821f1cf93a0e7618ef1043e3ad2698cda105763a0c76c8ebb045a3b8416d82cd1dc634c47634e638a92152c1c64e5d80b6084272bc59f0ba2174caa583f48e131c242e885d31856394e1f08db49b23364412182371d65364672e82391ca5334601c808496a32d4472b8d911db2087c11b8cd09caf))) (q (ReplayFast.packedGroup 6 0x17fc01157ad89d603fabd5c3d528815ea60899642a1fb43f4bd3d0f70f2e439abd2caf915ee5e8e2718af083d3077c0f457a181b640ba453c6db114d5e7e1da90e6af3b016c06a579badaa02d2025c42726f25b54b7a804a8bc7178c37584f50b2e166425f854d0fc956e626595b8af33214442a561f85e6587abcbc5770bcd25ce2c5843509a625cab30c5612cc1229e38888a7095d5e561ea82f527b9555e2949556af270f540d0579187aa4f0abc7c18907aa067aa6cc4df29b15e361ce83a9076a2b2abc5c3b3225153de26694f6a387197c3ba91c2af13205445954d98b72106c32f94d8af0f323c3308dbaaf0b3fc47aa80e120895c1603f9704af071e34a53555b8196121caad578187660e74643577fa6f20602bbec633085153662b294d8aef70544bbcc07f24b95dde3b5875b0c295dd62b285b90836144c3cb8456aee7247445295ecaee313d4a6e5757887a13c42b992d708f218dcbab87d0abd7156caf5576f8cb21d1c3cc543189be50c2bb6c5732ecf13c42f255e581965794af65761a5325d84216555b8346556cbb354d98a2622c492b926b12065362626cc4d0f39124e3578492aed71344925576985e603ea062c0c50fdd5d9e26884aaabdb138424395ecaecb197c7e252d18ad64b42bb1c573087a13c423d57618c660ababafc3af074634a2baec80b01f945ee27382f722f5577621995dcaccf16e432f96671196495c298890327555d6e2b596d52b8d5cde4499736aeb3163ca9f52d789e210f42b992d723955d5e319862908f15d5632f8d48aea721d41ff5547876a15a43b983d92a8d5d4632c825ea38f0ed40a091c6ae9f139c05786b90941223e94080fa90832104447881e8bc71bac27a96230bc61792ba3c5cb2e8d5d369ab87e4ae971b6c83157498f161f92ba3c487019613448e2819d0a56221c41857458eea0e743ce57438c521a32ba0c76926e1471e17991c6ae7f0b948cf48b9a4fe4d1445c573d8eea15a4438887510b622dc9bf837724420d040b4573b8cbe137c38857398f765abab9bc7cf0f9a1d6491257358082522a898c34f22615cce2d184c6ae5f08642218651098d5c862ff86070d1d5c5e30386110f1e455a95cc2592572098a757c607082a183420b8eaeae230fd4203570d83360fd29f8c55b27e15bc61ed8da2adc7014406a56db871a0e143c3832c83d307640f456cf80de2aaab59c30708195ac69a287dcad5b11ac23482632b2f0124acb569d885610a494c803d0c5a098ab4bc7170fc95a4620d8af4ad1b01b479c568b81123ce2b3ac84b085159a698d91baaccb50ac07e565f808a0802aa3c79d120249fc9a2954728bd59760358840acb307b41b34fbf9f7e0d82b17c09101a958b6086832ca3830cf48e0561b8f1a1e1c91255338cbe54cab07ceff25323b1ab02c1412a79574e108821300be4bc2ae3c56b25a253ec73355bf920256c69a28fd2ab370284139457f8bfa5a72251c1d903ba0ab224fc49f0afe128aac5cde307be35e2ac2c33b238155e624785aea57f1db495f519186764642a99c2f725353fde03586611fed54b60f69584a9c311a4a7055298c6a0802a8fc6a504e55456185840caa0f0144040546da8da2b5c1d68aac82ab0e141c6815506594af612d92bd04c5541631b8043086153fe3c587eaa9e7467c8ef870323b5214e24384cd0dc2214c3ee54ef899a5c0aa6bc635040553561779044a94b035402894a8a91718e4100548187c2378aa36c3af076e31eaa33d27f093517de1bb837b063a190c2fb54218dd65082a31d1750512445aa2ad37f2029512e3dd87ce88e30abc3df8470a877173c21e8ed0a86f10d48e2542191f25b3c2d4848f0cf654caa05c06d1ae14f4e21f8656a7930c2c20253a98cb21dc43cc46c18d82185294ac53f25290dc61b8872aa7171d1cb51538381920ba407d533b8dd61eec3f294930f9d4cc61e68000a65715842ed88c7116e4dfcaac530788fe562c23e5125887a4492979c7752ba54b9e20d91f2a5c7015404252cb89ba106ca8a85d8a583130c263843d0a01422e1d7908aa57f4dc42b694eea57b015410c52b189ca5c0a950c1d906bd4a763a68516884b15b4212528d8b1e0682937c3d11afd3cee79d8c3aa2f71b6c91888a70e1d422e845853522f5494e17a87730db20f5c74252318db65ada8f0c007001203528e5c57309e24cd28e3c0c907aa4c1c0d1517787b245dc2948c4ea38b121c065819d2ab612aa8e1d44b0f4146f61ff942106ed45f62c095c6a2f716e4a3151798f1a110c93451778ee60f641ff93dd10e2163c48a48b9aa5e163ca2f46b78d6e1ad445c51698ad20ed43d048418ad221028b2d11f04fa45ca8adc7750ee6362a8acc1ed04b1455e20a85070aa5455635c870ea2a7174428285c30f76483a8a5d2e30c5230f27f7cfef0a223e428a4c53f2b7d018e0a78062a26b077c0ed838aa2571514284832d0715449e8f090950a22475a220c44100c54496240847b0c5a10c2889c57b02fd443e2ad93d292d325a44b58022915b254c4a880228fef5adc45387108f4722b422b45f78fee17da3cdc79b0a4e1e8a7f4c4df0cbe3fa2881c7dd27825ada87fc1b70372166cb4b50cf8ae613c42f3508b8ad20474b34507b8dae133c38750738b924d1445a85872a5d41362dc9666a08f16dcb244f8d8eea3e32687d7291a1d) (q (ReplayFast.packedGroup 6 0x1dd469a45d78ac2197c2eb93090f314dde0de814d0efe4dda4dbc57d00a3060c0bf8051007226dabd7c1d92f5e0802c57c03b0c5e080263dcd2f040e31eac56c50b0a0a04e2c55d1af0f2e46e2b84c73d06514f9e2e1970927ce1f22c54c35d2cbd626e04d82728523626c148445b8a5214cc22d58a780de13847b641618ace14cc0b0845a809715b40254e9f9d3a3a7c2d758a58ac20c82c51c89f268a61fac50c569076a1e72be6c1132f99627e1f18406b13b081c170583d8f021df430a9313307944be37595a2a233446489782292209626e144829505263faa224d2f1089162663dd9366b12f0fdcbc68ada86f71dec1bd58958d5a09b2c49c5b509ca1772c48c48709a20334256988fa89e505ac46c5c30f761f22c45c10b026562261eb94e4b10f0fb4c3d4ecf89da3b3ac42c07f2395601e2759806b1070f3c9ad588189ca569424d44a78a56129c44347ed8f161fb2c3fc4af095a14c4aa4587d8fba4f042584e858dc20f5c1798e84af7f068c0d085330a6a16342c784b127821f7aaf1c48709a2032c2de80ad03120674bdf8831106a225c40895e2b0f705340df81b8b0f3114c21058478546535a849d8471fa541d6849835120e961de2be8151295e4d343c1947326224b4c12b883f071561d608d808a828705040a158738b6e176a297c3d90a5d61c61e681a0a26b05443c19134b0df1a14a39586d87d64c0a297d34524fe14bac00c1a3034214a4c00558d913e49fcac6563985fe58e2b83c8352e0e229429284aea4df005400d80d4a463133c9184f3ba4de3ceab3bc5572ced605e2ab9816a09b1564826559b8d5e566a684c3a31a114e762b3939c937716ec4dd55598ad25562afdc5c32bf55b9e26a96e6aa1f132ca87415782a6055aae2c5652b894a162ac9284abef1564afb488b8996222ac35c6730f5161962b79864b0d31a2c23f528d918603161f0928c8183030406258658ebe4c42a60c53d2981612e1ec86d71d7558ce0a4984a99271364c328c92a51b49fc9469632b0cf0f441ec8d9ca51b032494657bf81965efc2565545aa8a617ac32c4d929e914be0d081a30b1e14bac31c4eb13693aee93f93450fb61f742c78ebaaa530acca9482acac674d1493f83e10a5e58cac30c7810f61617e46185dca6a7126c9a985dc994701b4651585d8ce61ec2c2dd38102cd410e34382629f0b3e140769042b0b30e641ff48bd917a1d3a776c7dd0a623bb2c2bd5930955615635386f2b0a70e7c48258518af21ebac21c06b3085613e2779600906f4dac41b96cd0b06517ac26c56302820f7c3bd96491b26160c91a584b8ef648d2a64c78306c21eac3d6862f0a8215e41c594c927496126342847cb08f570c48f521180e24842c22c62129d1610e1cf816c9feb032c7fa584187c2299ac1fc017003a105406a84c0b07b19e43d554f5913e49fc06581a3034214cca7a583b8282068ac1cc20507194a762b0929caebf5d7c567839715c15eee2b097bab06f0ea41da8ad2b06b0ea41da8adca3af475c22991daaed30324bb4583180fe1a24b64467b8cf660c2b64c57b2d920602c19c0e11ec560c63378614b05f0e741e883feb05b15eca4856418a0e5902c15c28322e960a62779813b026247ac13c17504c160966df977b1939608e2778320b043029416c56b1ad62230a37ac64f0de939a60a88e68ab9336c4ae48c8cb03f4d8404252a183be4a82c0ec07724b9606e3a692f2a53b16cc94e5819876a2b7ac0bc5b30a2560563da87d0b0274dac190558f913e49fc2c7858b2b1d604624d8d7eb01f0f84a72558d81965632c06c3b72251602e17e91549d1701947455363a6c61172c04c0c91d9d601e03680fcb00b019499c5803a8ce230ac00c5830bb15ffe24380cb2b1d5c1e41a927f114a230cb8353d58e9a50649ea879a905f20bc2ec4ee38cbe3b8a926c5b7249a3482af4d5e90a2d5ff62a3814f27455fee178929aaff3110c2a94cdb99b64872bfbc04708f5214e2da8852afeb15c4ae855958a7e5652a37c66128dd4ff63ba83a127f95fce08d8516afe3046c6a757ef801a007c09957ed82264ad2bf5c3af21cd5fa69b885230ada4a623f4c7e90fcd5f9e2d9811d0e9a4caaac3c7712b0d5d0e27484e31bd5079e31181e68d631ac40f3522fa6365d0c91787c8afcb0e741da8ae68a33011c28c57e389924a0aa68c4e90aca170ca6848e389d2238abf0c4e906415eee48097bb1215238e46189b490d721ac47157df82a20fbaa17c65f285d5f7628e94fb26e152263b99488afb70ecc8735691ad222bc2becc2cd21915f5e2b0887110f25eee9a2936b2f755f560ef81db071d5f4e9a988dca4df0f6493757d1860219848bb49ad935a1c42be7c76d25a15f363a392d08883082c22057cb8cc20c0438857c9909610c29f6c76d27d94afe2e192beaf1f0504bc757c7832e3ec2be2c8b725e55f0e1f081a088b310d42658458a7fb05241ed93fc90bb05241ed885d27615f0601f8134af7f22a441c819caf7b0e8c87356b7899a033cb5b56678e8e1482abbc4872aed48f60a0923d0339137e26f9666ab5f1594ad750df87e6437a489c0ad0836244abddd67d2a5d4b1696294bca7bb01ec095817a8f670f440a493dc8ea321643d98750917b22f447b57b987e243aabdbc1892f6b0f54af057b3a50203f2447c88f03415ec617980fcaf5f) (ReplayFast.packedGroup 6 0x13c320822f0411395e12693a4910b041472b4809910a2024039597780e6201c404887f117e108435c8668a147428c14290aaa1870a5413e90c2919b00ec4665975807a57e2145c2830526428a13bc28b1f4209dc7ce428b851609ec851597384ea02e2c2cc2ff30b121060a08569076a197c276806d10824ef2cb8c0ab200d65be03683b509da197c1ff8875111a4dfccb6c45b27795cf60a2973cb2d706fc9bd5969828a342275dc3d91d7561fe41c8921106a229406586d730fd659e2b984f12cb6573aaaac5792aa965962bc87832c1101a62b68088800b01a400259639e1616b4ab3596180da135407b5503aa06154acafc4ed2c420324405880f24fe223422d81a2a4bf1e0c2be947324be1eb2caec0c510165882cadc77f28861eecad187550f621f3c34f8e62834b05243bd83df0349656621a84d5095d542637095088963162c25859579b2a58e2c3ec6e1086a121cc3e59558ee612a2ca9d3852835647e179839d2a975f5c1ff55498f7a552a4dcc2e9323d12a64dc86e11186227c9a29549095165461ce83cf329f0bcc9fc594d82361452ca5c5c327261d7c4e887c9008e57e2ca4c3d928815ac6b58938eafe716ecbf9541fa83e05924ddc11b0aba26eaca3c0ad2bae202c4e557678b7e15acbb35945806e020cca1c0110169650620c957cb27f16ec08d8198b27b1dfc966593b811e54eac9cc2ff01f964de34096ceaf6316f4056976aaa6b0334bd84161aa6a044c0b281670f2e0582c9ac5c30b5d572ec4984e52b9564ce2bb85c10bca1d7c4e89393025a64c6a7087aab25f4894765592d8f021df4912545985f25162c95c07b030164a606497c2b24f044ca2659258be21772c91d7b525025da2c90d5d71049647e05580feabc30f34af057ad80da5eb2ba9d37f2ea5204e4098878b23b18b43d4591b8af25242240c5790901646625c86f69f7b3ef45ed549d829a5272c54c6393151645e2a984670305623e0ef81db070961e630d9878a0bb121cc4784aa9e4f3c9c82e59158ee61f72793cf2708a6416ac89d16705b641829d3c3e1274e0614af7591180fe496ac87c14b024a4d52c86c3b1023601c4aa748899112176a3a6c74d075e4fc2c85c76d0b865f3c76387cb0f9a04c431987bf085a4f1c36648e18cc22382c84c0e102cd272676587ab081a1acc4e45907b2062fc2c82c11325a1640e0c487b2b2030f446be4015802a006c06c58ff9816106c60858fd8a120cb2c7dc41b1b79334602a8cd0914f033445341a5adce0692c7cc09d01b163de7d180e11e6563d61ea83cf18313a5e2e88e96b03f053c996427fa14a42f413f8fa28deb154c35386f4affb052cbfe510f8ee6443ac02c0ad289a03d4b2ec1133009523633083b72cb9499ea57815126aa00e43c185770b9a499cadb948d0b2a607a323d8952e321f92217c6472cf2117c217856f0d294b86348868f0f064b82c79c56f0b865b3a98cc71d263163c60c881b2b1d70d74c7558ef80160cbab34c3e3065d44c63dd9668a0eb41d41a99130b1db094c9cb528588364a12c75c40d02f60c341858d3093ab1b144ea58e98dca573ac73c68303ea097ac72cb530c5639f225ec57d0efe05342e981bf27b616542cc859b0aa6568425e81b28ea706fc3a958e38afa5822ba6c1af01b51f4e3dd85c131321f3c3e9875b29265d32c70c7730bad637e3c18388b1bb05441c458db87ba475242ec3a110b9636627185dcb1af47541a18345227662a484b58d58aea1704765876120de5b3ac69c3cd2a5d634601d8080b19f14fc02849b7936e06e2c66d4930e325332c65cefb2ba6458aa02c57d280956c6ad888c2b18b1b2476548878ee66222258c531096114ae4188835110e229429584b0afa30eccbe8587b873a620ab43c2f52d0d52760df8577318a61eaa14c1bf0aee05642e6878b07d23c2ca4e987b25f2169c2f38553096e50a2c64c3b524a5631e0308214a6334c643e095a0b18b01440da58c3919e21ecc4152eba95e4d340a8857d0efe1eeca2195a128e61d543ae92d30c8a18541c5824f25d55b6636c8ebaad9f1f343d587ad0c8e224a0b4c145074605a2b26d36b11b943569bc97dca17f16fc9bc95c6a0df1d94816c6290f55409e81390cd04f20a3c146902ca04f409c854829504fa0a4c816d0e3217e09c47d25027a04e3e941418299217e23548715027808240b40ff8247216a54842369027059a42fa816c5fb0c6a438c1428299217e59347d24ca38efe1faa586cb0d20d60d1c8374b0d868a0d4c87244238c4a108a441c88300d6328a441d6cf16191d4e2bb85ec8847144421188830ea5408e13a826a85930b2486a96d920590b2681182c905b642ca811d0250586408a049c0b3012606cac60c01100120202382c70505320a147d9431f86da0c7ac5fd6fd141211eac5ec1590fda62ee2d681baacd70e6cb3553bd8ace4ef2b45c06d2d155ffe1f38000aa9f553c82655d7913e49fc0c497fea0f305fcaeb817a824704140914339867241e419d912c86730d3c19c908ea41b10fc23f435b86b64832c5cc5790aea1402902c01300320362381c7030e0e48125dcc5b30b6a16dc5dc58b78312589ac5ac2af0fa21efc139571b8ac25c6ab8ec1890ac216dcb8e58b38ac2544a727c1891c9d62c627280af1087624c2f8cd9501f50c7e421885108ea17c418f53098ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x500e18a955ca55f0c141e98eed28052a2eb3286fd255e2a2c7828ce916620c1473280b92a930c547f852afa1fe663c957522fa45e476aa1cd345311120063ba839d060a4eac400982e9593032481748b9a8722daa323c3ef1e7643aa15ec5c111722b2467c87bb0f16191c97697492a92576c2f593d90579576e45c8cf915925524aed87bb25da0f940e255db8b821eec3c585770bca5a5c3e7554999ea0f943dd92ed2e922fc467487910b820bd4aa4844b0cbe48bc18a91aea45f1eec9175549b37a07142bb85e5062a4f64aed4ac99592670c69299d91e0a5522cecd9c31a4a15d4a3c8cd716d60f0467459c399ee1eecba4878b0b823bd4c4c87cf0eba5a5c29d4ac9a92a34945b5931f0aea1e0ca3c81c1037e335c674831915920e9cce482f333770c548cf598d8aea51e2c3ed36126f20202be6c11302364b44678579f80da197c27693ab1212242c93592e532d95b9ec8599ba99a7334c66595e319991d3608c85bb0e99569e2f594dd3375552698f98653375469610f919692f302e46758ced1a1e25e46784bf98eb6552245cc5c111724694ad394512dce3c142bb942519d2179427a80db07ae1dcc5fc8b3116be2d845b180c930f92fe605c84c917f20624687992297f339945fc975d819a3e22b73c8b91571569ead38ab8ad0f0614c9455a796ba3c1467485770b82569c0df99bd0bce1324b438cf4ab4f3c146748bf10ee60624c9488391242622467a51a59172469467b8f0519d205442bb85cd1dea1e0c7558b5332661eb4ad3945130aa1c9c637831916c2577c1768b6516be106c8d555a799d20c543ea82f31dca154c8d091b70db22d9c1e08cd2a34b2b1c98f91a507ee619405351a5958e4c7c5398ce9063207141799855158a1b648d2490189da5a1a45cc9011171347e37b91b699df5fccca688bd8c4a22f2480ccef02be670c67785c1337a4c7cbcf82f31a3e13242f548b999de057c67489013216029c20399bd263e0f3445c4edb876e3d7268fcc0101920314036975c91732fc40a088b91a3e2da408d80c510324e6a45cc141117220646788b5d02364e6a480cce902be3b6c053998f30ca0f84b7387731172240440c95a70ad250fcbe6879cadcf2da466a818902320314412944d1a193b6e9bd815f2dce6632677ccef19d20704c4f4cef9db633d41fb8b5d063233bcc2a8cf699df0bcca288ceb00da0f5c3b983b51d0a0ffc67788752ee24dfc678811b02c961562ba95b58f0656d287fc0b91a1e3ec215ec5c10bd6432481782d5057a43ec38f90d69db73b6c87f985519d143fe0e083e321fd615636c86fd05ea63248d2c3f702b21f542e6831519ee3bd42ba8783236e3b942a991a1896a1bda76dc6d90dfa05643ea85c10b9a46842648ef533b233a41eb82f5319213b4cde8d03035e06a42b983151db64694bc19854ad0f0f5cb4351a18db21bf43ea99d919d20f5c17a99db035e0c548f799192341676e18a90d6b3b317040e085eb33af646487d59d58012080abd8c4192f61674e0978520a67b3aec99e59d1873a640ace7c561276567360649512b397052442f837ab39315d4ada57bf89b65eface3c0ad3245671638787b70f72237a776d345113e1b5c26d8eecb3870fdc0e2594789a2651ac83cbff17de0c14c83505d81960c14af1853320b95efe1ec97beb0ff2254250510f8752443abdfc6d730fe032cbdf59c18ef61f72cdfc7731d0966f66758573290d663609b9070b3070504af1550f8ef60f74a8756e7b31a660a0d2c559019606922c4d6e70ff61624ac459b5b36a1eaac90c18932425132cddc1c507ee029ab1dc2e32c754e6e2b3939aa9ff0fa4a7f55738196135421a81412ae64ef2cdcd6f52d1d55ae2b3806d2ad559965ff945117e9550e0a29664a55b0ed4c3a454d8a9a1df4aa14449a55a11223d1c5590836132c21a87a2b36f0e6ca2d5789823601b48269789259166a60c480c9335166d6a6e92d11d8e011ca70483f8f06154a39ec38b049f093c41f435b8e7a0d6acd9c7810cda1ec2c29c7810efa614a911c551244601fc3fe925cb0a71cccb068730a16b0514c2947c98b8614144e8875f27261eac97d84130c5a011cbf785490f021df4c45861511261f225f0cce1065e0d9c0058be09d533aa41b04f359e6a320c85a59b18ec25952cd5c76133554f169e290d8b35f18143c6832d0711558601c9560b35b170c2b7875f273d66aeb2a840cb10316d4c40482f8b6e06244175879805661e2cd4c2f7015a223ac46c76d3119669e00b802102ba455acd2c56f0f61668e0368435019a135407e944f095d08d68af8235229966860ce88c3333f14a42ec482380e2208a445c41b111566762e884972ba61694ad0599b808e10aab1cd4f5101658e2c3ac1890aba61d2cc1d98316b166662b1897cb32f158cc21c14530851e2610984970f1253320c9c01d0042064cb20599589e6573acc9c747313166462729600a53b047494e490fae2a5cc43e544278ada4db49b88427121d663608c998cb31f07045f8416ba64a05aacc6c11b199d662e0c4808ab31307149bd54978b861eeca4b598789ee5372cc2c43520b9599603693bd05e60334b325983823a04645b25981a70259aacbfc2f332fb1b84c4847c98d421f226ccc69f1b3165ee26086fab2f315c49b653a58d660c7e13a80b9050d0416082831e8413) (q (ReplayFast.packedGroup 6 0x26c4665830327fe28dab39c57908fd599608d895aaca3104c53589d1143d417e2ea8a1b09b2112c27f8a2b1436007400b80d92de6417ab04c3cd2bdd576e06797c2a4930fe492455bf87364922ad6c11b2cd5294605a8a50ab571b3ccac55a780d664e2ad2d7072b1a6682ab5c8c331492d661db8b58aacb15ec209841508f211ec03f972099a71744669555d814a64faaa4c0ad327d334ebff8cd2a86f15b4a01c5c30826003c01094370a393cde79b83e71f6d3cde9a8940294a3003c00b80830826008400e937b026a29444b18969083601b479b4a51aa924ccc5285549823602b47c551478d921caa172c20705ca451aa44c39d07fd50dea1b936ca8cf104c00780211cce3b1ca1bc76d0265500e0a6971692d7104ca6e91f3083625aa9efc0cb20c1204e40983fea597132c24384352b594a3e28384150ae23a5a928ce671dfe3b1a914c3e93179473e1f492ed02b262ea894c06d225215e451c512988261054032806d30d228e287fc5792c11430e2ab92caa0a7104c007860d003a17fc4e88ecb0ec26314b39956d0f5666ac13781ff0e423af405347059436183400e8607002e033437086fb01b20864382504b918653ba382d04b20a60db481d41e183c21c12851d5a52bdd3c4e20989d11331342e685896d0b76298a691c23d0456454268ec1412e8d342e2db85b31a21332e0a68ecc903f1dfc6858cca88b3003c010801d002e22b44b4896712c605141cd855d277a01b420d881f24d6116268cc4f71d59345e2e08d158aea5182531c41313a2298a688c413001e008400e801713a225a2686c3e92605342e98181ad263d3426209800f0042399c76387670265341e1eb952e99f715bc3c1915699bb15bc3b3852099af62240c297b4999f1d9c6674cd58ae21472669c7bb0325333e2b899d2999717342ba915699930954c574bffa186428a5fdc3e7080d2fb63c185d302b2455a5b5c5a50b3e154a34dc5930b2a59e2014c69b0c461aec947802896cf17c42ec47438b361d0a5b2cd95300d2d8e36d8e0496c3061cab24b5f8b864db25adc1412ad51b0636386c096b316dc894853524892afe84c819720212af605f922895770514b2849c98ec227220b5c55902d641322a7c0e31e250246048854f2da1226e44d849c956b04bc9ef4a8bb35a104c4e84a738d0e1caa460d4471181270e1189150937f473c8ed836d22d522e6adf946e9003096468c826287e70af467943878736620a15ec2bd07e62d7445c8801070e3c1467b97bd15710e1e4008386937b197ca44438799d250941c348b9900207040df8ce9070f22e455c8cf7028a1dd44de8cf1137e1d1c3b683870232331a4dfc9bd19e215ac0a285c129ba1324be6936d1cea106440d957d19d926f62e0945b2af61d1c40c934531321f3467c87b5268125e643a9882929310d44534567828a159a45cc39b073a2b1a400d31f1dea07040df8ce9100251442788949073622e45b38b63060a4abc5b59303035e500a45ccef5100213c498f81c128a206fc4a48ce9017225e44de83052a9222e40569303035e0c5482280cd1a0d26f66918d151a164c0c05681af2eb925e61cd83d312f20ffc1828cf492f305141cd887110e621d49a28827112e4dfc9a093b70b1e25e49578d1d1a165ec44e849799a22341cc939392929302e46748a73158a2af418280ad2a91200698f81bf15724c7c0e08ce9073620048cf931f03820bcc6744801828a4c7c0e08ce905c620045af8567079a0f4c9818b6a90034c7c0e082e3028a33a41cd80b91002159c1e683d3260633e2400d5ab19f50af615e8cd887e70af487f8a8b07e63c14b738801156e2d6c6628189023225e46728569075e50fc40d8827289a3372400c80119ea3c142e095a72dce20044de818902921324a2884f51292332466594371999252678285c12b4e13240a496e7100226f4a2883f7014e15ac27a89c3031225e44a489be9387062455f8abd286e2aea4deca7316ce2d641ca945109ea2d7cab98b6290033c141fb80a72dce1704ad3897910022d724bccf052dce0fdc3e480a6900306240a48f05100225e427889bf137a2ae24dfcac71a0634341ca811924a24ef24bcc14912f2345caf18d0c92f315ac78285c112f126f6b0e8cea92f305244a48abf2bc62af24a4c18902920464684883310525624a268d0690031bf40a48ab519aa587466484f119a50fce54590ff057a33a40e28cd907e60c1440083190782674467b85770b8217944de89793266333c2788948937b1d84a3889c7138664da4bcc9bf137a3334cad97bf19ad2526286967512f120062bb85c10bca132418283d110022da4c998b6517da2d8c2788b5f16c2519c2dc841b0ab225244a5887111560ffc82685130722044c3a38b5906ce1f2c31a96ce97db0c141e897bf29ea2dac4388e7f07fe0e445ac480189920c141e88801305e2d7c43884f129ea2d8a1f9c5770b82179467483d105e633d427a8bed0196036c82290590e4a512c1f94bed99d22d8c18c83c133a23334ade8d169663139ccd4456780da159c1cd975302d92a2e87f82bd1516663c6748bef16620c645fd8bff017239945f68c01073a401a5f6d5bd17da0e448034bfb838a2cc418c8ce908962fbc37e83052aba3004c9999bb17f60e445fb80b91cca2fb420d947120221a04214555d8dfa2cc45f7839d320d) (ReplayFast.packedGroup 6 0x5482120d0fb21f21bfc87b4229abfe46e2113c227045248fc11f823d1e8d08a61138f45229a09048af42278e36294411382291eb1294638d8f4f045e465a38dc225045a08ac7a94235846a1c6c88c8225045a447211aca51046a08c411c914e94a34414880823f22111c6e10e8223234908867ae822122651bee0fe81fb0bf658aa0dbcf43036e064413542c185860b0483141578c8a1aac0ee83e70df21bec9778009003a0644068871b02ae06ca50dc1592db5286650c90b9057e42c250cc2c305724312435cb47040e2db230fc61f0d7621ac1e446f18bfa526a36bc5b71c9d17a62be81bd2b2102a62dd80a9023e0662254c0cf2f2505862e085eb2aa615dc0e240d7815603ea033c0670336286c00e801701ae032c007801d016a414c7c44067931a05842548a2300ce28440e085c129da003c49c801d14a22862033c4a91272256c0b08a2328ce287c08d800f004204d4209909900ce514468b406780ce286c4c684a902c2288c2f48a370ee624e44ad9467143e046c2dd83b527e21d1c0078021026a104c306860714561bc436b87928bd3256c49c85e914220ed4a3387bb25da287c4fd8eedb326516a68cc3a328b9284e00780170106007405a893d147a257c9998a388f27482468c91f6895326340b0942514450bfe0df948682c326342e980670f2215840b082ff029a06f43c984a9142615ec79b818712b605fc08994df14311e4e0de814d0ba6019c3b8877322ae5a9c51b44a985fe06f40a68a1b003a005c06c895b037216dc1f384a9146d0bfe03382ff1272284c3c996f713f51e4e50d82ff1426134c49c806712b6531c461889f1dda1dcc3c94eed9272286c17f8a1309a6256ca6388c3113e16dc25487938f2628da760c775028a22d24e3d36d06ba147223fc5111f350bfe03382ff08fd26c608d951088ff24e423f9437143d11fe2b096652a210bfe49c9437143e599450f921d118e4dfc03389390ac205a44fd874708fe4e241f18159003a005c17f447f87c6056400e80170b360bfe06c81ba82c3263403385611436104c20a8a1105fe24e41da8161136201944e385db118e3b043a38eed143e15b423f85210cb25ea2776ca111272286c0338561076a271c2ed88c726fe230c9a2895b276e55ec29a89fb292a284468e8a369d83019c2b083b5138e176c46388b70ba61054ba298a12aae27ec3b881591da2287ca2e895a938f16dc4ad49b192b60ed42b084130b6e237444488c70226046c45b937f143e4bdc2b696672aad05865098a11127226c44ad893902c219641da841323ad26c61da895b09a626d446388b70826515c3cd9643143e1d1c08985238b86148a0b0c4d3136a231c9bf88b7111a0ed42b092f702ca555c08d8a1f0b86058217fc98d1422256c17f83c3138d0bfe50d806714223bb451b895b11ba230c44f8507082a0bfc1ce89fb1d2e15ec50987939436007400b80d9019a56ac91442ff9436019c5088eed146e256c46e88c7116e158417f97450f250bfe50d806714223bb451b895b11ba231c45b856105fe1e843ba8793a92a27ea17fc74708261e4c17f89e12616287c2e1997885ff237446788150c220bfc4d881ed292a3efa17fc659082610543328a130af63b0423c8a1900ca132417f92c89ddb256c3b988dd11864d1468ec6e107ae1f7268cc511213d295e03280f681bf3c14a33406780ce263406f8a3314ae17340338a1b1422256c0c48f051272342450f85bb0b82064c3da8d1d1431345e509841b1431037e5198a570b9a037c74c83f700ce345a501c3f71a2d037e06f89fa903f06240d040df802e181c10c801d00ce037c1e883f71436184401080cf065e0fac824903906da413a22cc3df0ef63f0c90c406780ce288c7898a33001e008482d81bf1a1204d440f8939145615d45f68a1b001e007400b8d19016a116450f905301b2046c0668f78903f28cc82d81bf1a1215d45f68f131436183430386fd103e1bc451b86d7001e06fc010813509b60c1484f8a03126224941e98eed101603340cb80fa9407412c4a9811b1405416e98f8a32a0a7256c0568a18a0970e6c9574f1394ae2844665c00f003a070405a8a19276a256a52bc067144527362b1838726965c024e5d8a330bd265626685b50a4e14c42ec959329951c162af95b9113e412a033ca3300ce1c124a5c717202e038c8d647058e0a005c00e80d70baa286c2098415199613e42bc868508fe019406684d91296265478985b50aae25142ec80ad119e205407b494b8826274426c89cb14d6252c46188cf12ce563440a86cf01ee03f405582e3228e27324e5cd11328e295a4a5d94709b229ac46188cf2b1a205436789cb01fa02bc17191471295332e20989d109b23ab466580cb20b6286450f841b1425332e209800f003a26547898993083602d4acf89448e0b175427e8017003a035c50d84d927be2632033c0671465199e30d866680cf286c50c870500ce568c50886cf12b60bccc4847059996104c4e88a1f1432286c26c87051272417c508905313c20474b5f895aa0bf28642da8a1b09b21c1449c94b9118e4dfc20989d1143e155c2ea905f13f62fb42bc8a1309f24b9a82fd6652cd51c1651b85d30c22008474c832f13f6174c74c87049997286c26c85d50826003c20a801709fa28ac82f9651142623242bc847b08f223c432c868b0102))) (q (ReplayFast.packedGroup 6 0x54e0a085631c9d00b6203830b060e00b41f1815302ae2f6c64e8c9701921b642779717205d055e203802d07c60c1c5ed8307193a054c18580c90db243ec817991929f1054e1858307193100b6016937b06160c1c0a98cc1191632e40d8815717d6032481780db23c26464cb3842b194e5a7c65841b1a1ea139c658415386160c1c64c90e7005a101c18583070db243ec37b8f0529f264642788153205e02240648f39151201b45ee415382a631fa016c407079a0c2c183802d1982322c65e84ef21ea055c5f580c90dae2d5a0abd0e7069e101c185830702a643ec0ab90bb1cba235c81782d52191055e87d8ea503d60b6c167902f219206c414f829b313609042fd86030c161a443478fbf0f4a118a0a9d0a9092e646485d902f06da0b3486e90c92cd2006437c402d869e101c198830b060e09d40a98d7b2e421b6481790fb0192031c24b8bd921760b34864829b053a055c8578fb121ee00b496281e482a70c1c18581530db232620a9c407060e0c2c873970d17ca43ec854849721760db486e966902a6063c0d9991921ea4f146508cbaa78b0c1c2778c9697cb2f9c5f284ef212616d45ef52d789de58dc90a45f189de17c490a52bb8d9e658a8d2c4ef0e254396277886ca1b71bdc8d292d6a1b31b6cc4850a785523efa586d91323fd0d46834835125762c3452cc00b14b1189e00c862686a341a4b16835b0bfa597c1a8434f860e31c4100d06904020d44969834e84030804834d0d9066641a41a18347214e62a486d50d9a1b24f1419d833d20d662a48725069a1b20d1483452bb961a522c1a750adb15233243d550a98c0a4aea832d28d11b90d3e83290a9069e41aa832c343068a41921a8d0ad06a20d1c85450ada1ca0d0c856574780ca5882ba0cbe507c232f2656c56125e5328627784e5195908061008b0d2512002c6504201808a58b42fe8200ae7b20e44908fd2a5535b140ac81b9143666bc95457219af6321c64584ef0db25c5eceb90f4ae0331fc1ee8c9c905f13bc41756f3829e6072b73c77522d15b6e3dd931aada70d4c9795509819a54224dbc1bd029a26dca5956d186525c243a09474a8b302aca2c558791ba232447885b707660c04bc597cb2b0e4fe2b56d359204959c61e99670ad4f06040bd814d039546f6405881124fe2324ccf819c91030bcc1e791bc8d7b197c2768710805f188401788810d795a766a283c117395a5ec808c38accf378490e8ddaaccb04dc7f28360aca363d46b783db185549ee558927b07620e64574549f8b865d02812c5790efe527a731ce630f553cce76394bf25a125e61cd966b26fe25e2790c57d28ed32861ac948a805f18840178420990332047b6902b01ce4342640cc8101d603cc7904c819e6603a48124ab199022aa493d8ab09903594464083a3194159461cd927b191130f62fc8c3c8e8b1d543a250cf8b82433ab15c0ef1f613f2e31782530d212c9631782530d1d11ce7e584730aae15745925357a4ee43d28b9d0752c5a4e1a3e1d1730d291f063e087c326ae5b4aaafc0072abd583e106838cac1b048408c8b04aa6f0024a9b55ff82a211241c7558d8ade5632afdc41500ce455c37584c6abd32cc469d55ab87b6349aacfc1c720e15636a4d87630f510b2e16590baaa23071c203442f885e1a42a65c11d1749531e064923c9c833904988549b8c5a18ac9b64ea188263b340b88ea096cb2d94a2d545d80160212a2dc5b711e5515e1e78d269c8318ac3d84c639c8206fc63153ff8a1663f29efc347068a23fa1bac37519f1151e2a2854707114f462ca85a50f9d4f2e0ff800902dd4f062829596a76b09d4b8c425b84b608d463753338a12141cb064d2b807a34aa8b9c62d08f53fae9e5921c9fa33fac14c82851fa13fae7f5828322e54bde94c98a926d94b9e184960f04bd4b66270888ea34b17e42fd86f29c3713ac2778e1aa2af005c00e80d4896f06bc2008fef035e10041f581af08020714ba691a5039615dc25b93d902a22dac8ab52af8ab24f4291fc52f118548e6946921ca37315ec03f93349c33139c2778e18a34b06bc200914ea32f1384973517b8b2e12fa25dc5cf0a8612ec2d7515f813603527b2c4e11ec9455e1f5974907e1453e0b081caa28f004c00c80d4a25741fc7a68163230141de37992ef25b141d683a834506860d1c83b511d900e01ca7f7d23907d53f96086813484ff3fbc7f2427784ee09fa214c4292bbe647288cd5fd2b4544260368f689ed7114c7b540d785fa035a296c0bf300d108e0198422894f14b425349b18aae26c20b4c56902d11e8e2dc87a2a20b16d4cc851018aba653285fc56b217d430e3bf98e4a07316d486148858a1640e21a0c341110943162ae97f29ef3123cc744eaf8b82588a220c4171ef1056e0ad84409d4f3abc0334493854e3a9a001c2ab0005028605084929d673acc03350b985e60ba467445f78a6617da858c5c12ead428e2ad95e889bf156c26f5099872e5cf23fbc4cf0fed41ce3b99072a0bf13448e24eb58b6a3ad282dc5712bf5414e273980aa09f03348bd5049ad5a5a7281cc54722553f0e2ad981a9ef360fc0334f538abe5f82220c07908813d1e2e096ae9e8b16fcbad4f37a7826562789c7810c962d4a727c5b72145210e27288429a2f062427399c694a3655c47947b3860a1ecc1ff858310f24daca3e471b806e) (q (ReplayFast.packedGroup 6 0x3fc032806f24ba36dac80d7f31b8616f474580ad1bb230cc2738b3101925aac1ed880d237a35dc4138dd7324e296ac7ec4cd099e38fa745ce8b172d63e62689056a7d73fc47c480eb202d220e44193eab0ff001cca1587187c22cc2af6c0ad0b7a121caeb987eabc70f6c5984e8b9d161704af181c129da63f2af1ce8b1b865fcc57a8c332bc651446db84e100da57b405699011b99578e57a8c3302823a2c2e08dc31bb2578c6e6976d31f1578eaf18dd8abdb032cca395ed110622a4b1f883930e1640627a9017328a3db2c7ecaf51b6e370c056806d1f62651479c580d89ea629abf9c189186554e680e82851fbd4c360568842a4334b0427e4e8b972e2bd46eb8e8b1b864e3c463937f243230cca9c81371a7e66649868d76aa73486461998fd1bba4e3c462889711864d1476597170d6635dc05684e50ef645f4a9c5219a4325fcc6bb571787c641bab77c5970b521f32b23d8432c8e42d2ad8c0b5000e00dc4004e8b972e2bd46ed8e8b026e34fcb8b83af21293a2e6eb8b9715ea63f46ee938f1bb63a2c6bb83a32d8e1d1cad88dd919635a8c6878cb09d172e5c6eb8af5271e233c40a8dc31d165bbc27282e3061a4b240358c949d17376c6eb8b9715ea63f46ee8773271e232447888cf102a231444b8dc30b6a3764271980d192a2274678938d05ee196474592c8913b370c0568dd90d725d3c82980d722fa227424286cf017e4b046e658fdaffe0f9461992191aed0b1616282dd0e1d5bbe3f484052dde30caafac0cb086a1354afa4f378dc2033479b47f583121fd2c7cc9c71b6d63a6b4394e4b0130f8c20147e987c610123e0c7c10fd15c66b8c98952b41229e32f843505ee229aa99c4ed2a651cf60a8857d295e1e0c9a68b530f5a4b4c39e535389de4d4a127c57d0f5e0604127838c9e17602478558e58b6e51f2c69c7733019056e0ad8916b17b0fa43c5929f029a06ec48b85a700f604acace8e9691bf0bd41eb86d929ca0f0c3ed87110e1e1ddc3bc87b90c2e237ac5dca1f143a16dc4db937707c63774b6c8d76ac83590446158af8b6e521493f88c328f962ae946970aac5358a4c9458a185fa6492c34c07b04b138e671c868b237121e61e7820707326164438887910b64daca0d85daab87570c43c4d6587823592c2fc6a904e2447ac29c4ef11c10d4e1a283532c2560fe2638066b05f614c3d5582b81123d72c0ecdad11ba230c93f978f1865606e1eb8ddcb017405429a980cb01316b4976545989d65162c03c6e109ae628a90fc3ab243d4c3608c83e3212a0eac2028c95060e0f14678506f8ec24c3483757f387ca54646ee5641a4fe5ed2998c3d32c8148669c788c324fe4864a2093311bb95fc6ad89822adb313bc84956578ac64d041cd9281028a246c48f937f26d605b40798320a0df1e0ca3c96570ec23b2c3d58405071a15e48378e56a8274a342ee52f787c25b62940d3410736504a4e3c4ed0192602494095168893271c97b43839cc20a421c0c381070611224e3d299138d4bdeb7a92f729165fa2bf0c577037e05340be44bb839a435a02ec05d0a8616bc25d98f8ac834e3c467887b1186216c1cd81450ef60dec1ff82c32d615836bf88acea9975834a658a7aab9b4c4c3e54235842e08d2a31c56311111e3e03385cf2c811ce639c878e8e0b1c146e6508f86660d148475199a9ae5a3c3e54f919f223c5c0b18fe0a2cb62ac8cf4231843a60ac7f8421d84f20a347ef4217a2ca08c410b89c3233e08748b049c3843e270a8b2d133224608f41128f41042e442a68dc2312266448c11e8f408463346c7ae82311ea9346e11b8d1aa23f518cae682792245445620a8417097e019a886d165221a09e41479114a21b447c142910ca2cb0a2414a9164a00746647f0828f2005466614c828d23315f3604a827124c61f3a7f1c4bf24c24a2c2604fb99fc60a247dc560982824314455840524fe5822bdec5b9255d366e7e48d9aaf635a4457757a991aa62543e757938e5e1914399578b8b861ef43ac87cca4b354dc00c80090b865b74291856d2bf11e8e69d8d3d0f4634e2716c00d003e04d49504b17962e38b45df925918a95d766ed8b9d218a2bea92cd0c526425a928c8c76124b142068c89081210546468c89081868a0ccc8404fdd8b52273c4494fd19fa209e4147828d1fb94f9e09b97ef27cd5d6e2829934aeaf003400f8138a7cf224c9f357218afa66cc989983d28e90e16135826d00220064301860b042a0cb41c253a58026001c09c50e3a74a438aa40d48118695c5e090811915e95c362b8965e8e374df43d64093806e1c6c049569f84d63d0cb4dc09f03653ede0c3858f31a63edab34c03b1a665a3c3d5565f8b86536ccdc8b5e994309b413585fb33a915062a08ca1070a4a1cb1b45418f061eac3d892870a82637ab1bc783261a0e3296ac69f0e2a4b529e2c3dd1a4d4e5e08d8acca6f31e0c1c652c5831264a2846d27f32513cd6055924c8017006400580b29c9f170c0254cbb80124232336c66d262532e6a5a826e996302e48034ca78c725852650c249272d2f9601d81fa97b35b44347c57d26210d3e17180f301ce3e1214ed4dd0b7e15ac28285cd26f2020cbb6846b1cce54dcc45969a848300b420141eb8c5e1a3a0d8c8f111c1055e035839f1e6900b61858307080e0f3401683e719322d2c5ed8b311921) (ReplayFast.packedGroup 6 0x344c77684630a1a3784b338dc9119e02b42728815292a5da461c55f18dd64fea776c4632be2344e7768d13037e1eec2e885c103265a5cc4c87cf145e30e43b5875b0d6657ec6e495ed2bfa374ab75c6cf2dd5244e2ac8912ad2f0f0c15e55f188c657c4b4b8d7d1bc262dc61c5751879e6162b9dc6c903da0c24b4096952d6a025405a8603000e0864c3455f1ae7657c423185bb1dda05346be887919363724b5f81132cb25de43a390391b795cee2318de0ae3b106cbbc8dbcabe3118caf8569b879e35f2990c12b32553bb62318afb1dda5a6c231850d313230e43a3978f26425d72b6dc18918713bb6a4a846315f65a6c2318d7d07363bb2b4dd69b08c62beab4dd69b08c62beca4a846318af315c6be569b88c630e46258de0ad1b1d1c4d853b7839e3c2a992c5bb276e4c948804e918f160fa47484c5798ae3782afdd4cd0d864f3aaf8c3c319ed31e65eb8c7718f257b626895ecab7f1be4b65969a97e70abcb9a82b28fcb174489a8e99249d118e2318bf30fc94d660e790e69cab0f0cc628ab897e7118c3b08bf32b452b9e1e08c06955b2b5c1c88ae68fcb1eecad086eb00ce0f044ee935917e50e661cc8ae6897b105cafd439987322ab21b2c1df001a007c0ec813506c912ee2e0944a88c712ec72a84630efe17441fb87bb26061f942e0819307d644d4a39868f2db64c4c34f944a88c715f43bf85d1029a12f43a993d70b2a154c23194c09cab12ec72a95bea6eb4dd4ad055bf9cfe4922adcc19705b205ea72ace550aae16ec2ed88c911e212ec2be830509de568c36787110cb256a2a9dc113032e0b64acc541b822656629b9d5fd01b5395625d877f1ca9432e1b690ca90030194400530f819a136c17080fd0e2208140329750a4930f046a151c78e8e1a3a8dcc5a7036539561e08f211a8112ee72a84baa1330f045664e559caa0f04c4c8761159939561fb8e55038a15d49874e55a13215d43bf815907d22fb4bea8e54a1330f04c4c87470ec266dc6934ec1918649fcbdb8a90897712ec7608af68977426425d811b07ee073c28690711362312c0478747288615e4a9d968d185912ee84c91b91bbe0bcc1fb84bb186a0c5ccb289c71b7146e684c83f7039e0facc7a90eaa1330fdc0e78f0b0236157484c938f118e4dfcb3596bf1ae542666bc8f0d8736439a52ec0cd14b93b0657c85570b76176c46488f107822b34ad18ecb05ea1b3c35997a30e1d25e62ae811b12f137361e08ad698af0514adf4c4b82824924a2049998ec23c324cbc2f509c61c42069d5f301a6008a173cddb15ea0b9cb8e91c71865204e93f889f2f1e315cadc8c4a85cf376c57a88812e3a204c1da8997292a35dc1e78dd727f25b1c17387472d4633c24cbc8130bc65254a288dcd1aee265c6db481395ea0ed4c0d8813329e375a409d81b076a51441798db700da370c27088132591265e06685858b8e15a4b5084d5086a206444f85851d8117de9c788c726fe22dc461934510b61dcc2b483dd028a0e8cb6399991f8a05a4a97837720e61cdc30c81150f7217da2b3c3d30acd22061a08dd88d070334cac43419bb60d0444e971d2132506cb9d86831102621c05f8dc32456202c408934510ee221cc3d8d9c9103308c632839d24a51a0eb8e83412132506cb9d85772be25dbc4cc899718461dd41ce83cf30f621c443a885b116e45a49d58be3189613c48dc86590d061e6c3d087470a52220418d93732c2257f424795ceabe35c741a0909928365cec2bb95f12edf06fc98755f1860a57c462b573b860a67446bb541b868242642bb971d28365cec61981bf1b86139c05683052b22019407f880b268a221c6ee573ba85230caaf8c6db3122370aa0dd41b03125ed441c8ddd1242221aa0dd3e3079a48a65988dc2a1335c7484c8dd711ba233c43d987b1aed45a6103941b28dd4266b8e83412132375c6e1830511ba0f040568843017e232447888c3268a138c6198d3f110e377491491690d9e5f2c64a5169943e287491498bd0d9e15ecb9d8db6a1335c740c48dd71b86138cce34e75aede098a58fc18910830f84c744341868237623a8c1c529d90d0657a8ddb10825c743ba856907360514c4182f5079e21c443a9099189a216c45b937f06ee45a473a83410e6e19743a8484195ea376cb8e88411aee5254bfd4841ae3a2c7c44e8dc3038a30cc4209983219e3732420cc33108236da58fcdd92e3a57c4bf98b1f16360e74c6188dcafe75c746e195f1139a375aaf8caf5113a35dcb8e8dc32fe605640e78ddb015a0c141da8dd70be257c49fc57fbb1923772b9dc2f52e755fce6ed889d303a375a86cc2f721b15c7644e8dacadf3198480a853522d1227644e8b96a82715f43b08ecb28e24a845f994010e4244528ded383019246f2952c6612ff5388627184dd1c4147161868e8b80724a9404249a7adf20aba0a7c14f030522766e18e8b113a269c0de80ad1f62545405c4fb7837a627a4d3c89d1b8616f474597f31e0a30cc6eb84e5134e377478294131bad269e27285bd07ca00046bb83cd0292269c064971d238a376c8978dcc8e0b1c146db489d9bb264047458f052ffe375c44e98bb1bb522766eb8ddd31ca232447888cf102a231444b88c3268a370c05684e3037a05342de85610ee63edca6f889d022633c4c8396b31929272647889c8b23b4a34c4959078606)))) (q (q (ReplayFast.packedGroup 6 0xf041278d4308c6074c1278de7284a0cc4cc686431af5093e0e98ef508c60fdc12786730d761b641eb83c107e2301c8f780c93232416235dd8bb0ce7280c1828a1485b31b648db424f83a64c7c77a85750b9a118c28683f7284a093c09b98bb07ae1b64a198e95212e427c1f681ad234220fa127c1d3284a118c49c41d383a6492433981d3049e1aec16c846303a6379c2ab85bb214d1aee33982d908c6074c6f3814d243a233c40a88c5112e230c9a2855707ae16ec1e18a2514520bcc6e384e5015a54ec7838a17324a2444312841f0186031c2c6858f03161fe425087db11ca1b7435d467388c6074c16c86731af6379c924921d119e21ec1eb876115f2046c17983ff076232649678dbb2b66371a339c2d908c6074c6f3921d119e21ec463937f11864d141eb85bb0ef656b41e0975126821f744a0893f15b22abc3dc87b70dbe1d8445e81132cb20f0c56245f5840e3b5cae9914c85b3074c6ef424f9d5635ea0e9c46303a6093c16c85f50db2607499e8ae68beb265c90e88c324fe17d4339867f8242471c47f4673a43a230c93f97b7182d17d61e08d35244e305a16cc24f03a615f423185bb029a0bd4c5d83d70db2607490e88c3119e0f044ed9345102a277cc4487db0ef21ddc3dc88bd0226065c0c084ef05b1093e0e984630b760fdc19887611196487446193450bea0fc433983d70db262247e9933d0fb61dc43bc87771832262c4c387b9049e22f2339d21d118649fcbdb8c3a849f0544089824e8beb232c90e88c3268a074c2fa98890ee23c822fac8cb243a233c17a81d3029a23244788815118a495c3b0857d02be118c51b8a3509de54ec2fa878317f21ebc32c87111b965d7436786db245619fc3398dd5017e185424792c08beb118c19885bb1afe21e46e588ff0aae16ec90e88c524ae1454312840f09de0bd44678815104e48ac964944d2b66107c06180c7031601cc40288070fde23442fa874e93cf1e0cc6e48cb88c6232ca408c3512ff2cc46e249798ef65892465c1d308c605346f1922d11963aac6bc47f58b1e51320e9c46303a625e43fa8dcd243a233c43d897f07ae0bd436c83ff267a4f7c546497f87822b723fac97903a6118c2dd811b1e761fd490e8c4b118623149a292572202103c1eb86d931121f6c1e087790eee1ee44bf88bc8feb118c79d855d0b761b641e089eb13ce304c0a087f51d76344a79dc99718960f0460b4997878235a24bcc46312f2265c57e49798662074c23185bb023662dc4bc921d1896230c9a2898b130e0f5c36c98890fb61de43bb87b9117925e623181d3316e25e4b248d789d9f16441c541d383a6426423181d3317616ec2ae981d243a230c462934524ae440420783d70db262243ed83c10ef21ddc3dc89db19dd074e19884630b7625e476789970236157479d9649243a230c46288c7109a4d14413925726fe440420783d705ea1b64c4487db0a6a1de43bb858f0f72059c677993f03a60384170564987ee073c4cb82f32c920bcc1fb83172fe6325ab24c761259e36e427697891b893cee23189791d9e265c1988d79243a230c462934524ae3cea4cbc9790ec20cc42dd850d15be1e0c57b921d118623144649345112e23c41eb86d931121f6c49b89330ef21ddc2c587b9117a2bc40cb84e3132e127432c98512f613cee2dd9101081e15744fa96669d9f0fdc0e78afd0aba046c3b085bb1afe378ca3e88cf10f62054767818729be372a767c2f502b206d40d983cd017e0ffc76783b11b7e4b3c64e49798662118c79d897915f93cee2dd8f3b07862bdcbfd8ab8a8375f0401f801901693cee17a97528c870f4c3bd85c90a062be45128a290aba56b41cd99b7028a206440d937f264a216c9a288b524ae18941bb837b020f190c08343fda84a0fdccc683ef1e7647541fe8a14a34f048408d8ad8a14f592461b4a15a84a0fdc3b0998d1e420fbc79d877d234e5a5c85387ca91970cc418285bb0ef60f4c4658557243a13bcb389347119e163c3dc87b70da62054a9d85570b763c1ca6f840f142a22f2465c3d306d23a042be83050b76371405684e71196325cc2c887110e621dc9a2882710224d04964858f00ca506c0cc48cb8ec237140f696591f7e044c284877d0aa64b343d784331b72196446558bb8782351a49cc5c10aea1d84c5d96970f9624d449c86cb2d9d62eecc687611dea13242e08575060a5a5c3e687cb0f7e1ef436598bb2ea627ec4fb8d73244a4df4bc487a90ce635c2c5dc6cb0ec23bd42648575146e28d46e5922526fa5e243d486731b7d62de6f18afd189630eac0ec3c11a81606e616841b185d5fee90e88cf10f6230c9a28acd0ec224dc499877b07a64d04a2487dd0f721edc55386d32cb2044c45e57f387624332bead5b3185d237ec7f8c0c905b046c1e086d907ae15742dd98890fb614d43bc87770b1e1ee467788b1116623c4401882d11be5da60b380ef327d50ce090939691ef46e4c0f47dfb1e2008a34ed43306bd16462a992f1318d041e39b855d0b9216ec2818cef0e9e1ee447b87df10a21a7418e81070b215d4e1e995ad07365d4a45ed21d118a495c2ab88ff117a1452baecdcb209a36fa9d3cdbf2b66372a0c2c3d90a52149c0cf81853111344e9d387790eee22ac68955ad8aba56b2b33c3d70db253943ed8eed8ef21ddc689c7b919dd118e231969d08c6) (q (ReplayFast.packedGroup 6 0x1ddc6e19893118a209c272814d119e0f0c678881511864d14c628dd9060a48ac96480bf00ca5664089944d030e163c0dd83cd266d017622185d307ee073c3a785050ade170c3af939313a2500c02388af2dba54dcbf7988b002604240d9805d2726044c43c83c1092a2b32457d3930226274420c824f115e2b7c4fb938f118a2a2c6bd84ef2afa35ca457c5b7092a395457c84ef28fa2314abe8af08e9f110c3bb8dc331262bd4467881509ca1d849988d7705e64b24035806d192a4b3c6db44438e9e607202ec0d90f06154c221805d2b1a224a3a7c74f1bae093c6bc474f94c6375c382c8af07364e4c08983d30e0a0c1494083ff0b1e21cc413944d1b891c162e1856f0ec228849cf8dde82db01ac1d8816c8963041c382846309624eb4c5d44b18e9e118c258824f317512c623184b127251d3e2318de28e0b37743828e7f0eed1c1698183e91aee24446e1874f143e1c12488c3f7039e3c3458d44b1822612c247bc6eb2b4123961a587ae91bf0334a0e47a3899a1e8cb5c48d18dee0334ba548cb85e64c3245ec7672986526c9d748afa75a2bda442c39b1fa64c14c41486fa7262744023875f2ac61eaa421c78325f520b62719092900f379c36d8dd48fdf0f341c447a3ab261772382d12f2b461b3c50e96ad0e091dde1e08d3e8e9f2bd44e68dd88da7130403346c1a9b64a9a2a6c39b0762321a258cafd1afe12561cd96bc88c715bc3af9442849f1e0c97e4195815a57da083c195020e5a720cac24f032a041c1fb854d0aee1b040cd81892f6a032441a8839114a24842588dd308c63794a4384f5229d118e360824f05e60f640c497b51072248441a884f0192118c1fb819b07e215347e986d931121254170877102a260e2258c6e1308212c468e46c1820e30e40ca94250a99199e1e98d7c8a9b041c57d8331049e065408385bb023615741eb9697146228b4179854d193607b42388de50db21b0433388290fb662244578eec88e31b247a3830908e11b06083824f0236153464d82f3145a28c40ca83d72d2e1b6433387db0fea20b2333c1ed0b76143448c891d24ae204442788f1218a440498787470832374cb2c966500725d8cc7d8dc88a9b0ec4035941f280d12560838d7c877b1384bc44195820e5a74083824f0a9a48744618195018a30e20cac331049e15340838a31145a0f5c0ca849502be199c1b4921d119e205443d88c5104e056436086d30d9e1b846e982f301520ffc6e4944d015a210c08b80bf0186031c9fd87ef1b7a218440383bc8da7041c5188a2d07ae4874462889711864d142dd87dd0fb61de43bb858b0f7222f408f8117032e0bcc6e484e51086485c8be80c3018e6112360ca2d14624874462889711864d1419885bb1bca1b64a7287db0ee21de43bb858b0f6a1ee445e81971b92138c4ca917d093a374c359841b0f9e36f42e4c595305912561eb8107145a28c490e88c524ae209c46185570b9216ec2818afb327e44046e4849510de1ee43db8cef0ef21b7cb58469d8b364e22333c54d243a233c43d83c3020e315c6be8cf715f6199cba8973b1935199e083824f0a9a315c57d85571afa411c61c814d243a230c9a293410f6e1ee42c583d30ef61f745168a31119e21ec4628897066216ec6f294490da6372464d88bd09c6044c0cb971d093918fe34e83608a9b041c6f0424f88c6041c6f441d38af65c120d2c7472071041e0e9824f020e18fc2a6866707821b04a288ef509ea0694a39868f0cb21d1c3d141a5a8a2062469c8d3d034a349a360c3c10a1a260c4c08c0d015a514477a85c11816237c26484f50ab2303ca8687472b75199e2a6863f020e093c0e985bb15ce06241ec981d243a589c46292570782349c3c1868f26921d1c69c92af1a7518fe23198bb0a9b22d40e9440f83960fea19bc7810efa1b02127c1d3020e50940a6857d0ba666cc45a824f0f061a3c9a495b70e8e1d54c0e88ff0226060465988850716607ca2e832c849f118c0e98107049e22d4a1283f72da20fb4207981d243a233c43d83d7119647548e48121066e4cba207c46303a6041c1fb83ed116a5b4412786fd04361a1cadb956d0ee21d1c1eb854d243a47248f688c3118a075c9a292570fb21f74c0b87b90f6e18fc20786668a9b5094c0e43a58d0e488a127c8b5284a093c3c193491bc6351c09093a6849f22d42be99b3284a378c2a682131a8e093c1fb83ed193a35fc1d2874e8a9b15f4cd995b72ada1d1c3ae8d470242285c26484d9146e28d42a68dd49197232c63898591a4d232e1e98d26916b0fdcc6295bd07860c620cad21d11864d142dd858f032a1f6c3ec86dd0dbe1ddc45e483f829a174caf980d311ee008a3a7c20722b9093e1e78d7e820f074c3a781d3049e5144083998d30aa190c1e08c71321a34e2321c3c11a75041e23181d30c8620fc08388798782349a083c3c1020d20fec6296968c87190cb4b480789c201bc964437b8d0a39aa083c5c90aba140ccdb81452b5a0e6c3bd83d3264a206440d937f116a103c312885b268a495c1bd96ed020e0dda127c1d3049e1d3a3fcc3c315711d3e1e08e551599093e1fb811b049e4cbc3a3956d07865a8c18c46bb8762501a339c07102ca4dfc46388f28c876314c5d424f849e60721fec6850af239aa127d8c52459074e23181d3049e190c1fe92488c87190c50181d28c87) (ReplayFast.packedGroup 6 0x539cc7b80e70a9d27362df856b056e0abc04a979a8ec7041c1ce87629397483cbcd476387b21d8a4a0d6a91b7d24feb7a82ac8117041c2b481892a8e0f643a39905011524e60718f2892230f3c62648b5a4a6041a3f7c3b5337d0616a6d9250820f0614083805d1bb5199e3b69898830b017433387ef2d3a4eb40c2466780ba5a741b2c7bb277506161b2818500ba5a746be8dc91bca2bec3b697cf0cce02b4273830507363b1c08983ff0832554443948138d9e4fea333c6671bd11d8ece59903058625e2346d49b0d190d960c285d500ba041c2e0836511020b9ca2885770bca521c71184c909ea318c6e18e3b01920bcccc247058eda3b1cbe781310b8262343a895f886cb1c143b1836503091d8e0c288132f9e1d8a409c7050fde0bcc0ac81850ad6500c28285cd00ba5a5c4098ef12f065a745fc8a2f115f489444993ec90270614089805d2d3a1db47638de51b9236f457d8419015a139c0369551101a4b223f7c18500ba5a5c364969d0eef1db43e546838dc21a0a0c2c05d020e06146ed4705a75a1d8a0c2c05d10260612340c4a5019a5e82296c5cf0f1a5fe2265c4d90dc2272a158d6d52dea0ac21ccc4870995061602e8afb0a5a01741cc8185329230e21ccc52d0732017463697ab1c9514b602e8afb00ba5a7402e8399020e0b9c0c2870507ae4e3c467881511864d1434081590fde0fdc3bb87b50b5216b43ed8a670d9e374ccca8dbd039e06cc179852c8eef01741e193ed0d9233da340c3990d0206121ccc3990eed2226c6687251d6521be20a8417307d20b63dd97490f1605442b880dd0a0a5244afe875920b51fbe02e810711021fbc409d3ad2d391fbe3f78777830a1ddc9c788c324fe5e3c02e8c388fdf0e640c28777271e230c9a28763020e01744408de51bd21b641eb87db0f6a4eea3bbc05d15f51a0602e86811af90e6602e8afb030a0fdc02e81cf05e64e3c467887b0eee3c2c1cc477786d20e6cb4d83fe8ec70174b4e470580ba37a2340c05d15f64cc46f44647a44a4fb21ccc05d1af906166f0805d820e061402e89110731177606490588a5f224c7a3439983920f043b08d3e83935a8cb4b405d830a0724c99805c86cb0fdccc4405d80ba06140e483f70b7e34520e4c185020e22bc02e81071866376491483d11aed061602e818506ca15bc2e1875f272627449cc94110826011c0e4878328f21a3c3b194a12baa4f9a0e4c75f0b860e6429781c9275a191c1e085dc8c8f06242db83d926461ed43e645dd88c627cc545452f83924eb41e08981151507261fb81c907ee61b4323439987324eb41e089e915150e6661a83f7039221bcc3683992b16437a1b2c3c1030a041c45a8d3e849f16f46e1418580ba041c127818506ca118c29785dd15ce49241e093930ebe06242b787830f5e05442db89d1008e170c28283f71a8e0f6499187b50fa234ecafc94e109c6117c1f88ef8885f117c21745dd95ce0f043c193930ebe170c2b796df2fde274420980472a6e49e456687ef288114be127981c86cb093c3bb418580ba041c1278365303a2b9c43c8463317606241e09047030a350a24ac3a71a5d0d961278365092a370c2db8d6509c61774461927f244e0f046964495878230421b2c939049f3a043b087050b6e12543c1824f06ca14142b7939313a20d349d79403022604c409485550d02204cca48af9126a2504461852f1d76612c05f86cf15e65384774481395fa273464e46818b6e2f6c54883b10ac622249228071027a117c6164555a72604c42b78761275e558c4e843658e0a1254755824f18663774ca48af4849f2fe42db876107ee568c3dd8e7f28861b3c12787ab0aaa15e46e18365263638842ec88c30786204c41685ff0d0264bc18c48139b86019cc978813158120b650f9118892b1c1449f8495105927361d896c0892b4eb424a83d528822bf457c9441275a24b456f449598324e4c08993ad092a2a42416c93f0e0a16dc6e1882d139a0624c338f3f13d635ecba88cb4939b308c6308c6517c6138c1e995c3289120b6382893f1b8616dc4169867288227344f58d7b1c8a551426498fd1c7238824f5d8670b6e370c27185dd118649fc9a292272bde367429a980e939b2c8458e8ae509c65512416cdc30b6e308c630882d18c924fe3bf92fd07ee39fc0e49303079a1c142db8dc3127e27340c485b728823cfc58e8ae528922aaa4e6cc2318c22f8c54d84e328924d2ca5c493f9b864c0c1e68e7f0b6e1d84c9e94431c4215542ec88c324fe24fc6118f0d153524fe0a9922715c91c164e68a6313d6280c49f87051af124fe61a8189275a39246d18b27029224fa501c9eb1c7e317c6cb892d1c8527ae97f8dd6939b093c6eb47b387a21eca472c57d0ece04bc667817b229223924cbc6cf1d751d8e2b787630cf21ea22a6c0670b9e33ea265c4cb2a4d0e662a6839892835e8c2ee493f87365e5249cc3c11ac5220e16690ba80bb041c02e888312233bd49c989d1008e1d7cc984883910622becc68776910750944419425115e26643bb48838eee370c05685c1278e6314ade8882915f37743bb87610b821f3457a8dd91aee1ed418283d32501220e05c88828e9f1414c3e44b189ce55f2221d2052465017608384b1088601743a793ad2726044c4e884190b6e0f044ee8a8b1a8613bca3e88c52afa34ea3a7c05d0886))) (q (ReplayFast.packedGroup 6 0x230c9a2810703921dcc1eb83c12a5e34749fb8acd0b161ed45798aa70d9207b418493ed2d6a5a5458e80a52f62485c57841c9832607247608b1a83932bf4a4a81c903262c6c467887b020e61ec56f41c983922bf40c98af903362c6c461927f244e2b7c3dd9749097a1b9c37183c1159a5a8c49a97768c87590458d41c983262a440e4949515f9072657c8b1b118e22dc08385612d461d1cba28ade83272bdc045c1930392041c3b9818919ae064c0e483d9011601743218881105a1d8c57c8d7b0aee371c0c480c9018a0bcc40588253009190eb4b819303920f6408381891e8e1ed41a0d6872a5d093e2dd824e82c313d40b041c98c861bf402e808b0682064c0cd83f70e0a058426498990e8e0722382c6430326345c6e54643832606240cd85c107ee190c0b084c92d2e5ce4ce38dc68c87064c0cd808b020e0fdcb4b8de71bba1b24a28855b0f9605846df8dcb0e8e132427a80ad083654346ea41c98b76041c2ad81892f6a648c41881972ae1064e1e081930c86072437e805d01160d040838705073a301c1d98bdb116a16ec2ad8773060a30641eb988912025a5c48c891d185a07b492b8811109e23c403f977b1052044c618851508325d8a45ac1930c86041c38283b5152121ce36192252c224832382c1c9116a064a0e4c1930c8630dc0c9864328a230b40c98643039215dcaa984f5011630cc26496970326190cb518747185e041c2b280ad0836543461841c98326190c61b81930c86022c02e82e703922a42321d425020e1c14c6487050c86022c08387730faa0f042e682f307ae32d42b98acd2d2e494cc4483b311da247455381591022213c47881ed10522bcc278890315e242c427396628e0b25043828643011601741738dbb0ae6041c1da855b0ee60bcc1eb8e85189e0ffc6e8865910e610f4278847924ae10645ad49418c862be2382c08b00ba0b9c0838705076a046c32187732f3e01b4aa78dc68e0b112c3218cb515f1190e382808b00ba0b9c4a081c98392190a4a0d45115dd1c16045805d05ce041c38283b50c861d1c6584705a8a2022c02e82e7020e156c5789691015a138415e84f515e654340e4c74703910af68f995c1202d07a6a92999b2fc1064e15e85c10e0a0f040f48705284a26243dd85c10b9a064c08382f312225d245fc86cf313230bc3b598912bfa30c2488c3f707d63064c7a839d23a91c1648881070e0a17041fb93e3292a0f345488751186e2854616470585e6022c02e82e731321d1c083855b0c861c1456f49118b825ce4b4b48ed873a606215ec2bd284a30ea15ed6970116017417382bd05e617046e58afd11da0ef4bb68dbe920716942d487bf2f061bccae748ed9baa201cc4842bd8116017417394512d461d1c0838afd02360ed486288b310060af2321c5bb0c86041a453c775073a3132416d2ad020d20a636d930e901b136c453464382360ed432147058eea0e7448846679ae235d432f89488c874c9c29a93f0857b250457e408b820e190c3b982bd0312335c32182bd07b206241e0808b275a16fc6a18d3b278e5dc469c95e51a79190e15e8643060a280c1e0808b275a351c4f089dd1a4e34ec4168a2f1a79190e04593ad0782350c6a389e113ba525a15ec3c101164eb42df81e9a7ae301a0add5771ccd022e08381e9011663240f4815b07ee318438281070ad20ed4be7811311da30ea0adcc610cce372c04581e90b7e15ac3b6936d08325f3c098811328ce0af408383b5015a139caa88a3510e6240c40d880d26b65b940b496f924560f3409e8d7f193a02fc0ad42bd98c2199c6e581e90b7e15ac3b6936d08325f3c0898107076a31946df408b83d2041c1da82bd0c86022c61b82bd03d2190c6e385bd144e041c1da85bf0ad631843b6936d08325f3c08994670a0a17340568c651b763bc44148d7b02b22fe4bc188930c8e5a5a414c10732d220a448d93cd0331319603684e12b020592476c3d53315190e63082bd0cce379a0f4c64303d20fdc0e28ccf219e2bc45488a2f15e507a6b4b8c650c8616fc2b58c610eda4db420c97cf0226519c2e68ccf03d24fb43598af1060a139cabe880d11da4b24389907b00ca19648e58af283d33bc43b6850500ba1ef445a8c8702b25e0c0f48892999f31943218cb5820e0f5ca998aee990f33847398c0a98cb31843338afc98c3041c84c8c6118ca6324c5d4c658782426408383b50b7e15ac69d80ad200e454cbcd4c63ac361f42630c3c1057a350a321caf9057b190c08382bd076a0ea41fb998918c25254bb89835306e65fc56a4c61820e0af4bc686438eda072215ec6430eda5a8c05c99710579190e2df93c718ae190a62fd561217d190e80380ad0c85315e2b585bf2daa02d4a9b8f44989701b40378aa694a313ac5284c2389a26482608c18920bd303689a92ea98170fdc93d43358f063902082c33502092f8eca8810697c31344aeb4ba5a7f2041a3a2c77d0e892d6e2dd9100964322745d24b1d89e63de258dc8dd020d01763c8805c95eb1b9c37186eb00ce1852572d5a30dc61b9c897806726252b165f08328958718e4c754ac18af6645a555cefd31952a6e3af98f294c7112cb454a318f762b0a4a5c719129528be267905c945b0f5cc8f4a1f8a965ff250ec275204d041611581048aff15fc3e54a15860a65ba501d9d1020d27ae26a8b5a8a9f) (q (ReplayFast.packedGroup 6 0xb62250c11b1139113636c86e11ac1041e083889c883b0424b6e440f805236b2204d37f12f90f0eb8496de87830bc4c4e43b3874245a21b9c6e109a2033488143238382102218ec02914190c660148d36858b00a46da4267805236ba0e4c0291b61064e0148aec828f0e5caa6413b8f1a583a083c1370275022e778856d2f0622ba02ec6f9056500a604583f70052057c08383b526b100a616280288067215c13340299d0200cc58d88c911e2233c43d88c3268a041c0148193011601741fb81c9186e221c17a987b187630640a8878b028e0f343f5838d0d9e50bc616857b0632072ca3443198ca21b3c61b8bdb0b2232cc1d986612f96150c3e18eea828f00a40e480331636233c43d8107186e61ec60c82f5028e064c02e83c327ee2fc45ed93ad1102041c01985610326051c0f685b71636231492b863f0052233c40a808b07ee072ca3484ef185a0c64b2c81132fa90c663a392d32b7223fa0e4c02901160fdc18c81c90faa0fc41e18bf10612103a0e4c319005230ec18e8193005226244c6814707862fc40f68309275a0724b4a95052d450c760148911020d0c660a380331636233c43d8107005226344c48bdb07664fdca0383cd146230ea0a3c147058b062432180328417072c9f0414780522b9a019c14700660f643ea802901160fdc0e583f72f7107263dd97490dc61b9c5fc977715ea21f40fa867d0c79051e04587630066378c083808b031200a41ea82f32f6a032441a927f102221c40a3878b039225fc6ef41c98116533c3fc4147944628841fb83eb1af228c4c3d8dde8067022c61a8029832600a40a383d7020e2c6c46193452a5e1edc3dc858b0b1e64541e182c5073a0ecc01988c5112e209c2b087730faa0fdcc4482f30dbe4eb418e8319041627144e08cf1015233b468781c884174eb41798b1b0786231444b8827020e158402e83c1041622045148a2501520dcc6e3420b83da0cc4364830906465a04b5a81dd0c1a082a1e0cb1b118a225c41381070ac226ac4d78c95015232441b9c0ad0393232c90b94df083a030c06381c8863b0cc41f68cd918fe35ec0f683228207106c90b40339636233c40a88c5112e230c9a281070ee60b141d483d71a3a6224c8a8d3d1a861b3c36e86df05e600cc4658d3a80674d14a9787b70b16163c4ed89df0b6e158405f80c3018e4fec69c8d3b09d602b490b94df259212840198621089a53a40819072858b0f5c58d88cf10f64f0a0a3c3c30052064c0458763028e0f5c5fc93ad020e0b141d983310ee605342e982f31bae33cc5118a21192e156c2dd81ed063a0c8c6ef8efb29ca54cc48c8db924ae15ecbbd97830c7e489496987ca86471bf436483092346446cb5a86230d321ac218ec1ed275a375c2ad8a2114460c645fc8773029a082c6ef94e52a6624646dc92570af601fcbbd863f26424b4c1be87cb31ce10c4439420b83da1b2418482b72d0202541054319824a0c8ca78420b83da0f041be820b27ca0d7a162c763020e1dcc04593ad1bae0f5c679855b24a60bcc626938b1bbd051e083808b058a022c679814701160f5c3ea810707ee0fb492982f323260c246ef41478ec60cc404583d7020e0fdc17997810632325c6bc92531bbe1b241ff8875116e56bc43893452a5e1edc3dc87b5322a1b3c42d87731d0a1b7c48282070a52051caab8373189e1d1c30c81d7063a1f4442c85970d46294ccca8a6087f3321403e891685bf5cc40fd85710d8100a61e18028858b0e746bc4269abf20ada014c5fd0052064ca4a82691636233c43d81070b6e15840a682f317c633643dd82c51af613bcac38c7f07f20f3416f81131ae6232c5b094de87f3041c2b085b71636231492b8be3275a35dc0f6863f05e605345d283f92ef259646b88747207235ca1fcc4ef17c627e44fa82f31636232447888c524ae041c2db85610226338450b85150e6a1d2c3cb8d730e261c4446586b529be107c36a80c3018e062ca7442df9af613bc4fb89fb2ef259646b886670e8e1dac3ad85d72bfa1dc43f542c593ee27ec518973b079a4fdc63f42698f764bb45f18878805317f40c9882519f200a402e98bb275a22046f3882909de2c6c46488f1029a0b141e683f9037641541348742858b2c6c467887b020e4fdc64e8dcb2d7e044cb2c81a5304909a635982c480530bcc414882531761b2458d88cf10f6231c45b88c524ae230c42681070b6e15840a68a37146a00a41e683f90376166c2d385ad0fa21d1c3ce879b0ee219641c6838906b209a4184929f04c601ec48b4269829a174c64e85910cca15ec6df4029a75a377451a8a370d921bf40a693f7193a0c240f696b52d0218fc134826506460f04102837d04160b7c8d1911b122e00a403d8f50878307b41e09158905302fc4658dca904b2f8c6bf47c389921f0c47d4705817e4c322fec5fd292a1c123fccdcf282e37122fec08b1af21fe40c98763020e01749d688810ab60e743ba808b05e60f3c1ff88a710e221d43a3885b116e1e8432c88251bbe45a49d58c971b7207b4b2c857b00fe4c1c7df85fd2cfd20960458cf28ff31fe40458d788ff3022c679876303265a8c9d687470116041c1e782f3114e156c6eb476381166072382c08b1bc50f06c3491be8393045ca7441938ff2041c0e487730782064c58d943911850f060c98af91636233c43d88c5112e) (ReplayFast.packedGroup 6 0x4dfc2db83e313de602c64e48f58a1e2d6c9c788cf102a158c74483e302b21fa467c82e309de38ec4dc80bf019a01b40dd8dd51b7e166c2d585ad0e8610f43e686311b32131a287c50f1bd24e3c46488f128e23b2c32c86b305ee4692287d38f119223c472186d928e23b2c32c86b309de1c2a0d8c50f15fa1e443b988f503622adc4f783cd27212ade3c888f50b6e2adc1758e4491eb1b643c883e30fd20b8c72a88dd13de23244789853154d143e759850f165a0bdca388ecb09de639432c86b31dc1143e2db8e410db21d84a388ecb0cb24b5435992092f4a47fc385850108d223d44e891f726d6227428785d89d675c5c57d4e89a71e231c45b937f1d0b35fcbb281692af6397c6df408b8a0a2fe40454aa589de2a92323c7b50b1e191c912889d2aba54b25add38f11864d1436c953f0f721ed42c782f7271e232447888c524ae209ca1784ef10da1acc9f6889d02362d6cc9f944d015600ba721d38f0db2232447888cf102a0bdc2778e851d12390c64d4e89a71e13bc17b88cf102a01ac9648dc89d0b1b649c788c911e233dc8298dc89d035a3444e4e73aeb6227272fc113256a2272720c5b72db22ba2552c2f71c8106c636c85b709de639484988c915d206c45524e559572391636c8afb09de21b435c8af09c870c1c0f68e418e221c3c32c86b304c6608415b4ab7adb22ada1e0d3f5078138fe4d8889c9c7716dc05584ef16cd38e634294709c4736cc6d89765285e35bc36794fe9c433f4c6b74e1b8dc2668a70cc0b91fe11f7e0a6990f0fbd01460a680512965383e4b68029149136766c38029170d31265a2802918912bbe0de8d9c91e72bbc7078d9511e5383e553945915dd380e26c8df4846b084c11a4c45829a024c974817a80b7019c06c805b1c052cfe6228029167d380ec4798cf071937c60148b409bdf07245cd4ddd876e5032122c66300e209126edd085235214448d94dd980e213a4331939c9b9b14142b785908be735bc64685f31b591d9e3b3856f275d36de01181cf25f136760a68ab49b2f0be4c584d898b6a02bc5b34d7789d613946f54d7587425cfa6b2c3a123b5358e862889c828f1dd40a34d539aa65d546aa4d3f8b3257d2415c82b10225aaa2c4c0cf0b1122c605c8d0f1fe1226e458858d113523b648188ec911715644454d3d82264e4ca654d2dabbe4fcc3d54d1d8ece66d249cc9391e3d240e0af806b12050cfe7bb8f57067e3d02510c50d0052046c5104d17805236a268ad7291f61344e2b48119075e662a451c17521a9162621a85650b9605243ba8589114533ee1738bc8900f1b644034cf38aea1ec2678c0291add27ae3318f2e8f2b10d426a85c70ad20504065957313d6228c3ca858880af00a45c8405380a6015c9344cef8cb24eba2aec55d0236059a66bc4db2629333e0148b94996b0524ac44a3b947600a44b24cb39a960ebc6fd4cb18aee574256dd75f15b5234e0af88d3073e3622652cd4b072e36025b1c189185514a62fd96d682bb14a45b1405980b2057264fc0ed1ffd1ffe276865f00da1ffc9d54c958eea5262643c029173932160148b3698cb00a45cf4c61873a470a457c029115d313e26d94f4989700a45b74c3380522e4a5f2c0f11e9d222e2dc888a97c700a45be4bd9805229e25d2c0eb01e23c42077c0ef1efd2e264698ab096c30b9c5904b1180d601bc5884b51976a01c45424b4d8282158ca894a5385520c4a04ec0db2f3a027425f4a1797f221f202accb30ca601541e38a53142d2c6e34885790e352bfe26884e51c0128d658383a31b0d1f862e887e114691c6e989871a8da7105420b86d28da300443684ae7854618a434393ca955b1d542bf4aa98c6240b2538c6cb2bf5298613a830e80c3192c8dd405f8c960f1c030805e94a751cc7898218946f09d41374a358b5e027c37c4a31803a1be2501ca0310c928be029932c8f4f00eca4540858f4a1e9ca478084919b233469986390f5528a646c876d2b2d2886a658ace80bf017c9704a178f6215e40444a1589da3862501c401050d27ee108821300223a22224c56b089105e6007801d016905ce0bc81730aa527e60088009010d27de322864d0f6127d672f81fb03fe1d943d549e184ea09b247dc62f11f5272e2e99502938b1914317869293835b2c355959b32f526be93c838a935737e47048df12b66383a4c6d59708d25372042c085011215f4c0f4989889613ea4bfc44b0859252615580b89283565c9dd94da927f11a494c493589ca386a48cc63505522332488c29b24c124163228255282918ce3199574920729c40368b4c86df0dbca5e4495955a0e6c24a48ed94fa01bc538487380d621ca465c0cd1745229e4538b8e916b2e3c457c3d7173d229e1e78b7c8d5b1ab4c4d488795fe01bc554487981920334620487380da329242cc6c32625215ec0d8c32909f2f4c36d8bc4905b1a94acd80bd04e520a67828b98904b312c61647f9ab364ada3f5cf8b1f4e14447d747c3971230fa3b1c00b2f811cd613a87d124c64432389c27506291b7e5f281fb008a05ea36ecb510b211b562b8889c8d8315c4a6d99b932f11ac61f08def2bb51a8e35c901c8d3315f43af965f17b24e1a028c0510371199e04e975a8c8724fca9443df87be58ca31ec0291b55188e28289ca8c3301b40358c9e8bfb06a492045298db21b8470142d985ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f4c6da83651d9636b4359811b033109a694c826883334e3c46488f10ec200a4ad186cf0baa510c3d585790cb206644d541318ec202c4c62808b0ba600a40ac8d0d026236c45768db51b5a4e3c4d8811b118e2324446937f11e21b641888c8d259e0b1a188c76105e237646d38579275e1964271871082631e0c282939313a21d9c2aa81310c5a10ba163c9d31b4d0666ba1870a81630f1c9c788c726fe0664058808b0f7652549dd82e72e5a0b1a0d8c5d5276d066605881b10052022c0c995bd0ec21eeca4a85f3204a652a094c5b72b66106c26e9039086e10e408b849d0e921d2c24540b186220f1c0d8808b0ba600a49c788c3118a4d144598a0b141e28445068db51b6617dc6b7815917f2285c1738505016223cc6d340b18eda05640458029141a28444138ce90b6e17546d492bf01621374089813102520664aa8858f083254bc5af83cd0a7e4a7c6db4a178baa00a44d8811b13a6369c34481cf1a1e02e47d287971f51274ead98da891670f1c9c78311036200a404585d30b6e282c5078a11141a36d46d98c8d0bee20746b78da702b22fe445982e70a0a23ce778856d2f06224c43e93ec9167231c9bf811b284d0c461e381b10052022c9c788c310b656f43b087cb191a28445068db5216a35bc8c88a16858f00a46c0957b1bf506c6014808b1b620b1c0d88029011633a41e3831105d64e3c46488f1118e4dfc45b80291b66388c6b78da72af605a4bf6888086230f1c9c788c911e20b1c014808b19d253fc36782eb06211b1e3a3876d13622202271c4e31b510b1e014808b1b62022c0148ce903264e3c462882711864d140d88db31b6a1b64a9f858f0f6a4eec440993f016236a20d8c1b10052022c67483c7058e1d842508029271e230c9a28db11c4236d2250d5a326d21eaa163c3c701161d849678d0d005236c49c788c911e200a46da8da705d61b6427482c6878f022c0c941b1836200a404585b7032636c46b7984f191906c6014808b19d206c41f481931b6232346da82f10db24e3c46488f1062313bc163d1551b5106c6045831102b200a42e985b7032636c464681b11b662d6440e81130236369c95a8880836300a46468db105e21d843c1838d1b9a4e3c6d688c71362046c446937f1bb2369c2bc93af0b220f1c0478e8e8117022c0d8830d058e07b4b4a96810fd20254ad842c7811606c418687e909420c34ade82c7146a0c3467b971f05d233046de80b91b92139446f8fe709e6374a163c30d058e3362250cab9058f02ac1748e188363022c163830b03625ffcc6296a30fd21d1c3b6889d15fa046c8628b651166200cabd9427191511ce36396b483630b1c04596a30362022c163830b0fd24f241e696a30eda63142ea84730e8e2bec5538adf2f76520a172c4e51b110b1e04582e5058e12840d887cb0e4602e4687851ba032401c3cb902089432ae42db88f301562d6c57984f30172146c57842e5858e0b942508c6f11630edc177919e89430b1c17281b10f96235410ec0b9043a22c2172cab90fd22a9c6ba8ade858f2adc163840107c6022c0148c9505ca191ccd8963d21cd0b9655b83e3058e3254200808b143a66c464d839f1af90b1e55b83e707c6022c16382e5191e31bc67389d31a4a503c54584a0991f2adc16382e507ce37a404583e728e202ac34282e9198236fa172c3e715f90b1e55b83e3011600a46ea82e518de27549c7840d1186029c42d82c7216a3392172cdd50ac62adc1f1808b01560ba4660840d035e371ca388ecb01721a1472c871511aa3fb47bf8d71191e0b541724dd59572022c2db8afb1c7223ca6e3cc9b2c8e35f255bc08b080a2adc64a4d95a42636545364cc1a8b63654bd64ab785c64e3c467881533622adc64d4c95811666c457d4b65998636948828e3496b7033426c85b701560ba4c924adb83e60d9a55bc06b1b9229b627292c894c70c4c202408baffe022a51ad38f0ac61dd4b63874713e928ae3a38a2582260d9a4fac8c7116e0e8c7e286592c05022e2ea808a914715c445145b98b724a120aec6fd02b926e6bf28a34931b01044fa45598ab250c247ac3d32cad234e1d18c94917b0ec446947d7b12e2b6a224c5bf08911e8e4c692988e8b4eb4b8646af8f7a1d12323cc6f061a33a22e2d2e704c1055e1b4815686a30cc41a845878f025112287c15f14c510462da87a2840315bc45e402f893200ba0fbc331040106c63a3876d1c7d00fe0fb8367007e0ab2045c1b10116143a163c7612f16170c2b794031f7e0764b67408ba71e231c9bf808b1af60b1c2088e4d2dee05a4abd8e5f1c4d0b1e6bd8ecb0d66379c9c788c5112e230c9a2877b07ba371c3ec80ad09ca45f2045c5d32e2e0f8c0ac988f0b0e27bc1638cc1011639322c3cde72e2e4e3c46193451bca33d43b980ab0b0e22749dd87b5312a1f5ca9780b905a63f7a2c3c11b2d7e371a045ca6d271e231c9bf85b7103a509c0458e26858f623c5fc938f119e2054462882711864d146f287731456161c64c813b03da0c1c91286472d6a0abca9687d90fae1abc35580a5058e1b8416e80fb1ba22d9426495cf1b75161e515938f118e4dfc2db881d284e36ec045c11b01162272208d38f118e1dec2e281450ac6230c9a283dd0fb2161c3fd8411144a17dc6f2450f95f206c60d8938f118e22dc9bf850f16b623d4742938f118e) (q (ReplayFast.packedGroup 6 0x140de814d0592060c0bd925b0ae20c9c34a93a50422089a031c48302fe00140de814d0ba616dc55a889d00c6320c2aa8313005a17ce87390bb1d4a08b421390f68aab05fc2db8005090606f40a68ab5113a018c164cc8300ca0b22031c1bd029a496c34a8063062600b487383579e72090c87b4063829a06f492d869502f6044c2ab85d5243a23fc462874724ae018c1ab8555044f089c64c82f718fe433486590b28aab39742808c8080c705ec092812b029a060c29e863f1f7e077c302860b0c2242a41098063313628649b74427884e1a52241c005029a06f40bf857d078e17a4032931d090614fc164c2c91af651ac64c42c9800a06f40a698e509de0bdc46782c92c6914fe18990e7217642b4857821f0059120e0de842f8afa0c6c2f442c9817e42cc16482cd2b7e42f2213c6f12e1e2b02205d66f2e6a1f2a1aec35d1cf5018e0a68062878f174c72e91b92ba50eaebe3907083673c7c80382432031018e0d9806309050de6acd85ae86371034a3b8ecb0ec21df448c8fbe858f1e04a5341b59f7e18d44604199837a0f8cb628a1b0ae25744954824b081505fe7db8004811706f40a683e325f206e49a89809025616ac0bf914902f614f42bd838d1c2e280402d4005836a158c00283790331001604585d5000a4eda045c08b058e001418d87d7033206d408c8029078d0c6e04580050baa073c0148199058e06d40ac81190ac60c6c2db938f058a231c6d988b726fe0ebcbf395590ee6518c3d082e70e8e019403686590b86369c21396e9079a36a44298daa858f0eac002831b03320b1c0da431b836a1754002831b0052073c0cc97eb1b650c6e18d83ab833206d42b18379805200141d5431b8f0600140da8029271e0b144648db111e213bc9c68659334a175400281cf005206d40cc808b023204dc6d693df20d506d6002819283330de4002d7ff0009035e02080b4800b00140988563011616dc9c788c5118e22dc9bf80d7023225f46bf81991afa39b41d79559113a518c3a3940b0ada35cc5af841909ca55f20ccc7c9113a04dc099d3df2129035e098938f118e4dfc002808b01ae04cc0cc956d0f923a020ccd38f118e4dfc63899971a4d035e0458131000a035a099cd451a4e5bdcabd8d39113a15b418d40d78332350a002c0d7000a04c408c83e30b6e4e3c29f88c726fe58fc09986c90f961d1c995921f193504ce08c83c5243e31ba06bc131000a04642db85d5271e14fc46288c701ae379c6f484ef075e5f9cb219463113a196432f80651b7e15b498399411b95035e1f18131000a14fc2db808b02324e3c4638555311e035c18381590276232447888cf102a4dfc45b81b50b8610bc1d795592c86518c3a3865900ca098c0f881ef2fd204cc010810d1126318c1c4442f8b86174c6f28a330db20bdc277870f154a1acc0f881ef112610bc3e887590c2a123cbad988b0c1e42020dad38f118a495c08c889d026e4a746f282f7036915569c788c726fe046490f88c50b6e175464e8c99193613bc73683af0ee6590c3ff889d28c61964bc380650ada4c1cca08c9081af4e3c4628119078a231c2db85d519ee33d467c8e6d075e1dccb2187ff09de2274a31865919d601942b69307328233b2002c3e3000a58fc06b4437a23e5f3435440d7811604c4002815907c6174c06b86c906161f2c3a1874717e606ec4d886ad2b3639ca06bccc72e4e31c40358d951a750016098853f0116351c9c788c911e2231441388c3268a350c2778555000a1b646a289df13b610da002c55509de4e3c46488f111864d1408a86d905ee4e346a289df13b6196c32e953f01ae10e43dc87b7018600146ca455589de4e3c46488f105fa1b648aa8d3a8a7f05641f1878330ca0e3444e89b10fd21d1cb2a87cb0f564c4455484e38af2395a245d56d0d0e0c3495e8639040659a400382191d71110e035830325ad10dea9f87f5087110be37b84430266421a0dad3df2105035e46e88c911e2233c40a88c3268a13bc17b80d7261a10e2098d7ff085e06d40458afd086e2b7c2458af902621f243648afb0f96158446e87472f8a231a245c42f15fa10dc56f85b72db110de04583e3086e2be49e48130886f06d4c328afb11ba232447888c7116e230c9a287730ac224cc49b84ef078a10dc1a994df08734e3436c82f70cba196cce2953e886f163ca55442f836a2274b928af088131ba437295cc878f5af46b743aba71e231c2048d6e858f04642db80290f060b1cab694a1191a369c1d58672858f00a43a3875f058d0de604583188637170ccb4431189d2197cb8d42d787ba5a220ccd38f11864d140cc8d26836b022c56641999fa6351a098cab9078a2b32058c0291919022e058808b005204c40cc8aed1ade36cc2b1938f028a1dd41d196c71186231cb5e874710b622dc9bf81131f8a3eec32c806506c60c6c1bb837924e6081464681ed04ba0b8c16b930d1b5106c617b930d14da031c061939500e506660cc808b00522bb4188938f118a209c4619345026217540ac80b103621b240e781b4862300a43a3876d058f26c46d641b5805236d46d9869d036a0f34a97858f0f6a4fb46d495491b5906c60148db31b6a1dcc9c788c3268a28345088bf90b6e36c436394e531a61f2c1e68c8d027648920ccc08b036104c6058808b02620f1c0148d6f318a36c49c788c3268a) (ReplayFast.packedGroup 6 0x19765488eab180d196e6628cb51999191e0628d6a8c7f00145f78b5b1841187e06d88d118b9107e279841e8beb0e8417785f48c1f16dc94685da8bef176c461927f018a60422f9c11b106220cc413937f2ed11556463937f118a209c461927f0312046c0a09517321264fa265d6d9180912860028c3a8907001461b43f9800a17540da417ba4fe06241fc93b11a6903ee095848302f501ee0f9807b1cea03ea246d6271b49120e01d803906cd107e9a48685305d0fe682392f71af50cbe3b08210859b077c0ec863e836b04dcacf4125859a504c3b08eab1d963c84c6295bd024a1df419781b486af62a43d3817a859b071ccd542278cc235920d2c3a32d7906363bf95a328e21d84a3b8645298a12842bc8691038e5aca094caad158900160318129005236d45088a0d000a525c01740058906018c002818d292a00a46d98dad1ade051c69b418d800a120c0948063005238547068cdb1aad001601782c5292a00a40318a0d090636cc2b085b7142236b46d484e5015a00146d594cf06ae524c6d381a50f950016056802900c600bc00285b707f20b34b9d8c8c831713bcc5040fb82562b6a017c2c50906018c00280291b6636c42b084ef31ca231446388b7005e14142b8818b031a369c21e80fb1d2e34dc6b792f30e8e147c5af8113083255f46d4418d80c600a41628db1000a0bdc01784831b66639446488f1118e22dca1786cf29fe35bc3ba9001072e4eb469b418b80c600a46d88dab00c600a417b88df1b5103ee0978226805f018c0148db1090636cc16298e5118e22dc4629257112e15845078a0b000a16dc6d6941905ee00bc6d38227022614546d494df083e4c342c6818d0316031cba787f3258d00be0318029058a36c401782f70f76120c6d998e5119223c42db85d5285e3b8c36786b32ace35bc3ba85d70e8e1f442cb8da90e0a4b02017c0630052120c6d98db1058a639446292571b5a231c45b8561000a16dc6d584cb0896089c089851531ca233c40a88c3113e13bc17b8a5d0db603345ad848d10da00bc07d44cb80c600a46d584831b6636c44068da6844f36c46d98a11141a053411397791ade51bc64642c582520b12244c5d71a0a3b8a241c12900c600a46da848308c636b2241c063025200a46da80051cfe34dcb928da887f342e446f437b89e6405a126c0ad0052093481c841b242e3ad4244861e849b0484ad9412980c600142db802906f636cc3b9970b118a04a41268dad275a34dc1fc8da909ca02b426587472cc20eb464681d309050fe6002812900c600a41268dad275a34dc1bd8db30b6e5c2c46388b7118a1dcc2b0814d1b6213bc241943b1b5202b426587470f32572432c9222849b0014094857b00c600a41bd8db30b6e5c2c4678815118a495c5068a11283234dc1fc8dab049a13cc58e8da909ca074c64682ef25921554032875b0cf64cd22aac4f3087a4c3405f96ef09810936031802906f636cc2db970b000a04a42bd88cf102a36c46d496bf022609321fcc5b706d904a6031802906f636cc2db970b118e22dc4628561141a2844002814d0ba6369c27581290a0a4eb42b88d3707f236a405684cb0e8e1da43ac92f31ade14b44498615091e5d6c0c3835329bd132e2b8851f16be044c20c95508253018c0148da709d60dec6d985b72e16231c44688c524ae225c5078a0b1b5a506469b8da9120e02b481c95b3083632343a38113023e5964094836701725dd4acb8ffc87f3018c014837b0b6e0fe21bdc06300520dec6d689d12726106408995cb1b510dee26580050afa018c2db80290aae487446188c511924d1492b88f10bee17cc69b81212cee14543a3841906f636c42be84ef0aa917ce90e800500c600a45068a11280a36c427785f2849b00140a6806300520604bbc8065049a32322fbc0630052369c275921d000a17cc69b812113a517ce46488f111864d142be8a11141a50143b08db10aab3f4c9c68cef1add132e03180290b6e120e1b68daa884f1b649a343c187823f4a1fccdb31b4e65546d543a5b1c60e94ab642c580c60b12068c57d0d0a52a403e807700460344248952a86db03342654357abe2508405f82e316cd0b3626c82ef019a6492164c747280109361818a6c844f15ec0a683e90f1653fc1c696f3029a5dec1fc81808423077ca23417f934e0ada07ac0210826274409c4063800a06f45fd806302fe00140de814d005210348739515061a5a7c86480f521f61c6438e849721f243dc85d8285045a191a07ac2cf05aa42ec72e902e80c700140de814d00c6089c183969f02fe439c86480f5042209441258093215e0eac1a1827d064e0b22108c0f5000a018c0de822721ce0c1c0a6818302f615c465d889d188a4f7c7d880ab198d03d6002817f00c6089c0de82e3029a0c1cb4f90c9042264442db8ab527ba227490e88cf102a0934032824b110603d2126d21d118a495c2ab817b1e72044c47f8515049a42ec16782cd21f640bcc8c95212c5643d2126c247049a42bc87b97a704fa114c6814211837a439c183814d263a17a4466811304ae092c8578211068609f4b6882c9998a439c86e836d2175089e00281bd081903d607a80fd015613bc2758d00842315f455a889d11fe1d1c3d7877d1f7d018e0bf8005037a05342e9848300c60c4c0168ea50be6439c2138c8306ad018e031848302fe))) (q (ReplayFast.packedGroup 6 0x6242ab85b70bb6231492b88c3018e50648468d46818f06242ab85b70bb6230c8468de8818702a444e81210aae16dc2ed88c524ae00140da9419180d02a60548117031222742ab85b70bb6230c93f81530bed02a608b80c7113a155c2db85db118e22dc46292570152001406196a30eb61d1c18586c913aa0b349e483f515ea53349d4872a8187001444e80a9018e045c2ea8e6501723ec40e39007023e1394b5f90170226030c27980db0c7e3e241d08cb7061a4124c1840c39cca02e408f889d2cea2afc20d8bf5183a0ba40618ff1061a2f7208fcbf7183e0ba40618ff1061a2f7a08bc3e5022e047c6e580c909ca4c34b1d86d6823f045c1f284a0822f16dc44e85570bb6230c93f92c5018e1dcc054889d0aae16dc2ed88c5112e1bf40028c2f06da139405696bf1862044c08b80b930fe58bc13a93c9049a0f346168813268d045e80b84f32cea215c55f40c7913a155c2db85db118649fc09080052db6031c08b811f02a65a14246411f824206d2063c89d02420f940634117800a5b6c2ab85b70bb6230c93f9929036902a6054889d022e00041e6811f0267155c2db85db1186049693f8124823f22742ab85b70bb6231492b811f28320014603411f913a155c2db85db118649fc0908005036a5b6c0a94117913a02a409085570b6e176c4629257118649fc00280c72832301c9628d46818f155c2db85db118606d40628de881870e8480340a9866222742ab85b70052176c46188c524fe209c92b80c3031202a406388ff249a1454a6f80ab0c4a0f2443492930842112c84681532eb9031e0618189113a155c2db85db118649fc0a9817b018613bc44e85570b6e176c4678815032e5aaa061c89d000a031c061889d0266057c08f8117000a261c4c58121187230dc13a889d0aae16dc2ed88c911e2233c40a88c3268a0bdc09f8c3b07ca306416481b1185d0bf610d83a1040e1e248b041b18eea12240d842c985ee13bc2db85db119223c446388b7000a086c470946f0cc21e248988c1f22d60b6c986418b89de16dc2ed88c911e2230c9a284390db25d64a6f413f89de10e49c686610cbe06c2061c89d0266057c002813f07ca00041e680c3018f5afc61740c3913a155c2db85db090613bc09081b5119e205446388b71186216c002811f022e0b2405582fd031603fc4c589871832031c06183b30eea1fc4244911c8593227408b811f0aae16dc2ed88cf102a231c45b88c310b600144bb897b17de0bdc1d98775091206c45fb413f913a155c2db85db119223c409f41b5800a30e209fc00517e230dc61d84ef05fa1b648aa8c2e826722742ab85b70bb6230c93f82c90baa00140e3813f2d66048444e81330aae16dc2ed88c726fe001408d96bf036a315209fc89d0aae16dc2ed88c324fe04fc164c1890aaa19740a9d5e1000104fe44e85570b6e176c463937f118a495c2ea8005038e0484099815302361b1c86296bf0afe103409f83e51f7e094c87e8dc8836b314cc058bde82a700142db8c371872602c5ed413f913a155c2db85db119223c4090800517e2287461b8c3918761e5c09f4133800a2a42092c0c9103d015602a8180824306d42be889d06c604842ea800502a6049409988ff2eae0cbc16441b5913a0d8c09081b486c717540028153024a22741b181131f250d8e2ea800502a60d8c09285f30baa00140a98125113a155c2db85db118649fc1fc818909161b249e487cb079a0fd457294bb13ad122e44e85570b6e176c1fc8189118649fc2ea800502a60d8c2be99b3024a122c48785f70efe44bcad197191d864d2432d871d11fa44322fbc5b70bed17ce2be94650f061a3c0a895b5030201541c592890997004ca2e43f98baa00140a98125180d0d8e2ea800502a6049444e9397036b17540028153024a06d2197c00f01e90686a3a992d0f95063660a84cb182d054e44e8153066206340d096d1024223fc9ef91c0834319fc44e418d913a054c090833107f105eec948de682a72274002832f031205ec98183cd1926054c0c68e7d218639fc3aa80c9034249fc4618a6b099213bc22089ed223235820a9c1890aae05040a9945e831b1754002818d07ca22742ab8ad9105e2b2a0bdc32f113a001432385f306c6155c2db85db11fe230c3a3868f02f50d8e3b094711d5608447908363298a0fd43be840519c21bc47df45f3913a155c19781890c8e537c00285d50e0a06d20a9c5f302a51c162ea8005038e22743b094711d961ab420396ef25aa0f341fa8c9328f2532429e85791fca47842638a0502a62c52323c32f113a155c00281130e0a15f41b185b70bb6230c467881502f6191c0a884ef2e8e06021b1ceab07ea0d8a382c89d02360cbc2ab865c8d5b1d84a388ecb06ce10341298a528cbb06242db85db118649fcc948afc865f227400285d5065e19740af811b031a06d232ec32f2b461b3c44e8557000a16dc2ea865d1d8639fc32c8c1509de0bdc339c9ad0bb519760c68a8c865f197400286ad07ea22742ea88ff0e8e54440af94750ce61df46038ce10f560cbc7df8405298a1bc61ae8ea88d5b001432e889d0226046c339c3f51522301c1b1c57d0ec251c4765947706ce0d8c20294c50efa0aa4562465d913a001432e815f023617540e383e5113a23fc83881b50e8e53247f294711d9641bc1be91e125aa42ec81782db21f5) (q (ReplayFast.packedGroup 6 0xb42878f05186900b6016808b0481016e0ac83e325f206e4b62805b26a1090603195151735022e016808b01a7018c5ce408b921600b4031808b07c60564201824103720c1c05f92a90886238444e93ad14f1022e48587730ac200b40458241079a60a4a72408b8ac2018c45c8b7c80b7016c04580d2921700b4031848baffe2e7a016c50f2a2a30dc016850f1872143c59b86d905ee1dcc2b085b70916109c3308ab691c31b643b9856109de16cc535842711920f3447888e10481204e3b9856107ba109c2db85b5167500b62879515005a31a463583e51af60bf43f9402d8a1e00b40c6c3e5187500b62879515005a2d0c61385b7139900b62879515005a10343f983070cc244c487b402daa2a2d1461480a90b6e3e3417b802d219a0e5c1d1818d275a2a8a307c90b079a101a287c19b142a143c203840d0aba0c1c3f9931f2a2a183c3fc80c907ea61dc81789d7228e4784a8381351e721ab40358ad68c1f066c203855d079a4c7ca8a860f179e204c724460f913a02a4873921d17a64f7c46484ef13922dea2aed86507e9143e50a95150a1e183c5008a1d14a6391c782855d1651294ec388dc8943b392c782855d16592806307850f142a54545e68bd117aa53e478285c129da13243f98b5132b9183e2878a152a2a2e740c48de9211a230cc728de48a1f2854a8a860f14022e6c0c48a1d0ee654543588dd11bbe433c7828dbb15f25acc2874a1daa2a39247828b2b0abb15743f94a018c1e28740c488d1140228546f14a01aa2a1704a7687f32d66280250ec60f142a2e7c1f08b99121753e426492a50fe5183ea8a8a1d0ac2242c529860f1735242e50a95151bce28540cd85613046230c4678815121602a406488fd169a0194bfa8afc957f1584c39843931492ade1e68240956b2f4c5e5961917a12a3e0a483672bde49fc41c88c3124263947e98e4a86cf05245ea8bcd0ef60d9cb6c4a5d970e2e34529d2f709de55aa51ad73d093528ae27798033149287650a819b2e2128561f2840d0fe60c1c3c48a150b82287250ac40d060e1fcca8a8a14943b512c15487b8942b0f9450e8a2b0af262e487a8935926a2852515d5a30336510c3aa875d15922896937915726e528763c4913121ee439c11690ba8b1f58142c7884094375eccc1d4a199b8a36e4bde8dd6942b285471284e11c5d21ce0368f6481771e4434a808910e651b405d8f58942f28949cd4a018cc250b24fac3dd06e527b60af89db0fe5109e277842693bf5ef451595b2847f08fc7b949db84360e7c035982a93af103418381f692735e1449c80e701da3e2211bd1611e9208dc88549d39fee0e8c17b802d2199273661c93531bc926c66c78d5b1f86370a4d6c5b326a50b3608c8569075e0b323fcd23911390d9e2c0953c86c31fe4139403f83da0c1c1b38361052e5994be0803f2a3e54b24d5cb7d07462e72194c3292e121d043d649a78bee2dba193d387064e41d233ac67530c125ee8479585212925e66b58c17166235724bbc2f717a5053e20a841308f101d603a814e926f2ddc5bd8b792a662dca499c2f71acd193e328864f02e609821b0c367021a0d82496c775118e593c4fa490b966e241e0628b9e91fb13bca9148f380fe17a246fc49b16f9235e0c488d18ee62102466c1c103863d748ef808931825b8c92386f6916701ac1cf8f5d1906474a441c7810af26172434c1bd15ed217661a83db1af1122e2db85610915087e10f8f408bbb0f842ee47ffa27e476c11b8f728abb050403582ef0192545c419883526fe20442ae87ff01f909360358c291b4a062406483b70499215e5518b2b16622c62429c3a1040e3f4c1ee88b932a6246a417c3dd2de2319a1e0c3dd0db20f020abc20702ad19ce1db8672903f0edc03585690312531a409cb311c6520362be83570f561eb466495948fff5f8c44e47f5abc637223f9c02d08191fc63ba885c8f7342ec857821f21cd1e8685d97d9205d1d2e97a96ba8aff1bdc0648b57109e15fc81d4749823a518a385c6c3244a4df4c354473904a3dca0f8c5fb03e211ca382c141202a48ec0cf448384362a3c10384828ce7485433988c70a6a5152378d36b31490b1e5e78bd517a655bc33941098a0a15bc2e1875f13a24e4cbc594030f9a1f2cb6e97ef008e48942cf95f902120b1a36bcb99173629e45be8563332e4e04c11402f9bd235f46f28de109de00bc2db954518711b1ea2886c90892273233fd76d011119ce2b0866128f6608a32ecb9f173a2e645be9619166d196e364863f0c8f2b943e546438f76174428285c30ae2188ca25882d0c8518fe00d800d016a128a312d3fd15f517de60395e91a8515fe1038b8c8943036c5a180c929a9125e5ce8a79173e2e6c59b848d8ee65232191c3e30645122e277867289070bbc241915089132df41ee8b9e8907235c24b8e5d22ea46dc16a904488731394210c4ef177909a6023826887f32f5c1f08c7c8767578c723436d8ac2584cb26890a86c71b645e5432f99862d545f4897919110b36a1f923b2a2d0b265888f38849b15a491e41b59eee3da42888f30836301ac07b417b87ba2a3a0a9d36131a104fe4968b2c8267455c75341218ac6050495996cc823f158c0a0985b2d99045e1fa93c8818f4b4c94484cb0301030e2b18141339902a6054889d0242030c06380c3113a00041e68132818f) (ReplayFast.packedGroup 6 0x18c5be40859b46018c5c6402f805e02120bdd3a11f7d05ce3a3876d1ac5045e5938063150d01ee03d8053005e00b40b981c1022e05ec5508c6d18d20a741cf8be907ea27ba0bdc02d0382170408b817b074609341ee83f523a90936635861f2c3a5db4628417b805a07042e0811715462a7c0bd82f70db2214ca998a89152a0c1c120d76d1a3d05ce017802d038e05cc069c0d31bc105ce016802f038e05cc03d83a30482093401682591bbe0e8c14ed6170802636a12cc3a31c920bdc7fb919f060e32f2120c173074600b401781c70482093618586c92792467c3e581af0e8e41540739008848305cc016802f038e018c120824d17350906016802f038e018c0b983a300f60b1c120830716ad09362b497f084830e8c2b48bd3058e608c5ab88c7125a22dc9bf8b7b2da605a20cfc6f1123d05ce016802f038e2bdc0a3c06314f104fe5918063150501ee029802f005a5ffc00087bb080201ec2e098991e8e334ca2587470d661b2c09f817318d22d0c4d08c552db629c482789bb18b6051c44e4173874640248cf80ed01ce401c82a987f2c5d04fe35987bb0ba2249c54f8a9714de120c17b8a71015a139c8278a891dca46b47f88a9927b261fc90782ab09665cbcb5d825880f700b4bff802f038d014e03d819b005e014c1fa93c91af61014183813f1afa066c5be8173091a31fa0b9c24d191504fe5748a772ca62c7c575405380f6066c017802d0ba200043dd83cd0802581c2e098991e8e334ca2587471af61b2c361813f02e624ac44e856b2f164eec31184a314e24f3c512893900a60a720b9c6b311be25445c1883514e20bdc27396ea828f5e2cafe413f94ee2cc4571408b8ee6163a03dc19b005e01ec04583f52d0a4f2420291d5060e04fc1cf8cbf19861b64197413f965204fc542408b805a00043dd8401011617047a38cd32896051c3fa8de4828f066c5e88971177e032417b84e714e241149ec91ac80f7066c017807b07ea1014183814707465a0c8ea414795fa217c3128aa68117066c042c1c7005901ee017802d00021eec1e6960731323d1c3a3814900f657bc41988b724422be4af18af080f7237caec8a78805f00bc01681bd1e0a30d40178f051af20214017802d037a3c14417807b022e022a03dc775005a01ec0c48085037a00bc782882f0292067c419938507ea4f244f793fd1bbe210465e408b951e391a042c02f005a3c1404580851af1022e00084010f76174416440858b96052403d8189005e00b40de8f0510ba52ec41c883124ae20cc45b80010802227412780850d925ce43e585950e8e378428185d10eea156c29b87990a26145c21986590832044c1b8872b2d921f8c0b9408580f600bc7828085076638c2042c02d113a06240de8f0510ba52ec41988b7000210040a380851bbe156c0c494bb106622dca378b311956032417b81ed208a49c450492b8810b359caf189b080f720a4017c02d037a3c14042807b011602a408b802f1831022e03d8085005a06f40458117168101ee01685d100021eec2008351005a000420087bb010a06f45a18b3516761584c4988c7116e01ec5998fc325e622743a393b880f72cecc4988c911e2233c40a88c7116e2cd417e8b2f0eea15844a289432e7607b403d8b41154a05fc3678a70810b00b40de8f050482045c0424241805a174400087bb080209041a8c0a9059314142e193ad0ae25e2c06e87cf19a6190c31186c309464f3c30a8a712636193a120c8df24fe230c90e9893113a2efc4b38965292e2afa017cc37005e639446388b7118a13bc9d685c30ac2301c97987470a3e65e408984192afa30ba0abc58107bd022e5a18b3510262d12042c0851af62ad4ce78de4810b0214c7288c30b6e4d4c0628d7e810b021452e8b8a810b28ac1b3402d8a1e00b498f8407011602141f18c34810b00b4206931f0116021418387f30a1e0b2412083511a5e055c56b42c9953a22cc6124241b13e103418395150ec23b2c356947104220d7436586c3044f3efc30286111635022e01680850116627c03195150fe64c7c36b408b805a143c045986501522cda045c085005a103418387f30a1e101c873835101162cd460280a906ca1572045c39f040e2a3485d8e5928e10216016840d060e1fcc98f850f0afa1cf404582270482174c0a6931d0bd20c6c85696d1007203d4c568d79040e45848858393047227a44df80850341090698f899d133630940d082070ec20d5c8b0910b0686304a113cf130425022e016873d0afa103418395150116053498e85e9078e0c6c29f408b805a1cf42068307080e1fcc28795150116089c2ae80a91681089e1e6808b0aba02a444e8b35168a155c2d9877b084d022e73f8789101a1ee202dc5691bb900b602d802d1bc2022c02d82408117016c0168f051bc1016e045989f044e016c01695151af6377c2e094ed0fe65acc04489ed07423d740378b0e844f016c01695151e0a377a02dc08b313e016c307802d0886016e02d808b2ffe00b4a8a82c90b8253b43f996b301121a5433082271ee601ac57542c9964e274c6d1405b811600b4a8a8f0505920f8cc478403060e4aa4511805a8593022c0168f050592110e3f988531af10b2678297ff1bc509062e094ed0fe65acc04482c88117143ca8a808b04821704a7696b301121a5434b84728483143c0168c348117)))) (q (q (ReplayFast.packedGroup 6 0x22c08380ff0d961b0c3e3937d0f561eb496a857931720b6469689351af604fc893839502a503fe08385970b2a00bc05d840507ea00b40de81090116227409b81af035a59b41e687cb2e1225ec0a381533172140427e92190b0e524436792ef049a1dc43d282b32b2e1f7498380a5123a247c03280fe828f35040318438820f00bc05d840507ea00b40de8109011604dc31f81af1d4e06b4b3681070d961b0c0a398b90a02220c38d4147913a04dc75381472e124c4c4bd8883126a054e8d6909b05ee469c5bb41479d4e1eacb7787cd2d9e4b5444985792582192c696927732261e4a083cea70f961f3c3ae97090b4a16a4449897b1106161c280853d09821bdc226927723fd022e08b80850116051c1ca810681ff20449b580ff243a24ca0a3c08b01cf00146b440bb805e00b4bff83e500021eecad1877f038e100479096d128ea2d4c861865b0d5e4c6c31f80bb0f8e039c28084fd31c644645188bf281cf568c51287bb26361dfc7908441223249945f982af31c6241493b8f6d235a039c83040bb8f761f3c669922481172a1c4bb8b8d16f60e548cf407b815210e45dc8b35168a424c5a04061913a02a490e88c324fe031424d8b8c80bf10140aa830700be4ffc2a3405b9e0a38b4c6a402f805a00bc1f2805b0382018403d830b1872051c6f4407b805a016c0e080611872016c20283cd005a00bc0e0806100f63c1404581470d92514405d87cb0d8e02243a3889d162e58245aa84a1301a2ed20a3cb9d14a63792045c3e51bd101ee7828afa80c300bc02d802d0382170478283e500c20c2c1838401011601ec0a3815323aa0edc5f396892a661bdcbb68bdc82a707047de806b01a60edc46698c12dc60b7482a414798d62fac069867f0c3d01ee016802f07ca016c78281c100c20c2c183808b028e054c0c483e10e0a01ea0a9c4971695051e016802f07ca016c78281c100c20c2c183808b173e207c03d408b94f22a440a38afc80c300bc02d802d03823c141f2840500c202ec0458153186e170420283cd02e60636a998c2c82e71dccbb686f705b231641b98c5282a700bc02d802d03820632045c02d005e0f9402d8f05038210141e680610176054c2b485c101165a9441888331072495c45b892103ce54bc3da87cd0e8e05ccb0983af0bed079e02d8405079a00b401783e51e0a070403080bb02a6022c0f38405079a5a94419937f1062495c0a080c9059a09046b58e2703da05cc50b4241938e2cc470e41e7805a00bc1f2805b038210141e68f0500c202ec0a9808b0b825db406d86f7080a0f34b52883124ae0f9406482cd208a25e416081ed02e632a481e408b9736022c5cf415394f2215c54881478ee606244208af8817717343648f4728a218fc23881f10f9616943de81ef03da1dbc2b594672ee20e0429795c718be19c42e24061805e016c01681c11e0a0f9403080bb0d923d1ca2886c70f961efc044889d0e8e5ad4c5480d31696046c49588251e61034e0358eda817700b401783e500b63c140e08061080a0f342e088b1169601ec5f38beb2a661b6417b824117b901ee64c818911a23272030ca7900c251443639675154e0bbcbd891aa80c301845448aaf11ae2aca030c2ef233e01848d7866115f1018677285cd2376018434a878d1386348c2b9912302a63d5202dc07b01a6016c017807b07c64f246ef802f00f6016c1f1988f02b20f9405d8bf9028e04ec17b93c9060e07b46f1821b06620fdc0f3424da5de1bcc36182ae83cf09d451186d9244a0abc97791b122420f2441e81e6828f051c017807b00b60f8c9e48159005a06f42e9824d076e325a126cef3192e01ac3308f5d23b602248dd84772f0502ee0a3802f00f6016c1f1988f2792056401681bd0ba60f9405d830702762e646f1824d04b20ebc6a0425997320bdc6f187732f3e378c2e185051a82288c6dc86d9023215b48cd908321524bbc37992250562622c353424d8ee622743a68d408177051c017807b00b60f8cc4793c902b200b40de85d328da02ec5cc8ef3020e170cbc594370ada3bc4bc1818b91265b820a3c07b00b621a4016405b805e01ec03183e32792056401681bd028e09345cd9215118e233c46488b7102a23c412c877300b62d2c18381ed0315096690a88c911e2233c40a8bf9311e4f241f2897512ee19cc5ab8307027607b491296b5154a0adc15786ab109e0294acd85f1017e4b02126c06307c64f245cd8063033e2dbc90a88c911e2231c45b88c3268a13bc2b083af2fce584c44e87470b861b6417b870f2a7e1accc0a419f80c60f945cf418b8db22a92092c57111b25bd4a45997880f701ec6f0802f07ca37a461c991d1b9101ee03d802d038e00bc1f281252902062c0cf8c3503121b243e5874706161dcc06299290d6222ac41c8dcf12421f74a9786cf0f6a1cbcb5784f30b8628620cfcc350ee62c7c6ef418b805e0f9401681c700f6378c092c02f07ca02a446e85c311864d140c593c92d5e0f343da952f024a30ea0c5c0a9275a0f9413a819f20ca30dc60388dd118e22dc2b0898713160d4c0c5419f987603246f382f7261a372a03dc02f07ca2e745cc856100f60c2c36493c90f960f343a38b9f0ee65eec3cc86590e561ccc36784c9033e1f7203dc561166e2e6cc118053920e230a017c05300f600bc01681c1183100be03d802f1af2) (q (ReplayFast.packedGroup 6 0x1034186802d00b21b1402997291f4209f47ce86df03fe2b0c07d4059881a0c3401687cb17fe2b0c36f4053805a02e2017cfb31faa08e47ed4019a50e07fcb778009139e0362005c02f0152619400c800b00a60f9403180d30262029c1e685d5038e02a42e1802d0eda10349dd87cb061a1ed43df8059084a30dc0c68c3882631754005951101a700bc05493ad00160064c3283e5014f0f140d0406387ca002c017801900c630ec0c485b7015636fc27591bc80c70f940058c3b003200bc1f28063118a209c05480ab078a3484bf68d4680c702a4c3283e511ba37a2017c3e5173e002c59b991d172500660168b5d005a0f9467c800b015261942db802d19ee62ac5f8400b805a018c5ae805307c658fc0318b9b00c6067cc4f81bd00a605641f1813b2c7e002c5ce82eb0db200640dd80bf14f213bc2f8829910d900663a186b321c9002e1f1988f02b2174c01697170a82637c55687e927fe0cb401780190042063c005931304d607843e386a080a7014c1f1802d14c6034c02980631f6e029c5ce80530fd20f8c0ac80632e2e637cb2a9289026248ca053c02d07ee2da4c3280a7313d034e0298063005a3edc5ae806314f22d2c01683b701a66304a11826b200e02ee141918080a7054c1f28b9f166e014c53c8147173a02ec6d04147b0ca1fe2029c153169606b40168053173a6194755890f113a2dbc0f193df2265014e0a98b4b035a0f945cf805316de078c0a3405387ca2cdc9d6889d00a648720d6c02d02a62d720b9c2930506445a0a9c1530152170cc3283e5005a17540e3840d21ce0c4cbd481ad18de05cc1db8ab8835b432418f828304fa1b147d88e5b215d054e05493ad005a170c360986507ca054c0d080a92f16170c01691730e8e07dc200843718de33dc67c83ad06d9054e05493ad30ca0f940a981a1980e351c8328d4482a702a49d6802d0b861b041f28153078a0dd20b9cac7180254646924155853246d20a9d1d5068644ea0a3c02d075a1dcc985913305be227209fcfa305123e72063c571018d04c605f8b4b1b2e2e4a08bc0bb173d042614c91fc820f0e0c88640ff85165caa073ccd10715031e096977e81770f8459b408b9302260c01140859ada35ac6ac93090bad01ee36c84e9268d01862db81432ca62cac2eb8b1280bf0624abf96a480b74bdc47140598b6e33fa02ac06f15a100fe2e19736805f1eacb1b9311298a138a016c02f005a00fc2e6857500aa1e0ccc69301066a1ec43aa80590616100402f4059805e00fc2ba8055066a1704a8e80590c7e66cc27a80670a5d01660178405079a00fc02a93010eaa6194782998d026e15d419a83e5005a07042e085cd026601644bd89a680b3077c1bf93ff0b0e062a02ac02d007e0704017805506161004000813300b2347402d4059805e00fc01681c100aa0c2c200800102660c1c2e085751e0a042409b8329113a1abc03087470eba25ec05d818b0f02220c3d8808b2556192404280590f9e0a7c0638fc900f62aaa063cc1715ba24ac5bd40598b522dac263914700b102160638fc90109031e06d8c170afe24ac56e40bb925e2534495898080c30c2c01681c108020004099802f0aea1eac3e587ad298a1b0c15480e726f901562ba85c1080a0fd4ad198992896334cad4863f0c8a216201fc02f005a00fc3c1806106160c1c200906f00aa071c2e98159071a0e249ff85910af2022c3d592890026006410a8ce30c0609cc280893523d647fc16991888117531472b4055a0de1e0c2be81510d1e279c1c687552c5a0152030c02f007e1e0cc3280bb005a1fa40e3857d1d560544347806128ca56dc2f999b3018e4e947644061805e1a3c3aa8eab02be1fa4c3283690f2209d41fb813300c2140449a808b235a47641dd893310c602a443383ca80c315f40a8913528e60cd402e868f0eaa3aac4419965244a01843e7408b8a0224d48ec8333068a4734b16909a80c316542be878302a2164c2a994730d363b3c92f962d08ce497202ec5a50b3e59e4449403f805e00fc185830700ba1d84765947104221b2c36182a9044d0176016803f08020c1c05d802f00c206f4084813701fe1d74b84805d1106084c4bd808b278a458c435800518f503fe3d587cb25aa396414f82a9064e022c9e2916300f747bc167918480c300b401f8401060e0c2c05d802f038e15f407f875f0eba0184a4098d718f62aaa030c06100f503fe1858133005a100401787cb03420aa4073d26f064e26042ee89f2810b11348f7405dae12022402e897b278a475484b8f6302c62bdc0988a7480bb045c042808b13b65c04c6b403f817600b420283f5035e00fc36480e7003a05e402e886e81cf00bc01680bb080a0fd40d7803f0c7e03fc26481bd318a042444e81370d921f2cb84897b0116041c3e7859701ce13e4204872b098e1a1ca1e89390816085c63840e7b18a1b2420283cd2692107c3428771307a1cac35586cf2d020acc3ee9597014a247448f955510224dac03280e6820f1d743df88930cda220c39586e909f103fe36487cb318a1cbc36997930e66573434386ab17e5039e07b921d019a357a045c0e716f500fe01680bb005e10141fa81bd035e3a9c31f808b0ec23b2ca3896ef0d961b0c96a8a9b26fa486401f94771cb215e449a8b0c811718fc01680bb005e10141fa81af1d4e06f40848137113a) (ReplayFast.packedGroup 6 0x19c209800f0042007400b80f51a125d8c09a896912ce41b44b140f581aa257c4b780590826383c685856328fa231c9bf966b12a603d44b18579033103d6007802100da4e6c795813d0a9a04d206ac41313a2035407a81331d4e00b402c800f004217fc09a8187040607fc3569471035e094c202418781ea183401685ff0d9a00b4007801d0166061a07ac02d001e00740598067082e183420a826f01ea05e6220915702f2131a07ac60d005a0074137800f016617fc07a8195041e0c340ff8186832b10143928719222903d6306802d003a09bc00780b302a6016430385ff002e0f8c10c80f502f21b4c75681af01063ae40ff81950e3209da0cac02d030d05e638b871f041d03d6016800f003a02cc0a9805900ce105c2ff8017222a66540418eb903fe0074b4c8725030d035630886130bfe035457a84bd07ce328a06ac0670efe01642e797ff07ca1104c5c99a680b303d4016815301aa05e4306801d0bfe09bc14380590d9903d606a931f0826274403385cf1d32342c707819503ce00a44c889ff148203d4033877f299e082a0f3c0d5263e065470780670b9e3a640078021003a005c456895f128a34441e8964b12ea1dfca678e7f12de067c4a7419581aa4c7c0ca40d581aa06fc0de81959c1e00144ad40d581aa070c511841313a202a44ad40d581aa072a0c3c60d003a09bc0f040f5ac96293a06ac067082e183420a801d0c0e005c06a8441098e490427a85e10de63b3475081711cfe019c2e78e99082e18343088507004217fc19587bb2606512c3c787e10d9a061c07a819505520ce44a740f5882627440bc80670b9e3a64007861100420ab410b81ed065603d40f38029032a06244c841e783ce42044a741958052279451e8a41032a28e210bc00f0c0e17fca94869128e1084e2be92dd16a5083e7e882b302a503ee07d9175050a46d2105ca4b149226449a989fe83cf257c182896e83c736b46d3841b1b51078615a81e102a506ee0dd83d51ca506ee61d83d718550686cc0921c833f155c2d985db119e21ec18293df07fd06663459306831b104c4258a9a82a70fcc5ae802919d2054c054856f0a0a0634209875f0b860664a3b8ecb10961a7410885490d424df20cccb5d005233a40548153198e1a643e4418d96ba00a4674818d01520fca0c6c9d102a70fcc5ae800517e22d740148ce9001633645ae99cf19ed051e0ac83e3037104ee26c85633146534a07dc279051e4632069c3e501a60c744ab40b181622d2a073cdf700522eea06ec029176d034e3dd878b299a4a3c2b880a101ba170c3e7978b2c15031e6438db281732914002895c8143034c073800b005a14142b881512f0616842ce85d10b9a174c050852d0c06031c9d685c304da036ca4080b9014603ec28e818127c211ac2008ef91d0e039473840fb8f1a1824303860502a2049cb16820e81cf14142b8815101a65e0c2e885d30f1a18149d680e72c5a39a2073c5050ae20544bc18caf27c1034e2b88605018e4eb42e180d32c5a5f72069c13b0142034c0a8878d01ce0c3c18b86c90a0a15c429680fb2bfd039e069878d02a215c4282838b1b3e4bc2069c13b01421e3430280c702a215c49d680d30802054cae880e720f1034e0058f05275a06641f2802d0b8604ec09285710a0a0544296878d018e0e3497886550c964b8c06d859d0b3e16840a38c432e8202e40694153880258b483c413b81421e343028151275a083409d838b02a61004b1693e082a705440a993ad0c0a1e34106838b031a58b4105415381424eb4302815102761e34106838b031a067c128815306120f342b885050a5a3a44b169393034206b601480051b5d068637b84ff126e27c40d0914323be0d2484f41a1909e28141b1419f8ae258b499c418d81421e340a8820d071618149d69269031a0944b16959c831b15c428281510a5a054c05083090b9a59e410685c304be13ec451928282a71e340a8820d071615c4282852d0c0a4eb40a992050659054e2b880c70b865f740508315041a1d14338825f0f1a05441c593ad296e05d43d0414798de2ff47284131878a0efc5c740a18f1a181430180c702a215c49d6850501421d14098838b028e5e0cb3c855304b6111c65c86090c0e15c42e185052d26443431999790a3a1f1409393a2828f05442828571026214b42e688e70e1231bc12d86710c8a19dc67e84ff1e023b7c1618ebe82631e34978820d0dba3642050c0a10b8604c42cf87ce826314142b881510f1a4bc430293ad071658b40a885050ae25e0c06385c32fb9038e09880e301d63ffa098d05101e23e02050c5710a0a054429680c7275a170c36480a1024a0a0410681312f0659e4bee982709f64d5a098cee71daa0ae476240a1818e05442b885c30a0a0284152813132f2051cbb0413181421b2406381510ae2170c28287c50262483cbc1920b2fb904c61528ee71daa387c15f8f0e8143170c06382ad02a61f1405085cd0d9215c428281510a5a13f4098415382a215c42e185050a3e65e41348147af06167c3e64131818e170c3e280a11dce3c0c0788e78814315c428281510a5a02843c686090c0e5e0c2a985af2fba111c04f93e8818f05442e180c681f7167c2e187ce81a715c4bad8e6f05263ac2053c0a71efa0a6481a40a7852a0a4c7c3406380c60a541498faa80c73e7414c90aa80b3))) (q (ReplayFast.packedGroup 6 0x243a02ec05d051a0a3c807901b0a223e6213fc7eb050643048338511218d01766ed829904fd003e007805c807f003c01f418b801e062a196c00f0e150ca600796fe81a3003c0684327801e102218fc00f0fbd01460078050863b003c4d7431b801e272a18ac00f26e90c46007883e861f003c19b430b801e29c2183c00f0cd90bf60078fdc85d7003cb9042df801e4df216ec00f0f810b66007887c859b003ca4b42cb801e5272164c00f2eed0b1e00793188583003c50f42b9801e303215ac00f31a90ace00787d28563003c54d42af801e19ea152c00f26750a7e007961a853b003c93c428b801e10ea13dc00f2c2109de007934284df003cafe426d801e493a135c00f112509a6007875684bf003c9ae425b801e4c4a12cc00f279d093600792548483003c48b4237801e4892113c00f0c29008e0078022844708e41118fc684430a64809421f805a3a8a10ec7ff043a08e411d8f5c843b50d48994107805a041c0a94217987e00a459d420b88961a420f3c57d0f5d077e11481a504f6076e810847f202106968c7907f0a22461a0cac2cb21d505e615382471cb505ae11b82210456087a0a7c14f1f820a648a0414f852a0a4c80e4143805a3282099c1390266134426c8e2e8273136c27384ef1c5104ce71e84e51c5503d601c97f681bf1b240a940d58f16076c0ef83e902b20e3a030c061016b00a44ab40b38e4a0782030c0611419024e0ee81d909465a4c0a9408b855e44340a9406193ba07740ec81df00c20d0c199912c80bf0f8402f40858ef627d203dc02d11a9019e0168e6080c300b40a98059a26609f48c04021801e51c40058761005a2ab47df8ecb0c52008412982111cc61a9410e815280433efc46098ef03fd007600787cb155217042ba96ce802f002c5be81bd0016005c0a685d3005a2e7400e99110af60c4c2fa8b4a802f002c2be85e9063600840a6802d0bd2005c04988f30dbe054c18986a880434ddc5cf4017805a2e6c00b8699263a17a401c800b113a04e42ab85b32d8a0f3436c8b9116fa13a4b3d4017803a002c00b8b8b085e2db200bc00f003a1dec5ce8b6f1722255c472855f136e22741e685b3002d00765cd848b001600745be87730ac2002c1cb802106222e42010c3970faa16045c884891379007600e889d15de2dba00ec48b0ee616cc0108b9b17220c441d0801d169500860058b7c803b06f475b814d3222002c3b987d50ac212245c8807b1735005e2138b9a801f256c05985c3082601842b8851d0226035405985c308260184cbc8747275a02d42db800502d6002c669806701ea01640078021003a005c4d28985133e022c3b9839731c259844c984c92ac9018605a800502d6002c07a80b30826037c08985230e8e01844c296c71251018603080b30826037c08985230eda05ac05a800b01ea1584823893102862762030c0b30826037c08985230eda1d1ca1b80b50b6e00140b5800b0b86334c03380f500b22694030808481bf035405a800502d6002c07a8985034a24a206ac16b016a03d42b0802d1e6a054a05ac16b01be288a033c0670c1a00741394067801e007405a80b30042005c03386c903c2083c18487772f5d019e007801d016a054c03380d50461019e0a9800f003a02d4099806701665dc407a81e10e8a50dc0a781cf14260ed48714133801e17fc01681530462035418681ff03c1037e06f80b281ab17fc6cc80d481eb016451940d58e4a4452059c05901ea079c01480b314d202a452640b383ce00a407a819502f202cc707899120ca293a059c19502f200b4007860d003a02cc06a813283cf03d40ca8179001e008400e801712ea25a44a2923912d903d60bc80f5032a04ca07ac0f5032b06544ad800514450656665816b82d6256a0c3c3cd0fce1e2cb28417992b605ac66980a90b82288a0b5c0291421059e2e0976c81ab09bc06a40f580ce13d422040d580ce105c20a817880b303540b58e0f00b2003c00b80f5030e020c0b380d500ce104c27a94dd032a28e451e8a6510e50656014896312ce13844b5416b82d603d402c800f002e061c041816700ce104c4e8912f14be442452a416b82d600a40ca850d1a2106560b58029032a259a0ccd8c502a506560b58029001e005c010801d12d2059c02c800f002e03d40c3808308260654036841b1ed106560b5802901ea258c0c3c06708260ff20b5c16b01aa2644002895e82d7059c2b180d5082605ac4e88a41147a4ac42aa895e82d7158c1ec88371b26247c3ed86cf222a21bc26480bf247e0c820b3c0d500b2053a07ac0d500b203d40a7c93d0052249208cc44f1ec103d606a80f512b6044c2098029023604645208cdd13c903d606a805900ce104c00780210c0e17fc00b80f50102053c4af896f128e0ec4035816526fe231c0b38d092ec604d44b1869113d5059e7078d0b0ac613bc2ec414f802e003c02c80f50102035401489b300d605aa07ac0d500b2019c2e7800f0a0e105400b80f500ca020c2bc868b029e13242788e0f1a16158c2ec88c726fe059c09e81450aa61e0c4a9802913fd03d606a80f5005244a40b5c16b1c1e342c002811f132105ae06a805900ce104c00780211a125d8c09a8a3914ca3cb207ac0d500b2019c209800f0042007400b895f01ea073c0e28d090aea5d8c5f6896912c6254c036839b028a05ac4b340f580b2) (q (ReplayFast.packedGroup 6 0x131a12dc6e90dca096a286c3b11045141e06f830914e511c624384cd07aa033c23881a3300214ccc2b4501ab46510c4fb86ed04b513fe2da98d889f7134cc098a6682470844091418d831a27420f8c30903e1122626a858888730ea4244436f879e10e2116c22d06dd005e00280168827104c01644e380c209aa259c9e10059110e51b802c842308440304429a54201821d0d97301bd0bf639a83a0846b086c11a42bd80520af417e892309c50fde1eb950885fb0bf415e857528a2110c179802907ee10a425984d10dc203341eb98a306e6202c3bd80fd09f62e02214c02900da159c70d8bc1170a106c3c195b5085202247b4444385fa51440148bb705e600a470d8bae85fb0af427a8ef4857b5144014850109ea123417e8a8114fe29f420d84e1057a47cc052977d09fd0bf628084f528a200a42218b93076a15a43b984f528a200a42838961176617048458b7313aa0f5c17982fd27de3132283c4e123b10ab611882ac888700a41fb8cfb177e110cb3a91968a03333c0148a7907ee1fbc06344ffab2e078227ec4d120c113eeada890289c715d42e084e30eaa1d74cd984c689c715d49b387cb28221ef416c44c785b20ade13587ce85230a4415b44c389c2286a25ecded00da2c0a259cded00522ec2251c0cd1b55125e5c48c0b092e2ac2077c0ef1e4912867b68be51e310d3e1a7802911d9125e45e8b088887110c6f944458aca49b21a7c619110d038e0718fe1208203948ca416182c213d41a743e7b2e6053a1a7c02d066a0f9c222915f092d03ae0748f6d069e03aa24bd3b5098503ae0758f24891b13d4aa9853d2a82626c26085a9066a0e2a077c2891e4503a607480ee827f1234146813e891b04fc14990a4891765cc1484483898a130c29e965a84af095c18b434f89060d3c7b6448980520e445c54483869e2e9223fc78303cd11de1d4839708e7361c0028b7e88e349fc4618835114a53bc29294f6810f112c04342b58ba60ad2233cdc309ca134471b443987ba36d2075c0eb01ca3c5a074c0e9087103be7c280f301dd06560ca90c8889f13942738dde889b171c2954447824e008a221c0291769110647c85a911ed0c6618c8b6e8877185c320822f0cd110e61a78f8501c23f9a1a4c349234609e48c14349851e0d22162c32d1b5d099e1338b98843f1064994981681531df43c0826b046e1f4202fcb9b1bde017c1628c371bde00b41e28d4300be02a49d68def00be002c6bd8de7309a2be20a9c21f02a509d613a9722807f00fc0a941f183e2054a21bd27102a505fe0bf8152805b00b40a9442f84ea5c62212c2752845107e13a8d30882f09d44fd441584ea2502209c2751319061613a8184881759640a9440988e2054a187c30f02a50c2e185815288072fcc0a943fd84ea46621c2c27507090fce13a97a887cf09d47f143df84ea30f21ecc275194d06de13a81b687a309d473043cba0ee054a0b7c27502dd0f2613a86fa878f09d429d43bb84ea36621dcc27529b50ede13a98ec876709d4b9843af84ea58521d6c27531290e86c5a8152872754a40a9438f84ea5a3a1c5cf4702a50e26b9c8152870709d4a6b438184ea235214fc29f02a50dfeb51815286eb09d4699437184ea3a8a1b6c27524c10d9e13a952086cb09d47cb436384ea5c521aec2751e850d5e13a8efe86a75a540a9435184ea54c219bc27525210cd613a928a849b09d41264237846e054a197c6c302a50aae155815285530aa40a941ef83de054a101c27504050a861508152854f0a9c0a942a38546054a14dc29b02a50cb613a922c83db07b40a941fd84ea07f20ffc27503fd07ee13a81fa86130c240a942b7856e054a189c6cb02a507e60fc8152855b0ab40a9421f8f7a1f1410f42d18b7e15ac9c9875f13a25e2c13f93670f96011c3df95f9065a109215ac1592f05062e0c5815284ff212c3b48ec684572f1c0148e0880bf2e6c01681531bbe0f1401681530156350c6f38a271e0a0ad4c858af905ce046c02f8c3703823ec43b1907080bf046c2dd802d02a602ac02f421f8d960cb20f5c02d02a6148419b41a5879e5222094c4d106e614c4a84412385be1eba01ac0351f7209c40ea40258c9607aa00cc01902520a3413c8f14803300641468283034900667c882791faa058c7c74001843e006401680010c7207fc01297310662396c698876d0ec249f477f815303be08ac14190c9230241fc895917f0802065c8c2812306d65e6440b422b805a054c1fb8fb11fbe3e6c8038ffb08020a140b1900b203a0dac42a885110c20ee40d9822b25b63f3a0efcf4d05063c7a0d2d16f02c641f2094c1291e2d006601680010c7207fc0048e5b02a600640b7823082530a0c7a54019805a000431c8e5b06690006000802d25221f2c31a81ff008a148c004800302a622740b781de800300b43e5863503fe00240b79291008a148c19788c1000e000c0ec8153113a09fc200800104d604a43928019005a343c0d28f8905a2402a094c02d0625000619787cb0c6a00b446081532522000c0ff8045001205bc291889d04fe04a4200800126ce0d441a980a9001612248054353805a18d469880032522325c6e283530e4a1c8c23e98a71b710d4e8a581b28253100401699b128e241bc09443518a4622740168153050606921a4c28522e10cde02e889c866b3a8c107432f805a) (ReplayFast.packedGroup 6 0xc8e05685bd1226413420d889a85f300a469e960c831717042ba8675003a1d540c542e9879a1fb4b2841dd83b2077404542598d3e096216ec78332361654bb642db82b20fa43c582dd29fe473c2fd8eee850b2fe411b419d800e350c0ce8d4d0b7e136c00893d71812352c0adc5bd015a308c5f08113112a056a0cec061002265ac6048189000e350c1688d551a96139c2de80ad05b60a14733851f08321d1c17497671a921594ae284450f3220cc44c88ef086614cc484849d033a49ac242936285d335540038d430cb2354c330988518e50b6e3b987751aae034c69442858022352c056996b1812001c6a184e70312044c415944c815702ac14242d580820d9a169c4d309ba3702167c33906be001a14ac73b09c602843b7428b95fe039a144ce0509a237f2142c0af1741088e80c82231f8109e689e8293202d09d63c18cf2817702ec28d423ba3ba0a64803422b8af21ea49e9825e843313dcc2442038b661d220fecd77180507ee42388bf108a21fc22998790d7210ea0f5c8db10fe02bcc3c41d58b82014ca2541c7850643220e1d2070f2e48020e0d7292a7106de5a5806b14f105e60bc828a830b311c57c9875045505e64cc806082e71aac395413fa7a2014c09f93d10c6a05e424981d902e614242a185450e32195c16c4173a7a21c4c154413fa7a20aa4784813e82c312645c941558e420a0209fced3050639da083c89d160a00a4540407b98962b3a02ec28d22c9014e02997290059014e016805300f608c402e8107061a0002083c02d00f6041c029813f080208c209fc02d027e0f1c03d80531fbe407c169900a80bb01ec029805d005904fe016863500f6014c02e4133a26645143cb913e820f00b40298d1481ff001c077d289067103a60978cd4817b114cc3c802b101102ce5178080814f04cc74f40838c6a01140ff405587ce00b201ac055006a1032031c0b30559015601a8055005a65cc1c0823080ab00b4cb9820f00aa4ed43954055805a65cc148862f041e024c02a85e1098e12ca02ac02d276a1cba01ac30d005a65cc000803500aa01767e68fde80ab05cc01640358b820fcc0164019866a0eb405e90228023312c5b84007863200b400380111d6e0d8c0fd81fd04ea00242fd8443050d004618c802d32e60c64003802d01fe0c640168007081a3c240314007800e00d418c802d03860704200997300320a4415686b302c25d34008805d09ee145c131810700aa2d1a008c0a700120044a28808280bb0c640038401006a00b4cb98019055a07040b0974d01d2071c0774019806a0c640168007038201741c191e10632001c01a805d005a0e0c00480a700761acc0e18185026e65cc20081c101d613d400c8ad5151a2b4caf68a74814f1a94221405d838600b40c28137113a0ee4cb9840103820184107805d02c218e41c7974d001200ec07584430bc2131a003c319080a055418c8035000e00b41869973036e070409f8035063200b4cb981e102c2036c05381c781920334607413f879204fc43241b7880e0c620aac31902aa101a02ac319005a02ac02a8c7882ab0c6401a81c1005a65cc1c08007063206dc09f8154836f101418c4155805a0c3438c8363036e0a4c13e8fd6813b144c88f4035806a00bc00383f5038e055404e806111120e8415641c7813a0c64016815506c60c34289403582aa0c6401680352c7e0d8a01ac035005e001c09f4035813a0c6401681c703aa0c3418c809d005a071c0ea81550e32001c01a8293036d071e13c8289222100d60aa809d000e0c6401682e9006a1c640db827d230906de888913905aa0b3c8198e5d220d055604e802f000e0c640168155036e04fc1a4830d04ea071c142827d226d071e8888295230506de04e8319005a06dc289808a836f0c640aa809d005a0c34200827517fd055604e802f000e0c64016820f140604fead58c06820f0554300409d863200b41c0809d0632041c016830d0792053a083c0670631027618c802d020e0ee409f800707920ba40db81c7071e080c2fc85fb0cfa28dc0088095043209840f58175013907ae016805d0daa07aa0e3c319005a041c0db82e90082051a0dbc16f0012611a083c319005a0e04083415585f205547da823b1e2d0556149903101c23cf209fc02f038e04fa0a3c1551fe104fe18c802d027e09c404a8a370bf60ebc18c850f005904fe18c802d05d2001c04e816f0012026c1c1813f061a1c6420b81471f3e3dec16d8fac828f001c18c802d01560a4c43590a0813b00b403183c9061a3e8c14c90d2805f35040028b6e800f0c64017800b1a8205641f1802d038265cc191963f028e4d3c0db92f92c4617ac06c8725000e07ec0f0402f8632147401781c31db2296c6589583238a1032017c51d180e0c641f29451005e032418c802d05d229d45ba8b7b16e60f84261402f980e032428e8319005a02accb9802f1d5e036c7bd402f8a3a0c640169973180e02ac0c4945107ca0324174835d061a100400083f9070a078439287190e46554c017853d252a09f404e8f7c86bb00b47bf91e106ba0ff415643f981920fe463b92d918e9015618c802d05f23c5c03580548a3b0c640058d40898701b426145178e4e1c84148413b8dc204ea1a0c3e10681144e07d966f0461131e30184c686830314461970b0b0616041a0450fa1f20a5485744c78c16))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc2c69856820f157c26984fb12e60c8207ac1890b6e5692025c0f50095041621e84f10ae6490492192f50b46123c379864d0c8a0c6c86d80f51c9d024e00580c71856002c04981a502f2015c0c4810702b637ec2448d810f161eecafa40938016178c0d280c700ae04140e280931b56002c2bb824f02f207ac1ae8dc30912651c611965d1b0907ae00582671b51024e0058092820f002c2f18daa820b002c0d280c7020a024e4c78092820b002c2f181a500ae04146fa8dff015a106c87795c11f61041600581a5049e05e402b81051c16099c6fd410580ae10d40d28189049e031c244879503d6651c6088c2304ce019409e8113020a041a0f5c00b0bc605e402b81eb1b024f6c3c58d3e84cf02b45f0841b112a5daa0d2c00b171d05f63dd93bb00c20b32063c00b018e05f402b82b3034a099a159c02905662e5426a94950b822df49eb839d2a8629e2159c00b0aca00a417981a504ce178ca4a84bb17362df435984ed18c10696179802909d626d4467887b034a52545be40c780ae002c5c7800504ce05e42e094953132031c6b7874727ae2bb415996a11b62200c32f890d0f3d0ace0058aed00da2e3c5068179018e178c6d48dab015a222c5b082db1ade128c2c2427780de02c20bec17d04ee0a3e00580c684ef002c0bc826682fb002c063802900ae05f40988957046a09dc231912f2b7a29e45be8bb905a64844058417d805234340be427782620fa413b428b87aa4d9213ec00b07d909a63b0801d8422007202bc05704d1019e2a185a31d3a3bdc0338edc84eb09fc79940938b82512c1c48889012509b6005998884d3002c6d3426587ae0bccaa5425f80161c4a121c00b039d08d61368130845f046c19140b1801602c20e5c00b039508b6005828b09ca380a098c00b000e018409880df0c8d08a6187814705bd07d681286e70dc6097a0f9c15102960caa0bbc00b1742001407340738016099a027c04f00e5050e118838100b104fe00582c481f7002c1f54067896e130202ad85f0915014e1478ff0805b05dcc13817125e1006614c91f48017014c016800b01f60f4402c400b80a600b400599730381002e02a806702860aec0168265027e014c1b8801903e607d412882530c3a002a02ac05300a907568c48283202d06ce3cb918e831b00a40028e0082fb00045be41058aee05f205ec37d059d01ce11780bc8057004462580051aa1002e11a802d00164a5c0ea400b805a08ec00581b3053206347ba400b805a08a411682991eea47d4900916d001600ac229804f076662a40398359213a201408291d0846b00b410d8253048e014c11d8229045a0a647ba91f5240245b402780af017908b6808901d20323c7c7e7862108a600ac027864132ed08a601682290532404480c8f1f1f9e013c0fd8fb1045a100480542299eea002c0b183572139088e8088283230d08768c58283203101a62b8806883ff16a4ab341eb9bea37ec61f8deb0f2a2c020efc71f3231024ecb98093078a0acc00341dba27a09f48c441d5a31a0a647ef41c39eb646740769004837b15c4b6a82c080173dd48fa9201203a45b40e1800a836b13344ca9660831b090c9004173845206d407681da82df1cac02f816f2406480438091ae82df1c0c8da86ff0e0e46da0abc275298a062a0a3c173041d04ee1c08fd88233170415b409d9896067202cc28f028d00de12987aa806b43dc38390d6804300847b691e308a647a2010c0211ebe11548f2402188a2046200bc7590ed2089a005c61b03d50026066813a80032e6c0008b8f09de002c59b87b302ae0e441ce839b00122e7a005cb9b00022e3c18283cf0016149c2b185610aae157c53c80c7172e2e440a6801710e24d14c448463173d005e0008b8f07fe61641c88b4b0bbe0042005c001171e0f3c18298232fe2233c5cf887b07fe61ec1c383910013031c53c8e7f002100060008b9d037a07545cc856100162df4bff8b3731022e4a000c001173600d45cc800b16fa255c0c6889d0012005c4d68b368013255c0c6889d006a2e64005800100422dbc5be8a79026e04741ca90948003000453c80351732002c5be802d00121a1433c868717222d2c038839f1eba107c04e89f908490026004895700021eac3a38a79151656f444e8b6f006a4cfc5cc40099696000453c8009043a00b404e83511696000453c8009043a027401b802d28ca220c5be8235073e11b402c409d805a014c0a74009969653043d5802d08260cdc31c81ff083e0024b3981b3172201c40ef829902de3dd2000c02d12ae15f400082691d860b1c217809c800300d45cc81bd0afa002c016805317265ca4cb984e51cf239dc80b828f1fe20c343938b4b0002574c11141bd806a2e640058b7d005a2e742b0838500a62e4c32e997309ca5c0c46388b7071e06f41d7889d15de2dbc66f8cac875f00b47e18007029e2b0c3e5438f973213942da800b16fa00b453c89ab2c022d2c1869002870b2e6c01a8b99173a15841c24157aa8a160c0ab4385973e002cbf88b7c806b00b40298b932e5265cc01a86a317350e0e53d8005160d0d9e5b18b8e86c704b4223435f829a5f7a124c43917560e5c5bf4025849200921aecbc90052382a1a4c0071a850a3e146828f2039056e268815a866b0d7c19c8d4283d7114c32081eb0cd5027e011809f24e9054e3e581530f99) (q (ReplayFast.packedGroup 6 0x231c42d937f06ee0cec55d42c189ae601c461950084ef113c19584ef066d08bea2b822e84b30b4c0148b3c8457227c26680cf2d6e53dcac784a6825f04bc99c41f58d0a40943bf8579333a07d43b2822b0c060c520e8c4bb313218c49df825929d5061657c81d1039e0614689876d069107466f8818a831b13845de8029066d03c653f8029058103969f5818d01ca03c4822418d92964182086cbc500520c32080c573087a62fc3a54021891a0082075c1d104aa04346e540d7842a0fc41de83fc811357ac851841b0582046c0eb404184ee015a010c0410042022c0f084f5056e1704aa98eaf0a7a15dc25f81c532e61c7404440418b82040402080d701d502360df9796811313d4a8e828f061202c4bb68753011a022445d805681af13d401080d702020b54394818d122207020c6c72d06da083a005c00b031907f600581fc8393002c0e4443b801618f221cc00b2d4d0276005809c86cf002c1b3435f80160d7a124c00b04910e0e005838285d3002c17441858016061217cc00b05f10a26005828880f7002c03d40ab801602aa0cec00b03390dbe005836e84af002c12b442f8016232a212c00b08e500460058010882f002c25e44138016125a207c00b08ed085e0058216881b002c59f4407801637ba0d6c00b03590c660058318830f002c0c341bb801606ea073c00b01cd10160058cae8803002c6ce43fd8016345a1fcc00b19e1064e005819287eb002c62443f18016103a1f7c00b19490fb60058cb287d7002c3eb415d801605721f2c00b14750f8e00589b887c3002c43c43d18016229a1e7c00b11690f2600587c2878f002c3a843c5801659421d9c00b1fdd0ebe00598868757002c73443a18016456a192c00b06490e7e0059460872b002c51f438f8016291a1c3c00b14850e16005898e86fb002c52243718016298218bc00b062d071600581c4839b002c0e6436b801624ea1aec00b1b150d6e00589fc86b3002c6fe434f801637d21a2c00b1a950d0e0058d80866f002c6fc432b801637da190c00b17450c3e0058dfe861b002c70242db80162c0a169c00b18810b360058d828593002c70042c780163832162c00b1c0d0b060058b0084bb002c583425b80162b8212ac00b161509360058a0e8467002c505422f801634da114c00b1add08760058da8842b002c57641e5801628320f1c00b174d075e0058ba083a3002c5d641cf80162ea20e3c00b1aa106ce0058b388317002c623416b8016306a0b1c00b185505860058a92828f002c1f7411f8016384a08cc00b1c2104560058db48217002c6d8410189ea00842f2853d056e1302075c0eb278e4a6406b84f52a3a0084184844900ae02c4037828f0cca17942bb80891ece3dbc78e810b02c103ae06b84f500421cca06bc4f52a3a4f1c08081150922046412a825301ae03aa08cc62f0d26271432484c4822b13d4a8d84c08203123402093c70c5e13d4a8e8021041e094c34982b7139d010602096fa804317042e684f50042179429c87150a7a12fc2d4882d0e460402085c00b05ce345c08681928203037c05ed973046100862f184f50202472c02b94dd2efa02f417187190906042c25b8021001653740dd88b50ea6345c20783bd0325042e2f685eb0a7a45ea05ec5c1001604542f183f1017a13d42f58115020206bc4a480ea817b13d408094dd0e62179429e8577022a1ba42f1810b1382002c2f182ad07da506c05e411589ea04048e594dd2efa015c01085c10bca54742bb800b09ea04048e5805729ba178c45a88af05ce2bb468b810d89c208ba085c23304ba02c2080c3a101be13d4086810103b2246401d87310d3e1ba4085824c8203045438c81010559045627a8114821b13d431a810d022b120c3988b4f1fb1043631a871930bd042e0ec80df07fa1ef42e082c90f9904061c080de8183042cbe040bb838e3ec202ec05d0a3502e628d8283017606cc10e408d80de015a031c00b00c60664003808d0172073c0fb40b98016023406f87cb0ebe06640318137000e5144b3a8089069e02e4a6581e31e5902e60988029057a2e7a046c0df0612066403087cb0a0e096c34387330eba08a40c5934909f1018e06080df0332018c3e580070f4e02e4c37808c8173037c3e581990f4e02e2060c00b00c615f406f87cb0ebe1d740cc8061336602c408c96a731524e9410a816a8173037c3e5875f0332132c74580df0f96066407f408d80ee0234b848338811b0d6c2f7906880c7066403080df0d0e0bac1848146809b002c69e81cf026e3e2a01ac0631d7900ce0058177083640e43a387cb0d66037c055849e8063002c05c402b80162eb40028e10804f002c8738027215e0d0c625801100f600c4838813726f600ac6a88c090ac616dc9268b4d01c2047a018c00b004e42bc1a18c4b13c601ec00881d10436044c0188a21022a0eac6a7937b005635446048b4d32e6030441d81e4804f002c0138113068a0d24008807b0756058cb378f3921f2094412a8034804f002c0309071026e557ca9b804526f6008c080810d21ba075c199802b1896004403d8d5113c630242b185b7249a51045a6811f004e0dac026808d00650aee005863d17290ade2cb85a90f9d0ace3c581592921099e0f6876e83d701fc02b40a1814200fa0d1c5b314a2277c0f680b082b70f5406784d70db65c1c0d184a93002) (ReplayFast.packedGroup 6 0x1e2e180a70a0a0184acd80bb0ffa013c01182730df20d840c7810f0f7e001c0e2823f00f643a2027c759013652d42608335009e537402940bb8b86141441093712a6e0d8205bc01100b200f421699450da217ec19d40af86c20782013c03d2f921ddc008cd2b32ea15b4008876d064a1184235803d00320c4c30e80df065e01641a5821101720a3c013829f1da2056403d81c521e643c43cb90e080f707142f3805c804f1db40bd4011b2ea1184235803d00320c4c30e8d2b065e01641a5841900c200443af801729ba009c1f5824321cd009e030856d0a0a006406f829f056a537405380270e9d00462b6801906260cbc03280b9015e0fac9b881132dbe4e1c1a4801100f6312c0b283450962206a057c06100320a7c06f80a71da2496414e4059869600f400c81d90c764f04acb9299169218742b6846100b20cbc15480df05560a8c0578393016e029c05c83eb053e3b440ac8027038a4a0a013c1cd004d02e63af8122814f17342ce859f0b42173c6c680a6816f006406f94dd00ba4762059c41d2fd102be15582a903b20c940f680b32a0e104c071405980b20944041ca290f9501665a4959706965374399805d00a7090c87a40339af62be41cd83a3023d00660198053016e00640a14053803202f201bc1a7015d00d6001828e803365cc01b801903aa006412f87250381006612f8019075a00d439287ce806b0eb401a80370032020c3e8863900a60ee4024876d0861014e1b8825300b2094402981ff00ae0a642234083806e0dc401a82511eda0eb41298b4f082a020a01ac25f006e00641f99973006902be0d481ab0481020e02981ff00ae03847934059844247e201bc05900ae00dc02c805709aa1384276818d004203741a7405980b2020c1b8997300320174001828f017602bc05c80e707ca13645db81d3054a03c46e583b504c902e626884e501720b2205dc05d32e600a411680b983a62c7412189e1050d020e1b8997300b201740418029045a074c1c082430175020e02c8083015f075c27281e28107016402e837101061394196408380060a3c07383e509b222245db8dcb03a609941da80f080bb09dc22780290842039a02cd45104bd013e26d84e7089200a41a74019809e170c0199597003213242e09973006e015c02c805386e20944029404f8b8600ccacb8019099217042cb87c732e600dc02b804f06e22464029c25308f9013eacb84c904620a040278731332a0dd4344808302e6119a027c23106da039201bc4eb09c2039a019c3e732e604ea00cc033014a00dc0a78037006617042e1959700a602e414c805d06e2090c0578253048e057c900916d0032013c7ba405d80660a6401b90f880a700cc01b80a500b100de0298033014a1f1c09f803702aa246431a83750462107c140956d00ba0a3a0aac31d0d5104fe0298033014a170cacb884b0d523f643928a06806f00cc14980a5006e1aa47ec8f41169e038481b403780660a0c14687c700a6029409f80370e4205541ef8231231e2c947e58253076e1e4422580830662108c83f413f844646ac3928280806f00cc14687c7014a170401b82310502000c084d165051d00de31a80330f8e014c0528725140e00dc1b8405380660294029828d04f207548d68635252e2d3c1dd8b0c817309441b84053821200cecb985c10066072c7d840338b8200cc002813e8067014c17180b90b82170c2d885971642075c0f18a6b0aae231446788c9112e205447881fb039e06cc019837b085e0b920d9d383036500ce05c85970b62170402981e30b862c842ab8a6b118a225c46488f103f6073c019805683f7078c0eb82e30dfa414cba786cf090e0c8422a92c080a7014c2e087c7202e08c435481550502000c28d828e817365cc17d8ff132e607ec18e9016806f00dc05c828e83f765cc0a7837132e6170cacb8251048e094c78f8029077e00441b8821b32e6404480c901d1d9608ec7e7828f03f619041ce847483ff403478d901308fa110a0fec6630ab1076e52b821881df1a0c02b40ab829a643c91b935500720ca202ac055018d018e278805680ab1bac0ff88f8809b15ec3c581510ba253fc8e792ed035216642d282b30de9001e17481ba8007001c02680630006118c3b0805508065cd405880952d76346a02ac007009a000c231876100c21a1c2838733064e13e41d28243004d001e026806308c61d84003875f054e189cb8980ee809b000c2318761000e1d7c02a83710d0e65cc0a7836506ae084c026405580aa0f6402c40038006118c35f80df0ec2001c030875f05d601361df80ab0099000e231876100c21afc183875d05be1d5416c80df0ebe000ca82827130be0dc41dd872505d6076c9a494c100ae0d440fe956909d6125422244638f96037ccb987cb2c8a1f2c06f805504622b9c3d54003acde56f4001416d82da50acad34455817e0b92229c57b00ad07d609881f5018d114634387308893139c26d8bb682d72cd4014816a888f3dac8f84445a3ae3d721d9c27b0e7e117a18ec72504bd0b261648029178508fe07d83b3063908f611e823e88270b7c14f84128887114c02b433b84e6078219bc1410ac60ec4741432b887a015a18ac6590cbe621402b430db1920a3a16ac4bb0d6662643a38c4d07fe1dc443a8877299a22dc47886cf0f361c3c32f84c929c6015a169c1451186))) (q (ReplayFast.packedGroup 6 0x614c4c40158e8e0222008c3f9002200b400a805701f600fc1ed8b310052006c1f281d0807f00a401f801b8b82006a01fc029070a074201bc3150161005601683f9006e00540088049078a00fa024c037051e197c00a86fd1102156c1fc8775002200b40a38049042e521441988b733261e62024d99329b100fe14795330cbe1bf4440855b0eea00a401f838503a20fd201fc4ed05ee16ec28185cb03120524064948532be223c4188833032e53f201bc3f9005a004400a8179028e00dcb418029166228d41ac403782f25a0c01b8057042e05e41fa808502ce096201bc44b00520f24b3a91e6802b0054016801104d9005600a8057005a16fc00883f90dfa00a4c99828f0eea197c2b2803f1d8e03a43a3819d0f320e5c45b922f006d00fe00a9299005a00a49d6819d04fe09d4a5f842d14b20ce200ac02d0b7e00441fc8029002a006a01bc833123652147e983f480371bf4bb680db07c2057437b9062802b16fc014817931320f1cbb6828f0eda036c1f0819d072e4152008c3f9005a1bf401b8011002a00a4a128214802b0a3c2b585c105ee5874cb48057123623bc7e9804f0976554cbb686b309924b7c21d40118ad617040bc82d113a21d7c13a976d0036005413e836f000e5e6c0084037805a0fe437e8037007e01240298fd312364dfc9c290b50162016434590db04fa0b5a02cc15f00520a3cabd8b6080a7012401b804f80520d6486c8167021901260a2815f005262640bc8747051e34645b0403f87f200b401b8029007e509412a84bb01e2059c359904f05b500fe01683f9006e15cc3ea803f029a06fc1d780bf078202c403f8182807f3f4c48e88110faa0bdc37e802906d600fc16d80f1020a139c55e403f85ee65f407840378052015c0638037007e0f74a99828f263e06fc10a403f80ae031c01b8029284a095201bc2f7028a5874147803f10324d147e98036807f057c9cd826905f100de01482c7077a0d62017c0290ad205a4abd897d02260b1495a81c6805b06b41fc8027315e01ca013c02902c500962be8500804700a400c87bb043a495c93f800506ce058c0f285bb290a08ac11482bb02a209bc0fc831313be1f442e48056803b1b3c014800502c607943b5875b04de0aec26b80cf01e90046805983320b1003eacb80112532003c514863b03b2006400e4011801e18ec94c959703b2006400888d9003b19dc01f4011803207b4acb92990ada02c4007893f0022012431d861d03b2054c3d196ef06fe009447d84072b9e04e48d691d9044a459a007c011001e565c94c856d009218ec30e81d9000e006400e803f00461f2c3e680df0b3e009c0f68407051e02c433091db047a46ba013d597253215b49e088d904c202cc9784023a53218ecacb81d9003200fc024861d0ada0074008800f000e28a43b68261041a194c32883eb299a008c06f94f300bd008ea66816e803b00643af80a90f5d0046acb863b03b20ac400c82a901060064154800f2b2e4a64024863b0c3a4f0400380110ffa1f2a008c0190612094c12381ed05360a9c15481d90021004e403805e802315b400c87430f9e512c15b803f0b3e0044bc183c307d609f44bd822f23a900462b692c3087e154432b81df0dee028c8e5829d048609f40ca400f800e0124acb92990c76187400797e90eb24eb42b6818103e610e44bd809c801f565c9d680490c76187409292990ada4f040ec80190ffa004400782e3003a1f4419780132ac6048a00ec1710b3e1efc1d980228027003c171801102e21ff4acb93ad009218ec30e8125253215b49e081d90032004c2349827007e1f342cf92f08027565c0ec863b0032004c06f80a105560a3c0078011275a001c0e5805d005e103c64f8f6c8027003c17180112b2e4eb4024863b0c3a04949e081d900321734009802d007d004e00c800703b218ec94c80490c3a565c9d681250ffa004400e87cb05560cbc0079451080e0c1404e85cd05c605c49e0893f08be09ec14f87410026070c250833d01e603b47f94013851e0d1c199824907de02b47fc400f802205c4acb87fd009218ec30e92990ada0764009800f0f99004e3fe80490c7618740ec8019002602a40f34023805a09aa009c01902120aa43e54011ab2e4eb4024863b0c3a049494c856d00ea0764acb83630ffa4eb4024863b0c3a049494c80070032496c2a5801100261f44154854f0132199a009d595259a0a3c0ec87bf0f7a09ec87e4011ab2e4a642b680072b22496c0ec8363275a012431d861d024a51a400c82a72dfa025c0de91530f7e1ef41af81bb04f60fec130972f07c240a2003c03d000e004431d9597253218749d6807f02490046003834b007a006400987fd0c6e53ec30e843100fe11ac23780b1004e008c06f94dd00ba004489e4027a7260a3c9d680b1052a5b0ca6e82cf066a017433091fa804700640bf93ad00c201dc0118027222614142a581bd0296027c0f04027a75a01842828077080a072c311803706f20782011c07f28a20c5a009c007069600643e5832f0626037c69599750a3e15c403f846b02ea02c405c9283051e01740998011a3b208e48fd4007807a5f2400385c3004e004402c803d003205fc03494ad0026557cb6e80ff062d001e00c8011007a01640bf83090b8602dc235807908c211bc1258027000e0784b5d86272a6e5b7494483390631) (q (ReplayFast.packedGroup 6 0x1dcc00a936680d306b402e80c70322166c0108017001605648bc856b00be015c9058201051e1a34030c65f203202b41fe404b835a017406380210096017a02ec5ab00d1012e02b81ad05ee005c0058029331a5f3c173802b842a0ef410e4017835a002c0ac85d300c200ac0268021292a017c17b85c100b20a3c02e85050ad645e402592d11cce527c3a38017083209ac24785af00d200fc02b86d909da268c47786bc8097002c0ac81ad009a01748bc856b0a0a170401580610ba601b421e84f128763bc40258787044e09acc45957880db002c0ac81ad009a01748bc856b0a0a00ac010949500be0bdc02c828f0b82006403085d30052015c34695610cbe01d47638017091e1efc2d7988b29625bd41e5803f0db23dc4036821480eb146413a40698bfa433a02ec1ad00560134010800b292a017c17b805902b20b9c09b943300d201d402b84ed05ce50cc191805c80eb008402f80610ae610f42788105317e017405684e71f290176014805c80d30a3c010805f00523a4c03480570ae613c4a4890910ee2139caa6834480d300a432f84df27aa0d1202ec3ed01e1016600c806100160b4402082f9026e0c5c844404d802210ea015c011087606b40df800b28520184014802100be4c7c867828f00ae0b2c1e695330229006e0638f0b009a090a008c011003606b40e5401b8d0200440d640138d16015a008c02b051e0ff4252800b0052004405880130976525402486b30db6133c17886610e1a23ac44f83e12461004e00880b100560a3c1fe84a50036017c00982f10cc203343fb401b802202c41fe9451019a02b4177801a80230064015800b0022012402f945101be0e2c18481f108121f2c0ee87bd04d607b40f78671052a1dbc62b95c70e56083ca9b86f88093170400c8389080d01060ab998d00c100fe0148114805705e41fe800b019a02b4008805f30aa02c4177946500371344020805701f2513c1cc4011a1b20ff2005c0290036002c25285c7002200ac066803f012605e4cc384f7051e1d4c06d84fd0686085c6e1814909361dd40c487f10a06156c41980b10ff601fcaee403f803600ac2bb82ff00161294008802b01b601240b583f5042e00fc01684f72a1e015a024c00b094a004401580db028e00a402483db093620d4452805906b21b84016845880b3033426892cb20ae014e27b80568093002c008802b03120334014834306ba16f424386e1005a1134be1403f828e03340b582172d0663e2015c073000a002c252802907c200aa018c6e1338100ae0e597a080230044203400b8022101c0158057005200cc01f80310592002c166810d04b2411c2b080348063006c0148031033606240a3804908020d74001804f86820a3a024c19b03a602c43f8820707b6012414740318036074c05885cf0af6013c1038031028e5a0c0e590b71d36574a024c1d3087a13cc34284810396320c85b40318036074c0588207087a13cc014803102ee0124056828f0d0a12040688c830c4e3f3a024c791003600a4018814d163a15ec00c80df009219bc157850929221ce43e540499cd6001ca54403f806600ac02b803f11f2165c02481ad00520e14152404f805210940b540498036074c05888f90922168caf880bf08820a3c58e857b0052066c0c487f106b61004c59813d29221e1415794a4807f00cc00d80290592002c166839504b208d4a4297d3051d00ce01082ba80570044019802b007e017c010810c807f00ac22580110052024c085402b8066006c0088029007e00ac2b2855f051e0df411a8dde805701cc01482290b6e00cc225802b0bb6230c93f9485004d00fe225802b005204641ae83f50abe4eca015c029018e00aa019c033035a1f540a3803f02d60f740e590ea807f01cc0c485b72c5100ce01480110faa017c010834f09c202b400d844b006606fc1d7809126f60c3c0f495e6806700a400887d500be00841a780ad059a0f7401680db07c209640a38189290a11647c1888f106a0afccb9987f05c60bbc408903f016203dc1508800805b1ed400c838a803700440e4801b006600b4a2880c6805b00cc010802d003200a41ae825506b20a2408685bd015a0334243803f01620c24024828f0b0a514402b4049890e012445088a9112e205492599610832076c02b4049895a549c367805709ee114201fc1b11016203c44f937f09561494c214033835a006a017c0c703ea1dfc87f402d805a090c014801b070610941ee877b028a00141c7838700221f5402f80190006037c14783e3005e15a440c88032c8e216c9a2890d0162234c1bb87dd0f3a3f141848737058626a4869402d805a00443ea805f00520084166834f07ba514413e8417015a3d8cca2900a805b00a4016825b010a03c2016c02904521b8400887d500be1dec1ee87dd1236247445b88a50032037c0168003051e337c910402da8a203ba00dc01b005a15d42e0839e805b006c0088003080d006e014801b005a0324019825b169a1002019c28f019200a40a49485316620cc12e937f005f00bcb508056805b006c00c828f002200a40b5818b081a058406f8cdf2d8d006e01481630b82006414780110052062400d8d7b04b60e2c1c481410f6a366c1d0923506b9006e00c828f002252141ed8833270a4ff4058801b01be0e2c20487cb0f7a07c4136826680370a3c014805f0066) (ReplayFast.packedGroup 6 0x1cc0068023037e0054bed80b0802b009c0028073037e1f5401483cf196207ac4808407004200b4015812905750036013800500e61dcc1ea800d016200540f5803b004200b401582bb2ee61f6201dc027002a001403983d5001a02c40f58901080d0056013800500e60f543b985772672044c01d84072f7e0c1415d801522ee0ea418c80890126156c062929b1202210445584c90656160c28a8419009d00ee0028073004200ac1b982ba801b1dccbe893f7080e21c40168914800b009c00280230baa072c01d801f001a001c1a081a5051e000403f40058076007c00680190baa00140d28001004a0f3c01f828f0ac21dcc047826501620ea418c808903da024c2d9921d084e230c4628407268a225c184806d1a0e098c052802b0b16040c022403f800a17540d28001004a003404281130d1e1d1c47f875f012500ee2ea8007034a00040129495000e06942ea8001004a034c049921d118a495c00680190046072c06494af051e574401d8453034600aa006c09100a2024c069801f00a2024c01f8005034a0034147826507524eb418c4051807e00140d2800d051e487446288c724ae22dc028801f221e0c6400c808f016207ac0f6805593be00aa028d21d119e205401f8005034a019402882bb09b254d2028c03f0122175402a801a807f0194011802b312613944678815000e587c0d2403ba43a233c43d831919b606941d49790801b024403285d50f060034049834d063200ec01181cb269a07dc09381eb09d6618c4678815007e0eac9448842807f01a4b10840680770034049803b02ea4e4a01dc091001a024c1a683190f0615f400b934d00a207dc093812d079a0fa40f58311003e01e415d400d80ca02442ea8003080e13bc2ab85b30bb2231c446800d013200aa006c5d50aae16cc001840709de17644678815118e223446180910f0615f40a88065007e07ac01d80b1060600ac53681a501fa02fc04b80230396335c15c82bb003e265c00640978baa155c2d98003080e13bc2ec88c911e2054400b8d0d0482007c1e6819f06324e343b080968123175404880248133157c81c841b0e8e117404bc65908fd024e1f88b968123000403e408f800e0694176801f079e5f5ca2940898ae204ba042c57d267101fea57802480fb001c0d24001805201cc0008089004e01fc5cb8085003e23d403e87b50632016c9f6408580e600a403f808f172d01fe0448027028a0e6c039800100320da4014921d2946021403281b7023a0c2418c81ed20860a3c1e8807e811301cc00080170052022411a828f0ac2023c5cb921d118e22dcba2874700c1023e0be8000811301cc000801f000628b414740858aae0682041c27d2965000601480008103032c26a9638801b173c203844f01fa02fc0068553086607f4195407f9186231c42d88b711a6542cb73407d87a61dec1c8856311ea0b4cb3e407b83da277c01b80130f5d01e6370810680ef16d40da403187ba00c2017cd0d005d010600c804080eb2a2c168406d80320d4a034c7e50261018602d87ca80bf00641c4405d8032066202dc01901bd0166225842a80af11e402b404f88f6015a026c4f300ad012e2328056808b1a2402b40438d0a015a01fc07700ad00ee03e8056807315b402b40378af2015a015cc330439009e5ec8214804b2f8c1144023990a058a00fcc6502290076119802912a9005e05a81e480230934014895880170064185944a800f00a4005800702c5002e0088073003a013c00e87d50016005c0a8804d00221e0c001805f00b64bdc02b88c32876487427f8dc2803b00fc00b804d0016007489a8024803b0134005878b299e101c00b80d3051e220466d831911ba2314461800b0f162fe4a66801d0045005e00b801100e5005e0618192802b198401b4011800e00440148033002a1eec0b1810b043a061c59840158052045400580110066017c00b998d051e235c00a40178052045400a80110576002c010805f05ee031458f88eb0ee60a3c02c8ef528e61324b314015804e001e00882bb002e06b400580070eda2fe400c815922f21ddc1088236801f0acc063400d8a865cca003c1ad0042001c0bc805f0016003402b82f7284a00a406b400d82b20b72003c00b035a005ca1282e70b760a3c0108029000e005402f82f7001a00ac02b400d803200840ac857309e2472cbb190cf224a196420c800f001a011c0218105035e10dc18b88e908160e343a387712bd500560ac878b01aa031c2b9843d23965d8c1598b6b0c5a14241379566800f007c2148015002e002c00f811100ca06b4a1282e7004200a4a4a800700ae011408d8214800f001c00c80210ae610f42788101020a11e41948257007610da00fc00b035a005c00a942502b2174c14b808f3276482c01c80810ae610f409a801f0a160c6c29687870032170411b81ed015d00560d68021002e174c00585a700ba015c06380150aee06fc98b947f2ba2044c0958065008a1e0c89a80ab145e0c7a022c05f00520a3c4408fe9043900560d6802100ba031c02f8057031e0644005804b00d2030409a8045002a0784148827320460c5c020828f0a52018200ac015035a012c03480c1031e04d4022800d0042064400b800b2a3e0ab412f8284802b012c03481ad049e008402e80c700be015c2d685a700160564014852d0aea0a3c17380eb0cbe)))) (q (q (ReplayFast.packedGroup 5 0x230c44f8009080e158c0af84a505821b6c00f84af0f160fa4299816d048602c497c81b9253e0362004c00700fa00040128073000a057c005804d0056090c15d80cd001211c4208801f2576008a005c00700e6001400582bb001a002400f400d80160aec003807d000200940398005001a0a3c1da87bb00c25d243a3802b0d9e01da006c037008656a2005c00700fa0004012800b0f16533a005c00b003e00ac05f807d000a001c039856302be16d42ed88cf10f61aec058824305e61394172830921a1002e03e8005000e01cc2b1800b05760cac26286cf0dd6007c457802b0b6a176c4619345322a00d2005c00502be001c0398243019a13648154007802a3bd4006807d0016007c2ba80070b9a005c002815f0042018c15d97bf2096008c012815900ea66343c18093063204dc08e8e951e62012c2a94021801a01f4182800b003e00142b3802500420104058402180fa002c00f800d000a132400383b10cc65024972889132d9005603e800b003e0a3c00698c90009001e006800b003e001400a828f000e63240d24015800a01ac058800d0016007c00381a5110a0104012400d80fa0034203802105765374029843500561344005801f005a0fda006c4070016007c002815f057a01f2005c007000a05e414781a5076a15a400b82f30b82074402f83cd05aa101a002c00500e6003400f8049004e001403985772aa6009c0028073001a007c00b801500620aec2bb85c103a2626425d800b0dde12d407d93331d2d00c60028073002a008c0158033001a007c00b85c103a212ec00583cd0d661b3c62795ed11d60694182870e802b009c0028073001a007c2bb976e801b00c40028073001a014c03184070576001c00a81a48067001403984e709a200cc203400d801a009401d8023007e00140398023001a0094010802d1fea0aea01dc00d0faa009c0028073037e02342cd80828063009c0028073006200f40df9283012600ac20d84e121da00ec02c403f946a101a01ec00d000a01cc01e82bb0042101c0118a35004900f60068025004605243ea8d9b086a556c015403b807a011cbf04031804e0014039800d004a1f5413e83dd00620aec0108407146a1b6401191ef32320eba018cf3700610036006802a802b009c002804500e5003603e8027000a01cc006828f0faa005401d8407007e018c15d8045af7e5094011403f80fa1f540028073001a0a3c00a803b008226242648407004e001403980b10cc601bc0a894730d1e18ac3a3820b0b7245e4049403b80521e0c013800500e6008493399c900a60aec0df80b10046045c0404015800a01cc0068ef5051d003603e8027000a) (q (ReplayFast.packedGroup 4 0x912006c00700e6002e2da802a80130024203800700fa00040128073000a057c00580110046056400782bb09ae00343c58015002600dc14783b50486438200ac009080e001c039800f0576135c36d80052a02230c44f84332c61004e2e9855304863a72007c07d0022008c014800f079e0024003807d0002006c012400f86560044011800b0012101c03e82f5000e01cc0028013001e00dc01c828f01260ed47f5400f800e01f4000802502b2174c0028553001e1e0c186801e802713bc033401180160024203807d05ea001c0008025000a01cc2b1814102b60f5415d921b07fe0cdc19583b5074e02c41478319006e004c9d7876700ae1d1c10f8092801701f40038073000a1324a8088c324fe002c1458022801713240068007000a01f4000802502be002c05f8014801b001c03980052a02232447888cf10f6230c9a28009080e01f4008801d003e0034015401582b20fa412181b8801b0bd436c83d70fb61aec3db98c931121c4438787790c2e1adc9af400b800e01cc00284c92a02232447888cf102a230c9a2884d0012101c03e82f500020094008801d02be002c15d824311fa00ac006801f115e62243bc86d90e221c3c30b86b50fb61edc17092a3041100360ac83e932c612e40dc400b800e01f4000802502b201cc00284c92a02) (ReplayFast.packedGroup 3 0x14bf3809302fa007c03e83a704c9000e0038002801b0014003800b001201cc2b1801903da00342ed88c524ae003c02a8092801f002c00c830903da01b402d808b012a1db42e182fc8017001c03980b1001e002c047828e80170014003807300fa00240588011080e0174005401180e23d4c2748663118e22349bf845b0a19002e002807d01620ec40048071000e01cc0af83190406024c005828f0ade170c9c9875f13a2557cb6f804711b2021c19f400b800e0024002807300162072007c00500fa0ec40048071000e000401280730ac6005c00685db024220744638023051e21240ac83e9005e4de420382050602))) (q (ReplayFast.packedGroup 2 0xa3c00380730012000c2038f5311864d1403e8001004a00a400285350282008c68683cf29ca007a007c00700e6002400184071ea6231c9bf93bd0009003600380730012000c2038f53118e223445b84e900fa00142b183b52756197c74685312c86115c089851129a2024a001c003051e001c039800d0632) (q (ReplayFast.packedGroup 1 0x1d7c1aa804712fd000e008800b000e01f40008025001a0a3c3c1801900e6002400184071ea6231492b80050126003c1d383190ec201ec0154011801a) (ReplayFast.packedGroup 0 0x160024003807d00020094006828f0f06000c2b7939313a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38387 : (runProg 6 (evenMask 217) (s38387,get4 s38387 0) p38387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h78 h87 h92 h93 h102 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38387 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R Z6996 u92 92),(R u1 Z4 1)⟩,⟨Z933,(R Z4484 u102 102),(R (R Z7845 u64 64) u128 128),Z933⟩,⟨Z1659,Z5219,Z1659,Z1659⟩,⟨(R u113 Z2510 113),Z5769,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3635,Z7227,(R Z188 u72 72)⟩,⟨Z1102,(R Z4915 u78 78),Z1102,Z1102⟩,⟨Z1888,Z5353,Z1888,Z1888⟩,⟨Z2669,Z6120,Z2669,Z2669⟩⟩,⟨⟨Z406,Z3858,Z7399,Z406⟩,⟨Z1219,(R Z5013 u102 102),Z1219,Z1219⟩,⟨(R (R Z2101 u72 72) u102 102),Z5477,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2844,Z6664,Z2844,Z2844⟩⟩,⟨⟨(R Z615 u92 92),Z4202,(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z615 u92 92)⟩,⟨Z1403,(R Z5129 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2300 45),(R Z5664 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3033 107),(R Z6891 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R (R Z7036 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z992,(R (R Z4534 u29 29) u93 93),Z992,Z992⟩,⟨Z1754,Z5251,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z5803,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R Z7293 u16 16),(R u65 Z239 65)⟩,⟨Z1127,Z4934,Z1127,Z1127⟩,⟨Z1967,Z5379,Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R Z6280 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z478,Z3886,Z7431,Z478⟩,⟨(R Z1279 u29 29),Z5046,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2205,Z5500,Z2205,Z2205⟩,⟨Z2878,(R Z6732 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z748 u16 16),Z4242,Z7661,(R Z748 u16 16)⟩,⟨Z1422,(R (R Z5149 u78 78) u102 102),Z1422,Z1422⟩,⟨(R u109 Z2321 109),Z5699,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),(R Z6919 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R Z7108 u92 92),(R u65 Z67 65)⟩,⟨Z1008,Z4568,Z1008,Z1008⟩,⟨(R u107 Z1819 107),Z5270,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),Z5854,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3756,(R Z7325 u16 16),(R u8 Z302 8)⟩,⟨(R u23 Z1154 23),Z4960,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2044,Z5414,Z2044,Z2044⟩,⟨Z2764,Z6384,Z2764,Z2764⟩⟩,⟨⟨(R u43 Z519 43),Z4107,(R (R Z7485 u64 64) u128 128),(R u43 Z519 43)⟩,⟨Z1317,(R Z5069 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2230 107),(R (R Z5603 u29 29) u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2934 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z813,(R (R Z4325 u29 29) u93 93),(R (R (R Z7696 u64 64) u92 92) u128 128),Z813⟩,⟨(R u30 Z1531 30),(R Z5172 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z5725 u29 29) u93 93) u102 102),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R u109 Z3143 109),(R (R Z6945 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3581,(R (R Z7162 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R Z1040 u92 92),Z4655,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1867,Z5299,Z1867,Z1867⟩,⟨Z2646,Z6020,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z354 8),Z3813,(R (R Z7356 u16 16) u92 92),(R u8 Z354 8)⟩,⟨(R u23 Z1173 23),Z4992,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u8 Z2062 8),Z5448,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u23 Z2807 23),Z6476,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z573,(R Z4154 u78 78),(R (R (R Z7530 u64 64) u92 92) u128 128),Z573⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5094 u78 78) u102 102),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2248 43),Z5634,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z2985 126),Z6858,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z883,(R (R Z4428 u29 29) u93 93),(R (R (R Z7768 u64 64) u92 92) u128 128),Z883⟩,⟨(R u23 Z1592 23),Z5201,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2476,(R (R Z5744 u29 29) u93 93),Z2476,Z2476⟩,⟨Z3252,(R Z6972 u92 92),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7012,(R u65 Z20 65)⟩,⟨Z960,Z4504,(R (R Z7852 u64 64) u128 128),Z960⟩,⟨(R (R Z1675 u94 94) u128 128),Z5237,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2514 113),Z5775,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3652,(R (R Z7237 u64 64) u128 128),(R Z192 u72 72)⟩,⟨(R u30 Z1106 30),Z4921,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u45 Z1898 45),Z5360,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2673,Z6152,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z434 65),Z3862,Z7406,(R u65 Z434 65)⟩,⟨Z1240,Z5018,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5483 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2856,(R (R Z6688 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4210 u29 29) u93 93),(R (R Z7622 u64 64) u128 128),(R u45 Z622 45)⟩,⟨(R Z1409 u92 92),(R Z5134 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2308 45),Z5669,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3042 107),(R (R Z6900 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R Z7060 u16 16),(R u1 Z38 1)⟩,⟨Z996,(R (R Z4539 u29 29) u93 93),Z996,Z996⟩,⟨(R Z1778 u102 102),Z5257,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2549 113),(R Z5818 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3688,(R (R Z7297 u16 16) u92 92),(R u8 Z258 8)⟩,⟨Z1134,Z4942,Z1134,Z1134⟩,⟨Z2017,(R Z5391 u102 102),Z2017,Z2017⟩,⟨(R u113 Z2719 113),Z6296,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z495,Z4056,Z7440,Z495⟩,⟨(R Z1302 u93 93),Z5051,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2214 43),Z5588,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2887 u128 128),(R (R Z6747 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z752,Z4268,Z7669,Z752⟩,⟨Z1426,(R Z5153 u78 78),Z1426,Z1426⟩,⟨(R u109 Z2325 109),(R (R (R Z5709 u29 29) u93 93) u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3099 u128 128),(R Z6927 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z7120,(R u65 Z71 65)⟩,⟨Z1019,Z4572,Z1019,Z1019⟩,⟨Z1833,Z5276,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z5865,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3761,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u23 Z1158 23),Z4965,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2049,Z5434,Z2049,Z2049⟩,⟨(R u126 Z2775 126),(R Z6412 u92 92),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4130 u78 78),Z7494,(R u43 Z531 43)⟩,⟨Z1321,(R Z5076 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2236 107),Z5608,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2949,(R (R Z6805 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R Z826 u78 78),Z4333,(R (R Z7711 u64 64) u128 128),(R Z826 u78 78)⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u62 62),(R Z5180 u78 78),(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R u30 (R Z1541 u29 29) 30) u62 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z5729 u29 29) u93 93) u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R u126 Z3205 126) u128 128),Z6953,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3601,(R Z7177 u16 16),(R u8 Z152 8)⟩,⟨Z1078,Z4700,Z1078,Z1078⟩,⟨Z1875,Z5307,Z1875,Z1875⟩,⟨Z2651,Z6048,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z360 8),Z3823,(R Z7371 u16 16),(R u8 Z360 8)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z4999,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z2066,(R (R Z5454 u29 29) u93 93),Z2066,Z2066⟩,⟨Z2819,(R Z6548 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R Z588 u16 16),(R Z4166 u78 78),Z7557,(R Z588 u16 16)⟩,⟨Z1360,(R Z5099 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2252 43),Z5646,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z2989 126),(R (R Z6868 u64 64) u128 128),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z906,Z4450,Z7803,Z906⟩,⟨Z1617,Z5205,Z1617,Z1617⟩,⟨(R Z2484 u128 128),(R (R Z5751 u29 29) u93 93),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3261 u128 128),Z6977,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R (R Z7021 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z983 u87 87),(R (R Z4516 u29 29) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5241,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),Z5782,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3658,(R Z7251 u92 92),(R u65 Z221 65)⟩,⟨Z1111,(R (R Z4926 u29 29) u93 93),Z1111,Z1111⟩,⟨(R u109 Z1931 109),(R (R (R Z5365 u29 29) u93 93) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,Z6188,Z2677,Z2677⟩⟩,⟨⟨Z455,Z3868,Z7415,Z455⟩,⟨(R Z1249 u87 87),Z5026,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2175,Z5488,Z2175,Z2175⟩,⟨(R Z2865 u64 64),Z6713,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4216,(R Z7633 u92 92),(R u109 Z659 109)⟩,⟨Z1414,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1414,Z1414⟩,⟨(R u45 Z2312 45),(R Z5683 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3052,Z6905,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,Z7070,(R u1 Z43 1)⟩,⟨Z1000,(R (R Z4543 u29 29) u93 93),Z1000,Z1000⟩,⟨(R Z1782 u102 102),(R (R Z5261 u29 29) u93 93),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2553 113),(R Z5829 u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3712,(R Z7307 u16 16),Z267⟩,⟨Z1144,Z4949,Z1144,Z1144⟩,⟨Z2022,(R Z5396 u102 102),Z2022,Z2022⟩,⟨Z2731,Z6320,Z2731,Z2731⟩⟩,⟨⟨Z505,Z4076,(R Z7451 u92 92),Z505⟩,⟨Z1307,(R Z5058 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2222 43),Z5594,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2891 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z767,(R (R Z4272 u29 29) u93 93),Z7682,Z767⟩,⟨Z1430,(R Z5158 u78 78),Z1430,Z1430⟩,⟨Z2329,(R (R Z5713 u29 29) u93 93),Z2329,Z2329⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R Z7131 u92 92),(R u65 Z115 65)⟩,⟨Z1027,Z4600,Z1027,Z1027⟩,⟨Z1850,Z5284,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z5960,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3765,(R Z7337 u16 16),Z341⟩,⟨(R u23 Z1162 23),Z4982,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u8 Z2053 8),Z5438,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2789,Z6440,Z2789,Z2789⟩⟩,⟨⟨(R u107 Z548 107),(R Z4142 u78 78),(R (R Z7511 u64 64) u128 128),(R u107 Z548 107)⟩,⟨(R u30 Z1325 30),(R Z5083 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2240 107),Z5612,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2971 u62 62),Z6821,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4352,(R (R Z7729 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,(R Z5187 u78 78),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5734 u29 29) u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z6959,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨Z161,Z3614,(R (R (R Z7187 u16 16) u64 64) u128 128),Z161⟩,⟨(R Z1093 u93 93),(R Z4905 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1879,(R (R Z5341 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2661,Z6072,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z369 8),Z3829,(R Z7383 u16 16),(R u8 Z369 8)⟩,⟨(R u23 Z1208 23),(R (R (R Z5004 u29 29) u93 93) u102 102),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2080,(R (R Z5458 u29 29) u93 93),Z2080,Z2080⟩,⟨Z2834,(R Z6560 u92 92),Z2834,Z2834⟩⟩,⟨⟨Z592,(R Z4178 u78 78),Z7570,Z592⟩,⟨Z1371,(R Z5117 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2272 107),(R (R Z5654 u29 29) u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2999,Z6875,Z2999,Z2999⟩⟩,⟨⟨Z922,Z4460,Z7819,Z922⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5211 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2496 49),Z5757,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,(R (R Z6981 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R (R Z7030 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z988 u87 87),(R (R (R Z4524 u29 29) u93 93) u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,(R (R Z5247 u29 29) u93 93),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z5791 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3674,(R (R Z7277 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R u30 Z1115 30),Z4930,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1962,(R (R Z5369 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2681,(R Z6248 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z471,Z3882,(R Z7424 u92 92),Z471⟩,⟨(R Z1253 u72 72),(R Z5035 u102 102),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2201,Z5493,Z2201,Z2201⟩,⟨Z2870,(R Z6721 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R Z693 u16 16),Z4232,(R Z7648 u92 92),(R Z693 u16 16)⟩,⟨Z1418,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1418,Z1418⟩,⟨(R u109 Z2316 109),Z5694,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),Z6913,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,Z7087,(R u65 Z63 65)⟩,⟨Z1004,Z4556,Z1004,Z1004⟩,⟨(R u43 Z1793 43),(R (R Z5265 u29 29) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),Z5839,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3724,(R Z7317 u16 16),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1149 23),(R (R Z4955 u29 29) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2032,Z5407,Z2032,Z2032⟩,⟨Z2750,Z6352,Z2750,Z2750⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4080 u29 29) u93 93),Z7465,(R Z510 u78 78)⟩,⟨(R u30 Z1312 30),(R Z5063 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u107 Z2226 107),(R (R Z5599 u29 29) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z775,Z4300,(R (R Z7687 u64 64) u128 128),Z775⟩,⟨Z1434,(R (R Z5166 u78 78) u102 102),Z1434,Z1434⟩,⟨(R u45 Z2334 45),(R (R Z5720 u29 29) u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3119 45),Z6938,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3561,(R (R Z7151 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1036 u92 92),(R Z4632 u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1859,Z5294,Z1859,Z1859⟩,⟨Z2628,(R Z5992 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3774,(R (R Z7343 u16 16) u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨(R u23 Z1166 23),Z4987,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u8 Z2058 8),(R (R Z5443 u29 29) u93 93),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u23 Z2796 23),(R Z6456 u92 92),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4147 u29 29) u78 78) u93 93),Z7518,(R u107 Z557 107)⟩,⟨Z1342,(R Z5089 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2244 43),Z5624,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z2978 126),(R Z6843 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4424,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,Z5196,Z1582,Z1582⟩,⟨(R Z2457 u16 16),(R (R Z5739 u29 29) u93 93),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3234 u64 64),Z6965,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z177,Z3618,(R (R Z7201 u64 64) u128 128),Z177⟩,⟨(R u30 Z1097 30),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1884,Z5345,Z1884,Z1884⟩,⟨Z2665,(R (R Z6100 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z376 8),Z3843,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u8 Z376 8)⟩,⟨(R u8 Z1213 8),(R (R Z5008 u29 29) u93 93),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R Z5463 u29 29) u93 93),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R Z2838 u87 87),Z6608,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z609,Z4194,Z7582,Z609⟩,⟨Z1384,(R Z5124 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2276 107),(R (R Z5658 u29 29) u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3016 43),Z6884,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z927,(R (R Z4471 u29 29) u93 93),Z7833,Z927⟩,⟨(R u30 Z1626 30),Z5215,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2506 113),(R Z5764 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,Z6990,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R Z6997 u92 92),(R u1 Z5 1)⟩,⟨Z934,Z4492,(R (R Z7847 u64 64) u128 128),Z934⟩,⟨(R (R Z1672 u92 92) u94 94),Z5221,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2511 113),Z5770,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3637,(R Z7228 u92 92),(R Z189 u72 72)⟩,⟨(R u30 Z1103 30),(R Z4917 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1889,(R Z5355 u102 102),Z1889,Z1889⟩,⟨Z2670,Z6124,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z408 1),Z3859,Z7400,(R u1 Z408 1)⟩,⟨(R u8 Z1220 8),Z5014,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5478,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R (R Z6672 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R Z616 u92 92),Z4204,Z7608,(R Z616 u92 92)⟩,⟨Z1404,(R (R Z5130 u78 78) u102 102),Z1404,Z1404⟩,⟨(R u45 Z2301 45),Z5665,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3035 107),Z6893,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R Z7054 u16 16),(R u65 Z34 65)⟩,⟨Z993,(R (R Z4536 u29 29) u93 93),Z993,Z993⟩,⟨Z1755,Z5252,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z5804,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3683,(R Z7294 u16 16),Z244⟩,⟨Z1128,Z4936,Z1128,Z1128⟩,⟨Z1969,Z5384,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6284 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z480,(R Z4050 u78 78),(R (R Z7433 u64 64) u128 128),Z480⟩,⟨Z1283,Z5047,Z1283,Z1283⟩,⟨Z2206,Z5505,Z2206,Z2206⟩,⟨Z2879,Z6733,Z2879,Z2879⟩⟩,⟨⟨(R Z749 u16 16),Z4244,Z7663,(R Z749 u16 16)⟩,⟨Z1423,(R Z5150 u78 78),Z1423,Z1423⟩,⟨(R u109 Z2322 109),Z5701,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R Z6920 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,Z7112,(R u65 Z68 65)⟩,⟨Z1009,Z4569,Z1009,Z1009⟩,⟨(R u107 Z1827 107),Z5271,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),Z5856,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3758,(R Z7328 u16 16),(R u23 (R u8 Z303 8) 23)⟩,⟨(R u23 Z1155 23),Z4961,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2046,Z5416,Z2046,Z2046⟩,⟨(R u126 Z2769 126),Z6392,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4122 u78 78),(R (R Z7487 u64 64) u128 128),(R u43 Z521 43)⟩,⟨(R u30 Z1318 30),(R Z5070 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2232 107),(R (R Z5604 u29 29) u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),Z6794,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z822,(R (R Z4326 u29 29) u93 93),Z7706,Z822⟩,⟨(R u30 Z1533 30),(R Z5173 u78 78),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z5726 u29 29) u93 93) u102 102),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨(R u109 Z3145 109),Z6946,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z139,Z3582,(R (R Z7171 u64 64) u128 128),Z139⟩,⟨(R Z1041 u92 92),Z4676,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1869,Z5300,Z1869,Z1869⟩,⟨Z2647,(R (R Z6028 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u8 Z356 8),Z3814,(R (R Z7358 u16 16) u92 92),(R u8 Z356 8)⟩,⟨Z1201,(R Z4994 u102 102),Z1201,Z1201⟩,⟨Z2063,Z5449,Z2063,Z2063⟩,⟨Z2815,Z6484,Z2815,Z2815⟩⟩,⟨⟨Z579,(R Z4156 u78 78),(R (R Z7545 u64 64) u128 128),Z579⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5095 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2249 43),Z5638,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2986,(R (R Z6862 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z894,Z4431,Z7797,Z894⟩,⟨Z1604,Z5202,Z1604,Z1604⟩,⟨Z2479,(R (R Z5746 u29 29) u93 93),Z2479,Z2479⟩,⟨Z3255,Z6974,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R (R Z7015 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z970,(R (R Z4513 u29 29) u93 93),Z970,Z970⟩,⟨(R (R Z1676 u92 92) u128 128),Z5238,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2515 113),Z5776,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3653,(R Z7238 u92 92),(R Z193 u72 72)⟩,⟨Z1107,Z4922,Z1107,Z1107⟩,⟨(R u45 Z1899 45),Z5362,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2674,Z6160,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z437 65),Z3863,(R (R Z7410 u64 64) u128 128),(R u65 Z437 65)⟩,⟨Z1242,Z5020,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5484 u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2861 u64 64),Z6692,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4211 u29 29) u93 93),(R (R Z7626 u64 64) u128 128),(R u45 Z625 45)⟩,⟨(R Z1410 u92 92),(R Z5135 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2309 45),Z5671,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),(R Z6901 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R Z7062 u16 16),(R u1 Z39 1)⟩,⟨Z997,(R (R Z4540 u29 29) u93 93),Z997,Z997⟩,⟨(R Z1779 u102 102),(R (R Z5258 u29 29) u93 93),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2550 113),(R Z5819 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3707,(R Z7303 u16 16),(R u8 Z261 8)⟩,⟨Z1140,Z4946,Z1140,Z1140⟩,⟨Z2018,(R Z5392 u102 102),Z2018,Z2018⟩,⟨(R u113 Z2720 113),Z6300,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z4062,Z7442,Z499⟩,⟨Z1304,Z5053,Z1304,Z1304⟩,⟨(R u43 Z2216 43),(R Z5590 u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2888 u128 128),(R Z6748 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z753,(R (R Z4269 u29 29) u93 93),(R (R Z7672 u64 64) u128 128),Z753⟩,⟨Z1427,(R Z5154 u78 78),Z1427,Z1427⟩,⟨(R u109 Z2326 109),(R (R Z5710 u29 29) u93 93),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6928 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3517,Z7125,Z87⟩,⟨Z1021,Z4576,Z1021,Z1021⟩,⟨Z1837,Z5279,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z5867,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3762,(R Z7332 u16 16),(R u8 Z309 8)⟩,⟨(R u23 Z1159 23),Z4979,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2050,(R Z5435 u102 102),Z2050,Z2050⟩,⟨(R u126 Z2778 126),Z6420,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4132 u78 78),Z7496,(R u107 Z542 107)⟩,⟨Z1322,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1322,Z1322⟩,⟨(R u107 Z2237 107),(R Z5609 u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2960,Z6806,Z2960,Z2960⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4338 u102 102),Z7719,(R (R Z827 u72 72) u78 78)⟩,⟨(R (R u30 Z1545 30) u62 62),(R Z5183 u78 78),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z5731 u29 29) u93 93) u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),Z6954,(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3602,(R (R Z7178 u16 16) u92 92),(R u8 Z158 8)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4712,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1876,Z5309,Z1876,Z1876⟩,⟨Z2652,Z6056,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z363 8),Z3826,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u8 Z363 8)⟩,⟨(R u23 Z1205 23),Z5001,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u8 Z2067 8),(R (R Z5455 u29 29) u93 93),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2821,(R Z6550 u92 92),Z2821,Z2821⟩⟩,⟨⟨Z589,(R Z4168 u78 78),(R (R Z7560 u64 64) u128 128),Z589⟩,⟨Z1361,(R Z5101 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2269 107),Z5649,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z2990 126),Z6870,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z908,Z4451,(R (R Z7807 u64 64) u128 128),Z908⟩,⟨(R (R Z1619 u87 87) u93 93),Z5207,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2485 u128 128),(R Z5753 u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3262 u128 128),Z6978,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,Z7022,(R u65 Z25 65)⟩,⟨(R Z984 u87 87),(R (R Z4520 u29 29) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5242,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),Z5783,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3660,(R Z7255 u92 92),(R u65 Z225 65)⟩,⟨(R u30 Z1112 30),Z4927,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1939 u102 102),(R (R Z5366 u29 29) u93 93),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2678,(R Z6194 u92 92),Z2678,Z2678⟩⟩,⟨⟨Z459,Z3875,Z7417,Z459⟩,⟨(R (R Z1250 u72 72) u87 87),Z5028,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2176,Z5489,Z2176,Z2176⟩,⟨(R Z2866 u64 64),(R Z6715 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4220,(R Z7644 u92 92),(R (R Z665 u78 78) u93 93)⟩,⟨Z1415,(R (R (R (R Z5140 u29 29) u78 78) u93 93) u102 102),Z1415,Z1415⟩,⟨(R u109 Z2313 109),(R Z5684 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,(R Z6907 u92 92),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z7074,(R u1 Z44 1)⟩,⟨Z1001,(R (R Z4544 u29 29) u93 93),Z1001,Z1001⟩,⟨Z1784,(R (R Z5262 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z5831 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3715,(R Z7308 u16 16),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1145 u94 94),Z4951,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2025,Z5403,Z2025,Z2025⟩,⟨Z2734,Z6332,Z2734,Z2734⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4077 u29 29) u93 93),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z506 u78 78)⟩,⟨(R u30 Z1308 30),(R Z5060 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2223 43),Z5595,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2892 u128 128),(R Z6767 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z772,Z4276,Z7683,Z772⟩,⟨Z1431,(R Z5159 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2330 45),(R (R Z5714 u29 29) u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6933,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,(R Z7134 u92 92),(R u65 Z116 65)⟩,⟨Z1028,Z4603,Z1028,Z1028⟩,⟨Z1853,(R Z5288 u102 102),Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z5972,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z344,Z3767,(R Z7339 u16 16),Z344⟩,⟨(R u23 Z1163 23),(R Z4983 u102 102),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2054,Z5439,Z2054,Z2054⟩,⟨Z2792,(R (R Z6446 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u107 Z551 107),(R Z4144 u78 78),(R Z7512 u92 92),(R u107 Z551 107)⟩,⟨(R u30 Z1326 30),(R Z5084 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2241 107),Z5613,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2972 u62 62),Z6824,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4366,(R (R Z7732 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,(R Z5189 u78 78),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5735 u29 29) u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6960,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z165,Z3615,Z7191,Z165⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4906 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1880,Z5342,Z1880,Z1880⟩,⟨Z2662,Z6084,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z372 8),Z3830,(R Z7386 u16 16),(R u8 Z372 8)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R (R Z5005 u29 29) u93 93),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2081,(R (R Z5459 u29 29) u93 93),Z2081,Z2081⟩,⟨(R Z2835 u87 87),(R (R (R Z6566 u64 64) u92 92) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z596,(R Z4180 u78 78),Z7574,Z596⟩,⟨Z1381,(R Z5118 u78 78),Z1381,Z1381⟩,⟨(R u107 Z2273 107),(R (R (R Z5655 u29 29) u93 93) u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3005 43),(R (R Z6877 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z923,Z4466,(R (R Z7822 u64 64) u128 128),Z923⟩,⟨(R Z1623 u87 87),Z5212,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2499 49),Z5758,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3321,Z6986,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,Z7032,(R u65 Z29 65)⟩,⟨Z989,(R (R Z4528 u29 29) u93 93),Z989,Z989⟩,⟨Z1742,Z5248,Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z5792 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R (R Z7282 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1122,Z4931,Z1122,Z1122⟩,⟨Z1964,(R (R Z5370 u29 29) u93 93),Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R Z6262 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z3883,Z7426,Z472⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨Z2202,Z5494,Z2202,Z2202⟩,⟨Z2872,Z6725,Z2872,Z2872⟩⟩,⟨⟨Z724,Z4234,(R Z7649 u92 92),Z724⟩,⟨Z1419,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1419,Z1419⟩,⟨(R u109 Z2317 109),Z5695,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3074 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z7092,(R u65 Z64 65)⟩,⟨Z1005,(R Z4558 u102 102),Z1005,Z1005⟩,⟨Z1807,(R (R Z5267 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u113 Z2558 113),Z5840,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3733,(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z298 u78 78) u102 102)⟩,⟨(R u23 Z1150 23),Z4957,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2035,Z5408,Z2035,Z2035⟩,⟨(R Z2756 u62 62),Z6356,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z511 u78 78),Z4082,(R (R Z7467 u64 64) u128 128),(R Z511 u78 78)⟩,⟨(R u30 Z1313 30),(R (R Z5065 u78 78) u102 102),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u107 Z2227 107),(R (R (R Z5600 u29 29) u93 93) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),Z6779,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z776,Z4304,(R Z7689 u92 92),Z776⟩,⟨Z1436,(R (R Z5167 u78 78) u102 102),Z1436,Z1436⟩,⟨(R u45 Z2336 45),(R (R Z5721 u29 29) u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6940,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7152,(R u65 Z126 65)⟩,⟨(R Z1037 u92 92),(R Z4636 u102 102),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1862,Z5295,Z1862,Z1862⟩,⟨Z2633,Z6008,Z2633,Z2633⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3794,(R Z7351 u16 16),(R (R Z350 u72 72) u87 87)⟩,⟨(R u23 Z1167 23),Z4988,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u8 Z2059 8),Z5445,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u23 Z2797 23),Z6462,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R Z7521 u64 64) u128 128),(R u107 Z558 107)⟩,⟨Z1343,(R Z5090 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2245 43),(R Z5627 u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z2979 126),(R Z6846 u92 92),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4425 u29 29) u93 93),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1589 23),(R (R Z5197 u29 29) u93 93),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5740 u29 29) u93 93),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),Z6966,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z181,Z3619,Z7210,Z181⟩,⟨Z1098,(R Z4911 u78 78),Z1098,Z1098⟩,⟨Z1885,Z5347,Z1885,Z1885⟩,⟨Z2666,(R Z6108 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3847,(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R u8 Z377 8) u16 16)⟩,⟨(R u8 Z1215 8),(R (R Z5009 u29 29) u93 93),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z5473 u102 102),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R Z2839 u87 87),(R (R Z6626 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z612 u92 92),Z4195,Z7583,(R Z612 u92 92)⟩,⟨Z1385,(R Z5126 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2277 107),(R (R Z5659 u29 29) u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3018 43),(R Z6885 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z930,(R (R Z4472 u29 29) u93 93),(R (R Z7836 u64 64) u128 128),Z930⟩,⟨(R u30 Z1627 30),Z5216,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2507 113),(R Z5765 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,(R (R Z6991 u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z6999 u92 92),(R u1 Z18 1)⟩,⟨Z936,Z4496,(R (R Z7850 u64 64) u128 128),Z936⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5235,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2512 113),Z5773,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3641,Z7234,(R Z190 u72 72)⟩,⟨(R u30 Z1104 30),(R Z4918 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1890,Z5357,Z1890,Z1890⟩,⟨Z2671,(R Z6132 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R Z7401 u92 92),(R u1 Z414 1)⟩,⟨(R u8 Z1221 8),Z5015,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5480,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,Z6676,Z2852,Z2852⟩⟩,⟨⟨(R Z617 u92 92),Z4208,(R (R Z7611 u64 64) u128 128),(R Z617 u92 92)⟩,⟨(R Z1407 u92 92),(R Z5131 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),Z5666,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3037 107),Z6895,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R Z7056 u16 16),Z35⟩,⟨Z994,(R (R Z4537 u29 29) u93 93),Z994,Z994⟩,⟨Z1771,Z5253,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z5807,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3684,(R Z7295 u16 16),Z247⟩,⟨Z1131,Z4940,Z1131,Z1131⟩,⟨Z1996,Z5385,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,(R Z4052 u78 78),(R Z7434 u92 92),Z488⟩,⟨Z1284,Z5048,Z1284,Z1284⟩,⟨(R u43 Z2212 43),Z5507,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2882,Z6736,Z2882,Z2882⟩⟩,⟨⟨Z750,Z4252,Z7664,Z750⟩,⟨Z1424,(R Z5151 u78 78),Z1424,Z1424⟩,⟨(R u109 Z2323 109),Z5706,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R (R Z6922 u16 16) u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R (R Z7117 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1014,Z4570,Z1014,Z1014⟩,⟨(R u107 Z1828 107),Z5272,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z5859,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3759,(R Z7329 u16 16),(R u8 Z305 8)⟩,⟨(R u23 Z1156 23),Z4962,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2047,Z5431,Z2047,Z2047⟩,⟨(R u126 Z2771 126),(R (R Z6400 u64 64) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4124 u78 78),(R (R Z7488 u64 64) u128 128),(R u43 Z522 43)⟩,⟨(R u30 Z1319 30),(R Z5072 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2233 107),(R (R Z5605 u29 29) u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R Z6796 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4327 u29 29) u93 93),Z7707,(R (R Z824 u72 72) u78 78)⟩,⟨(R u30 Z1536 30),(R Z5177 u78 78),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z5727 u29 29) u93 93) u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3189 126),Z6948,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z141,Z3598,(R Z7173 u16 16),Z141⟩,⟨Z1042,Z4692,Z1042,Z1042⟩,⟨Z1870,Z5302,Z1870,Z1870⟩,⟨Z2648,Z6032,Z2648,Z2648⟩⟩,⟨⟨(R u8 Z357 8),Z3816,(R (R Z7360 u16 16) u92 92),(R u8 Z357 8)⟩,⟨(R u23 Z1202 23),Z4996,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u8 Z2064 8),Z5451,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2816,(R (R Z6490 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4158 u78 78) u102 102),Z7547,(R Z586 u16 16)⟩,⟨(R Z1357 u92 92),(R Z5096 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2250 43),Z5639,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2987,Z6863,Z2987,Z2987⟩⟩,⟨⟨Z904,Z4432,Z7798,Z904⟩,⟨Z1605,Z5203,Z1605,Z1605⟩,⟨(R Z2482 u128 128),(R (R Z5747 u29 29) u93 93),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3258 u128 128),Z6975,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,Z7016,(R u65 Z22 65)⟩,⟨Z971,(R (R Z4514 u29 29) u93 93),Z971,Z971⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5239 u102 102),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2516 113),Z5778,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3654,Z7246,(R u1 Z195 1)⟩,⟨(R u30 Z1109 30),Z4924,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u45 Z1904 45),(R (R Z5363 u29 29) u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2675,(R (R Z6168 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z440 65),Z3864,Z7411,(R u65 Z440 65)⟩,⟨Z1245,Z5023,Z1245,Z1245⟩,⟨Z2155,(R Z5485 u102 102),Z2155,Z2155⟩,⟨Z2863,(R (R Z6700 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4212 u29 29) u93 93),(R (R Z7629 u64 64) u128 128),(R u45 Z627 45)⟩,⟨(R Z1411 u92 92),(R Z5137 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2310 45),(R Z5681 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3045 107),Z6902,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R Z7065 u16 16),(R u1 Z41 1)⟩,⟨Z998,(R (R Z4541 u29 29) u93 93),Z998,Z998⟩,⟨(R Z1780 u102 102),(R (R Z5259 u29 29) u93 93),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2551 113),(R Z5825 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3708,(R Z7305 u16 16),(R u8 Z262 8)⟩,⟨(R Z1142 u94 94),Z4947,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2020,(R Z5393 u102 102),Z2020,Z2020⟩,⟨(R u113 Z2725 113),Z6304,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z500,Z4064,(R (R Z7443 u64 64) u128 128),Z500⟩,⟨(R Z1305 u93 93),Z5055,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2219 43),Z5592,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2889,Z6757,Z2889,Z2889⟩⟩,⟨⟨Z756,(R (R Z4270 u29 29) u93 93),(R (R Z7677 u64 64) u128 128),Z756⟩,⟨Z1428,(R Z5156 u78 78),Z1428,Z1428⟩,⟨(R u109 Z2327 109),(R (R Z5711 u29 29) u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6929 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,(R (R Z7127 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1022,Z4580,Z1022,Z1022⟩,⟨Z1841,Z5281,Z1841,Z1841⟩,⟨(R u113 Z2612 113),Z5870,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3763,(R (R Z7333 u16 16) u92 92),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u23 Z1160 23),(R (R Z4980 u29 29) u93 93),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2051,Z5436,Z2051,Z2051⟩,⟨(R Z2783 u102 102),Z6432,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4138 u78 78),(R Z7502 u92 92),(R u107 Z545 107)⟩,⟨Z1323,(R Z5079 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2238 107),Z5610,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2962,(R (R Z6817 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z828 u72 72),(R Z4340 u102 102),(R (R Z7722 u64 64) u128 128),(R Z828 u72 72)⟩,⟨Z1572,(R Z5184 u78 78),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5732 u29 29) u93 93),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z6955,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3604,(R Z7181 u16 16),(R u8 Z159 8)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4720,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1877,Z5311,Z1877,Z1877⟩,⟨Z2659,(R Z6064 u92 92),Z2659,Z2659⟩⟩,⟨⟨(R u8 Z365 8),Z3827,(R Z7377 u16 16),(R u8 Z365 8)⟩,⟨(R u23 Z1206 23),(R (R Z5002 u29 29) u93 93),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u8 Z2068 8),(R (R (R Z5456 u29 29) u93 93) u102 102),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2827,(R Z6552 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R Z590 u16 16),(R Z4172 u78 78),(R (R Z7563 u64 64) u128 128),(R Z590 u16 16)⟩,⟨Z1362,(R Z5115 u78 78),Z1362,Z1362⟩,⟨(R u107 Z2270 107),Z5651,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z2991 126),(R (R Z6873 u64 64) u128 128),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z920,Z4454,(R (R Z7811 u64 64) u128 128),Z920⟩,⟨(R (R Z1620 u87 87) u93 93),Z5209,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2486 u128 128),Z5754,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3263,Z6979,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z7023,(R u65 Z26 65)⟩,⟨(R Z985 u87 87),(R (R (R Z4521 u29 29) u93 93) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5243,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z5787,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R (R (R Z7256 u64 64) u92 92) u128 128),(R u65 Z226 65)⟩,⟨(R u30 Z1113 30),Z4928,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1950,(R (R Z5367 u29 29) u93 93),Z1950,Z1950⟩,⟨Z2679,(R (R Z6230 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z460,Z3880,Z7419,Z460⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5029 u102 102),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2177,Z5490,Z2177,Z2177⟩,⟨Z2867,Z6718,Z2867,Z2867⟩⟩,⟨⟨(R u30 Z677 30),(R Z4224 u102 102),(R Z7646 u92 92),(R u30 Z677 30)⟩,⟨Z1416,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z5687,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3061,Z6911,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,Z7078,(R u1 Z45 1)⟩,⟨Z1002,(R (R Z4550 u29 29) u93 93),Z1002,Z1002⟩,⟨(R u43 Z1789 43),(R (R Z5263 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R Z5836 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3716,(R (R Z7310 u16 16) u92 92),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1146 u94 94),Z4953,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2028,Z5404,Z2028,Z2028⟩,⟨Z2737,Z6340,Z2737,Z2737⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4078 u29 29) u93 93),Z7463,(R Z507 u78 78)⟩,⟨Z1310,(R Z5061 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2224 43),Z5597,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2893,(R (R Z6769 u16 16) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z773,(R Z4284 u102 102),(R (R Z7684 u64 64) u128 128),Z773⟩,⟨Z1432,(R Z5162 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2331 45),(R (R Z5716 u29 29) u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z6934,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,(R (R (R Z7136 u64 64) u92 92) u128 128),(R u65 Z117 65)⟩,⟨Z1031,Z4620,Z1031,Z1031⟩,⟨Z1856,(R Z5289 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z5980,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3771,(R Z7340 u16 16),(R (R Z347 u72 72) u87 87)⟩,⟨(R u23 Z1164 23),Z4984,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u8 Z2056 8),Z5440,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u23 Z2794 23),(R (R Z6448 u64 64) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4145 u29 29) u78 78) u93 93),Z7516,(R u107 Z554 107)⟩,⟨Z1327,(R Z5085 u78 78),Z1327,Z1327⟩,⟨Z2242,Z5614,Z2242,Z2242⟩,⟨(R u126 Z2973 126),(R (R Z6828 u64 64) u128 128),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4368,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1580 23),(R Z5191 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2435,(R (R Z5737 u29 29) u93 93),Z2435,Z2435⟩,⟨Z3211,(R Z6961 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z175,Z3616,(R Z7192 u92 92),Z175⟩,⟨Z1095,(R Z4908 u78 78),Z1095,Z1095⟩,⟨Z1882,Z5343,Z1882,Z1882⟩,⟨Z2663,Z6092,Z2663,Z2663⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3831,(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R u8 Z374 8) u16 16)⟩,⟨(R u23 Z1210 23),(R (R Z5006 u29 29) u93 93),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2083,(R (R Z5460 u29 29) u93 93),Z2083,Z2083⟩,⟨(R Z2836 u87 87),(R (R (R Z6568 u64 64) u92 92) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z602,(R Z4188 u78 78),(R (R Z7577 u64 64) u128 128),Z602⟩,⟨Z1382,(R (R Z5119 u78 78) u102 102),Z1382,Z1382⟩,⟨(R u107 Z2274 107),(R (R Z5656 u29 29) u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3009 43),(R (R Z6880 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z924,(R (R Z4469 u29 29) u93 93),(R (R Z7829 u64 64) u128 128),Z924⟩,⟨(R (R Z1624 u87 87) u93 93),Z5213,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2503 49),(R Z5761 u102 102),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3323,Z6987,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3434,(R (R Z7033 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z990,(R (R Z4530 u29 29) u93 93),Z990,Z990⟩,⟨Z1748,Z5249,Z1748,Z1748⟩,⟨(R u49 Z2526 49),(R Z5795 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R (R Z7289 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1124,Z4932,Z1124,Z1124⟩,⟨Z1965,(R (R Z5372 u29 29) u93 93),Z1965,Z1965⟩,⟨(R u49 Z2693 49),(R Z6270 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z475,Z3884,Z7429,Z475⟩,⟨(R Z1275 u29 29),Z5043,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2203,Z5495,Z2203,Z2203⟩,⟨Z2873,Z6726,Z2873,Z2873⟩⟩,⟨⟨(R Z746 u16 16),Z4236,(R Z7650 u92 92),(R Z746 u16 16)⟩,⟨Z1420,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1420,Z1420⟩,⟨(R u109 Z2319 109),Z5697,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3075 u64 64),(R Z6917 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R (R Z7094 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1006,(R Z4560 u102 102),Z1006,Z1006⟩,⟨(R u107 Z1815 107),Z5268,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,Z5843,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3735,(R Z7320 u16 16),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1151 23),(R Z4958 u102 102),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2041,Z5411,Z2041,Z2041⟩,⟨(R Z2759 u62 62),(R Z6364 u92 92),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z512,Z4084,(R (R Z7478 u64 64) u128 128),Z512⟩,⟨(R u30 Z1314 30),(R Z5066 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u107 Z2228 107),(R (R Z5601 u29 29) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),Z6781,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z809,Z4318,(R Z7692 u92 92),Z809⟩,⟨Z1437,(R (R Z5168 u78 78) u102 102),Z1437,Z1437⟩,⟨(R u45 Z2338 45),(R (R Z5722 u29 29) u93 93),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6941,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7158,(R u65 Z127 65)⟩,⟨Z1038,(R Z4640 u102 102),Z1038,Z1038⟩,⟨Z1863,Z5297,Z1863,Z1863⟩,⟨Z2639,Z6012,Z2639,Z2639⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3800,(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z351 u72 72) u87 87)⟩,⟨(R u23 Z1168 23),Z4990,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2060,(R Z5446 u102 102),Z2060,Z2060⟩,⟨(R u23 Z2802 23),Z6470,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z559,(R Z4150 u78 78),(R Z7523 u92 92),Z559⟩,⟨Z1353,(R (R (R Z5091 u29 29) u78 78) u93 93),Z1353,Z1353⟩,⟨(R u43 Z2246 43),(R Z5631 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z2983 126),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4426 u29 29) u93 93),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1590 23),Z5199,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5742 u29 29) u93 93),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),Z6967,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z182,Z3620,Z7215,Z182⟩,⟨(R u30 Z1100 30),(R Z4912 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1886,Z5351,Z1886,Z1886⟩,⟨Z2667,Z6112,Z2667,Z2667⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3849,(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R u8 Z378 8) u16 16)⟩,⟨(R u8 Z1217 8),(R (R Z5011 u29 29) u93 93),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2099 u72 72) u102 102),Z5474,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2840,(R (R Z6628 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z613,Z4196,Z7584,Z613⟩,⟨Z1397,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1397,Z1397⟩,⟨(R u107 Z2278 107),(R (R Z5660 u29 29) u93 93),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3028 107),Z6886,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z931,Z4474,(R (R Z7839 u64 64) u128 128),Z931⟩,⟨(R u30 Z1636 30),Z5217,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2508 113),(R Z5767 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z6994 u92 92),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R (R (R Z7000 u64 64) u92 92) u128 128),(R u65 Z19 65)⟩,⟨(R u23 Z941 23),Z4500,(R (R Z7851 u64 64) u128 128),(R u23 Z941 23)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5236 u29 29) u93 93),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2513 113),Z5774,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z191,Z3651,Z7235,Z191⟩,⟨Z1105,(R Z4920 u78 78),Z1105,Z1105⟩,⟨(R u45 Z1892 45),Z5358,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2672,Z6140,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z423 1),Z3861,Z7403,(R u1 Z423 1)⟩,⟨Z1238,Z5016,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5481 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,Z6680,Z2853,Z2853⟩⟩,⟨⟨Z618,(R (R Z4209 u29 29) u93 93),(R (R Z7617 u64 64) u128 128),Z618⟩,⟨(R Z1408 u92 92),(R Z5133 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2307 45),Z5667,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3041 107),Z6897,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R (R Z7058 u16 16) u92 92),(R u1 Z36 1)⟩,⟨Z995,(R (R Z4538 u29 29) u93 93),Z995,Z995⟩,⟨Z1772,Z5255,Z1772,Z1772⟩,⟨(R u49 Z2532 49),Z5813,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3686,(R Z7296 u16 16),(R u8 Z249 8)⟩,⟨Z1133,(R (R Z4941 u29 29) u93 93),Z1133,Z1133⟩,⟨Z2008,Z5389,Z2008,Z2008⟩,⟨(R u113 Z2718 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z489,Z4054,Z7436,Z489⟩,⟨(R Z1301 u93 93),Z5050,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2213 43),(R (R Z5587 u29 29) u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2885,Z6742,Z2885,Z2885⟩⟩,⟨⟨Z751,Z4262,(R (R Z7666 u64 64) u128 128),Z751⟩,⟨Z1425,(R Z5152 u78 78),Z1425,Z1425⟩,⟨(R u109 Z2324 109),(R (R Z5708 u29 29) u93 93),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3092,(R Z6925 u16 16),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R Z7118 u92 92),(R u65 Z70 65)⟩,⟨Z1016,Z4571,Z1016,Z1016⟩,⟨(R u107 Z1830 107),Z5273,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),Z5863,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3760,(R Z7330 u16 16),(R u23 (R u8 Z306 8) 23)⟩,⟨(R u23 Z1157 23),Z4963,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2048,(R (R Z5432 u29 29) u93 93),Z2048,Z2048⟩,⟨Z2773,Z6404,Z2773,Z2773⟩⟩,⟨⟨(R u43 Z528 43),(R Z4128 u78 78),Z7489,(R u43 Z528 43)⟩,⟨(R u30 Z1320 30),(R Z5075 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u107 Z2234 107),(R (R Z5607 u29 29) u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,Z6801,Z2946,Z2946⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4328 u29 29) u93 93),Z7708,(R (R Z825 u72 72) u78 78)⟩,⟨(R u30 (R Z1540 u29 29) 30),(R Z5179 u78 78),(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z5728 u29 29) u93 93) u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u126 Z3201 126),(R Z6949 u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3599,(R Z7175 u16 16),(R u8 Z146 8)⟩,⟨(R Z1067 u29 29),Z4696,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1873,Z5306,Z1873,Z1873⟩,⟨Z2650,(R Z6040 u16 16),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z359 8),Z3817,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u8 Z359 8)⟩,⟨(R u23 Z1203 23),Z4997,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u8 Z2065 8),Z5453,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2818,(R (R Z6492 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4160 u78 78) u102 102),(R (R Z7556 u64 64) u128 128),(R Z587 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5098 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2251 43),Z5643,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2988,Z6864,Z2988,Z2988⟩⟩,⟨⟨Z905,Z4449,(R (R Z7802 u64 64) u128 128),Z905⟩,⟨Z1608,Z5204,Z1608,Z1608⟩,⟨Z2483,(R (R Z5749 u29 29) u93 93),Z2483,Z2483⟩,⟨(R Z3260 u128 128),Z6976,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,Z7018,(R u65 Z23 65)⟩,⟨Z982,(R (R Z4515 u29 29) u93 93),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5240,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),Z5779,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3656,(R (R Z7247 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u30 Z1110 30),Z4925,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u109 Z1930 109),(R (R Z5364 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2676,Z6186,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z449 65),Z3866,Z7412,(R u65 Z449 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5025,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2169,(R Z5487 u102 102),Z2169,Z2169⟩,⟨(R Z2864 u64 64),(R (R Z6708 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4214,(R (R Z7632 u64 64) u128 128),(R u109 Z657 109)⟩,⟨Z1412,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1412,Z1412⟩,⟨(R u45 Z2311 45),(R Z5682 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3047,Z6904,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R (R (R Z7067 u16 16) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z999,(R (R Z4542 u29 29) u93 93),Z999,Z999⟩,⟨Z1781,(R (R (R Z5260 u29 29) u93 93) u102 102),Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z5828 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3710,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u8 Z263 8)⟩,⟨(R Z1143 u94 94),Z4948,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2021,(R Z5394 u102 102),Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R Z6312 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z501,Z4070,(R Z7448 u92 92),Z501⟩,⟨(R Z1306 u93 93),(R Z5057 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2221 43),Z5593,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2890 u128 128),Z6759,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z758,(R (R Z4271 u29 29) u93 93),(R (R Z7681 u64 64) u128 128),Z758⟩,⟨Z1429,(R (R Z5157 u78 78) u102 102),Z1429,Z1429⟩,⟨(R u109 Z2328 109),(R (R Z5712 u29 29) u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3102 u92 92),(R Z6930 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R Z7129 u92 92),(R u1 Z91 1)⟩,⟨Z1025,Z4588,Z1025,Z1025⟩,⟨Z1849,Z5282,Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z5956,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3764,(R Z7335 u16 16),(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),Z4981,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2052,Z5437,Z2052,Z2052⟩,⟨Z2787,Z6436,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),(R Z4140 u78 78),Z7507,(R u107 Z547 107)⟩,⟨(R u30 Z1324 30),(R (R Z5080 u78 78) u102 102),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2239 107),Z5611,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2968 u62 62),(R Z6819 u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4348,(R (R Z7726 u64 64) u128 128),(R (R Z829 u72 72) u78 78)⟩,⟨(R u23 Z1577 23),(R Z5186 u78 78),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5733 u29 29) u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R Z6958 u64 64) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3613,(R Z7186 u16 16),(R u8 Z160 8)⟩,⟨(R Z1091 u87 87),(R Z4904 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1878,(R (R Z5316 u29 29) u93 93),Z1878,Z1878⟩,⟨Z2660,Z6070,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z366 8),Z3828,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u8 Z366 8)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R (R Z5003 u29 29) u93 93),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u8 Z2069 8),(R (R Z5457 u29 29) u93 93),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2830,(R Z6556 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R Z591 u16 16),(R Z4176 u78 78),(R Z7568 u92 92),(R Z591 u16 16)⟩,⟨Z1365,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1365,Z1365⟩,⟨(R u107 Z2271 107),(R (R Z5653 u29 29) u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2996,Z6874,Z2996,Z2996⟩⟩,⟨⟨Z921,Z4458,(R (R Z7816 u64 64) u128 128),Z921⟩,⟨(R Z1621 u93 93),Z5210,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2491 49),Z5756,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R (R Z7026 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z986,(R (R (R Z4522 u29 29) u93 93) u102 102),Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5246,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5789 u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R (R Z7271 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1114,(R Z4929 u102 102),Z1114,Z1114⟩,⟨Z1959,(R (R Z5368 u29 29) u93 93),Z1959,Z1959⟩,⟨Z2680,(R Z6244 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z466,Z3881,(R (R Z7422 u64 64) u128 128),Z466⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5033 u102 102),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2178,Z5491,Z2178,Z2178⟩,⟨Z2869,Z6719,Z2869,Z2869⟩⟩,⟨⟨(R u30 Z688 30),Z4230,(R Z7647 u92 92),(R u30 Z688 30)⟩,⟨Z1417,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1417,Z1417⟩,⟨(R u109 Z2315 109),Z5693,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,Z6912,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R (R Z7081 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1003,(R (R Z4552 u29 29) u93 93),Z1003,Z1003⟩,⟨(R u43 Z1792 43),(R (R Z5264 u29 29) u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),Z5838,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3719,(R Z7312 u16 16),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1147 u94 94),Z4954,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2029,Z5405,Z2029,Z2029⟩,⟨Z2746,(R (R Z6348 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4079 u29 29) u93 93),Z7464,(R Z508 u78 78)⟩,⟨Z1311,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1311,Z1311⟩,⟨(R u43 Z2225 43),(R (R Z5598 u29 29) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),(R Z6772 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z774,Z4296,(R (R Z7686 u64 64) u128 128),Z774⟩,⟨Z1433,(R (R Z5165 u78 78) u102 102),Z1433,Z1433⟩,⟨(R u45 Z2333 45),(R (R Z5719 u29 29) u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3117 45),Z6935,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,Z7146,(R u65 Z118 65)⟩,⟨Z1034,(R Z4628 u102 102),Z1034,Z1034⟩,⟨Z1858,Z5292,Z1858,Z1858⟩,⟨Z2626,Z5984,Z2626,Z2626⟩⟩,⟨⟨(R Z348 u72 72),Z3773,(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z348 u72 72)⟩,⟨(R u23 Z1165 23),Z4986,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2057,Z5442,Z2057,Z2057⟩,⟨Z2795,(R Z6454 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4146 u29 29) u78 78) u93 93),Z7517,(R u107 Z556 107)⟩,⟨Z1341,(R Z5087 u78 78),Z1341,Z1341⟩,⟨(R u43 Z2243 43),Z5616,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2976,(R (R Z6838 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4422,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1581 23),Z5195,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2456 u64 64),(R (R Z5738 u29 29) u93 93),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3232 u64 64),Z6963,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z176,Z3617,Z7200,Z176⟩,⟨Z1096,(R Z4909 u78 78),Z1096,Z1096⟩,⟨Z1883,(R Z5344 u102 102),Z1883,Z1883⟩,⟨Z2664,(R (R Z6098 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3842,(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R (R Z5007 u29 29) u93 93),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2092,(R (R Z5461 u29 29) u93 93),Z2092,Z2092⟩,⟨(R Z2837 u87 87),Z6606,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z604,Z4193,(R Z7578 u92 92),Z604⟩,⟨Z1383,(R Z5123 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2275 107),(R (R Z5657 u29 29) u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3011 43),(R (R Z6883 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z926,(R (R Z4470 u29 29) u93 93),(R (R Z7831 u64 64) u128 128),Z926⟩,⟨Z1625,(R Z5214 u102 102),Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R Z5763 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3324,Z6988,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3436,(R (R Z7035 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z991,(R (R Z4532 u29 29) u93 93),Z991,Z991⟩,⟨Z1749,(R Z5250 u102 102),Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z5798,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R (R Z7291 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1125,Z4933,Z1125,Z1125⟩,⟨Z1966,Z5373,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z6272 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,Z3885,Z7430,Z477⟩,⟨Z1278,Z5044,Z1278,Z1278⟩,⟨Z2204,Z5496,Z2204,Z2204⟩,⟨Z2876,(R (R Z6730 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R Z747 u16 16),Z4240,(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z747 u16 16)⟩,⟨Z1421,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1421,Z1421⟩,⟨(R u109 Z2320 109),Z5698,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3076,(R Z6918 u16 16),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,Z7099,(R u65 Z66 65)⟩,⟨Z1007,Z4562,Z1007,Z1007⟩,⟨(R u107 Z1818 107),(R Z5269 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z5853,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3737,(R (R Z7322 u16 16) u92 92),Z300⟩,⟨(R u23 Z1152 23),Z4959,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2043,Z5412,Z2043,Z2043⟩,⟨(R u126 Z2762 126),Z6380,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u43 Z516 43),Z4105,(R (R Z7482 u64 64) u128 128),(R u43 Z516 43)⟩,⟨Z1316,(R Z5068 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2229 107),(R (R Z5602 u29 29) u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2930 113),Z6788,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z810,Z4320,(R Z7695 u92 92),Z810⟩,⟨(R u30 Z1530 30),(R (R Z5169 u78 78) u102 102),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2356 109),(R (R Z5724 u29 29) u93 93),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6942,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z7160,(R u65 Z128 65)⟩,⟨(R Z1039 u92 92),(R Z4648 u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1866,Z5298,Z1866,Z1866⟩,⟨Z2645,Z6016,Z2645,Z2645⟩⟩,⟨⟨(R Z352 u87 87),Z3810,(R (R Z7354 u16 16) u92 92),(R Z352 u87 87)⟩,⟨(R u23 Z1170 23),(R (R Z4991 u29 29) u93 93),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2061,Z5447,Z2061,Z2061⟩,⟨(R u23 Z2805 23),Z6472,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z565,(R Z4152 u78 78),(R Z7526 u92 92),Z565⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5093 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2247 43),Z5633,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z2984 126),Z6856,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4427 u29 29) u93 93),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,(R Z5200 u102 102),Z1591,Z1591⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5743 u29 29) u93 93),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3237,(R (R Z6970 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z187,Z3633,(R (R Z7226 u64 64) u128 128),Z187⟩,⟨Z1101,(R (R Z4913 u78 78) u102 102),Z1101,Z1101⟩,⟨Z1887,(R (R Z5352 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2668,Z6116,Z2668,Z2668⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3854,Z7398,(R (R u8 Z379 8) u16 16)⟩,⟨(R u8 Z1218 8),Z5012,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2100 u72 72),Z5476,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,Z6656,Z2841,Z2841⟩⟩,⟨⟨(R Z614 u92 92),Z4201,(R (R Z7587 u64 64) u128 128),(R Z614 u92 92)⟩,⟨Z1398,(R Z5128 u78 78),Z1398,Z1398⟩,⟨(R u45 Z2299 45),(R (R Z5662 u29 29) u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3031 107),Z6889,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z932,Z4476,(R (R Z7841 u64 64) u128 128),Z932⟩,⟨(R (R Z1650 u16 16) u64 64),Z5218,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z5768,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3335,(R Z6995 u92 92),Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38387 ok38387)
