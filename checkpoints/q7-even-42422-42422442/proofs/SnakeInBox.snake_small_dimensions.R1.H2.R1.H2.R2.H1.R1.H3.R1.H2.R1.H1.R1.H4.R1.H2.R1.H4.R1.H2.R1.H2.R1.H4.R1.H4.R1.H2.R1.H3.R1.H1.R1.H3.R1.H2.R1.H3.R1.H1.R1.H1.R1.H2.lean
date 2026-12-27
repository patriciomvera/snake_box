import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s28305 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885426211) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 8265006135112823734324) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 103365233541158) (lf 130306155323533) (lf 130306155323533)) (lf 1067481769849749676)) (node (node (lf 900812294115631238) (lf 105562780467216) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 64324987412517) (lf 15570985064) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 936853188714823742) (lf 1728707) (lf 1728707)) (lf 8523833403)) (node (node (lf 114908697059465) (lf 15033794656) (lf 114908697059465) (lf 114908697059465)) (node (lf 1135011022429913260) (lf 720657313769357326) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 2056403) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 864790088797028380) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5302198343) (lf 15839002732) (lf 5302198343) (lf 5302198343)) (lf 7047258181) (lf 3490133))) (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 8265060184905422045248) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967751) (lf 13959299128) (lf 131405666967751) (lf 131405666967751)) (lf 7449944145)) (node (node (lf 15944059559941) (lf 7084387473004291375120) (lf 15944059559941) (lf 15944059559941)) (node (lf 1098981675319574692) (lf 78074452492296) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002018649834406084) (lf 1153052360450097232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020088513050675347548)) (node (node (lf 12013723795) (lf 116560715481146) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117023) (lf 936836693356052500) (lf 140200686117023) (lf 140200686117023)) (lf 8389369885) (lf 3490077)) (node (node (lf 123156108132496) (lf 1008911876090232860) (lf 123156108132496) (lf 123156108132496)) (node (lf 99135754527527676485877828) (lf 134153036365940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9003074085041038983332) (lf 3342691))) (node (node (node (lf 11074117765) (lf 1144003926154002462) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 14966390792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523123217) (lf 17181425726) (lf 44535523123217) (lf 44535523123217)) (lf 68727329300565)) (node (node (lf 918828891648401546) (lf 15033171996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11585104751532957909018) (lf 130851011411976) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1728711) (lf 2089087)) (node (node (lf 954862087049461892) (lf 113263388508236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21475369016) (lf 127553281785876) (lf 21475369016) (lf 21475369016)) (lf 1843297) (lf 3178809)) (node (node (lf 99517413499013) (lf 1144030862041055260) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443769540) (lf 11006312484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241449) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 1135014321366990912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920812058490978322) (lf 134154579869812) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 114912858316945) (lf 855787295239290930) (lf 114912858316945) (lf 114912858316945)) (lf 8523800691)) (node (node (lf 10671480971) (lf 98967321215016) (lf 10671480971) (lf 10671480971)) (node (lf 9224218816401005428890) (lf 10738565132) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 761931) (lf 141304359002337)) (node (node (lf 12550660251) (lf 810734797835190300) (lf 12550660251) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 1153025968144105492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 106994141370981130044981282) (lf 3424585)) (node (node (lf 1892519) (lf 8265006123018195828766) (lf 1892519) (lf 1892519)) (node (lf 1679437) (lf 140748494667812) (lf 1679437) (lf 1679437)) (lf 15772246187) (lf 10603487262)))) (node (node (node (node (lf 1106053) (lf 13423370312) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 8265006138411358617658) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 17181261866) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523735147)) (node (node (lf 5033271307) (lf 116557896908816) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864341) (lf 1099000916571226162) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 1044942878306795588) (lf 64327403610133) (lf 64327403610133)) (lf 16980598971)) (node (node (lf 114909770817677) (lf 105565196386356) (lf 114909770817677) (lf 114909770817677)) (node (lf 69823350956091) (lf 114358739402766) (lf 69823350956091) (lf 69823350956091)) (lf 2056347) (lf 3244301)) (node (node (lf 88521357582479) (lf 954862082686615580) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893181639) (lf 103366039699506) (lf 13893181639) (lf 13893181639)) (lf 7852564549) (lf 3490139))) (node (node (node (lf 2483101701) (lf 116559171977244) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 8265096213702441074752) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297862) (lf 16375513144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 202317522370640)) (node (node (lf 9887797105876965343236) (lf 8265060158517142978576) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819259543) (lf 140748226887688) (lf 12819259543) (lf 12819259543)) (lf 9003002017000365523092) (lf 141304224768189)) (node (node (lf 29139004465171) (lf 109964048269376) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325087) (lf 140748226986004) (lf 12819325087) (lf 12819325087)) (lf 14832804045) (lf 3473695)) (node (node (lf 123158188531856) (lf 927851479636181020) (lf 123158188531856) (lf 123158188531856)) (node (lf 128106595147973) (lf 140750643003460) (lf 128106595147973) (lf 128106595147973)) (lf 15638257863) (lf 3375473))) (node (node (node (lf 13221798021) (lf 1135014319756378152) (lf 13221798021) (lf 13221798021)) (node (lf 12819193999) (lf 103364025901076) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395977) (lf 129756331606096) (lf 53331750395977) (lf 53331750395977)) (lf 16443662517)) (node (node (lf 43432789811215) (lf 11544018974) (lf 43432789811215) (lf 43432789811215)) (node (lf 105016045559987) (lf 1044909887320424456) (lf 105016045559987) (lf 105016045559987)) (lf 1630359) (lf 14093884494345342271550)) (node (node (lf 10671546515) (lf 139651667968076) (lf 10671546515) (lf 10671546515)) (node (lf 106115624304800) (lf 17181081620) (lf 106115624304800) (lf 106115624304800)) (lf 1585320401457348688) (lf 3522875)) (node (node (lf 8412526040113757855906) (lf 7084306415907579953182) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560262142083443769480) (lf 129753378816036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742795) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 1144026468625399884) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816485367955) (lf 1004400584444756004) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085556937) (lf 140750106279986) (lf 123709085556937) (lf 123709085556937)) (lf 16443580633)) (node (node (lf 13892837519) (lf 113260972589096) (lf 13892837519) (lf 13892837519)) (node (lf 139101174472891) (lf 12617613324) (lf 139101174472891) (lf 139101174472891)) (lf 614427) (lf 141304358772929)) (node (node (lf 15944730714125) (lf 1134993975837704220) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 1153051256911921172) (lf 125907840344261) (lf 125907840344261)) (lf 1876163) (lf 3375437)) (node (node (lf 22542605918217) (lf 9298167906335885885470) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 1071960076413943844) (lf 59928820162573) (lf 59928820162573)) (lf 8389501029) (lf 13087604776)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (node (lf 1342104577679573002) (lf 9298059835337991585850) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8707854109071898083468) (lf 11945836594) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718443)) (node (node (lf 10403029131) (lf 711647907975233552) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460787) (lf 116011631607876) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632852) (lf 140753059151976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315707)) (node (node (lf 936828446616682632) (lf 116560312827956) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953575611) (lf 1153035863346249742) (lf 12953575611) (lf 12953575611)) (lf 6510321741) (lf 3375377)) (node (node (lf 8191210140627843104910) (lf 864793387331960860) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 114359947362360) (lf 13893165191) (lf 13893165191)) (lf 15638241477) (lf 3440993))) (node (node (node (lf 4630618117) (lf 138551552344092) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 8265060189303468556360) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 13960183888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7986896947)) (node (node (lf 95117487743115) (lf 1409052) (lf 95117487743115) (lf 95117487743115)) (node (lf 12752142486) (lf 1153011673687425032) (lf 12752142486) (lf 12752142486)) (lf 729111) (lf 141304224522429)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (node (lf 2089151) (lf 846766899831537684) (lf 2089151) (lf 2089151)) (lf 794719) (lf 3309861)) (node (node (lf 1351843) (lf 927853678659469340) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 140753327358060) (lf 128106595147913) (lf 128106595147913)) (lf 15503777959) (lf 3506545))) (node (node (node (lf 10134560903) (lf 864793393975787578) (lf 10134560903) (lf 10134560903)) (node (lf 16040386703) (lf 116010423418930) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395921) (lf 130857453863016) (lf 53331750395921) (lf 53331750395921)) (lf 16980549861)) (node (node (lf 9731956875) (lf 109961766567966) (lf 9731956875) (lf 9731956875)) (node (lf 105015911276715) (lf 1044938476770623496) (lf 105015911276715) (lf 105015911276715)) (lf 5973385289) (lf 141304358887615)) (node (node (lf 1237127) (lf 139651802185806) (lf 1237127) (lf 1237127)) (node (lf 140750441922720) (lf 103364025581588) (lf 140750441922720) (lf 140750441922720)) (lf 123709622460577) (lf 3440961)) (node (node (lf 1368103) (lf 7600869293167915466782) (lf 1368103) (lf 1368103)) (node (lf 7181295691) (lf 801730897383931940) (lf 7181295691) (lf 7181295691)) (lf 16040960235) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 1135030264486920288) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308986035) (lf 140752454975524) (lf 16308986035) (lf 16308986035)) (node (lf 1008921229322191048) (lf 127555966140472) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17181868248)) (node (node (lf 44531361898509) (lf 139649252048936) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115557138605) (lf 130851279847436) (lf 106115557138605) (lf 106115557138605)) (lf 1810643) (lf 17248821441)) (node (node (lf 1279072873654468620) (lf 1008898681950502940) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377247941) (lf 936838893184614436) (lf 125908377247941) (lf 125908377247941)) (lf 1892547) (lf 3359055)) (node (node (lf 57727112241161) (lf 7379562412976084877352) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 1153035864822644772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127639725) (lf 1597612)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 7527172407557188288576) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 130853829984306) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718415)) (node (node (lf 13624500363) (lf 927820693310242832) (lf 13624500363) (lf 13624500363)) (node (lf 103915996881045) (lf 140753326932051) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 1153051260133146692) (lf 134705007206597) (lf 134705007206597)) (lf 14020088513050675347548)) (node (node (lf 3422724115) (lf 105565599039546) (lf 3422724115) (lf 3422724115)) (node (lf 12953575583) (lf 87970862792724) (lf 12953575583) (lf 12953575583)) (lf 8389369941) (lf 3375389)) (node (node (lf 123705863954577) (lf 900825483422728220) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729796874309) (lf 104466222415934) (lf 57729796874309) (lf 57729796874309)) (lf 15906676901) (lf 3539297))) (node (node (node (lf 10000343173) (lf 918841536971112478) (lf 10000343173) (lf 10000343173)) (node (lf 846771849111306380) (lf 9298167932724164952142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465229) (lf 2097340) (lf 5436465229) (lf 5436465229)) (lf 1126034063570387122)) (node (node (lf 112709673787525) (lf 13422362652) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737953542185) (lf 9127264264) (lf 35737953542185) (lf 35737953542185)) (lf 974871) (lf 9445872513900345000124)) (node (node (lf 98966046916740) (lf 116561655005256) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223028280) (lf 97866467393556) (lf 175926223028280) (lf 175926223028280)) (lf 1843423) (lf 3309867)) (node (node (lf 10773348921001831055364) (lf 954876376337989660) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119310502109321) (lf 846768000416923684) (lf 119310502109321) (lf 119310502109321)) (lf 7047028777) (lf 3375485))) (node (node (node (lf 11208351879) (lf 1135014320964337722) (lf 11208351879) (lf 11208351879)) (node (lf 130853293572238) (lf 116011631378500) (lf 130853293572238) (lf 130853293572238)) (node (lf 5436416017) (lf 17181818990) (lf 5436416017) (lf 5436416017)) (lf 16443547829)) (node (node (lf 113809185431687) (lf 123155906297886) (lf 113809185431687) (lf 113809185431687)) (node (lf 7010609527555859234970) (lf 78074720927756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1777877) (lf 9445881521099197104318)) (node (node (lf 3959660571) (lf 138553498501216) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 855787293226024980) (lf 1630403) (lf 1630403)) (lf 8302034753247350751392) (lf 3178821)) (node (node (lf 11342766215) (lf 7600896314765679738910) (lf 11342766215) (lf 11342766215)) (node (lf 13758980235) (lf 103365099323428) (lf 13758980235) (lf 13758980235)) (lf 16846282987) (lf 918841536031588368))) (node (node (node (lf 756683911430455428) (lf 92368640737296) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339638579237) (lf 1826872) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229187940496) (lf 140750642249784) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523849851)) (node (node (lf 1225023080250851336) (lf 13423181896) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 864795044787683500) (lf 7674701295563557027852) (lf 864795044787683500) (lf 864795044787683500)) (lf 1827019) (lf 3252619)) (node (node (lf 10551960965571011592206) (lf 113261241024540) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 1540256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925283) (lf 3539279)) (node (node (lf 57728185999369) (lf 9298167911833444024360) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 114360350015526) (lf 130305886871693) (lf 130305886871693)) (lf 130307497500845) (lf 12482723875))))) (node (node (node (node (node (lf 90119) (lf 12886237248) (lf 90119) (lf 90119)) (node (lf 92919873962120) (lf 8265060178308352278580) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306960629957) (lf 1044926379994841126) (lf 130306960629957) (lf 130306960629957)) (lf 1135037413930401964)) (node (node (lf 900812294115631236) (lf 109960827043856) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64324987412501) (lf 15571083368) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 1098982775300456510) (lf 1990867) (lf 1990867)) (lf 17114833147)) (node (node (lf 114909770817679) (lf 16912842876) (lf 114909770817679) (lf 114909770817679)) (node (lf 1135012671898681516) (lf 10738581518) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1728667) (lf 3514795)) (node (node (lf 88521357615255) (lf 900818886352863260) (lf 88521357615255) (lf 88521357615255)) (node (lf 6912811079) (lf 15973220462) (lf 6912811079) (lf 6912811079)) (lf 7047258149) (lf 3359067))) (node (node (node (lf 1597587) (lf 107214866432028) (lf 1597587) (lf 1597587)) (node (lf 15772115115) (lf 9298077853035035983936) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967695) (lf 15570108472) (lf 131405666967695) (lf 131405666967695)) (lf 7315726417)) (node (node (lf 42333143965709) (lf 7379562399781945344016) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675319574676) (lf 1153002877594271752) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8117540287063797563540) (lf 1153055658985029712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711436585663037532)) (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 1062937482922655764) (lf 1564859) (lf 1564859)) (lf 15101305045) (lf 3522845)) (node (node (lf 123158188531870) (lf 1135012667535654940) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135164195684672269221896) (lf 17181409440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1892455) (lf 3359079))) (node (node (node (lf 13221601413) (lf 1144021518340046878) (lf 13221601413) (lf 13221601413)) (node (lf 12819194023) (lf 116009215295500) (lf 12819194023) (lf 12819194023)) (node (lf 6510223439) (lf 127556503011396) (lf 6510223439) (lf 6510223439)) (lf 68727329169461)) (node (node (lf 918828891648401540) (lf 16912449564) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11585104751532957843482) (lf 17180983304) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1728663) (lf 14093884496544902529118)) (node (node (lf 116560313360516) (lf 116561923440716) (lf 116560313360516) (lf 116560313360516)) (node (lf 106115691421857) (lf 129752305074196) (lf 106115691421857) (lf 106115691421857)) (lf 12986944728738600517712) (lf 3359035)) (node (node (lf 125906229502117) (lf 1135030259721961500) (lf 125906229502117) (lf 125906229502117)) (node (lf 7969930299079227113608) (lf 12617809956) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108474212521) (lf 3506557))) (node (node (node (lf 1122313) (lf 1144021520621748288) (lf 1122313) (lf 1122313)) (node (lf 12550840499) (lf 17181696160) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573321) (lf 936852088532107314) (lf 123709085573321) (lf 123709085573321)) (lf 8523800679)) (node (node (lf 13892706443) (lf 102265856147496) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 87970325921804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1007709) (lf 141304359002305)) (node (node (lf 12550627475) (lf 837756396002066460) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 1153029266679037972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892581) (lf 3244363)) (node (node (lf 15503515783) (lf 9371810767442782191646) (lf 15503515783) (lf 15503515783)) (node (lf 44535388921869) (lf 855787294299766820) (lf 44535388921869) (lf 44535388921869)) (lf 9224444023324234301610) (lf 10940039198)))) (node (node (node (node (lf 1138821) (lf 13691805772) (lf 1138821) (lf 1138821)) (node (lf 127554691580040) (lf 9298023806540972556346) (lf 127554691580040) (lf 127554691580040)) (node (lf 8707800064226900869260) (lf 936852087995236394) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735143)) (node (node (lf 2885804043) (lf 123154966773776) (lf 2885804043) (lf 2885804043)) (node (lf 64324987297813) (lf 134155384815672) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1044949475376562256) (lf 64327135043605) (lf 64327135043605)) (lf 17114816755)) (node (node (lf 114909770817673) (lf 109963242962996) (lf 114909770817673) (lf 114909770817673)) (node (lf 69823350956063) (lf 140750105985038) (lf 69823350956063) (lf 69823350956063)) (lf 9224371956932425629850) (lf 3293453)) (node (node (lf 105014166282383) (lf 1008905279020367900) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503794375) (lf 140749435043890) (lf 15503794375) (lf 15503794375)) (lf 6778560549) (lf 3318163))) (node (node (node (lf 4630585349) (lf 116561319460892) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 9371900858127027437632) (lf 130303739125925) (lf 130303739125925)) (node (lf 8191291231262545068174) (lf 2097208) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 202317522337872)) (node (node (lf 9887797112474236461066) (lf 8265069165716397735952) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12013854871) (lf 90169080578056) (lf 12013854871) (lf 12013854871)) (lf 729171) (lf 141304224719085)) (node (node (lf 46731190509587) (lf 112163071557696) (lf 46731190509587) (lf 46731190509587)) (node (lf 17114325179) (lf 90169885884436) (lf 17114325179) (lf 17114325179)) (lf 16980353237) (lf 3490079)) (node (node (lf 303139) (lf 954873077803057180) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 1071971071261786192) (lf 110514274869385) (lf 110514274869385)) (lf 15638257831) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 112163273670732) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040583339) (lf 140751649538068) (lf 16040583339) (lf 16040583339)) (node (lf 5436448841) (lf 130855843250256) (lf 5436448841) (lf 5436448841)) (lf 139104664576213)) (node (node (lf 43432789794823) (lf 98966650126366) (lf 43432789794823) (lf 43432789794823)) (node (lf 103916399648939) (lf 140746615619592) (lf 103916399648939) (lf 103916399648939)) (lf 999917878626533526) (lf 115457101795695841518534718)) (node (node (lf 1237139) (lf 116562057658446) (lf 1237139) (lf 1237139)) (node (lf 140750441922748) (lf 801722101290909716) (lf 140750441922748) (lf 140750441922748)) (lf 1585320401457315920) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 6862999530218191224862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443753096) (lf 130852890460196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742763) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 1008922877850550356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 133603213615283) (lf 122606552809508) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912724066449) (lf 1153055656971763762) (lf 114912724066449) (lf 114912724066449)) (lf 17248887001)) (node (node (lf 7600770206283894702214) (lf 116559507521576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103916399665325) (lf 107761535320076) (lf 103916399665325) (lf 103916399665325)) (lf 1007643) (lf 17249050849)) (node (node (lf 1279038238836817932) (lf 1144001175226662940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 1153055654958497812) (lf 112713432342661) (lf 112713432342661)) (lf 1876131) (lf 3391821)) (node (node (lf 57727112241189) (lf 9372080983420424912926) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 1098981674178215972) (lf 59928551661581) (lf 59928551661581)) (lf 8389501005) (lf 1409059)))) (node (node (node (node (lf 1138823) (lf 15033720928) (lf 1138823) (lf 1138823)) (node (lf 1342130966965346338) (lf 8265096210403906191418) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1695823) (lf 12617924658) (lf 1695823) (lf 1695823)) (lf 16040943823)) (node (node (lf 11476770955) (lf 94567663894544) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 116012436914256) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 140753327587436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16846250171)) (node (node (lf 936836693155233932) (lf 123157382692916) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 106115691405471) (lf 738678309751390228) (lf 106115691405471) (lf 106115691405471)) (lf 8389402717) (lf 3440913)) (node (node (lf 8191210140627843072142) (lf 1008908577555300380) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503777927) (lf 129753110380600) (lf 15503777927) (lf 15503777927)) (lf 15638241445) (lf 3473761))) (node (node (node (lf 4630683653) (lf 837759151492251678) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 8265069196502723313736) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 15570796648) (lf 1712209) (lf 1712209)) (lf 16846332147)) (node (node (lf 112709673787531) (lf 12080021532) (lf 112709673787531) (lf 112709673787531)) (node (lf 11946737814) (lf 91268592222216) (lf 11946737814) (lf 11946737814)) (lf 778263) (lf 139104664527037)) (node (node (lf 10182981059645083369476) (lf 138551351017536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114325151) (lf 7674584206371291693076) (lf 17114325151) (lf 17114325151)) (lf 778319) (lf 3326245)) (node (node (lf 1368227) (lf 954875276826345500) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 140753461575790) (lf 128107132035269) (lf 128107132035269)) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 11208302727) (lf 878307492936286266) (lf 11208302727) (lf 11208302727)) (node (lf 16040583311) (lf 14161281080) (lf 16040583311) (lf 16040583311)) (node (lf 5436448785) (lf 17181769832) (lf 5436448785) (lf 5436448785)) (lf 16980549845)) (node (node (lf 113809185431691) (lf 112160789856286) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015911276699) (lf 140750105935880) (lf 105015911276699) (lf 105015911276699)) (lf 6510288969) (lf 140204578824383)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 936830091722686484) (lf 565315) (lf 565315)) (lf 141302345441441) (lf 3506497)) (node (node (lf 1384615) (lf 8264952079822667284510) (lf 1384615) (lf 1384615)) (node (lf 99740291179273090748661770) (lf 846774597486788644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846266603) (lf 10939924496))) (node (node (node (lf 92918464454789) (lf 1144052856904466556) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308920467) (lf 14966636582) (lf 16308920467) (lf 16308920467)) (node (lf 941365585509941392) (lf 130854501072952) (lf 941365585509941392) (lf 941365585509941392)) (lf 16376463576)) (node (node (lf 44531361898505) (lf 12081004596) (lf 44531361898505) (lf 44531361898505)) (node (lf 139101174472885) (lf 17181016076) (lf 139101174472885) (lf 139101174472885)) (lf 1810635) (lf 1157564759124213952)) (node (node (lf 10478164980977407000588) (lf 1134999473395925020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 140748495519780) (lf 117111747289221) (lf 117111747289221)) (lf 1892515) (lf 3408207)) (node (node (lf 31338833158153) (lf 7822284270745919422504) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 1153055656032239652) (lf 114912724082885) (lf 114912724082885)) (lf 130307900154029) (lf 12080021539)))) (node (node (node (node (lf 1204363) (lf 17046683683) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 7600959383852160712768) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929432590) (lf 134152364916786) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144045712696983758)) (node (node (lf 7453250302387237781643) (lf 1008885487810871312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460773) (lf 140753864646772) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330671253) (lf 1153052359644790852) (lf 121510330671253) (lf 121510330671253)) (lf 1711436586065756268)) (node (node (lf 10134659219) (lf 109963645616186) (lf 10134659219) (lf 10134659219)) (node (lf 17114341567) (lf 103364831641620) (lf 17114341567) (lf 17114341567)) (lf 6241820701) (lf 3391773)) (node (node (lf 123708011454623) (lf 918839882200645660) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 107764757299268) (lf 44535120437257) (lf 44535120437257)) (lf 16443547845) (lf 3162467))) (node (node (node (lf 11074084997) (lf 954870333990141982) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674276) (lf 9371954912317672259668) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523155985) (lf 127556100358206) (lf 44535523155985) (lf 44535523155985)) (lf 2007157)) (node (node (lf 112711552868493) (lf 13690830876) (lf 112711552868493) (lf 112711552868493)) (node (lf 171528109367348) (lf 12617580552) (lf 171528109367348) (lf 171528109367348)) (lf 1777875) (lf 9445872513899808129212)) (node (node (lf 116558232961156) (lf 123158724870216) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028280) (lf 9932570644) (lf 175926223028280) (lf 175926223028280)) (lf 1827023) (lf 3326251)) (node (node (lf 99517413531813) (lf 1008919572671741980) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 8560036937906308562980) (lf 128106595131529) (lf 128106595131529)) (lf 15638257865) (lf 3391869))) (node (node (node (lf 13355835527) (lf 918841539252813888) (lf 13355835527) (lf 13355835527)) (node (lf 130854635782286) (lf 116012436684880) (lf 130854635782286) (lf 130854635782286)) (node (lf 6510223377) (lf 103366038847538) (lf 6510223377) (lf 6510223377)) (lf 16443416757)) (node (node (lf 10671497359) (lf 138549069316126) (lf 10671497359) (lf 10671497359)) (node (lf 9224227824150620029098) (lf 1152999579327774732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15101272265) (lf 1153061708313116862)) (node (node (lf 3959676955) (lf 139653010145376) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 936852086518841364) (lf 1663171) (lf 1663171)) (lf 9445746397716005191840) (lf 3227973)) (node (node (lf 15503532199) (lf 9297996769550045495326) (lf 15503532199) (lf 15503532199)) (node (lf 15772278987) (lf 936838887815708708) (lf 15772278987) (lf 15772278987)) (lf 16040943819) (lf 286748))) (node (node (node (lf 900799099506311300) (lf 11543904272) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 1728700) (lf 31339638579221) (lf 31339638579221)) (node (lf 696403) (lf 1098992666072973368) (lf 696403) (lf 696403)) (lf 8389615731)) (node (node (lf 79724190736521) (lf 13691617356) (lf 79724190736521) (lf 79724190736521)) (node (lf 9298023808194401697964) (lf 1153051256375050252) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 2056415) (lf 3293443)) (node (node (lf 10551960982613777399830) (lf 138550008840220) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 12751994942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1990851) (lf 3375445)) (node (node (lf 92919941079177) (lf 954862088592457780) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 127554489745446) (lf 130306155323589) (lf 130306155323589)) (lf 139104127393965) (lf 12483584058))))) (node (node (node (node (node (lf 155655) (lf 12885450816) (lf 155655) (lf 155655)) (node (lf 127554691580068) (lf 9371900851529957670964) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886822541) (lf 12617859114) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413527748780)) (node (node (lf 1006739467) (lf 112159850332176) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 2097363) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 140750240579646) (lf 1728659) (lf 1728659)) (lf 16980599027)) (node (node (lf 88520417976457) (lf 17047060606) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564735) (lf 936836692953399310) (lf 1564735) (lf 1564735)) (lf 2056395) (lf 3293449)) (node (node (lf 88521357615247) (lf 918833285130780700) (lf 88521357615247) (lf 88521357615247)) (node (lf 4899528711) (lf 16375873652) (lf 4899528711) (lf 4899528711)) (lf 7852630117) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 109964249595932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 8265069192104676802624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717199) (lf 15838576696) (lf 131405532717199) (lf 131405532717199)) (lf 1657385143260479568)) (node (node (lf 9887580933094851559428) (lf 8265006115321614434320) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1098977826827436180) (lf 10738532360) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 9003002018649834406036) (lf 141304224768245)) (node (node (lf 7748434236364146507923) (lf 138550948364346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325087) (lf 1071944682177413140) (lf 12819325087) (lf 12819325087)) (lf 15101305037) (lf 3359007)) (node (node (lf 1008911880453079184) (lf 1144019866924613660) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135754527527676485877768) (lf 1098982773421408318) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 108203214782563847118569510) (lf 3457383))) (node (node (node (lf 11074183301) (lf 1008898686447255592) (lf 11074183301) (lf 11074183301)) (node (lf 11476983951) (lf 116009215361044) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412305) (lf 17181474884) (lf 53331750412305) (lf 53331750412305)) (lf 16980549875)) (node (node (lf 1171471) (lf 17046683676) (lf 1171471) (lf 1171471)) (node (lf 11585104749883086422042) (lf 103363220275208) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1827015) (lf 14093884496544902398014)) (node (node (lf 1237015) (lf 123158993305676) (lf 1237015) (lf 1237015)) (node (lf 141300197744801) (lf 130851816718356) (lf 141300197744801) (lf 141300197744801)) (lf 12986944728738600517712) (lf 3391803)) (node (node (lf 125905692565637) (lf 1144037459110920220) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560226109437932765320) (lf 114360215797796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15638012073) (lf 3539325))) (node (node (node (lf 22541129293831) (lf 1135017070347386952) (lf 22541129293831) (lf 22541129293831)) (node (lf 12148170899) (lf 14161313828) (lf 12148170899) (lf 12148170899)) (node (lf 114912858284177) (lf 1071960077353467954) (lf 114912858284177) (lf 114912858284177)) (lf 17248985321)) (node (node (lf 10671480967) (lf 105564391079976) (lf 10671480967) (lf 10671480967)) (node (lf 106115557187765) (lf 1062937482385784844) (lf 106115557187765) (lf 106115557187765)) (lf 761883) (lf 17249067233)) (node (node (lf 12550627467) (lf 864777994168942620) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 9002947938064399990804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925349) (lf 3293515)) (node (node (lf 1384489) (lf 8265096195010743402526) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 936852087592583204) (lf 42336231399437) (lf 42336231399437)) (lf 1941613) (lf 10603749406)))) (node (node (node (node (lf 1204357) (lf 13826023502) (lf 1204357) (lf 1204357)) (node (lf 127554691563656) (lf 9371810782835944980538) (lf 127554691563656) (lf 127554691563656)) (node (lf 8707854109071898132620) (lf 140750106214442) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449927759)) (node (node (lf 5033287691) (lf 138548129792016) (lf 5033287691) (lf 5033287691)) (node (lf 103915996995749) (lf 17181597752) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632900) (lf 1098992670905106512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816747)) (node (node (lf 720655664502898824) (lf 112162266251316) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 69823216705567) (lf 8707800029585975410702) (lf 69823216705567) (lf 69823216705567)) (lf 1810525) (lf 3326221)) (node (node (lf 8191075032088930599054) (lf 1135006070465789980) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 12617777208) (lf 13490512007) (lf 13490512007)) (lf 15906709733) (lf 3375457))) (node (node (node (lf 1409392645) (lf 123156241842204) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884139) (lf 9372081002112122585152) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297806) (lf 12752224318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 202317388120144)) (node (node (lf 9887797112474035109892) (lf 10603446300) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819161239) (lf 846766899026231304) (lf 12819161239) (lf 12819161239)) (lf 729159) (lf 141304224719037)) (node (node (lf 29139004465157) (lf 113262583201856) (lf 29139004465157) (lf 29139004465157)) (node (lf 140200551866527) (lf 6567779561946705330196) (lf 140200551866527) (lf 140200551866527)) (lf 16980353229) (lf 3522847)) (node (node (lf 352291) (lf 1008916274136809500) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 1098992669026058320) (lf 128107132035271) (lf 128107132035271)) (lf 16040911047) (lf 3457393))) (node (node (node (lf 1006706695) (lf 138551552737404) (lf 1006706695) (lf 1006706695)) (node (lf 16040419471) (lf 140752454844436) (lf 16040419471) (lf 16040419471)) (node (lf 44535388905489) (lf 17181573200) (lf 44535388905489) (lf 44535388905489)) (lf 139104664576181)) (node (node (lf 9961593089371192508422) (lf 102265185058846) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916399648923) (lf 882808890184990728) (lf 103916399648923) (lf 103916399648923)) (lf 1777753) (lf 141304358985967)) (node (node (lf 10671546503) (lf 123159127523406) (lf 10671546503) (lf 10671546503)) (node (lf 1153027620231151776) (lf 9002812830075578630164) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 141302345474209) (lf 3375425)) (node (node (lf 8412526037914533249156) (lf 7084360459103108497438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 134151425392676) (lf 1663051) (lf 1663051)) (lf 7449960491) (lf 3473791))) (node (node (node (lf 92918464454791) (lf 1144030866671910996) (lf 92918464454791) (lf 92918464454791)) (node (lf 133602810945683) (lf 1099000915631702052) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085556881) (lf 104466221613112) (lf 123709085556881) (lf 123709085556881)) (lf 140753864818904)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (node (lf 139100906021045) (lf 114358605185036) (lf 139100906021045) (lf 139100906021045)) (lf 104576584825608356753915930) (lf 17249050817)) (node (node (lf 10478164980977407000588) (lf 810740295393411100) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 11007164452) (lf 125908377215173) (lf 125908377215173)) (lf 1925351) (lf 3457357)) (node (node (lf 31338833174537) (lf 8264979106917989695528) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947140) (lf 1153029267752779812) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429788191944845590604) (lf 1409187)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (node (lf 1342130965958639626) (lf 9298113878533520130106) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929465414) (lf 127555295051826) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718439)) (node (node (lf 11476787339) (lf 810727101253779472) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 134154580099188) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 140753461805166) (lf 134704738771141) (lf 134704738771141)) (lf 9372081034555501134010)) (node (node (lf 936836693155233928) (lf 138550545711156) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 140200686117051) (lf 765699907515662356) (lf 140200686117051) (lf 140200686117051)) (lf 6510321693) (lf 3522833)) (node (node (lf 8191210140077751713934) (lf 1135009369000722460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 134151156957240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443613413) (lf 3490145))) (node (node (node (lf 4630814725) (lf 878304192522305566) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 8265069198701746569292) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 15839232108) (lf 44535523156041) (lf 44535523156041)) (lf 16443662515)) (node (node (lf 112711552835723) (lf 12482723868) (lf 112711552835723) (lf 112711552835723)) (node (lf 12752044182) (lf 846767998537875464) (lf 12752044182) (lf 12752044182)) (lf 974919) (lf 9445872513900345131228)) (node (node (lf 117110136283283) (lf 139650862661696) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325151) (lf 9002749779680795328532) (lf 17114325151) (lf 17114325151)) (lf 1040479) (lf 3162411)) (node (node (lf 1400995) (lf 1008918473160097820) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 140753864228980) (lf 114912455598217) (lf 114912455598217)) (lf 1908841) (lf 3449251))) (node (node (node (lf 13355786375) (lf 918841538850160698) (lf 13355786375) (lf 13355786375)) (node (lf 104465014505614) (lf 14161510560) (lf 104465014505614) (lf 104465014505614)) (node (lf 6510223433) (lf 130857722298476) (lf 6510223433) (lf 6510223433)) (lf 16980549813)) (node (node (lf 87420906365063) (lf 113260301500446) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816351084699) (lf 1153025967338799112) (lf 102816351084699) (lf 102816351084699)) (lf 15101272277) (lf 1153061709118554334)) (node (node (lf 2080612379) (lf 138552693194836) (lf 2080612379) (lf 2080612379)) (node (lf 614467) (lf 1098959680723943444) (lf 614467) (lf 614467)) (lf 141302345375905) (lf 3522881)) (node (node (lf 11342766215) (lf 9371756724247253647390) (lf 11342766215) (lf 11342766215)) (node (lf 13893214411) (lf 9002812838871671652388) (lf 13893214411) (lf 13893214411)) (lf 15906726091) (lf 13087408144))) (node (node (node (lf 110510650499205) (lf 9663905808) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929061900174174208146) (lf 14161362986) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1008921229322190992) (lf 134153036005432) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17181769944)) (node (node (lf 44531361882121) (lf 12483657786) (lf 44531361882121) (lf 44531361882121)) (node (lf 139101174472877) (lf 936852085981970444) (lf 139101174472877) (lf 139101174472877)) (lf 2056413) (lf 3162371)) (node (node (lf 1279072873654419468) (lf 98967589650460) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412670172896167502018) (lf 93469226237994) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1990891) (lf 3457359)) (node (node (lf 57728185999397) (lf 8265006128515753967656) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082829) (lf 11140530214) (lf 114912724082829) (lf 114912724082829)) (lf 139104127590605) (lf 12080144436)))) (node (node (node (node (lf 1335435) (lf 17046986878) (lf 1335435) (lf 1335435)) (node (lf 102815948431499) (lf 8265042170506912530496) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644899552838074382) (lf 1540152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7449976937)) (node (node (lf 1155085) (lf 7379409277394614468624) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 140753864745076) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 1153055658179723332) (lf 134705007206549) (lf 134705007206549)) (lf 1711436586065756252)) (node (node (lf 10403094675) (lf 112162668904506) (lf 10403094675) (lf 10403094675)) (node (lf 12953575583) (lf 855771900063236116) (lf 12953575583) (lf 12953575583)) (lf 8389369933) (lf 3440925)) (node (node (lf 123708011454609) (lf 927847081589604380) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259970569) (lf 114361827065936) (lf 57729259970569) (lf 57729259970569)) (lf 16443547813) (lf 3228003))) (node (node (node (lf 13221568645) (lf 1134996726899245086) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 9372081013107238862932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 129755123646526) (lf 53331750412361) (lf 53331750412361)) (lf 68727329415253)) (node (node (lf 112711552835717) (lf 13825064988) (lf 112711552835717) (lf 112711552835717)) (node (lf 1531963) (lf 114358336749576) (lf 1531963) (lf 1531963)) (lf 1777863) (lf 9335178535360133824700)) (node (node (lf 116560313360530) (lf 138551887888456) (lf 116560313360530) (lf 116560313360530)) (node (lf 21475369022) (lf 12617678868) (lf 21475369022) (lf 21475369022)) (lf 2089183) (lf 3227955)) (node (node (lf 95119098552453) (lf 1135020364117164060) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668971721) (lf 1153014974101405732) (lf 128107668971721) (lf 128107668971721)) (lf 15638257833) (lf 3416479))) (node (node (node (lf 11208417415) (lf 927847087293972544) (lf 11208417415) (lf 11208417415)) (node (lf 130854635749518) (lf 122609506451536) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858317001) (lf 1098976173398360114) (lf 114912858317001) (lf 114912858317001)) (lf 139104664330421)) (node (node (lf 113810124972175) (lf 139648580960286) (lf 113810124972175) (lf 113810124972175)) (node (lf 9224227824150620029082) (lf 720657313635139596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1843417) (lf 1148555359906676926)) (node (node (lf 10671579283) (lf 139654889193596) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 1098981673104474132) (lf 1613893) (lf 1613893)) (lf 9445746397716005126304) (lf 3342661)) (node (node (lf 127004935774343) (lf 9371783745845017919518) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893197963) (lf 1044925280483213348) (lf 13893197963) (lf 13893197963)) (lf 16040943787) (lf 1335324))) (node (node (node (lf 7379454313395251101828) (lf 98965710602256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325255864371) (lf 14161576004) (lf 64325255864371) (lf 64325255864371)) (node (lf 680003) (lf 140751447654456) (lf 680003) (lf 680003)) (lf 8389615723)) (node (node (lf 88520417992845) (lf 13825835086) (lf 88520417992845) (lf 88520417992845)) (node (lf 1135012671898730676) (lf 1153052355886694412) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1826971) (lf 3318163)) (node (node (lf 10551960982613777399822) (lf 139649520484380) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 13959954512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1990819) (lf 3391829)) (node (node (lf 128104447402149) (lf 1144030865128407124) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 129753513033766) (lf 114912724033677) (lf 114912724033677)) (lf 1135037413930598604) (lf 12482797626))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087801408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 9372080995515052818484) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132676) (lf 114360618450986) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1957999)) (node (node (lf 2885787659) (lf 113259361976336) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864357) (lf 122607492333618) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 936856487249707076) (lf 1744981) (lf 1744981)) (lf 16980599019)) (node (node (lf 114908697043081) (lf 102266661453876) (lf 114908697043081) (lf 114908697043081)) (node (lf 35738356244511) (lf 12617629710) (lf 35738356244511) (lf 35738356244511)) (lf 1663131) (lf 3178765)) (node (node (lf 105014166282395) (lf 927840484519739420) (lf 105014166282395) (lf 105014166282395)) (node (lf 6912794631) (lf 2097312) (lf 6912794631) (lf 6912794631)) (lf 7315693637) (lf 3473755))) (node (node (node (lf 1089541) (lf 113260637044764) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 9298086860234290741312) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532684431) (lf 15972810808) (lf 131405532684431) (lf 131405532684431)) (lf 202317522370664)) (node (node (lf 81000833945388945089052676) (lf 7600977371862391160848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1098981675319459988) (lf 103364831543304) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 9002984002601856041108) (lf 141304224768237)) (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 1098966279941685268) (lf 17114325179) (lf 17114325179)) (lf 16980386013) (lf 3408159)) (node (node (lf 1008911880453079184) (lf 918844280247222300) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455614661) (lf 140750240350270) (lf 114912455614661) (lf 114912455614661)) (lf 16040927463) (lf 3342701))) (node (node (node (lf 13221666949) (lf 1008913530189774888) (lf 13221666949) (lf 13221666949)) (node (lf 16040419495) (lf 116011094409236) (lf 16040419495) (lf 16040419495)) (node (lf 5436465169) (lf 127557308317776) (lf 5436465169) (lf 5436465169)) (lf 16443662549)) (node (node (lf 43431850270727) (lf 92369580261406) (lf 43431850270727) (lf 43431850270727)) (node (lf 94905178124557991190806554) (lf 936823494652919816) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1826967) (lf 14093884496544365527102)) (node (node (lf 2080563207) (lf 138552156323916) (lf 2080563207) (lf 2080563207)) (node (lf 141300197728417) (lf 134150351650836) (lf 141300197728417) (lf 141300197728417)) (lf 1585320401457348696) (lf 3506491)) (node (node (lf 6641602578041397330052) (lf 1144052852273938460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262138234951729288) (lf 127554355527716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1049465172316979368) (lf 3359103))) (node (node (node (lf 40133315338247) (lf 1135019269370642508) (lf 40133315338247) (lf 40133315338247)) (node (lf 16308936883) (lf 14966620196) (lf 16308936883) (lf 16308936883)) (node (lf 123709085573265) (lf 1098981675117740082) (lf 123709085573265) (lf 123709085573265)) (lf 17248985305)) (node (node (lf 13892706439) (lf 112161460944936) (lf 13892706439) (lf 13892706439)) (node (lf 106115557187757) (lf 1153011673955860492) (lf 106115557187757) (lf 106115557187757)) (lf 1007691) (lf 17249067201)) (node (node (lf 837756402512576650) (lf 1008893184392282140) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747322053) (lf 1153035863748902932) (lf 117111747322053) (lf 117111747322053)) (lf 1990885) (lf 3342667)) (node (node (lf 31338833174565) (lf 9298113863140357341214) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 1044938478649671716) (lf 44535388872717) (lf 44535388872717)) (lf 8389501035) (lf 13087522846)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7600959380553625829434) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1153055656434892842) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523735119)) (node (node (lf 9597722763) (lf 139647641436176) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995733) (lf 17181696056) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762089264516544363790356) (lf 140751448539216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816699)) (node (node (lf 7674566190327676371080) (lf 113261777895476) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953575611) (lf 8781587005880947834894) (lf 12953575611) (lf 12953575611)) (lf 6510321749) (lf 3293455)) (node (node (lf 8191210140627843104918) (lf 1144013269854748700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 107762877497400) (lf 15503843527) (lf 15503843527)) (lf 16443580645) (lf 3408225))) (node (node (node (lf 2483134469) (lf 123158389325852) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 7600977402648716738632) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125265038) (lf 13154877508) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852679219)) (node (node (lf 9887797112474236461060) (lf 11274616860) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12752142502) (lf 8560027915313891016712) (lf 12752142502) (lf 12752142502)) (lf 974937) (lf 141304224653501)) (node (node (lf 46731190509573) (lf 116561118134336) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564831) (lf 738671706507608084) (lf 1564831) (lf 1564831)) (lf 1135030266232471756) (lf 3227941)) (node (node (lf 417827) (lf 1135017065582231580) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 140753058922600) (lf 114912455614601) (lf 114912455614601)) (lf 16040911015) (lf 3482023))) (node (node (node (lf 9597689991) (lf 1135014320561684532) (lf 9597689991) (lf 9597689991)) (node (lf 16040583335) (lf 1728672) (lf 16040583335) (lf 16040583335)) (node (lf 6510223437) (lf 129757942218856) (lf 6510223437) (lf 6510223437)) (lf 134706483601589)) (node (node (lf 87420906365067) (lf 105563719991326) (lf 87420906365067) (lf 87420906365067)) (node (lf 138001394393267) (lf 936852085713534984) (lf 138001394393267) (lf 138001394393267)) (lf 6510288981) (lf 141304358985919)) (node (node (lf 1302679) (lf 138552290541646) (lf 1302679) (lf 1302679)) (node (lf 1153027620231151776) (lf 1153019371074240532) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 141302345441489) (lf 3408193)) (node (node (lf 8412526040113556504708) (lf 7527082316872943042590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 17181212708) (lf 5302231115) (lf 5302231115)) (lf 7181262891) (lf 3506559))) (node (node (node (lf 110510650499207) (lf 1135030262339436640) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550824083) (lf 140751649669156) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 114361826410552) (lf 123709085524113) (lf 123709085524113)) (lf 17181868264)) (node (node (lf 9346855575561) (lf 138549740404776) (lf 9346855575561) (lf 9346855575561)) (node (lf 139100906021037) (lf 129751768203276) (lf 139100906021037) (lf 139100906021037)) (lf 1827037) (lf 141304224555201)) (node (node (lf 1279072873654468628) (lf 918826688060915740) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111478853765) (lf 103365100175396) (lf 117111478853765) (lf 117111478853765)) (lf 1990887) (lf 3490125)) (node (node (lf 57728185999399) (lf 9371783751342576058408) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344237589254090412032012) (lf 9002947946860493013028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127639757) (lf 1409091)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 9371900854828492554298) (lf 12550774955) (lf 12550774955)) (node (lf 100948774286038799349235726) (lf 129754318340146) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040911055)) (node (node (lf 13624270987) (lf 864770297587531792) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 140751649882174) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 1153029269497610302) (lf 119311307415701) (lf 119311307415701)) (lf 2072701)) (node (node (lf 936836693155217544) (lf 139650057355316) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1581247) (lf 10738630676) (lf 1581247) (lf 1581247)) (lf 6241820749) (lf 3293461)) (node (node (lf 106113677910161) (lf 1144016568389681180) (lf 106113677910161) (lf 106113677910161)) (node (lf 1646665) (lf 17181179960) (lf 1646665) (lf 1646665)) (lf 15906676933) (lf 3514795))) (node (node (node (lf 9463472261) (lf 900827138461597726) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 9298167931624653324364) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412365) (lf 15973449838) (lf 53331750412365) (lf 53331750412365)) (lf 16846315699)) (node (node (lf 95117487743109) (lf 12885426204) (lf 95117487743109) (lf 95117487743109)) (node (lf 104465551376534) (lf 8560036922513145774088) (lf 104465551376534) (lf 104465551376534)) (lf 581655) (lf 9445872513900345131196)) (node (node (lf 117110136283269) (lf 113263120072776) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581121) (lf 1153011674492731412) (lf 1581121) (lf 1581121)) (lf 778271) (lf 3244331)) (node (node (lf 1466531) (lf 1135019264605519900) (lf 1466531) (lf 1466531)) (node (lf 128107668906181) (lf 91270471270436) (lf 128107668906181) (lf 128107668906181)) (lf 7047274537) (lf 3187075))) (node (node (node (lf 10134610055) (lf 954870335869190202) (lf 10134610055) (lf 10134610055)) (node (lf 130854635782310) (lf 14966816928) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750363153) (lf 17181802604) (lf 53331750363153) (lf 53331750363153)) (lf 16443547861)) (node (node (lf 9731956871) (lf 116558836432926) (lf 9731956871) (lf 9731956871)) (node (lf 138001260109995) (lf 1153055654153191432) (lf 138001260109995) (lf 138001260109995)) (lf 14564368585) (lf 1153061709118423230)) (node (node (lf 1946378259) (lf 139652204838996) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 140747420925972) (lf 1614019) (lf 1614019)) (lf 9445746397716005191888) (lf 3547567)) (node (node (lf 15503532199) (lf 7084387480700872769566) (lf 15503532199) (lf 15503532199)) (node (lf 15772262603) (lf 1153019372147982372) (lf 15772262603) (lf 15772262603)) (lf 15906726059) (lf 878307490117713936))) (node (node (node (lf 110512261177481) (lf 86871082516496) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 1728568) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 17181409336) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2056315)) (node (node (lf 1225023080250851340) (lf 12886310976) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 139100905971885) (lf 140750105968652) (lf 139100905971885) (lf 139100905971885)) (lf 1810587) (lf 3227907)) (node (node (lf 1302559) (lf 112161729380380) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 1310776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925315) (lf 3490127)) (node (node (lf 57727112224777) (lf 8265060171711282511912) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 12617826342) (lf 130305886871749) (lf 130305886871749)) (lf 139104127590573) (lf 13087703092)))) (node (node (node (node (lf 1597579) (lf 17046683715) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 7600977398250670227520) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967755) (lf 13153894456) (lf 131405666967755) (lf 131405666967755)) (lf 7449976913)) (node (node (lf 15944059559947) (lf 8264898028930557345808) (lf 15944059559947) (lf 15944059559947)) (node (lf 846776247694688404) (lf 76974940848136) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134704470204565) (lf 1153051260938453072) (lf 134704470204565) (lf 134704470204565)) (lf 1711436586065690716)) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (node (lf 17114341567) (lf 882793497827508244) (lf 17114341567) (lf 17114341567)) (lf 6241755165) (lf 3473693)) (node (node (lf 105563922088080) (lf 954868679756480540) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729796874249) (lf 127555966599272) (lf 57729796874249) (lf 57729796874249)) (lf 15369543845) (lf 3309923))) (node (node (node (lf 10000375941) (lf 1135014319085289502) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674252) (lf 116009215262728) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465225) (lf 130854635290686) (lf 5436465225) (lf 5436465225)) (lf 68727329415221)) (node (node (lf 918813498284261508) (lf 14227767324) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638576115755) (lf 127552476479496) (lf 34638576115755) (lf 34638576115755)) (lf 1777815) (lf 9445872510601273245884)) (node (node (lf 954862087049461892) (lf 139651399532616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 175926223028280) (lf 114359142055956) (lf 175926223028280) (lf 175926223028280)) (lf 1826975) (lf 3309875)) (node (node (lf 125905692598437) (lf 1135023662652096540) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 97867541135396) (lf 128107132035209) (lf 128107132035209)) (lf 15638241481) (lf 3441021))) (node (node (node (lf 13356032135) (lf 1008911880586788928) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 129756533358700) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 140749434191922) (lf 123709085573325) (lf 123709085573325)) (lf 9298262528114529304756)) (node (node (lf 13892722831) (lf 11544100904) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150619963546) (lf 1153002877862707212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1777865) (lf 17249067261)) (node (node (lf 10671579275) (lf 756691601501437980) (lf 10671579275) (lf 10671579275)) (node (lf 46734412161093) (lf 140750106034196) (lf 46734412161093) (lf 46734412161093)) (lf 9445746397715736690848) (lf 3408201)) (node (node (lf 1368199) (lf 7822284265248361283614) (lf 1368199) (lf 1368199)) (node (lf 8634004080183119200394) (lf 1098968476816965668) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846250155) (lf 1597468))) (node (node (node (lf 900812293645844612) (lf 102264245534736) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 29140480991253) (lf 14161674320) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 140753863868472) (lf 1745107) (lf 1745107)) (lf 8389615675)) (node (node (lf 88520417992841) (lf 14228488276) (lf 88520417992841) (lf 88520417992841)) (node (lf 1135012671898730668) (lf 1153055654421626892) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1728715) (lf 3326211)) (node (node (lf 10551960982613777367054) (lf 837768490630152220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 15570567272) (lf 1630279) (lf 1630279)) (lf 8929278100447367282850) (lf 3424597)) (node (node (lf 128104447402121) (lf 9371783757939645825076) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301325) (lf 17181229094) (lf 121510062301325) (lf 121510062301325)) (lf 1135037413930598572) (lf 13087752250))))))
set_option maxRecDepth 524288 in
private def p28305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35f26ffc06911f137f665688c89bf713ac271816e9bf30a0c0b744a588fe12926d2c47f1b4934a623f8d288f5b1ebc3d64df7897e19c26fac52d0d6937ce34483271be314f436f86d69a0711fc295865d1a0532b6192814f195937be32a8670894b194c2524cad82c214fc6568dc1032932d65fd81f9196937b616f8de1029e091415a4deb8a5a1aea6f4cd590e9d379e1938161197237826f2c681061a32ce29a8cb29ac314d46b04de3826e04d40124de18a7e053c0b081949bbf14ac35e4ddd87aa142a6edc7250f8e05ec27586c49ba31c843cb87c2996732cc0bd46e38a7a1b8c6e84d3989ea13dc16e4d25864e349219fc17b1a720cfa69bcd37067935de27b84ef1aed37661938d6c8e8b1ef43a24dd788f60d7c24647558eae1d526eac7cd0eeb1ebc3ba4dd389d205c26e8c6830dad2b960518ae49b9b1bbc6e64dcf8a7e0cb46564dcd8a4e156a6b4ccd71ad1150e26984550a85372e06e8cc49b93120c2854d6986460b7416f82711ad1353626e86f10ce134c60aa8679061a05bc6988d4c9b8f134c22b8544894b14ac2524dc581be33126e1c25f0561370606d81a89b1f1d343a987c90f2e1c943ca8d8f02f536fe26e8d1988fe3462396c7570e5936f61318dbb86460ac26dcc78d0f921d0c160825f1ab536de5c68ba1050e2dba6dac52508da15626d9c4dd0ce136c63de87bb0d3d36be3a687530f921e5c392879502f613942a34d379a6e1f1a6bdcd7b0e4936b6346868b0afd36ae241868b0c711bf623f86fc9b5314f4347832d0db931be23f852909492f96637828517c9369e23f84a49b4b0d9c2504da388c20f542044da188fe12826cfc7970f29020e0ac816e8103020400480829b3b14f419a86d69b37149c35c4d998e4a1f246cbc74d0679365636f86709b27181c3154d91866232126c7c4b10a8d36362da86749b17191c32b8d898c2218542bf4d8786621b5a6c2c6490cb215fa6a5c47b1a95360e33a858f0cbd360613182d89aff19fc34e4d7d84c60b726bac5351ae935ee3e4878c9a9b14d46a64d798a7e0c646bbc14f031d35d62a3878d0f92353639287c71a99353e2908d4e8efb14e43be4d738f2a1e5c3a94d718f921f1a6b7c325029e35b613182b09acf0c9429f8d669ad707846b4c2230afd359e0a78cac9a9f0c2c6a74d6583c20ada6b1c31705611df626c85230ef9358636287c70f92357e3a6833a9aa30c2c29b85131a6a35443dd84af0f7a1e3c2a34d5d8a7234ea6adc32f056135663de87ba9aaf14dc183815b02f51efe3df877f09211df6378855a8ebf1df43de875e9aab1a746638caa8eff1ed43bf4d5385220ac2668c47b099e12446688caa9aa314d433c8d350d8a1eec3de87ca9a9f14d433c8d350f761ef439387cb1a9b05ec25c86c4862b1a3c29e86e7062a1b5a69dc4dd1a75352e2488d498efe1ed438e816e9a8f169c36a4d458d3a151c663ccc70f75350e23f865719a615fa6a0c6450ca215fa395c7970e5534fe664816e9a7b1ef438d4d3b8a4e1bac2ad4d398e4a34de3e4874c9a6b19e434e4d338e4a34c63e487188c0b14e43024d2f8cb634b626c86709a57057c0c741b9806a06e2694c52906ce128a693c5b10995349634786d69a4715d42bc812304e9348626482b08187137c33840c18182002c0614d1f89be132a14bc1b7052d346e2e68d1a9a3b015c2654297823e0a5c6734d1b8116085268cc5230949345e26f85c50ce5345608f803f0271344e1c680249a23135c2654d0f8b1e171a686c16502c60092685c31105b13426309857e8deb1bd40034d0783a6082a1bec357080a0df2682c3530b12122c1b24d0389ae1292201c40307ee142a39ec50508191afe39e87b30e6d1ade35b84f50d7d340602d84ca99ff0d5c1be47a78b4e171a37cc087042a1cdc37c873d04c11c0638087a699fb06c4024859f039917b62c2835300620fac1b286430bd91e862b087010f4133ee1ac805b084e16b41ca42138b96084a67cc5fd19ef174c2ea850a99eb011409c41e38afe00940f1802519e7054415a4cf18036087413a4cef8e6a1c1a676c3570092167c1bc471786ae01242cf837a8dfb1364253413382661bf438b47358f6e1cd2675c2b3097e19ca208c4bf0569102e20884f308151c2e3c5870a99d31c243adc7b30eb5339e31a827499cb06c4024859f03951cbe3d9872e99c7047c31a82cb04e91d663838759015a04c41b2479d8df21e742b046058a4613542ac46038c0615943024ce18f921c9266fc53909b611bc2ac4cdd8a7211fc26a84ca99b714e422f83d508550ede1db83a909953366669861a99af1a4c348857e99ab17d40ca83cb82be00921e2c3cb097a0f12669c5db0bb2142a668c78f199f1ef43be4ccd82be026a665c77f0f6a1c72664c71b198f1ef43c74777879e0fba381c7030eed12ce25c84b30d89331629d838907aa11742154cc38d12085c17782de998314e42318389085d32fe1c4853908c610aa36cc68f0db132f629c84690a4a155a65dc6890d7932e629e868f0dba093416f4cb78d1e18dc13a4cb595662ae40f78abe99671b1439587970f9d32c60ac82c085b7178428542d985b6142416c45f5829205740ca45c3837e170c10245ef8bde17d42bf4caf8be217dc2bf4cad82c2063a655c531099e143c2a34ca98a2211441f74ca7835606e2652c03f017d) (q (ReplayFast.packedGroup 6 0x37ec34e4e798bd618a273bc3351be139d62cd83789ce70e0420d4e7189d2105a092c149024939be1978e629cdb12a467682a69cd71bec3c24e698b220de2733c5211afd399607f80730f2d398e0e9825c9cc3074c15a4cf383b233ca72fc5eb0c493976024859f039d396e1c183a09cb30f3c20a4e5784c60aba72acda11b4e04dc1bc4e538ce60d742da83a09ca30fb4273869e9c9f011c1bc4e4d89b219ca6e6c6530ce534c669880a89b8f036c6f04daf83a60aba6c7c6e51c09355630784149a9717141e24d438b220dd2698c6f70e1133c60938c6e99c700e401e84a299ab054402a84ca99a30dc46d04cb9824e129a3e4c5230aad1ef631d85e50d311ede0a580248f6710e42f583ed082a1dc43b447598c8e350a1a9c3530eb1128623f84a08f5f146c6a547a58a2635523d1c5211a611e7e2988dae8f3714c46c747978a7e33523c5c50f19a11e261918cb88f0f14c46e341b98b1606e23abc28f19c5007600e8cf0842706b4109417d8a6e05f22a5c5310a9509860d78260842b06b410a4211835a08421b0c35306c10d8e1a9836286cb0d4c1b244178a66105a246c47b0919124e23d84928a9314c42a446c58a6a1b120c0c537030105e629b817882ff14dc0bf46c78a6a1b1a361c5350d851b2e29a86ca883b14cc20e441b8a66106a20ac5330829106629984188e931d5c3a447838f2e1e0a390c7970e411bde3d986f68b4b1ebc2d2476d8f5e1db23b2c7bd0ec91dae3de876a8ecf1f243c3474b8f921d9a3a1c7c90e851bfe3a586fe8ebb1d2c3ae43d38f160f4a387c78b0e1d1c163c587048ac31edc2b046f58f6e1bd22d2c7a50b491e1e3d185a48ac31e6c2b047858f3e1582276c78709d91e0e3c484ec8ecf1e0c27647658f0a13b21e9c76507a51d8e3b183d28dff1d9c1e940078dfe001a37bc6f7000d150e298854282f714dc0bd45458a6215126d2c4d70a523692364c5350d91351e29e8d469b6b14e46da4d2b8a7e34aa682c5391b9900ce0198d049a3706b468d4ce7836e339a36cc53d0db132de0db8cb6839f06c40e741cd836207321bac35706e90dee1ab837a8c73120c31c4125890a04920e5c1b10395071e0d881c68abb14e42ae455b8a72156a2acc5390ab1155e29c8556895311fc25444a388fe128a253c47f094d0f7e1ad83de86ef0d5c1bb4091812232921bcc35706f110ae29d842a8abf14e42af439586b20e52112c1b5044910b629d842c885314ec214442f8a7610ba218c53b08611b7629e86dc8dab14f436a4275836e09d20c9c53f0325063629f818c831f14fc0c741918a7e064236bc53d0dad1b6e29e86da9c5f136c7174de1864a37826f8c6831be11b8e18d86e2997b136c65e45f58a7e17d2725c0df19b5392601e80789c8f053c19781958a7e0652722c38b0995390e22785eb193d39061c48465079138fe2f58bb09c7b005409f4e3b87aa103271cc03700f138de0a784ca9c6b14ec1c484ca9c670a241458bd89c630c940a782b08f7f190c3df4e2f8a72149423485589c5b19e43dd869c9c57148404145cd8c861732714c7c30edf1e5c3b747bf88f614843df4e2782aa05ba6a2c6790a421a72649c5311a891efe34e81310f7d1eee31d86708ebf1d7c1d047958bd6324a391c0cf01aa00922e6c5211a95151e2988546867f1ef43dd869c8393389447b81c911be0cfc26684dd0f2a240219fc8df039223dc2e6833f0e461bac480433f91ee237c0e488f50b9a0cfc4824e0f899635861d78080867f0564340830912021bac6b084b9067e23246f7832f05f232122e6c8f50b9a2412542c1271b4d17362988681061217342578d370d891f1e34386850afd1ed627b85090d791d863da87608f2b23d42e689048e4737bc542471b8f32020c37cc7570e4518c63e485350f8e1b122e6c1590a2a14c434083090a8e1e343c787950f921ef43cb87430f8e1c6c3a982c105861b14363808302e2383c0d781190c62173437c4e258d060cc46f84e238a2a1a04710c159061a35d66ba8cb3896212bc6594d878a7a181c19886dc9a4b1a0c29e8d86988314fc19a818e8e4b02e4012448f88f6123a0e4c1c911ee1c943758539188234944824c4186160c8c62044a1894236941b686009c3f132c2d485c69c2b01a4561433f8a6e0cfa6edcd3d0e9d27ee1c083a48e4b1c9448044a589b21292392c1c911ee14dc46f85151c2a1c9426684b1095e133c26989fb11fe23cc47c852b1b4a380c47d86df120a0c2c6ed844f0f921e342a44725839223dc6f9890511be385428a81550a6e0c2c2a3878d11e61f24131872502f605146dd4e159c2a37cc48249fb8caa194c4fd4e1d83620a8270dc6751c3316a42654e1786be0e8270ac51502aa14dc1858d8f1c1d384e022813a9c2304c40b74dfd854237f41514d4b8262352a37dc0070f161bea707c2b9067538362c6857e9c170c2c19d4e0982ca381e1ec850a9c0b14f4692449188f6049c2484dff8f1e1ef438d81709bfb01140e541c99bfa07244644d3b81be32fa3c0c7970f011c563ab8714950b0ae447941c98a4e1bac701853909ba34ec0cc81610d120c946f0814f10f6237c29c855701c203a4542850b09960d6c6ff8cbd075a0ebc1ef8c53158615942bc81f703922f3a6ffc8df010237fc56147718f921dc2701c68905da195435c4e018b4e186a6bec68905da) (ReplayFast.packedGroup 6 0xb7a7c0c21704753dfe264814d08563df61ee80249ef7141c0ca4d2989ae34a27bcc03f0086128a391c06d01ae04321e5cf6f0e4606467b78193032205341e54f7781a2035c0124f7580e601b40124f4580823d127b9c505080d3dc60b0819081b30e4406c842a9edf05740a4818e9edb190c3c5412582ba04927b5c217047d3da629685fb0d75108e21184749ecf00dc05f4f65879e10626e9cdd307e13d8e10b82d89ec3183c3644e7f829a39fa6aac44b079e0e046aa455d8a4a15727afc3210dad3d7626d846f0abd3c4e1738f128abb11b42ae4f598bd63d627adc0a30a3e05c27acc67f0d3d3d5e1af8ba89eab0f7c2854f53863e1b6a7a8c7830f853d3e34686dc8e5f1cbc3844e3d801238f20e7c59d039d3d362718546877b0ef41d684ca9e933d242154f4b899e134449d4f4984a610a27a3c76b07e116962c785a49e733ce45d04f458b3208d40e74f3f86be123a108c08b04213ce65c4828116dd3c4e1888f0d842e0b7a745c2170471389e26d855a9c270e745d44de582b214840b84d8388b6152269cc5151c4d2bee0ac817082870c3c17282631a7104f60a1800d02791fbe0748cc48fdb146c7a28caa868b0d1447f47eb84e2098c32f434591ee0d140cd819d11621fac3f788c90dde13746f788f31b6618ec33a85271d16055443d87f10fda1ebc25884af09a2379447c88f5197a16ec231868905d223ec0608d4111fa1aec05185d10c1e2bf23f7c6e312091fae47b88b1068a066c0ce88c90fde2414481887b0a361bc426e87eb0f7614942ab843308be23f406488df9d961ee469a47ef8fe21fb4374831b0dae1a2c26e8d828fd721ec481860315f623ea3b1c63b067d0d161a288fe8e77025401245b78f3a1d8a2d2c58d0d6d0d1647b8345116216942db8cab120116de3c78d3d06321bb428d8f3911ea0d2c0ac82f302de04c447945a5920223dc37186ed1e6223d44648e2312090e1e39d8214870b0c641728de104c60abc12282d8868b23fc1a28f0d116223dc28d87ed0fe21fac3f78901120623240cb8cab10f61e343c787930e8634f46ac8319029e0ac415a825f03a23c4c47a81591c5619fc73381710d3e0b14097812b0c7618f432080a3013e17942f388fb070a241410a81d30e6e237c3ce86f70b6e198c30583870b490e1618c814f056a1b9c36d8e130cde16bc1c24f13862a098c4828d6b11e5384e0a783190dce1b6c6ce8f1d09ea141428484df080e065421184769ad719e43df41cb861e0b940e54345868a23fa1c2c5911e250d164588177034203b40aa85371e1a23dc23d851b0fd61fbc48089030b9a32ac479878d0f1e1e4469e8d590ec20d1479f88f51c5619fc73381710d3e04bc095874b0c761eec24580890bd619bc26f80a90b6a23e438484550dee0e141d043458fe21fb41a383450dce241479188f504c6072c15782d90cb219246b541cb9c26098c33982af05460a84022859303fa072a7a2c78f1a7a389a7a1cea908353d061ad850a9e7f0c3c172834a9e7b01a407c4f3b8a1e151279cc31905d20d2a798c2e91e35360e3738f311b0619c279bc6431afd3cd62da862a9e670c7c30c86da9e631b9c78e831b0cea1b5c36d86591e5f169c6d64f2d83a633cc157826f00493cae0ef80249e531b5c36d8f1d1e4f19d4346868b0b4e163c2bf4f259b5a1b52709c4bf061e35b26bec2631afa0a8c150811d1c253c8e0ad830d0d0235d2790c1d304093c7e18f86d69e3b1b9c3384f1b861e0d2a78cc14f032a094415a4ecd81923b3420c4f1784460b7a78ac0c902f13c4e18d8dad0dad3c462f589769e1f0c5c1a54f0d91fe133c48047338eba1cca785c59706f11d7e098875e9e13183c33c8d711d961b1c062830503253c1e0aa817a9e0b0e542654f0382622d7a780c67f0e953bfe38c8ce10ee23b4e76981789dfb166c1ba474985821d243e24efb8dca19c277cc3d9081d3bde6cf8546960b03245824ef58d1e1b72104c1d304113bce1c484289cf734f46ac8e7a9de3171433a4eef89ce0fc2776c7c31dd7367c2a44ee9879e1d2a773c0c902f93b961c08e589dc7143c267844906be3a0a69fc4cf1a7e1512770c19501cb038407280249dbf3afc35e4edd8d120bb435e45c98b921d2a0eac1d500c13b6e13886389db317042bf4ed78b3e33fa76ac7750f253b4e25b84169da310dc72c4ecf8c1e106c20c84b71d9b13a40bc4ecb9ae21dc433c860f0d8612d420d4ec98a0a1af2763c7750f9a1b22762c6070d853b0e3298da09d83053c19982b09d7f14142074ebd83b616ca75dc4d70cae0db46d04eb986661b7275bc3f11d6b1db438f4eb38b8a17041bc4eb1809e01ea57dc0c10bd62bea757c01502713ab619a8eab8d1e1b5a57dc0a315f53aa63ba87289d4f1f1c28544918c761242752c6790d853a8e0a484ca9d430f5c2bf4e61865e398274fc2670c713a7627386c29a4b13ac36246e18dc234923e4c4d50f913a6e0b0819499a7006c09c4a858c762a12212ccd3084a0f7a74cc38908553a5e1c084169d2b00f41bb4e93866a0652748c5950bfd3a3e1eb850a9d1b149c74547b782a21eda745c4dd0dd6155a744c0df08593a1e28a854702aa3a163c68ce102f1390603b84df0b8a3902741c48f199e1e3c2a2475f8a2e0d7c3af848e9d03105431287038e061ec273fc149004939f633c86c49cf7))) (q (q (ReplayFast.packedGroup 6 0x17862f083de8eef10ec3bb4f59860e3d62856c6071de942ae21d84169a270d6468950a99ab21a6a853c597047542960e99038a1470cc436e50a18bd61a6206cc46701b1427e1ae863b2009283633c867f141942761e78764a06b074c81a509b883e11c284cc04120bd1d263a48d7ea0fb158c83e4b558af615dc1ad8b54a12f23ac03488889daf012476b509586be2482163c045039906be0d681af058d424e08f82749a33135468c8e751fe142460d881b50471078e0db826f03c5423e1de8478a027404c3e0508d84be0b12845d0850b2e142c34985fc9cd30ecc734508983be0ada843c11f05b942162cb85d50bf9420e2cc81cca103186477a507f8bae17f283ec56d0bf941ee25f82b080e30e3403883c6a0f3032420b507792ae0d7c49f50758dd23c7a839c2350c0541c60e9906f855e0ad40a58274a0db077c15a506b808633fa154c2a9099541a60e98254a0cf159c2ba85fc9e0314dc7805065843a0b7a831c5e5047d41860ed820aa0bf16740e6505d842e096a82dc21704ad41660738024a0af141c2155055998e35fa829cef3123d41460e08240a09f0c5c1a44f2b84ba3cac12d504d83763c827facff50f6d412e2168431071211e2824c5951e9f3eac7a785fca08f07846d64e6d9b4e135c736504583620a7a250c4d70941410e25f8fee9eb314747ac8de99bd20cf2820cc57170215546244eef8d3e138c777503f8bd61a6a81ecb79207730e42aa8c30a0730c8c72b503783a61edc10c8254a06b06ec101503386b2120426540d7816202dc012406181ae077c0305031836e06cc159502f890609d41594061871a0182455c453089e10e4455476588f6145c3b24829905220ac0124f0182b63c0241ec83d107e0092816c3291ee140ae06f8e9988ca3a62814c14f065e064a813c0df0c3210ba812c4390c51408e2338559097a12fc215850703193cfe28b8f3ea04315cc0d981b50af2186c12b501f8a3a3d623d2c6430f4928c62218a30a0130bc41a54fb985123ee21e9c35507a51bfe1aa86fe9a9f05546a74efb85e640225eac52517a9310626e8efa8373053c62041ab835606e23abc1b70ead3a0e267850f1d053fc626a8ff0a03b09ac6d5501b84be0b14107823f051a08f27c7c60f1f1e1b1a3f6c1310fd9406633c830b1ae93ffe16087470e8a1cac3e58ffea02f36640be4f7d885e10b41c88f7ca02b150c22a879320271eb43164d1188fe3442212c43d0702105204bc50b012e1092808c05507560e523d9c3cf0a3a1eca807c5cd09d61efa806c1610a7e1a24296850a9f630f3c7d8500b8d022eea804c6ed0caa1ada803c3110691212e42685eb1095401626a85231b41400e1ad835908ce037c21550018de21374292855a96ab1a542854b35965a2d5413c8b34955f142435d4aab95562aba7ffc15b1ffb0c347fdc6c51ff312e40bd4ee7861a3b9a7a3c511086e0f3c7a38f3a9bff143c6ff8f3a98e713642514c65829e0ad25f4cc6518e609e45f44ff783760a827fac0d307ba10aa7f9cfab0bfa174c36a4e7988a639e27f8c52309453fbe0e9832305693c9e1758217038608e276cc5bd1db117662d385d90afd1a8e26e86e51df61b6c79386d68d371a6c27186a286fb010c2cb837c9fdb074c1594feb8bc615fa7f4c05300f13f9e27e84fb05ba090c1704fe58a223c8a7f1c307124d1cc603587058e0a1cc27f0c28f05613f7e29e85390de53f7627e84fb1e193f6e7e5825494f30f3c33c8bba94cf3eac12d4a4194f2299c0f98a409fb30efc03e4fd780a6013c12c4f2b84323caa539ca7914ce079c53946bf8d7e09827eac5cb042927ee3b089fa9fa729cc52081e914cd3f465338a8303d629ca7e7c39708e11cbe0e9820283af075c10240a58e5e02927e3c5390a7e3f1a7e6c50f1e453886290867f1c413f2e2d7861a9f9303b405f4fc78346295a7e2c1d91bc53f0e2e8861a9f8317cc2bf4fbf82aa14540b64fbd8c1e1b1a79dc4cf1e753eee29c853f03413ede7db8a789f730a145f54fb7950607d45334fb589be01fa053c03106c233a40534fb3876a33b27d8c381087a105a7d7c0e91bc13e5e01b80fb1f2d3eb6142827b177d28be2278a2e946310e421f8a30945f110c22a8a2e9f5717442fe4fa996522dcc1428b9696cf2d9c5f8828518f93b0e26c852b1d853a9e2968ea69f4f0dfc30384309f4b0eec2c8803d06f53e4626f86729dab134c7c84d7b89a6152a601c9291b4a24aa5eec4ad096e15146bd817a9777110c3078bbb0d8612bc25a85451daa10525ddc7cd0f9e1dd46cf8415095a1512564c03d0b220eec1bc46018bae16641158600956f04140858408955f2adc5ee8bbb03da2aba55bcac903ce07cc55b4ac9959207a46014fa38f5a1e4a5a6c52b0a5a33fa559c5970b361ada555caab03ee07ac5594aab969a2aaa62ec7150f312f5622f85568f5f05643d74bd184f22dca5a6c1f1176d2d2e00d8140965b2d2c5a68bd505122cb25a6c287050a2d325a5cc5d16960a2c5e84fa1807e05020bac52309aa156a0b5c16b09ca05d27cfc45b089e22127cec5110a893e6e288844f0a893e660218f97811e02fa7cac093017d3e4e022804909453d1e7a3878e9f23144c2a24f8f89ce10527c6c4d50a463e166d08f851b4d3e2e65786ba9f1305840d04f879b4e368408f8f85808e04e27c1c4f509ee) (ReplayFast.packedGroup 6 0x36fc802812706ba3ad40b5458788ce161a5a7cb4f050a09fc62f4b4f96ae09e45a74bff83d22ffa763c4391d8d46a608e8166a2cf0c448b351a78f1a469630791949367143c288851513653a160aa8e850a911c1638281aa946f147c2908a36a31734f43c7854898bb33f40e68593078d03de2568c5d01ed420e8c58b6c838f420c11f81c6a347332471551a18f86367c79d519f807646762c981cca337121423f8140a3330c741a842c798a61884626429d853a0b1a864c4451d51319e6f18dbe97d7135c8644a5d98ce2fac13c8c7494b7296c52e850aa32f1e343a18dc3058118c633c830b02aa366419e84b90c6146563b88d71083143ee2908d3d1ab238ac87d8d7ea3271c643dc8e2b1cce43ee09390faa32332ac6638e669e530c6c37384d91e51463e639865ea31b014c0fd807e965f2cbc1418bdea3172dfc0fa8b76a313349c782516785ce0d22256c51108a2152220ac7a90f621dc46cf85490a9613842568414a1d314cc2888ee8a0ef14ac34186b4a04741dc4a44e9d96d631fc1428bf29bab047409c46cb88fe120c32f44198836106425a8e9c8b0f0374811819909e613dc21584c90319107622291230f1a459c874417f82fe05f425b84b909d213ac20e8dd50d950d4e2c383eb06a5287607688a308b228728c3c1551b31461626e86e50ab5460e26887bea30314542a3516381822b9288ec30b22c53316662911d04a2094c15a517f9b5a431a8bec5bf0b7636b2659c15b0d0232cc2a543878dfe0e1a8b1cd7119c2458a891c77119c2448a874c5490a9613848744ea98a261522738ce710f1a3aa28bdc5910cdd334632b84d919a1408e0cc9022a10b0fdc8424f3f89a23cfa796c3231e5945e6223862a86a700c41a950198a2640627bfc1491efd1d7e268875ea2ef16ec3365175896a1b2a8b9c3d70bc541562899055217545c63298da4a2d713648b5516f852a45b631a865e9d8b0dfc25a8ec5086145ae37686530ce145a628991289ffb056c6b88ce10d023ff28b0c30b0c1e3fe283cc2b918393aa6064844522c2152c27284e1095a05f47549078a1d312c4874516789ca1522874c0c921d21062766c0c9088a45842a483050f1a1b7467087710c0e3b32868d0d10f3145962228e70a2c705f40bf84eb0965458622285491ce21e328afc5bb22bb0e2c1e0433f867e1d3a318c6310e993fe66708d710d8e1b242758ff8a25f181c8974f4d8b3a197a3cfc30b0e9a1d4c3cf8d711b3e3d3425950158b7240528adc23f210608e28acc0f10a91455e2ca865ea2ab17947b551538d221a4c8a8ced90ce5453e1ad8357081d078e13881e2a29b19e434f514b8c3244ba8a4cdf112a9451e6cf90ba8443088404d4a1b88aa286a8a2c4610221450e26c8c6ea28316fc3394e718ee23384064817f02fa12dc738513f8c7a1904735513b88b644ea89ec3312202431a89dcd730a95409e2329026a2730c8c7bb82171d1608fc8349082a26f077c12a513587b2026a7a0c4811e81228e22a845b114544ce207840b07aa11da898c5131a6941160db9044a25f037c230912d87aa10b2895c5fb0d793b26205840d093e3b22894ccc70d3d377629d8ddc9da71dc467084eb09ce3b4a893c373094544960648ecea0b3011410140e381c64162684c25504b607846844ecda242111476651238192448a873c35d21cd448e7669121896e106a88fc1bd040544761ea845d1de537262bf8cd71b91364e3d68d929437110c50d511b871e132a763c60f1d8e396288cc5b50c49445e307899c9acb0c8c6b25115801e008409c51139f0e36aa6bec2ed1af944466d384a909ae33b250cc455089e2862887c59719fd44360228140a2171e6c19e4ed188aa152a6bdc3811af61e343b88ed0a213181c82ec32320b93bde77b8752932f0c1c1858996a1a714b405d85fb21a5441e74f85ef0d79425684a891ca20b085c12a51039ae632aa880c1b703660ada6c3cd871da143fe7d1862a974b1ab45d250fd8cba36fa866c263219943ee31d8dbea1f304bc73550f78c963b6a87ac1c1047143ce1918b98a113054484450f19b4a2472813c389204d0186037815100c143be0db81b505b12ace5598cfe9bbf19746ef50ed89ea1b5a36cc32b0db143ae2cb85951b4143a63bc872d02f1439e2f28406a1cb374434f50e3a18a40d40399036a1c303140894a0f88aa110c50750df86e6102286ec46b06ce102268ec05b1a3926fe19e8ddb02e126be4df89af06be26da86dc039027543662368604a1af13cc65f50d582b63ffa099c119026542ce17590b28c9f193c31c47478f061d1a869c3d508c21032854d0a90f1d43463aa833ca19f0874170413382661cfa773c15b1dcd433619190cb85d63d8a84fc3ed213e1a62864c36f19c63de47c9804a9b3336640bd4eef8bd61484051845302e23b9638f86f90eda1f147774435886a3b92863cd89214543160e9833105693ad61e78eb507dd344e1b384d71a2601bc1e150c38a3235fa860c67f1bd21a7285fc0c9202d42f622f855886e30dc480250bb8a26151a381c62b0e06106a49bd0bb088e116449b50bb910610fc4434e518a3a394285ccdd102e13bfe06483cf1dfe05c285bc217047942d6183833117313ade0518eb71eb542ce10b8f82a1030c9c84050ab879e42aa858c3271de942be26d84630aad429e67690a706f1)) (q (ReplayFast.packedGroup 6 0x3b0c418529186ae00440118ff1200a4a3e32d8138a51b1374942503389b240ca5efc4d925092cd65968b3504f609fc5ef528b8a721374819519f8402467a944c65f1bed48ae0cb922aa50f1b9c7ce52858a7e053c819528389a21732940c50109f6132a557c4f7155d49fe2958da0a4fb14942ab527b85d20b9c301527989ba1b9433647b387020d7c3d9516f8b3a45ba93bc63520dd468628991a11e6d0e0e1c083830b6d49d66cf8ea8a4e71e3c69e8de4a4e342ec2578e7c9bfb38746fe526f807601fa936c52d1bb949ae3078e588f3f110c307879e8ebf1d7c48152698dd613746f751f199aa338c03c475f916247c40e4926910f622c43758e8d09ba37bc399843308da119c47992530cea23e447d88fd11fe16d41c0875ea4d322c48f881c901da3574730819ea3e347c46ae526783ce308a911c64d2445435634090d4a3831a046824de79bc20584858868f1bce09348e08302a4cb34bc1a252639bc6485a926c31b0dce493436b52618dce1b6a92cd2590959497e05184ad199205aa8ccc5470962355a69bc4471a6d458e37883509ea303146f04e3f8c1e0c146824d37861605fa66fc4390bd619e48a6860f1cb21ee2572cf51203d05fe3078419019205fa3b7c5eb08a61dba060c0c111f125de223860f232a1d32060c97711ee38bc47d88b115ca149c66f80c110f6028c5704ae59c5e23ec458851f0c06240c2f58ae51a6e24148a687b90c6223242c3814f11fa10e47844d378dca3d72572c8b111f60304572887a9a0b34dc363497792ee23e24bdc6f1233125de8b18e2f12ee136c682897b1c5e1bc43018e3ea2c7136c6828e2f120623ec92f887b0c0617ac8b1525f8de23d72803c2e5200d39860a78e60a4bb0e0430780c91e863c5292dc3330db5073e7c981cea2c703b48b14d19801e445468c4d3382aa34e4699817aa4b333247ad42db85b60b8a92bc31706a130866108bc503ce2fe292ac22305c5494e3298d2ca4a3023c652524f89b219d2926c4df22fa19d255acbb91569492e235840c9e5f1b6c79786d6a49333ec0ca52478eb219b2922ce690cd93d0600f802302ce3d02921c19b1acd49060cb81b8a47f147c77f523d807a3c2a91dc28916ed48e61cb807aa46f0b3c146863704e946260ef9188a46b18ec7c35233833248aa918c0e50f2d48be38580a899cb339425351cd8332359a8cbd0fb0e9d3fe61858ff888331cb43e887290eea032430784188d93473430386c889671f2c39386810966355a778c159232d1cce26f8ef086c7162c1b181ab8e6606aa6afc30b1ff2357a3bdc77b1e7d48b60dc85091d7148ae06d9028a45339fc26552278616365e7fe8d96a44b1a04363479f8f3e3cea362c1551b320cf425c874d0e9e35c469e8dfb0d89488e3428e9ea38b14b42fd91c4a44314ac23f84a50ca63b0c35a804708063c2a3bdc77b0ee210d290fc19d242138a6714869ea2ab02748aa521d82c2142a90dc4d90cb63c72701c5271c0548663788cbca42f196c8a1521585e20d22909c19b1a091dde28f80a30eed3ab63728eaca4231bc426e855aa41f378c6d3520d82aa40626e8cdd11a89482e38c8d3d1ae21e3c36284af0a8d48262f2914ca3b742e469a4eff82aa028c21d8efea207440c8ed52078c7644c22edc5db07bd48162c8866ca407137c71a4d138172141c27b846b1a52437408e8dd50166344c6f140b98a0e13dc235836b0172102276fc52d0bf63b7a14ec59d053943b68769184a40306dc0d982aea3ff0584347832d05bd47f61968df0a3f716342fe51f98a520d9c20351f789ba157a8fac33501d21b742828509086213240ca51f38de634b28f8c33722d60d128f7c63b1a5947b623a8da508ed30fe241827487db0fb430e83a0987b2b840778aa4987730ec61f861d187938ce0d981b504b12b6e0518ada9a3f38641db8c7589b20dea62dcd1f0b8d06360af818c977307cc0f68bb896a331d45a84bd398b609f41438bd298b72f641408c5a98eb38cc63a5065804a34348324e118a3638428f5c4472245374e2bf8cd70c9209ac31c476f8a42028c8a687c30e421dbc6e951e98c1e111c33c8e790f5239663b88d711cb212d436150bd8a4a42f28f3c44f0a91479632f8672a3c71bb479851e18de23c3a8efc2e50de23c6a7cec31f0695331e6638f9ca3bb179480d4fff8d02056c1868ffe996319fc6584cc382c2330a77bcef70679476e184833aa3b31e34670815b060e355c0a29196a3af074c12c51d583763b6410251d38b7a19d28e8c60f2385473e747857e99870ca466151cd88be44b28e5c3310d45472615c83409a4b09446f047498cfe1d223cfd1950f191e6e3a6879f0f3635c42578d24996732cc7fe878ca38f130c24284ff032a101c206804301c9471634482ef0d751bee37d8738a3870c2c7fc8d96a383098c17151bf8b1a19ba8dec1c30bf208f48ddc0b5017a00928dcc14f236d43a621b8f9d21d21e328dbc18f1b82065284bd0ef0d1e0b7c6798d0c9fd7120424184ff0a023faa835cb1b17420a245c6470fa2fa1b72382d0971271084e39a82128c5f164483540cd81e22b82035c62f04c100ae015870500d5022e0458d1b019a1c3c39c4f999f323e5c1e151b5829e1b742848194a36711bc8d8c4db0aad46be0ae818ca35b03a40d49028a35717ac29086791aaa36c43b94eb58a3e) (ReplayFast.packedGroup 6 0x20343ea8445087a1bb442b8b551069215e376854108ea006400f80eb101a1f54222831510ae03245ef884290af111458847778bfe20343bb882b02c2215c59288731bdb1a240b0831305d237b2439c87310ce0f3c2888bbb0cee3c4c4814e13835240b2592cb2510552eae43986f317bd215e415877723fa2062411c6f317be21a23bbc80d087a1f543bb8513088a15243c68771104520a626f83c6904720349428de109be03144058fb110111dde289885510521e3c69e876b1ab2208c1ab80a30eee3d6c0b584eb024e1a7431d848b0dfa215a592c541160306a46b34a798a2229e22ffcb010bfe1f52580c82b06b612047af87df1022133c580900d1032403c6b787f6960320342228f5f10223cec3c68ce10022008c09d87df105617fc2a0801f003203ac3f381a1019245940aa8b01060a3c5409881451ada1fda415c43d0ffd20a62228357219220a22ffc43d0bfe1ffa414cf3b10b23b0c42b45ff905615046e385ff105220342bb85711ebe2c940d18e130f1a33843b884430c36208419b8ecf018a41741a24b25802217fc0118f5f027615044158829101a15dc2b88bab0866152430d878d0fbe20843079161164a20444038131200e1fda5d5c5ff101a15dc2b8861b08862eac805c60f104120ae6e387e68bff371c3f38e050dbe1504414868f101a0cac8588f5f1032402c4158e13199217fa805c81919561e3c69e8541105217fc3ef4f5f86ae004401184d90a5236849478f528bff05541ab85770ad234e40b88127013a3d4c7af8263219a395c2ff8247229e13dc1714f5f9022133c80787f69ea714a46394f43a03e2b943e184ab1b3e3e6a7a0d22d04a2064a6bdc1270c763c62251c52b06ae00440118d7b09452c1621d8b049e33148471586f90f8a35fa6dcc6810612183c6824d7b9b7236821f6c4431e761e443b0878f0ed6143c2698381079e0d7c1f68d7a9df70d5c00880231fe240146dcc65d02712b9633f8533079e2b922aec1990ab92d560648b10965f02746f247d783324362371c333236910f621e88070fae1b8c5978b551b7203b4373880d088a11dc6264db9965e1b9c7a98b2f09be1b9c37180ed06b20d5c00c80110e6601e41e385b5101a2d542228607082a18aa69fcf5f0db6142478c4bd384a20652597cdb9165e2f4c69f881910163bec2fd87f09dff0bcc3768def86320d2a6dccb551042144c79187e716aa144c406882117a62cbc34087df02b2384c3f8878d0f1e1d0c69e8d590632053c0b8869f056202748ee4d3f96aa20344108c5b8a220f3c8054bdf901a15dc2b8860f0c3611d46504b558fae205259ac0c90d022d52597c80d0fae1b8c4108b35165d2d562238dee966b205422287f70fbe4684711881117be1f9a597c7d7102a206440686e3088a0d5c76187f71022143c3ef8159026234fa371cb5510421f7c5e98b2f057a15ec01186e304ea2cd2371cbd30dce1f5c3ea8b2f06360d44371853d057a15dc00f834b05e208946dc8c5b0c7620544089191103136e683490c503a603fc6fb82af052a080a62dc48106b215c42b48df718b619ba597c6e70022008c5978d2f02712cd6373857b0ad20c6c371928905612cbe373835709b2128c27a8f1e965b2cd4596827d05022cba5e9c43d100d2d5621e88070faa48ac3f387d7102a388c3ef4a5d8dce3d4a41ecbd314b920ee1ab80110046007c00c883b1d8620f2414c829105e148428d886a9053144c41447d78fae137494287e6953306646da47d7887a20343eb8a99100e357429383571d8605dc29c82bd033a3d0433b8683079e056c29988110faa20843b287271dcd2a664039291153220443ea88190fbe146477f4a99a5221bc40ce921f1eba13d483a88191022202441087d98c1e1eca3ebc177087a0af400f80190fb21f5c07680eb1016201c29284dd0a7215dc2bd84810046007c2b885690de232f40b3929116aa0c6c6a686750cbe171c80481d3044a09523ebc80b02ee137429c82bd0902008c00f8525153236e43eb4a998a4a216e908819d0fa91f6621e8d5d1d1a2a643ec846d0fa91f6642d819d0fb12a664068a99101537be39687d10e521dd4307830d22ea106a54cc6eb197a032474684330a4e05dc29c82bd10120e047a086831042183c7a18ee6887b0d5c80c87e702b610f426e8a9910323b0c375928b102237bc0a287f71aae1c9c69e8e110fbd2a6621e90190fce203434b84dd0a72056c18382bd0902008c00f8a991016149485f87d51b7311b40b38db90aad2a6634b85770ad20f841e7851d0bfa337c80f85eb10421ee43728a991e014a4e33f85211bca38ac34f802d010e02a4677ccef1fa910f621e8814a03310f494688149b731b945aa47e986123ef221ec43d101a1f9c0ad87e90cfe144c80c88211b72384e22185489b730cc48ec47e9887a1f9c18388191c2632cc7128820887b20346dc843d1cee206221ec53f0cfe144c0a792852066133426f881110124a4c1c0843d0f1e1e4469e8d590ec21a7486287e90b721f7c1d0848b01054a4e2218f3a9b734a4c41087df02b20c2433f814f250a13346dc90baa5274a4c40c48298a2a143c4145293901a0d5c761882110220c247098f3b0f1a35c47de4e13888620325d7ce13175d3ef63408fbc90d70d5c435487183462ca2435c8711d8621aa414c3570022008c00f80191052)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4303846708da22e445e87b3117502fe182833709ea32dc00a8121017e068c0cf84dd0dca4a0436d8557236610842d68394817f0ebc65b8121001a006c3478683060a0cdc17e85090bea46e45fa84dd0dca4a0436d824d19f632f405f915b05f539e632b8dbe9943219427a82b703c2137437292810db6155c8d984210729326e284814f032a32848dc43af866e0ebc0bb830703463a54182868f0ff61ffc64d8920875f0ebc73c8e851d2b0cdc0d18305027a44543728c412522362c36d4e85866e068c341868f05fa390a73cc3050d061a3c19b82fd0d1614240a781951cf232848498e429cf30c1461fc509066e46e21d7c305066e14240938e7923720c14284814f032a4404345868d09ea1374372928525021b6c2ab8cfb04a216b48be83af0afe49e461f859d155623aa73cc305066e1f8c0d188d70fce326e6df8d8b193539c6011801106ae04e4639433f867e0d02721c6e516bd2a16290867709ea34f46ac8a8502dd38ce290867709ea134c85d878f1a7a356469c8a85950a1a72698d1b3033d32d665a868f0d060cdc17e8d3106620cdc5cc81a31032383640b91ca9a631a3c3418d31060e2492701ccfd0b3a463a6ebc045233934c63418cb511b533d633a84dd034531de63686cf18ed32d619b8cb519a315040a783330a1246da650c333029e328265ac6830d1e0cdc17e843d00320ccc0a79101218a1a8c83c89f899671d3c19e4ca1856e094464dc6e50db530fe26c850909ea14f436685ad248d2fee3678ba297f31d0c3a64bf5829e036c0ca4bdf890a30fa5e3c3031b7a0bfa5e2c5eb2026407a5dbd18905690bee3af8697090e09dc75686e505f622c45d9c13d1e052eae26182b096bb0ed474a4481836a120c2408b5c970713fc23f84f11dae1c5c1d9840c96bb175c7064b55872e171a14dc48308fe12ec2ce829b0cbe1ab433a4b5188fe12148864b318b3a19ca592c03d221d2c4625d8672961f2bf41648b2c961b13446eb4b0580d22af257ecb511f722cc41438b5c95b744cc23c4abf8de6199435e4ab9823e04ea2a5d1690a952ade1ba8efd24091e6e185879a953314547424a37860e32ca1b1c521229900d601a8362909f121442743658b160d92439c6eb1c0521a601d918c90cf145451b46918d2243da432c331211117868018018813302642f048638a523342430d0cd2271216e296910690b338cc79548578a563b2242ac4472249213e261902e8a33146479b484d89a63b42425c52921b90a6614c8cf4827f047c147813e86cb00d41b248498ac615bc2de924f0cbd03de22880f68edb147c3b684e909ce43947ad476d8a3e028c1f88eb70eda13ac3e0869e9087366419e84b1227520fe0ad8513221520ee6cf8d82907332bc41ac1e1056920ae3488eda901b0a44166812319cd2026294912683e32fe45e281eb188d07be0f78cb517ea07be0f78ab903e2308a0f7c1ef03da2afa3e8c8090fa22f040f78bc690132edc5fa81f517f51f460f592668f7f2e0c3bdcb810c3a2dfa3b2c40d08ee0dac20745ff872e0e522b4c31301ba3dc225ad01f252510f630c91f4886b02140658d3087df133c3df43ed8c321b720b6c51b014204bc0b641698dde3c6a0a1c4350ee61dac28f83cf0a660d7c3bd876502d20fba00cc5ff0fce10f44158019028620d4431414390560c54410801990560fb400c84b50a46149c2bd85691a9a050c32f4729833a3d7200cc019096b10f440340198fbe0fb442d801107da1bc426e8557086600642ff801f243e03ac40680c9096a02fc56d880a896b20340aa83ed197a202492e8145251510f621e87ff096a20d441044b5901a34dc3ea880d06160fb49458145096a0c2c78387de896b183c26e835706b60d64394872d0eea1f447b086c7096a19e47c78433087210fc746886710ca36d42928ab7078520de223817e906b363c1f6417d82aa05f220cc4470831208e19b8b008eef1b9419a90ec8bff4a341f6c3ed102915c628e8cde888b137454c43ed887a1ffc1f68dc70bfe202c21e87ff0bfe0fb4222880d1be642c430385710aef17ac21b84150c5115c6858860706560c5421b851110c215243c687990ee21d544818f65042e03148669069109e472442444458aee15c430d880d0fce10f42228777086e14442a4878d104645844104823886e14442a4878d0ee23d94062885320ba23da3bbd00b101911162bb85710c36208440684370a2210f453c860f088a15243c69195018a216482e884c888b1504406843706ae0d6437684151766326c650810b021211c457e84df07d644641e343ed8bfe1ddc40687d5088a150421e835706b211d44118697107e032441c8835107637cc1f68f3b108620dc3c9860f09be0f043d68f34907f208c425854108ea006400f80eb101a1f5422285770ae22c4436f861b161e183c4218869034a2c12411c84b0a8211d400c801f01d620343ea8445087a15dc2b485fd10aa208c42b8b0d088a20fc738841d060a42b241fc8390bd620fa42bc445019220e441f90b10c0e105473c48238ad215dc2fe854108ea2034222882317561bcc721484b8a8211d400c801f01d620343ea8445087a15dc2b8885710aa0c5430d884b019220e44218a79107d212e2b485770bfa1114586905d109521562b485770bfa215442c8835019217ac58648578a8211d400c801f01d6) (ReplayFast.packedGroup 6 0x3a745d0cba1050e0a2459b4ba196ae0a2c5f0434d8dce3b24178834c971b053c7a082b49713116c3164b6f96de2e246db82971dc92e267678b6f971a2e2413c827d04f62e845b7829d16353b965c68b6f050a2c6a76dc6891da314b48954ecf9d9e41ac673800d18c13b3e02290930ace0732764c06b0dad3ade13190889d5f14a426c8da09d2b11ac2fd840a9d2317ec29691329d1313742ac4e858a26407c2278eec9cf71b9c0358f1e87e3114c2f583f09cbf113c72f467d833235722e4c67d0b921a7a738c4dd0de22f52727c68f05c5390e15c88ca9c67148422980a30bd60fc47ad471b8a2a1c6c6554e2984f209f45f94bcd827a2ae41504bbf9c522efc60d827917992efe143827d177d38a66148bc10502304270dc14f065e3b82701ced90cdd36462908e7a99a740147278dbe999704c47088ccb1e7d318614a905e987f160c0fb8ca697a7113c4604b2f8c8a18e252ec52d081909b613686389077136426547b389be0f0a369c515231605aa1f8c4e909d638a41f8436d82b23bba099c4671d1102fe7c2813c80d702fc18f868b0d1e1424930806b029e2f4c837406b817e0c7c66986e71e66006467a926106da2cbc52e8c6100d620ec0ac85210cee49343c386d3099a04cc15880ed04be17343d9878d0f1e1d0c69e8d59096a0b123d9c9390f66254a597cc3f017d297605f8c3f19a602fc3738f3300320c7c93086151b5a0db4630806b1076056429085050cee13d4488890f122611ec22184cf21d23cec486878f1a7a35646bf869f0c7617945978a5c99eb1a2c6c486da99a702fc18f9200826702fc3738c3f026533460ac85212172399a663cafd212620f265bc4d51f0932860d981b504ad17367a585cc9937179411e4c8580123aba641c0bb0819214e22d885298ef2f8413d8bd69493113c663901e90a714842a48a850f1d1b3e31d84d320a91a8614e8e0285f717a432086a0817f02fc4848c6100d620ec0ac80bf05f624c43ca892f09b2148434686830a0a2a143c785490a8610cc22d844f12522204367892a8f2b133c2e642fb89ea137437285570d061a3c17e8c6100d620ec0ac80bf0d161a3433b85010a7a201c401879510a60bec2bf8cb70242386a3cac521027a24bc23d81312506384452489290e3232f4231874b12560f3c49642fb89ba13d43728557230a1a0c34782fd00d602fc42982fb033e11b44958ff30f290bee27a9185029e0bea5fdc131125d2d660058cd293af14847ad85eb01463b92428c4d910a520ee41d868f120d20ee05f883b0d1e246241dcc3f0d1e1fec373883b1e66006241dc9d718c220ec3f686e706364984347853d16b2248241dc83b10a2275e347892290a330fc41d80bf0d1e275c504833510a1214e08c86570cd9214605f868f10a62144351483b817e1a3c41d8cd113ad20ee2848c77037201ac33b868f18c2065c41d86430c762fec490483b8a421a743e1883b10fd31de34788cc98c31a3c63088b498d344a42a24c6198c201ac4598c6911821f743ef924d1e5222e445f84d30c864152634cc3f18c302fc45b4c3f86364804373868b0d0635343518cb52522197a5fdc6e71a592f8e68f85c686db136430a80190d16142427a853d1b121d641b68da694bb45ec207406b8d0601ac461478798d219c2369c4bf18d237da08cc5910b1e3682035c683017e24cc52e806b0d061b4c4ac81190f0d2d6628484f509b234b433a85a70eb10466341868f124a056440b88190a123ca49268955127a04c45ac88db248222347088cc902312d6626785151a7234f43c787b388aa15123c3c0bf0d0624ca369c6d30d06206440b86a286db158c28084f51f0a368400a811b06da3c12367c84b23f2369405d8e90875f13742ab413383420d4208cc5150f0d01ae3418914805b0464016813300d502fe05f868f0d060cdc17e8c38817f0ebc05f868f0d9e241c18388ca8d9f0c143728c3e875f1a3c341833705fa3644341868f066e0bf43678b990dca1b3c19b85092372068a17dc3311936068c650819e817f1a0c347833705fa02fc17d868b0d1a140429e87b3036e32dc849802302420ebc6428333034633d45fd84dd1c3215fa1d7c68b0d1a1a3c280853d0d9e31dc8378b5905120a146418be30cce16741d747b38d061a3c19b82fd017e1ecc3678c7718c209ec13c8b5917c6011409c811b05611ece19b82fb0f663b045fd47b39c661a0c347833705fa02fc3d9813d222a136433a83311e5d38ce341868f066e0bf405f8023002204e43d94cb589ba3104634c58f0ce92fee0d18cf50b1e31023d9cc6918ee09ec5af43af9a4e15fa17dc0bf0d061a3c19b82fd17f62e6205fccb50d061a3c19b82fd0d16142427a80bf03720ebc7218127212639c45c482fb1c6623347158d3d0e9e1ecc5d0827d068138ce29084d909ea4614093868f0a0a0c1c0aa816f1a7a1e3c4918e330a922e8c48d843308861b348294e43875e142405f81b9060a1a2c346868f09ea13647388da70cae1ecc18387fb08411ece32b83050d161a3434787e3084315fc0f0906e875f142405f81b9196a1a0c347833705fa19dc27a813d075e461458d87a5026223021d7c8d7060e248217dc8b5060e22b205fc0bf060a1a2c3479070817f0c1465a86830d1e0cdc17e84f5075e121c09e80bf1936068c0cf84dd0dca390c36d85572366)) (q (ReplayFast.packedGroup 6 0x5643468f05060e19dc5ee8d86942328444664b3f9bf6152a508c48707c2133c4d9878f1ab21dac69e89250bd640fc69c89d78916394225ec48707c2133c4d987990eaa12f43468745860e0cf2346ce8511b512f619b85410346247c24384cf0c32037c85184bd0a0a10cc21644bd81be409c30c83e113661e443b083370662428c33b85050d1a01ac21884bd09920d641bf838f072240c41588d8504ca19cc2da8745178e2de23a2c0d7021a018c1d28ee714211ba66988e268bc72c5c5a48555167d02e60748f7b197d01860a78bf501b6018405c8796805b1d140164551a19a379a2a7c333029e14f42348551037248b40c985030a1233ec6ce854f09951546199814f08d215542a88d9d24b61424924928086a70f6c2f1434f9f2a08ea174ccd724aa15fa0b4c169117d05fe18b916282d305a4374924306a505a60bf86e905d205a41a9417f8dd20d4c46b834f12aa22240bf894308a605544eb434f833a0c4447f82e70de20d3a2afc4630abd37e6173834a8dd31ba46fc83528dd30d4c374897b833625ea374c92112aa235c0bf8943203e1ee41a9836d1ffa22244ab819d06361ba41a8435386a622fa07bc0a301ed3cde825847486a70d4c8f18f368edb17ac229876c9e6f3cdc1a9817f1286359c0cb888912a62554256878f1a7a38ca79bc8d702aa25544a9817f1286147c1a9902d12ae19e447f82e7042e3cdc3c7844f1d5140b618a8353917e24841a9895286431b9c190500b832e402a809d0691b5e40d410c82651ee93c4e31d82a69dcf17ac2a54b35966a3b9a65ace61010105fe809817f20011bbe28285071e2505fe809817f196a1bbc8e28337068940661738f0e996b404c0bf91df061e1bc426e92190ce21e1c33a865f0fd615bc6d785c682ff05fc49045738b4e19d203dc6211865005e26e86a3196a005c2b981b3001e06c433a85c700f6080a806c06b0dce1b5a0bfd01320020cdc0bf8344985b0c3418b8c2c82ff40240bf500b863a0d2263fc20f20c505fe1f0900b02fe40344a9417f9112404c2928e7118fe4844219819b12ae235c4a5830d02fd404e1f0900b12a54036292921e98d3144c33f8c68a01715a445f500986363dc63738f7097f32fe416050038a2a360a7f9c1df0dba44f412391bc9f7b13d428284089f73056428a8fb1860e442a778c7191a7a33843c79198983f19fc80d4a2b9c4628aa432ccc90a8520fe198883f2036034415882a503821eda41fc33121c6406c089810d10ca0a94235926e901f1a041848ef08e7f02f412045698e7e15a44a1880f066214542a09149107e398421e91b911d6252c28484430dba1524303878f082a18ac6ac85b50b7235fc49c863b1f2120fe49788d710230c1c41f480f925e204440785150a82255c3408e230612235c197814f23720ad4778815d02be077c2a18d83004a24e405c88888e7f0d4c2b44735a45e1cfa1a9c353063e1b9c7648f9d05e223fa1a9c9571c46235c18e868102b21454915814f1cc20ac4444825f08b623fc2a4878d0f1e1d0c69e8d591f5a25547158de50d3a1a7c162809d013e17942f3820f042a406c11e8735122233f41a98289183d3eb6376831724ae2cdc1a54f8f8f1a1e3c3a18d3d005b35640164f71a0123b227b5d0d11b05088605983d902ca03441104f61817a414276dc2ef1db53bae8e484430ea73bac3a94b318b262cc27a5c43100313cde69e8d5902e21a7c04e90629b8b02f487a4ba7a4ea1f0a2b4c569117d2e962219194953317cc10d823e8ad315044908569174a2554656892f11ae48344ab90b1064e18644a584431d521e643aa88ff219a085c48891c911d641a47f780c5028a2a625d2c541195a1a5c49785410346235c1918ba52292255a5d2c3230a2a1e6c1858ba505da2e625d2cba7027a244458e833b17320a245d245699286248479b89551b8a05846b38de10ad2255c7028789868e1e222b4c9431b8a14542b44dc59b8a19e418a89569b8b3d2c3c78dc51d513d2e46b81550a2a34f46ac81710d3e027447f85e505ce3daa79bd1e3124115a66f085691f5e03142a491a712953716426845b088624e44448dc51295380e0d083488e4b02cc392468b8dce498436b86150c221a2c7014f2f89923a6a795c3fd04813ca60d092148ad3116c22188891296065c2b4432186423b2269fc3210dce34fa701cd851c053c0e26e86749bf31bbc7818d5c805b056465885211cce38ac6f28df900593c7e120823921d641fa72cc19d0ef91da630786790a3a17ac1e78e590ed21ee484f4e29861a3ef21b2c5251bb906ae0d583649a1706d40db8d0a98ff1bc41d74c6b8082467262fc2b9115d2fee5fd88b697c3350435b4115822a00dc08949b39366151a5ebcbe118be2f5c1438c6a97c338a45f0828118fd0b8634482e0961b2f3c56181f3185510a61ac835b08520062326c91d12422c3448d426b8d1209ac32686388a2f145c586464b8a561a1432586b898ef2d6400d800b0a563e1463b84d71e153c6e007802102764112782c53321393c0e59b8f0e9827307459e827b18253b3e2be8ecf00493bb613982b69d9f09cc31c419181ca064263bc52b09512d3e0988956966f0d1c17a83371d9d2cae5a78c77166d09fe5958eed167609fc6084eed850a09e459c4b2b97823eb45954ecfa4a60d125a5c00b16953a7601c81389b6f) (ReplayFast.packedGroup 6 0xcf23cac5f91f811dde2678ef68aa30ccc2a8474588be38ea39ac59707890ffe1998c64865b0cb40b082e287eb0fd41ff850a854b08ec635823e827708ec84c823e801f06dc0078021036204ec15247278c3200646c446ff82621b563218f188d4714f430882511b1236140ca86730a0616fc8c444b582b212d433f82c48d1b0c1c2e6c67f02b20cf43a6874f0e8634f46ac860c883704c432191c91b221d3a209c1311ed9051e3268146874713740a78333250a44043514147828e173436a84cf0a36151c1988df10e4e106c34684cf0a36151c3c78d3d02aa05b422d87910ec235643c68531066237c423d8fb91a7205c47ad87f90ffa1fec3ff89250256027404f891d0b921cd485184f50cee141434e874b0d3e18ec320863d091617943a2840d123611dc1c1841307461bfc03380068e6b181c30c841d123d1a3622d84cf0a36151c3c987ad0f221d843c78d591a7a1e3429883311be211ec46687e10fca1f8c3f388db0d1a056433f851915f6020c6bf85c911921d2c465809f0c76190431e848b0e6a18ac303874511a20e0c1d0474589be1c3c33947358b6a413433988c709be16e4468441b90ee223420d887e8e4f133c85886070c321c9c39a8155083a253c47e90cd0f2a243a39ac8db201e0efc465472790ee22340aa879510f6433443e46d5828e173419883370352222c46c86d512460c1c5bd46d582aa42c436a86070c32244c4a68e1123d61c622e6c147066e06e60d483351719051e0a381b903321dda2a5c5fb1be906e60dc814687d3035c79341b981da053c1998df11b8e0fa42a581b90b99098612f9293058906e6267851b0a8e1e4c3d683331be2053c88081b91032036c8a58e6100c21b8c4a788ef127a181c22187268373133c28d85470f1e356469e878d0e8614c4076847b201e06e4095812f0e8a056457d90c30cfe18f425a874b058a022439a82608e8b133c28d85470f261eb43ff8333029e440406d914b1cc2018437188e31236283c30387278b7218aa0dcc4cf0a36151c3c78d59199e34f4199814f02de123c6fd816b02a60d740dc869e8b9b03b40a783331be2371c1f4854b12b2248c2e6813112260ccc0a782b104ce099415a88151be2440429e833722962fd473080610a061424476893b231236747f985b90cd60bfc61945cd82b219fc28d80831e321c6437c86430e861f14489869f1202179415880bb2035152e28d8945128e247426785470cfe05643c6878f0e8634f46ac84b5211a0ac21f4cdc707d2133c28d85470f261eb43c78d3d066637c40a79101089e152c09889d7124a206448a8afb1206027415a80db03be1b8c3cb8607048e070464d86288a97133c28d85470f1e333c69e8083091e152c49243e99b8e0ccc6f8851b08f62564491815915ca10f44a641b9813a17940dc81950206102a04bc52f012d051e712864d066e068c1f4851b028e236c3f187e711a623642678547201e1e343c788cb0e8634f46ac83bf119a056433f808315f6430c34f8127013a18ec46485e5107d0efe86688c8828f0cdc2438147027a0efc17e8b1b026242d448343bfa1620efc30384cf23021e3c69e878d0ee20554076851b0fda34e40b887f30fea2434095812f2296243c221843522423a1a1dfc487027a055419b8959128a244c0988643201e173458d8d91096211ac181872702f202ec8704147877e21a426791810f321d540a387451249183625a82c2828f133c8c08331028e106e33f91d8828f0cdc0a382ff16f1051e48e914b123e110c3fc87fd0ffe0cc49008537099e46043c6847b0f1e35640aa851b0b9234f469c812f025605c43b880ed086a3a1c7698145028e1a7434f82b50562183425b85e504ca099c48d841b0ef645f47f9460d87023a5c20d80890c1a44fa434c923060e0cc45bd46db860e05540b78d3d19650efe0aa851b064e42c46b682632402395c25f81450daa133c8c08e870f1e031469e8d3902e2049c04e85af0c32184400c8d850226043433982a5077e21a236ad0cd12011936372848c8c4f11b493e44bd88960e82246c3310db6186400c92010d450fa671283e8886f113c31443e987d210dc2468d8f11b112361f48437091a363c4ac448d82aa12347088d8f066e068c480891305d62de2246c71f0f5a363c2f590b10c32181c812894c891317ac31343e9886e146c23d83e9119a236c46c81590dca2b9436a88d487d30fa437c87c5091220642464489a03e40fc31d84bc87d30fa420980190912123670689588913104c00c81550a3611ec57289230ff6472a1f4c1550a3611ec508817109120fa41f1848d123e112c813891a891b19fc78087b90d3d12260aa851b142205bc24684b109120f8424389d7207e1c9c3e18d570f02247c813864c94232564508894e891b055428d848d02e1284637286d58c3204cc28286d4891b0cc40aa851b08f6284481f87b90f862cfc3c083e509192cfe29b874b1e0219dc49186e50dad284631d8f59097b31044914437886e12f22a5cdfb02d60fac2a54437942210dc5a4848707c2133c4d9878f1a7a236c2f589d7167d2d2624383e1099e26cc3c78d3d02aa2d2448190cd1c2224525a4c48707c2133c4d9878f1a7a34e44ebcd590ed617ac4eb903e942342c430c84cf129e23f480790cd121d12f624383e1099e26cc3c7878d0ee2146c25e84371422))) (q (q (ReplayFast.packedGroup 6 0xad413281df2461050e0d781470422178c74684331aba149c26e86eb0a36121c19b8713033e1ba4313846724d22adc09e8777028604c40418b630e32408c6b88ffd0fd223520a1c917121a243c48586810c1e050a3bbc8cd12362474483815519951c4e37584870cfa223c43f830924d20cbc09e887d02622d822f1c211028e146c2f18609099e1b1437dc6fb06123bda37dc4cf0a3623341858ef68d8b133c28d892711ba0c1c77b460992462364913895a8bc708440d78147066e28440ae815f02a6053c19791010a36178c655878f1a7a05bc70881270d8a203c3ff89070caa0ad40ef80250c1223d2362c127029e0cbc8808821122e195415a81df004a2414304c2f703820a9a2f1c3371422054c19789231116256c184868101b60cf48e0874d0c0e1d0c161820f04b5173617b8ff6870f14b46d14211835e051c19b83870dd6357474688730b9a067c084810b0206121c09e82bd0d2e1d7c177821716be2c2c57b8ad3181a04c4097812b0422013404281ad0fea1bea2e6c3870b871a5c661875e877f04c42f14387890e0e1c1df882306460d8c44588770fda21f21dfc51b090e371c1918363077e04c4465891306161dda1dfc3370346121c2db83bf11b2232c4638cab1ae647222dbc30b0d890efe852813d162d0e1e19b8cad06d3121c191895b11ba1fb448b83638caa35f20d7c1af077e0d8c0a3851b08f62234492815912ba14d41848681238226fc19e86090c1e028c04f874d0e861d2c1c382c2835f0efc2e683630e2625dc1b4876f0cf214d428d847b02b20c248e090c1137e0cf4304860b0c1e18f4320809f0e9a1d0c3a581af06aa16da1b4c6310ede0da426e88cd123a398481490bd1c5e238c062891f0b86246a51fc8cd029e0ac45bc828f162d0da63b78487066e0da409e82fd167a04c44834369866e067c197814f056a078426e92851cc224742928a3f08d20da447a4a3f89ba21a42aa8a3e86d30ad40f082b104ce44043ca81df06d228fe471808112361164582436986d202f451f4b1d86d2471c8c449778e260efc1b187eb967e21fa389c713077e17341b181470fd625da51fc2b1056a099c13281e10f2a009405a836893f71e541b4497789ba051c19b819f124e05641b688dd12920c1c85f90bd12a123a60418d3d0e9e0cf418388dc8fd71fac20d89271e32190c48b47eb89ba053c1978e61250a440415882b504ce09940ef81e1124e0db44a489050a4a2e343ca87eb08d246ec1b4c40b081a0da475047eb91e2137429c893f010221a40348abd0aaa117c51f91888e270d8c0a3888e8e230c2c09886c48923435c857429f89220a7a2e1c44709a201a479e85b913f61c4a1dfc14706c617341df8487066e257444685c3027a245409883230e22067c46d830b16391c466f08e611f5e0314477894f12ee47222e1d0cd0ebd0efe2e183370fd61dbc31883bf0e22067c46588d3201e38bc26888d08e2319e428d8de11cc23ebc06287110c86403c3f2833f095e1f2c15c8ea50c1e23a2388c8e1121e111c3078ecb0e9a1c443d4834101f207e431543bf9ade0efa3f5c7eb10fa190c3f28d4f0e9e21dc8e48e6110f11fae6b7863110ed170e2438905219a245c80787e509a21d3c49f833d23920c144788d171b5e074c2e187ea97f302d405e8e7f1dc12f76074912c8fcb04c43f24b8d88b2111c49f87ef12a127460b083291e1917361b18337028e1bcc19b81a9170d106e098891686c727441b184dd08361734492815906122e346cb88da971b1a042c38199129e36d43f48bdd128d17362e68b8c97bb3c143e545cd861203b42e64b8d89ba146c5c6863111992e362c38199123e36d466f891c93a3051c4ae841b06c6051c076892724661a3446e4363828e0cdc379841b13a20d8c4ac89251956388c46d814f065e203a306c15314210d8e0768337171a32ac906878d0f1e1d0c69e8d591a8a0d8c31d85e50bd62f7433c8159061218325eec8cd0ffe24743fd88f5029e0cbc7308a1100c202ec15a84f70a0e19bc0f0840f178f16442e34b8d81da248c59fc3090b99284619791b893a3051c4ae814708360cdc37989d1141f068c5c349d181da053c197895b19561e343c787431a7a35644938dc3096921a63388d0f0ce9106e20d814712ba274443449d782a21edc68690ce93a30c8c18581550d8a366409881451ada2452434c8690836473446d49cf9a923cfa20dc8690bc2283c31891cd139e231c4e8841b119527468e683be939f473428d893b139e234c8078cdf09a2235472088d0939f0c8c8e690a51276273c2f58cdf13ae274410b80df20d1283e0a38869239a178426e88dd02aa283c6da8a11167e2d26191833703a63fbc6d78b792402052c18182cb20d203447bb8f75223d28468668603129217ac5c04a0fa39a23740aa8a0f14222cfe48b88f11c222c6e6ed91c8942343344824a0f8646178485281d31fde48040a5893b129217ac4eb821720d203fc88f8f7693af0cdc1818603186924ee1918daf04e23fbc0a5920119e6074c852852508da08843928f2d1eea082c1018ed9037a39741eb840890d3051c43443e9842e058406d83290ffa17d412a82df04b605341f485af19ad21c66e3813d10e121a66e38337034620fe3798b868ffb058419491b68fe701ac6ce47e78a5a152c17c86b88fcb190c6c847e197f2) (ReplayFast.packedGroup 6 0x116423f852310c6245c40d881f09ba1d343a787711a7a35646c889bf02d637ec0b7869f0c76161431f80a1013e055c2f38dbf196e005408d84cb10b60dfc1ca8951082e168c0638e6a90cf34a488a86b890473ab444740b98a463aec194929108fe058475684dd0a7e36fc65b8f8702360b8c05c89b319ae38641c58d270b65203e42d8bb68d73137465e846906ce3694323866522ba2b4a306cead12ad0fa6030814310460fa419b8a150c1a14544448569014612b43c78d3d15f62482306c60d066e06a44a984d90a56194c7c2832f1edd183634b886b101e254a1f4c82307d201840a186b90c1a136419b81a9029e0cbc7b78d7710cd1ae635c860c8c13182467349cf86120ae4636471389b2196c907460d866e22244a985690c1a4962274cecb0e9a47221f4c0610286208c27483e90e251f9e4e787e6942b1294761804706ae203c5854713911239dc3898a3b142e056492c44e980c2208c50a8b5f171a223c19b81a909d20cdc17e89171cc22dba274c14f0a7e40cc27489492062485c09b8210971b2d7c4ad4a3d9b561c9a50ac82300c2050c4448b5f0e2628ec51e8a17014611449398ea887e315a40518515095a1e3c69e8afb02e20fc450a4b5f866e01840dc482380c2208a58dcd2715a711fc431852919ae473a274c0a30a3e1364256925f0f1e049c69e876b1ab23d6c27484eb19520d74253863b0d3a25724dfc47f09d20f34542850a936733642d684ca90b7377488d8cd686df0dbc253474781460fc47774061a4660182160c3090a2a1a049058082805b3e3c9059271005a1f2a030c14300c2371c160874707d3216c2528ec3008e37541f4485b89b2128c407cec3094a194c29584d908fe14fc0a792230ce638648188591076e1f1c2bf85c71caa216c1eb828f1d4e0acc0af8fc48e8f0b0456982c10d731b0419b89fc87c7194c7c242c19b8e254c4908569029e0cbc28f83090d02482c57d83e102b214d440782b11366152412f84ab07c61d1c16046a38cb6395408c8672877f11fc8758cf880c348cc03081430d462c6c1df46b58ca614ac23f853f02c21a244df86b90d6a0bbc67b84a09637255c2528ec3008e194c26c847f0a7e053c3398e19076e164475985c6961737545084ad3866e053c26c80db065e28442fa84f710cf3e1467382b0877f018443386a302860efc26c895b12922574436c44f10da15224fec6f31a5d21b63c78d3d0ed6356458543bf8e2628f451d844f0bd615243c78d3d1ab21a7c6fd83bf169e28121dfc713147627f47428a1710da0cdc1df46a39cee0cdc56986a3066601ac36e814f220214fc81984d901b628446c585f509ee3e1219dc74f06751a8e26c80db066a10f400c814f22021b8c1ff82b10c2a099c3514b0ba07e18ec57bc5eb15ee1a7a582c42b00312bde7288dfb06ba32e2569c061028627bc4a18dc713ff2554742892093df050c4a944378bd610da030c44500c1273e252865309b211fc7c2911502361f1c70c866c937f14fc0b08689244121966948d7b1b4909560d981b504a901860a1886500c1253626c86531b2921964a683e11cee1c4c2529171024e256c493893f0a2a21940414977829e08424a6c52d07c214fc19b91fd02c21a24389847f0ca6129476184d908063b747c2811b0ff91f8628a854709a624fa3bbc52910c63d7c26c847f1a520d9c11291150afe344c74746cf824e18ec8a1422588d6457a030cdc707c2050c19b82250e2613647af852912b6249c4ae881d02b21ddc508832f00c2057449f86cf1f091dde28a92170cb6049c6d2864f82de219449f422587c2050c3bb864f01b614a426c83350bea452c00c83e90a12057c36e8611044a1f847c2890ba402362a3f0c4d908fe1f823fad18907fd193e29484d90176036c19a85f52296006419b89770a12057c36e894d066a1b7443184d908fe02ec8a5801901b614fc90b865b0fea242c75781b5029a3624265864f00aa0a3c149811107f609024bbd14b00320cd406d8337236e05344bb86dd1942096c035821924c525de19a8337236e053406d88730a52136423f80bb0bea452c00c853f0d9a142c1ec890b129b0bf47c290911b15242e8a58019242e1fd40da8de290e70cd46978ec88feb136423f833522961f8606d92170cb604dc6d28255003214fc0d98e7f23111dde2b489528e2715a451d47118a36273a37dc0191eed14ce2998ee8853f0a7c15046c58892385a304d18901d217d22f7c67923050fa619b8a10877f0ca486582eb036e0fa2135c26b0caa14b476e85ef0b7a19ca1b4c5ad19b106be0ac868106121f820a3c08313b9050e0a180ed035e051c28d8487066e0da46ae8e8d033e10cc934813d0b86398430483bf120e056418491c1137e183c051890f08be2432304c51b122e106c49388f11636020a1b4c143035e051c38987770c120da437d86c486d3133c243813d01da0cdc0d4851b1dee0da418588cb02622c5a304c1470c1223641b4871112251dde3898143028e146c19b87770fea133c655878f1a7a3bdc50881531c22241c18489168feb051c0a1877701da0cdc8d6895b124636e44a6477781da208a389c1af028e1c4c3bb86c50c121bee267851b0df518260a386088d8b1b144ad4777890e0d8e19183628e2706bc0a180ed066e06a47308b7905ee07222f1c9ef239227fa108c32f0562)) (q (ReplayFast.packedGroup 6 0x145403585850e090fb627583f11f7214540358ecd00d614547b5830507da247a1f8c155064e136403583f10f4113ae03590a309b215dc30c80190fa622146c584ea87bf0f7c46d88770d1a14546c1860d0f1e18ec6ac8d7f11991a3603585150b0b42c430384d91b06116c3c987ad0c560fc62da86b50ce5025e003800f012e0cdc15bc1a5107d025e030806b0286001c0078953066e069404b82b710d621bc85186191b1628e48f6844716f90ade0a18007001e018446c809712a60cdc0d285850a421d1c85883270c32006448584eb1289025e007888a80c3001c0078143012e0cdc0d282b70de634bc5d188890ad20fc41758060856f1b340aa8753056e1a347dc89248d1b055434684d90cb619cc2da83310f4314546c1845b10a61e4c6c986dc8d1b0adc346887e8ea71d4c44443df87be279a366c8db07be21dc15b833109b2196c33985b50a2a360c22d87930f5a18ac30386dd10a6056446643df8a2a22243a38568812f050c19b80970de634bc4a9409792b2025c0a189530cb6136429083310f420c1c1ef86dd09ea369c09386da87bf0cc49008d2f0cb6186436680191d3e0f7c0a291868f430adc49147778c7633c23b7c64701711d4e92c85688b87006429d90328aef145443644e781764512244c21b04b10f7e15a853d09b211fc30c8d8b0e4e45048c443a38c4a3a043d584e71b61003e0038337034620fc003833703460e8c00784890aee170c1ef8705866e0bf485a892487bf003c1d1806b07be1ad632386570cf70cc438290a287bf003c1d18007091215dc2e1833705fa068c26c83df066213ac5cc83071239170e19b81a30d6a205c40c90b11b16206448a85150cf62d2422785c311dd1ad619b81a30d6a191c32b8549864e1522382d2010e4d1ad626c83df0d6a19ee85884eb0c32202c5a4867a8d6b13ac48643df8a2a0f7a33dc51512823bac47345c38ea647222bbc48911b615dc035853d0c1a18ec32388cd1d0a41542e188d28c1b233474288d309d701ac851861900321364294911309d515de85883270c32006448590b10c320064303882b09d6234c2bb88d48b871ddc2d1c4d311a1122619b81a311b212242c2c33705fa42d4491448992b2236419b81a3064e122432386570a93480405c4489905642c40aa861900322d2427590b11056181c193852109b219cc90085b501721644253812702de1c7c69e87ad0e9e122450191c913ed13ae03588632286445486344178c8e195c05c43df889e15243c78d3d0ed6356457b43a3801e0cdc4fe800707461454007841702aa0adc1ef8fb112490f7e00780070746105c15b84d90cb619cc076833124021a340aa85150ffe13a43c78d3d150a0f7c69c44e98a92213422790f11235105e15b88db0cb6233474288d307d3369490b88d1024e468c42643df824e3a7c2538591218d0e8e0078097066e27f44ac82b701da1a3449142b78cb613643398263064e42c41579201022a091c08c84f71c9d045680e80b98e4e42c204bc00711b1003e0a1800f000e27bc2b489ff066e068c46b8955066e483404b86f3140a2d3c4384097a162181c193806b0a7a05542b483e10a2a113c2f585490f1e1e4c69e8d590f5a05c481f8625013a18ec2da852f0ce62de425d84df20f60b3428580972136044a007c143001e27bc4ff8568801f050c003833712a615a400786f3017101861f0860300c102e61f090cd0c06068c030cbb10bd6240a007c143000e254c2b483e104c60cdc85883271bb2068c72b920102a216bc34786110c32091c128801905c63614686901d001e11c408a400f89be003c33985bf1b11001e0a1833700c20fa400380b9025b04b476186530dd63bec2938e8d0a7e49a40a78cdd10a205ac1d38cd282d7194c43187e6825b1bac35a40b98b8639dc3758e8d0a7e053c730832f12ae248418484dd152e132c6b08ad50e0a0ef433a4007828601841f48007017205ac19b812d25223984197815705fa257449288ef139e24520d7c47f23e105ae1f480b902860184003816b025a4a4400384dd1cc2055c0d782b7067f0c2487d8cb2856f19e4197814f0a42148c23f853f120e238c3b782b9123a0cfc31d8cb71f0e36942fa82b701d246220d7c92711e2245c8cb91c882d70fa409680610fd6223a0abc14f065e440432d8977026e36fa096c6e510e502e60a1806107d2001c05c814f065e0ac412f81af124102e60a183e90746255a04cd29110cd001e0038d6f0131028649b8eca8133053c19291011bc24a44291847f02c2137429f83371f5e398407080a1077e04b475d8e4519ae35a4285830301320f7c05c82e30aea09bc3508e1b1ef208f2096c47f09ba2eda050cfaf029e0c94880929108fe058426e853f0d722eda003c889000e02844a1876f12a902864aa8889000e02843f78d6f129624442238e611bc223ac06284e881430284094c45f07aa0ca40748f2f08550286444893908b2252c30783811bc2398406288eb0b721c0a003c60d10463ab46b7895d0a423ab448b881d1036207c291929108fe058426e853f0e8e252443186b9127e11640ab874d0e9e02843b88d3d1ab226fc0938129025a36fc31d86470d361a7456985e90bce13ac33b867b0b4605c41b287a1013e254400380c71d2d055e29f8161103a0cf4182814f101d0286948881d0a421d1c4a486b9127e) (ReplayFast.packedGroup 6 0x3984197814f014240a47b780c501d212f449640a188fe001c47284dd0a720db4495886310ca24a42dc84591c3e0ba204cc32301320b9c378834a8133001c46784dd000e47346f08faf02c2053c9428933121224d4062892d0cf202644978d6b0fca12bc3e5860f0d850266003892d1102200c66e837f01321ee46a2863b02c609ac4954099800e24b444085390ee242ac4958099014112f629085230c0a32dc219863b11bd12de5d98168896717ac49544a392ba223c3b68948891b05240ae91b689133c2c120445f8c1e2e9221dc32320d10fc62148f7c87db02ec74a432d8d1e0cb21efc029187d0e0e1978bf486e305a44cf436384aa34221abc35507050d062b18d1e867f0c9c84b433b861a12ca170cc3d160509ae05182e082c7148c65b8163029609aa176c5211a6a399c4ee42e986c63242170c43b1d690b6e1498dbe858304dc404426b8a46135423f853906e23e1c16d41cf905602e206cc46d0a4611fc1ea836501b2058c39290df1a1905ae29d911a828f3de47c9823c812f0d641ad8f4a801f33d436b4007800e003c04b826b02d6194c0a384dd0582073c18581550a4623bc2db91c3202e0cf46cc81270c0e183c062874d0ea212c425b84b91fe2253c6b8876106ba0b843648cc11ce90b865f58809127a251c2dc84bc839f0b040a38653066e073c9138924839f0c8c90081ce85831934329895c828736fc802804709ba050a0b5c00f012e36fc0938007188209ac0a382c10b6e36fc2918cb7023640140238dd5222a13747c3929108fe14e419b82e105b625746df9005008e4a4429184dd0a721bac746816b24890b6e41583231aca0b6a170c52310a21bac4ae42c1801e025c1358007028e0b041748dbe858349a4620895c84d7001c00780970582196c32681470c76353c1358fe31a9e14840aa82e1122e249c3a490fb04f60cea170c2e1124d09ae19192010cb619340a3863b1a9e191c290869702aa148c19b81cf0d4209ac3a78d3d1ab205c434d809d0bca42dc482426b922e472447841cf8646191c32d92910a46137429c81d319e60bb47f8833f04d60d5c0e7820484d716f41358eb2867f074c29184dd19c6012410142ed9fde052c0e9865b0a46137409c8ce320b10b0604b800f000e051c6df812705c2051c0aa85211b7e049c0b78d3d0e9e18c4802804718824a4429184dd058232dc7c3811b1fda36ec2f142c18c6219cc08c89270646480416042e18a421b6a0a3c14705c2194c46d42e189ba0cdc6df9005008e050c37588da85b7335c16d857e828f148c1708851066e1ba40ba819f0f9211b4669863b028e042c24688dd1a8a1f0c3908d190206148434b929105da054c0b781271fe233b4586872f118d0bb617683df18550bb626e86750c8e148c29c81d31092080c76c87590912073a170c7e30dca0b84948852309ba0cdc176833f0c76191c3328d450f8a1d5419e8341060a0f7c0e9906f07da3fc41f88357039e3c821abc1d306ae082a1f8cce3009208221f6cb591e5a338c022820887bf390c46343638aaa322a1abc3231fde3cb481b80d11d62067c1da8604867f0b8434b852309ba0cdc6df9005196e3e1c08d8fed19fa36ec17e833f033e3ce4465433f81da2cfc46642ed8dca2372170c2e103664804182833d20721d3c87d883285c30cdc170819f0c0a196c80284dd0ce636fc09b8e6908be148c08c812725220b04176833f0cf20cdc0cf89d91c7e28fa176c52111d22772170c4dd0a46196c6df929111ba196c339811901da2cfc32d8137119a0b06415832320723adc0f08d0d00c109ae6868ad28393344c35c41478cb636fc09b900509ba0cdc0a1c1750f92067c3138e690cdd025e00784dd000e050c04b86eb1aba3a342938337033e1ba431384671286235c3708957061624e44a583811aaa3b1c3bc84b90e5a3c1a04bc143000e003c46b864d12aa18c44ab400f801e001c0a18097028e09ac0e442b7876e2f8a135c26b094a44547618357008e2d643db86530a2a253409382c1056e34e469e874f0f1e47242a384e9096234cc1858fef11e10ade25281270ca614ac26c8f87222a3b0c1ab804716b21edc1608dd508fe241c34888f305de3b6c65d82e11e1618046578d170b7639144708fe71fa109ae25291151d860d5c0238b590f6e194c29584d91f0e25340938dbb056d07260a384a511b2253409385b712b5051e46b89531c4a145419b81a312ae0c2c791892111fe0bbc8794097866e195404b85151c4a0d8c26c852b094a3b0c33984a30232049c09b8135028e09ac15b81550582249c1858d750ff619dc274878d039244747fc916105ee3b440628607123e39a47be42c18a2a3bc404142b785822372135c65505da098c1f68dfc828f129409b812709b21954339852b0232128c76185151a2e3acc2de82b704d6051c0aa83df1e4623d21efc5150c9d051e26c84a3094a049c0a382c185822332135c65505da098c70e826a828f14543f088410f1e09ac69e814686c7025c712851511ae255c79183631241025e712809707be23621f6c65504c63b7476d82a10be23c2c0d885bb1ba50f7e4ad84a505d3049c2db42b785ee173476881b70f8d025e71289e5147605541858d99244e05146de8a1280c3098c81c832303660ba2007c007001e050c0308097066e0adc19b81a507be05543a983ed111a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc17e87ab0f0e001c46287cd800e15c47d788bc8f57001c3c388ad0f43001c46285b7061637a23c3c00711751dae1ae876b1ab239422dbc5eb0b6d1df61958e4e8ea3001c1ef4731888e46921efc6eb1185043e06d810e873f03d456c4029805207dc1cf873107bd1b6e36d87508ed304d4681435b86b620b2007c619003206d40074753a08a36123a8cc8b159e0e74643474f8f8e18e465745ef945e17ba3a4c74915d10d6e003885e829305248d7435986b20d6c5824749960e03c4618473d95762ba407a8c308e6b0e6c01a472d8b2a46fa0fccc33183a07e455d46cd8d9a2aea392c1051ecd1b363668c308e431a0c7b44711872e11e2382c03b20bd1bfe0f486ba8cbb33f432e8ed68dd3136426f87168dc313d439e41e989ea3afa0f3c1e7156a30020f3c1e703d22ee45ec41e7955a079c56246db8db632241cf8acc8db70e641cd8ad08daf1b5c5f38aad03f22f6236bc6d703e607d456846d798e207dc56246d588fe20ea007c24b001d1b360798b068d9319a426546c38a7e48a235cce7f03291ad601d8fe8815f1edc15940ab80820124207400181560004057405781d6340402b80ea8d232a54548848b148d11ce1cb847286f30e5c1bc468f8c8e34b2327c05303fe193a346c121099519de01480a507bd197e7d18f9a8c9f00dc0838fd8814f03d41f380a68c630404758460d87320f9c2c080a68c0317f48fd87348be3445c4d2455f89b6157a2f7ca311466112c51a45e391a201a446345df9a46142a2e6c99713220c344d245b78a3a45322c2ca2d061a0c2c50545779e221d7a29bc5df0d29147e003851f0a42288a275c6811e0a1f2c71444a3a03e3ff43dc44938a42476a1f2c1391baa421a1b9c8cb1ad6236a0e4c11f1f41058e7fe88a0825b2cdc6ae40d99f0e3e140a582b081330364480809901b207244ad8913025a248c0b189588393026406c81c912b60b9c18790ef02aa2054489812d12b214841b984eb02d2136410b8f8305b209bc7c3863b1a8a1f0c390816f02e2049c04e8c731d1601244304163861a058a1b9c17706c706848b341c981b209aa0b1c7a31ffa43543dc82831a89036604c80d91f5a357474686eb0a4e05540bb80071212050c374819f125e2fec494846d0e2224aa06cc09902c6036400381c9120623cc1b18169068a35ac26880c086c71bc426e81551cb221ec338863b1a8a1f0c3908f5b11f639c40f8c41911f9072637884dd039205a409e81f1122a12dc09882e7124a19c43c3830d0cbe2d8431a83431656400411882331dae251c56f8b6907d62d8a0f8c1690de213740aa84eb0ce218ec6a287b91ffa406448341c98de2055472c81c9111a4064492830d1ffa1c647ad89471ce220dc4a741c99cb21bc42a381c9203221fa0e4c5470de213740aa81c90ce219d431d86471a8a1f0c3908f5b062e24748379071243205ca0e4c6f12031058e48b809901b21bc426e895d120a058c447819d1cb236d47ae8169027a2d3c811864316d63bf45b1416392ba1bc40e48169169e12dc3218f1902c5072607686f109ba128c90c86710cea191c18b8f0f05ce41c483781738b5621a20b1c2e7124d03660038909000e23dc2bb81550a6e05dc00389330a4219e406c8163125e2fec23d8d6b0c8613446a289290f721f0c65e874b0e421e04495817307ca124a0b1c0070a4605d43e486e9033e119c236816281b315dc00389330cf2148426e81550a6e161444080d9125e11ec6b58643095e13446a289290f7235c43a58ea5079a183c69d892c81b3001c49980d90a8e24620b1c929125646ac49640d9800e13744998585110219e4290880702aa036449585eb05d21a7c49687c30e4205bc191821701be049c6df8e790c8e0d8a06cc0071006201c29c80bb01b224b40b181c912510366431846d0a4611fc26e853901b20f542848cd70812216c1c783731fe9058e05d846d0a46001c4018807087e058c49d86650c8e1a8447281f1216e07843ca45858a4205540bb800701da10643a3819f125a42f44954577800e24d22a3cffd232513ae3218dd11c21106620c860f1e2a215425c87750f9a3a920a1c6eb0ca6050a274c653027912f604e8c7e85eb0d1c6bc8d771ede20347c242ed88fe2c6a174c4390ed102861388e3081330264050812d800e24c448989010dda0bd409640a18d2e1d7c37584dd01420bd490988cb025b45ac25b40a19d1a1bac26e8539000e242449a88cf0cfa22046618919029e04b40ac8681125e04f45fd8e1108f6146c5258719099639844728d61154601a4494846308d224b4299892a8133026448080991206001c47b8905119223cc0cd877d018217bc0b4409981320284135892312b2244c46c82e90dfe05a2174d22b11163984476881312b2248c40a82e90a520db44a242e989b20c740a782b503c20ac45ef922b1cc214fc0d78f870cae191c673857f0d4205747b7821b19ee2c341a3813a8143026446c8099064609ac1738fdd042e0b647c18d0b0dde3ebc0b0814f13a2006448985010d2602840b4813d02622cf2135c0071261028626c8f870cae372469384cb0b5a416a04cc09909ba02843788d4d24ae19d431d819d033616d443b88cd11b6237466882ed01461f0446987ad1ce2235430791788143001c46782fd000e24644998909126a02844978bfb0da9028691980071102) (ReplayFast.packedGroup 6 0x14942ad819f003214e40a7808b05f224641ef892f09a21eec3d743df90c6194c36a83df0a9510d629284dd0ab6067c65e80071cc222e443a80811c2a22ba1efc7c70b5219b215dc54101310a3e18491c083230604002852509ba156c0cf855708662f5465e854105fa026445e88c51172183c1c08de1018a398438185b9115d060600284dd0a4a156c0cf817d89ba0014099c14f0e3a19c2094c2f10131022e00391c511ed01967ed825a80ab185c75e405180a2015466e4005800a48cc032808b00cf001c4564005800a1b9437586f105fa022c0038065118622b446281290f9a22ea002c6eb0dca022c0038065115a35bc0458007118a019445688c30de2001417f8cb50116001c43a8065115a1374002814f00ce22ec2b888bd08c61d4471a4067800e1f7c3ee80668117022c37888b70a8210d403286f1119e35bc3788065119e1a5c17f92330de2220440188070a4200143a3892b00cf053c292832f0422398415882b5006e020413381e108d227ea032c6e500ce05f403280070de200141ef88c50d2e0c2c26e830305fa04cc07f905d0c0e470a099c007118a19e46da88bb0ae216dc45e87b908ce35c474486c709e604ca0bec065000e05f417588b082fb019400387e11189019e03281770de2067c37584dd000e230c46288750f4234dc45d90bd1179019637586f100ca12e445b406580ca1bc416140658de222dc37880650dca1bc449a86f111021bc449986f100cd01960bb80ed033e01943a286e509ba1732032c17701da067c372893502aa05dc36084dd0322106449690bd00c9055e59d8c2905162f02099c607026504be0ad84ea80cb246449a893300ca233a002c28f000a151a04fd047055d00163788005051e1b94375809f088a161c499409f800a1b942a080990dd61bc414788cf126a24cc1618067923205f4032cffd12561ee42db4005851e1bc445b86f1051e22042a086e5013200146b78584800b161437885410dca026413b86eb000a0a3c499893512320aec50687e30e8206042aa877f09ba4a140328157125d019626e86730b6a149429a88051002053c247812f0256019c4948d1711ca01942238cc5125901962578de5013e1bd40328abc895f11ec0ac85350a421c6438f86f90f5a1f14315862d1cce172430585e90c7a1582033c45900cd123e23d81590a6a148478c8e2b091e18f432087190df212bc6b887c51d4a172430585608eff053c38ec2911ab5019e095812f0ce616d438e8de5013e1bd40338abc8e3b134423d81590a421c6438e86f90ec21f1473385c90c7a19042458e5b0ac1123e23d81590a6a148471587190e3a1be43a5877f0f8a0f3424790e7229906062928541013213740c047458dd6268a2e6c9a5132217347fe88370f7226742db90bd1335161614786f10e8a22da0c8c155145a161450588371ffa289c38c90bd03211d16378819f0dd61bc414789330dca1bc414784dd0a4224d446788810e8e05544958419217a24b2395caa516fe07dc5b646bf810e33ba259c4b312650c36492830d11b50016002828f0a8f1bc445b4005800a12e62a084358dca02620c8cf5b1445058e1978f6f03210016002828f01171bc43758932800b1bc40458005051e1b940b18445126a233c161817d81da148429283e10d2e0bfc48c80bb1ffa151c3dc892f229a05f42f2874512590b0e17588f682fb201440089190f460c347fe8e29025e04ac38c87cf1bca1cac21a817c82c71374372808b000a1494147816303033a2485e8433126a220449688f705d624640ac81810832233a0c0c60f029e3c243d487b91a8a18ec79a867282c70a3c2aa8881033e137434b8d6f250a0bfc0b1892908b22b1c0348e6111c9058e401814f065e08447f080bd03820dac025408b851e22da002c7d3051e1bc4372892b116e24d42db87b919c21d0c6b8816311ee03b413b82eb123219e40aa830d1c5232c473e86c7058612e433081810116346c00286be82c716dc3dc852111ee0bac3a381628fa70a3c37886e50fa6233c2c3c587126a24ac2b8892c8fa71bc414787d30fc71484495874711011f4e26e86e50de225944cd89a50fa6225a3c3c333029e09442fa8ff28ea3114c53f428f8ea2001c3728787051e231434b83370fc60bf41818445017611b42f08007116622b449d88af02220ae406f8d5f0fcb183c45e47e3888a001c3f182630646348472588ad23a222f2147c6e50bc60a3c3c384dd000e0cdc0cf90bd115a21d469b88bc851f1d44147878702530cdc34b82fd1ace155426e92850606149429c8129064a053c8808161014238c415a826f03c22fe43ca8b1c851f1b9414785e3800e2312147c7510f0e0a3c3f28007066e0c8c852819f1c5e2a945bd830b0bc622423f2c7510f0e0a3c3f1c007115a1f8691388b4851f35bc19b869705fe1374942814f20620cbc7308211056a0ac405e81c103c20a3c148804b0ce60dac5e347878dca1d4434b8007066e1e1c19d82fd0606473446287ab800e22ec2db87b91ae215c433c8007115a22f418580df22121b1a19dc0072466231400388bb0cf216dc2b887b91ab235c400388ad117a0c2c23380df0d8e0cec303826306463484217433b800e0cec45a47878dca1d443c387ab09ba001c46288bb10ea1f4e2f585b708a61f043d6862d0b6a0cbc0a78d530ce51e1e37287510d2e)) (q (ReplayFast.packedGroup 6 0x16404580070259022e17282f111e9016615d86790a2600440028059066e001c18486f31ed634bc43a88bf099e292445d808b0fd21b1c89788bc8117144c3e587cf1ab2367c69a85430c76030c45c40598576144c79180590322233a02cc2bb029e022c1788319056a0b0c6bb81931a56063c0628059026605a4655878d245603a4449873112f10b0e178834724c9063e0a78319056a0bc48188513000a35dc0c9818f1a560164283813302d2133c6558a490f1e34f46ac87f111f637948a6922b042203a404e85e50ec904ce81885c30e25022e15d8011000a1bcc45b8d2f0cf2144c29881590efe2004099892f0cde133426f847b195616d45249055055e24a43c6878f0f22190431e848b08aa1d2c6ac8761074237fc2e4808a857700442f1801105760bc448242bb802224d2157d1a32175027e49583391251004604f8011051b001c12ac0051181027e008809f0183001c458409f8022001c04f88c305d6001c45a8007102222b204fc011066e027c060412997a622ea04fc00500220cdc0dc8011000e04a40088007118619fc28980db066a095421e80190bea027c1c183ff0dc614240f081df0c22091c157828d01ae08f42f2858d0d3e19cc3e184cd228d0a360e1828d1b5615fa08ac0b90c920452008c01106361b9c69782f1068a0d42008c005002224c2148c5131925027e19892010cb20a4404f82ae80230044096c2c3123100464998011057614c42898801100e200c45b88e5119e0564096892f08f6133c8c88cab149218ec320863d0f1a1e3c3c88f011a7a35643b08e2b1bca17242458089030224a426f86730b7e45f4157418188aa16e41ab83a0825b056440188070cb60c340c0892d09b20cc430c90a30e1e2a143c7812c857700140a7833307fe3d040d49101057a0bfc21e8a1101b612340ef80190a121b8c06b82bb1d8207c4308824703820a443c3823d0bca47ec33984cd09be286c634801713450ce680185451102110c6e5892c863f136433641818a2606047a18c028303110c28984d30a860e04524879112561d840ba401180220c6c90081808023004486283311b5e12fc1488672861b196c72642bb8f2e009406781a91a550abe33d81f18c923a7a008c01106624802008d0a50b8217142de82ff03a640d419882af04ce19ec3938dad1cc60044318842883031b9c799831f00321a2a0bac4d91ca63aba096d0bb09a624a2094c8b102330bac45a40c986aa11f40be40c18aa20bfa045c08906ad020609b84d706dd018628e8ae4802f001c49940058c9a1504045809902320e5c0308005019205d40b48017010204a417881810c0603041af895d0bd6326208cc08b0a820264030812d01930aec04540c18102005c4a4408b918a02062a08081013207c40458061002e00141788119030205a40648f5701810aee2a080990193018419b80c883e30aec040412d85e20302094c12d00c1028e3ec8986810300140309257010201840ce8874810300140309257011602040308017166e07c445c88ad117611342db85eb0f723ff445a82e70c064102045c0a30116001403087290a8204a443d40a381160014030872910e9022e04580a30eda022c15dc061002e150404c82f111f5032617881190689028e0458017000a028c6ae855f01920aec91f894e857702040518d5d11b503266ae89468147022c00280610e52020426e8017166e0d0c4a388db0ebe028c229923f05ce253c18684910712118c7cc8af88117022c06486790102018400b8005115a114c2db85eb0f7249ac7fe88bd116a118c93d8c9e819314d40408061002e001445d81f123ee05d49088d5d0abe10cc0b4850d12d226f423d83cf0192183c7b2877512060b9c0b9899502b613b20f8c061166e230a0bec67f02b21d2a097c069117102064bd806180c2020493482ba8233196c097811881030184003893500c2150404080988233196c26e8017000a148c72a81190cdd04be00287c9200a0ecc337408189ba0014338863b1a5e14d400b80610a3e001c0be80811266233c497892b0cf2055423d8d350f721f0c299874b0f0224b41e685171a7624a2040c0070fc624ca030c8c5116e01840408e8d08ce001433e852723661374002801702862adc00b88bb000a22b445c88bd117e0c2c1af812f192e0c8c45a4061918a22dc040806105fa005c19d88c280c3005c04081f100c20c0c3d588c285c70c8c171406189ba0014040801705d615dc3018d2f00c22adc19d89af193101862f084dd0ce2192432c8675236616ec27b806083e348cc040c8c5010222da0cdc127094a2fea040c87503363574746800503e2067c45a83091b7222f4231832f1cc222e4457808100d22b5217cc5171e7e0a2419c41f18d2e0bbc3af419b90ea231404588c309ba001422985b70bd61f043d68d8d0c59060677e8d430cdd05ce33c86811329022e45d8017800a005c26e8626802f14940028cbd0a8213742ab8bd50ab60064045819b166e0d0c00b818110ea0264338829102e506060028019002e10cc26e854103020be404c82e505e20f7c482815503e10f7e4ae8925166a253a17cc5410132064617888c8830322b446288bd0302230a0b9c675055e36bc0b941818c1e448c20c87b909ca38b2045c0050a4a13742ad8557033e153c00284dd17aa06040c88435121232f44948803116e) (ReplayFast.packedGroup 6 0x249433c8cab0f1e356469e878d1ae2145430784430f3e2eec752808d06aa0f44331866105f600243fc88cd01961e14385812b1f7e3a0c01880a885db004400382c5868a413a045c95d0012022a135c0110a2a09ac157426199561e3c6ac8d3d0f1a1d0c267800904c2022c4ae426182b219fc1578e67024e18ec13082a283a3247c0dcccab0f1a002446a8ffd12a104c60988ee2825704ac87c41af80223d820d6c47f0ca63b0c1db867282c706dc0d882a081ef0d3c12040c98a8611542dc90fe81072f445c540618c3a312a004c0830a82018400481b88107001c004893500c20024003888120061e3c69e8807100603242a081a90a2a359c48c83d301061a04497812703360f7c26c880902c5032600483ce805b0abc5034009805a05840048e051ace1e246f04009801237b40164009805a0c4c0b0853f029e378406280a124020ad400480c901ee20640d784d90daa0bb41bf8947095a1e343b890ab035906be0b48009005a032407b895d1bc203143cf81ad9f5e253a07bc41302d214fc01680a1029e170c26c83132402058415a82ed00c23e7c0168ea90f1e34f43c6814f0a7e0c4c15a84d90142170c900816105da37840628e33129246947d78940819300240168313029e0ad490080a102c2018429f888d111e1f5433c83ef02d2136417688851f3e031e5d385b6801300b4189814f056a48040508de1018a058403080090a7e1fdc43e80c702d2136417680f71219031e01680091bc203147d782f0805b00b40048320805b00b41f18927029e0c64030887f001213648b582b1124a19e428a90030eda1e3c48e8d590a5248d434e402d87c645ac063802d07c60c640a785c324020ac415a825f02b2496426c80090a2a400c064878f12ba25246ac8529246a35fa064c68103a214fc36a805f06fe056492c84d908fe1454801878d0f1e1d0c69e8d59058a020c0b88087024e03244a38d29101246240748796819306b428a8531019245346a285e90bce3f5431d863f0e6e19cc3ce85b50cc6182c3b3402d87c6121c030888d111e00b418280611cc221e40a788350a7e1b54158888d09b2002420c82f508523e1c0d7866503f110a627b8529032a22140748a79110d106626c8d2d0cea21a467383b1001a318458643e3818e05a409884cf001204f41f189271ad624943768b29166e12da1f1c0c707a704c438d40c7829e0c6400480c702d211fc483815900c221f429f84d922d60ac415a891524b2243429488650c123e1a063c0090632403400489170012018443e814f0632241c158825f018d027e3a18d3d1ab212d2030cdc7013e48ac0038919087a14fc0a7809f2456001c1e98e77126619fc1f7892f09b211fc0ac892d00c224ac43287f487a748ac1e7c00700122422030c06109562922016c6810a2a00b204fc007245615046e38a11123213dc0ae83cf000e002448485150336020c69e878f013e32ac26683e3125d0f3e9158dc70a821bcc17e8c3885e3245c3cf890e80130f4c00442bb81fe06a2040cced091100260408008856f164415b40818caa488c1e78081002215040038807029e0cbc50882f10f6905b605d816c8013053c0408007123224cc4038803079e1504508821109ee057c00481c102660aec267892e87bf24cc259892b0d3e113c5d3409f8a86027a1e9c1610102150450843cf800e020447b439b84ce0ac2135c26b1ccd0dbe31d839a84d70dbc31d81270735020604086e704d50e6e12f82a286df05646f2867f0d3e12f416240818a8202020bec52102f9029e1cd80a686b30044736435786b23dfa1a8c011013107560a881d4844b137c112433b80223c6a19cc0111b890c760088dde860700446c042a380220a8a153c011054d0a8600882a08603004418042ff80220c0a17ec01105f90bde3428b2e85e700447e342f1a40220e2175d03104210b960368e648587025c42c429f80220a7a10ac4d90d45083e002903c832f15ec767418f800a40ea072c0e90032039201fc01103820a9c01f823882df1a4c78b40819dfe0e140c7831d032e1454008814f24020204801878f1a7a35640b78927124a1ffc33c8211038238cc34f891d0bca1cfa0b7d0030f1e34f43c68743063a053c15a82b104be20d413392011cc2065c29f851502b249640b8809d02de25244ae88210f2a307a0b7c51520061e3c69e815902de049c0b8809d0f1a1d0c0088681058a031c10781690472485c23f830d0d6a423c39e416d8f2a0902063d0030f1a14c428a868102b211ec3a583550f1e34f40b6874324b20b140b8816f035a021c2e7812b042a1cdc39c86f707a6031c3984081863a053c90087d5111a21fc10881c10576133c26981691106196c04042bb80220abc82a81271e25063e0cb831d2402063c43d88f5029e001c48183450fe20db426c8211058223ea0c7c31d031d065e18e8197031d09ae0088dee831f00441a440c1899e22fa008c011031e0bdc06041919ffa22b20c7c01105e60bdc47b409f9f36027a00bc30b002d05d65408a6503ea29da096c96b000e278a08cc0071169030e1c0817480b3278400389668023004412a801100b20014135405985e200440028900802f1d343cd8ce11ae213942718ffa8023004402c80171185022e71188da80b3004417889028023016404580c30232001400886f305fe098c7188a0e8187))) (q (q (ReplayFast.packedGroup 6 0x30400c9009062e36bc12f813301ca259a099c8ad0a2622d4097cf23118903964e28fff1325030600c8e6106c500660708019018225cc0b889f900120682060c0c101c31bc40028f0e8183006406080a100120c640a78847113e211469f8835013235bc1cd821113da03941b689f6818322bc00cc17100320d1c1a182e700220014764833b10ea22cc45a88c1118a230c0e2845b0f1e46846ac8169240e34b200cd1e10031007e1b78e66803302840a7831900320024060801f01320e6c41a920101c2053c40a8959124608441b6894501cb1e540d740e18012222a00fc0c10012007a060c3190695028e26f8e44814306840b84091869e0ffa00cd1e111860c5c0b881a1029e0ad41aa920101460064417889b04220244074824513760ce48f489b48123053c900882f0422226c1cd82b5106a065428380910f2a26d48f489bb2096184c1238d85007d00660b881a1029e358c051826506aa02840b98317056a48042898875038a1e3c3c88d590ec2006412280e5007e070414b81ca8033144c0a7839b056a077c41a9201032a13dc283815f0266030400c8211012217943ca869908b618ec01f8261048e086c79b8601025e2af200cc019250a088c26f88248123053c10881c1048208ec0d7809104361d4c15340a391820d5405081710342053c6b18317056a077c2898875014609140e2878f1ab2482407041c588b63aa2070c23f054a38e40fc40a3829e06542fa84f719ce0bc40b48cab0f1e356445a85191165028618b81710342053c6b188350a7e48047c48de1014235bc4e882171f5e09bc0b780e101ca13d428080190afe071411d82390f2a47ec8458595194a3e442548afd02d22634051898486ab4a1c462434b8dce0d2a1a7cd25216105c61aa817122ce02341a7435582fe05c443a9167118a23044618513116a3c8c4568319029e064c062845b1d521e34074845f11790d261a88348869f0d44827408b93d2022c4b4434da2ee32ba19dc08d01310c8600480988637141c27b8409046a101a051c0a313050c4e5618bff179d0bd61fd8f2a803f0e1404c4013803e004c005801b05e90c0e221845b11310bee173831122ce085c6fc81a11f060b6426c8f870c8e195c33282fb20d203fc68342fb842e3e0c09d86a11d1602ec07e8a66853f0a9c14f82a285eb43bc832429f852633920e8c30f002243bc04b408d811609ac046409f889e397c7d18ea8811b027c046892482f3113c2f58ea90f1e34f46ac8d390d3618ec093876b094d023604f8927011a027c48e80c7889e031a04fc1791c46027c4ae417983a2027e04f808d1c463a144a4409f811a002474288d2811b023473d809e8257055428a86792262124c14887b90f8612c46708d9f22b205e204fc09f0256249204fc09f0256023404585290a2a249c18b90030cf20bc43b1878e825704ac71182f5053e257217ac09f01160bec3c79002825704ac17a81d085f734f46ac8e2b0d9e399a17ac08b10ca002426c85a303710236004809f0a8203b40d0808c813f027c14fc08b04d7486c73d41b9a0aa1ddc157409f813e249c4ae808b10ca24fc26982af0d9e415204fc09f1c4606e4492422590c6136432d921705820c348098da5026a1e9c16141b9813e388c0dc826b10fe022c7af8e230a5202ec17a891b1a520d9c6d2822508d6445414f42f58a2a150c3c78d590a2a055433c8d75060a022c90382f189b20362135c515013e055433c8d75060a022c7af81b910c6136400485410cb6485c1608da502c604d47948f7705860c3480987a6813f04ac00488db0116002428a826b10ca232c46884d30a860abc82a878d0f1e0a0c04f42ed86ce3694112846b053f191c4fd426b8116002432d83e8837324140dc8e2311e906e600488c881173eb4016c169005a1fb40b4802d0116104c48183d304ee00242a081b905ce0c440768e028447116c03485b901923e9c1d241cb80220a9c3de823a805b022c01682230a82002407681a122ce23ca016c26b02d2072c4838e7b0059088e0458541001203b4111426b8012232c0e5c08b0022150400480ed0342413a0b8c31b0699022e13581690fda3eb4045831502d209ac655878f1a7a072c0b8841b1a7105c6655878f1ab234f40aa8515122a23cc173817122aa4532135c26b0dda3cc4045426b81160c540e58169099e00241b98009083627547b689ea84c300ec01c82a68447068480341cb8a2a05a42678cab0f1e333c130808b012f0c4472b90cd0606078412381cb048a088c04b8d8484c306dc0d8829e805b133c71183d3083600b20dcc0091396104c4ed408b837239ec04541d18012236a0dcc08b0dce00447ce40cb850e2c4a045c0cb011605a409587ed120d04ae00488cc8197022c0b480cb1c460f4c48b40cb82d2032c00483d313a9032e0b48fad099e00241b9408d8022413a045cfad02d2022c49281690116249c0b480cb0676023404582ed0cf2002465587910ec21e346b884cf08f6145429888cd0ffe05546ba80df0e960c1480983cd11c640ac762891b08aa16e41d083a5212a018c273408b8116133c0dc8cab025624120dcc4cf0012388c65588c902571e343c787431a7a3564135408d82d204ac0e8808d124a29e4493412b82d2133c23d81590372023487486810cfe2572065c87f111a002443b8e21111d02360b48261124e) (ReplayFast.packedGroup 6 0x136425385971e9e1bcc6db4131814e006417f8233026209fc17f823300220014159808c8263064c09882c500320bfc11682fd002208ec19682b30ce636a42c685a70ba220ac2bf413183260b14053801905fe08cc17e823b000a12fc17686670cd62c3c098820d011a373c17281a8811b068c0468b6d05160a145ca408d811a2c9a098c01905fa0bfc11980a7000a0bb43338b2d059a0b14008806b161e1b7433584bf02621f4412881950346420a098c2c500320bf426f8091115e0014003813313ea27cc09889f085db0b14053801905fe08cc17e8eab05922caa162c0a700320bfc1198011000a1bcc6db8b2b056716548b640a78022029c09e4133800a001c09989f4853f02e437940a789b2029c00c82fd0476001414f86f30ce616543b7429f89b219d4053c193003208ec002858d014e169c2e8857f05661bcc347829e8567064c05385a7047616342e8857f00320bf4415801905fa199470242699146287445240a780320bf413480a70cca1b62053c0110032029c00286f30d1e04f2134c0a7003220ac17e4133800e15a43f689c88197006400281a30565029e0c9801905fa42c417f80110476001416280a70f2a16ac065814f0345029e0c9801905fa42c416280050de6163417f8233002208ec83e85fd19ae1754053852f22ae2f5c1668133151a2a3c67c41338266142c54d828714dd04ce53882871539029e0c9858d0bfa175400c82fd002208ec83e8cd7000a42c437982ff046608b411b847f04d22f5c1378e9d161a068c00882fd000a1bcc5eb826f1d3a0b3423f84870a7e0c846f0850b09360bb408180a705e231e463e87351595029e379813317e62b9c5f68bf11562021c2c480a685e30a1c64e8aff15ae328c607858b010e029a176c005035109a60c9858d0bfa175400c82fd047641f466b800504d20b9c29f921c85cf0014163c01903450b1600282c1803220fa159c00500321bcc17f823305fa298c5cb8b73077e09e41668b8a854b04f4596429f802204f214bcbdf0bbd0a46696813c84d70044002802d122509a624e852e84cb22ac1328443088e22a2132c8ab114e116c51a425f800a366a11dc23b04ab0064401423f96e62e2c1408bb48477001c3ee4225a122058a111c23b02c5088676d816283f313d47b941d1832606d439d41cb852e424c31b86bc83432804003898a833b197c21b41938032201c00387de803300640b14191847e058a0bfc0171c1505b6415904322a1058e0b189011162001c47b86f102da15040bf8d2f013105fe458800711ee09ac0b6c8b1000e0d140bf88f682c722c4003802d11ed04de33c87a4826b06a40c941338de62ef2097ca21000e26d2095c0071361038605983d914b9032e2b782b505660b2484940c79392001c4af40c1858e316204bc061188e313c30f8c5080c30184311862118a901860308c48811b032c58c403f848e07ba016cfad005a0064481402d8d2e00fc00c8337005a0c04162402d807e006419b802d00220b12016c31500321a5c01f802d12fa19e40b487a512e900fe01f8009012d00fe01f8019119100fe01f809702aa1a5c046830f1cf6144c00c8531120a19e406388fb0a520bc431d913109260a4409587c3013a12ac269887b0f0623e41e6884a812f0064458403f803200fc26c9285029e196c0b18e61042204dc14f403f8a26074490d8697018100667d68019012e00fc1a8801904aa00fa00cc03f05ce023446180e124560062070c513007e025c17380c1811a04ba050c0bb0a520bb204bc03f002239ea01fc019201600fa045c44f12dd00fe01f8019209e06744ac8097007e022c00c904f033a4a1c46c8923128a128c4ad4097812e028401f8315013100fe050802d09b2023404580190182196c0b18311042e3d8c859803f04d20d646d081f90526429c12d8f811d763eaa060c0a102da0232050c019209e0674460808b01424a1c099899512d2271c7f289b68143230c05080979a16025a050c5130032413c0ce831501160bec0b48cab0f1e356446286791166028445d408ba09e022c0c892870032067449188d9185a256a045c08b01820384046408b8032413c0ce88c10182006405d9091209e06749438191026620c404584d9242e0b0418b8225026a3dda0c8c0c101c3006405d9091012d030600c904f033a4a1c0d092870032038419d80bb153206447af852910c603020c8c19102d103860709287013203840b6c019209e06740e540e1803205b405d8a99062208847458f630fbe03820b6c0190176413c12f8f5f0a52218c0b682231532030618b80c10c8e0bc2097c8b5025e22b20b6c52909b2006405d90910dce01ac78e868f0cea1a846a3816c84bf0064827819d02d24a1c111833b0342064665588c50f1a064445a4223803202ec54c83111d16085c3778cfd1f0610240818461220a3f2c12d4023801a008c08f80ae83f3037c37d408b82d2143c046899501163c8c4e341cb85f600b20e2c5bd20c100667d68018835f140427d8e190f8d068604c88c081cb1f1c7c540e1837e06f40f140c1a4021082050c64321410066060801123c2006473080a08183038407280c12012068419d89c283430304072808d1185039607280051e1e1bc407241738c4630ca072c01901ca030404683171cc23dc40d0834881cb006473080e482e30a9c08f82a081cb)) (q (ReplayFast.packedGroup 6 0x36614680c3057a001c19b80171e4628dc0bf850d0a1e144421982b905fa004411d88bf117622bc26c84a50ca60d3407081d300463e12061c11901860bbc06c410f800e22fa06cc007117e0a340038017047632ac3c78799118635643aa84290c8604dc46285e521620c9c81f91c9117622bc3088fef19e636bc0b6814b06b245bc20340c38232001406180071181030e061800705de230a061c0070022030c85883270c0e036411d832c81b3136406c86730a5216d404f88ba8187001c19b8697000a23143798420805b0cdc17e4017802e0014008826b0341005e016801700222422050c01905f9005e18e8011000e0cdc087801712fe0bf40508e25131d02860038a371e46113c22a850f130a260c8b88988802f004400380a1131e043c00b830b0679028615e8011021e001c6f9898d0a26016c19590b12102181c4c38443083a3aa420a88950f1a1e443b887610142262426780c31306084c0ce89848427001c1f080bb08d618a45768c0704260002061c443000e39cc0629069019225b2050c4430c0e08ec26c832d0ce616d472f89850142260c26980c2863b002400888b2821f00440878011000a00b44e9410f939a001c4b040ef961203bc57640b39412001c4c940a3814648ac05980db021e30e2109c2130e0d043e6f082fc8167028c2ae80a3016602ec1a6810f000e03b41f08c0915e6315c35f8000821f48ac08789a10642043c91589a106a2028c32a834d0d6d0bde19282de821f002491588b68167028c1a68227155e0e0a051d22b0146010401d80b3033211b408740b38166001c0b1c009126102ce17b80a3009201041c38ec301660c744608387117e058c19d8f3b0f1a1dc429686290bca103c1e688b9084a22f219dc7e511890c760b187a91ae20c744d089c513761fa48d28f5113250c763d88d9f0f521dc479d89c1137226ac307854309c210920b1c163137610fc4d6416388aa110c4d440b385ee028c02483de81470bdc059846b0a5a06c429f834d07be0f8c0b180e109fe0f5c18c80a3076e186c04b42f7888a1bca059c0b30a5a0d3405d840f0a0e0e0a176c371001228a2059c2ed0166033c0afc15f043244d2176c7170fae1bcc0d8831905da0cec37486530a520d3405d82f70dc20c7467e433b8ca61ba4294859f03620fec17b8cfd063a06bc33942f7802a06ec7c242ed83621c5c3eb86f30ca6450c374852908fe167c29f833b004a07340ae811f05ee0d8c2b683d705d90d261258348886b16cc09844299956190c85441ed83da2fda210d1ef1aa1097e375825e82c7320c0b140a18142058a18dc31b02c5106e7b1816286b30d640b140f781ee058a17ac2f502c5004e0098162810302040b1434f869e058a20cc72102c5101e85b8162828f051c0b14345868a058a1a1c34302c50cfe19f816287df27440b1413b8276058a1f6cf6902c50fa654c816287c7434c0b143df87da058a1e9ce9102c50f4676f8162879f47140b14317862e058a1e5d05b02c50b0e161816281af035c0b1401d803a058a099c13302c50efe2f98162846708cc0b14235846a058a0dec1bd02c507060e08162846308c40b142ef85de058a114c22902c508be1178162817b02f40b1422b8456058a113c22702c5086e10d8162843f087c0b142198432058a05ac0b502c506ee0dd8162847b08f40b143a58bf2058a1d0c5f702c506fe0df81628387070c0b142398472058a058c0b102c502de05b8162843b08740b1401f8f463ff47ff81270f72007a1cdced102c50d362fd816284bf1f2429184d5000a12943298ec30c96097c35b80470d0e0fec785834d094103960728162872b3c7c0b140bb8176058a1c2ccc302c50dce866816286df0c8c836418d831a00921b1c2f10ce5064e17f82b482db064c0b641af832606ba072c19301c902860c980a0869b064c1a640e38326038a1acc19323750d560c9917e8423064c108434f83261d3a057c193015d0d2e0c986c28693064c35c434783263c921a2c1930f290d0e0c98bf8867f064c4eb42eb83260baa19dc1930e250ce60c98be0865b064c6c54319832639fa18bc19323a90c560c9833e8623064c633430f8326454a180c1931b91078e0c981e281af064c06b42ff83261eda17dc1930bb10bc60c98ed885db064c75342e583263432167c19307950b160c987c68567064c6c2429f83263502120c1931bc508de0c98758845b064c6d642178326335a0cac1930f2d04ce0c98cae8263064c2bf402583260092065c59103f1029e09c813d008e49fa045c24102c5016e10b8162809704c426c819302661654098801905fa08ec0028647009617442bf829f0ae5012e0998131014e006417f823305fa001402582c900b61bcc595405b80320bf432385950a91012e00c82fd1dea04c423f80a700320bfc11982fd000a1bcc59582cd059e012c7a98403151e29c41428a4c8097001400c86f3026204cc323859508fe029c17f8233045a08dc17e801120fa17f42ea80cb231e13bc025800516020aca025c2fd000a1bcc59582cd00220acc1908de11ace03fc11d800500962c3416284c9032a037402d8103072a352c5b3808b12e10b160c984cb0d86062466642b383463ea2065c01905fa001405382ff04661bcc59582cd026604c423f8499211614fc06541338262029c00c82ff04660bf40028b0f2286) (ReplayFast.packedGroup 6 0x5b418183df0251059e00c80270cca0232056c14f011902a6008811f017d015e00c800500ae0bbc37940918476005c00280d706b2384c211925102d9015e21286650476073a013c0570032001401381a30a7e19ac13d8011032e46740069237001633f4118815b233e00642128005029e024437986b105de2f7c13a84cb1c3215d42e383ad0222061414040278cca00440cb8cfd233a011437e805701da009c118822702b6005c00280a916322dd45718b93171e2e5404380ac81532e141448add162a2c8c58f80870b960fac05487090e1a1d6c38085ec80af09ec00c84250476015c36f819d05f9015e0028019035200440cb8cfd233a19ac006827b0462056c1138019084a001437986b105de2f7c13a856f0b8e015c29f814f077a480c205826516f9015e006801104ea15d42b78bdf246e002c8cf800502ce0a041d682870156117427c861b00ae0aa412d428788ea14ec90182a90a160aac14382568503102c3d984c507123d520cbc27b0462056c1138011233e006400b800503fa06f41a985c50cca19ac37986b11cc2068c7c3813d0e2e065c02c8adb16422e441448bac832f001437986b10b8a045c0868197066e034c77c8470832f001437986a90cca094c39180d1032e0a021a9c27b003210941c185a70dbe0bf411d827106a909ee008827b008a46740fe823b00360a62141c5c50e2d0a0611d80050b8a0bc48b9835308e105660ac8965134a3f341b84159802e056414089df195633247084281802e1fb4515427b8cca0a0459d827b002d0a0600b827b1852005c1418c1084f309e41404425803217042c9858d0b1e10a42124437977e005a214c567002e10845df4425884a10a445b40918dbe024417e4429802e22bc0abc2b902ad1096046801106420ccc0488df10141108600884212125023600b800501191086165841f9a2a08f21c1c01107050a061408a86826b33ec09a435186a22682056c3eb015910760a584ca883308ec0a8802484f71064144827b183510665a3827d167110561648ef487db047c14c40e587da0d340f440238a4e137400291d30046191407243f1800600aa1f1ccbb03950e560d881b504450ca61ca86ab0115038e07183f0853710545ef42338d4a1a520f6c3291f0505a655d81ed183905062ee85d1044503860708019110101c60a7813480830104024847f1dae13fc241848509e229ec0028011002e0064118815b249601c41778275028206a41194071808211fc53d80110462056c5c1859f090612ec8f240418082004453d4041836201041f1803b098212ec8cf83c100e2089c20c8a7502b60a6c0028b5102d1106628184ff090a01bc080809b004905a600c81a902d101c61f1919f007601040d88485097610642ce86cb0e0a19d403886ab004a08640c8441987c6467c58843e396a20f8c0208419000a056c1138a7502d21064113815b097613041e3859303621b2c17785bb1fd6121424182751756093c4274419897613041e385930362120c278841f16a210621f1c3e3097613041e385930362120c278841d083f1b2c33285bb01c910765a883e3083311fc348810e882b140c28082f687c7006400285031422068a0b4ca4314be29641f581688083006402084c109760f8c1e385c518b90f8e7a28501098213c425d919f0782041c11883e3037e2c4436586bb0dd606a452743e38082073425d8b3082d311fc5218a5914c2291404380ac821f05a4087892e879b047c0124303879a0c0c22389ba8723121408e840281cf0e44073842a879b0c0c44d43a199aa01e21cfc26514b50dbe1b78980870f1b7c20c438380d6428a1b7c00711650d3e28891e68577378415d8d66861f08ec187431d82e20c7219ec4d30d890cde900819280471bac6d9401b8036008a16ec277198d071e0e3823883af16f40eb415182a20dba095c637025505be19190ef042e0b740b78271026106de0db8635026106062698180865b0e841a74143a2d6050a175c14f05d50b5e00388bc81e302f407841d1800a2bf441e813d023e3e32095c2d70a6d013e02781d0819b2df40668b0281e306f404540ef81de2af40788aa081df03bc095431d998e09cc41e4095812a06d40e882ff1dd90c1e1a6840a85cf2a04541850a857b00140d182bc850f107c2ed427985ce0a1c13c8a8885cf29b413e8a6885032a2c1408a6a852309ac148800500321ab437988b7000a24c417e823b002e233c3f68417125d0af600b826b17f62c5a0a3c15b002208ec09e8b59190a1d5c08f849d028e0092041c083172d0a461738b86851709ac5fd8b2884d7001c134c02d115908ce5298a5104f62912116c22d184a305c13d8b42845b08b4119827b168a18745a0423398461874613422d9832187460a407f872e01fa109c22d0db903ce6228399189903c60788a9e81df03cc077412b873e2c22052c0a5194d01660028269005a04ac02c40ad80620064019848b0eba1c3405680070ad228a20d0ce0505f9067613880b882ff2eb45c8828716e105b60b68b3317de0a245ed416d82da2d941438b5282db0a141458c7a82b7012c1198011002e1acc35782911b6d04ae22d845511390366227844302560362025c04b002d03662278443143d030e00281a2805b00b42f180d9051a030c0ad8307000e210c43a402d9c4a00b2070c00710e900b606182bd0059)))) (q (q (q (ReplayFast.packedGroup 6 0x321a144c0050d790a1e00286b6850b001435d4283800a30da140c00518c509f60028a7a84f700146404279800a2d6a138c00514ad08e6002823884d7001416f4269800a2b42132c0051865090e0028c70847f00145e14231800a30c2113c00515e9088e0028aa6841b001457441f1800a2aea0f5c00505b1079e0028c0a839f001460241ad800a30720d5c005160d05fe002817e834b00145ce41a3800a08e4200822280ab0e3c02a41a1800a32520cec00514a9066e1c984cb00ba16ca0cbc00517c905fe0b082f682e700141a6822282db00140f3416785fe0ac20adc0050445051e0028c34826f048408d82a2823b086417f40c3800e269a045c005020e3ecc04540a5800a2de2051c0050db502660028a92810700146474035800a2e7a013c0051745005e002808a802330e4002c0050032009c00887f30131001600c8027006a005c0038004802f006404140058342006400281a3006a056c013801700220bbc0cd8b29023a41dc09e402f805e0292050c1a3014606a204cc0270132030c92980a0818700d400280c31b82359c01a40c39bc200d204cc0c3000a004409e8099004e2ca40d480350642005c39988c1117e22e43c58ee31742028c45d40c3818602640088035064204f4013801718be2d5a061c035000a024204cc005002e2fec00880350642230445f88c5026e230c04c88af1cc200d204cc0170572440c17788b4806b009c00b8011000a068c01a813d051500d601a808384d622da01ac4d9090e00140d18027002e00440b381270106079404c814716e6030c5d4815b035600d45d8844907d61b4a0a3c0050346009c14c811f17160a440138017176a09f45cb408382ce009c00880831bae0a7418f4083800a068c0b6815b0142009c26c801702e6051c0414173800a068c0138017047e09c4210416d89b2009c00b80110ca614ac7618f8719fa08fa0b3c4a5000a0a448f9416383463b920acc5410c9a02620abc56f0ace0b141cd414d8566099c150413f83e204c203dcc3100f630da09ac56b0af217f41ca40238dd6001478185a5004504a68e9829e823b004427480a0818f480c27f8e988187127c24d8f87047d02ce66a8024815b163c17d40a9826a132a02cc1eb17f901160b98c30805b3b5c7178716804f006400280ad0346009c00b802d162e48ec5c24027808a0fb4013802d815a0a42013c02d03a6009c6754045808a00b40568027041a00e41488017177e393409f404596da005c58b828516ed00b60568027018e016406180b301520114395802c808b0044022811c815302cc02c80c7002200e40ad80a9023b089c09c8dd5023e1df2054c01100b6101c6ea8d150ef9016605480a1018e02b411d8059082e0af202cc0ad000a068c0548027005a005c5bb82b91c9a016449988b70826043a063c0a9000a1bca02cc00500b100b601680c6817f0e9c238402d805a239205cc4c1090610d2059c0a9014102b60a7800501521ff405040a9815202b413480a9015a02e2054c32f0d5a1bb40548227000a02cc0138017002219cc26c813d02ae0242059c0ad18ca074c45740ad802202cc00382ef0dda004436f8099015a24d2059c6df064102a636f80a90dda00141a880a905de1bb40028935012222dc056c9191c46233a054c0070dbe02a446286ed05de00140d48007015a0c2445a40ad85de001c45a86af004e1a043bd8d04815302a436f82ef0dda1abc11d8027016202dc05d82ff015a1dec05985e3005a001c11d80bf060a0c241678962817f001c05f811c815b001c11d80050346042407e8097015a181c05980bf0bc6047691288b4817f001c3e78d9f069e22ea059c007000a02cc14789c4815b0c1489b8194815302b414686df015a02a4357823d0dda1ab40138011000a393409e80bf03522c5a05fce4d005a001c33988ad021e137c05188b91dc622ea056c0a90d5e08f405686df0dda02e400289a10d5a009c72682ed0ce6137c37489991dc6266c05183d281731bb41778991000a268435680270dbe39340ac40ad85de1bb448c86ed000a024446789311c461b7c49a40a98d5e08f4376801703360bbc3578027000a001c01680a91182143c45688b50dbe231434083091ed6038405181291e761e346b886c70c0e0cbc61d40a9800e049c25288be814f09341a4409182c622da046c2430be9020e0d1808280b324c401688d880af0a0c67e404b823a3e82013c66b0cca009c00c80a9011a012c0908011014e02b2025c0a9011a048402b85c50cd619940138019000a0bf402586f3061e0b2c1668091098e130c11d823d00b202e406b806d00ba080a05cc017000a06940b34059802e001405d83f5034a01640bf409182420534840841505920b3411d8005080e0d0c2f78090811b02a402b85c50cd619940138019084a08ec00280bf05fa3f7c37982c9082a023474d8cfb0996120c05c408d811a0bf4165804b0022107a0b3c05908f205fa05fc0a900ae19ac332802700320044730808d023e029a054c665004e10da02bc66b0cca004402b80a10d62059c054811b017d02a6013866500ae059c050866b084a005c00880a904f205b2054c66500ae059c05086b10cd602a20b6c0a7027a00342428ec3035a2f8a0b3c4250032009c332866b00ae028436f8017002200145968bdf015a059c29f83211c32171c90183b7077a) (ReplayFast.packedGroup 6 0xe861da838e86cf0d9c1c7436b86d60e3a1cfc46b071d0e6e232838e80eb01d41c7438d87560e3a1c5c3a9071d0dde1d3838e80ef01dc1c7434f8b760e3a196c5bf071d0c561d6838e85fb0eec1c742d787720e3a037c06f071d0b1626b838e85830e341c742b587160e3a155c4df071d0a4e11d813080cf019c1e8411982320f8a137c2d7080d088e2f183e4842b104c00387da842310540038826832f053c1084187830e15041b9805b06460c5413784d905423e141558417058e0b020c3c32306e61a2476184a5008e0bf209cc52302720852038c39b00e104fe28283db027d04e60a784dd08c638d427884ff1d123bcc65f8251056904ce2e2838e82230e3c23780e0804708ec01140fb8a5a0d3411140f788d20e3a077c2c502660a22022c045028d035e76b865301ae03bc0248eb319f903be76b80490b3e2d3488880d719da06c414980ef051216ec19640ef99da035c2cf81b1030d035e76b813919d9031e07780c382220382059c19704f1022e02d927681032b2401e80d7073e020467f834f06ee2d742b18565011608640ad408b81ee08ec00b80fb012e0bfc36f80c70c35020606b8ac90102022c059810521060dc2059c0d7073e005a045c0810166392464284a481030e7c06b803d01ee0e7c01e80770102022c082860501862df2059c39f01ae00f405980f6873f48f45928ac90273135c6e640d7807a06c42cf80411dae33b47d98b4d09ae0eac06b813907420e7c688814f05fe10440cf86048823069c01386ab18ed0e7e29c84f909f613f429d8fbb073d0e8617983a0827333b476b84d7159201dc22240d799da3b5c2cf81b1007a104409c807700de07343b480d6888b1974339441199da3b5c01e859f169a06c40c8813900ee01bc32e81cd22220864120413999da00f42cf8b4d1dae010432984d703620a2488884fb058a0e8409c811b1c890e860dd83a085cf11141c785030a0229f453f839905cd061635386e08307060c0c241878b760b120c2c185030e06521f5c1b1036a05ca13ec44708a609f4003841081870e3c061844b025d0ad60c5818905690c5e461800707d5074e0e981bb07620c5c0eb814c885b118c1c743b1843605d21a8cbaf155109f62298447136105d62ba856d0aca15e41aa81410472056c1a880371fae123412c825b03a60ab41b88fb504fa3edc1d8810702ea383a1d8c5750ada15942bc835506a205047eb815b0472123412c81d304b60ab403d827d8ada15e42ba815b02660d1411c80371f6a12342ea81410aca193c2e3842d076209f4265853907a60364626448d877e3e5a1a8c72f03e60dc2059c0170176041c0ad80930e4a06940ad8017012602ec3928b87016e0d445c082f30c46293c5bf86650cd605c405940a9840a02a2244c829071d121e1e98010878f0f1c1c740d981b204bc21c84018802001c4dd447d82da080c1b8447981220f42238c2c50a5a0a2222fc303040e11360e98370889310cc10742238d060a2201ac223006a0e74146418d83e2063413240f583e208c407a820c85c31f2476b40cd82260334070410d821a0b840704445898211fc1be83c0850708c430f828283e706b40f881f3047d10fe1f685eb07d506361ce8290829305240c6436d800e02841b683ea805b18140164437802e41fc11c438987120e3a21ad203071d10a626d838e884b46c41c744238866112c19941e3843e08740f14421849a08e2050c8bb000e0fb200cc01901410aee00c82ba86df00641b740d9803203621adc01906b504be00c812e825b0064096441f803217c220dc0190ff90b3600c82cc85e700641794415803221720d3c019034d104e00c88008823006450f4407803224b2200c01914490fbe00c892e87db006449543eb803224ca1f4c01912610f9600c893487c7006448c43df803224221e9c0190de50f4600c88ce840f2aac1038370878b0d442028224877b137c63a404188fe010438b40a381460ede1e2838e850b13cc28282848737053c71a43959c5e0e3a1c3c3d506673bcc1c741a98a4a3a22054c7d106e101c632680710123006404840718c9a01c41ca8007071e230405480db0dc502a6289860701920e1a038c0190666053c326853d035201c4916819d015209442084395800e39dc46143938bd6051a0cfc019033d0e3e1c7801912510e3e00388b8870f39841b84383803206a21b8c019115e001c47241638032058a0abc019116d030e00c8a19089e11540614005800a055a03dc00500f50d4e00286fe808b00140224163800a058a09ac00502690a6e002829a86a300141ca41ed800a07b21a7c005156505a60028168869300141f14329800a0ca2072c00501c90506002814081e300140784343800a0e1a0b7c00502dd0cfe00286cc863b001418e4339800a37aa19bc00507dd0c8600283d0863f00141cd41cb800a072a112c00504490b7600282dc862b001420d40f7800a03da17ac00505e9004e002801281030014040430f800a1d22181c0050dad0bf600283e485f700143da42f7800a0cfa09dc00502750bbe00283e885db001419c42df800a304a16cc0051799071e00281c6859f001483c4191800a0642166c005157d0b2e00291fe8593001418a42bd800a2bf2158c00510ad0aae00290ee855300145f442a1800a3e0a14cc00519190a460028c2e851b00145cd428b800a)) (q (ReplayFast.packedGroup 6 0x74011818107ea016c5ef401d80d201e40b9801d0242048e02d8ce6803b0d34296801d081e0f5c27c84ff00d2008411d84cb056a0a7a07dc23b05fd0076004807902e601a4010836b0b360ddc00e81e317bd007631a8173003a08ec1a5805b000e14b41a681cb02c60dba03cc02100d214b41a6823b01f6059403c80ab081e05ac82f8377074213f40918ce703aa0b9203cc0fb02ca01a42ce8021073e18d41a6823b09f20fcc1eb8131056a0644332808b078e16cc0cd803b03f601e20b5c16500d21a94010839f001214b41a680ab081e142c82f83a7074214fc1a68191041609140d3810c82cb14b41a684ff0082103a07dc0690d4a00841cf8009016a02f4011818107ea121420c8bde804702f405a823b0a0613f4091819506b10086034852d069a08ec01085070246339c0b282d505a605cc055905f05ca07640c9402181f601a4004834d0476008c28086890d0e1a0c0108ce70242067411980bb076605ac14f419d80461a240348ce7001a166c329837a804701a40ce865300d2166c1bd800d0092008c673419d80d20024296834d0ca206bc27f8bdf081e02ec05e81e30536069c0ce41af80d20ce43328343001214b41a6823b24da0ecc05d840f07ae0a7c0d78191011600643df408b8b5e092c04541af869a02ec00b41818a7e069c13840fb80d2002407d4179833e009a07dc34d0cd2199c3298651079e339c00a800d06f608cc05d80ed033e0d42034c0070a5a08ec002822104ea0054006836f01f60aac03480ef077a0c8416e80bb039a03b40e240fb847600141108275024214b41a6831f09f62f7c17d80fb001205e41cf83a909960c541a9819f0f7d05e6296834d0692369c11d8005044209d4090800d002a0c7c27d8bdf00d203bc1bd81af1a4e0c8405d8179039a03b41054179840e081403e4069800e0dbc0068015044201a42c9831c80d305e40df859f06e20c8405d807d00d216e41344179869a0bd42d04009869a00240acc6eb050d002611d825f0011008e02d8172801303dc004859b06f6003437583cf19cd00261a680090dd608cc0119098801314e4296817300120f5c343821f052d002607b83b5069a08ec26e86eb053e0f3c119812919ce02f41b8801503c201f41894007800e056400440378a4a007e08b8410800f001c01b83d1001205e400f80090c9a001c1f2401f86e6007a0bece8d062d05e6934831682ab036c089412780b6046201bc00902aa049c9348d6f0232053c818832f05d620d401d803704c20acc10d823d077e0db20aac4150011049e0a79031024e0dc40f981c1032d049e0a7903103a503a60748468822b0e241e1409d8ab2069422c8428812316ac5aa408989e6141414440098012146c00383e908f232ac0aa878f1a7a02241118f2302320dcc70883de81133894003817907ca00241f484cf08f20c5c80783df19561e443b0878f1ab234f43c68091058e05542988255042a146c23d809d02324644157817d1bca29242e4863b0916190431e81270112074c14682a306e20a9c13381810dd2070c1aa834f0ce50276003817907ca00241f484cf062e403c1ef8091058e095408a908104de110c0d2805b038608e40d1809d07da10fc7a34179800e00241f484cf08f20c5c80783df0a363c8c2374009800e0fbc1f4847900120c5c26c81b902f20fb2004c00707d211e41f780090232388c4a683e4870b0e1408c41b9801204640dc84d306ce3abc6bd8f52893b067c052449b81b20692249c459034903861cf80e081cf0f5407380ec803f007c08c449183b20ffa22bc4570801026622c8098891f3474075448d87f60de223bc5a716a911d60ad840504710b061608cd5071d11ce7eb807e8127024c7e4447199aa01fa237c373023111b601b82ff00f202c2191c32302310a0e141814683d707ac08c446b802e16345aa43ab87120e6c1d541d59a3a07521f1c34f07c5109607b8424882310a407b8558832b0bfc208406f80ea01bc0ca446987aa0f02233c2c703490f0e1e180e920ad119605d830688c70444302441583321052230c3671d85117666a84cb00fa0e32217c389073610ba222c3b51cd1105e303838681c302ec070441581b640a2209c0bb072d104616084ca87c70ad41d643db8186038406d82c687930da406f80c2878703a472343c1871210aa076c0ed247101f6076807c877703b423943b981da1c421d9c0ed076501e60768078870703b423a40eb81da03aa0d3c0ed034d067e0768382822f03b40cf40e1822e0382089c11301c10e7e1cf80e087370e6c070407580ea038203bc07701c101be03780e0817702ec07043b588da03821b4c46101c10b4623380e08207040c07041098212038207ec0fd01c1040608080e08217042c0704107820e0382039c07301c1037e06f80e081b7036c070419983320382036c06d01c1035606a80e081bb037407040cf819e0382058c0b101c102de05b80e0820b041407040d381a60382068c0d101c103fe07f80e083c70b440f14353898a0da2053c1b5014d05362be814c83a309dc0e842b1869a11c2119c52d06a5008631982328037008400d4187869a0ac2004c009030d02b631980ac872f0d3452e4339869a0ce203ec39700f90ece1cb847686eb0e5c1ba437b872e0dea1c7c3c9071d0eb61e0838e87570f0c1c743a988ba0e3a1d3c3b3071d) (ReplayFast.packedGroup 6 0x7400a80ff0b3e012402f8cfd00ee0de402b8cdb06f604140fd82010c9a066429c80d3036215b401f85b31c9a1b542f2822b210a181c31d8065060a051418b82ff0876026c08c81530d361ee46708d7102f6489409640578b3e012402f8cfd0032007400a807706f60de4016810501fe07ec100854d009606c4339864701ae08ac1a285ad04b100762cf8049009649f417040158032017c67e859f0092012c29c804100d23acc09980570b7a199405d8f8d003a005408d84cb079217fa038c3bf01ad01a602f8d0719f9008611a80448033004402f80d307a601242cf805f19fa06c400c802100e10066024859f077a017c67e806b0a7a00643398eb30266015c294914300d23e147c380bb072236ac06b407180be034c2cf8cfd0362047c035853d1d8245b467383ff03b63ae424c815d046d0076024859f06f231bc1bd401980be034c00883d30092167c02f80d300220ef400c8cfd008214f408f814f00e2007405f84ca80430b2410e81e3064e059a00ec14f0a7e12741cf836907a60ef40e284910041006602f8cfd0092167c02081b1040207ec00e8fb307f60ff41d0819106f60ef47268647023e14fc15d83ff029e335483780190492052200ec59f00be33f40fd8049003a015403b837908ce02ec1ff801902a9007602f8cfd003a01dc22a80aa803b007405584510141007602f859f00920ef467e82010ce604e4073801c8273017c07780d306ce04f48b782de82530cfc05d40d7807e10341eb829281a7001406b405f809206c402f8197023d033e0f6811880bf06c42cf804900be3b5c1bc80d7062e033c09484630332044432682f3044602841748139080e0e2418686d5069e0bfc09f80d3085504e6179826f00ce0e24913830d02321b541a7821705ed04a602f8ed70c9a035c18b822302520ba405041298b3e01241bc8ed704de10b40168139022d047e16380a4819f0a5416d405f80be0dcc08c811f019e19340458067244e088a08fc05f023e0e5408b80490362065a08fc05f0b3e012402581bb05e6010408f8b550b5611c40b48370823f167c024837b0cb6017c2cf804901ab012c33940cf876a0664016405f893a029416380db0dd20294163849d0176057c024804103760bcc0678471014a0b1c1b881b106320d2c06a818300be047c0f740d58092029416381b106323a4c00c40cf8376127405282c7019e01242cf83bd073e02ec17980c3029e04a2067c0490b3e0ef41798041036203540678189004a03ec07b41298092010426584710719047e0248041056d03ee14e8295024903de339838b099500be22d84470801001e003802e81e3001c19d40ef800e0dba072c0070ced0386003860c8003001c00040ab800e2302045c00702ad01e600389c4809710a426a837a807f0a0c2d3804480470aac1d6401d8882115a002c0051d1a0d0c1a6801d00461294025865100f200fc05d8077002e0064070407980d20d3423280f106f501a622c8055833e0692025c0051d1a0d340448413007f001c0cf81a508b62302011c0051d1a008c05d813d033e124c2304023800a061c09e401d800e0dbc0028e8d068614b41a6823b06e20074011803f030e0c1c0c28e3b169638f467e8047059a00940b9811f00f2051a01fc007003a0dbc002852d069a00fc18f834903f233f45df403f800e007405e919b00460dc41b783430a5a0d3432986a50cca42640e4804b028e05cc6ee807880470d342748286803b00141a6823b094a007419c82870d0e1b840fc8651053e02d405e83bd01f60dec011401d800e0dbc0028e8d068614b41a6823b05be00741838397030a33f41eb8089059a05cc14f808b012d0076002834d003a426467e81f9063d0076003836f000a0d340b982bd0cca025c004c24701510016003834d00120074002836f00aa0dc40348229053a1c1467e80e50cca00fc116406980d213a4002407980f20aa412387d080f3001c20f861d0572090a034c009000e09fc1b74055800e0014329805506de002409e827e80ab001c1b78005003a0024296834d047608a42ce8165037a01541cf80690ca60dec2078ef901ca13e41eb86670cca0a7c105824703ba349c116811b004901a602a839f037a00142ce801d045207ec00280090a5a0d3411d865306f63be40574055837a007411480090a5a0d3402a8ef902c501560de80050b3a015403484a506f501a607b849c80ab001424f813c804317fc2654005803a0014010822919fa0c82010c00700120dbc0108461054900860028371001216e4003836f04ca2efc6eb82de800b0d3414386eb000a12741cf4005869a0c7c343823b000a008405d8321002e03c42cf83bd06c50086003836f00122efc29681bf04760014077831f0d0e015200ec52d047605cc00e8069000a0c7c3438079037e0084055823b01de01561d982f100a902ae1a6815880f314b41a6817300d20224055801d233a0dc42dc826480d30d3409d807902e61674034801d037a0dec01080090a5a0d3409486eb07660f5420780b502c708ec17f8fec825308ec19c8687025101e601084dd0cce05e2034c4d9069a194c93f83fd032100861a680bb03210076230813d000e002416f836e801301a400483cf19ce048419c868700420d3411d801d05da008e15a9280803b0084155400980420aac03486a500420e7c004807902e6))) (q (q (ReplayFast.packedGroup 6 0x132c09080248033012405d805107b601cc0288049017600641ed81ff00da015c11c85bd090208941df82f1043216341a6802500a6044c163853f0632060c2fa80a7003a0cd45ee8fbd07a6012c34781b700bd014e124809480a301a405d801904720864024822500ae16341ed811f01b60c64037805100a60234012406f81b6092c23b806e80a3012408f80db00a101a60248057017616341ed811f00ea036c5aa84770b560146197825c803302ec024801900760f6a00cc0bb00ae08ac0248019063601c4034858d00a20aac23b847307b501c6068913480a302ec112822b038e0bcc00c806b008e3ef4012805101f6047a035c4f109fe1022028c0bb038e0bcc023805080d302ec024820107b5012605d822500ae0efc29c8525009200542048fbd09fe0f641ea84dd008e49f43328069037a04cc2de82f1004a17fc346863880d3199426e822b0a720dc402881c101de0b3c0454051844a071c012826d068a04dc70c40498176089411c8219009201a4332802d03a200e4077805f00a20c42034c525075d017e16c802c809302ec024847c80af02ec02b840a80bb03cc629404f9c02169c0078b550cca01b41e68a3c809716f417881330c7217fc364404799aa3474061404385560f8a020ccd501d900f60978387080100de22c803704f9006e00580150036011c020803d00962aaa020c00b008e025c034805f008214e429e83d30181010600d8047002a1f440f0800b0082006c0f283bd00d200541d881b300ba04c424184cb0086013a02ec4c9098216c402e4069808e006c00a830280bf0d34040405d899611741c6901106f2037c896404f8016010467f8379058a00540d9804700360794264805d071e0ab4236814b0472013c161404780be005400d804700d201ac0b6800b0082006c02f804700d201ac00a83bd03ca0bf47d2847f14e611c2035c01508ea0794005824500d6014c03f82fc80d7031c24e80ba80d3011c0058041077a006c00a83b1159233fc1bc847f069e01a40d981310c8e00b40d9834f002a0ec452080f705fe05345ac4069808e002c020837919fe11fc56483bd00be006c00a8fd30626199411d8c2101ee00b408d80e301b1011e00d800b002a00f4023804b06261994016405f8036002c00a805f007a012c0b6405f80160054020801b03ca08ec29c805f06f20dec23a847f04322d5417f834080bf13740058e8d002a0ec4020823b0a720e2c1a781310906132c02f9067023a056a02fc38b09ba00541d8800b008208ec29c834f0262120c2658043823a11d200dc00b0082006c650844d07960dc402180150762095c12e8203007a3e94027805f02e20c74077405f8b7a04c4332868e80370cbc00d401d8016010400a803d003a11fc034805f06f2089411c82c5071a08641a5406988fe00f429f800b002a11d41e28bdd04320c6402180711c3240441a54043801601ea00ec03d0a7e002c0208015076200747d2837b036a086405c82d7071a0c64265401b889a002c0208015003600741248371008600f47d2837b19fe025c03b8405022e0332021c015003a09240058207008604a431740438016005400b80690471006e226800b002a0dc400d804308ea092409480c68087005400d800b008601a4141404384720964021808f1f9203f406f8605093501a61178249018d006e0058041002a01a400d8081086d006e00a80690472016c10c8225002e002c02083b1069a0fdc294803d08fe01c404991a900d602bc00d812b004a142c1798c8480d711fc29e8cd508060904035409380e214a401e8da7015e075c0db40698016010400a83b100be01a4038c495092e00b2034c0b5017610141e2803d08fe002c057806906b2335408b827080d309cc01f813080bf00f4005804106f23e5c03b809304b1012e021803d009308e412280c68083165c2c88096801b36a408c400b80160e841d38015041200341b8401d82b60df411c400d802a002c1d083a70605002e00a800b003a0bd408480170082011c006401d802a0bd400e83b8805b0af415380ee80170054005802d008608e2016c04102b5003600b8597005a12941ba400b80160034020801505ea005c02f8e690091002e005803d0086007400a82f5021a0ee406f8fce801706d400580150082009417a804b002e39a408381df040d002e0058041002a01a4058801680d3010402fc01505ea012a02bc015002d01062cb848c803b005400e82f50102015c025801702b602dc22281090081015e00e801505ea149c2cb837906ea0034021804709aa08e46df90fd065203bc0918b2a8097005c0ad8043012501260838041840e091c3df401d862e007402081470bd60282020c0150b2e00b61bc8043086d007617a8015802a10cc1078018802b017c67e8057003a00540998e4c802b006400a80490059007600a8019003a00b432686650082012622c818e8083015c00c802d002a045c00e854d0b3e0124025853900be034c02081b106ce0b040c18cf91c6e0e241a9809680af00640168015022e00742a6859f0092012c29c805f01a633f402081b11dae0dec09e813300ae45bc7a682c1024a18cc0c18e070049015e024805f19fa167c1bd813301aa006200ac019005a00742a6859f0092012c02f8cfd002a0804082807706f20dec02b80690aea01c2034c6730c8e0a4a02bc019005a) (ReplayFast.packedGroup 6 0xc003c04b0829000e001869707a6001434b804b066a036c007802f003617d42c68673005a117c26c90da800b0e4c0094003802617ac0a3808b0026000c025802703320d6c34b80230e5a00741a3807900921a5c39680170ba601a2001c0130d2e1504227800707a6020c00985eb001a113c28e8d830f261eb43148607171216d43cc87151d0a1504002803f0006018c07c80c508621414034400d80263a1434b8541000e0f4c02d80db024e01a400c84bf1bee00cc12d80ad0ce9001e0098e85000e015c0068607002617ac04f8001028d001e009844f0a3a17ac6c187931d0a1eb4003401b8b320082007cdf10041001e0038628800b0014021400998b6004a003c6070019000e0028044800308ac11f822f000600045768007153e042c5704007800608bc0008aed00162bac1ce81f70056013456c810315c1000e2da8003000e028c004801a800f000c2c1822b0b6a002c18181f1031a0a441f880068007160c0018085000e07d40d64003800206ac08082308003000401885d7000600f41484003806208bc11586210866003c0048af117962b040728003005100c631181468003003c01886230b020e640008aef04522f2421980610b6a0d741db807706e2091c02c4031845e16041cc820d0003003c1f3803106c233a400040558c320e2403f83d280a70e2403f403d807a165c00b40518b2e421400e83328097003c107849c8093407c1848de8808f02243328284808b00fc00583890911010e1c4803e800b00141dc4041800a0eea01fc005070500f600280808077001421b4037800a0362019c005026900be0029048804b00148fd4023800a41f2010c0051e9d007e0029072803b00147d54017800a17f2009c0050141003e00284590866029408b811504f90026117801c800b001400f8016800b0084002801b002a1084007830f001100160088005001e004c1e9843d001200bc02a4013804600840078009061e0084009800f084201ea011c64d001e008400881a90aa601ac29f8009004603d401d804080470084007852508120f54283806b0026008c1a9807a8043004c0078021080a0112010c0170c9a00f401b83710042004400b80130066009410440338026003c00484c1013201fa012c22f006e0dc401280210282005c292800f1d1200cc29c855319aa00fc021842720d1010e0108017004a004c66d8251015100fe00b8525001e3a242a9822f006614e401280b50012408430d806506b216b4751848e806f009400b8525001e3a2429c80bd002600240f280a3006e154c01e83f905ce335403e807f00860e247e1403d8026003c0224037802e1494009800f00ba1092019c025049e004c05480218026003c01040258026003c03d401f8a4a003c00f80088047004c0078022803f045c04e40138116004c00782310012003c2238459003e088c1378417051d007e004845b0c9a02aa00ec24d018d004e0078009003a116409380130b4e00dc00f853f008e01cc07480cf0a02336200fc013001200740938037000a007c1e98024803f00cc0078009003a11641c483d51e92049c028801e806700740198008806f002402b8619006700dc0174025834e009a009c12700260c8c12d4013824e004c1d2859302b5004e004801d08b2049c223800f070e08441f0845b007a14e42928025003a0024223821108b20d3c025832300da004c0754025808e01cc2828049065a0d3c029401d824e003c01280330166007413b8d15064607aa019c01d001e08d400a831b0b2600fc037402588de03ba00ec08700660234077800f0456005418d8fbd003a0092019c087001e002413b808d0456005418d919f00d63ef401980c7189a2df40c581a70a7214941b2855300e2123a046c1270471021e007840b002a049c11e4005869a003c002804480ff10a41d64005800a01fc2d38655069a14b41f5800f0512032c158407f801e0d34141407382fe0462038ce09023101be0b7811880db054408c4069866e0462009c0130231016e20d811880af0b2c08c405386020462028c2a10231013e70281188097085c08c40498d260462023c161023100ce1358118804b0b8c08c401d84c6046200cc3250231005e24e8008801f0294224819f00130294004800b0216003c0c6839e801f009405d82ef044a00241b4839f062e00742d38e010032005c0d1846b0b1a086400782470cca080c0168073009d00660128317003a181c05d85b500120ed41b4839f086600cc0c885e50c4a1ec46cf8ed508020e0400c8e80806700240128317003a0e7c2c98477037a07f405d82250432092c0c940258012002c05d83210caa001200ec0bb0012002c1da801d03d2428c34b8486803b1a5c00483b5090e163405d822500120e7c1da801d0b7a0cc4109401d8b1a02441ff811e803313841d1400980320f8405d805705de0d341d2807b003a046400480150456028c01d802500220f4c3688615008e0a2c0f3827b044e0afc00082810e1206dc3ad8eaf053200cc55c8278808f0994148820d039e021c0704025803202ec02b8009002a028c01d822b063601c40358fbd00f6089429c852509ba19341b2804706a61074012400980f6002411c401d803201ec05d805b047202ec02b822b002a0c6c038806b1f7a089419b826b05c6094c19580c3022600ec16385390a4a13741b2835319aa)) (q (ReplayFast.packedGroup 4 0x310c30385e506fe011c218400d87360012001c00302ee047a001c04b00060b44000801b0c9a05dc111826f001a005c3b9877924d2050c667875501de004c087401b8002012c0888e8c8003000418b401381160be40094019867a004a00bcd55002500561af801280231444009400f8612022a006c30b011500160258013000a112c1184005800a037c1e084ff001a0894061807506ae10d2006c00501be0f041ee84ff071202dc155823b0695001600083171d1a047a001c17d0003029400983930026000422584530866000c34b800501fe0034028842f00a6163400e400d8026000421c826e800b004c00280030002114c225842908721a5c0068015075609ba006c03b0b1a117a002c0130002114c34b8105000a007c1178016800300141188011001e004c0208019001600345e285b50b7200040c683710202475a00cc00d000602942aa804f01e2068200bc175004a117a007c00f00050046001804b0221003634b8023000600347e1800f80960b42006c64d0007004c00680030bd6051c34b823100f60044225803700a20152006c013000617ac0a386970b1a009400e85d50462108c01b40038d2e000c24380130bd6051c34b80170ba600748514003802617ac0a385950b1a19cc26c82ab0b32002c001802d058e017c01c80348007) (ReplayFast.packedGroup 2 0x400380ab0006019c0258005001a09bc1c280091cee088a002c001000e02ac0018067009621343c687711ae2004c111801704de001406e800b1d86043c1c28011001e48941b886071cdd004e7128000800f000c003806680230004002800b002a21343c88761002216e406490150032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28305 : (runProg 6 (evenMask 217) (s28305,get4 s28305 0) p28305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h24 h30 h56 h64 h76 h78 h87 h88 h91 h92 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28305 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4081 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,Z5612,Z1031,Z1031⟩,⟨Z1985,(R (R Z7522 u30 30) u92 92),Z1985,Z1985⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z192 u76 76),(R (R Z4741 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1316,(R (R Z6474 u24 24) u88 88),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7770 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z386,(R (R (R Z4961 u12 12) u22 22) u76 76),Z386,Z386⟩,⟨(R Z1570 u78 78),(R Z7037 u16 16),(R Z1570 u78 78),(R Z1570 u78 78)⟩,(R u109 Z2323 109),Z3328⟩,⟨⟨Z750,(R Z5117 u78 78),Z750,Z750⟩,⟨(R u43 Z1789 43),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2525 49),Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4120 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1082 87),Z5763,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2028,(R (R (R Z7646 u24 24) u88 88) u92 92),Z2028,Z2028⟩,(R u56 Z2846 56)⟩,⟨⟨Z258,Z4849,Z258,Z258⟩,⟨(R Z1355 u92 92),(R (R Z6736 u24 24) u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2202,(R Z7841 u64 64),Z2202,Z2202⟩,(R Z3183 u30 30)⟩,⟨⟨(R u65 Z446 65),(R (R Z5006 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1608,(R Z7182 u16 16),Z1608,Z1608⟩,(R u45 Z2339 45),Z3456⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z5152 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1858,(R (R Z7368 u16 16) u30 30),Z1858,Z1858⟩,Z2574,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4250,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),(R (R Z5984 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2056,(R (R (R Z7666 u24 24) u64 64) u88 88),Z2056,Z2056⟩,Z2963⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4916 u12 12) u76 76) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1489 u30 30),(R (R Z6826 u24 24) u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u107 Z2232 107),Z3211⟩,⟨⟨(R Z510 u78 78),(R (R Z5029 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z7233 u24 24) u88 88),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,Z2435,Z3581⟩,⟨⟨Z926,(R Z5182 u78 78),Z926,Z926⟩,⟨Z1884,(R (R (R Z7424 u24 24) u88 88) u92 92),Z1884,Z1884⟩,(R u124 Z2669 124),Z3877⟩⟩,⟨⟨⟨Z139,Z4584,Z139,Z139⟩,⟨(R Z1278 u27 27),(R Z6286 u16 16),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2079,(R Z7697 u30 30),Z2079,Z2079⟩,(R u43 Z3011 43)⟩,⟨⟨(R u87 Z340 87),(R (R Z4939 u12 12) u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1517,(R (R (R Z6920 u16 16) u24 24) u88 88),Z1517,Z1517⟩,(R u45 Z2299 45),Z3293⟩,⟨⟨(R u109 Z660 109),(R Z5060 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1754,(R Z7271 u64 64),Z1754,Z1754⟩,(R u49 Z2505 49),Z3654⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z5272,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1943,(R (R Z7452 u64 64) u92 92),Z1943,Z1943⟩,(R u113 Z2726 113),(R (R Z4053 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4088 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u92 92),Z5712,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1991,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1991,Z1991⟩,(R u56 Z2789 56)⟩,⟨⟨(R u1 Z201 1),(R (R Z4745 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1323,Z6528,Z1323,Z1323⟩,⟨Z2171,(R Z7777 u30 30),Z2171,Z2171⟩,(R u109 Z3141 109)⟩,⟨⟨Z394,(R (R Z4981 u12 12) u76 76),Z394,Z394⟩,⟨Z1576,(R (R Z7112 u24 24) u88 88),Z1576,Z1576⟩,(R u109 Z2327 109),Z3375⟩,⟨⟨Z755,(R Z5121 u78 78),Z755,Z755⟩,⟨(R u107 Z1815 107),(R (R Z7344 u16 16) u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2530 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4166 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z5774,Z1127,Z1127⟩,⟨Z2043,(R (R (R Z7650 u24 24) u88 88) u92 92),Z2043,Z2043⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R Z270 u22 22),Z4878,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u91 Z1398 91),(R (R Z6778 u16 16) u64 64),(R u91 Z1398 91),(R u91 Z1398 91)⟩,Z2206,Z3188⟩,⟨⟨Z465,(R (R Z5012 u12 12) u76 76),Z465,Z465⟩,⟨(R u87 Z1612 87),(R (R Z7187 u16 16) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u109 Z2360 109),Z3464⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z5158 u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1866,(R (R Z7382 u16 16) u64 64),Z1866,Z1866⟩,(R u113 Z2604 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1188 87),(R Z6199 u30 30),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2060,(R (R Z7674 u24 24) u88 88),Z2060,Z2060⟩,(R u124 Z2976 124)⟩,⟨⟨Z309,(R (R (R Z4922 u12 12) u22 22) u76 76),Z309,Z309⟩,⟨Z1493,(R Z6843 u92 92),Z1493,Z1493⟩,(R u107 Z2239 107),(R Z3236 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z5035 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R (R Z7237 u24 24) u64 64) u88 88),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R (R Z2459 u16 16) u64 64),Z3596⟩,⟨⟨Z931,Z5198,Z931,Z931⟩,⟨Z1888,(R (R Z7430 u24 24) u88 88),Z1888,Z1888⟩,(R u49 Z2687 49),Z3881⟩⟩,⟨⟨⟨Z160,Z4648,Z160,Z160⟩,⟨Z1286,Z6308,Z1286,Z1286⟩,⟨Z2086,(R (R Z7704 u30 30) u64 64),Z2086,Z2086⟩,(R u124 Z3092 124)⟩,⟨⟨(R u87 Z346 87),(R (R Z4945 u12 12) u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1549,(R (R (R Z6973 u24 24) u30 30) u88 88),Z1549,Z1549⟩,(R u45 Z2310 45),Z3300⟩,⟨⟨Z676,(R Z5071 u78 78),Z676,Z676⟩,⟨Z1769,(R Z7289 u64 64),Z1769,Z1769⟩,(R u113 Z2509 113),Z3671⟩,⟨⟨Z992,Z5305,Z992,Z992⟩,⟨Z1959,(R Z7458 u30 30),Z1959,Z1959⟩,(R u56 Z2745 56),(R (R Z4060 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4100 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5723,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1995,(R (R (R Z7633 u24 24) u88 88) u92 92),Z1995,Z1995⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z225 65),(R Z4751 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1340,(R Z6574 u30 30),Z1340,Z1340⟩,⟨Z2178,(R (R Z7790 u30 30) u64 64),Z2178,Z2178⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z402 u88 88),(R (R Z4985 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u87 Z1600 87),(R Z7162 u64 64),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u45 Z2331 45),Z3392⟩,⟨⟨Z774,(R Z5138 u78 78),Z774,Z774⟩,⟨(R u107 Z1828 107),(R (R Z7356 u16 16) u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2551 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,Z5791,Z1138,Z1138⟩,⟨Z2048,(R (R (R Z7654 u24 24) u30 30) u88 88),Z2048,Z2048⟩,(R u49 Z2908 49)⟩,⟨⟨Z276,(R (R (R (R Z4906 u12 12) u22 22) u76 76) u78 78),Z276,Z276⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z6792 u64 64),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,(R u43 Z2214 43),Z3200⟩,⟨⟨Z478,(R (R Z5016 u12 12) u76 76),Z478,Z478⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z7193 u30 30),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u45 (R u43 Z2383 43) 45),Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5165 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,(R (R Z7394 u16 16) u64 64),Z1873,Z1873⟩,(R u113 Z2617 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4514,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1193 87),(R Z6250 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2064,(R (R Z7679 u24 24) u88 88),Z2064,Z2064⟩,(R u124 Z2983 124)⟩,⟨⟨(R u87 Z329 87),(R (R Z4928 u12 12) u76 76),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1503,(R Z6851 u30 30),Z1503,Z1503⟩,(R u43 Z2244 43),Z3246⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5041 u12 12) u76 76),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R Z1676 u88 88) u92 92),(R (R Z7248 u30 30) u92 92),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,Z2479,Z3616⟩,⟨⟨Z936,Z5240,Z936,Z936⟩,⟨(R u45 Z1904 45),(R Z7434 u92 92),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2708 113),Z3886⟩⟩,⟨⟨⟨Z177,Z4704,Z177,Z177⟩,⟨(R u91 Z1293 91),(R Z6348 u64 64),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R Z2096 u120 120),(R (R Z7736 u30 30) u92 92),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩,⟨⟨Z357,(R (R Z4951 u12 12) u76 76),Z357,Z357⟩,⟨Z1556,(R (R Z6979 u24 24) u88 88),Z1556,Z1556⟩,(R u109 Z2314 109),(R u124 Z3309 124)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5083 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1774,(R Z7301 u16 16),Z1774,Z1774⟩,(R u113 Z2513 113),Z3680⟩,⟨⟨Z999,Z5373,Z999,Z999⟩,⟨Z1967,(R Z7478 u64 64),Z1967,Z1967⟩,Z2769,(R (R (R Z4064 u12 12) u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4116 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1071 87),Z5753,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2020,(R (R Z7640 u24 24) u88 88),Z2020,Z2020⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z239 65),(R Z4761 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,(R Z6697 u64 64),Z1350,Z1350⟩,⟨Z2198,(R Z7829 u64 64),Z2198,Z2198⟩,(R Z3179 u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z5002 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1604 91),(R (R Z7178 u16 16) u92 92),(R u91 Z1604 91),(R u91 Z1604 91)⟩,(R u45 Z2335 45),Z3451⟩,⟨⟨Z812,(R Z5148 u78 78),Z812,Z812⟩,⟨Z1849,(R (R Z7362 u16 16) u30 30),Z1849,Z1849⟩,(R u113 Z2555 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4224,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),Z5845,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2052 56),(R (R (R (R Z7659 u24 24) u30 30) u64 64) u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z2942 u123 123)⟩,⟨⟨Z286,(R (R (R Z4912 u12 12) u76 76) u78 78),Z286,Z286⟩,⟨Z1424,(R (R (R Z6819 u24 24) u88 88) u92 92),Z1424,Z1424⟩,(R u43 Z2224 43),Z3207⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5023 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z7227 u24 24) u88 88),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,(R u109 (R u107 Z2409 107) 109),Z3524⟩,⟨⟨(R Z906 u22 22),(R Z5172 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1878,(R Z7402 u30 30),Z1878,Z1878⟩,(R u56 Z2647 56),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4548,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z6266 u16 16),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u56 Z2068 56),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u124 Z2987 124)⟩,⟨⟨Z333,(R (R Z4932 u12 12) u76 76),Z333,Z333⟩,⟨Z1513,(R (R Z6889 u24 24) u88 88),Z1513,Z1513⟩,(R u124 (R u107 Z2271 107) 124),Z3261⟩,⟨⟨(R u45 Z628 45),(R (R Z5049 u12 12) u76 76),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7257 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2483,Z3632⟩,⟨⟨(R u91 Z970 91),Z5261,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u109 Z1925 109),(R (R Z7444 u30 30) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2718 113),Z4020⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4735 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1309,(R (R (R Z6456 u24 24) u88 88) u92 92),Z1309,Z1309⟩,⟨(R Z2101 u120 120),(R (R Z7753 u64 64) u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4957 u12 12) u22 22) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1566 u78 78),Z7010,(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u109 Z2319 109),Z3322⟩,⟨⟨(R Z746 u16 16),(R (R Z5095 u22 22) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,(R (R (R (R Z7334 u16 16) u24 24) u30 30) u88 88),Z1780,Z1780⟩,(R u113 Z2517 113),Z3688⟩,⟨⟨Z1009,Z5410,Z1009,Z1009⟩,⟨Z1979,(R (R Z7506 u24 24) u88 88),Z1979,Z1979⟩,Z2779,(R (R Z4077 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4082 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5627,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1986,(R Z7526 u92 92),Z1986,Z1986⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z193 u76 76),(R (R Z4742 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1317,(R (R Z6476 u24 24) u88 88),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7774 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z388,(R (R (R Z4964 u12 12) u22 22) u76 76),Z388,Z388⟩,⟨(R Z1571 u78 78),(R (R (R Z7056 u16 16) u24 24) u88 88),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u109 Z2324 109),Z3337⟩,⟨⟨Z751,(R Z5118 u78 78),Z751,Z751⟩,⟨(R u43 Z1792 43),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2526 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4148 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1083 87),Z5766,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2032,(R (R (R Z7647 u24 24) u88 88) u92 92),Z2032,Z2032⟩,(R u56 Z2852 56)⟩,⟨⟨Z262,Z4859,Z262,Z262⟩,⟨(R Z1356 u92 92),(R Z6763 u64 64),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2203,(R Z7842 u64 64),Z2203,Z2203⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z5007 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z7184 u16 16),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R u109 Z2356 109),Z3458⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z5155 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1859,(R (R (R Z7369 u16 16) u30 30) u64 64),Z1859,Z1859⟩,Z2575,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4252,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1185 87),(R Z6038 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2057 56),(R (R Z7668 u24 24) u88 88),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2965⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4919 u12 12) u76 76) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1490 u30 30),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u107 Z2234 107),(R Z3232 u64 64)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5030 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1654,(R (R Z7234 u24 24) u88 88),Z1654,Z1654⟩,(R Z2456 u64 64),Z3589⟩,⟨⟨Z927,(R Z5185 u78 78),Z927,Z927⟩,⟨Z1885,(R (R (R Z7425 u24 24) u30 30) u88 88),Z1885,Z1885⟩,Z2670,Z3878⟩⟩,⟨⟨⟨Z141,Z4588,Z141,Z141⟩,⟨(R u91 Z1281 91),(R (R Z6292 u16 16) u64 64),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2080,(R Z7699 u30 30),Z2080,Z2080⟩,(R u43 Z3016 43)⟩,⟨⟨(R u87 Z342 87),(R (R Z4941 u12 12) u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1518,(R (R Z6922 u16 16) u92 92),Z1518,Z1518⟩,(R u45 Z2300 45),Z3294⟩,⟨⟨(R u109 Z663 109),(R Z5062 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1755,(R Z7277 u64 64),Z1755,Z1755⟩,(R u113 Z2506 113),Z3665⟩,⟨⟨(R u91 Z982 91),Z5276,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1947,(R Z7453 u30 30),Z1947,Z1947⟩,Z2731,(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4092 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5715,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1992,(R Z7599 u30 30),Z1992,Z1992⟩,(R u56 Z2792 56)⟩,⟨⟨(R u1 Z206 1),(R (R Z4746 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1327,(R Z6564 u92 92),Z1327,Z1327⟩,⟨Z2175,(R Z7782 u30 30),Z2175,Z2175⟩,(R u109 Z3143 109)⟩,⟨⟨Z397,(R (R Z4982 u12 12) u76 76),Z397,Z397⟩,⟨Z1582,(R (R Z7144 u30 30) u64 64),Z1582,Z1582⟩,(R u109 Z2328 109),Z3378⟩,⟨⟨Z758,(R Z5122 u78 78),Z758,Z758⟩,⟨(R u107 Z1818 107),(R (R Z7352 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2532 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4168 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,Z5778,Z1128,Z1128⟩,⟨Z2044,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u92 92),Z2044,Z2044⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨(R Z271 u22 22),Z4884,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u91 Z1400 91),(R (R Z6781 u24 24) u88 88),(R u91 Z1400 91),(R u91 Z1400 91)⟩,(R u43 Z2210 43),Z3195⟩,⟨⟨Z466,(R (R Z5013 u12 12) u76 76),Z466,Z466⟩,⟨(R u87 Z1613 87),(R (R Z7190 u24 24) u88 88),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u109 Z2361 109),Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1867,(R Z7385 u16 16),Z1867,Z1867⟩,(R u113 Z2605 113),Z3827⟩⟩,⟨⟨⟨Z87,(R Z4340 u22 22),Z87,Z87⟩,⟨(R u87 Z1189 87),(R Z6230 u64 64),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u56 Z2061 56),(R (R Z7675 u24 24) u88 88),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z2978⟩,⟨⟨Z318,(R (R Z4924 u12 12) u76 76),Z318,Z318⟩,⟨Z1497,(R (R Z6847 u64 64) u92 92),Z1497,Z1497⟩,(R (R u107 Z2241 107) u123 123),Z3237⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z5036 u12 12) u76 76),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z7238 u92 92),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,(R (R Z2460 u16 16) u64 64),Z3613⟩,⟨⟨Z932,Z5236,Z932,Z932⟩,⟨Z1889,(R (R Z7431 u24 24) u88 88),Z1889,Z1889⟩,(R u49 Z2688 49),Z3882⟩⟩,⟨⟨⟨Z164,Z4676,Z164,Z164⟩,⟨Z1287,(R Z6312 u92 92),Z1287,Z1287⟩,⟨Z2088,(R Z7732 u64 64),Z2088,Z2088⟩,(R u124 Z3095 124)⟩,⟨⟨Z348,(R (R Z4946 u12 12) u76 76),Z348,Z348⟩,⟨Z1550,(R (R Z6975 u24 24) u88 88),Z1550,Z1550⟩,(R u45 Z2311 45),(R u124 Z3302 124)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5072 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1770,(R Z7292 u64 64),Z1770,Z1770⟩,(R u113 Z2510 113),Z3672⟩,⟨⟨Z993,Z5312,Z993,Z993⟩,⟨Z1962,(R Z7459 u30 30),Z1962,Z1962⟩,(R u56 Z2748 56),(R (R (R Z4061 u12 12) u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4102 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5738,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1996,(R (R (R Z7634 u24 24) u30 30) u88 88),Z1996,Z1996⟩,(R u87 Z2829 87)⟩,⟨⟨(R u65 Z226 65),(R (R Z4753 u22 22) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R Z6578 u30 30),Z1341,Z1341⟩,⟨Z2180,(R (R Z7793 u30 30) u64 64),Z2180,Z2180⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z403 u88 88),(R (R Z4986 u12 12) u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1601,(R Z7173 u16 16),Z1601,Z1601⟩,(R u45 Z2332 45),Z3394⟩,⟨⟨Z775,(R Z5143 u78 78),Z775,Z775⟩,⟨(R u107 Z1830 107),(R (R Z7358 u16 16) u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2552 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4210,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,Z5797,Z1139,Z1139⟩,⟨Z2049,(R (R (R Z7655 u24 24) u30 30) u88 88),Z2049,Z2049⟩,(R u113 Z2924 113)⟩,⟨⟨Z277,(R (R (R Z4908 u12 12) u76 76) u78 78),Z277,Z277⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R Z6794 u24 24) u88 88),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,(R u43 Z2221 43),Z3202⟩,⟨⟨(R Z483 u12 12),(R (R Z5019 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u91 Z1617 91),Z7196,(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u45 (R u43 Z2393 43) 45),Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5166 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,(R (R Z7396 u16 16) u64 64),Z1875,Z1875⟩,(R Z2626 u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4516,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1194 87),(R (R Z6254 u16 16) u92 92),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2065 56),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u124 Z2984 124)⟩,⟨⟨Z330,(R (R Z4929 u12 12) u76 76),Z330,Z330⟩,⟨Z1504,(R (R Z6855 u30 30) u64 64),Z1504,Z1504⟩,(R u43 Z2247 43),Z3252⟩,⟨⟨Z618,(R (R Z5042 u12 12) u76 76),Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7251 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2480,Z3618⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z5242,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1913,(R Z7435 u30 30),Z1913,Z1913⟩,(R u113 Z2712 113),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨Z179,Z4732,Z179,Z179⟩,⟨(R u91 Z1296 91),(R (R Z6356 u24 24) u88 88),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R Z2098 u120 120),(R (R Z7738 u30 30) u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨Z360,(R (R (R Z4953 u12 12) u22 22) u76 76),Z360,Z360⟩,⟨Z1558,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1558,Z1558⟩,(R u109 Z2315 109),(R Z3314 u120 120)⟩,⟨⟨(R Z696 u30 30),(R Z5086 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1775,(R (R Z7306 u16 16) u64 64),Z1775,Z1775⟩,(R u113 Z2514 113),Z3682⟩,⟨⟨Z1003,Z5376,Z1003,Z1003⟩,⟨Z1970,(R Z7488 u64 64),Z1970,Z1970⟩,Z2770,(R (R Z4069 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4117 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1072 87),Z5754,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2021,(R (R Z7641 u24 24) u88 88),Z2021,Z2021⟩,(R Z2834 u120 120)⟩,⟨⟨Z244,(R Z4763 u78 78),Z244,Z244⟩,⟨Z1351,(R Z6710 u64 64),Z1351,Z1351⟩,⟨Z2199,(R Z7831 u64 64),Z2199,Z2199⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5003 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1605 91),(R (R Z7179 u16 16) u30 30),(R u91 Z1605 91),(R u91 Z1605 91)⟩,(R u45 Z2336 45),Z3452⟩,⟨⟨Z813,(R Z5149 u78 78),Z813,Z813⟩,⟨Z1850,(R (R Z7363 u16 16) u30 30),Z1850,Z1850⟩,(R u113 Z2556 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4232,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),Z5856,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2053,(R (R Z7662 u24 24) u88 88),Z2053,Z2053⟩,Z2946⟩,⟨⟨Z289,(R (R (R Z4913 u12 12) u76 76) u78 78),Z289,Z289⟩,⟨(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z6820 u24 24) u30 30) u88 88),(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,(R u107 Z2226 107),Z3208⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5024 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z7228 u24 24) u88 88) u92 92),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2419 107) 109),Z3525⟩,⟨⟨Z920,(R Z5173 u78 78),Z920,Z920⟩,⟨Z1879,Z7406,Z1879,Z1879⟩,(R u124 Z2662 124),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4560,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6270 u16 16),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u56 Z2069 56),(R (R Z7688 u30 30) u92 92),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u87 Z334 87),(R (R Z4935 u12 12) u76 76),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1514,(R Z6900 u64 64),Z1514,Z1514⟩,(R u107 Z2273 107),(R Z3262 u123 123)⟩,⟨⟨(R u45 Z634 45),(R (R Z5050 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7259 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2484,Z3635⟩,⟨⟨(R u91 Z971 91),Z5266,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u109 Z1930 109),(R Z7447 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113),(R (R (R Z4049 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4736 u12 12) u22 22) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1310,(R (R (R Z6458 u24 24) u30 30) u88 88),Z1310,Z1310⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7757 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 Z3111 45)⟩,⟨⟨Z380,(R (R (R Z4958 u12 12) u22 22) u76 76),Z380,Z380⟩,⟨Z1567,(R Z7033 u64 64),Z1567,Z1567⟩,(R u109 Z2320 109),Z3325⟩,⟨⟨(R Z747 u16 16),(R (R Z5100 u22 22) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,(R (R (R Z7335 u16 16) u24 24) u88 88),Z1781,Z1781⟩,(R u113 Z2518 113),Z3707⟩,⟨⟨Z1018,(R Z5437 u22 22),Z1018,Z1018⟩,⟨Z1981,(R (R Z7507 u24 24) u88 88),Z1981,Z1981⟩,Z2780,(R (R Z4078 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4083 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5642,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1988,(R (R (R Z7569 u24 24) u30 30) u88 88),Z1988,Z1988⟩,(R Z2786 u120 120)⟩,⟨⟨(R u1 Z195 1),(R (R Z4743 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7775 u30 30) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z390,(R (R (R Z4965 u12 12) u22 22) u76 76),Z390,Z390⟩,⟨Z1572,(R Z7062 u16 16),Z1572,Z1572⟩,(R u109 Z2325 109),Z3357⟩,⟨⟨Z752,(R Z5119 u78 78),Z752,Z752⟩,⟨(R u43 Z1793 43),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2527 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,Z5769,Z1093,Z1093⟩,⟨Z2038,(R (R (R Z7648 u24 24) u88 88) u92 92),Z2038,Z2038⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z268 u22 22),Z4863,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1357 u92 92),(R (R (R Z6767 u16 16) u24 24) u88 88),(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2204,Z3185⟩,⟨⟨Z455,(R (R Z5010 u12 12) u76 76),Z455,Z455⟩,⟨(R u91 Z1610 91),(R Z7185 u16 16),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u109 Z2357 109),Z3460⟩,⟨⟨(R Z827 u78 78),(R Z5156 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1862,(R Z7375 u16 16),Z1862,Z1862⟩,Z2600,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4294,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1186 87),(R Z6170 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,(R (R (R Z7672 u24 24) u64 64) u88 88),Z2058,Z2058⟩,(R u124 Z2973 124)⟩,⟨⟨Z300,(R (R (R Z4920 u12 12) u76 76) u78 78),Z300,Z300⟩,⟨(R Z1491 u30 30),(R (R Z6839 u30 30) u92 92),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u107 Z2235 107),(R Z3234 u64 64)⟩,⟨⟨Z512,(R (R Z5031 u12 12) u76 76),Z512,Z512⟩,⟨Z1661,(R (R Z7235 u24 24) u88 88),Z1661,Z1661⟩,(R Z2457 u16 16),Z3591⟩,⟨⟨Z928,(R Z5186 u78 78),Z928,Z928⟩,⟨Z1886,(R (R Z7428 u24 24) u88 88),Z1886,Z1886⟩,(R u124 Z2674 124),Z3879⟩⟩,⟨⟨⟨Z147,Z4616,Z147,Z147⟩,⟨(R u91 Z1283 91),(R (R Z6302 u24 24) u88 88),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2082,(R Z7702 u30 30),Z2082,Z2082⟩,(R u124 Z3089 124)⟩,⟨⟨(R u87 Z343 87),(R (R Z4942 u12 12) u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1546,(R Z6928 u16 16),Z1546,Z1546⟩,(R u45 Z2301 45),(R u124 Z3296 124)⟩,⟨⟨(R u109 Z664 109),(R Z5063 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1756,Z7281,Z1756,Z1756⟩,(R u113 Z2507 113),Z3668⟩,⟨⟨Z989,Z5298,Z989,Z989⟩,⟨Z1950,(R Z7455 u30 30),Z1950,Z1950⟩,Z2734,(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4096 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5716,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1993,(R (R Z7604 u30 30) u64 64),Z1993,Z1993⟩,(R u56 Z2793 56)⟩,⟨⟨(R u1 Z207 1),(R (R Z4749 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1338,(R (R Z6566 u64 64) u92 92),Z1338,Z1338⟩,⟨Z2176,(R Z7785 u30 30),Z2176,Z2176⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z400 u88 88),(R (R Z4983 u12 12) u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1588,Z7159,Z1588,Z1588⟩,Z2329,Z3380⟩,⟨⟨Z772,(R Z5125 u78 78),Z772,Z772⟩,⟨(R u107 Z1819 107),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2549 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1130,Z5788,Z1130,Z1130⟩,⟨Z2046,(R (R (R Z7652 u24 24) u30 30) u88 88),Z2046,Z2046⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4904 u12 12) u76 76) u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u91 Z1403 91),(R Z6784 u30 30),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u43 Z2212 43),Z3197⟩,⟨⟨Z476,(R (R Z5014 u12 12) u76 76),Z476,Z476⟩,⟨Z1614,Z7191,Z1614,Z1614⟩,(R u109 Z2363 109),Z3467⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1869,(R Z7386 u16 16),Z1869,Z1869⟩,(R u113 Z2613 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4364 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1190 87),(R Z6232 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2062,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2062,Z2062⟩,Z2979⟩,⟨⟨(R Z323 u23 23),(R (R Z4926 u12 12) u76 76),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1498,(R Z6849 u30 30),Z1498,Z1498⟩,Z2242,Z3239⟩,⟨⟨(R u107 Z556 107),(R (R Z5037 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1674 u92 92),Z7246,(R Z1674 u92 92),(R Z1674 u92 92)⟩,Z2477,Z3614⟩,⟨⟨Z933,Z5237,Z933,Z933⟩,⟨Z1890,(R (R Z7432 u24 24) u88 88),Z1890,Z1890⟩,(R u49 Z2694 49),Z3884⟩⟩,⟨⟨⟨Z173,Z4692,Z173,Z173⟩,⟨Z1290,Z6344,Z1290,Z1290⟩,⟨Z2090,(R (R Z7733 u30 30) u92 92),Z2090,Z2090⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨Z353,(R (R Z4947 u12 12) u76 76),Z353,Z353⟩,⟨Z1552,(R (R Z6976 u24 24) u88 88),Z1552,Z1552⟩,(R u45 Z2312 45),(R u124 Z3303 124)⟩,⟨⟨(R Z693 u16 16),(R Z5075 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1771,(R (R (R Z7295 u16 16) u24 24) u88 88),Z1771,Z1771⟩,(R u113 Z2511 113),Z3675⟩,⟨⟨Z997,Z5368,Z997,Z997⟩,⟨Z1964,(R Z7473 u64 64),Z1964,Z1964⟩,(R Z2759 u22 22),(R (R (R Z4062 u12 12) u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4104 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5741,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2017,(R (R Z7638 u24 24) u88 88),Z2017,Z2017⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z232 65),(R Z4755 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R Z6594 u30 30),Z1342,Z1342⟩,⟨Z2195,(R (R Z7795 u30 30) u64 64),Z2195,Z2195⟩,Z3153⟩,⟨⟨(R Z404 u88 88),(R (R Z4989 u12 12) u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1602,(R Z7175 u16 16),Z1602,Z1602⟩,(R u45 Z2333 45),Z3399⟩,⟨⟨Z776,(R Z5146 u78 78),Z776,Z776⟩,⟨Z1833,(R (R Z7360 u16 16) u92 92),Z1833,Z1833⟩,(R u113 Z2553 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4212,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,Z5818,Z1140,Z1140⟩,⟨Z2050,(R (R (R Z7656 u24 24) u30 30) u88 88),Z2050,Z2050⟩,(R u113 Z2928 113)⟩,⟨⟨Z283,(R (R (R Z4910 u12 12) u76 76) u78 78),Z283,Z283⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z6797 u30 30),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,(R u43 Z2222 43),Z3205⟩,⟨⟨Z495,(R (R Z5020 u12 12) u76 76),Z495,Z495⟩,⟨(R u87 Z1618 87),Z7200,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3517⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1876,(R (R Z7397 u16 16) u64 64),Z1876,Z1876⟩,Z2628,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4524,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z6258 u16 16) u30 30),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u56 Z2066 56),(R (R Z7682 u24 24) u88 88),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u124 Z2985 124)⟩,⟨⟨Z331,(R (R Z4930 u12 12) u76 76),Z331,Z331⟩,⟨Z1509,(R Z6862 u64 64),Z1509,Z1509⟩,(R u107 Z2269 107),(R Z3258 u123 123)⟩,⟨⟨(R u45 Z622 45),(R (R Z5045 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7255 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2481,Z3619⟩,⟨⟨(R u87 Z968 87),Z5246,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1918 109),Z7442,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z180,(R (R (R Z4733 u12 12) u76 76) u78 78),Z180,Z180⟩,⟨Z1305,(R (R Z6402 u24 24) u88 88),Z1305,Z1305⟩,⟨(R Z2099 u120 120),(R (R Z7739 u30 30) u92 92),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z366,(R (R (R Z4955 u12 12) u22 22) u76 76),Z366,Z366⟩,⟨Z1560,(R Z7003 u30 30),Z1560,Z1560⟩,(R u109 Z2316 109),Z3317⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5089 u22 22) u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1778,(R (R Z7322 u16 16) u92 92),Z1778,Z1778⟩,(R u113 Z2515 113),Z3684⟩,⟨⟨Z1004,Z5377,Z1004,Z1004⟩,⟨Z1973,(R (R (R Z7502 u24 24) u88 88) u92 92),Z1973,Z1973⟩,Z2777,(R (R Z4071 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4118 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5756,Z1076,Z1076⟩,⟨Z2022,(R (R (R (R Z7643 u24 24) u30 30) u88 88) u92 92),Z2022,Z2022⟩,(R u56 Z2841 56)⟩,⟨⟨Z247,Z4775,Z247,Z247⟩,⟨Z1353,(R Z6712 u64 64),Z1353,Z1353⟩,⟨Z2200,(R Z7832 u64 64),Z2200,Z2200⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z5004 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1606 87),(R Z7180 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u45 Z2337 45),Z3454⟩,⟨⟨Z823,(R Z5150 u78 78),Z823,Z823⟩,⟨Z1853,(R (R Z7364 u16 16) u30 30),Z1853,Z1853⟩,(R u113 Z2557 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4246,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),Z5862,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2054,(R (R Z7663 u24 24) u88 88),Z2054,Z2054⟩,Z2952⟩,⟨⟨Z292,(R (R (R Z4914 u12 12) u76 76) u78 78),Z292,Z292⟩,⟨Z1466,(R (R Z6823 u24 24) u88 88),Z1466,Z1466⟩,(R u107 Z2228 107),Z3209⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5027 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R Z7229 u24 24) u30 30) u88 88),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,(R u109 (R u107 Z2420 107) 109),Z3557⟩,⟨⟨Z921,(R Z5176 u78 78),Z921,Z921⟩,⟨Z1880,(R Z7422 u64 64),Z1880,Z1880⟩,(R u124 Z2663 124),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4562,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6272 u16 16),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2076,(R Z7695 u92 92),Z2076,Z2076⟩,Z2991⟩,⟨⟨Z335,(R (R Z4936 u12 12) u76 76),Z335,Z335⟩,⟨Z1515,(R Z6901 u16 16),Z1515,Z1515⟩,(R u124 (R u107 Z2274 107) 124),(R Z3263 u123 123)⟩,⟨⟨(R u109 Z657 109),(R (R Z5056 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1731,(R Z7263 u30 30),Z1731,Z1731⟩,Z2485,Z3641⟩,⟨⟨Z972,Z5267,Z972,Z972⟩,⟨(R u109 Z1931 109),(R Z7448 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113),(R (R (R Z4050 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨Z190,(R (R Z4738 u12 12) u76 76),Z190,Z190⟩,⟨Z1311,(R (R Z6466 u24 24) u88 88),Z1311,Z1311⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7758 u64 64) u92 92),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z381,(R (R (R Z4959 u12 12) u22 22) u76 76),Z381,Z381⟩,⟨(R Z1568 u78 78),(R Z7035 u64 64),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R u109 Z2321 109),Z3326⟩,⟨⟨(R Z748 u16 16),(R (R Z5101 u22 22) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,(R (R (R Z7337 u16 16) u24 24) u88 88),Z1782,Z1782⟩,(R u113 Z2519 113),Z3708⟩,⟨⟨Z1019,(R Z5498 u22 22),Z1019,Z1019⟩,⟨Z1982,(R (R Z7508 u24 24) u88 88),Z1982,Z1982⟩,(R Z2781 u120 120),(R (R Z4079 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4084 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),Z5652,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1990,(R (R Z7572 u24 24) u88 88),Z1990,Z1990⟩,Z2787⟩,⟨⟨(R u1 Z200 1),(R (R Z4744 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1322,(R Z6496 u92 92),Z1322,Z1322⟩,⟨Z2155,(R Z7776 u30 30),Z2155,Z2155⟩,(R u109 Z3139 109)⟩,⟨⟨Z392,(R (R Z4980 u12 12) u76 76),Z392,Z392⟩,⟨Z1575,(R (R (R Z7109 u24 24) u30 30) u88 88),Z1575,Z1575⟩,(R u109 Z2326 109),Z3372⟩,⟨⟨Z753,(R Z5120 u78 78),Z753,Z753⟩,⟨(R u43 Z1804 43),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u49 Z2528 49),Z3738⟩⟩,⟨⟨⟨Z35,(R Z4162 u78 78),Z35,Z35⟩,⟨Z1126,Z5772,Z1126,Z1126⟩,⟨Z2041,(R (R (R Z7649 u24 24) u88 88) u92 92),Z2041,Z2041⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z269,Z4876,Z269,Z269⟩,⟨(R Z1359 u92 92),(R (R Z6770 u16 16) u30 30),(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2205,Z3186⟩,⟨⟨Z459,(R (R Z5011 u12 12) u76 76),Z459,Z459⟩,⟨(R u91 Z1611 91),(R Z7186 u16 16),(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R u109 Z2358 109),Z3462⟩,⟨⟨(R Z828 u76 76),(R Z5157 u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1864,(R (R Z7376 u16 16) u64 64),Z1864,Z1864⟩,(R u113 Z2602 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4296,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1187 87),(R Z6198 u30 30),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2059 56),(R (R Z7673 u24 24) u88 88),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u124 Z2975 124)⟩,⟨⟨Z307,(R (R Z4921 u12 12) u76 76),Z307,Z307⟩,⟨Z1492,(R Z6842 u92 92),Z1492,Z1492⟩,(R u107 Z2237 107),(R Z3235 u64 64)⟩,⟨⟨(R u43 Z530 43),(R (R Z5034 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1667,(R (R Z7236 u24 24) u88 88),Z1667,Z1667⟩,(R (R Z2458 u16 16) u64 64),Z3595⟩,⟨⟨Z930,(R Z5192 u78 78),Z930,Z930⟩,⟨Z1887,(R (R Z7429 u24 24) u88 88),Z1887,Z1887⟩,(R Z2677 u120 120),Z3880⟩⟩,⟨⟨⟨Z148,Z4644,Z148,Z148⟩,⟨(R u91 Z1284 91),(R (R Z6304 u24 24) u88 88),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2084,(R Z7703 u30 30),Z2084,Z2084⟩,(R u124 Z3090 124)⟩,⟨⟨(R u87 Z345 87),(R (R Z4944 u12 12) u76 76),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1547,(R Z6945 u64 64),Z1547,Z1547⟩,(R u45 Z2309 45),(R u124 Z3297 124)⟩,⟨⟨(R Z665 u78 78),(R Z5068 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1768,(R Z7282 u64 64),Z1768,Z1768⟩,(R u113 Z2508 113),Z3670⟩,⟨⟨Z991,Z5301,Z991,Z991⟩,⟨Z1956,(R Z7456 u30 30),Z1956,Z1956⟩,(R u56 Z2736 56),(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4098 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5718,Z1042,Z1042⟩,⟨Z1994,(R Z7632 u64 64),Z1994,Z1994⟩,(R u56 Z2795 56)⟩,⟨⟨(R u65 Z221 65),(R (R Z4750 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1339,(R (R Z6568 u64 64) u92 92),Z1339,Z1339⟩,⟨Z2177,(R (R Z7786 u30 30) u64 64),Z2177,Z2177⟩,(R u109 Z3147 109)⟩,⟨⟨Z401,(R (R Z4984 u12 12) u76 76),Z401,Z401⟩,⟨(R u91 Z1599 91),Z7160,(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R u45 Z2330 45),Z3388⟩,⟨⟨Z773,(R Z5126 u78 78),Z773,Z773⟩,⟨(R u107 Z1827 107),(R (R Z7355 u16 16) u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2550 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,Z5789,Z1131,Z1131⟩,⟨Z2047,(R (R (R Z7653 u24 24) u30 30) u88 88),Z2047,Z2047⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4905 u12 12) u76 76) u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z6788,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,(R u43 Z2213 43),Z3199⟩,⟨⟨Z477,(R (R Z5015 u12 12) u76 76),Z477,Z477⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z7192 u92 92),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R Z2381 u78 78),Z3491⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5163 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1870,(R (R Z7391 u16 16) u64 64),Z1870,Z1870⟩,(R u113 Z2614 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1192 87),(R (R (R Z6246 u16 16) u24 24) u88 88),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u56 Z2063 56),(R (R Z7678 u24 24) u88 88),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z2982⟩,⟨⟨Z328,(R (R Z4927 u12 12) u76 76),Z328,Z328⟩,⟨Z1499,(R Z6850 u30 30),Z1499,Z1499⟩,(R u43 Z2243 43),Z3241⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z5040 u12 12) u76 76),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R Z1675 u88 88),(R Z7247 u64 64),(R Z1675 u88 88),(R Z1675 u88 88)⟩,Z2478,Z3615⟩,⟨⟨Z934,Z5239,Z934,Z934⟩,⟨(R u45 Z1892 45),(R (R (R Z7433 u24 24) u64 64) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2700 49),Z3885⟩⟩,⟨⟨⟨Z174,Z4702,Z174,Z174⟩,⟨(R u91 Z1292 91),(R Z6346 u64 64),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2093,(R (R Z7735 u30 30) u92 92),Z2093,Z2093⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨Z354,(R (R Z4950 u12 12) u76 76),Z354,Z354⟩,⟨Z1554,(R (R Z6978 u24 24) u88 88),Z1554,Z1554⟩,(R u109 Z2313 109),Z3306⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5080 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1772,(R (R Z7298 u16 16) u30 30),Z1772,Z1772⟩,(R u113 Z2512 113),Z3677⟩,⟨⟨Z998,Z5372,Z998,Z998⟩,⟨Z1965,Z7477,Z1965,Z1965⟩,Z2768,(R (R (R Z4063 u12 12) u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4114 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1070 87),Z5742,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2018,(R (R Z7639 u24 24) u88 88),Z2018,Z2018⟩,(R u87 Z2832 87)⟩,⟨⟨(R u65 Z233 65),(R Z4758 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z6626 u64 64),Z1343,Z1343⟩,⟨Z2196,(R Z7802 u64 64),Z2196,Z2196⟩,Z3158⟩,⟨⟨(R Z405 u88 88),(R (R Z4990 u12 12) u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R (R Z7176 u16 16) u24 24) u88 88),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R u45 Z2334 45),Z3418⟩,⟨⟨Z811,(R Z5147 u78 78),Z811,Z811⟩,⟨Z1837,(R (R (R Z7361 u16 16) u64 64) u92 92),Z1837,Z1837⟩,(R u113 Z2554 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4220,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,Z5830,Z1141,Z1141⟩,⟨Z2051,(R (R (R Z7657 u24 24) u30 30) u88 88),Z2051,Z2051⟩,(R u113 Z2937 113)⟩,⟨⟨Z285,(R (R (R Z4911 u12 12) u76 76) u78 78),Z285,Z285⟩,⟨(R (R u91 Z1412 91) u123 123),Z6801,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,(R u43 Z2223 43),Z3206⟩,⟨⟨Z505,(R (R Z5022 u12 12) u76 76),Z505,Z505⟩,⟨Z1625,(R Z7201 u64 64),Z1625,Z1625⟩,(R u45 (R u43 Z2395 43) 45),Z3521⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5170 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1877,(R (R Z7399 u24 24) u88 88),Z1877,Z1877⟩,(R u56 Z2635 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4532,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z6260 u16 16) u30 30),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2067,(R (R (R Z7684 u24 24) u64 64) u88 88),Z2067,Z2067⟩,(R u124 Z2986 124)⟩,⟨⟨(R u87 Z332 87),(R (R Z4931 u12 12) u76 76),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1510,(R Z6883 u64 64),Z1510,Z1510⟩,(R u107 Z2270 107),(R Z3260 u123 123)⟩,⟨⟨(R u45 Z625 45),(R (R Z5046 u12 12) u76 76),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7256 u64 64) u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2482,Z3620⟩,⟨⟨(R u87 Z969 87),Z5258,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1924 109),(R Z7443 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113),Z4012⟩⟩,⟨⟨⟨Z186,(R (R Z4734 u12 12) u76 76),Z186,Z186⟩,⟨Z1307,(R (R (R Z6454 u24 24) u88 88) u92 92),Z1307,Z1307⟩,⟨(R Z2100 u120 120),(R (R (R Z7740 u30 30) u64 64) u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3105⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z4956 u12 12) u22 22) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1563,(R (R Z7008 u30 30) u64 64),Z1563,Z1563⟩,(R u109 Z2317 109),Z3321⟩,⟨⟨Z724,(R (R Z5094 u22 22) u78 78),Z724,Z724⟩,⟨Z1779,(R (R (R (R Z7333 u16 16) u24 24) u88 88) u92 92),Z1779,Z1779⟩,(R u113 Z2516 113),Z3686⟩,⟨⟨Z1005,Z5392,Z1005,Z1005⟩,⟨Z1975,(R (R (R Z7503 u24 24) u30 30) u88 88),Z1975,Z1975⟩,Z2778,(R (R Z4072 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4119 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,Z5761,Z1077,Z1077⟩,⟨Z2025,(R (R (R Z7645 u24 24) u88 88) u92 92),Z2025,Z2025⟩,(R u56 Z2843 56)⟩,⟨⟨Z249,Z4794,Z249,Z249⟩,⟨(R Z1354 u92 92),(R (R Z6719 u24 24) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2201,(R Z7839 u64 64),Z2201,Z2201⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5005 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1607 87),(R Z7181 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u45 Z2338 45),Z3455⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z5151 u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1856,(R (R Z7365 u16 16) u30 30),Z1856,Z1856⟩,(R u113 Z2558 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),(R Z5966 u16 16),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2055 56),(R (R Z7664 u24 24) u88 88),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2953⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1477,(R (R Z6824 u24 24) u88 88),Z1477,Z1477⟩,(R u107 Z2230 107),Z3210⟩,⟨⟨(R Z509 u76 76),(R (R Z5028 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7232 u24 24) u88 88),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u109 (R u107 Z2421 107) 109),Z3560⟩,⟨⟨Z922,(R Z5181 u78 78),Z922,Z922⟩,⟨Z1882,(R (R Z7423 u24 24) u88 88),Z1882,Z1882⟩,(R u124 Z2668 124),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z6278 u16 16),Z1254,Z1254⟩,⟨Z2077,(R (R Z7696 u64 64) u92 92),Z2077,Z2077⟩,Z2997⟩,⟨⟨(R u87 Z336 87),(R (R (R Z4937 u12 12) u22 22) u76 76),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1516,(R Z6916 u64 64),Z1516,Z1516⟩,(R u124 (R u107 Z2276 107) 124),(R u124 Z3291 124)⟩,⟨⟨(R u109 Z659 109),(R Z5057 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1742,(R (R Z7264 u30 30) u64 64),Z1742,Z1742⟩,Z2486,Z3653⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z5271,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1939,(R Z7451 u92 92),Z1939,Z1939⟩,(R u113 Z2725 113),(R (R (R Z4052 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4740 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1315,(R (R Z6470 u24 24) u88 88),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7768 u64 64) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z384,(R (R (R Z4960 u12 12) u22 22) u76 76),Z384,Z384⟩,⟨(R Z1569 u78 78),(R Z7036 u64 64),(R Z1569 u78 78),(R Z1569 u78 78)⟩,(R u109 Z2322 109),Z3327⟩,⟨⟨(R Z749 u16 16),(R Z5116 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,(R (R (R Z7338 u16 16) u24 24) u88 88),Z1784,Z1784⟩,(R u113 Z2521 113),Z3710⟩,⟨⟨Z1025,Z5607,Z1025,Z1025⟩,⟨Z1984,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1984,Z1984⟩,(R Z2782 u120 120),(R (R Z4080 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28305 ok28305)
