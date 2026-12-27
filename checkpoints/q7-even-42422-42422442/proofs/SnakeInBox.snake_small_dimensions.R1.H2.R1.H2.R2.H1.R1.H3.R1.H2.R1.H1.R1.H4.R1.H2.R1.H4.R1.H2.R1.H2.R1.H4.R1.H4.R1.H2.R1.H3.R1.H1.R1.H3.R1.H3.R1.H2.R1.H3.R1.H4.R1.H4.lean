import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s41943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 1044949473899970598) (lf 57349)) (node (lf 6789122479188201341064) (lf 954876383787122766) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840811) (lf 116009215262728) (lf 3959840811) (lf 3959840811)) (node (lf 1728711) (lf 1062937482385784844) (lf 1728711) (lf 1728711))) (node (node (lf 79791760533807327459983364) (lf 3457353) (lf 8707800052675719594040) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 900803493189877784) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 116010423418930) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 7674584203072756809742) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062946280693907620) (lf 900822184887795740) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595147913) (lf 1062965522885083192) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 801730904363253796) (lf 15906726093) (lf 15906726093))) (node (node (lf 7748434236364146507923) (lf 116559171977244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187605) (lf 9371783753541599313964) (lf 3557187605) (lf 3557187605)) (node (lf 100949364644899552838074382) (lf 7674593206973476683784) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056315) (lf 140751448309840) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3440927) (lf 7674674290458467172394) (lf 1204363)) (node (lf 837756402512576650) (lf 837748699420655632) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362559541) (lf 1062965519663857672) (lf 4362559541) (lf 4362559541)) (node (lf 14564368537) (lf 1044926382410612748) (lf 14564368537) (lf 14564368537))) (node (node (lf 2885787659) (lf 3375445) (lf 140753059217476) (lf 2885787659)) (node (lf 1333096279248781320) (lf 7822194189957278826520) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 614467) (lf 950367284521107492) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 747685509006147604) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854089) (lf 810727102260609040) (lf 26939175854089) (lf 26939175854089)) (node (lf 11476983951) (lf 1144026463994478620) (lf 11476983951) (lf 11476983951)) (node (lf 8560262142083443753096) (lf 1062965524495695952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114718415) (lf 1062940782262845478) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136283283) (lf 927848736225869854) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 7527109350565335220276) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465169) (lf 6789203534629336137736) (lf 5436465169) (lf 5436465169)) (node (lf 17248985325) (lf 1044928583044513828) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 4630814725) (lf 3522857) (lf 1153055656434892842) (lf 4630814725)) (node (lf 855771900802187406) (lf 7527046280379342618640) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564735) (lf 1071933684510777356) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1044931879968833548) (lf 2056347) (lf 2056347))) (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 7600923333064909127704) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 950356289807319082) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 7674584206371291693076) (lf 15638257831) (lf 15638257831))) (node (node (lf 88520417992841) (lf 734173610880778264) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362477613) (lf 7600869293167915466782) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162629) (lf 7674476113383164837896) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 936845490254381104) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563207) (lf 864793393975787578) (lf 2080563207) (lf 2080563207)) (node (lf 16577454265) (lf 7527136375461634375738) (lf 16577454265) (lf 16577454265)) (node (lf 696403) (lf 1044949471886704648) (lf 696403) (lf 696403)) (node (lf 1153061708850118846) (lf 9002812838871671652388) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 8707746005082144538672) (lf 9597689991)) (node (lf 417827) (lf 9371783738148436525072) (lf 417827) (lf 417827)) (node (lf 12819325087) (lf 950350790772703252) (lf 12819325087) (lf 12819325087)) (node (lf 140751985574048) (lf 8707800028486463782924) (lf 140751985574048) (lf 140751985574048))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416781) (lf 810742494416699420) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503843527) (lf 1062965522348212272) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1153019371074240532) (lf 7315742763) (lf 7315742763))) (node (node (lf 6493974569610265067656) (lf 94568939094044) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11289920815357093109794) (lf 7822338308443889827870) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 130305886871693) (lf 792721504474628104) (lf 130305886871693) (lf 130305886871693)) (node (lf 1103514964915290292) (lf 1062950677867495480) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84628054252196339615170568) (lf 900827140743299136) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 466997) (lf 7822320312737077985344) (lf 466997) (lf 466997)) (node (lf 1098997070630109332) (lf 1152999579327774732) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3514795) (lf 1153035864822644772) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 1099005863568244774) (lf 155655)) (node (lf 7969822190145161576584) (lf 684626310076760080) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124557991190806554) (lf 950356287525617672) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1630359) (lf 6125057699778824273932) (lf 1630359) (lf 1630359))) (node (node (lf 84122371432581) (lf 3375437) (lf 1071984267011932216) (lf 84122371432581)) (node (lf 15503515783) (lf 1143997876691763224) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 116012436684880) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925283) (lf 7674638246268285353998) (lf 1925283) (lf 1925283))) (node (node (lf 10671480971) (lf 3441023) (lf 10671480971) (lf 10671480971)) (node (lf 1062946280693858444) (lf 1144016568389681180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128107668906181) (lf 950373883335802942) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 1062939682751217700) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801122323) (lf 774706000279396382) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825639461) (lf 7822284272944942678060) (lf 3825639461) (lf 3825639461)) (node (lf 131405532717199) (lf 6494019600652427411464) (lf 131405532717199) (lf 131405532717199)) (node (lf 2089211) (lf 17181769888) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1044939578563608618) (lf 1597587)) (node (lf 1302559) (lf 954842291477118992) (lf 1302559) (lf 1302559)) (node (lf 3959857181) (lf 116009215295500) (lf 3959857181) (lf 3959857181)) (node (lf 1007709) (lf 7010528436916257636364) (lf 1007709) (lf 1007709))) (node (node (lf 10403029131) (lf 3490133) (lf 1099005866386817104) (lf 10403029131)) (node (lf 10994736881380184383522) (lf 7379508360984463310872) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1613893) (lf 1071972720797663268) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 828750302298963988) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361882121) (lf 878304191582781456) (lf 44531361882121) (lf 44531361882121)) (node (lf 16040419471) (lf 6641602572536254922782) (lf 16040419471) (lf 16040419471)) (node (lf 5302214667) (lf 130857453862995) (lf 5302214667) (lf 5302214667)) (node (lf 7449747505) (lf 801734202898137130) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136283269) (lf 878304193461829676) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322458773) (lf 7379562419573154644020) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436416017) (lf 7231952413996934955016) (lf 5436416017) (lf 5436416017)) (node (lf 16779215084) (lf 6789194542823244169252) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 13221568645) (lf 3260715) (lf 7674674293757002055728) (lf 13221568645)) (node (lf 10805829785) (lf 6862999522521609830416) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705567) (lf 950340894765252622) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 1153018271025725452) (lf 6241755165) (lf 6241755165))) (node (node (lf 80999653353768227677749252) (lf 3178861) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416811) (lf 7822338305145354944536) (lf 59926672416811) (lf 59926672416811)) (node (lf 7822338331541218279556) (lf 950367284923760682) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 1153012774004375572) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817679) (lf 810737553325326360) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288702993) (lf 7379535385880762466334) (lf 3288702993) (lf 3288702993)) (node (lf 51132458639373) (lf 720654014831771656) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007157) (lf 1098975076840013872) (lf 2007157) (lf 2007157))) (node (node (lf 1253527) (lf 900827140340645946) (lf 1253527) (lf 1253527)) (node (lf 12819259543) (lf 7527172404258653405242) (lf 12819259543) (lf 12819259543)) (node (lf 1990867) (lf 1153035862943596552) (lf 1990867) (lf 1990867)) (node (lf 17249067201) (lf 8707691955289546227748) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 1062977067220303920) (lf 10134610055)) (node (lf 1466531) (lf 7822284257551779889168) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 950360686377500692) (lf 140200551866527) (lf 140200551866527)) (node (lf 827427) (lf 1062977064804384780) (lf 827427) (lf 827427))) (node (node (lf 918828891648401546) (lf 3309941) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7315234829) (lf 918828887084204060) (lf 7315234829) (lf 7315234829)) (node (lf 1646665) (lf 950360688390766642) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 1044939577087213588) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252850312) (lf 102258473984028) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12148170899) (lf 6862999537914772619308) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 936836692550746120) (lf 130305886822541) (lf 130305886822541)) (node (lf 974951) (lf 882809991307231294) (lf 974951) (lf 974951))) (node (node (lf 84122774184073) (lf 927847087293972544) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 9371864829330008408128) (lf 4362543129) (lf 4362543129)) (node (lf 974937) (lf 7674512144379207122956) (lf 974937) (lf 974937)) (node (lf 3244301) (lf 140753058955300) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 7674638261661448142890) (lf 1138821)) (node (lf 1946378251) (lf 7084234350616960499728) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 950360685572194312) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 7010501415318493364236) (lf 5973385289) (lf 5973385289))) (node (node (lf 684626317392527492) (lf 3490125) (lf 1044949475510583358) (lf 684626317392527492)) (node (lf 2617548809) (lf 7084261376612771282968) (lf 2617548809) (lf 2617548809)) (node (lf 869299194036617376) (lf 130856044986478) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8929278100447367282850) (lf 1153022669206519822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955783) (lf 878285499884830736) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040468651) (lf 954868679756480540) (lf 16040468651) (lf 16040468651)) (node (lf 119311039013001) (lf 1098994320306765886) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 765703206855852070) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 810737553727979550) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557072917) (lf 7822320301741961707564) (lf 3557072917) (lf 3557072917)) (node (lf 1071971074416623758) (lf 8707628889501600137224) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114816755) (lf 7674593222366639472676) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 1153029268155433002) (lf 1409359877)) (node (lf 10551960982613777367054) (lf 6862900443329807499280) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362444829) (lf 950356287794053132) (lf 4362444829) (lf 4362444829)) (node (lf 614427) (lf 8707628891700623392780) (lf 614427) (lf 614427))) (node (node (lf 11476787339) (lf 3473751) (lf 140753327947884) (lf 11476787339)) (node (lf 12550774955) (lf 7084387477402337886232) (lf 12550774955) (lf 12550774955)) (node (lf 97926681115943859833552900) (lf 950360687585460262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 1062937482922655764) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907429028706310520840) (lf 878307490117713936) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16040583311) (lf 7527046288075924013086) (lf 16040583311) (lf 16040583311)) (node (lf 13758980235) (lf 1099008065611399276) (lf 13758980235) (lf 13758980235)) (node (lf 1657385143260282928) (lf 127554758639658) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7822230218758660702340) (lf 837768497676632116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 9371810779537410097204) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14027448521) (lf 8781478916191355863048) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902398014) (lf 8707655926492527198244) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3195187) (lf 1153022671488221232) (lf 11074183301)) (node (lf 106113677861009) (lf 7600869285471334072336) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117051) (lf 950352989393338382) (lf 140200686117051) (lf 140200686117051)) (node (lf 17248755921) (lf 8707691942095406694412) (lf 17248755921) (lf 17248755921))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3020251149) (lf 810734797835190300) (lf 3020251149) (lf 3020251149)) (node (lf 1630279) (lf 1071972721200316458) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 6789194534027151147028) (lf 15638249700) (lf 15638249700))) (node (node (lf 114908697043081) (lf 878307490654584856) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362477585) (lf 9371783745845017919518) (lf 4362477585) (lf 4362477585)) (node (lf 100344237589254090412032012) (lf 1152999579059339272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852433461) (lf 936846589766008882) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302679) (lf 927848738104918074) (lf 1302679) (lf 1302679)) (node (lf 855785096216887446) (lf 7600977394952135344186) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 64327135043605) (lf 140753058725896) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227907) (lf 8707718976887310499876) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1153051258790969392) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 7822320286348798918672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 127557510004756) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1153051256375050252) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 17043571204107) (lf 3408249) (lf 17043571204107) (lf 17043571204107)) (node (lf 95119232770189) (lf 837768490630152220) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101460469257547055112) (lf 127557510250546) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040943819) (lf 1153035863748902932) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812111379) (lf 105557411520540) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 7600869300864496861228) (lf 12550824083) (lf 12550824083)) (node (lf 1062962225558880396) (lf 140748226887688) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089207) (lf 1098982773421408318) (lf 2089207) (lf 2089207))) (node (node (lf 101715094462601) (lf 954870336271843392) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 7600977402648716738632) (lf 12953526425) (lf 12953526425)) (node (lf 974919) (lf 747685508469276684) (lf 974919) (lf 974919)) (node (lf 3375377) (lf 7674638259462424887334) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 9002803834970951778346) (lf 1138823)) (node (lf 10671579275) (lf 9371630615761105649680) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998078618) (lf 936823494854443016) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973286937) (lf 8781388846397831544844) (lf 5973286937) (lf 5973286937))) (node (node (lf 900803498022609030) (lf 3440975) (lf 1153052359242137662) (lf 900803498022609030)) (node (lf 3825606693) (lf 7084324427007554584600) (lf 3825606693) (lf 3825606693)) (node (lf 9445602264933327044768) (lf 950356289404665892) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315693605) (lf 140753058775054) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187857) (lf 878288798419763216) (lf 1187857) (lf 1187857)) (node (lf 12819243151) (lf 954873077803057180) (lf 12819243151) (lf 12819243151)) (node (lf 7969930299079227113608) (lf 127556502937668) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718443) (lf 855775199403425830) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371454885892) (lf 864780749256523806) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973740181) (lf 9371873825534146887724) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465229) (lf 7674638242969750470664) (lf 5436465229) (lf 5436465229)) (node (lf 16846250171) (lf 6494019616045590200356) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 1062977066817650730) (lf 2483134469)) (node (lf 105014166282383) (lf 6641602564839673528336) (lf 105014166282383) (lf 105014166282383)) (node (lf 1423172670513905692) (lf 950367282910494732) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 2056403) (lf 6789194529629104635916) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 7822257240352062128152) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377215173) (lf 1062965521677123622) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 6493992585651732906004) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724190736521) (lf 954870333050617872) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176731369614) (lf 6862999530218191224862) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1679437) (lf 6051162634893771505672) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 801737501433020464) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910035) (lf 927848737702264884) (lf 1677910035) (lf 1677910035)) (node (lf 12416606359) (lf 9371864822732938641460) (lf 12416606359) (lf 12416606359)) (node (lf 114912724066449) (lf 1044939576281907208) (lf 114912724066449) (lf 114912724066449)) (node (lf 141304358985967) (lf 7010564478907416199204) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1105927) (lf 3326259) (lf 8781505959779352690736) (lf 1105927)) (node (lf 864779649745617040) (lf 7379535378184181071888) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575583) (lf 127557509955598) (lf 12953575583) (lf 12953575583)) (node (lf 17181638864) (lf 1153025967607234572) (lf 17181638864) (lf 17181638864))) (node (node (lf 112711552835723) (lf 3457393) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 918821190502694940) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 950360688256548912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638233288) (lf 6789203541226405904404) (lf 15638233288) (lf 15638233288))) (node (node (lf 97317584773257) (lf 954870333587488792) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751766673) (lf 7822284265248361283614) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323595) (lf 1153002877594271752) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443547861) (lf 1098976176351641650) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 1144021520219095098) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107989974287171734) (lf 9371873833230728282170) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 134704738771093) (lf 6493893502061884063756) (lf 134704738771093) (lf 134704738771093)) (node (lf 3318163) (lf 1153029267752779812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 3293511) (lf 1153055656971763762) (lf 1677860873)) (node (lf 1026919682631049378) (lf 774702701744455704) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362543153) (lf 116009483894820) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 828750301896310798) (lf 1876163) (lf 1876163))) (node (node (lf 9731956875) (lf 3506553) (lf 9731956875) (lf 9731956875)) (node (lf 130304007577765) (lf 927840484519739420) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 950363987328352312) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1153055654958497812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 109964249595932) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 7379535393577343860780) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 7674584199774221926408) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1693418338862694456) (lf 127557308776528) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007061) (lf 1144024269602144328) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228341811) (lf 9371900864724097204300) (lf 4228341811) (lf 4228341811)) (node (lf 1777875) (lf 828750301762093068) (lf 1777875) (lf 1777875)) (node (lf 3522833) (lf 7674674288259443916838) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 8781587019075087368230) (lf 90117)) (node (lf 7969714099905612644488) (lf 1144027568137027662) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959775259) (lf 950349690455752712) (lf 3959775259) (lf 3959775259)) (node (lf 2023635) (lf 1071944681640542220) (lf 2023635) (lf 2023635))) (node (node (lf 84122371432583) (lf 3539273) (lf 8781587028970692018232) (lf 84122371432583)) (node (lf 1324114368157466630) (lf 918817891967795224) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 106115691323553) (lf 116010826072120) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892515) (lf 1153011674090078222) (lf 1892515) (lf 1892515))) (node (node (lf 10671497359) (lf 3359103) (lf 10671497359) (lf 10671497359)) (node (lf 8707655931444491223180) (lf 918836583665713180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311039013061) (lf 1071972722139840568) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726061) (lf 828752502127525924) (lf 15906726061) (lf 15906726061))) (node (node (lf 1220629) (lf 116561319460892) (lf 1220629) (lf 1220629)) (node (lf 7852171315) (lf 7379562415175108132908) (lf 7852171315) (lf 7852171315)) (node (lf 131405666967695) (lf 1044926382142177288) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523833459) (lf 129757942644844) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1335435) (lf 3473695) (lf 1044936280028676138) (lf 1335435)) (node (lf 1946378261) (lf 864770297587531792) (lf 1946378261) (lf 1946378261)) (node (lf 4362559533) (lf 1098994316682887176) (lf 4362559533) (lf 4362559533)) (node (lf 1777865) (lf 1153012773467504652) (lf 1777865) (lf 1777865))) (node (node (lf 5033271307) (lf 3391829) (lf 1153051260133146692) (lf 5033271307)) (node (lf 1333096279248764936) (lf 9371720692151699734552) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 1614019) (lf 950373881590972452) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 765699907515662356) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 878300893047848976) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040419495) (lf 954876376337989660) (lf 16040419495) (lf 16040419495)) (node (lf 1663051) (lf 1071972723750453328) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983758) (lf 1071947981517602854) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 99516071190661) (lf 954870333990141982) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 7600896326860307644468) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 7674647250169005228040) (lf 5436448841) (lf 5436448841)) (node (lf 140754267570412) (lf 8707628904894762926116) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 7674647272159237783600) (lf 9463472261)) (node (lf 855771900802154638) (lf 7600833256674315042832) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738356244511) (lf 1071972719187050508) (lf 35738356244511) (lf 35738356244511)) (node (lf 137453047988378) (lf 8707655913298387664908) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 42333143965709) (lf 3228003) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 7822284261949826400280) (lf 26941055131685) (lf 26941055131685)) (node (lf 125907840311429) (lf 950357389318963242) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 1044925283435839508) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316511015049) (lf 878288798956634136) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288702993) (lf 7822230222052832739358) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 1044912088490803208) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 127555161292848) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893331) (lf 864793387533336634) (lf 10268893331) (lf 10268893331)) (node (lf 12416508055) (lf 7600923351756606799930) (lf 12416508055) (lf 12416508055)) (node (lf 942163) (lf 8707800026287440527368) (lf 942163) (lf 942163)) (node (lf 1148555360443678910) (lf 1153019372147982372) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 1044949474571059248) (lf 10134560903)) (node (lf 1351843) (lf 7379562399781945344016) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 950352989795991572) (lf 17114325179) (lf 17114325179)) (node (lf 876645) (lf 8781587004781436207116) (lf 876645) (lf 876645))) (node (node (lf 774698310208405636) (lf 3178869) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3020201997) (lf 837764092583575580) (lf 3020201997) (lf 3020201997)) (node (lf 13893165191) (lf 1071972721602969648) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 7674674278363839266836) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674566190327676371080) (lf 94562496643100) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11289920812058490978322) (lf 7822347315643144585246) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 130306155323589) (lf 801728703729385480) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 1071957877122252856) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 918839888039215168) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 9371846814931498893376) (lf 3825639449) (lf 3825639449)) (node (lf 9002984002601856041108) (lf 720657313635139596) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 1062977066414997540) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 140753058971686) (lf 155659)) (node (lf 7969822190145161560200) (lf 6346364587667236257808) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911276699) (lf 792708307583631368) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023575) (lf 6272631652368769122316) (lf 2023575) (lf 2023575))) (node (node (lf 110510650499205) (lf 3391821) (lf 140753059119160) (lf 110510650499205)) (node (lf 15503515783) (lf 6346391613663047041048) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 15570567251) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 1153018271159943182) (lf 1990851) (lf 1990851))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879669927) (lf 900825483422728220) (lf 11879669927) (lf 11879669927)) (node (lf 119310502109321) (lf 127557510348862) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307497500845) (lf 1071946882005975076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004497941) (lf 774708756708950046) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639445) (lf 9371810775139363586092) (lf 3825639445) (lf 3825639445)) (node (lf 1071971074416656582) (lf 6789167505832317108232) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056435) (lf 1071986464424575084) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1153025969620500522) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 1143993478645252112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3959791645) (lf 950349690724188172) (lf 3959791645) (lf 3959791645)) (node (lf 680011) (lf 7231889365801174908940) (lf 680011) (lf 680011))) (node (node (lf 11476770955) (lf 3539285) (lf 140753059315792) (lf 11476770955)) (node (lf 10994736873683535806474) (lf 7600869289869380583448) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 46734412161093) (lf 140751649669156) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 855771900063236116) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398541) (lf 864770297587589136) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819161231) (lf 6862963501421172195358) (lf 12819161231) (lf 12819161231)) (node (lf 99740291179273090748661770) (lf 130857454690414) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315529777) (lf 855777398426681386) (lf 7315529777) (lf 7315529777))) (node (node (lf 810731505810817156) (lf 864785697394393132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 828761849185206420) (lf 7527136372163099492404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912858317001) (lf 7674674271766769500168) (lf 114912858317001) (lf 114912858317001)) (node (lf 17181868268) (lf 7231916400593078714404) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 1044936280431329328) (lf 10000375941)) (node (lf 106113677910161) (lf 7084360451406527102992) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575611) (lf 116009215311886) (lf 12953575611) (lf 12953575611)) (node (lf 778319) (lf 1044932979480477708) (lf 778319) (lf 778319))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 7822347312344609701912) (lf 3020251173) (lf 3020251173)) (node (lf 8412634141899923931268) (lf 950373881993625642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 6494019607249497178132) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559503) (lf 837759151089598488) (lf 114910844559503) (lf 114910844559503)) (node (lf 4362477585) (lf 7527109338470707314718) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 6493893499862860808200) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679253) (lf 140749300826160) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546515) (lf 918836589504331834) (lf 10671546515) (lf 10671546515)) (node (lf 16577454259) (lf 7600959380553625829434) (lf 16577454259) (lf 16577454259)) (node (lf 1728659) (lf 1062977064535949320) (lf 1728659) (lf 1728659)) (node (lf 2105537) (lf 9002839860469435924516) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 1071984266475061296) (lf 11208351879)) (node (lf 1351717) (lf 9371810759746200797200) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 950363984912433172) (lf 1564831) (lf 1564831)) (node (lf 876647) (lf 1071984264059142156) (lf 876647) (lf 876647))) (node (node (lf 918828891447050372) (lf 3342709) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292645) (lf 927836086473162780) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 950363986925699122) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 7674728321559367811092) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638256168252833928) (lf 102265520603164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16308936883) (lf 7084360466799689891884) (lf 16308936883) (lf 16308936883)) (node (lf 1062963875027697860) (lf 127554087354376) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114783987) (lf 936853186835775550) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 927847081589628992) (lf 101715094462613) (lf 101715094462613)) (node (lf 466969) (lf 7822347334334842257472) (lf 466969) (lf 466969)) (node (lf 729111) (lf 1044916486805815308) (lf 729111) (lf 729111)) (node (lf 3260685) (lf 1153051257985663012) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1044931881982099498) (lf 1204357)) (node (lf 3959660571) (lf 7379382255796850196496) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 828737104602660872) (lf 138001260109995) (lf 138001260109995)) (node (lf 729173) (lf 7674584201973245181964) (lf 729173) (lf 729173))) (node (node (lf 7379382255801213173892) (lf 3539277) (lf 8781587032269226901566) (lf 7379382255801213173892)) (node (lf 3825606695) (lf 7822131139562495524888) (lf 3825606695) (lf 3825606695)) (node (lf 1153027620231119024) (lf 134154579869812) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 1044949472289357838) (lf 1876069) (lf 1876069))) (node (node (lf 13892706439) (lf 89619861569552) (lf 13892706439) (lf 13892706439)) (node (lf 12819243175) (lf 1144019866924613660) (lf 12819243175) (lf 12819243175)) (node (lf 128107132035209) (lf 950373883738456132) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735147) (lf 792724804620124198) (lf 8523735147) (lf 8523735147))) (node (node (lf 46732801187861) (lf 878300893987373086) (lf 46732801187861) (lf 46732801187861)) (node (lf 7852171301) (lf 9371846803936382615596) (lf 7852171301) (lf 7852171301)) (node (lf 1071970524325265550) (lf 1153014972222357512) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114816747) (lf 1044926384021225508) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 1044949474168406058) (lf 2483101701)) (node (lf 88521357615247) (lf 7084261372214724771856) (lf 88521357615247) (lf 88521357615247)) (node (lf 3557138461) (lf 950357387305697292) (lf 3557138461) (lf 3557138461)) (node (lf 1007643) (lf 8781415867995595816972) (lf 1007643) (lf 1007643))) (node (node (lf 13624270987) (lf 3359067) (lf 140753462165614) (lf 13624270987)) (node (lf 11611234443) (lf 7379535382582227583000) (lf 11611234443) (lf 11611234443)) (node (lf 117111747322053) (lf 950367284655325222) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 1071944682177413140) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750796) (lf 900827137522073616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 855780697633505422) (lf 7600833264370896437278) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 15772278987) (lf 140753327775852) (lf 15772278987) (lf 15772278987)) (node (lf 202317522141232) (lf 1062942981286101034) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 954862087049461892) (lf 878304193998700596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296204436) (lf 7822320306140008218676) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912858284177) (lf 9002839845076273135624) (lf 114912858284177) (lf 114912858284177)) (node (lf 14093884496544365527102) (lf 9002803831672416895012) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3227955) (lf 7674701315354766327856) (lf 13221666949)) (node (lf 10805780625) (lf 7822230214356251344912) (lf 10805780625) (lf 10805780625)) (node (lf 1581247) (lf 950356287928270862) (lf 1581247) (lf 1581247)) (node (lf 14564335777) (lf 1153022669072302092) (lf 14564335777) (lf 14564335777))) (node (node (lf 81000834017453136398098436) (lf 3375473) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7315234859) (lf 837756396002066460) (lf 7315234859) (lf 7315234859)) (node (lf 5302198343) (lf 1098994318964588586) (lf 5302198343) (lf 5302198343)) (node (lf 128108541542600) (lf 7674638249566820237332) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97317584773261) (lf 900827138058944536) (lf 97317584773261) (lf 97317584773261)) (node (lf 12953460909) (lf 7379562407478526738462) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939109294114947084) (lf 720657313366704136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13724904574675183108148) (lf 127555295510578) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237127) (lf 954865386523361338) (lf 1237127) (lf 1237127)) (node (lf 1107989974287270054) (lf 7822338323837052616762) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 102762974726248130400632900) (lf 1153051256106614792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3252619) (lf 7674728330355460833316) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 1044936280565547058) (lf 13745036271623)) (node (lf 99517413499013) (lf 7600977371862391160848) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 1062965520469164052) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1153052355886694412) (lf 1892581) (lf 1892581))) (node (node (lf 17043571204103) (lf 3424633) (lf 17043571204103) (lf 17043571204103)) (node (lf 130303739125925) (lf 864790088797028380) (lf 130303739125925) (lf 130303739125925)) (node (lf 12101460473106039095304) (lf 1062965522482430002) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040943787) (lf 1099005862360285204) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 105564055535644) (lf 3422724115) (lf 3422724115)) (node (lf 16308986035) (lf 7822230229749414133804) (lf 16308986035) (lf 16308986035)) (node (lf 1062963875027648652) (lf 6272631650169745866760) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023655) (lf 936856485370658884) (lf 2023655) (lf 2023655))) (node (node (lf 88520954912905) (lf 1144019869408149568) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 7822338331533634011208) (lf 106115288703129) (lf 106115288703129)) (node (lf 581655) (lf 765699906978791436) (lf 581655) (lf 581655)) (node (lf 3408145) (lf 1044931881713664038) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1153018273038991402) (lf 1204359)) (node (lf 12550660251) (lf 711647907975233552) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998013082) (lf 950373879711924232) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 729113) (lf 1153011673955860492) (lf 729113) (lf 729113))) (node (node (lf 900803498022609028) (lf 3457359) (lf 1044949475913236548) (lf 900803498022609028)) (node (lf 3288637449) (lf 7379472332187444281368) (lf 3288637449) (lf 3288637449)) (node (lf 1153027619828400288) (lf 950357388916310052) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7852564549) (lf 1153051256509267982) (lf 7852564549) (lf 7852564549))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040583345) (lf 1144024264971190300) (lf 16040583345) (lf 16040583345)) (node (lf 8560226109437932765320) (lf 1062965523690389572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943823) (lf 882796797167697958) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980840616371656237060) (lf 878307491057238046) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025331) (lf 9371900847131911159852) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523155985) (lf 1044931879700398088) (lf 44535523155985) (lf 44535523155985)) (node (lf 17249034485) (lf 6789167521225479897124) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 140753059004458) (lf 4630618117)) (node (lf 87421577519247) (lf 6862963493724590800912) (lf 87421577519247) (lf 87421577519247)) (node (lf 1423172670513840156) (lf 950373879980359692) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 1728667) (lf 7010555458514021908492) (lf 1728667) (lf 1728667))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 12550758539) (lf 9371783742546483036184) (lf 12550758539) (lf 12550758539)) (node (lf 117111478853765) (lf 1071972720931880998) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 6567779561946705330196) (lf 16040927463) (lf 16040927463))) (node (node (lf 88520417992845) (lf 1144021517400522768) (lf 88520417992845) (lf 88520417992845)) (node (lf 1071961176731336846) (lf 7084360459103108497438) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 59928551710789) (lf 6272523563778688778248) (lf 59928551710789) (lf 59928551710789)) (node (lf 111830139851395719213236274) (lf 828759099197292592) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080579607) (lf 1144013272338382900) (lf 2080579607) (lf 2080579607)) (node (lf 16577405107) (lf 9371873829932193398836) (lf 16577405107) (lf 16577405107)) (node (lf 14027432081) (lf 1153025967338799112) (lf 14027432081) (lf 14027432081)) (node (lf 1153061709118619886) (lf 7674647265562168016932) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1153025970023153712) (lf 1006706695)) (node (lf 303139) (lf 7527109330774125920272) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1071972719321268238) (lf 17114341567) (lf 17114341567)) (node (lf 14497218720) (lf 1044942875085275148) (lf 14497218720) (lf 14497218720))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 927828389891653660) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893181639) (lf 950367285326413872) (lf 13893181639) (lf 13893181639)) (node (lf 1925227) (lf 7010564470111323176980) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 1144003925751349272) (lf 114909770817673) (lf 114909770817673)) (node (lf 105564995944592) (lf 9371810767442782191646) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724082829) (lf 738678308946083848) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443547829) (lf 855785095008075832) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428896601853558792) (lf 900825483422728227) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107989973884518550) (lf 9371900854828492554298) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 134704470204565) (lf 7674485122781442850828) (lf 134704470204565) (lf 134704470204565)) (node (lf 3326211) (lf 1044949473765752868) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3375433) (lf 7674701319752812838968) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 810731499300290584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047669808) (lf 116009618112550) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 936836692953399310) (lf 1876131) (lf 1876131))) (node (node (lf 113809185431691) (lf 3539321) (lf 113809185431691) (lf 113809185431691)) (node (lf 130304007577741) (lf 954862082686615580) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 950367285863284792) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 747687708834709540) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 112163272884252) (lf 12013707411) (lf 12013707411)) (node (lf 3825639475) (lf 7527109346167288709164) (lf 3825639475) (lf 3825639475)) (node (lf 100948774286038799349235726) (lf 1044925282630533128) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1693418338862694456) (lf 1062963872007028816) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101715631349897) (lf 954875282128011340) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228341803) (lf 9371900865823608832078) (lf 4228341803) (lf 4228341803)) (node (lf 1777863) (lf 882793497290637324) (lf 1777863) (lf 1777863)) (node (lf 3358995) (lf 1044936279760240678) (lf 3358995) (lf 3358995)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 1062977066549215270) (lf 155653)) (node (lf 7969822190145161576596) (lf 1144030864524427348) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8254873643) (lf 950350789967396872) (lf 8254873643) (lf 8254873643)) (node (lf 1728663) (lf 1098966279404814348) (lf 1728663) (lf 1728663))) (node (node (lf 110510650499207) (lf 3244363) (lf 1153035866164822072) (lf 110510650499207)) (node (lf 1368199) (lf 927825091356753944) (lf 1368199) (lf 1368199)) (node (lf 141300197744817) (lf 116011228725310) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 7674593210272011567118) (lf 1990891) (lf 1990891))) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062946280693907596) (lf 927843783054671900) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128107132035269) (lf 1098994319904112696) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900154029) (lf 936838893184614436) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074131) (lf 139648916504604) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987412517) (lf 7527136367765052981292) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532717255) (lf 8707610875103090622472) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523833451) (lf 130857454272622) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1597579) (lf 3490079) (lf 8707691958588081111082) (lf 1597579)) (node (lf 1946329101) (lf 900799095143366672) (lf 1946329101) (lf 1946329101)) (node (lf 4362559517) (lf 140751649439752) (lf 4362559517) (lf 4362559517)) (node (lf 1777817) (lf 6494019602851450667020) (lf 1777817) (lf 1777817))) (node (node (lf 2885804043) (lf 3424597) (lf 1062977069367787600) (lf 2885804043)) (node (lf 1400875) (lf 6862999526919656341528) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 127557510135844) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 792721505279934484) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398543) (lf 837759150552727568) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819193999) (lf 1144027563506122780) (lf 12819193999) (lf 12819193999)) (node (lf 5302231115) (lf 1098994321514725456) (lf 5302231115) (lf 5302231115)) (node (lf 7449976913) (lf 1098969579281874982) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108257235077) (lf 1144021518340046878) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 7822257255745224917044) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 1044932979212042248) (lf 44535388905489) (lf 44535388905489)) (node (lf 17181917428) (lf 8781415881189735350308) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 8707664940288851722288) (lf 10000343173)) (node (lf 855771350710796430) (lf 7822194185559232315408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823350956091) (lf 1098994316951322636) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 8781442889593360089100) (lf 6241820749) (lf 6241820749))) (node (node (lf 42334217707533) (lf 3309923) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703019) (lf 9371810764144247308312) (lf 3288703019) (lf 3288703019)) (node (lf 125908377182341) (lf 950360687853895722) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 9002749779680795328532) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059465) (lf 774708756306296856) (lf 114908697059465) (lf 114908697059465)) (node (lf 401453) (lf 9371756724247253647390) (lf 401453) (lf 401453)) (node (lf 59928820162573) (lf 8707493781512778776584) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846315699) (lf 1062946279820984368) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671562903) (lf 878307492936286266) (lf 10671562903) (lf 10671562903)) (node (lf 16577405095) (lf 7822284280641524072506) (lf 16577405095) (lf 16577405095)) (node (lf 1745107) (lf 8781587002582412951560) (lf 1745107) (lf 1745107)) (node (lf 2105599) (lf 7674674287159932289060) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 8707800048277673082928) (lf 11208302727)) (node (lf 1368227) (lf 7527136352371890192400) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 950356288330924052) (lf 12819325087) (lf 12819325087)) (node (lf 942181) (lf 9002947933666353479692) (lf 942181) (lf 942181))) (node (node (lf 918813498284261508) (lf 3228021) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7315234853) (lf 864785690750451740) (lf 7315234853) (lf 7315234853)) (node (lf 15503777927) (lf 1098994319367241776) (lf 15503777927) (lf 15503777927)) (node (lf 7181262891) (lf 1044936278552281108) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674638247921714299016) (lf 98966985670684) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92487031319405306755432466) (lf 9371873817837565493278) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912724033677) (lf 828750301493657608) (lf 114912724033677) (lf 114912724033677)) (node (lf 974963) (lf 1098979474886524984) (lf 974963) (lf 974963))) (node (node (lf 10330573028832560971784) (lf 918841539252813888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 7600977398250670227520) (lf 4362543129) (lf 4362543129)) (node (lf 1098995421161226388) (lf 6272559594774731063308) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227913) (lf 1071984265669754916) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 7010555475006696325162) (lf 77978150488493595035746308)) (node (lf 1269787) (lf 6641512492847125954576) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 950357387037261832) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108004269683425430) (lf 6493992581253686394892) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 110511187370117) (lf 3440973) (lf 8781713129760258621496) (lf 110511187370117)) (node (lf 3288653861) (lf 6641539518842936737816) (lf 3288653861) (lf 3288653861)) (node (lf 141300197695649) (lf 15570985120) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990819) (lf 7674674275065304383502) (lf 1990819) (lf 1990819))) (node (node (lf 13892706443) (lf 3506559) (lf 13892706443) (lf 13892706443)) (node (lf 12819243179) (lf 918839882200645660) (lf 12819243179) (lf 12819243179)) (node (lf 128106595131529) (lf 1062965523287736382) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 1098968479770247204) (lf 15906480301) (lf 15906480301))) (node (node (lf 46731190542357) (lf 774706001822973982) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852204085) (lf 7527172396562072010796) (lf 7852204085) (lf 7852204085)) (node (lf 936862535504150670) (lf 7674611221371986198536) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056427) (lf 140753327358060) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1044942877098541098) (lf 1089541)) (node (lf 10551960982613777399830) (lf 6346391609265000529936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362510381) (lf 950350790235832332) (lf 4362510381) (lf 4362510381)) (node (lf 1007699) (lf 7674611223571009454092) (lf 1007699) (lf 1007699))) (node (node (lf 13624254603) (lf 3359063) (lf 9003083079038570184784) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 7822230218754297856024) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681079912863791333380) (lf 950352991003951142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 936836693356052500) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398537) (lf 864780748316999696) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040583335) (lf 7084324430306089467934) (lf 16040583335) (lf 16040583335)) (node (lf 13893214411) (lf 134155989573748) (lf 13893214411) (lf 13893214411)) (node (lf 202317522370640) (lf 882798996190953514) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 954846693886673028) (lf 878307491996762156) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098979476296319140) (lf 7600923348458071916596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14027448525) (lf 1044936277746974728) (lf 14027448525) (lf 14027448525)) (node (lf 2089087) (lf 7674638258362913259556) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3326251) (lf 8707691961886615994416) (lf 11074117765)) (node (lf 10805829777) (lf 7379508356586416799760) (lf 10805829777) (lf 10805829777)) (node (lf 12953575611) (lf 950349690858405902) (lf 12953575611) (lf 12953575611)) (node (lf 1040479) (lf 7674674273965792755724) (lf 1040479) (lf 1040479))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 9371900836136794882072) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 127557510185002) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 1044928581970771988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 88520417976457) (lf 878304192119652376) (lf 88520417976457) (lf 88520417976457)) (node (lf 532529) (lf 7600896314765679738910) (lf 532529) (lf 532529)) (node (lf 59929625468941) (lf 6789041405042750504968) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679221) (lf 828760198708920370) (lf 7852679221) (lf 7852679221))) (node (node (lf 1237139) (lf 918841538850160698) (lf 1237139) (lf 1237139)) (node (lf 12013854871) (lf 7822320309438543102010) (lf 12013854871) (lf 12013854871)) (node (lf 1744981) (lf 1071984263790706696) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 1153022670682914852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 140753059053616) (lf 13355835527)) (node (lf 6778429477) (lf 7527172381168909221904) (lf 6778429477) (lf 6778429477)) (node (lf 2089151) (lf 950367283447365652) (lf 2089151) (lf 2089151)) (node (lf 942183) (lf 1099005861823414284) (lf 942183) (lf 942183))) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292621) (lf 954857684640038940) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101460473106039095364) (lf 950367285460631602) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726059) (lf 1044949472692011028) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 102259078152220) (lf 1204243) (lf 1204243)) (node (lf 102816485367955) (lf 7379508371979579588652) (lf 102816485367955) (lf 102816485367955)) (node (lf 936861435992506508) (lf 1062937482117349384) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023667) (lf 127556100816958) (lf 2023667) (lf 2023667))) (node (node (lf 88520954929289) (lf 927848738507571264) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 9371873836529263165504) (lf 12953526453) (lf 12953526453)) (node (lf 680007) (lf 8781316788803793485836) (lf 680007) (lf 680007)) (node (lf 3293453) (lf 1153052357497307172) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 8707655929791062081578) (lf 1335429)) (node (lf 3959676955) (lf 7600743184681767469072) (lf 3959676955) (lf 3959676955)) (node (lf 855786745484361882) (lf 950363984107126792) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385241) (lf 1044925282898968588) (lf 5973385241) (lf 5973385241))) (node (node (lf 900799099506311300) (lf 3359055) (lf 1062977068159828030) (lf 900799099506311300)) (node (lf 3288653833) (lf 6641602569237720039448) (lf 3288653833) (lf 3288653833)) (node (lf 1153027620231119008) (lf 950350791846445092) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 8781587005880947834894) (lf 7852630117) (lf 7852630117))) (node (node (lf 13892837519) (lf 79169333723152) (lf 13892837519) (lf 13892837519)) (node (lf 11879637135) (lf 918844280247222300) (lf 11879637135) (lf 11879637135)) (node (lf 128107668906121) (lf 127556502839364) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523735143) (lf 801732003874881574) (lf 8523735143) (lf 8523735143))) (node (node (lf 83417800140907063963435012) (lf 837759151492251678) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7852171285) (lf 7822338316140471222316) (lf 7852171285) (lf 7852171285)) (node (lf 1712209) (lf 6789194527430081380360) (lf 1712209) (lf 1712209)) (node (lf 17114816699) (lf 8707610890496253411364) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 8707800044979138199594) (lf 4630585349)) (node (lf 105014166282395) (lf 7822131135164449013776) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658630516849915559964) (lf 950360685840629772) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 104576584825608356753915930) (lf 9002776796880513089548) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476885643) (lf 3391835) (lf 140753864818804) (lf 11476885643)) (node (lf 15772000427) (lf 7527109335172172431384) (lf 15772000427) (lf 15772000427)) (node (lf 125907840344261) (lf 950373881725190182) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 1098966279941685268) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457605750792) (lf 918841536031588368) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071961176731369638) (lf 7822194193255813709854) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 13893197963) (lf 5239505895649074839560) (lf 13893197963) (lf 13893197963)) (node (lf 202317387923504) (lf 1098971778305130538) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 954862087250813060) (lf 864790095440904244) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819308723) (lf 9371846808334429126708) (lf 12819308723) (lf 12819308723)) (node (lf 14027448465) (lf 1153022668803866632) (lf 14027448465) (lf 14027448465)) (node (lf 14093884494345342271550) (lf 1153018272636338212) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221798021) (lf 3277107) (lf 1044939578966261808) (lf 13221798021)) (node (lf 12953329817) (lf 9371756716550672252944) (lf 12953329817) (lf 12953329817)) (node (lf 12953575583) (lf 950357387439915022) (lf 12953575583) (lf 12953575583)) (node (lf 17248755873) (lf 1044939576550342668) (lf 17248755873) (lf 17248755873))) (node (node (lf 95117487743115) (lf 3408241) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964941) (lf 864777994168942620) (lf 59926403964941) (lf 59926403964941)) (node (lf 4899528711) (lf 140751649718314) (lf 4899528711) (lf 4899528711)) (node (lf 128108541542600) (lf 8707655917696434176020) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114909770817677) (lf 918841536568459288) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879686289) (lf 7527136360068471586846) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114897932) (lf 6789068426640514777096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662549) (lf 1062947379332612146) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 954870335869190202) (lf 1253401) (lf 1253401)) (node (lf 1107989974287270038) (lf 9371864826031473524794) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 102762089264516544363790356) (lf 720654015100207116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3285391) (lf 1044942876695887908) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13745036271621) (lf 3293509) (lf 9002839868166017318962) (lf 13745036271621)) (node (lf 125906229502117) (lf 9371900831738748370960) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592313) (lf 1071972719723921428) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 792721504877281294) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739125901) (lf 900818886352863260) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101460473106039078920) (lf 1071972721737187378) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16846250155) (lf 140753058824212) (lf 16846250155) (lf 16846250155))) (node (node (lf 82814444134824463330082835) (lf 105557613084700) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308920467) (lf 9371756731943835041836) (lf 16308920467) (lf 16308920467)) (node (lf 1695823) (lf 6493992579054663139336) (lf 1695823) (lf 1695823)) (node (lf 206716105818200) (lf 127556503470148) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 101715631349909) (lf 1144021520621748288) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565532881048) (lf 9371900862525073948744) (lf 105565532881048) (lf 105565532881048)) (node (lf 974871) (lf 792721504743063564) (lf 974871) (lf 974871)) (node (lf 3440913) (lf 1153018272770555942) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1044932981493743658) (lf 1335431)) (node (lf 12550627475) (lf 774698303697944592) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 936823495659749384) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777877) (lf 6494001588452941152268) (lf 1777877) (lf 1777877))) (node (node (lf 1138699) (lf 3490127) (lf 8707800059272789360708) (lf 1138699)) (node (lf 3825508361) (lf 7527046284777389129752) (lf 3825508361) (lf 3825508361)) (node (lf 565315) (lf 950360687451242532) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1153052356020912142) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854093) (lf 878296495001272336) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040468623) (lf 927853678659469340) (lf 16040468623) (lf 16040468623)) (node (lf 8560262138234951729288) (lf 140751649931332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718439) (lf 936839992696242214) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190675) (lf 900827138461597726) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 7084387492795500675124) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 8707655911099364409352) (lf 5436465225) (lf 5436465225)) (node (lf 17249034477) (lf 7231889378995314442276) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 1153051258388316202) (lf 2483200005)) (node (lf 720663361889681550) (lf 7084324422609508073488) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1423169371576303644) (lf 127557509939212) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 2056395) (lf 7231916387398939181068) (lf 2056395) (lf 2056395))) (node (node (lf 15944059559947) (lf 3539291) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772115115) (lf 7379562404179991855128) (lf 15772115115) (lf 15772115115)) (node (lf 125907571875973) (lf 1098994318696153126) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 6789140490831622602772) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015053) (lf 89620398440472) (lf 97316511015053) (lf 97316511015053)) (node (lf 1071961176328683662) (lf 7379508364282998194206) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 42336231399437) (lf 6493884492663606050824) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 855780696961564720) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910023) (lf 1144021519816441908) (lf 1677910023) (lf 1677910023)) (node (lf 12819308711) (lf 9371900851529957670964) (lf 12819308711) (lf 12819308711)) (node (lf 14027399313) (lf 7674728314962298044424) (lf 14027399313) (lf 14027399313)) (node (lf 1153061709118619838) (lf 1044932981091090468) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 2617319431) (lf 3178813) (lf 7674728336952530599984) (lf 2617319431)) (node (lf 319523) (lf 7600896307069098344464) (lf 319523) (lf 319523)) (node (lf 140200686117023) (lf 116009215361044) (lf 140200686117023) (lf 140200686117023)) (node (lf 17181638816) (lf 8707745985290935238668) (lf 17181638816) (lf 17181638816))) (node (node (lf 112709673787525) (lf 3506545) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702989) (lf 954849988058529820) (lf 3288702989) (lf 3288702989)) (node (lf 15503794375) (lf 950373882396278832) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 7674647256766074994708) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844559497) (lf 1144021517937393688) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 7822320294045380313118) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 747685508200841224) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443416757) (lf 936849888300892216) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330573011789929414664) (lf 900825489529700416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1515577) (lf 7527172407557188288576) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109380) (lf 1044913188270882828) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3350935) (lf 8707800041680603316260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899086345) (lf 3408201) (lf 1044939579503132728) (lf 4899086345)) (node (lf 1026919682161262724) (lf 837753097467166744) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691389105) (lf 116009886548010) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 127554087403534) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739076749) (lf 1144013269854748700) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 950373882933149752) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 765702107344224292) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 113254932439068) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 7600896322462261133356) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929465358) (lf 8707601867903835865096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 206716105588792) (lf 1071971071261786192) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 119307817394313) (lf 954875284275494988) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341787) (lf 950336496316022792) (lf 4228341787) (lf 4228341787)) (node (lf 2023641) (lf 936836692819181580) (lf 2023641) (lf 2023641)) (node (lf 3178773) (lf 8707691956389057855526) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 1071984265803972646) (lf 90119)) (node (lf 7969822186296669536392) (lf 1144030866671910996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638576115755) (lf 950352988990685192) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 140748226920460) (lf 2023623) (lf 2023623))) (node (node (lf 110511187370119) (lf 3342667) (lf 1062977067757174840) (lf 110511187370119)) (node (lf 1892519) (lf 954846689523630104) (lf 1892519) (lf 1892519)) (node (lf 141300197744801) (lf 116011631378500) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925315) (lf 7674611224670521081870) (lf 1925315) (lf 1925315))) (node (node (lf 13892722831) (lf 3408255) (lf 13892722831) (lf 13892722831)) (node (lf 1062944631225090188) (lf 954865381221548060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455598217) (lf 950367286265937982) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 127554355986468) (lf 15906676941) (lf 15906676941))) (node (node (lf 46731190509587) (lf 139651063988252) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412501) (lf 7600923344060025405484) (lf 64324987412501) (lf 64324987412501)) (node (lf 113813078204559) (lf 1153012773199069192) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523833403) (lf 134155989155956) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1153022671085568042) (lf 1335443)) (node (lf 10478164980977407000588) (lf 918813493921284112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3959857197) (lf 950340894631034892) (lf 3959857197) (lf 3959857197)) (node (lf 14564270233) (lf 6789167508031340363788) (lf 14564270233) (lf 14564270233))) (node (node (lf 9597722763) (lf 3473749) (lf 1071984268622544976) (lf 9597722763)) (node (lf 10994520700901422022666) (lf 7084360455804573614104) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1663171) (lf 1062965521542905892) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 801728704534691860) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175837705) (lf 837748700024881168) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040583339) (lf 1144030862041055260) (lf 16040583339) (lf 16040583339)) (node (lf 7181295691) (lf 129757943062636) (lf 7181295691) (lf 7181295691)) (node (lf 7449976881) (lf 792727003643379754) (lf 7449976881) (lf 7449976881))) (node (node (lf 117110136316053) (lf 837764099630121004) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 9371783757939645825076) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 7010591485112017682440) (lf 5436448785) (lf 5436448785)) (node (lf 17181917420) (lf 1153014974101405732) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 11074084997) (lf 3244331) (lf 8781451916583824146480) (lf 11074084997)) (node (lf 88521357598865) (lf 9371720687753653223440) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823350956063) (lf 140751649472524) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 9002803818478277361676) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217805837) (lf 3342691) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 7822320290746845429784) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670172896167502018) (lf 950363986388828202) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 1153011674492731412) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773263) (lf 878296495538143256) (lf 97317584773263) (lf 97317584773263)) (node (lf 4362477613) (lf 7084387480700872769566) (lf 4362477613) (lf 4362477613)) (node (lf 59929625468997) (lf 1152998479547695112) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224480056519836713138) (lf 1071953479075741744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 900822190994817082) (lf 10268893319) (lf 10268893319)) (node (lf 12819259559) (lf 9371810782835944980538) (lf 12819259559) (lf 12819259559)) (node (lf 1728707) (lf 9002947931467330224136) (lf 1728707) (lf 1728707)) (node (lf 17249067201) (lf 1044936279626022948) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 9002947953457562779696) (lf 13355786375)) (node (lf 1400995) (lf 7600923328666862616592) (lf 1400995) (lf 1400995)) (node (lf 17114325179) (lf 950357387842568212) (lf 17114325179) (lf 17114325179)) (node (lf 827459) (lf 1153035863212032012) (lf 827459) (lf 827459))) (node (node (lf 7527046280383705464964) (lf 3277173) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 900814488306286620) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486430125394151096454) (lf 140751649767472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 9002839851673342902292) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638256168252850316) (lf 107214463729692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 9371900839435329765406) (lf 12550840499) (lf 12550840499)) (node (lf 130306155323533) (lf 855771899257929736) (lf 130306155323533) (lf 130306155323533)) (node (lf 1040503) (lf 140749837697080) (lf 1040503) (lf 1040503))) (node (node (lf 88520954929301) (lf 927847081589604387) (lf 88520954929301) (lf 88520954929301)) (node (lf 532537) (lf 7822338327135587500096) (lf 532537) (lf 532537)) (node (lf 729159) (lf 6493920523659648335884) (lf 729159) (lf 729159)) (node (lf 3178765) (lf 1099005863434027044) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 7231916403891613597738) (lf 1106053)) (node (lf 2080612379) (lf 6862873421732043227152) (lf 2080612379) (lf 2080612379)) (node (lf 138001528610987) (lf 828737103797354504) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777753) (lf 6789140486433576091660) (lf 1777753) (lf 1777753))) (node (node (lf 110511187435657) (lf 3457357) (lf 1153051259327840312) (lf 110511187435657)) (node (lf 3825524773) (lf 6862900447727854010392) (lf 3825524773) (lf 3825524773)) (node (lf 141300197630113) (lf 129756533358700) (lf 141300197630113) (lf 141300197630113)) (node (lf 1597603) (lf 1044936278149627918) (lf 1597603) (lf 1597603))) (node (node (lf 10671480967) (lf 3539327) (lf 10671480967) (lf 10671480967)) (node (lf 11879669903) (lf 927847081589604380) (lf 11879669903) (lf 11879669903)) (node (lf 128107668971721) (lf 1071972722542493758) (lf 128107668971721) (lf 128107668971721)) (node (lf 1067481769849749676) (lf 140748495519780) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801155093) (lf 878296495940796446) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 7600959372857044434988) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071971074416656526) (lf 1044928581165465608) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056379) (lf 140753461575790) (lf 2056379) (lf 2056379)))) (node (node (node (lf 872488965) (lf 3260709) (lf 8707746001783609655338) (lf 872488965)) (node (lf 10551960982613777399822) (lf 6641539514444890226704) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362510365) (lf 950352989259120652) (lf 4362510365) (lf 4362510365)) (node (lf 1007691) (lf 1044928581433901068) (lf 1007691) (lf 1007691))) (node (node (lf 10403045515) (lf 3424599) (lf 1071986469256413292) (lf 10403045515)) (node (lf 10994736881380117200906) (lf 9371756720948718764056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 97926681115941660810297348) (lf 950357389050527782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 127554087452692) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389073414974177288) (lf 864770297789153296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16040386703) (lf 7379472335485979164702) (lf 16040386703) (lf 16040386703)) (node (lf 15772262603) (lf 17181769939) (lf 15772262603) (lf 15772262603)) (node (lf 202317522370608) (lf 936842191719497770) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 954862087250813074) (lf 1144008874291871788) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098979476296319124) (lf 7822284277342989189172) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 114912858316945) (lf 8707691939896383438856) (lf 114912858316945) (lf 114912858316945)) (node (lf 14093884496544902529118) (lf 1044931881579446308) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3162419) (lf 8781478938181588418608) (lf 13221601413)) (node (lf 12953329823) (lf 7527082309176361648144) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405471) (lf 950350790370050062) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 1044936278015410188) (lf 778271) (lf 778271))) (node (node (lf 81000834017453136398098442) (lf 3342701) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403964965) (lf 774706000279355420) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 1062965521945559082) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542600) (lf 1153014973027663892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316510998665) (lf 864780748853870616) (lf 97316510998665) (lf 97316510998665)) (node (lf 401425) (lf 7822257243650597011486) (lf 401425) (lf 401425)) (node (lf 100344827939109294114947140) (lf 7674485120582419595272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852564565) (lf 855781796473192498) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 927843788759089210) (lf 10671546503) (lf 10671546503)) (node (lf 16577355943) (lf 9371846811632964010042) (lf 16577355943) (lf 16577355943)) (node (lf 51132995510293) (lf 1099005861554978824) (lf 51132995510293) (lf 51132995510293)) (node (lf 3187075) (lf 1044939578160955428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 9003074054247129382960) (lf 7305658333200028598407)) (node (lf 6778298373) (lf 7600959357463881646096) (lf 6778298373) (lf 6778298373)) (node (lf 17114325151) (lf 950373880517230612) (lf 17114325151) (lf 17114325151)) (node (lf 942187) (lf 140753058758668) (lf 942187) (lf 942187))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 130304007577771) (lf 1144008871808172060) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101424440460528091144) (lf 950373882530496562) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16846282987) (lf 8781587009179482718228) (lf 16846282987) (lf 16846282987))) (node (node (lf 1543675923) (lf 107214866432028) (lf 1543675923) (lf 1543675923)) (node (lf 133603213615283) (lf 7527082324569524437036) (lf 133603213615283) (lf 133603213615283)) (node (lf 1062963875027697804) (lf 1071944681372106760) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114783975) (lf 1071961175657136190) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715631349911) (lf 954868685058244672) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622745) (lf 9371900858127027437632) (lf 12416622745) (lf 12416622745)) (node (lf 679959) (lf 738678309214519308) (lf 679959) (lf 679959)) (node (lf 3326221) (lf 1153055656032239652) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 8781442906086034505770) (lf 1597573)) (node (lf 10671579283) (lf 7822104113566684741648) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078634) (lf 950367282642059272) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 729161) (lf 8707601870102859120652) (lf 729161) (lf 729161))) (node (node (lf 900803497552822404) (lf 3408207) (lf 140753059168318) (lf 900803497552822404)) (node (lf 3825524745) (lf 6862963498122637312024) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620231053472) (lf 950352990869733412) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7315693637) (lf 1071984264193359886) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600770206283894702214) (lf 107212047613968) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040468647) (lf 927851479636181020) (lf 16040468647) (lf 16040468647)) (node (lf 8560262142083443769540) (lf 127557510398020) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735119) (lf 828753601639153702) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840614172431630340) (lf 878304192522305566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 9371864818334892130348) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 7010555456314998652936) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315707) (lf 1153012775078117412) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1153035865225297962) (lf 1409392645)) (node (lf 88521357582479) (lf 9371657637358869921808) (lf 88521357582479) (lf 88521357582479)) (node (lf 1423172670513905708) (lf 950363984375562252) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1728715) (lf 1153014972490792972) (lf 1728715) (lf 1728715))) (node (node (lf 13624500363) (lf 3440987) (lf 1153052362329145452) (lf 13624500363)) (node (lf 102815948431499) (lf 7600896311467144855576) (lf 102815948431499) (lf 102815948431499)) (node (lf 112713432342661) (lf 127557510152230) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 140748226986004) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605734408) (lf 954852740864573456) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1071953479747289230) (lf 9371720695450234617886) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8634004080183119200394) (lf 720652915320127496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255348851) (lf 140748898172970) (lf 8255348851) (lf 8255348851))) (node (node (lf 1237015) (lf 878307492533633076) (lf 1237015) (lf 1237015)) (node (lf 12416606375) (lf 7822338320538517733428) (lf 12416606375) (lf 12416606375)) (node (lf 14027432137) (lf 7674701293364533772296) (lf 14027432137) (lf 14027432137)) (node (lf 115457101795695841518534718) (lf 6789203550022498926628) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7231862348606289805445) (lf 3309875) (lf 8707718983484380266544) (lf 7231862348606289805445)) (node (lf 12953329809) (lf 7084387473004291375120) (lf 12953329809) (lf 12953329809)) (node (lf 17114341567) (lf 950360685974847502) (lf 17114341567) (lf 17114341567)) (node (lf 17248690337) (lf 8707718963693170966540) (lf 17248690337) (lf 17248690337))) (node (node (lf 112709673787531) (lf 3441009) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288703013) (lf 900806791724777500) (lf 3288703013) (lf 3288703013)) (node (lf 6912860231) (lf 950357389721616432) (lf 6912860231) (lf 6912860231)) (node (lf 15638249672) (lf 1153018271562596372) (lf 15638249672) (lf 15638249672))) (node (node (lf 114910844559501) (lf 927848735823216664) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460881) (lf 7600923336363444011038) (lf 12953460881) (lf 12953460881)) (node (lf 114912724082885) (lf 7674512142180183867400) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662517) (lf 1071954578587369522) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301641) (lf 1144016570873266234) (lf 31337759301641) (lf 31337759301641)) (node (lf 1107986675349635222) (lf 7822347331036307374138) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 102762974726248130400632852) (lf 6272532573176966791180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293443) (lf 8707745998485074772004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852209157) (lf 3342661) (lf 1044949474705276978) (lf 40133852209157)) (node (lf 810742502000967812) (lf 711652306021744664) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362592305) (lf 1098994317488193556) (lf 4362592305) (lf 4362592305)) (node (lf 1990885) (lf 801728704132038670) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 3473785) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390243469) (lf 918833285130780700) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614661) (lf 1098994319501459506) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772246187) (lf 1153052356423565332) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 107215269134364) (lf 10134659219) (lf 10134659219)) (node (lf 8929061900174174208146) (lf 7084387488397454164012) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 61028331806735) (lf 6789140484234552836104) (lf 61028331806735) (lf 61028331806735)) (node (lf 206716105818168) (lf 140750643003460) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 101715094446217) (lf 918844288233209928) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 7822347340931912024140) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 801728703997820940) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3457297) (lf 1044932981225308198) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1153019372550635562) (lf 1597575)) (node (lf 12550627467) (lf 810727101253779472) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 127557509906440) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 7674593209172499939340) (lf 14564368585) (lf 14564368585))) (node (node (lf 1006739467) (lf 3539279) (lf 1062977068562481220) (lf 1006739467)) (node (lf 3825606665) (lf 7600833261072361553944) (lf 3825606665) (lf 3825606665)) (node (lf 581699) (lf 950363985986175012) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 738678309751390228) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 810737552788455440) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819194023) (lf 954875276826345500) (lf 12819194023) (lf 12819194023)) (node (lf 8560262142083443769480) (lf 127557510496336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911055) (lf 127554490204198) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235091) (lf 918841536971112478) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 7379535397975390371892) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523123217) (lf 1153018270757289992) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332141) (lf 7674611236765148987428) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 1153052357899960362) (lf 4630683653)) (node (lf 855771900802187414) (lf 7379472327789397770256) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1423172670111186972) (lf 1062965519932293132) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1663131) (lf 7674638245168773726220) (lf 1663131) (lf 1663131))) (node (node (lf 15944059559941) (lf 3318163) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 7527136356769936703512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125908377247941) (lf 140751649685542) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 7010501419716539875348) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059469) (lf 107212584484888) (lf 114908697059469) (lf 114908697059469)) (node (lf 1450033) (lf 7527082316872943042590) (lf 1450033) (lf 1450033)) (node (lf 59928551710733) (lf 6789032397843495747592) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 882802294725836848) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080563219) (lf 864793387331960867) (lf 2080563219) (lf 2080563219)) (node (lf 12819308695) (lf 7379562422871689527354) (lf 12819308695) (lf 12819308695)) (node (lf 941365585509941392) (lf 1044942874816839688) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153061709118554302) (lf 8781451909986754379812) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 2617368583) (lf 3244349) (lf 1044942877501194288) (lf 2617368583)) (node (lf 352291) (lf 7822257235954015617040) (lf 352291) (lf 352291)) (node (lf 1564859) (lf 950349691261059092) (lf 1564859) (lf 1564859)) (node (lf 17181573280) (lf 1044949472155140108) (lf 17181573280) (lf 17181573280))) (node (node (lf 112711552868493) (lf 3539313) (lf 112711552868493) (lf 112711552868493)) (node (lf 7315267629) (lf 1144001175226662940) (lf 7315267629) (lf 7315267629)) (node (lf 13490512007) (lf 127557510234160) (lf 13490512007) (lf 13490512007)) (node (lf 7315742795) (lf 9002812830075578630164) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844690577) (lf 107212987154460) (lf 114910844690577) (lf 114910844690577)) (node (lf 11289668610479358230546) (lf 9371846796239801221150) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 112713566560397) (lf 765699906710355976) (lf 112713566560397) (lf 112713566560397)) (node (lf 134705544077493) (lf 127555698163768) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028832560988180) (lf 900825483422752832) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543157) (lf 7600959383852160712768) (lf 4362543157) (lf 4362543157)) (node (lf 972894631594852500) (lf 8781289767206029213708) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3482023) (lf 8781587017975575740452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899151881) (lf 3424585) (lf 1044949475107930168) (lf 4899151881)) (node (lf 8412526040113556504708) (lf 864774695634042904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691389089) (lf 116010289201200) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990887) (lf 1071944681774759950) (lf 1990887) (lf 1990887))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 792728653582860428) (lf 864793387331960860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912455614601) (lf 127557510299704) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429720636300764741676) (lf 792723705108496420) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013756563) (lf 113262784528412) (lf 12013756563) (lf 12013756563)) (node (lf 3557187621) (lf 7822257251347178405932) (lf 3557187621) (lf 3557187621)) (node (lf 100949364644900102929432590) (lf 1153011673687425032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 206715971371064) (lf 1098992669026058320) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 119309428072601) (lf 1144026468625399884) (lf 119309428072601) (lf 119309428072601)) (node (lf 8254906427) (lf 950340894362599432) (lf 8254906427) (lf 8254906427)) (node (lf 1777815) (lf 127554087387148) (lf 1777815) (lf 1777815)) (node (lf 3227925) (lf 1044939578295173158) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p41943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f40288d57072a45ca893c379232636f424e82631b8646246e38695231a463c8c58d8d227a09f4016804d00a235046ab80a10a96449c8b582aca327098c02a86b304f9464634a854b0dfd463e1bc8263227a09e28c6d1891b8e370c1bc84391b32098c36e86e11b8a36348c5913504ee36f40268d410ae60ca4520c54b1481462e1bc826307060e546d18d5700a205ec13e867705620dda8c4c4390d62461e85f8dc1230b1aec36851838fa620e28bfc84d118f19c43ee88c6a2b7013416e8d40a2af07d46b451558dc20aa2374c6e90dd6190a89bc2c1087244dc6cc51458d2200ac145869100561dcc0e983d8a26f44a41548d410dc20bf46e1512981420b1c1534439a25244dc6d5915b1aae0e2c21c9155087245fc8ab9144a2ff097c895515787f644aa8a2d12904c645140269156a2f3213c47e88e2a28b456c6ab9129087244dc6d58d4108ea0c2c8be8d8ca2570c2c6c6480382e60d7a21cd1451b6e200c6e386b12252098c21c83f707f2368c1cf912a887344a46c091451b6e45e46c691371b5611d412e915b1aae45fc6a0822506220c3c6e28d4f0d72017c14188350f9e217421c51818faa21528bfd1291006371c358917784c645da8bcd129226e36ac8a28db708ea36044018dc70d6209748ad8d5704c60fec8bc917d844a02841688435054e45d68b5885ca28b360412e915b1aae44a48ba8dc3061a3634169917d005a013402a8d411b7a15cc11280a10d2e152c5b7914501a2368c3f3817308021f3c427835ea2fb200c6e386b1225245ee131827aa2f335048bbc04d04f545d640191739b8e45c63d08dc8a2d345ac3f351658946015435984caa2c7128c02a86b30999200e6c091631b811f663ec8802a2c7456c894913504c61a9c13d804d22c635046ab822522ca36f28b1d129226a36f435391631b46098c13c827b009a3504008869b22d2363405082d1228a14e48b7c70f22db19f4368516b91fa210a8b4c6ed06ce0afa8b3c6ed0e1d45966e185730a960ba4574516384ba456c6ab912902e61ce41b1884f0f9e21bc89a8dbd093a1a6c01f85d122c312bc27486d71b81457e356827aa2bb20dc47f8850a2b70144894915984c6455e89e827aa2ab0c4c6db514784c609da89fc1531ad144a613182f905ee0bac6e18d411b1a44fc8948dbd0d66451c13e514d8c4e147a8a3d1291b7a1acc17c8dc305ee35041758d8d227e028437082c106f2451c6ab91491b460e7c6e386951aae00dc11280a10dc20b0460d914d22a71bfc0689151919a453e45f87eca29b128c29c84cb099e452e30f85e0a29300dc11284a30142097c2008173055a210c3e787e70ffa03440cc85390b9a133a8a3c3790dc2097c1ce83a91b46371c2008739055a211c3e9885306c144a617b8d4105d6363405082f91b861b8412f82c10d2e152c89491451b46100415688430f9e232437f5145807612741ce839f1aae371c11285d101a212c48a1c7e9228323b4438512985ee350401d82f91b86152c34b849d05d6363489f80a10dc2097c160826304fa19dc3588dc70dfe232446587cf0fa6210c43882ad09620fdc20085d11b4644a46ab513f81421b8412f82c104c6004c016805504e601446de8d57093a1a5c2a5822501a21f9c3f487cf0fa6210c43882ad09620fdc20085d11b46371c89cc74106ed44de13191351b7a44e4016804d00a235046ab913d04f20de41cb83a51b46371c13081730e7217441128199226e1ff289ec6a71b8144ee11280d0a27344d46de826304ee09ec1bc83a3072e0e943498d571b46371c0b985d104c21ce43a988e3226f1f3c427836508020fe46c6830d1b6d44d613180550d6609ea899c8cb226323b4416512f8d3200f4138512d8dee02dc15f512b8e820ddc009827ea25305ec1bb51278fce21bc06881930961230e3e988c30ce129066a0833f1a9e059408e8a40a24b187432d51238fe24486482881ca23f1aec367511d8d561e8a5f8c741073e1d82537cd790722355a536ca6f0b52168c5364a6f97e229b42cc8a6e97e3169c2d08bf094e7168c8524a6d94e61674536511b87260e547615119816e190a3f0c7670efa1f7e23d88f311ea219a0f0c8f711f21f7c3f08881101e13cc2f981e0a22f17142f085df0e9212a43bf84f5222b23dc889c8db1101444631185bd0cb51b6600f800f0d5e133236bc6d90ce61b5a887c5c50c3a1832886c28d1af5442e2d6852d0b19442628484f90c1930de61b860ca20f412c3959086a20b43fc39147998f321e5c3485103a1960914290c2190055146e29085fb0a35440625185db0d5e133a87fc6f10dde190a87ec627040d43ee48088a2a1f3086405c50f78c8e175487ac227114b229447a8816a1e714942a850f18a6a164a877c717121a15e444ec7e1113943b612a8ad4a1d7136c29685ab0b1943a63c790e78562106a872c5b121c7136c2c850e189b616c42c650df8f2a1efa86ec5b70cb1436e3c787a8a1b31dc43ca87c321af0ca420d50d583c6434e40e8905100d434632782150f0e08bc867c7b1219b2094460890c882f1dcc348420b8dee190a100c20b0bfe080220ac4170c821052865c1cb042e0912864c6a30d9d431e38087070d2143161a885a7018604ca861c7030e121a42860c21b047d42fe6e28dc30e4e366285ec0a9015a190a85dc25f07f60aa285cc04b01c9) (q (ReplayFast.packedGroup 6 0x2946e2831d1a9d178e1dd83b9233a467c1348c1b0bc6371c3a0913902f646ec6e091bd0fab0fd48ad87608bc70ed46db83bb077246dc8ce919f02de35e41c991c31b82178c5788af307f611146c68afd0f120c443e145e382de35e41c985e3173a2dac1fd8d8d05da350411287d51aad47160fa83f48bc705bc6bc83930e92306c2128d690dae0fd4884862703ea36f42f18d570ba22e928e1d1bd233d47060bd91bf809606aa8dec48b1b91456e310915b0bbd46ee3518dc0a373306c26691091b8146de0b78d7904d246d48cf519da33e09a40b78d79233a46d617182cb05ca35046c68dc301561bb48d351b3861e46c66e28d4f0d7246be02f8282a35b0fec15482a70cd6001c14151ab8dc21bfa8cec16f1af2096c1cd8dc70d3a0de41cc8d57007a09c441888bf10ea46746e051a98d7a1a428cec16f1af20e6c6e3869d0732355c01e8c1b07720eec36b84e9221246728d3c2ed057d469626f802aa347028406851a18cfe19dc368519f82de35e46cc828d076e36028cecdbd233712742e884aea33337048cbc6a122e530760528c1ca1771b8c85d44cf8d5205bc6bc802d008200f401c8dbd1aae350425185db099d44de04f811d0191307612d82c3054d1f4e050816f1af236dc12d87d307f60a9a3e9c82902de35e401c8db704b6306c42387d310a630746c0913704e21994349869f051e37046de8dab0dae1b4427c85090d7a0fec30683b906c2368a89bcc1d1b020a940b780bb226e0c1a8c4c6a507ea0ee41dd81f922b7442430686bf0da944de89b8dc70d520de40b78d7918360a3c6d58dc10da21b5c1bf867f0d7e1af46d18761077244f630f860ca26f05bc1c98d78983b20a4152816f1af200e405d82651b821b0460e8da3226e456c89e8dbd2312370c8c8c6a10da1462624e816f1af200e4464886f0dc2152c8c884ad1b8e13a4864513d82de44f4183518780a6176c0d9513d8d8209940b78d79227a0e4c6e3515b82de35e434c869d0d3e370c6e38dbd227b1d0425190c2a26f1b040b78d7904b644da60ecdc10d8220a40b78d790072096c60e913784e21a4c3684c1d82de0dfc6bc4c1980a64402475c16f1af20dfc1db8da28fbb1f744754a41843e087401548e5889a1052471c25f07f611dc8be487180b200aa427c71b0d2120463718dc48f9b1f3400647cf843a106239bc25d06c119a625184cf8ad2133a21cc49d0d36174425842778aba190a0b7c4391b32098c0b782c1227a456c13d416f9482371c33487cf005a013402a80511a8236f40b78d5682e323f4427416f8ba21a6c1128dab04ee10e46cc8c1d183205bc21f84771b6e1cdc474817302e11cde39c8171876a368a0b7c5d10d36127442f87d30ffe21c44728199033612bc258875302de05c430c85490a7a1cdc31a88bd03c61f8e3f188108f9f29046e386691b56098c3e7873911c51f3e3348dab04c61f3c471cda3072e461a3e7d13d04ee46246ab817304c2238c3e7884f06ca10046c68a411b8e44dc6e1869504c609ec1788d41044a00dc47485cd0ba236f425184cf231f1ea4893c63d0add23a63a981990fb31f6447448e39482371c89b8dc30d2a46246ab827711c61d4c2e88dbd0d66449a89bd1891aae19a46d58a411b8e09dc13186ad04f609f417983971b1a368c12f84010e7205cc1b2913710a623b4423518b886e462c42751898cd236ac13183a3230f44f413e47d5a2ae0fd2334ca411b8e09dc21c8d9908f246246a091870faa198c33286690d3636f489a919305e6363405082ab1086211c3e787d310ba214c8c78d57073a368c2008360a31f350413b8225087d45861958d4ea2b301b430647d5a30e1ab48c48d410872366423c8a411b8e09dc131918f22c2456413e82f3073a36346ab825f0142089401b843f10ba217c43087cf0fa61f5442188e50fd60aac068866f0a721d4c2e685d11b7a465625184cea2c346246a084391b3211e45208dc704ee00b402a80511b7a355c24e82250ba210fc42f87d310e245828c7d1870d5a0f7452082631b46463c8ac827900a20eba8c7c261230e10e46cc847904ee0bcc8c78d8c91cf1274258875310e62344473518f880244dc8c6d175086d462e47e885ca31301348ac82fd230f44f489351738d821b42893c439230d290689386b10872290417991869483449c358827708723664131913504f209ec1d483a5073e00440268d571b56368c6a0822508f210d46a08dbd0872366413183f707f20afc6db86ed064a370c2b98a40886b098421a885d0f9e213c40151278d6209dc21c8d9904c6363412f912704f209ec1d483a5073e01346ab8dab1b46350423c840122f9449e3588439230e36343588263224e0fdc2008da3073e44e4009827ca24f0bf46a08d8d04be09dc21c8d99224e0ea41d28d571b5611e48be51279b1a1ac4131827d05fa35040288d57044a00b4050825f04ee10e46cc913722fa210c1a587cf0fce032213bc26306f245cc13b83f7231e449c13e80132316371c8c4913905e6368c2008d8ca3170de4131912704fa01448c55127a2e609dc35686b1224e371c6c68401071a368c6d583fb076a36da8c5c3951aad233e3ee88cea2e7097c6c6837904c6449c35682f304f1449e8c4918f2316371a13bc379087236641319127058209e413b86ad009a370c1708d40a24f0de413191270d5a) (ReplayFast.packedGroup 6 0x1ef28adc6a10da544fe3888732a2571c6438e8690a20311b43de50bf86ce10526e3c3670831371622a81d1047d22a646088a90bad370e10c80f70479307630a85c1183936f648289029b6f0d9c1ea4da38236089a6ccc2871b1b0af43484d8188c207448604d79850e0f6a6abc4db0a3d353e3278443042a08b26a0c4f510fb228c480887c983b175c0ef88ff9146240440448eb88ce1ef242ac8a31202207a428c6bb0f7521160e48204908703d409a48259182209241cc901102920de40e8835920a2192416c1c5218120ae10c823e902312cc2ef47ed87d2186c0f146cb8a6a4382335c6cb0d921832333c7950ccb1dc43de40058d0a1a240bf8376800305bc6bc80011b320b5c00245d9809603aa267c2b50d21101e47c83859182203a136c0ab01c503b60b88828800b00046cc816f1af200146a7828d1b020cbc2034005800236640b78d7904da0e146d580ed11da23ac00240ed81da00046cc816f1af2211c60e8d8d0646101e6e09197217d0016076803d1b4605bc6bc825b105a214c6e086c104de00121c2c0011b3205bc14c8d78800b371c34e873904e200141b240ed81da0abe6db803d07f2368a003c6a10e1d00060768db7007a368c1fc803d1b4600046e3873902de35e434e838504b6101c6c680071b020c542678d4f014a0abc42388ed105a214c1b2800504e20b3c8cc8dc2800f101c6c6803d1b4600046e3873902de35e41c2825b06c22154468883b109217646a7831d1b8a1b8c35c80068bb3029402f91cf055d101e01e8da30002371c39c816f1af20e1412d830f06160c446a78d811b8a017c35c836122ba0a0a000c16f1af2101c000869922e2370a203c0ed1b6e00f46d1816f1af2096c33584cf1b0217646e28311063a36346a7840700be0a0c41b88ff108a456a2ecc03d1b4603b46db83f902de35e412d84cf1b0219ac01e8da30dc636341878d4f00be0a0c41b88ff10a219bc1bf8360899f0c2c18b88111b19000600086b71b8209be35186d08003133c6e180ed1b6e00f46d1800111fe20ac42883f902de35e4172803d1b4605bc6bc837f04b60d7c0028270800320dc6e086a3099e370c0b78d7904b61b443608d810506000402f8d4f061e3634167826e899f133c0b78d7904de0b8c6a082c1227e46b41ad426f807a368c0b78d7906fe03b46db83f904b609c441488fd106a210c154912b1b1a360418791af1a9d001e1418007055d03b60b78d7904de363416580ec84df05bc6bc830d063e3664136c28d1b0103b60b78d7904b603b447688470bb236641468d81065a0cac8c440ed82de35e412d883901da0c4c18c831b23623602076c0ed10a620b40b78d791b320a641468dab1b020cb485f803d1b4605bc6bc825b04da371c1c2873904e20014137426d82de35e412d84cf11d609c2076c8530fa200f46d1816f1af2096c332826d01da355c0b9826f88020d92076c16f1af21a746e386991b861a7c6de826f0cce198c12d80530bb6440429c85691a820284155884b117e1fb406680ed1b320c4c18c8d811a9e0a3c02f8dab001a0e9c0b681b281db05bc6bc828d023a45846c0403d82de35e401e8dab01da0a646cc519f8dda02ac17a82be8bc702d432145d9863620440b78d7904b60c648cf40ed81da00f46d5816f1af20a3c1898d8081db17640b78d790596363401e85e31b5503a6074801101d944ae185915b1b1917668d6912b1b6e176401e8dab06ce46cc23a8b6aa36700f46d5816f071235e2895d12b235b35a42478dc8a25736dc01e8dab0bb209a4895816f236a35e2895c47502de35e45bb828f07f644ac6c0519f8fa6353a2ecc03d1b5617642f18d8c8fab09a43ea45d9807a36ac0b78d790bb200f46d5816f1af20e24160825b062a0c4c6a78db7014a11d41fd918d054d46266e28d4f22af1b8c3e94a6f80d21832430c8d110c11f560bd83a122711f4e05282aa8bc705bc6bc830b0bb30a3c6c0403da33e46f41db8d81076a36dc2f1837307760ee41b3919f02de35e460d85d90faa36342088413007a0b048e382e51a82370c8db91c2807b1f546c6816f1af2096c01e882911fa20d418891b2807b05bc6bc8d57007a29bc12d8c1b0fa51f560b78d791aae00f4537825b18360b2c8d688fd10521f4e138869d1b821f546e345d9876e36041da8db7233e05bc6bc825b22ae176416082ef05f636346a091ad11fa1f4a2eccc1b0bc617646de8367231237022ecd157076e36041da8db70bc60dcc1b3816f1af2096c254869f008246e46c682cb0bb220a447e91ad906a210c8d645d982de35e412d8271072637046e386a10bb1456e0b78d790596096c8ad51b98bc60d9c8cf830f06b644fc8e28162a2af0edc6c083b51b6e178c1b883bb07720d9c8cf816f1af2096c6e1869905ca4734414882d11fa23b441a88431196455c8d68d411b1a104c8dc8dbd0a960c446e291d18dba1bfa8dcc4a32372176c3d451cf8cd60a0a8dcc05323721a946e051cd82de35e42f1837106ce473401c91571a8147360b78d7905ca1a642f1837306ce096c60d8271072637046e386a3231217663b086d10dae17648e5c6bf0a31455e025915703551f5635187d4a393190c85e855f01d5456e85d915b054d21d645f8874a38f05bc1718d78a3871bb438786a11b8145be350916ea37703ac8dbc5610c85467626e851ea2b7))) (q (ReplayFast.packedGroup 6 0x17cc27884ed00fa165451e82532249178631285c50bc2060c8d69117170a28f4912c6492449488e39a91df91e623d446b49ad87c20de4333820f0c4a1d9c4d5864f0e921dec47788f111ee241448088db114622044c58b890b8a1d6413c89ad0be6477c94b9117147a0d6c1a7929b224a4a7426d8b870b42488a94ec1c90c1a1dcc368904b03f6147a94dc64f0b2a16c49118b86a52f0f843128b830dae4a5c1298657147a0d6c94cc5a9069e418a94bc65b1e0e3d7c2ca837f09e63d4c14883b71e3d477e3b386250c9e197432c82530b2a28f41ad9223069e2e1c83685b10dad26b63ac87670e921dec4778905115a20744d589ad0c9e1e3c11580ef1916445c51e80f5170e4384872863f0e3e477a88bc2532221322e3128b830dae322c51e835b0b520d3c03e904b1e8607d488b4c8b8c4a094c32d8c8b0b6a17dc2698b86a52b189432e865904a628f407a8b870b621b5c1ad9293869e41b24c5c64713154a4613183aca51f12ac276528d80a206b213dc3ad04f60eba922c4470ece0f9c32781bb0c36491490c47d7801a22fc3eb528b8eba479a944c6a10d214a1e0dd81dea50b0a3479d51fd8b8a47f2941c1bb0316077a940c21f0a62190a93fc07903c549f652380c3172d49ee1b383aca4f30fbc1d952778f1e48c43ba527588be371a939c77524df1d243d4427b80a209ea926c1bb07d64932928c1c90c19263e0e48202931717040c987510bad22a6889880c8ccf199c596878f07ce22a43e28b37069a262c545861b0fc211042178b2906ce371c20a863f131e09641ad926f1e86188c36b498f8f8a2cdc3b3861b0efa23e4460880f11e623d446b88f11202228c47789051206263c32b92731666041c936858f06224942939c64d0e2e1ccc3d7872f0b3218a431686fb16621ea42b587490eba12a42e98b34a4db041c8705251965e1b5c03f8d9b03b605341128e40931f444459786d700fe3d0c6b581db029e08946ff498b8cce22a4596834d0f8a2cdc1f3898f13161e3c312926d145a0d6c9378657039249cc2178b2907de336482590490b42169c5998b3109b618343b68773218e49443685273965e1b5c938c5a920c549be516865b1e861b5c2db8b3101d2030c6fa526d8c4a1d9c12991110cb62cbc2ca85b50c2e2ccc92bc77d0e2e3b4692b88f69153199c5968ed1151622a412c8a2d0cba0d2c03c862301320d6c6b048a98cce3b44545861b165a0f9c3c79269069a49b41fa87a50e921d743bf8b3511f21704323818d115149b6828908b02be47ec36b5269a222499e36b8f889da32cb4312865d04a628b41a5835b20da1b5c86e8b31148703a40618e488ff321b43fc4895920a2252333c66707ce199c10d925f08ca3604126922b1b8e0fd4087811514860d2c933865706b641242d08a9f16e201e40c58d951da201140484a439b8e0fd452192690f8a291c1ad834d0e2e412c66c904f21fe49ae35d8722a4d30d6c1a690509b8f1e3c6e3526786b60d2c828526580f201f454d52638086038a0f2c7f50269076e0f285eb03b5199e23292630cce2e2a931c46524be2a641f5861b04361e3c20c926111f22304407924d036e43041268367147a2dac03c818b03c949863b3877ca4bf09248da525d8b82184c0c987510c8e175a8d6c5c52359496e061859b026520462e28810a4b3185c03e84d30b3e13ca92bc73324ab236c46c525389721772928c75b0f51493e3b1877ca49b077c0f181830316063403f8b6b17122e0c8a5c5c50eba452a925c61523d9492602383b2a48f10bc5ba5245920a490e477877ca48317ac3f0523f87c21df291ec115170d479e2e291e6a477118c333c7c50ccd4366231821b21b248aa91cc787246f1124867c64d219d485e30d9216a46b48243bc52338eb6068c1d752318e921e92917c367082a0c8c1e8522d83520684015522b83a248a610d8244a44f182430383d4a44b030c11352239206225438b80f50f5e18bc2be52218a5a190a90fc19f0055487637d87a8a4370ecc1db83b0a4332074481822d0c661ec290bc1df080e1de290ac41507a70c2c1e8c3d10c160f4a908c647031a06ec60e51d7a3ae1dd2867d0cf0459115e3b884572421484e0e48621040948463e391f2a41f17143ae85e0a41b118c3334837845a20dc23d520ba4160d9c02383aaa4170d9c1d783ab0eb609ea904d0fb11e1481e04480830055216e480885a8e331c6490052059b7a23ba901c905115a17da900c76b23ff1dbc34851fd8c4217828fdc6230cb147e61bf8f0290d721b443551f7921647d646d889aa3e71e243de51f180f6078a8f7c75d0f4947b60c681dea3d71f2c32e51e98f8a19728f3c1a70bc1479630b877ca3c71e648ef51e18b92190a8efc45f0832106c1b98d8ca3bb1b0436951db80f600028ecd0bd0055475e2f884f2a3ab01ec0ee4dc58d4e09e2415c45510560184121482b88aa371441582170055113e22790c0a3a7041c87551cf8c821ea2413c86d104d47362dd865aa38f19043d251c587263f0a8e1c8f5101546f63c787a4a1df134c29290ee906b20d448151b988ca43028dac4651059117622e823f0c821ef28d9c7930f221a428d8c5c90f221d1a8d7c5c50bc146b625985dca3333d6c23c8f3ca31317142ee51718dce001a8b0c8391011353e86981de813706ec6a740998132003c04d515d88e2) (q (ReplayFast.packedGroup 6 0x203c27881db0952060c2ef4b898c360fac03f8b8783c62dde203877c953314b4521c5ad0ad526a61f789a786ce0eaa416c2491059202e1f781a72425199e18584148503290c54c86670502109440548d98c9e06ec116480b87ce1e2454b834d0c361f144d3886711b223d42ca88f3101619643be861d0bea47b45bf49a79352269c3c4847b085e11043d287a716d21ef43df87570eb61b9c8ff48d990ce21a447a88db11e623643be87330ec61c443dd4a438c4a290a596c2631b89290e33384250502199c54c834d23d21f14129835b14764a8486e8a4316f52a66333828116ee2a6241ac83508f52a6654c84250c462cb254cc42507ce2e0454b834d0c362a643f08b6b088223cc47c88f51182074446b880f085e2da45c3824d147601e40ed8183031a483c5bf4b878cb6090c2ca81150e661c5c5be4b778c4a199c2128b76970b17ac9544b778cce0a045c083e7069a2e1488b835b16ee4a2c5bf86130fc2111c595824907de3cea5c2c34d07ce2de436b86170fc211042238b2b038a092432d8f430486052c1ad4b838f1a1e2c3484b77885e2da25b5d261170121fe47a887e903721b440d4b2d87ce183c5c08a9716f21d9c03f861d0efa2dfc47c818d1182203c0ed4a9997022a5c9228b2a947b01fc51f49ab87ce1d9c3c3844512071df447788a3920a193448187b0913710945bc485391da214a3f9c2170a41199e1408b770cce2a6430d83eb0fe62e2c3c487c51356199459647f38c9a1e1c3b3877d11de241448187b10f5e110422487110e2e2cb45c381d1022a43bc122824d0c7e4a7c2c7466785022ddc1098667165a193c3f986250f8a2e2c3c384490ece1ec448189071216241448088db11de22d444d8b85147a0d3c86890cf01de03d42f585ef170e1df41f08b6b25162e2432386350a4643845c1807d0b52228a5c2c62504a6445c32d8b830b2a16d42dd8b87170a1c5c26985250af11fce3338b2d05022ddc312865d0cb2094c2ca8a3d069e4a545c58789253e2e1c07a9297170643745c2864924b61fcc480888b24794a5e03e9296a53f28f41a7835b0b6216b436b8b8501d2030c720529588921d9c94a90d0a53b1e24880c7712201199e3338b8b25371f1440e523d818614942a986fb0f4d48c625584f4a2bf1884945466588de1992333c1c505022ddc3b386250492196c2ca8667147a0d3c8778903120a234c3998717170e16c45c1861700fa228a877c7870c9a1ec43d784410e2e48f412146678492189432d85950f0e193488b86670b6a16ec5c187b1170e43bc5c248ad81ba00aa2eac5c10ba9207631282490cb9199e0e28247088217860818242850322b433385e1041e1e3c1f3915f0f8a48c4551861b069a4aa42208281172610bc5ba83671b8e105431d82bd103a1d743d48623097317748d684b90e1d207655181bb041e193c5cd929b23da1d24403880b0f52241447a86fb103a235c39a872f045615dc38880ef21ca2e62140c20f0c360d3495484410376193c3c7807f03c6201c405880d101e241447a88db1182207446b883f110223e411582a10efe1df4077842f05021d243b185f10f522dd427986fb06ce371c2ce872f07b618fc5cc87110c12164a918c3e7088e0d349208836a2bf199c11485e1115a457c3c7834d253a18742fe83e711d648c494d515f87ce08a41a6929f0c1e457a94fc34d253b197432c825902be16f494f529b954648445cd52478316191c90cc7511839457e22387e0935f191c0c68c1c915b189433385e1041e457c3e2921907ce0d34923835b148e4a6c94e865b135e17ac41b8441115920de3278836a53b195c2db80e924fa37d24d7c3e7069a083c95484412536189432d88ad869a0f9c4d7878f085e2dd41f7836719b2489c456875b25394aa6327847b10ca219c48288f5103a23cc11692a78bea1df294dc6d717264a6c7a1524787ce094c88b86d71ebe0fbc92352a388be3db290cc6670bc2322e3278447069a322c2f585e92432241443292a2a54b234c399520d869a1f828afc6250cba094c1ad85e1069a199c107915f241a17ac3278447045a20744828865069a4a8e1f3847aa2bf189432e825322be0d6c2f0834d241b4a8486e920d01d249f472452a1869a4a7e36b906ca53701f482581fb1b354a5e92c924d826a482e43f88f50fe9457e33385e11917111c1a683e70fc126b625590a08bc3199c3c785e113572a640dd820f0c9e08a430d83eb249a201c406880f120a236c460881d110223e4116844113561f144d649ab95320fac30d89ab0bfa1ef44d6d261171526ae54c865d0cb209642ca85bd0b6a2e0c5c3807f1317134c27948a390f61fc42798135026e134426980ef01862e1c8858b84902b22543f845e19146199c40a86171706445c51e8613171217a42f5820f06b60d3c2f0875d13160f845b545e1a22e28f4312820f235a17845c280e91026030c2d38905253638fa4c5d117147a0d3c1ad85c50c4a193c3a487590eee23bc482881d253608ac89280f5253a136c5c34815902a228e91d8b8a902b18944d5878f0ece072440a8b6b07de0d9c45687490eba1dd45c488f10b82191c48088a30bae060c9058206915b1ea41d683af00a2457a40ac7670cce1894107864f07c226b43be88ef11e223dc482890111b622b440a88a31102262c5c485c50bba12a42f08b831916) (ReplayFast.packedGroup 6 0x864085823ca72b185c3b3864d0a4a134c38b8579113247d49b9890b0c5a1eba9c9c20f04594e4627691150ee94e3e273860ca71b174c9c5d2090ee94e2606184ab1bf54e1e44c890925f54dce445887f0ff61df427981b707ba4dca9c2c219021208f29a2d34504554e0e1c88e12a703138c089910a871f39341c78e12a6ff496c3938552a6fb17d43d7537b838e02529bcc0a701c54dde3ca87c2a6eb181c28f537380e208229b8c1c904114dbe3c487a8a6db136c2c5536b87c21dfa9b4c88b10fe45f29b3c52510c54d9631f856ea6c7013c9b0c6af09994d7e2699148a6bb1334355856ea6b709149acc109021e00aa9abd3210f514d562bf935382421cca9a8c3730e8d4d3e2fd8609040d4d363ed800ca27f03bc090913f0b254d2e3599194a693182c1045347838a08229a2c5f30af54d0e38b857f0afa17cc9a0c63104554cfe373870ea67b12a43a49188a4331f1490c533b81864c1a99cc63d0f514cde2548550a66b47d448587b49a8312ac3228d410ba94cce07a88baa46b48d42eb533188922362997c04f09954cb6272910ea65715e48fb87ae91c306ec07a81dd23862382994c1d1264f11ac11f532589a603d499288e0a5434a842eb532590fe13ca991c6190e92179425484f4a64318f42b8446f8ee211bc3e1531f911e206298ec633044d45763c4915ca637018404953118ece4c4298cc01b035511c623887950f794c5e8fa8822a62b2e0c32153138ace039a988c7170f5d4c3e02480430ae54c36254856aa61715bc984c56b009e1332924c04524914c1e3248839110a089c3188550a60b012c07153038a5e1a42980d25d0ea248d297fc36b25fb431c3d4436b8eda0dac3a352fb8af24be631787aea5ef18cc3d852f58576106a94ec7c525394bce1f18751031e485a978c61d0cb14bbe3b387aea5db104c32152eb808a024a974c02103554b9e390858e90fb13d443e85d2a5a7073496948e19042226447052e5910a235439852e38032024a970c78721ff1d9c3d84589a1fe162429b52df80921322476c1d311d9494e8d684b324a54b760dd820f04554b6e890822a901f1914255880f0ba94b66443890ca5af15e4396889d913a237296ac1cb00554b4e1b48180a5a31abc26552cfa412174a966c52d0b154b2e269857ea59318c42bd52c783960602868c649031a492c25590d08ce31f5c33852c5807a05bc1d652c386d200aa26cc71309b219c28d3c7c5234d4b0635284caa54f470c445861b254e492a950c8ff03b94a5e05580eaa2fb45f43ba520f80aa1acc13f51a78ee247ca8bec5f109d945563c487baa29314942bc512f86ce0f42894c8950af144368c491af0352132a87bc053099543b6081922aa1a323fc2ea4ae58e2e15e2482c6a5098d24063e887e891fb0a0457248f5808a01242ef48f383a6019c30648ed839a00aa473c3812291238632592a091b7188490744b98b8a12e2468c59f252d20ae0e8882a918b1a6c47341e18c320782460c25f22f922fe2e090f6917b0d3483648bb8892434245cc267234d1f4e12e87d2916f0a54886480384c2200a45ac25f225122ce12f915484b7096c897486d849243b2117c64f045d0d8e130836286c309841b0436584c20d921afc26106bd0a0e12e82828557097c15542a784be0a9a156c25f05590aa612f82a8895b127425644af893a12ba258c49d096109c612d82708af7192c2bd45d78b82175a2e9c5c10ba51ec632687b08457193c11542318c9e08c23d9c64d0f651ebe32687ae8f6f19343db45818c9616022bfc64b0afd15e632585788afb192c2be484190da2102443c8c1110d1f4647687d08fff23b43ff47e591da1f92447c8db111d1fde46d87f6907f236c41f47fb91ea1fea445c8f511e521e64808878910b2404445473b920a1cea431c905110905d648281748fb7218c3ed487790c621da26cc8bf09b1200646888008f9b23f43e6473b91c21cea338c8c50ce118d645e8634916322e431a48af916e18d2443c8bb0c692216459863490f322d431a45f7916217da3fdc8af0bed14ae442852a8fb7221c29544d990f213620bac7fb02e900363ed800c8fa31f4400652bf8ece4af63c39237842a48da116c64f045946b630f91aca577071411f47b58c9a1ed221cc03f0871455e12f915697e31ac45f8513984d244e213fc26304fd09f6131827c898f128c26344cd894613323a3c5c90e8d06062e5818084f3098c13c45e58b8a17922efc5c50bbd14de25385368993128c26452b9815242e2265c4a30995139e25284e6857f099c15f437784d20dda8f6c62323d948ae230922aa3631dac8d8519f84ce467a896c2672259437631190dca56f070c10152b581321b5c6cd52b3820e442a958c0490ad94abe0248090a55b07442358244a557137430652a1845618c42bd529f89b616cc28f52958a5a15ba945c043012149860ad8098a4a71e842b9523d8b8a1d6492948518ede214290cc7890cc9484e0c79218a41f0814104819f240d47fe2e88ce4a3db16dc32d4b8b869e1cca448c8c1112123ae35386d291031e54475480f90fa13b22eec5c500fe186c1f58b8b0bea17c40f1880d101e236c460888111f213c43bf84a90e921772877c8db0be2220427940f781ee03f40154dc58a36146435186bf0da12e2e2e2861b07d62e243be85f311ee23e446d88c11102)))) (q (q (ReplayFast.packedGroup 6 0x6c0d65439a0760b2c7f454378eb60eb2a1ac1f3012150ce356917aa8630fe42009028a85f030c09b542d8b5a1962a15c25523d550963588278818f509406380c114b550a67f786d0a84f37cc1658deea84b28840628b02a84701348a35421a17a4c1288ec759223a4622a0fc751246950763568278a837012c0d941118c3a1972085c111021600aaa0cc04f282f029c0725415815603929e7d3cf095d504e02880550bbd077e30d81dea5f71c5c26992faa82318bc2bc540f91164792a06c61d280f4624a0391aea817430c3d35409a35e46240bd940780a606aaa02c2b10601073e86581cf048a440c31f84e30b19073e30481cf0b1a500e29a802aa80316442c7860927ff18fc12248118c3e20429fec5a7018638fa9fdc61f0a3d4fe633e86ce8a43012c02785de81ef4fbc07b8241a7de090c12081cf0a411f0690087c0a7ef03e407f802a8e3346cc2f0c7bd0e321efa125c24b0bc14fd679c84011e4d4fce31e856aa7e3086c120410189c604042c646858d0a1d829e8d3f107024f429f8cea707223c029f7c217039608fa963c217258d4fb61588304a7d71c343d353e9808603929f3c5250af94c063099300a7cb0ac420a53e38f1e10629f0c7170f694b560e792d4a7bf01ec0ed4ae58b4614942698ae4a7bb16d432f4edb86fe3b6a9edc6130c2e2b1a22ec7c908b9178622c85e088bb19742fe85ff08b94f6631185bd0a3d4f5e31185bd0cc148d63099234a7ab083c46c53d38b76197a9e8c37f1d3d238626988e0a79344c43f453c58bfe19729e1d3c305ae0b2c1718e24a7874f0c70682d11f314f0e16282dd1c154f067f786cf276f19fc3b050199c8e0b4480c52f380a209fe358827e9a9f06ec6a788d8a543014c8ca48e180f6238293ec6450bad48e628784fd0c19485635f86bd0c1947468e8858ca407168c6a051d18662162a8e2c6b10ec13fbe35193c496670b2c16b901a947b28f41c191c4947b28f47f74b2b96660e0c5954b3396663d6283cc7510c8a48d26d1c4ab0ba92dfe30d888b23861df42fa81de96d702941534b3386fe3c32595c3931e0128f61bf9078931b0ac417f498985721a424a3c6230cb925166ea8d49024e39d243ed3b70a2d13663b381bb041e48e20dac3eb279506be0da8013035d05d603c8a3c817b0454875407390fa23f412b824f00e62cd422b8b9b0f962a840dd820f148a186c3b3923916fe46f43a493a280e723f4127825710fa1364309876700e6282c54580bd0e5e05d454b891d8f0e11243d889091237222c3ba472f8c26191c0514175928e25140c98175152902f63b387cb0e921d448de8a95152e0fb43c3844911761eac3d287b101de03d437d863d12162a7c92a90e108a62a6c24985a9278101ce26c8257049e1d9c30987cb0c8e063448d8a2d00e6028e9c585d680e726344c4818d0ece184c3a48751237a2ca459583ed0f561e9437d863d00e606e40de80bd0146114c249833f0e5e1cd438887170b2a16a4599936d165d028e32688d311aa20e405140738e9e1d9c3a5861300e5246e3b3861308ae083c0dd923925e6246c2958749237a0fac93f840716d5246e48d891d147605d451c44d988ae093c12b8aa3148e2cdc0c686150a561d445ba83ed0e921f2c3d2878d0f56093c22b8b3704ae291c6d190dd09b22e4c2fe85ff0ca616a4855845327860f626d1d27d01d21c3c3508e6e9b33112c1f692148a5706ec1078615031a191c95085d7114222ac890881b1b4608aa26cd0dd0cb22e4c2ca85ad00f62e6426988e082eb112c1f68367251a0f4420a87570eb6366205ec2130c9a191c2ea88bf114222ac05f881b279101ce0c6852b0f0e191c2e081dd00ea01cc03d81751026228405e85d482eb19346de92030f5e1c5c38a84d8817b1e1c10986470b82089c0618129024e02f42568875119a47444698dbd02ea0fe43d8452b8f0e084c32686470b82201c4048dbd10c620e43d7852b044d474639a91d10e6502f606180bd095a4f3e43b800ca69b013407140a3893a36f432385c104261e1c11388630f5e00ec051853d26994f36058802a8e27222c3be452b818602f438b87150e26230c29553cb80f2076a9e4cdbd0c8e17041098787044e218c3d780c3017a4d3638b871326994f1e1ee877ca78b1a843d553c38d82456c3d553c1867e1cd29dfc4090dca0aaa9ded3170afd4eee8e181dca4ff0fac93f53b980ca4a2a9dbc04923294ed62538642a46f01f409a4db7889a124a43ec8fd04ae093c50e8acf14f22bb40dd86150f964ed457385a900f6115c577876725e62b841f692370e921dd447788f711f244848898385266213d40ee8ae30b9e36dc43e52378f4a46f43c0923715c54ed63e5824f159e06ec12b8a1d0c46437432c8ae90b2a16c457580f50a4a115c57787670e2e22ec979857d15c62b8444f844b104e371c106822a90fb18540dd85a900f621f42558ae90cb216b49928aea88b7116c39087c0a767182c12253b1850a00aa9d7c6bb0d461a426dbc5ff0bfa112c6db53ad8436371a946c3671b8e0ebc1d6817925194eae026827ea7531d9c3bc53a78d524e963738690a42b0d9c90a8492a74701e49d183eb11f20e140f153a387d61dfa9a0c0f5268215f2097c0f5025d4e8607a822aa6630854998539f88a6124a9cec29b20a14e6e138887710654e6635584caa72f) (q (ReplayFast.packedGroup 6 0x560e1588338ab031d9caad552787c6549aabfc2b1066955f63b38b88aaf743c42c89579822600aaabbc63f0b19114622890deaaeb0ed49e8557384e60c22ab8c44925c14ec619d93b1067155be35592a081f7136c07d556d80ca0252ab5c415076e0cd2ab4c353092541ee1f1907a8d0b19d4342556784c60eaaab2c7a90973187c25c55638d621ea2ab0c6fb24dd557e47a8202aabb0f7c1f48aa8aab706ec95e507baa4e17d49094d578c4616c46ab4f5b9eb6195c83d5241888e49044514b85842a110c5c28836a62f149407a822b262e15ea911d2230ef9555e0dd87672aae55568908dbd2aa920de10a8443106d423e8478f60a427191490955598ee61384887555787d2186c47788070ef20e540ef48a38ece111c23d883710ca18cc4515555888e554e87f863311b120d622288352a2d4146824865720a1531622181bb298a434c3f6508fa11e195c840555188be44baaa7c61b07d21df25c3c61b170d15562d380c50dfa155439a889191222372aa6c6170c8a12ac3a8938ca3e71f148f9554b8a4a134ca9655499f620b2c80a554790c6234aaa2c6fd0e61550e06a80db00554ade310819f256d4b3e30992ceaa830c5c18987c2aa7f03fc1429532aa7b0db4a9d4e478bf218141014de79c8e17446f3553b838606027d5cfab05ca4182a9cc5f90c0a0812a9bc26904ca0f5aa9ac6030b920ddc1eb553389be01baa98c6a52329260e2e0864510f126064c08983005544a638b92570e66179c89488d2913b227439952578ece495aa46c1c929191dde3bb85e90efd4dae38b87b523ee4f9a768c7510c260d34768936aa59f4b3c3bf50f1821a43c2a97c46527e1457632e85fd22b94f169e28242aa5b1d9c3c38717265554ae26992d6aa53188c2d8865aaa4f186c0c79078aa4b07442358242aa4717ec32d55218e2e1664398551f8b6a196c2fd85ff0b1a18fc11e551d8c8a368a883d10720fd49fe30d927ea40718449014d418c223502407c611101d53c637694f0a94f0994a5354358d4646123edc04528691cee2e1873a894312843ed54e78d5e539aa8dc6bb232151a60559468a7b7186c9ed53ad88c24eb2a8cc61d0bbd50ae312942a88bb093c22e52f387524bca91ec61f2479545e3c3844521fd51de1f881c928ed545638b94110f65500e2c8858f09c6500a89ec5c52279162632180b30b11544e03384fb09cd544610d94f2aa1f086c11e550d848e07141048dc3240d46668cc847508ee3ceaa85d035058a4192a84c6810cf21b42521c4a3094e290aa83c61d2311541625384a50b6a041c2c655038946129434086790c4616f43688516aa0341fc8318293200153fe2dd856ca9fb42948318727214d3a5e38b80f51d2d516e32087a6a00f373480382911fc922dea2d88b71f260a6c6c1544786fe3fdaa22d44728894e7e1a9939ea9f711243d885f5045953e613582e5288510362068642a9ef114c24b54f58f1e1e9a928c77124a153ce3c78642a9e30bbc38754ef93ca12ac4f854ed93fe27e42558a06917302ac45c41df87d2077a07dc0fb0a6a1632a75c4d30c32063440754e985620c041cf8414a9cf176c26654e5856209d417f54e38d761bbc34854e18c4a47a2a68c04729a1537e266856aa9bb1a943684669809e1aac33454db84d2099c20e54d98df21a42076c0ed06c952fea5f8418a773053c9dc54d780ca0242a6ac267057e1a1c01554d3802a03aaa68d17b0d5a1ea2a19c04d2865533e3539176a99b111c2218abaa9971b8c15454c98e720d92a63c0392791531610a88d8a9871a9ca60c04722f552fe186841ca97b151457454bb8cfa1c3aa5ccacf248a2bbaa5bc2250ba22bb2a5ac2811439527e34e949ea9670acc01554b18ad60392a57c513012952b63ab8690a957143436b54a98072027c9e4d3c904e1529e3408289005552960328061066d4ec615993b0946f28dc2218a60a9471b8415554a190fe262a5c3c1bb170d527e01c8270a93b0674969549b808a0252a4bc037044a525aa4cd18d11694f269e480c8a92f453c064428b85160f5aa4ac0a50555524e37182aaa9230464072548f80ca00aaa46c3ef0411522e3828690a913029c08b54878ece22eaa42c39f0f51520e0308116a9030e943d4547f8c4a1972a3ecfcf053a36e2065c03b095a450c065547b8a0e459276cd47b1db20e447db547b87020dfc75e54798c4a094c8e654778c4a09541025475822a48aa128c35704a21242a0bc0430272505aa39c50d0d4a0124266412f8b3604ba452c5d7114a4892a38c179015e00aa9b4c61726d151be3108089034a080a39bc7390e6d51b602486a50a1a132aa35c6ed0d5a0bcc387546985e201340755467a8ce3f1c7c982971af5519ea33828f053a360aa33cdad05223feaa32c0f511a1518e27486cea8c307dc0d5545f802a008c071545da0c640041468fdaa8b73fcc7d782911b35516635586af0f55515ea2b8fb505c63922a2bc2d705ba386aa2ac6b1074a1d82a29d453058a0b5c7d054539f5e0b2c8095451a8a2390416b8e14a8a30b8c16e8faea89f1c1c3d3544d9ad63c7c1488f069fef3fdc1488da4a897011404b5449a8923e9c1718e36a8930b441658e1aa88f0b441658e12a88b38b41718f9ea887510c16882e31f45510e71882cb1c2d510635687aaa87f06b41d8543d802200840d6543b801e) (ReplayFast.packedGroup 6 0x444c2788059069a0d0621896d11e85016634d83791ad613a458483671ea60d8442c817123021f7442e883b0ea610f42e883411d5e0a84a258059050546661f486170ece55549214b15955213a43e2926695532aa4a3c94e12222189432d85950b6a599458a96cd0c4a196c312948d07de057422f9198accb0f9cb56960f179d2c5658d8b15162e0f9cb32553d833a54f2b68c35505015b3e31381a52d0926361aa898cad9b10bc36b834d08623d0c1aa8b6cad9709a413283daad9305840b580ef0b2a15eab60c31d2c495afe35f9190ad5b0d3492056abad5610942108af4ad572e7c2178b0095534444b5f8aa922225ab454096c52d555ab688896acad7f44440dd861b07d25afc94e96c125ee5554aab8749100e2bd4943924b030658cc5d956c1976a10bc58d56bfa2225afc8f996af2d815b1e3ae9632ad8b0d9cb4556c1a48a2c6a8f9c46723d217f48f956bf87d2186c0dd91112d7e4a74b60820f084a353c5e78183031a4bdc5e696c38e9258cab60cb01257e2c6ab5fc443088e4a745e74671832219c2b5ec7291eb95aee3aa9350ad7309cc17f56b7869a1ccaa9fc08503a654fab5ac26904ce1052b59d45923295ac63ae87a896ef2ddc9254aa9955210bc54056af86ce117c9f2843105015ab6559842515015aae2188a9aad530d9c1d856a780e2060c10056a5844a381ab51d2092cd95a86a6e8518ad3f1aac3549188915322a44c5404b809606b244fc89f104e08aab4ec42b11f94cde2929336a1ab13042b64a6f83764354115406d80da29ba6d1c5a31b455a6e030802aad33030c25588beaa7b0874a9e56978d4e47729aed35d0ad95a562dd9124a5eb4bd4015561fac3e08bab49c2bd082916be29685af0add5a461f78844ad1f0adc20e440787d201fc203568d8d3e09c2b45c45f27c95a2685e8536ad0f14840725685897623d4290941300ad4d7e2cb935ead0744acb12531fa63e1542b40c171100559fe06f8572acfb16b4a9192ccacf716b432d56798c4a196ab3bc4bf2a0d1fb63f688f6aceb1c84b12567387d24a1a7a5cf4b1ae20a6c787477f8c2e222c3bf85f123c959c61c98f06a2fb168c8be566f87ce0d2c23d566d87c21ddab35d39517d559a61f08bb0accf0f845d456658a4a598e1a69128acc312acb2f517d8c8a12ac8be565f8c2619142e955b9838e56e2b2eccfd19b2049462b4e8b9c92367c08d8e8aa5571dcc955565b89b659662e4876d0c1956561789594acaf23d410356558ee24dde2319376970b0d341f38b84aca7426cb28c6ab098d45f630b917ca95b1d6ca56564f8eea1cd4b26c7492c971bec86d56498ece4ccab23c6fb2445591605d82fe90fb136c2d8862310fa145c357933d0f514e36309938cac871d9c2248787120643fc484888b071a1dd2b20c717266a2b92947c5a3251d24164828ac28267169c06281332c4558fe31185b10cb158b68b2962d099545f62e988a721f6444c478917c8fbf1f7c3bc560b8882582ab1ec41b2c771bdc29b563981e61f32b1bc87f09d924162558904ac6b0ee430656338c3a46bab18c62309b616c428c51a5894a4692b17c45f083558b63558300826704cc3fc8892ac571fc409a4da38c8a368c40790fb0be223c48f256298fe204cab13c76717dd5806a8393990f51355e5c1960090fb16c426d862310fa355a99ec6ab0d42145a3bfc88b10fe1dfc99e84ecac4b1dc423687c28fdb1fdc09a44078efe101c3f652f787d2186c3b3844725ed55ee26d957aac47169c06286fd0aa55886077871121c9587e8918132920b3dcc4828f78ac3b2e1c877d0ef1019586e327961a8bdb17b443c561b8a4a03d42cd9317045617b443c881eac3316d408056179aae2ea2b0ac61b00f6078c2038776ac2716d48925611a57e2ec2b07c34d170958362928982ac170d9c9f256098eb61d5c89556078eb246bab02c7590e121ea2aa9d1211b7a554ab01c5b321c558063d387a50eaa430a389c72d25ae235c2f88712abff1ddc8ef872cabfb149444a88632bf717b48a455f980fe078aafbc04d2b1d57d61c88fcaabe718dc2c955f18c761832af7c67b0d061b3aaf6c6790d021b3aaf5d2150d9d57a636b8f78abcf19ec34186d0abcb07241ec55e3838600aaaf0c3d907a21db41bb55df80fa285a2aac3490aa94d2e02a934aabbb01fc6e855db813235c2481c7670f0e112448155d990a250a28b6c67522d9575e1d195d580a209f2ae9c6a929e1574637e8734a5ef1de447791211b7a4bdc46c55cf80f22e1aae6c5130dad572e0bd8376ab933f341659026ab8f1dcc3b690c2ab8b1d9c48155c38cf61a2438744fd89fa1b5aae0c61d2b7f46bc9689518ab7b141c47a84caab7723b430650838e4e420aadcc4df227956de37682beab6b098c13382fe8f8f1f1c3d355b38f8e5612ad8c35320d9481690291e4a5831414960558d8efa563447c508d82f61062840d04d211a1ca484055af8d5a09f2ad6c7672b5706ec5c455a98bfa17fc1ea55a78376485a7b0c06101213ac67588f60ab4b1ac4ad1c2f722ed3ac675881d91ad956861e883d9039a0ddaacfc28507b15676357959b809e4652accc1bb27410f261e583c90c19565e1a98490ab2b02ac0735593820e059aac8c2b70835563e358827cab1b0e14943558ba0360b5c7d355899042470c93f558789c6164aac2c7890f4d))) (q (ReplayFast.packedGroup 6 0x4d463b69350aa3b1844a8e53738c2e4dca9cac59927294d562d09354914b191c45253a38c364e8a473c2d111cd53ae2cc94eaadc714bc37c563981e258e2a7dc2151b7a44843c394fa913f03d444f857ca49b493427950f189c243c2b70c07d1ba15b7e158835506093a2625384a30ae1376e6ed81271d1154563da85f12a295b7615d80b8adb743ac18e85aaa593225489080f5046208bc2f992c8adb32e2c53456838ee211b4b659682adaf0f7c1f48aaeadab18241ec45b387ce336207dc5b301f556560269594ada717fc1ed56d187ba0f52b66c3f52bc14bfe97f87570d221d6c97f53b58b8e4ed241bc1bb07d220dab64c3e70eed59ae1f19216acd317243b0566786e254eaaa8c2852aa1559e1349566ac4f457c5345601810e43f2afec52d0b1d574638687a8aaf315cc2b785db2671077e0dd81deaa8b200443955138982177a9a1c0f52685539e0869578909f0ccc19c8287109d4d0607a9340a98b0d24ae8546f8692551289fd13f09e9475e03d91d6a6834d042f9857ea80b01f46cd538780fa13ca2d5c52d0b564db29a2c4670bc14786348879923c14bee29280f52689484e25a856a8ed30f8c90940598ed251e402c52098ea249749048776a54718f4b12526f9b823f6c1489000a0f30d1447e40838f12589202cc76900b2193c93780830c2e41e45f3862529c2196c2e08be90b2a16d43b38be509a61c5c9b99386a0f3020c937876900b21894a70865b0b2a16d495190792cd62fba951d2a3272a2eb45f5948d2d2201c40c19202a5472ec45f78bed23b35a442698183101d41e63a8917c810749bc3b480590c9e1894a7091110cb62f8c5ee8be10b6a2f7c585820f0105022630281c723b1020e32286130ece020c5d4966720f1020e38b859513ba2784a4696910112020c0ae8151033a00ac97d88d30e5a4a8c37d88fd05660c1297dc9dd13c236f4afe87b50f0e11045df8a411b8d49be02c876929ce1884937940529c244941f08be90b2a16d43b3877f17ca226448492faa80b1da431081c928de49bc274861700b2539c8af962728fe44942ca85b52d9a53144778895086623f4a8993952c862f0c3c796012b1e1e841aa9404aa2710cc47e8bed09a614949af857b0e2203bc1aa876508522f1aa62c0590ed2539c9378617298a1da4310926f039213a4b13805929ce51bc89285950b6a5b34324861722be59a45f6966d247e1dfc26985250e921d8c44c888d2a0e443c21984a9099623f4879867306aa02eca8996c8ad9b1da402c8b13272a2c3ab57c4e10c19589ea708768a4df1da40e4946f00b2539c8af94e1222244945f18bdd0b2a16d43b38bdf0e2e1494b1385e722924cac96b88990f021bec445926f2cd9589eb339129068a23f419f871712061c4c5df86fb0f1e0ac43d4958f0601539e310915f17565384888912517622ea42ca85b5272a2eb2a62c767247d4cd638b93352291512e90a86d0a7b70e4c3bb5079832641e29c5cbad08522f0a9a4c5fd26914bd652092f4a4eb070c0ce8202920b1c5c587476980b25314482944b0ed22a9c88893d32d2a4f6c3e28ac3158a49743a8876727151da6b13890500b25314a2594e715861da4562864727a616ec8e685fd0bfe1d9cb5787490f424e34254856b0c7e49d2b57c3670f1e253c4a892ff2ccb117c6bc5627a89601644829111157a1da4562876729ce2b0c3098ab108921e1c87f890910fe11248e685fb0b7622ec077910b1582167438b898b1ed63df4038831b02d11da63b48904a9cf5a54482544ba98a016448293d30f8a16ec89291112cca512c0dd957d17dd512e0c686d71d5e50eca25807f1ad5175e0c685d6a48f06ec1f19246a86f063475449af87d626ba868c015004e06aa482c0592222434455f8abd0b4650dc56294e7158216d48928904a9cf1d9c30b85a30a4a134c38b8ae525ae4cac44c92738df61e044459272a86f444455e85a30f121f148f481110cbe17f456185b50f7645f456087110e92149426987a30df64b5a868d11100b24a74a1b8059298a444494e94e72cca06ec30d83eb17124344b13566583762f8c5f0876716ef186c1f58b76a9cf539c30e85dca9cf44942da8595253a06ec888805917c6539c5ee8bdf0e2e1494b3256ad886623f2b32c61b0dae0fac3898f5f0df60fd43ae90daac1f060c11355dda17a03aa29ec53d1305560e2d18ae50e2e14942698899265618b43fd5555a35e179430f9164a9cf2f8c95f8bbe820314b408054cd8d564652a62c05914fe06ec8888b0b0dae53143e2957d16255316585811127a657745888b0d25be26b2a1bcbe917ba56b455f52a3868a5742933c3eb07c22a9a921cf3705a63e3258ac3eb14fd2aa60bd885980a206ca428c85122b643243d1483b80a6539a3eec4e500dd1da63e293d2880f17ec2c64341a2ca50dc26340599552185c1f38059041e101c554834100b11d9622f958280b31d945548b1500b213a436b83e71ebe0fbc3b4844725451da657e834d1e8610b41aa8aee8ecb2c541f396ad07ce583c58445af8886111c584434189d21b5c23b834083c7037c38685ae80b3016455484e90dae2c5430b83e71ebe0fd40f196af041e0f9ca668407869a4aa20f1c3e700b22c54b568a8880b30fa40dd8aa909d21b5c58a8617248a01fc5c484071ebe53140f185f10ed21d941fa880d107e) (q (ReplayFast.packedGroup 6 0x4d64881457d904e243c41191f501ea1c5c2be57818c3e0262bbfc3e910694d7e9af951caefb040ca92577ba5aa18322bfc4d30b3e15fa695c7271a550dae3c5836aaef31c34a7a5777831a17529afc8a1112a4d7abbac1bb041e111c86752ed88224bb22ebc6470bad5dce3ae9506aee304543889400aedf063430a88a4825f030c97d87f1025d113e127844f0bfe5a12bb6c04301260064072576b8c8e063411357698f96197ab42c24f23d54c8e991818303b65a140ee5725838a091c6e19725240d5d9e97d8812914706ec1f488a2aa5f040ca97576586ae125abb1c6070a315d8631f85b9096e03742b653578e1a4d5ab86c1c52e19512e353944aabab1ac4aea575f84d209941e84a6f84361e54234841a902b083c07a8a6e8af7149440a857aaebb1d9c3da575b896615aaa0fc3df0ece507a9e5d3c305fe23f2516ca8b159e1f2c978975902221654594845704ae062c59b8a2d0c361d9c1f193cb10121f8c47d877923ca1d245979507235a12a499d8b308bc744b437685e3057d5d663ae87cb25e2541c3d587a50d56158c3c6870eaeaf168492b5753830658caba5c0a901c95d261348267083d5a262e48376abeb191491a549b80ca526a92cd11524b157660e2823ca0f30d3483c55cf9bea046c6b05143a2860342ac8d6890c854f262a580caa7370b9c34c93c8a51b0b547cc528384ca099c19b408983860222919c3eb2b9d427635e91090dad086610c823c923b1d9c48e4fd380824e6c2564fb78f12576275ecebd072a57d26c6c3931f6d29d61c18fca94d305ec225837694bf021c0468a5380562904ac84a458b424d0251ac70d21b51986124866083ff07fc0f7860c945328a47ee86971fa528a634f86992139285e0e282492a1d24e644a8dbd229224de2f887ae89375d4c53497592ea629a424d844b126e294c49c971f142e0f8c30d87670f1e46f43d387490d521de43b088f90e820e1420c821b14524a0c51a4939aea61f2c5344937aea629a424d844b127224dc1f68367225e105452281c907aa1dcc3b68dc7057a0a1434892331481291624d975314d2112c1f6928d09365d4c534844b07da44bc143849b06ce5d4c534844b082a24e449b87570eb6363224dd7572e9229d4ba98a690ece297c484888b148a1f2c8f5849b0c1e4f1a522ca452ea60d4c5344a5fae9229d43b3975714be1e1cba98a692e9629143d8844107da565ababd74914ea297cba98a69049e095451a9581142d5d26ba997488f8f1e249bf91550f8e1d6c99f4a45948a5d5c52f575988ae29d2babc42b14515d5604c8d58ae975d2c52f574f84365d3aba9ca29084a10c42178a5f14a65b1452257518e924dfaba7c46521d15d362d695fcae1b0924312970d2dd95d2e514842914a55c36b86823eae93115c53457478c0a172c31b82450ad615bc0279358ae8b1f5c425569d91ea56faaefc0d901c200aaa6cc4252d3903b615382a90006002c331866f01da09c275ac5c70b9218dc31c94d8958f2b1c754838d1d692b1e1c583951ec929c6563807f00f229c2563d5df158d52563709494ae87141426346618c4a1982ba0c6d70d460ee41cd87410da2485430f8760ae7f0b043875239a4721b5a642cc850c19566e352959a9e570fe42008f2aae7b0284b9dc6e105595ce6172825aae6f0b3c12d57358b2616fab99c019002202527e0c2f329853b7e7e0839107260dfc76f4fc1ae660e041ca8fc0ae673aec1c18ec4ae63047c6fa572f803200440485443a8860ba41698e0aae5b1cf43a183b08a1f143c36b43638e720d8aa0cc011056645ea849d419282e14627b7d0931ede195c84c572b849a4f5a8fdc5bd23f55ca6129947ea3e318648f857278c4e469401580870a31576e08c807b2bb554360e282092a1a5c960a29723842e08f2b90c0f5268258a2b8fc25528fd4bee44a9121041e4bea9bdc20526f60802b8ec2012b7a44929b5c59926d51f6616791aa832f05cc2e88739032e1f643a95545832e5514258419582e60652770c29105363fd2763cee11d8e0e047e14ee187220dfc770571b8d5e4cba99ac59926695c660bc8220ae2f1c5cb8057158f421d1ab89d00b20da0a546e85711849a4442a8fd51f1e0d5c3ead78305228d5c36104820500c20114a38570b808e5c26353827cae0f172c2e281b2ae0b41b439490aaaabf18840d2955eabab0ea4aea56f183f60242b77d22d2c654eceb7896ee8b1316249d957038bd617cc27956858c3217cc0eb84f2a3cf18848f350758c3e5a120ccc22503311bd637a82be9f973f2c7e0838920e93f2e1bd837f1f95415636b835b20a95c0644a8dbd0af95bfe30d83e90ef15b0e0c196c2adfb1154b7dc3ed09295be63e48110adef00dc11280c8adeb0e94ac756f3844a2ba2b78c2d705ca0b8c72156efadde0b7c1748e0caddf3ec416e8e16aa3f3d0c14c8f5ea71f19ac9c7537f8f121f143d24815902a496a97cc7890f451ede0bc81aa8c6711cc02c457d8afe15f42f892f88b030414a8f4231846208bc2f985f50c6218cc2c091f70f6d227e292859b01ea1924061820f0456227c40f8823110a1fdc9bf56ed838a09241214ee785a622ca75ecee707263af2b75c18d1a9d5ba6b74844908862fb2b74cbc3088e2f62b73c717178d4d0644a912126815b961a59236a2bb1f148ae551f849a547ab33c21d2ccd) (ReplayFast.packedGroup 6 0x1f2c0888b9b248e5bec5ba4a0b8f96093c22796fd2f722e0224cc8f311ea02420bac49907d605d23b4c7490316569a0baca0b11fa1f2c3b48767093228fc36b8f8904ae28b40ba8b86952b134c2ce871728224bba505ca0b147711cc1404a3980f616a48f288f711f2444c1c2978294171da424c861b147e2b9c5059787143a28e447e83e90b520d4441a925715c651d45754a3995ce1f2c12795da94172b3c24c81bb0ed255f457347698ece126451f84e90ed2282c51d8a1d14722b3c12c81bb2ab61f2c57191bd0e924e8a51cc499141628fc31184e90ed228ec51c8ae1143a1d9cb4288fd06a21084571878f28ea48ac57580ef0e2e1684b8088ef11a65bfcab087309473287451c9685275a23f45718a8b87d20d4441a4a3baf0e095c567924511f9282e27487691416095c1404a0b941613a43b48623147e28e4b42828094730964bac97c8941713a43b486230ece126430d8a3f141623f403987cb2f76095c86e86590376556c2ca85b1151628e41f1818b2b4e4a1c3a48807237a225451d934316f928e651c8b6f113e2dc2545c7671042222c8e1920507c628e42be8b70941710945058447085e126427487690ece2da4594824d28ea48ac51c8b7101de0d4438b85a12e0223bc46996ff2c9a1cc2505c49909d21da421283e90ece186c2178b690f1e282c0c18b732c661d2497b87df16520d441268a38941710942178b6908be0fa430d97b716520934a3a922b043628e45b8841b06a21c5c187832920b1126651f8a79050228fc53c87cb08a612645058a97151628b40e8844f26d65a149f78111152a06bc2fe8aa103261d4477c87670c8e48d489c96d08933114c1ab91fb04ae2a6c088849927a62a841f68a9d0ece553454a4a9784521f2c51f8119152e197c97897c8952f28fc53c811908a61f2c54f8a9d01d2030c72c8449152e1e3c3d3916f1cdd2a7e3b387cb21ba16b454d8a9f0c2e03d438b88bb148a2a5c4779276a96b0dc420c5055851e412a1b5c75706d528fea158a3f191623f251fd4b5023250ac47e9515159e497c124846b15c628fc222834d20a95456a158280a96b50aca8a94b528565e1c1408aceaa2b50acbc4942b29694dae51696fca4cb0fac6da52058c364a1cb61877897271d9c1f492052eb92e4631f856a971f1db41b983d4971b51f483e4b7987e24dc25b6c5a116f120b66de88950e2e1684a8a47698ed250ac416412f8b3604ba416c82d0ed22e341408b6d222e28748f68ae911fa111c2d382312a522baa5b6c281147f445c5b687ad147d2e363b4862523d20a04577457b81ea0d4444f85f30af52de6223823096db46d45674b2f9112154a2f6c7170bda4bba51fcae311fa54a450e86250cb616545778aeb1137545c38b890b24aa2e2a2f6d52d0bda241a416c89b15ce20b4a6c8b78905b49945c68b911726226c3b48a3f0ece5e24597882d142e160422080ef26d62e3a51fcb8d11fa2b9c51f80e916d949965c88b93113623f457387690c4a51e432d8a3f0b2a16b45c7842516f246d4597820f088e03d42be822e972353843b4489ba8561da2118c7170afa03d4118476997222a6c3b488fd113628fc1a89265165e54bc4518b92aa5f2e4454d9265165e1da447e889b147e0d4441b91f316f149968ae876911fa2e4444d8a3f15362e4c1a883e9106a36045bc489b97221da402c8b2f15ce2e443b488fd2a5e226a5c8c76911fa188c8f68b91153a29e48f4952922222a8c54f80e914161c5c1a880c31bea380c18e8dd501ea54945454b918c461da488891e911fa0a0450e8aef06a20fa441a88a315c636045674b6d81860d6c1a68df48f8f111cb7547698ed2188c8f5476995362b9c3b48a3f23d61f2c30e8b91031a3adca1d92eb24ca35c23b4c769165e47ac125c5ff04951da60dd97cf17261f24b7c865d27a62e442fe8b8d0ed21f1c5b657cf83764afc5bc8357089a1f2c24b57cd8376227a9dec4d30e2e03d49de93a0af97083cbb3d76724495f2612c847300e5475630c91d4af8f030c6ea53258c3201ec9924e6587d25baa1c7c38f1cc9082e105841eaf8b1e2c3d251f9a3f23d32be1c0a7217145868b0924aa5f31d7497c57c185363beabdfc2151a9d5bae10786152dd507e60fc81eb0c195ef6012802904424ed23bdd41d284a1eaa0f0c1e10ef55eee516894696e7062c5b94a2d88e601cc1278a2ca71f0f0c1e2938eaf7310a45ba53dd84ae4f72b15c0f5268258aa5b9c18d16e52e6694388071012448441c93a1244a2e64a168b96af6f083c6a757b58aca4b028e4c04f23915ece321878922095ec6352932eaf5f0f14306408183aa0202bd6c62123115ea616997a8a33700fc8cd57ab858244d2bd4d7a91dfa1bec1608f31299e5e5abd4c6fb2f415e9e03181f1012153260b994c8af2f5e5c6f982d31c015e9677e82d31e115e8e18d9154af430b941658f32af3f07dc1fa579d80924e62bcdc2d105c63bf2bccc2d11e615e5e17482d11e655e56bc9979505ba0b146f95795af263c9c1688df4af270b04074579189d2024abc7c5d1007e23a60b98739070e23a2bc6cf392c3b174401f8739070e23128f8c1bb0c360fa42d4807b2c3a47c2590cb212f1710bc5dc8431084a2e5cb628bd4af13094c02c538f850a4e3abc3c24d2ef95e1603d83e90b5211ec433887f23865e0eb8191f09047))))) (q (q (q (ReplayFast.packedGroup 6 0x255422885cf0452255c012801f022e24a407a89a321ba57b474c49a39252005c01280e520b237824aac9c52f122534a8189c923324a744ec48e188a208a42e78957004a007c4aa818313722724af686170b3a26b408b892901ea23844d18e7c935b095c4d649b98b9e25bc4aa818308a2173c4ab820f21ba540c4e689290b365d9a4aac5cf12aa25ba4d6d5ed1f11268e12a894c92ab00940148451045208842e784a32a3227544ab84a70b8e1a04a1589d12f6625344dc89d888a3268c2e789ad129a25bc5c989d5031a005c01481ad12ae114490c89d90d0e1a0439187171d6609344aa85a1125126b65be8450934b54641d395069347114492f84510c4a09248f489570b9e276438b86870d021c8c312942b138a092425189a5134625bca8c969113aa26cc3238193283d26960e28249264d268e4d195ed1f09226644c89091529268eb8891ed12524ae482c8e0292331e841d944518b9e265c48c84511336257c4cfc431133b5b140ba491992be1144500899a88a311444d089a288a311442e6895f12ae005c34380290d0250ac3e58457035a437439189ac88a3267c4af89570b9e265c22889a5133a540c48c80c3002e009407285cd0d0e00a4340942b08ae250c0d687231bd926969af818d2856250a228c71108a21c5c4d244518f921142a08c4a70b8e53ca118c5a104614d562d0857ca40b5ea47a2495592aa3bda82cc96f018627326f6c18d1bd934a64699520940310bc4c949b9831a1c5c77b497f81be1c34b6f422f889208ba4acc62709461294a8485168dab1e1c98845cf92ae1b542e7942b12b21a1c340897f0e4626e450387cb0ece1c5caad8f8f049e268a4dcc6d5134350ac5c9497f8daa0fdc4e84959972625622e7d4110daa255c2e789a092ab195c77745cf8426005c2e68029282206b436a83f712ae1a1c34087cb13a21c8c2e789ad0c464374b42895512fe267a4d6d5ed1dea0634902895c8b9f0fdc4e880170b9a00a40d685cf0a4a16642f689ad137225724e8c45d26a926b61fb86232a065a14bde90590f021e244e8895c9343005c2e68029035a173c1fb893f0f9634a44bd89ad0c46540cb4289171402257cbde8781134126b625195ed135a25e2694c93f002e007c86e95ed12f2167485585bb1a52245a2e7c4a30c8a191c4bd87cb21ba57b477a85cf21415046a1586d48bdb192c3c385eca0b34d544d2425187e2114c128497f92f613644ff489ba0220b5c7cf46d592fe540c36a8957084a245c1a8889b127e0fa441b883512be48644c3489b8b420fdc82c889b130d4ed64698b8aa727411cbc549678842259a928c0f51d25481638b90b292ff48144bf50b5a16a42a432b8f86a40b0fdc3c487c524092e4e251801700525464a838a9d8eba06aa4bfc6870d021c8caf686d512ae25fc2228717153a49442128979172624fa928c2531f0934a6049807b1ba12a76a8b890b24aa47d4484887f0e2e1d9c325939324a2134c2ce8a9d2166429c69489110ca2195c9b95393888a2e4c928536b9f0a39f438b80f512754d563c497bca4b709349e95251884a25e26dfc07d1b8131062e384a50c42494236acc410daa24c43e2878924b5310636a8c4112611b569aa8dbf13361b54a8189e08dab5e244a880170d0219e400f84e900fe1b5404b87c51ba136fe3e2824d0946005c3408679003e5ca4b9593d3022225444f086d5012e53bc03f8dbea6ab27d4bc3876713365e24aad8950a687091cbbe5325849a5a5293bd51925e6541a92dcc4107ee481633297bca0b31e243e2881d2f7931064ab89f50e2e1e1c977890910fe242c8fa9255153a278448386870d021c8c08c864b002e00944bb8213208e27940728525018619246208878a08f128c00b84a7004a16dc2b6856b0e1a038a54ec5a10c2e134c54e4f4f9e563d3a7e5c2152b313be620090469b1b53e4a214a039f9636341c68fca94030854109895e936f10a44db49ed81ea5f1a4e8c525042a192c32289831342207c998893a9373261c50394eb13f126860dd961a92ff10944c347b38f0e1c5c3d9495792fe255c90289d092af255c91d8a0292af3be44ab89b913da496c40390591342077c500897ea0b32df482c89d0a4b726e44f68dbd24b626845be951713a12df63c78b7ca4b7448477c8957137227b40dd8447272625fa902c9b9084a27b282cc9b913da10944bf4ef9a0b2280c77c89a11372322c4f64ef992fe26e44f682491b023be282cc4a50b8e18949284ef9884a27425ccc6210bbd2df610d93b4937326e4a158956937326e45be81d517031e3c25180170d1600a433c87cb0f4a06aca8c876096fb26e45b8c7cb1b3126e6a15895716e226e44e8897f08ae1f2c50184d913422dd612796fc96e32dc44e84b73af425e925b8c42912fd28062518183031a54645004b6f8c72183259bc0f50fe2496a594d4132e112bae0dd9324954705540744aa18d521a4220bc741227256840148416953f5e646ff4a9da6aa262a54dc0bb06092a5e08e8d36948f223c2a84a3f8e2e3e3a51dc3a5288245ea13dd29104f5231e12e86b9118d24e638b89388497092cb424a0b8f8a56120bac175141521463c48850945b147c28d84b72349282e94e8aef14764a7447e87cb2856114c551861b14162cdc0dd820f145a01cc12b861d2eb2291c5ba83e303162e62516d42b1546) (q (ReplayFast.packedGroup 6 0xc5caa08cd10b262b3438b8acaa727289c64b941129a24ec45138c97008e0c6430186052726563c1cf83d4a727289c9c98c96a9a34ec45138c97008e098c31d86370b8e172c301860529620bdc17c80b900560194a82958f073e0f5aa58ca27192e5046a618ccca763289c64b80470c725bd4a688a27192e011cb7a93938c720be43d4536b808e17142e583a303ee06c2513ca2719992da602494cc944f2da45138c6296d353cc022936a944f5044a7993b1198a289c665851328de0262513cb6904d6289c66083012a3653e2513c59516d20b04a7985c528e63324020869f072209c44188875229e504431b9393296230bc2b682250a86289c2d484aca96318dc02182fb014e52c29c9c59519920b0431b860118a21634a908c2f05f6333c2b58541095a13a49c95521823e545604f96f6a823504463e826b16d253cc0ac82fea8235044a79550989d20262a82c6390f51540e18d8244a9f31ca466854f399aa53e4a7954438d76510aa7cc65718f953ce60386010bf20a446668cad0dae1b04b5054c98d4a14625b4d4c916d205d41718c2f06b653b62fc815702a6196aa6fc5d10a962e52a64cb69276233142448c7ca98b17242e28ec4a8df07ec63e4b6999822da41468cac96d30b5c9d88cc50c7618e41de83b7198e106c661847706fe0fe447e83ed16d14ec69d882991981510e2e485c70d424e929d8d443276231f2a21c28f195a0c4c66384750c7618e420d8605062a091462886010c6e0c5c2c98cd10c065504a19944316ae1c5c5ad5443add2112463e857701ea332c0af8a6aa8675b9c5e1541f888e2ef2a08c14d18f94fee0f98c7ca6d74dac63e53b1891e33529cdc0430b8e172c053969aa72716fc5368ccaa6d717142e581f3035938c62e285cb0095385e63581d91829382e63281d918110b6e2fc864285930b2416d82df058a38c216dc2dd05930b2417482d31c490b2672182d120290b0e16182d905c20b1c7d142c38592385c1618e3085930b2416d8e0aa6bf09d41d6535196422fa29a2c54b1a254c9e2a28d1aa62f09d418345878c02161c32152b98792499e31b858aa04f3b7c1da8ebc94eb3b3c6c981d9204d280e53a8a029d8b1a8c3b04ebd9d7a0e2c1c4838d1d89103e46786fe881b103c20651a98eda46a2928c17b0359379e6f38e3ca4631e549a251f780724e6a0ccc03703313a762d18e9c92670b1449951d78d365e3a8cdc6152eed46660ac96f08fb31a643ec4b818b962e02258c69f096145161649494a1330e1ca6445d78c2a175a82cc3912e7128fe34d919a8f2f1e5c51f5055aa0a1142823c0472de93fee17b94ce9fe70bf4a194f93816e58ea521ca4308a13e3e30b91d69f034a0c9d84f6faebe4512759c64d2b053a7630992308147184c0514133869204ca6d1c6131b453a6622f956a9cff1664aa54e7d8b364c5a739c617247d37b62d3946e9b07169ca624b818c0a54d251fc76d2d7528063b9966493ff0f9c93344b1808212c22bfc7af23ee15fa4fcd0c32b8e27b614383d893a31e5c9a849cd8dc2233643a88cd0dfd032e34d85d10196002caa249c980a20e8c8a349b9809e19a42b493fb273126b646488cb22d644c4a51800304e1268e4d189ad1fe60a7c6c149ad9ff6268e4d189ad052a36b24d6d04b13470a4c14b8d9a92bb268c4ae8fc705263eba4d1cf931ff60a647f9495d851a41524abc6430c0a08fa4aacf851e861c9c7c1495389d2139a4a6cf8f1f021c947c6493bad2a47b4a6f49338dc6100415449118c8e02fc0c88226889b1134bb248d991321d9c48d45cf8cbe1964312825888a323644ab86870d022444391893308a225dc4c387cb147d11462e784510452255c012801f127650ac4fa871700b2045c49880f51cfd24ee00b8029172606b449d8b71170124ee4fa895113e21c5c0c68eb2926711444ab893308e6261c02c8b6d122d24ce22884730d0e1a0439185cf0452255c00b8025003e016408b89330c46411c32d80e50b2a253449d89ed2725253638b844708be3dba499c47300b257b49b5491191b247cc2e748e18bfa455246cc5cf24761a1c3408723122223842e7845112ae236438b89871266165432b894d21ba540c4ff857b12752536228822912ae128c012801f2bda42844a68117127603d474c494daf1216ec5c994ec9267255c22885cf11c2244434386810e46236438b89870452005c01489a32bda27e42ce89332f122e4c4ae81ad140e0634776493388a208a44ab8025003e045c928893a91b308a446c89871266195c4aa89a313f124ce114894d21ba540c4d189ff127616542bd48d98ece111c5b693e1121a209446c845f213123663b382290cae50444aa820d045a23642f993351346254c499947913ed244647085cf08a208a44ab86870d0248ec4fa87230e2e244432b895513c2268ea81895904b12556274859d2bda429a488c911129b57b4859491192ee005c01290dd2a0627940728931018639ca470c7cb0d0e1a042e784570e461e3c22888e12856095c4c387a51726257449d87490a56281a470c4510452255c00b8029004a007c38b942b04ae2e4c08b81ad1d3a3bdc07a8911122e063424d45cf8b9e1f2c47045cf91c2114411485cf138a268cbc4894d12de5ef43c089550ece5dd24d1c5cf11c211444ab8929138a2db44aac7c513b123862e788e108a2) (ReplayFast.packedGroup 6 0x1cdc3e68c1118d2340c0938051073a1b8ca498ce9108e100439c88530fca230c1b286b700121b4c274808103591f3624886a7053e0a4c8b98c048e6f1d242e885f90c0a060c10382c701420de42e283af044a238c54387371822340c093949322d25bda39bc29f1c2e0a4c1e38c048923032c050837904c6011ca6182c109220be4a2187370f9a289c2a188058ba200ec06580a1044a201443b8a3f09d22134b7b87e90fce1ffc8b5819b2926075469192611921213608c94a50129201605087ef100a213489b819b2926324462d81d527f5289e01d80a1087221dc3f7913a8f9b00ec11287cd228610e23e6c5432b9a337239bc2630922510ca6182f905821a6c24e80cb0142097c39b85430f9a338c6328cdd0dc60e742898cd722b6100439c86b722fe0ab23e6c7cd29860b040238263144e0e74ae68c6e944f032c05080bb0c7618dc2e385cb0c061814513806500560f54631c32b0171289ea498847109a1b8c12f8a270e7233a41498cae944f230c46386b7196a144c8ad47cd84c6510cae68d228e6f098c248944329860be416080470d3600ec25480cb014202ec1bc8637144e0e743e6856d0a26456c3608c630fd21f9c429916b292633d465d84010e6d318e0668119013202540f9806118fe301e08e8c4a944f00ec0508c7518ca1b8c1558847109645048a784ad019a13a408c811d012a018462447cd84c61244a2194c305821a6c01d80cb014218ec31c839d083a1f342008cf50dc60aac423884b2282453c25680cd09d2046404c81f319011f36160869b0076028431b86010dae13a428984ad0b1621bc43b8bd122d61fbc15680cd0dc6168469144918e9254120d8c0472de1032e5138c970c7206c4065849107521f3417e87a88f9b4ec4248c7cd036233446608a27192e098c31c8c07199e0b7c2488cc508f223f413a87a928223334a1a86c11d69314631c9480985f14e49a54c078196289c7f98c968f9b289c64b80cb1fe6289c64b81b10f9a0e7ca82485987f210d23e6cc7d144e325c631849103620ebc3588cc308e6032c02683790c723fcc8bd82c10f4e121c66383f92316200a248c0cb0362289c64b8639074a3fcc3d440cb8362289c64b863b0c7218dc2e28c2f0f9a2164065936b072e0e946318cc3083a334c112849119924d2c6289162892317142e88b0707f233542408cc68197289c64b8859008e1f346688cc1185e06c41bc82630b8e17142e586030c0a3314a58830504ea3334a399443199200ec1498cad0d82114c36983d51f0212442748513073e0e749fd8ccb19a6318c0ea812b0a8608940654859980e06c43e68cd119820a7c1f68cc48f9b33446608c2f05ba06c45138c970f9a09cc02388fd180e0a5423c8477195a33141de8cc68f9b17142e58859035a1f32a08ccc519a233041498caca7f705047b047cd90b233446608c2f144e325c131863b0c6e171c2e58c63044a1f34662847914fe07646038c7d052632b4032802b0122050405c47cd985e318c11281b1144e325c31b85c5072e0e946618cd323ae33249a591630f9a3146283856f0e1a44d23e6c5c5144e325c6318c2f044a06c41cb8cc3074a334c8eb8cc9269614e48b1873902e6098401b885919a2330416e837904c6301c09380d30fd21f9c429836507f2331c3e693fb18f91f366688cc1185e301c0938c5100b6027c3e689150b7205929fdc5c70b9608e49fb825890b333446608c2f05ba06c41bc8a27192e075442c8c63006e08949fd8397074a330c6698173032a1ce43fe880102e21fac1b2913707f23144663946f180e0cac14a8caca7f730bc6688cc105ba06c45138c97198a11e447e8275052633348b98cac90b34fec5138c970362334466083a3198a0a7c60341b1944e325c2e285cb10b218e431d9411083a106c1da844b036230bc6688cc1198a11e4631838b044a2bca0d8ca27192e53cc5138c97009a33446608cc508f217142e58c0729a206c463181d907162a9aa68c5c50b9618142fc81b3040d5046a7c85cb144e325c2e28859185e17242e583771986504466383f918c608941c08af0a82317242e5837719a233045138c9729f2504466283bd195a53440238295180d53466688a272e1e325aa08cc2f198633445138c9707ba0deca0894d0a9f3289c64b804d2e123332a79d70b1999534660380472e1d50460388a27192e18142fc8cc52726318c103822503b229ea9c9c5c50b962162668ca27192e18ec31c85c90b964e4c668839706ee0ed420d4cd1a726289c64b8cd105f218e4a408a27192e334466194110c7218ec20e939305f2333c17b8c2f0c6e464c66485710a962e84a6883f9175611f466354d18c6e464c2b8842515ed50465138c9707020e0c63195d519a54e4e5138c9719a20be431c87a9198a4e4c6038a27192e334417b8c2f005e0b0430285f92baa318c103838b044a076453d839f052e330c6568195062a200462887eb02365452668d393180e289c64b863b0c7218142fc8cd125e6318cad29425185e0e7c1d2822519861074662820703b229e453e842307f229fc2298cc699a3334c66893b1944e325c028917b0d4e3332668ca27192e318c6688cc5226a332466694cf165a30bc1cb8cc3044a475a668d39318c618142fc83dd040e4e4c60381d9144e325c31c86370b8a180430191351992174414b8cad062a))) (q (ReplayFast.packedGroup 6 0x1bb494440738012032c040807318be0a341918c6080e70024065832900e506c61468ca480e7002406582dd044a01cc0d88081087200240658379013e047489b87e922620a9c1918c9523ee32e2153c26728860a9c54d86c7196d0a9e1bc87eb064632520d8c323189d01ce04080090196099c379828d194a18e4a2180730f51020600480cb064e02041cb80090196180c302832307b5020604080090196099c3798cff0b92171c35d86a70d21020600480cb0646020400480cb0de6099c2e485c703621a4435382a683631aec153418598e6152c636408187ba002406586f304ce0cfc1d9832312ba01ce2e485c7275d0026004826900e60614040839f09225412040c0810532317a0c2c08106f2061414c81b0830b02ec040800904d201cc152833f0b92171c0c28275060a1b9ca2186910d8e0a9e1498cb6830b00241cf808100e60de416383dd04d20284152825f0c721714471822508f22bb447e82a7030a1e92153cd110ba244d468341858b8a08945768963006e0cfc05d863b0c6e171c2e584870662301ca9c80b92dee287453c87e902c2061402388710fa106c605d82a5067e238c23c8c9f279632ac2438c78810300241348073054a0cfc05d808105fe0c141cb944319fd0206163800903620a9c040807306f217143e68c9d11c608941cf8cf915da0cc43368c572696458c08e85b914391f361bc839711c60ed464f42a798be0e5c63441b1801201cc16380a106f200e43e681b118d20e6c1a78c770d3a09c4414883122d6453c15380c8836300e413482c701420de40d8839b100a510c1a796f70fd244c4b9b82710d3a34c2402c39b058e00e413583790fd620c48a782c701420a9419f80bb1a5e3234b7b848d06a24f2a3f5c2710d3a34b20d8c2c7007202841bc88e3044a33e41988c57023a44dc8fb87eb1a0221840d847cd84d60a9419f9644854f0b1c05082a7044a53641f68c68887300e401b8c5e87e7171430085f908710206004826900e602041f98491a88631c221cd4cd2ca2012428f43f398de1cac6394081844a0b1c05d82a5067e0fcc18286370ade2ba400483790b8a10e41cb839f269610fc68f8d250102344a21fc543264d10e605085c50872150c2a28ca71a36349ca39829b184110e62e28d1f1a42328c8fb854b024e344ca398c1a87e7002413480732886347c0048073044a028401b812b058e03243f5886106f2238c0d8c2692886342c0d88ca5051a0cb465b41b186f20e5c21f8cfe801301cc00482c7054a0cfc05d8c67044a06c41f9843905fe098c248443992c212421f9ccef017618dc67983050ade52f20d8c00906f2319c03988e319d6089416380a101760fccb7b87e90fce45ac21c8cf3228a06c221cd14118ce1f3440285b90a72158c676843919ee1aa488f8cf0900b0a9419f8cf12886098c17f95c28f9b244c248d44319e10fce08e81b186623152039c49100e6002416380a106f20fcc67a8c67195e524c01b8225109621248a78861052a5bdc89b8c0d1902046462a8061036233a421fc479087d0fce2488073058e0284152833f06f217141cb839f0f9a09cc42683f31a0632c46828037044a524c425914f052a5bdc0688c11025614e4402934b19f52136039884d052632ea426c07309220e7c1cb82c701420a942e294931096453c1498c61197a32dc01b82250102289c06847cd89220e7c1cb807306f21f341f9829318c11f3616388e3109a340c3e68d0e909b1714163822515da00dc05082a5067e524c4258335229e034429c934b0cda1f3623c845311f919b668285d119f5124616380a10922317c6548cab2926212c8a796f718f204ac4264491867e02ec1528073001219b417f82c70b8a12441ee839b07e60a3414d8cbd196e3014112947315da1744659466d995e0a3464d449185320a3465843f380120b1c050837918ce31d46349493072e0e6c4238c5f18ee44c4a4f43658d3a09c2039c00900e608941bc88e3006e0b1c050836519ea33aca49884b229e44dc1958c5486cb08941bc88e3006e0b1c05082a50b8a0edc1e38cf91a1e524c425914f05325bdc0688c9f024e14e4685839f182a4d2c68884911a0d01ce0048c6700e60f1c1fd8c6a80e7002463382a506f217141db8c690532317c638839f18ee0d94040947318d9002616380a106f21004336800918d211e40398c75231a524a039c40101760a941ae866d001231a423c9567075e0b1c19f8c5d00e61aec63840738b8a2a6c62d830504aa01ca004c40101760a9433682c7067e17242e385c5001231841328c5d11821b1c3e68c5b07e601cc61782fe98b717242e388fd279630be13a93a506091f3646084010cda002463084770f992306200866d001223046304b9589d21b5a460cc750e4e31c48cb8c728cdb0de416380a1054e2304425834b292d00261bc82c708020284153884710a6460c1af8361001219b41414a9b8b92171c9d347ff8ffe0652513cc2f1965213632b8ca28fcb211c42990988f9b0cb46354737a2d60a9a369d09923022124153436588f20a7c4608bfe8103124425480bb0d4e032c31b85c5067e0b1c040857106ca30842a58a9b22f62e5402885d117fd0d9605d80cb058e0cfc18280bb095218dc2b885c522f6014414f8c6929be3402040c2632886032c16384910d3600ec24e80a106f21a9c12f85c50b96) (q (ReplayFast.packedGroup 6 0x27f45fc942b13f727ec5f34bd38b025c445fb8bf3281e22624fec4570f121f145f3882b16c2348c2c4c21b08d211c42c490de905720ac94e8bf89057491441549fb93fa126c4fd8bd3159127ee12989fa97a727f424d92452f0e2d824fec9fd16c20d4468b49fd963e10945e993ad13f9345e451882b959220ac6458b6093fb10bc5db49fb90562d8431291e919162fe2415c9fd13f6497c4158bd31a2e2f9a415c2490c4a2de4415804528ed348e5e98d17884a2c7a689c5ad0a5a04dc05d935d0ada01240004d119a220b941748e149a2339a41718fe28c5718ac995491b8c2e246a687c4490f65341e3128249038a080a472c26704d22392681d5190aca4bc242cc04d2e11063e42c818f14fd33fe75c83951f65334e31081f72d39226e44d82cb19a533e616582d707223b2a67bc6c316dd33d62fd85fd0d9933ae3c7841c994b33ac652901a99d70b1416e8e3699ab33547e68fb5053e35fa66accd51b6a0a646cf4cd5853a4e72669c89b058a3eb2668ccd105960b5c7934cd19dfe0b1477e4b33ab162ccc1628fb4999f1294253858b08a133366668ccf058a0b7c7d14ccf9f620b4c7cc4ccd85ae0b94aa44ccb999638e416f8e5099970ba416e904c99930db43e74cc78156467c662c6f50f4d330e05582be99831e3c1b787572e5a1d1a65fc78b0eaa1e9265ec84d00420044a0385e50c3e4e6265dc20f03764584bb54cb98046534a658c64b2c1932b680c82dd058a38d2652c2d11c913286010801301d532762e28642992f1a343b68c970055326e1ba83da992f0dd43a34c95a6b20902601c62118050b9ebd48f3285870b0c1734c91822a114263ec7cb27a51c662c18718980f05fc11042e7980e31f4173928c98fb38341678e2498f3004c0bf91ba98eb008400980e298d707cc630c0450355317e35893aa98b7181430183d498af0cfc09681211bb531463918954989f0e94a12476f8e3a1dbc9bb4c499e3e3d7c1478f0691c3238432e4c2f87d65baa612c43722ea5cea563cc25158e307c3ea8c20958f2b1c612cc2f06f630941c4838d1e0257547ac4c2f9e9a47e41c083831d5257547b24c259e9a0e2c7534c238c824faa610cc211e060e447544c2187120e2c74f4c1f983e0e4c1c68f02983f3d941c48f0c958f307c563913900262b8a60fc0512b9619dc13e4c1b9e9e3cac1fd8f28982f071cb004c158f1e4bd2608cc11053a0a7c7d74c11a0960a6c7e34c0dad4e3a7220fc795083d301e1618fb1202a0b347214c03a826451a466c697119a2b3a5ffc7250e523d125cbc1af24a20eb25bdd04b08ee41f22c4c6030b112cc6383857095c30a045704aef83a211ac9ad4ae9aa0e43dcb194ae3873e563a567c697007612b2550caa1024a04b46a44aa19ac2048c73a4a9b9e8235a40938dfc94f3449424692f0944f0a446164a1d8ce652ea4b1c14b028e196a4b0c3bf0c191f0635386d08e33114438c87228f27501c0d747918f221e4c89587c092033af4ae58a029183532436b4871801e4c6242cc19303162b0a426c01125d11f363e68a02900b098c35991630fd74aac34847cd83ea3b7a0c7c18f16211f0e35286a3231119b60098094892316d45a0443fa40e080a21cc625131d10d60e28249047d0b868fd825885b3172cb4442a78b5a14b4984929484c311acb8641b1887e4d146904185997e32ac1488c24819b0fbc103408183f60262039c6a52e85016e28392de801301cc00480cb0c02180c02d8081052a0b7406681b1054e0bcc36694c3184a2ffc11287a1030a308a0d8c08103620a3414a8c0300e632a4ae687291945033616e8081052a0a3419f80bb0c6e17140668c5f0362300c65394730ae232842a583092de50336040829300e6314468187271a01020616e805b010232e4039872719750206040805b18c2002406585c505e644d46598cbf0f4252dc65e408180b6171464a82d9053632dc6029473196602042a195cd196902061bc8c9518c200dc34f8271106221d45ca84ac80b7016c040837905ba03343608225194a0a6467f83b7077a33c468583f908ee10d2066c6050012032c190863b063e091403986030c721f0c05d805b01020cfc90d8261019a0eac1b382dd044a2b8c5778acf0892327c14c8cf8819b02ec19f826107de0fb416e82250199098613385c90b8e0ad45508308819b29e4a5c88fc80b7002406580cd0102099c1bc82dd044a016c170839f074a1ac4a0c8261181a304423c8859063e3052170c2a72a0909862e385cb008e523a02dc2a70c720a7c3d4822505ba00dc05d839f074a33a467f826102e60c8415d8c5719f6027c02d9137093a240215dc6370b8a4d2c8b185050add0a9e13385c90b8e1bb43568690819b020400480cb0b8a1b04066829f19fe0e9469682dd044a5414179913515da174468b40cd8d82033460f41858b8a44d457685d1182d033633980090196099c2e385cb0199020604086c118e103360238065296645ea040c3790012032c040807304ce18e42e485c7019a2ffc14f8c6918e20e9435386910dda1ea2066c267017618ec31c86370b8e172c3018605008e01940158321063e0aec15994190f86091463591350d5a31cc0c2857105c22dec5988449172d020613385c90b8e171421c8c5f05b20a6c6388bff06421b04a398c4918da027c08e869f04e220c48a780cd030a) (ReplayFast.packedGroup 6 0x188c22e857d0186169c3898beb2a52136c2d8825924564eb484981af175e063c6f447138496192456185252f9a2d6491580ef0266170eba7817488bb092c22e8beb0a5a47b412c93ad2a2206bc5d7818f07ea31a222ec49b049648ec5f78ac30aea168438b845d17c2188c8f685b704b207449d6821b035e2ebc0c78eef18de4aac8824077849648ec5f7876721da2d6422f80770b862fac3898be124da18fc6e390e91a451c4e12595ab1585170e1258ac321da2d643b383eb0376186c38b8eb317c216f42cc824b1586186c2e181af175e063c1fa8ee28b87166429296c511fa1bf4389407784962b0c8768b5924762fbc3b381bb0afa01dc5f591d317122f8203bc24b158615f44bf88fd08be06ec4f889ef00ee2f84a9f88d91b8e345a03bc7670c9a186c2ce84d31132222c43f87fb23ca1dd44c584ed0b860f8c03b88c4817b092c5e2821315864a745f787672ab62d6405e857d0c922cbc24d85a70bda2fac0e8876708d60454122863f21c22bac5f04b2f8b025c445f58e7f17c102f61258ac317de1d9caad8b592f0e092c56183eb0936092c56187672ab62d6451c8be1165e02f45f54b2f8496126c2d086d50e2e242c92a96d8959716649f34a71ad8a2e6a22ec5a9113221fc22e49fbad8a385a46cd7611481214621881748c1f49fc2fa954e88bb186c03d898a88b314cc37c444d96c2436a1e4d4150601092ea15824b089a1174593824f079215f422787cb160e251c58c8e7f08b22c8a226c7cb0496115c59383c90afa113424d85a715ba2a1c03c834f0c1e58fc77e460f889a126c1258a870f96183c58391bd0e922b740dd8b1907d65852307c24b1a92092c5d9444d8f96092c12b93d727ba47ac58c8b230c1e11345838457237a2c9c3a488d8889b0f242be8e7f1a91092e125844f10a21134549489f8186192429292fb165d11361e4857d04961f2c4fd844d09360d3c2d380c30f1e1e9c37d8a712c7e2b2c97d8d2890a3092c428824b0f960f242be849b01861e3c3d386fb0f4a1d2422b86490b4e29c4b1f889f16ce2d8c2928717069e4b942a94a718f96126c3c787a7079229c404c8d4701d20bec1a78d9e913f06ec9d148518f96113612b844c8497092c4284459849e116408a93c484971f2c1278947079215f4125849b0186381cbb68e0c90a33ca46dd8ab9169e06ec3e583c90afa21445eb93dd0936115c7868bda90a31f2c44f849b04ae4f5c8f58bcd0c1e3e244288bdb0ece3aca6ddc7cb079215f43248f4f15263d6456593dd2c7e126c0618457159a11242298e592eda29c46dd4f598c9e14942cc8457159a1e1c38b8d0f120e242c43c91f52bf53d3e7998f590f963d947a7963f09361f2cac08b5d0ece10ac51c817507ba4e7a7b2c45709361f2c5fd963f085605d41a786d72b613d661e4857d1e66126c3248f6508ae3d627b2c59b0bdb14942f64f59af9a2d9a7a7d58116c53cce12b87cb24d13cae2d280009e53083c1098b4e9e1b2d0c5a74ea9ac1e0eca63ec63d0c7e106259ac63d0f492ab608a95248f93205c8e181b487932ab475483c9089e1e3c3e58c7d2ed22b743d397790936159c3e48b34955b3aa48f683c9045250ac3c787cb18fa5da43d39779093616542d6856702ea381c0608aac9dfb2c8c75cc7172c553aa61e482550f96437412b878f0f4a36649e08a71013237421e4d42b07922ae475491ed179a186c3e58c7d2ed2126c2ca85ad00f62f5c7c4898b10a221fc44c8bda9d530f2455c8b0704ae093c24d8b4f041e06ec3e590dd179a01ec2d4845717b64ef45eb8dc98b5a02646e44b438ece48ca57dc1c917f12bb6460851e8f930304703445ba94222621e4d42b08b60f24215817488b7116c54383c90f922bb22bfc7170afd1f262138afb08ae1f2cb7e8b43164d116e12b824f09362ecc59387c921ba2c642d48aad0ee2116a1e4d42b079138365388d70879338341e483ed1d4f1f2c9cf4bb3950e2d0eac08adc95d70fac51c4aad950e2b7458c8aeb16450f261e484e784ae31f21e4c1af09362ab41e491ed0e1a1f2c3d587a70f16026453887611ab21ac41c88d7e8793126c55681af07ee1f2c86e870d0f561e9c52186390c7a1e2c3b086730cf6516435885710ad63b1c07080d90ca616b489c88ed0036139c30683c9077655a2556cbbd155a56045a18455049e47b45d9876714720f74acb45e98bd617a495e4e9fa7de4d641214e358c7a15b270bc4311735383638695b29a93115c5934ba587de10bc5d24d2d96ea5b146964d3181ae14c410f80f92db934b62188b349a4b0384ab94d2391fa345e2198bae97f31e3c22f83671402105415e92fe97ef03845204bf387160e549d44be78b2611425e9c0e12d712ede2178bbc96eb10bc5a147058e0a0ad41824b6197e20c02456c0d711592c7e30492289593159418449fd885e2ab24fdc457159920ae3ca85888afb27ec5b0882b17ce1f2c68b8ac9037627f45fc864d0afa126c9ee825723f62fdc32e8bf30e2e1674269860f0ece22643fd862b8c5a18aa2bec9fb16c2345c56489fd17f215f4ad68bf28afb345c56489fb16c220ac5f387cb037627f45fc86232c7e196458f8bf70b2a083c2be93a093f727ec68b8ac907d20f8c5f38bb70f962dd24fdc9fd17f21d9c4fd8bd3093527ee4fe8bf90ece345c5648a3917e6188cb4289fa9a2f)))) (q (q (ReplayFast.packedGroup 6 0x4eda8edc59b25f523863e288e0959f152c567519b8c8e466a588c24b16213ec63108fb0a3a7013cbda4f298c2e4c8a52fd6b514bd213e794884ea3775ad497a4f8f8b523e3a49dc5bb127515ee2cc857a848f091ca8641978d36065a8c6cccf2af52a5e1a89784928b2514ae78121152d462e30e8309060202acb4351818bba2d228bfc3df07d22a328b4c0f52c3d458685e9686a28b4f7c5e7513b8ee64cb26a7c61b041e4bdc22387492ea6353a895c21f0a624782105d40d043a07341054d51823a3542066c1c9019913c630b84f0a25342f42b64b7f91162dfcb618776a243483c93b511f8eba4dfa207c40f106543de3e292f10eba4be42b19506a1d71e3c2e2875d2d62439e13b95068ebf1d7cb3b50df95de1904ae88850841718742e296772812082a86ac5c521ba12ccb6785b724a642f4b935093a19a343a826cf9308352b960cf9666913b1c5c44e8ae4a03316ec2e2852d2442586410e88ad21aa29024fed1e90f8a27f412c4e598eba541cb6381a90f8a4be4170939897371e3c5cd8e589b871d743d548db834a07242358e9f038a06940cf81f510460a14af0443f848e07146e188db0c42069c8f3843f07364b1a5f3c7732d5d0c0e2909413060510fe0e282471b8610fa3c8c4a5094e2f9a2f0c7910bc1405686196b08417274422f8a010f32082c3484fcda70229049104fb384a6584a628d5070b6a16f42dd8ae927324b04339867518a13ec60d295129f47109453044998b8a12627ccc5a923b52c7e2d6852d08ca045458f858c9ecb1e04ae84f5980aa146a7a7c58d08a13ca6132826706653bbe2548eee97ef17fc11e498b8c7e0ac4386938117ee2ef2153c70d0b5a4e044c59295054e038406c92c31dc53c3622893f684c30fbc1304efd8b5a4c32778c64b26cd3bbe291856a85170ae415b869100561dcc1454ee38eb64d7a76bc1a304e60eaa759c63b04893a462128a0e9d1b109455a4e7f884a2f3a73cc5a500fa50ba739c425174d396695590c29c2f037c9ab4e0d8d8a44126f6c42516a1345e2128d169b77109455d4d4983065a42696c46b07aa0f641b48285104534a635d83369a4710bc5a24d17885e2e9a689c27307652fee0ee81292ed52fd62b9856f096a4c0a5f9c5a70c2201f4255942f241613d25edc5ad25992f5e2d0861100fa5b94a5087f4979b036407092d526b52ef618385710ade16dc8b14bb7822a57f25d9c21b08ca439a5d2c5bb2cfd2e6e0e988ed14825a3a5bacef11dee1ca476b44c3a18e130c2b54b6396c64dfa549c75b0eae2a4c5a74b678c225a62407c70b2915165e2698597101d11a63e2846896c71d6cb048b4f0f4d2d863a485d696bb16b494a446988d20c7423848ff8c8e492c47f919a969f4554381920088d311a486f447188e211a43059228913f166c44f4b2f8ab6190a566c30110b20c1255cc3012bee0c12549c72108a244aa538c425085e2922522d1330fb1281e0ae8572940b10942178aa493fb16ec32c49fb884a2d2247ec425151d1fee2cf8bea8bdf168407a8e8d1cf2195c74840bd88ce1f1486f9609237901de03b85ef24be02f412587fb11fa34b24e9c5a10e2e5ada47ec49b07ce322c1a8929d11fa21a492a886711165b243a489d30afa169c4ead64b0e69274e5028a0710d21fdc1a881c90c4a27ec5de89d317f616b44c58bf50b5201f468949d390ce222c4329121041e4e842f585f5247d23f623d843111fa111c53848fd885e507c23d47fb8c4a51e412997890afa445c32d929d16ba16d45b3939516c51fb62928599225117be05e80770bde10944e989d5169e2e9413045ef884a322c94e8bda817b01dc312824b253a2fbc05e8b590492196c2ca82492f0e549424d80ef022a2fac099c34f0e2e5c0495240bd849601dc94e8bef0fda15f432485ef178a5e2424d876708be1fec5f588fd0b6202f4872936d01de148c31f8133110d02f62d884db08be15f4324849b0c4a1c4405e858d063a424c1a793fc91fb126c5f086170b4e0d3c03e942f0fea1fe444588df2c9d02f6291863f017a221e87481748ff7126c2d3871725f61fea3f6c5ef178a5e2424d86250ece27c44f781c915f62ebc4438beb0b5a23f4077898b17c216a41a78e7300fa1fb24c5c52d0b561c6c38f965b0d22431c90948fd8b5a126cafe90eb0e222f842d496d923be39ca443c49b0e2e168452287fb91a65b622f7d7890936083c31287670c9a4af4ab894fb0f0e4ccc45d81b70bd617bc48688ef10f6204c4698beb01de1fec2be86490b4e4894443818317e6148c5d790e107de2f8410380712e051fee07785ad2bfa43ac3888be10b524d4cb8147a38e225d322c4c65720fd0b861708946889b086c3c784652e922df43e2858924621c1c3d1407780ee11342128ab90ff62a4c9d689fc8ff748ec6458acc889b01dc3fd844d11b35d3c428444d8ff601dc125844d09360d4491d88d9133e228c5ba444da0aa0fa44cf845f086205d49f282b106aa5ad41b9844d21860a1cabf86bb07ea2dea46cc43102ea5b145db489192fe21423fdc0770ff65e1c24d81d124320d4430d83e908d610945ed876714722f3444888c5822a4ffc8704891aeae2f5a3fdc077253a10945a7924517b51c4e44591c30c1d117640687f7285d02f66f688912c4501de1258ac3017a48ec5f7876700ee126c1f58a3917c2) (q (ReplayFast.packedGroup 6 0x10bc46c820b22be2b9427689cb167e169c1a8861d0efe1b2a4e5d15f132626441a8878f0b8a3ec486a8b3d0b523f345a089498e2e1ccc46988951b7a2a52276d23b11b2082c8af847309da10bc52a9789168913b61058ae503921e5c91d88d922be18742e2842f137626f42768a1317ce2524b67923d12b716c4348871b23192526105915f085e48ec2768bb90b4e0d4430e8bb50d960f9c3bf46cb8fea39e2276d23b085e082c8af89bd0f1e2b944dd90d5176a3ec427683510b8a3f34a328bba89db48ec276460fa72a2d02276c8d90416457c69144b9a66e5462105cb9304161d74b6381a9034212e41f4861b12921d9c2128d4f12b613b44ca89cb235a2d2c30793f72a7e48b43658b4d0b3221441aa954305660c141a696468c1f256c25c83e91292353c21284ed04161d744e591ad16961874b638183231212a43078a309397256c25c8949084a18741f48d4f230213b64ad861d04165b1c0c184b9084a1d748c48b930b8a13b491e91ad2e220744955885106d612a44fe89cb0c1e24924fecb83202913b6105875d13fa2ba433d86770ce65b1c0d081a917262bbc32084ec93fb256c10596c709722524212876707d206840d4875d17264c9486f89c7147224924d6c7e311f6553a4a4c4250972256c4fe8473041625244d68b21140a285491e861b07d25b1c0d081a903062e4c5a889d72f6e10c422081752a7e4fdc1aa922d2a863e04159918516f60e8c17f4a1588e60964a94842514c22d442bd8bd8940b11cc10589fd1292256c25c861d084a17745e749ad88e6082c4fe894912b612e41f496c70c3a2dfc21881750e1a26b423982592cf63e8c410842516a22f64107959893fb256c25c83e904165b1c0d4875d1726187488f89fd140a5c44126910d224a19ec2ca8c5101ee0cfc220847b10ce1dfc73f4a058416447c4fe8b2112b612e430e875d231212a4b6381831f46183e06185a7260e23c4404860e93fb2144105870d2d62190488f895b2d8e06840d48b93084a275c577495b933e082a276d01510a112e64ad84b909da322c47e44ed89da12e44ad876704165b1c0d4875d172618744fe85812e220934886867b01ee11042128ab5156e590455949fd89da12e430e820b0eba462425496c703062e4c4fe96b10df63a3474883510b4e4cec46a873493fb06840d48641084a252c57744ed84165b1c428870d09da26b62dd80df2af113b630e820b0eba462423989ad04b244942b1859512b612e48d6876709525ac43c088fd041e111c86790ff0bd617cc484887f084a13b455949ad84161d748d684b912b65b1c0d081a917264c941f38425242628544a5861706a21f84bab935908822adc2d681ce8973256c645820b06ce0dacb6381a90eba436c30e9189135a4e6425c8b930b8a25045cd885092b7082c2398a05129236ec10596c70352286430e875d2312436c9cc8473140a25244ad8b930b8a10c44fe8174943311cc1058a051292256c5c98dbb06d65b1c0d4875d0c3a171486d90eb218e087c520877309ca56ea502c20b223e36ec25cc20b060718743ae91892d8e06a42e2821b0f1e436c18186e927322ecc25c49fd86d60d9c5cd49ad84161d7451a8850929343dc72c4303843643aa105cb930c3a11cc4a4842f13fa0b8450283e9041626b42128d4f1672264418149ad841611cc4a489fd05c21f142178b930c3a39cc4dd8303886205d4a9f845f06aa0ac44d693e521d250243db87a10605082e502861b07d211cc4a489fd05c21f14217820b04b22934892952906a216545098d4f24ae2d02509cb45177215ec5dd4a05885e11cc4a489fd05c21f145578c8b151927f6217894904165c4491483e90c36236490c8d17084a2e8452483510b4e074423588c524ae2e8a4d6c45f0f1e41d452094b5237525264a483e9085e26b44fe8a05084a353c59c4a05885e27f494e8e7293fb26b4217894907d218744fe87ad0bba492a4fec42f129248ec30e85dd176926b6217894907d223644d68767084a48fc51c91e51492222c2c08899174526b646c92191a2d2526914842f151a4a746458aae912347d48a4420b972618742e2820b21ba16dc91e8811235a12cc929884d10e243443aa87a10ad61484015852f02ee2db2105c9ad0c3a11cc50989fd11220f7c1f4955d2dae283450287670c2e25245c9878f20322aac44c888b0eea1d24105489188e6187450989fd135a2e4c50c842f2496293444884251a9e2ce44c8878f16fe406444c8b40912310944488ba6949b28bc6a78a54943326b42178a0d10a225fc5024a13935a4c9450983df07d22832509d219135a4c9450985c5085e293452a842516fe292444c821b0f1e48845284a139426285490c8a18942b1d9c8f288ef111636f444c9517142a2c7c50749ad972618742e28473023226b48f690dd0b6e48f440891ad09660964929884d21a21d543d0856b0a4214bc96a8b6d8d22137490a8516935b046430e8473135a09644fe967b24160f7c1f4917f16da5b5a905c61d08e604644d682592cf627f4905842f249647c451c87671689492e59e8d4f17692db65b68aaa935b486491483e911b226b291fc425173d48a646c8a04a4271094559520b885e2a345558b6d155d26b668b8767084a10bc51c8b9e859f0b3c4d651f98b365f2a51dca3b228d065e01f8196a3ef333ca0151e18ce6) (ReplayFast.packedGroup 6 0x9640e483ef07ce17bc828908f19fa41fc18792150f8240843688fc50d260b3c3ec446997b2119e07a8bd68863078c7d142c39a2e078e21781e32476267c52a424787ce4aa20f1c8512d8a0f9c91d842f137a26ec1a8820b00ee1e3c05e822903c62abc22f862503924f9487483730c76091c5098b2117ce430c86d87490ec245f4351887d1769091e31f89bd137628d4386898b0ec22eec35780f50ad616dc4688bb483c702f465d852b01861d2451a8b20817b02f412381e30c4a0b0c218911728f2094c32d85b5084a2d243658b4a88630f9c05e8247041601dc30982c3085e10c40f186250ece0d34906877d088a23dc5188997132a07241f787f724aa274c4288b4d054e2d2c2d38bf3218a2e2cb108b488863109459c42c387ce267c16142e186a22fca161c1e30c4a02f4123842f0586445ca3c8253167a2cfc32d939509210b0e05e8247085e28bc4288351085e02f4123899113261e3c0f18625041601dc323876705c22cf41618b3f0392117c9f290e906e60dc431d8a5f2556430c20f90db0e921d84afa86af0306371432b820285871e3c30987670b6e28d41618749043a1f7c22090e885c30d444c889930c261d9c2d4845d0fc2488c5a084410df643a486d898b0e9245f459f41e3817a091c23381e307d223f20f1c0bd048e082c03b846705c2191c2128a8f031a11343a481e313f621443098767069a553c47888f921f60e142ea81db095201c470b963116961fb45a641e3841601dc05e824708ce1094547818d05c210c46d192a702ea2d2c44c81e31699119e42896c5017a0b8482a820b00ee091c2178a8d132245fc0c6844d0e92119c59e86230b7a2144a9f845f13a24f9487490db06e229048619543011613744c680550a31119e1058077017a091c21784311b4605d44bf8b3e85c3082c03b80bd048e119c17084250cca2a3a233c8512d8a02f41238473041601dc21781af22fe0fd446342c38c2657443868749275223c487d85d3095215ac2b9853101c25c9a123c20b05861894124865b00ee11a423397110b024154a3c876f084a16544e38bcb1792091c29283dd2cc51dbe30989ab0edd1efe1f395c48edf0f9ca3c85810ece47944458899139e2f44b928da30306341a233c46708d20b0c217842512522924492826088cf0f9c16182490c4a196c2ca820b00ee11a41a8842508ce184c3b392570fc21df422088f72dda1fdc0778115218a2f2c8f68bd088cf184c23383dd0ed5119e1a8876723ca1f8447b84410fee119a3b5c46b2ebe11c2234d25f05875e1c2348425058623640e8846b0ed629644628a5d10a210941058077089a1d241f4834d0c264a9c92b89090b324c447b28a5a8ed711a410580770ccb06343b389ad036913b6309975688d30b0c234971121da484a234c8d91d22236423581d10586082c03b861306a2109455988c5156e0f9cbab445d8b3a2522161d787041601dc3b382c3031a0fa4212844d0e92117446c843123ca368c953817511e2296c44c90fb0e1a574452e919b0c7a3bf222ec2c307d21d9c51c42c391b23a4442888d9041601dc3098351084a0b0c5f98ab485871c341f38a4312960d443f0975708822adc08a85ad16ba03840e740bd885e082c1618077017a189488b947904a6196ca7085950b6a2c849a18b4516be47645b240bd884a1174234820b00ee10bc05e9751089902f64a18a8f151a250405e446988ba37b4217899f1689117621282c3049a4574161824d0b025c44105807708ba2aec5e78bd929d616745ea85bb2bd1117687682c285c3109451842c3884a11743c482c30f8a0b8440e97bd085e247c4ca8b6310a10b8621282e10f121f143328a3085c310943e28473234e48642208a8f05c22a5c5a4445d88ba0b0c212846888e35bb4648970c88d310bc48f89d713b209845a84467adda03bcb72445d85863e8c42882c3084a082c03b861315762d441a8818d07d211343a4846708d22c842d3807908ba06d2234c62313b2275c38695d10c7218f43c5878d0b6e15ac2b784b7096a036496a87ea88cf2aec5e784ed00f616a48778a38889b191c49142c38f1e0b0c3e284670ede22043df876b0e421144428841fa9ea5ad486142c390a20b0c92f842f14310b0e3c7820b08e629343e284670ede47cc44087bf04b217f4301876b16fa113410d8469105611c4ba786590c860ca4ba4841f218e05d42ad8bf105852936428842f2e9e2866b628b44918f0964a1b8a8c907b231c41e4a158c260634b3949b38a624d724adc6570a31248e0c683e9183a17d491a44eda28a2aea105c923191610bc276820b22be109459c89b313620714124860faabe183a491c425085e13b4105915f253a2e9a48fcb3925362e9a307c1c50c1d1b2e9ca8b4c8c1f11ac74f44ed8416457c30e85c50f1e23643cb81c915ca13b43b386cb0c1e5b3c88b923d255610bc48f8923145e43541078a4f142a256c5284a15888e4f8499a890d0be62094116460f8d9613b410588d922be10bc645861d145e2cf4a3c8fb304a6183c59f46cb89da322c36549cb8c3a128c2288a4323121e84a1646cb87ce082c0e4861d0b8a1b2c955923d2d9e457c46c842f15ca13b44e58b3f0b4e030c4c9899102321e5c3c7885108be297c8dd91e327ca430cadc974b29ea0eec9a48a058cae3932365c20b22be23642178b3d07ce))) (q (ReplayFast.packedGroup 6 0x26f48b242cf8d320b3a0cbc387032d13163ac84c49bc709246f14add84962b724a1c1391285300e8af8c02929715a44a5428b84ce0a2a402c4a3100927e6baf89f89d13008c89548db834e236a261c67309852fd67448bf49a5b54dc6964c79804231e22e3c5c72e8d325e3c88f80913b166444e4bf3869e2fca4e6c2d513991a2e3458c96919b152c4664ac786f22b1a846c11508a24d62837d3c32b6e4eca810c48b1e85291e3138a46898b13142f250198c360facafc4fcb95be02f45ad4fc5817a2c227d1c3eb0ef93e5e76a90610ba241ba7b2c84111f53ca603d8f289e9f0a4c78f46338c662c2a539c5a32ca629ca576c6070bfa2bb2523c3ef0392068c0468206914f229c3188a469dfb01e403e8a809ddf2ff40048c08932f00c44cb4d1d9a3a34cc2a58c469aa335446a3418f8b9a02f40c6818e9d7307ccb4e4e9f842a2bfa74ac5a11d713a467e5912310853a36a9b948f139d3a1e2dd857288b7167422d41dd8c2a06340ee48438b42210a73fc3ef0ed52b765ac80bd15b939e605e8ad29ce7295c05e8a209ccb28cc05e8a1a95af2d4c05e8ad69cc7298c05e8a249cb3185c2794897842a225a726c7212546162a6fdcdfb1421385e02c8a909c0b1104bb84dfb87c6292a6fcc3e316751f1e3e38bee9bdb083c5a34de38c4a4d1a6efc1d91ac1376666e8c09025230c26ebc7870af536ee33a93f89b472f5c5354d4f89361d445254bd797ae28ca69ac6172b89348e03e8d6a992b4fbc64a4d17a1264cc2658cc511609324638b8a849247111c4914c518b424b2260ec5a12e2d25861e08960981b235c39a4beb8206058a5ebc44914ad2f3e092812b1a692f2e0948dd8977301dc5884ba3823e35325d0ce810236384a5cdcb9b1bbe04a474a4b9b8246046c7314b7f96fe38b40918dd696ff046c0948e86932b159c4ca4b7b87865eba5b6c1a122952d961108c9c96c731d41104b5f97061d1c8614b4f808e09f20e5c1cb2e452d3625284a71e9d2d2e30486cc9693103419d4b3f85fa029c9894b21966a15b258fc3f706ed2b2e302820681d3517c86380e8956f1c245a74ab58a265a5a559c6c1285126eeb7a8055074a57544dd4aab801e00640714a97829a4fa254ac0ab05e24d32549c78927d52a3e17b934c94e3011cac74a5d8582038a52cd3210f4d29468c9875d2695063e0c78aa6949f1b043e04a4d829e010cab64a198d061b0c5b780632bc6024220bc269082d28562fe97629427005c82a80e4940b017cba287d292ff152c4bf41fd83fa07b430649fb8032004404b49ed8d4e46124ecd2d50489275e02394d6939f23b41eb40d397b617eca1640cf809a01542b84003819e000c06949c7822e26cc8ac49bda696141497849bba8aa2e641fa49b380d2045a288c0650086054428849ad89d216fa4d5c4e90995265e0ec8194859b0b344cb499f81420b5406849978072468a4c6c065131926560ab82fb01d1264e34b93c8932314148b24511af4e025427f85112f5d26360218151295d262e35682f9298125fe01d91430959252e355932e92931f9c8b588b49287010c7b04905920a2c4a4a0c2c106b524de508807d157900160028642925316bc57f84491625249651180f5161d248e2228a30923f247c5f4844317a9247e2238449178123f66f18dfb0ba2381246cd5070ac644922bcc5250e2e16642bc48978f0e32c44838d0e8c6b17048cd8eef0c6915e63268879112e241c49b857891a3546430e971c918f06ec5bb48c58582436c3d486f519991ede0d587b72119220602192e301c521f614a8f968fc30b043f048518ee627b2415c5a917511fb60bd941a8fd7084c2f647e1a7664f0cb4f91668fbf3034a8e47c7978a59245f547bd8b8a45823b7c0bb095222fa365c34f1cf1199638b8aca8c5758dc44c460f80f201fc53145ed8b3217b22f7ca051bf1161692c966c8aff1614306457b8c2e16a43b3857f1132134c4a4887f024213ca248c34f2ead11a63b3871708d2134c31544698ece193444c84d326e5119e1278496889b0ad4183443187c24c02217c1c50c1d1096027856a85c30e6cb4994ac8587054c0a78202848f4e64184420b8f861b420f1c011136502f610580bd03c601dc12383e903762854732844d19761f1c47f880d08ee1d2442884a924aa4dfc70b8b210a96150c39a4247817a322c428820b08e602f40f1978900ee091c16187c50f124dfc8fd93eb0e921094559917d15690b0e1238473017a078cbc48dba848f0b0cb05834d041602f403b8613041e091a161c473017a078cbc4842f24762aba0f1c0bd1916078a153c6470c9215f20f1c0bd0452078c15382c30f8a1e24bde842510a229c49bf87a7124a2a4a161c431054f082c03b8613017a083c1a882a70f8a1e243b887bd0882091a153c1e3017a0a9c590857b084a2f6417085b105862f3a170c1e3017a0a9c59084250b4e15ec5ec842f174e08a423982c3179e188c26d952904b207241f783e719fa41fc5f387c104de1b441d981f311810b0e10582e100ed0a9e105807703c602f415385ad0b6e10945ec8467179d0a9e10580770c26078c05e820f058611a4296842510a227644eb870d16ba15ac05d80d901c212a447688bf031a2aec31283ef054d11a6161853906a2082c03b81e3017a08a42178473084a21445ec870d0b4211a45e7862323da) (q (ReplayFast.packedGroup 6 0x3b662198427085a2bfa765c28106aa2872262c28106aa1312573c7a10e1a132cbd644c5898a51e450e44c58502457c5528673089a05d41299695224a2ba40ab879b098a3632570c72521551bde06b85310add13c6b8290b28503072431085c50dee300c1408287242a2572140c28707e21bdc6018773039218848af85c52556485430684d11db21d247658f0d27660a0445b807103ee177c2548ae115ce59b488a84f09e1b1bdc2e286210392485476c8c031e1a1e6c7f4906d051a402a786cecb089a1bdc2e2862103921dcc30684e518061a0c340867d217a00ac57282bf1dc333340ba4ecb889a1bdc2e2862103924aac90a87730c1a139476c86830d021e7c765894b217a487c2ef4ecb889a1bdc1f885c50c42072495592150ee618342728ed90f3e1e846018ecb19a622da765cc030d061a0431085c51d96177c13b8a410bc622f49e54ed9980647f4765c1f7116d38ae14383d68def11342e2862103924aac3b9860d09ca19ac90a86f70d061a045ea8309060202ac015819f2b7e037c04a88b697ab457c5524a6da0c641a4392906a8fc353f4394872b215d1bde8af8aa50e1a11340e486210b8a1bdc17a87e12f5a4aacb1647e18dee1c343b986830d0211340e486210b8a1e7c85e92ab0c1a56fc272819f2a8642e237bc70d089a0bfc37b879f09891bde38681c90c4217148fe97ad25563b82262c6210b8a07245f38f930ee61a0c34092ab0c1a190cadf84e5016a487a226c5c50c42072400a80170a42504c0d284c523fa1d543f0844d2d9e57ac47a955f1f621bdc45b926f02be195c56f8be70b7d113633586912186113237bc1c92abe09245ea85950b8a18840e48011002a005c7d885212826069426291fd0eaa1f8437b96cf002629b497895590f361e843488643060e0ae41104bd58392094caaf46f78a6e1a4486186f7060d1f860e48bd507e21884a0985212abe3ec40ba825306b61f8229bc67d17ce14da6f7cdef05ca0b8c7004def9bde0ba47844de5858a37942e88e2a9d770b741688ecb0ba2403a173d205058a0b9a753cea705ae0b947a24ea79dfe0b7c7844e91982236b2745c2e920e13786168900c9b0f37d416b8dee97ab18845ea426da76609b46664d51af36509a3c8c311061e1e426a0cfe905c639ba5ecd49b07ad2f560d2965697771d9c46342b7a4ba1d44b51421f843e0adc675453da1f620e4bb5853d23352e9e2cc89390e2e234c3964b8f820e3c3223fc47f27a92d461ff88ae968b3b641c4838b06f63aea4bfc69712fd2d067f791dc967318e490a8b8283b7076c7534b2980f2499256fcb8328152aee1b483d08813241c1528408955f09bc3e083b2954b18848c994132b1e5eb2546c64724ba064c87a428b83922e3c1b390bf2a7a3b8c76b828a94f32424530c88b14912956309875103262292524c61b1f4528e65c583e1224528c67458d510242049c6f04a2f8316186c1f190d294370ecc0bd83ac90fb0d9c85f912f244e0c8419185908f9306343e4976a902b060c05145e99fd2422c14e8dd088ff06ec41091c303b9119e2d490c488a7184cae243598f2a290420d425780fe35020edc1db06b2114c12b4455844a4a1a1a9c6c110f9076e1f6835307e21f2c22a846708ae361c1ee81db08fe1d9c21488150bd2186c8ac834f14725d5c59e963f168117a63c38a8d089217a4ae24815945e5604506447f9b0e115c23383f103b61f2c22a8815168a2abc52a834f00f23a4423f8bba902b115c23383f11b0e10a40edc7cb08aa0f740ed8767102a292459c9233154920563b387cb08aa0f74980824b0c3a29e440a834f20da2acc59495cd1f6920565078a310c36062cac641db96a22e9c5308abb041e062c03c861b248e076c40a824b10122f6430e8839285a48945ea447fac7e4ad2233c3f108ae361c3e5845507ba44ac50d916108fe119c56f80790c3656048a18d9f01325d5cb1f8ada95bf29dc8a2844920b5119e544846715be01e47488d9f164a58fc04c51618f9653da50dca1f141228ac50d861b2c85102642d8408901b20fc4065159a66206ecac45145869e28228a1c34f143544ae53e8a2116122d0c5694467869e28aa22ac45508cd443631f856d05fa15aa6c3cd8706b2112c12bc7cb04ae125a762d1a11d8943a68868f069dc3014c1234d8787da361a74cc3a32aa9361e1a9844b05624f941db833307763a64874974f0f1e447c1f887cb2256450c8e3487d9b0e3ed4770887ca2871d045f887611fde1c2445b89430611434e94390d325b944ae2e2861d14f2160c4e35123a3be1df26c3cfb51afe0a346c34fb59b3e3b847da4ac98ac62b220dac18d0369447e012801900220084529510d9e860a6c6b55021a0421234244906ca04340847c447cfa8121f3ca034a53ad6a294a87fc7d5227219b410344cf86120c1413a84ce8cdb006c33650c5869e48da5fdc18d103e208441c91c317f51fce86284e30fe543debc98e48a1df1184b5a508fa11e292a338c1870ce143ae2148a4aa1bf09a494843c987920c2286ac6d70c4e512a868d6a51d6d433e5998cc728ad43162e29220a127148c2b6508fae9e5ab275cc0bd13ca48944984247a2ca091a49cc59912712f5e3108eb89247248c5eb4b6381522d8a509c02514253e06308928e967f56f402d41cf969a073a4dec13f167d16be05e85ae870f) (ReplayFast.packedGroup 6 0xb4c7d0499b85d2397a1acc01706b1239647282e505d2384a4c3c57102ae15aa4c2c14f140d260635293f292f725ec16b82e520d125ee7f182df1f5d25e683482d3202525de83482e91c8125be16982df2021259e0ed945702e9257e1bc8ebd12ce014c4af85ff231206ba158c2b102e9259e1bc8ebd140605ec0d5895f92be3af24b2cb55017a2b624afc1e7183d256600b860d2ef608dc87c495799b647fc632493fa0823b3c2e8903084774fc44ab823b2181001616c8004926b0bdc89a49319f4a0b8c7194917922e386c1748fea922f0b9448b491b9e1e0b2c79b491785c639c2472cfdd05c639823eec32102c11e4665186428e1f27b48cb91910dae0cf435e96db022e08dc91c468f8bfa181c28e85630a3d131680982dd1c5d1206bd48f7a803f007c26284808d0f02f44b54681885a05d233cc1c907b5131633c80bd098a25aa33cc01f08421f72272cc2302e912064b989b504d210cc21481752d16270223ec0bd13090c0613382632b6a4f0c0ba402986023b8200fc01f09ca099c13182690902121423e802907120dec7e1448183b605d41338263199a2ccc1318269090219e200fc26704d2105427281db02ea007c219896a803f007c27246798f42280a272c8e51362076c0ba842b12c9129e51a8174894b005c13393cc8947016459d4451a83a451c02682c8860b1f54ae587450f51039e1718fa081c750ac312825329c251e432d91170b2a16d427280bd15fa2bd457c939515ed00a60ed95c902e9007e0ed842702e9005e00f8017094600a407180bd13362df44e295191726069c4db40e381c6005c014895f16fa25bc4bb915f12cd038e5c9801680530c140718029191625da014c0e30ece08a410790550f2200a405e801708a21a0433c89cb142654a44f286cf018637fa014c0bd002e1144251802904b2457cbd69519139631ac3a481832c623ae44f0891b102d038e4fa80bd130d00962b38d50803f268400bc4510946005c01480250d0219e400f80e30b5a16c436780e7130225ec4bc84ab01c9039e252845101c616b482a879101ce24d2252c0bd08a2038c2d885ad094a27844fb80e78f96039a252c0bd0cf21a0422880e30b621b3c2d68a1309460394a7781db02ea1f2c0608e6e81cb3dd432b90a081c741540728b4d199e0ca418e80e3094a266c05e895e894b0c1482a8b4d199e0c7422884a7094a474434780bd0d0e261a347d055199e03945a68329063a038c00b802913e21a3c30981ad0e1d038e00b802503b605d43e580e319491c3e5a680ef12ee1e4412c891725ba083c0c681bb17f63ab2347d055169a333c18e84a30d0219e4a1589590f221b3c4f085a920c6426c80594ef02ea1c34521468788e602f42238791200a228c829893f0b5225644bc444f8f8633342478b7281cb03940ed817508a2005c3438029004a19e400f87cb049e113c32f94d50b5a1c3c92140e5860a11442c08b7d0f2203944c3897712de1114a8b890f10d659ba072c68f08a216043c88b7d017a27c44e280e51262245a347c451002e129c014868f12a342348704931831a084c05e89e116ce2794521870d29b1039605e84510b021e442518017004a1894124967b2a5203944f2938913c10c163c4967508a1039e2288539002e1a1c012867903b64f7438780e706090d561aa8174922f254405e893e8f23245c05e8930860b45ec0ba83070f224eca164c2c9060a05d2805c349068e24c2573cae720360b4c838500592ee0d4448b4ff585ea4a5a7dac5670cb13e8e5e28bbf09562f02183c3071b1a05d27c9c45f217d3b2e9a5959d076538ae22f885123c5201e38f8bda83bf554c40381de9b3f1d9c5244d798b524e1a698cff5052e367a620c3fb1e4d2f663b38aea8fc30cfc3f04ae7858a0b7c81e4a6989f6142c30647c38f863fac1698fa68f870b2c172903c8d1b31040e487890d1a1f0a529c0bd16391f0e3b8862118820a043c487c50f4e32fc88e93a522a912fe3ac87c3097e1ad24c4c83513091a36346867b2d0525364f9871713d11f764da80bd12c90f061e083bb082913965d48bb108d22eb2262c45f2d690d6e13389888503072431085c525560a021abc41b076a33aa140c6210b8a07243b9867f089a457c1ab8aa5098a0a041ad95cb06ee47f4adf866d256e43fc38683b7221e48543628bd91e190fc65c28fca86b70a0422681c90c421714572845f0f1e1dcc3408a5309ca1832140c3f106ae0d6c14044c583921dcc6bc83f106ae0a041ad8a69077a0fc48af8aa506ae0a0431085c503922f9c3b986830d0219cc226831b08d60c3436b86cd09ca0254698894d0b7e13143ee494d929a2b9c2e7494d8056457c55286210b8a0c1c85e95df099656fcbd681f50f362532698c6d7077a457c552844d039218840cf8181256e56fc3868c2317b3401c32b926f16f31c947f190050522372a534c773039238aa1f8c35705021dcc33f844d039218848af83f11a62120c5348b7917b24dea698c3f103922142534c48314d24dea3eed5df060d13163108ae70e1a16fc32c435785020d5c310844d098a51e4adf44c5a2be2a940e487730cfe18842e284c50fba1e9c3c7866b1f251f76262819f22be2a940e486830d021dcc33f844d1d960a1c9fb8f930f1e117c69891bb240e1f727c9c6d70392572c1eb979f1e1b402c7f482911ba1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0498250458582448220fc41f02e93b5e76b81749c6738cc0ba49fd93fa05d2820d18b02e92ef65de8174901f203c0ba4bcd979a05d2689cd1302e93b8e771817497672ecc0ba4ab7956e05d2566cacd02e92ae655c8174a0574fac0ba501f85825772382c70502e932e61608cb897a72f4c0ba4cc78582331a50ec2c11439406e160942098bf0b0462f501585824d3263ac2c118e931e61608c788bc70b042f15013a62e05d2807c2c120f1403616095b6a0174fb40ba49f993f205d2551c2c11545001e1608006a00b0b0499f4ffd858253027f1c2c1241d3f3616097589f874d5c0ba4fafaef205d2596c2c116593e9616093aa94bf297c0ba46f585821bd213fc2c104fd3e5eb6f81749e6b0b04ab247658eca05d276ad3e502e93aee16095c2992f325c0ba4b83970605d25becb7d02e93a8e160916e9c6f53a40ba4e23a9ca05d270ec2c12985379616094ce9b6f0b049bc4d93858250726c4c2c125e509ee160827a8bb30b042ec4d47858244b24e5c9cb02e91c0e381817485fb0bf40ba42f985f205d2139c27302e90bc6178817485ef0bdc0ba42fb85f605d217ac2f502e90386070817485e70bcc0ba42eb85d605d2177c2ef02e90bb61768174856b0ad40ba42b9857205d2159c2b302e9036606c817484f30b0413c4d3b858245ea075c2c101d50afe16082be86130c240ba470b8e1605d2384c70902e909d613a817485ff0bfc0ba40d581aa05d206dc0db02e9332e8e787ab0cae4ca2662d5d102e932b6215870d8e1a05d2650c20f24492c860e892aa95bf2b7c0ba4a75a8b21d64a8340df81be05d2267c4cf02e928ee22590be93930f9c41a499b88be328c462c45f2b3d1a06ba786808ef7189c047898e84330864015449381960b141658c98891f23140558028891b053c931448b98ea16e4650448785ba0b7c73443d383b605d4245848d25e61ac4a12875d17e253048bb837909261e841e98ccb091e076c0ba82dd05d23d148228d9d1daa121c11290571476265a247c48b091a124c3d081db0d6245dc1e994c103b605d4665848f1a7a0a5c4bb8a4f1c39123e0ed817505be0a7c6a244859bea0b7c70043d3891a124c3d081db0d6245dca12875d17e2122c0ba848f090a0f4cbcb470f8e1e0b741628d3a89271dec24981db091a1ac48bd802d284a0de48bb94c10eba2fc4979848b02ea266c4e482d11e6e3b3c53a901f09060894815819514770fe4b4087fc9393076c0ba8e371ca60b4c7388e6f052e465c711499b9b260b446a3477b83b61234358917b002250946cc95b719891c3e3bd8d3c89271c3c0ed848d0d6245ec008917702ea124cadb8ca4927f1b5c86e916e8ef70b446c444938e1e122c24981db091a1ac48bd801122ee530416482bf063e45b44d1470f891636da246c70f0916076c3bd86ad22f600440ba913500a23fcc2f2824b195a1234adb470f83b605d489a877b1fe61ab48bd80510022266cadb85e5049637942418f331392098c51a8639091e003c50e8b210e1e24fc73749c98ef61ab40ed899b02ea44d47f9917b00a20044adb85e50496379424787a4927f0b4449f499b83b61dec356848b091b12341b3827a92f325e416282df207123f64cd90a48ef71f2c3d5448d83b61f2c3bd448b83b644d44e48c4f09165074a118f968917076c6278a3b091645ec35690da8917076c4e49135189e179451d824b072e05d40268f971d4646f4245848d28d623f429c82dd1e923cfcbc68ea49d4728ec0ed8c4f1d7646f251dc1db139244d462785e502ea28ec008804d1f2e56dc1258cad0912379647e82d11e5a3a8c2e88f34995b37946564ebb83b6272489a8c4f0bca05d4245848d195a092c75d88fc9f2f17940ed81750f56122c2468f969477076c4e49135189e17940ba917b147619d4356848b091a0b9c6618f97849623f416e8f9705d2379a6f2cebb1bca379a7cad07f052e4002715c6f30d21005e00b8e2a9673005c59c4d57802e355a56fc01715bd0d6e00b835a8517005c14544cf802e133a7b7c01729cd1fce00b87f29dc3005caef4eb9802e4bf2085c01702153a3600b8e8c992b005c64a4b5f802e2d7a074c01701d1286600b8a18939f005c4e74e89802e5dea4ecc01713b10b8600b82e0883f005c20f442f802e10ba728c0171d1138ce00b901493fb005c4fe48db802e236a21fc017087d386e00b8fcc8987005c2614823802e208a407c017101d2f3600b8bcc9a5b005c6964261802e098255bc017156d22b600b88ac95f7005c57d4bf9802e2fe2577c01715dd305600b8c149c13005c9ad45e1802e17826c2c017235127e600b89f89a73005ca564ccf802e4b5252fc01714bd022600b8088999b005c9184ca3802e46ea635c0172e4d308e00b96ee983f005cb414bfb802e4bfa5c9c0172c11213e00b884e9707005cae34b7d802e550a476c01711d92d3600b94e295b3005c98a4a43802e51c2520c017148103de00b80f68483005c1204a35802e2e0a509c017240d281e00b922c93ef005c90049f5802e46ca4f8c0171edd1e6600b879893cb005c88149e1802e431a4e5c01721851a4600b86908057005c01549c585d23f247ca82971af926de17289b71b5e0a3c6c249b7853a0a447fe49b5936a0b946a2829d1ca126d669c8e09052e383a4d8c5f90c0a08224d0c9a11fc60b2c81c49a185ca) (q (ReplayFast.packedGroup 6 0x17e42b5856d0a32145c70e82fc950f092c56180bd150d48a62e296689c731ecc5534e2798520b744a08c7e95ef2bdc1688e2698570b2c61544c585a21312714d44903b538660ed92291c7238626f0ce291bc131066208e2e9c7738a471d4cab9956190a7d4cc3105ae30aa71cc6ed03b65cfc350946b24521f2c6a04e0f9c1e0b8c16e8fa89c1f38e416b8e0ea4570b8c7d64e198f960f4ca24493192620b441658e189923032c1688c2895133244544522983b63cccbc952278732572a90fcd7b0596363a909c0cb058a3372907c7732daa1b32714c2dd058a38a2906c1a71731482e5b191b69f371ba47cd973ea40f0dac4f84fd1a7de042c1204e579fa20b8c72b520189d6396a8ffcdcb05a6363a8f9c5cb02f209da649cc8718ba174464951e389c6044c2c651df9e5e0b2c78251dd9e0e0b8c6ff51d991e602428e4c6d728cd46ee37a8642a04b181430085cb204946ce2fd85ff00dd35f68f697929ae735cc1698d7ca06b39841689034a1b32934ab69039808e0c1a7cdc79d236d3a2e52e879d2179392635680511a75385670a8e2f05d240e270ac2d305a239a2073c0e705a23852713cf9b05c6389a720c6a9200938561658e1498af315c0ed4cc785b61962620c2c51c812bde71382cb1c1d2bce3d98af294f729ec36b4ad184962eba53dd1110c4647ac4a040e781ce38ba228c45100512716055905a936f3a2c72449b5936a26dc4e24a1f83b653d46638308918b3e341728f0e8f674a74237447385622312237c0bd15fa11bc6458ad088df02f4237847324be29ea239c0bd08e62bf42379787143e0d441f4861b28ea5d5c57c4473a1b211be90c80bd08de092453d8473087a2bf4bc38a8b143d11be05e9787143e11ac0e884731b02090c21e80ef022a2be42d0846f15fa11143d98717121647d496593e715ea47b457b446f83a211ac11f864108e6360421e8243017a5e1c50f835108de5b041948c411e79435e86b922a907b20f414151459436451256cc67515b10a2e1f7828aa357117c91745378c6e14da1abc78f06ad24061bc890093770f4c4dd4997ae1e462a25fc707097d0df61be8996898719dc261425184a25e228d4c01f1469468e09d97c2a31b0104b46406b84ca01aa715c2671c5526f602689bc9f9b3f340ed518ba7860bfa86fd0df003d4606ab3801ea2ff09a43a086908c6b191c31a4a7389d229ca50cc6c514312d7e3848b5ea2f70f9cb314c798b9631e22e3c63b0b8d130e00a84c29a5b07446965177946a1e9a184d3b3061145c690a919c97bf49245cb4b1797be02f458b516f8196459e16282d319c13bf603b8b068c1f046430780bd1df93dc67b88d46a1f3185c9c847fb8ff62f822cfcb230b3e2c62812c06f0055405685e90149b1b3af450181af02f6503210fd193043e364c2b948c588be5d7c46290f9082924de2b78d471b19183e30789369f933f247cd82e520493f2616582d31f9144567c983f4994f445464c82df194d445616b82e519c139d603084a49a9744546a58dd5025639d26a5c1252e612a865508f411cf604846b44c57af26245a091cad515ba482459d411f824605bc62b811f1a95456602c8a76a28f3d047a285411e7d3dc61b38c7c9e5701f47954bcf8246000408f8bcf1a952f2e7b890648247048c5e5514592020dd4501514386ce0fd26bad14305be0b946ba51439b3a0b5c6be4f7185ca3eb27b4c2d71fa9361e7b482dd1b0d3da66c382e31dfd326e0588267094a23b464d4eab9ed23aac2e88f70a26b35746b0828d1ab544be73082df1c7d19be386857286bf45ac0b8835f06c2002c33782ac80d7029c035802aa25b290420e4c57979e315c0b74bfd97fa190a895c5fd2da52b2e2fc8aca979f315c5e74e2b8d7638aa76cced9087a10ac2118af2a2471a8caf551219bfa0b8c782409789d2025a881c49b14c612ac5324ddb8532366a093c1270191047e092811f1a79048e09191029797376c0968bca8e330cc438c511f8ee20f6a88ec5cb005544567a08dfd023a39ea886c0bd14112e760cf802a95e302f4544443d95e202f45ce4437887a02f421b510398ae376c08d8e3ea1ff1bcc15f50f986e200aa87ad1510dfd2fae34b91aa974b086c230c4610835119610d846527c503f607e804d008e09342dd8bea94db2c6c38b8b1681fb5c445368ba501fa317e3568d3a81fb2e9412685bb0cb617fc13185730ad64fcc3d4863f18be36241cf823d258e03f44564ba58e1a2e92536d32522c51f863f08a6c95b319f42978ad8a1a70c9c4ec50cfaf5634ec9f99562a18f56943d450c584c600ac45680550ad9430e1d18397258d208e51a89cb0f51073e0e885c508d63254704908d104619048e391cf050a195c0e790c10dce44ec39150c186760cf42f182ee891b148418342c185821232245c2c1091524fe160893e989f0b046274cc38582330a228c2c108a1087e160942282eb087c0ba50afac0a05d2837c2c120dd355e6ab817486b70d6c0ba428b851605d2136c2c104d92e965d28174a14344340ba4ee19dc205d2692cd2502e90f261e4817495932b240ba5079a23e05d20edc1db02e9091e1238174a0e30b048e4506b8582433a440c2c11101416e160926296bf2d7c0ba4aab85822aaa074c2c101d1415e160917696c70b045b14a93952605d282ac2c122e1300e1608c02a0a7) (ReplayFast.packedGroup 6 0x2c8b18639054a10742e282d11872309c6228c330ba21004583400b813a088c090800b0b8a066c9a586b304c6180c30281990e1a2fc4a1a8eb50d820f5a111c09d0336002c02a85c5269618dc2e586010c0618142fc82230a3e0484386856f01b22b8c74642238b8a002c2db934a833717142e4945483330bc417982ba827f0a147704121af56002a04ec00b2f5617149a586391989002e04e8c6900160e741d483a306f218e43d482f305fa032c0908ce9186a100405084370e6e2172090c09d18d2002c1d486390f520bcc0658121073a0de409f8cd7080210dc1af885c827f18e431d8c6900160e7404e83a90f520bcc20e80cb05fa076c9168199053e0a4c6028c2d195e32cc65b851308f204fa0ccc63918d2002c04e83a90f520bcc17e82630b92272c02886010bf21b0428e85171926275c0f98c8c827f32d4200854317810486634809d00160ea431c82f90f510276634800b073a0ea41d186010bf2027409f851d1316048209fc6a704f50486634800b0752541204ec09d001639240908c3f05be30c2090c2dd05d2338204ed22d0c0217e404e812122de56541e381511bca1472090d22d0c0217e47fd851d0a2e0544bc9409d9c92002e00586b1027e415c09f8121245a0274618922f05d2032ca358ce0813b04fc005809d0bf2180428c86b1245a0f4c4a0815f18520ba49238c8e832b0b4c1688c3e827f31a40ed800b074a181404e90fd02420e7c1bc863b0c7206540cd95a50196107466c8c6519ae30247058401156202f409f837c832b31a400583a50c0a027487e8121245a065417582f319b2319466d8ce11862382c2a582251505065631d8c6900160e94302809d21fa17e4300851902420e7c31c80cb083a065417c9237190d065666c8c6519ae30c47058401044a29f204ec12118d2002c1d2839f06f218ec31c809d131633646328cdb19ae00fc0ca82f305fa032c20e8c31080208940b8419580161ac47fe409d80161ac47fe812118d2002c1d2839f06f248b427481db013a032c175819b19b2319466d8cd719c230c411280370a962b3c586887307ca20040ca409d98d2002c0908047074a0e7c3a48379245a098c04e95a52736319466b8ce118a6100405287ef2e75027631c863b054a10740ed837909d20b240cc8c33186a309c61c8c3f080200fc0b880bd04462f044bf809d02b239ca04ec5c503b602f45e285cb2ede2ac4043802b013a30920b8c1db02e1066631d8639054a10740ed8379014206646368d1b19f633b411280370dc210041568aff108e0f943ff41998c7618e4152841d03b60de401d8125246a31cc6808cf3080205c657f83e5032a04fe1af87fc824b1a5c2a589cd159d0486634800b073e0de413185cb067e048409f80cb03324e6c2d9916702e2200c2898c6901960cfc8b381db074a0e7c916886f080233b46798c5519de33a42a0812508f22992437cc6901960cfc8b381db0c7218ec1cf841d074a48b4437847919f633f4b2e8d010a82296a437c34f14ad200e19f85b322ce31c4131939b19e231642008b6b0fdf211c42988028b670b1417e41998c7631a4005839f027e048402383a50c6e172c30186051d1a316c63183d6827f0484634800900161ac40cd813f187e3ff4179413f8b9218042fc813f0a2e38ac3938c42827f144c61e412198d2002400583a50c7618e431b8121033604fa090c6390c7631a400583a5001218dc090813f986a0a7c5fe412198d2032c162827300160e7c1d282630b96180c09080a700d6273a090cc69001617e4300851d0a320e7c06582c505fa04fc91f80cb058a076c31c863b083a312c6008c8102421004739413f84c6172c300860516fa04fc527806e80170664005922d0c0217e47fd82f70a3a053cbc941998016066c0cc8ff322dd0f1e13185cb0c0217e428c85171c3a05c20cdd22d28d1066631c82fd0f5105c60428b7c801731a491684e904c6180430186050bf216cc28e89571a0a3bbc672800b184e30e46189505147e510ca35886f1886032c8b58295126648bc6168c3321760f1c61b400b99ca0de42e28009005e319466d8a3f044a21cc43b8b1102e220043f78b070332066c211800b00f25bda672cc4500123392682c5f90c0216cc28e922d2a0a3a8c17c49578bf218042d9851d0d4e31a4916924b1a0a48b463485f90c0216cc28e86a7248649244ab524ba486255c6229249aa0a491ea7882f905a2032a921c33f248516ce63484e92a0a262c92485b312ae490e9238009188916ce4c585c51622492c583842305e6032c200924319ae0e5c2d9524b8b8a18ec588898b0d5a011c31c8171001211e461a83971a760bcc20e417187ee33946328cdb147e21bc0b8909906ce335a924cc692a0a262c63b92470b8a01da923c9570012341291acc3f044a31ca682cc270ba230e2649c63b0c6e172c0428145017200aa634c5c90b8a471463480472b5e541263bcc77044a3112634cd0503b617e4300851d0d4e17242e287612726491c72383f50b8a31a43d98c93175d34162fc8601246931a66348c7707163412634c38d072a31a2230c63b0c721182923c5f90c02146428e8639298a195c3d25243869a2c4291fc639246f195c3d34c8789d225fe6148c8f190e3174050822512fd48d6596851ca4671ab413d5231819648be16882c5186148b62db86370c02))) (q (ReplayFast.packedGroup 6 0x292c491c1a1039d23d687d88390f0e084c326853d2ed6175c8cd8a65085602ec3a484a91f8522266c08a570daa2ab4533482186d6272a317c2bf06a916fe3d08308845744940718aa70c3a16fc5d685b12cf616d41158ba91756292c47a852100f634dc0618af28b7f038c55387c51762016452580f526aa4b74579422b81c62a9c0dd91250c3a16c4b3d85b5175257045d58a4b03064754404883919422bca071caf304562eb40719117149616842c98bab09722cec12489228b275b3c30e85c5003e47b42db8811096646b40cf81f303ce146c63591710d4614c48d491288973192406191f923b6060c44484b881c7164c1158bad1752134c2ce80e30f8a292c5d886170ece226438b857b111618bc3c3877525ae593421e45938456007c30e86592e5216fc53a8cbf0502155651a832793c21e9a115caf31f66292c1938b3b041e24bc5d585a70c92030c49985932a3247f425487490aaa2ea430b936921f21dd4410888d11ae13442f988f70aa208ac8898523227d15564978bab0b2654642548fb314962bcc324855523fa1874b0380c30b4e16c4b1f87a10f361ef472f8fb3154a46148208307061e43922c9caf3064e2cec107892f17563ecc5258183244a205c445892703e624cc2c9874918321dd4b188617175124ce3b3868d1761164e0cf801f034a3ecc5258af3125e2eac06183271676169c1078183244a20647b7888f0c921874a83937f09522ec42a885930a4643848b2492f803e249c1938b3b0c3a17142d68fb1285a24bc3e28ba91762185c9c089332c6659dc0cf802b11d61c6c38f8a351ca23b646624933803e1d243cd891d1c3610f2497c811096607ccb1849279f66292c579861d2cf62eaca948111064e2cec10787c5154a2ec42c9922503065a744c745939756292c2e2801f10262064a7d9255087a360c0e4879717ce1e3c15889cb0f7a0c1a193cfb3003e187412481c52a5259ecaaf93972b7e3f4485c819f021600acaec84e30c7e164c1938aa50636462a491caf301c6292c08887c5176214e48928595175a16fc38b923d1246060c8fc8b3b276a36f460e86d501de285c21e49238a4a2bcc06186490a72165430e951909522cfc2a88d071112476c59d4921808e3d6248ac6250199183e307819b00fe398a475cf6f23ed21de4918a371b4521ce1da83b7067921be37a87a690070a043b046f58f1e1bd2400cd7305ca0b2c6c847ff97ca03d45aa47fd9fc20b8c73347fb99861f0a11ec1c5047a0c6495d47bb93ee1eea3f7c63b03fd1cde1718e068de74f8c1868cea8cf334fc1688d8a8b673ffc1488db88b3f0c3418789d88a8317442be451d80fa05ba24ace5705d20b94708447985c6311a1e3c04d219d0ea633c83f486fb159ca2b435f8e0e386215dd06f0926482a13dcfa905ba0b8c64c41d98de61b9c01441b1864e00a20cdca09033606c42158a0e8363282405e8a11033610cc5b88a0c8337076c8868a10832b01840154121842a1e1c96c9570813b027449780bd1229027648a87cb03b610cc21589211b32249a01fc71b0d21005e2e280170496002c04e803f029e5ccc547403f813a0bdc0268263007e0b4c065830b01560c3c812403f813a3fec01f8d26813b00fc00b85c50016458c31b85710afa027409081950333195c64641958b8a18dc2b88d1d0af9048600586d6813b06c461c8c3f0a8230ea01fc2f91c920be4356809d0b8a002c8b18637007e04840ca8c35248e53fc4a041219316098c31b85cb0c020664026812103360764111cf6f0b19076600b85c529da126c00587fb017a167a0cdcc6f03b205ba0ccc2f90d5a171400591630c6e25040cc815f0ada287492388eb1879066635685f9239a491c614403f813a262c56580170b8a2a1a00bc0171fe600fa090c2f90d5a002c31b86010ace055c4de90052e6900fe00b803f05f2171400591630c6e06642b6819b024251ac065419b8f4217e432c419987a6066400b82f902be25020ccc09d002e0be40cc87cb092a0c346484199802e0be471380170bf218144b1898b0c7608f401f809d159630a462e8c01190608940ec9158832b1ab4ad1412185a230e40908c26807f005c72482f8802f00fc31c9485007e0b6404e82630c761814a8286b1002d04862e88c44807f00fc04e81210c0618140ca80cb06160f5a0caccf3013a340461f85c50016458c68d86370ae218ec31c8601054a0654200841d03b63e8c23a8d331a1a323c32b8319036216346908bc90b3a2f4201fc1210c720664111803e82e345d421b403f8616032c0ca86390c76107431b85c50016458c2b8809d033605c401f8c3882e3076c2e2800b22c609ec1568c6d19da33ec01b8170855b1b8434b803b0a9643d44cf427b8b8a002c8b180bd044a31b463384011f45066e0cd9504844757543d44171880205c201fc1db0b8a30d46138c33007e10047d180bd02e1066e35885c50b920de43b04199813a180c30283d6824304840cc80cb1ff6349c16982f683330bdc0268263061602ac45c830f0cea3ff4812409d813a3fcc31c90c6824318ec31c94be813b027409085c90b8a4712090c09d2a0a364c17c409d8b8a002c8b1863b0c720e8c1cb83a52a0a0be409080cb083a027463b80bd0b8a0b442158c39184e17441258bc482431ab417c8d3b002218ec31c900d061a106204ec63b0b8a) (q (ReplayFast.packedGroup 6 0x19d40ed94f50ff5299e3e58cbf14ea28d43d389e11c3126de3d980e291eb23d44db4a65a06a0ba41698e2c94b73bb41128e5e82df3e540b74a5783de4852523cad9217128de6a391ba946710348dd4a239a4e34ac66f4a218eaa1d643484a1798fa351a508c2dd1a89283e16f82e91a7928361699010941340441688e3e898b131462049d78762007a4e6cdb7048126f60268e8a935f19d482b42c5858a0b741688f26890b12147a282dd1c011216174848492ff4d2c8f69162858b37cc1628df492c7378471d4413a33e104c8db47dd8f3a190a37ec6410c7610442f1424b852240220c9c19300ed034e18587dc818f1f2c0638f331442076c1a48b0921ba2c0422e8b050b5a4bc406940c79e66076c70c8b03018e5e4c37e87cb1ce1034e7998a2112d6092c3e5942b12c658fc3a48b010f565f142d48e1913c2034c2d686bb2155258e53e8a210f9658fc580917d0b5201ec6e48b0292af0ca48694951a42a09ba499c933042637b2499ce9f15a924be0d28b9c925b0f7c1f18a7e8aff1c8c2bf864288a71e1c229492b80761a5c2a59152924f1f2c1fa48f585ba0b7c738459b8b363b741c88fba8b370e041bf8ec08973166c25c48d9975a168452548a7999e382244bc7230fc12226aea830684571ecc115487d805602d488c480d8d521e842f089f72f451ebe3ac875505021a423b4c8ed07b51d3e061864916ce547425588a68d9f203415146b7a0561c34990467184d20054013943e8ba746fc68145b3a1ba2a642d692f126c50dee7e3837b1f79164e1a48347013915e61a6834f013914a686d83048a4f098c1338028898758f432144318b663f3a212cb0d0b322c3a1adcac10b322afa193c30904da1094bc9422397960b7c16b8fdc839f48ac71f40e58b422b6a04ec09d06b6126a04ec76914d61d9c51180e5013a10c452540e594d61d9c2e68a2311120dac07241c19ede561c015409d87de0c9c1ad849b0c26027453384db0b62073c5198a4714d624b40e08749123a295c22f887c83831ea48e7863d293a088a04ec1cf146629ac511820f06b6126c32386130b82291c1f7864d125a24ac04e857914ca16dc1938afb14ae048495f94fb0a46149c29481c1114215ac25484b50ba617543a4874b0e9e1ea433886b714690c9e193875d0f421da424d881d2c7e43745118a3314ce29941078a470af10c9e31183270ed22994b13915f1446073c519820f148e53342bc8a670b62136c261933d230a145a2bcc5c10c8a29ac44b857914ae1e04a9e845f2aa2328a261c1c90c4616c426d90e526da4cf428b80b30a6e1b42193ca230ed2188c86e870d0e021e7449681c917f64aac005927b0856295a072c76907de288c0e78a33041e126c32387af0c261704535864d14c6039452b891d02424afca7d87490a4617cc43d88131f0229941938cad0f56195c98543278e0e1eac32b84c326ba15ac05d91631d5103963b48a2314d61d9c44483ef06ce03943ad8ee321b648cc93d40e594d61da40e48a230ece22241b38a012a7a1e3c3d7892d11b21334367859301ca195c19391028b271b3c2c948d987de068c76b83ab1ffa2452444c49b0c8e292c6a781930145164e3c78a630936184c5358767125a1a4444487750e92436c75c86fb14ca440c539435b8ed21ebc5358767144624b48af8a4b086610a452b878f215e236432b844d05022b943cb89cb0d220d6c86d87490b26298c30b8775111329ac496888b1132299c38d88ea8b2718942c987bd11112366511876922be292c219842914ae1e3c857892d0502355a3b4c1cf03360964519892f093618742e28a6b0ece288caad8a570f1e117c47a821d0ed25b1c3ae90db217e267480d88d92d3e3924a788d868ed3073c5198a230336292c6fd8769281923d622f88871b8e10cc52547af91ea288c53586252cf216543d78a650c921d9c0e78a33041e24b44938a4b291a0fbcb488071030606740d192031cc654a40438a67005617b452b80a306ce1d240ba83ad1c92436a493c431144523d653586252cf216543d78a23125a126cb138a4b086610a452b878f215e1ef43cb844d0502272c1ad90db1113563c18347af8c4a59ec8f68a6708d2298a0e7c1cf14461ebc52b90eb125a09820e7c7af14ae4a740e747af94464eb484741d78866170a0e7c1d71446066c53587af2b0228cc87581cf093624cc44441d79446066c5358957128e044424d818d0ece43ac4938eb711ea50ec47892eb12a235c40eb8f6692af29ac0cd82590ece186c51190eb125a249c0e781b7093623d41b588f1120e4b84220895110a20fac9d487490856272c3d549518336186c9e347af84b225440cd865714d6288c87587870ece073c24d88f5120e4b8470287ae92a3066c5338a6b144643ac36a890711ea073c24d492f94462eec53549278336249c53595811466073c497849a926723d448341cf8eba073a497c92714d61d9c5bb819a924f066c3e2878926fe47bc3a489af0935073e51181cf149643ac21985c31ce5073e5118927125e17140e78e7304361e3c3748f350b85073eb1981a1125a541c02987ad07ee073a497d1ad14ca192449696332a0e014c86d87a914ae18f410990eb0bda06844a88a66924f288c49390db14ae43ac86d892d2c66541c02987ad1245249e49696332a0e014c2e287ad2732157438695110866) (ReplayFast.packedGroup 6 0x1c3418380e1004e067c2538a9d0f1e3ebc10486570ad62e442978ceb29b60e843d781b284131c3418380e1004e067c2538a9d005247b4144941b074e0e8467582091dc20994af794670e1a0c1c07080df0129082631d84a70eb647b431281c72bd608245268c4885131c3418380e1004e067c2538a9d0c4a47b425f85c50f1e457c00f80892bd60fdc8af801f0b9a1c3429c87af0db63e0c78386990dfe2324465916b228222cc2588f2c833f009c386830701c2067c049856505122a74a8381ac85131c341838027033e024c2b291ed0dae038406c80df0c4a0a240f4809503ee007403383d5110233141d686b50ba61e345b783cb13e10f56144870d060e03840cf81f703d251fc013809301b25c643ea879b165e180c7464289833e51fc312870d060e009c049855b01b25c64070828907aa0e9c3cd8c9d03650f563868307004e0364b8c819f0126156c312947f0512159407083ef11010a2610489b1038e190c770879b21bd067e386830703b6009c06f825903ce07d40f98625033e09a43ea8ee10f56331432b8639050a4fcc8e484b5255628d20cfc0270e1a0c1c06c971901be076c12c819f283607cc0fa80e11dc60eb43ab82890dae0dee386830701c2036401485e928ce1e6c1328317294e5b8c34842898c4a16dc86e8dc50f36157c32186030c02453413786c12bce273a0cfc62503e607d40f381db0e1a036406f85c522be26dc00f830514063b845238a2105124854a334093a24a59e402540278e1a0c1c06f80291416009c2d68a990dfa05dc0bc81db2db620ec0498bb7022a540a049c6d700361f6c0bd8259033a1f343d98a4b15ea109c6df402782f2009c2e58ad903b61c34505817b19d605dc00d8029060e038406c80df01261f6c5768259033a067c0fa837b0626273c3b18b3f228a3b14a33437b8b960f544288763220a2cfc8a28ec50bd2195c1be837b053a0dfc8394b3f887a2bcc3d98a4b15962cec9998bb095db092423592ad062a0c741e8912b07b6181c3b6877307ea1a4469c8ccb11822bb4307837c8cd700046d887251b5d024e049870d060e172c0bc8b2f0aca037c38681db23da05dc013866d0dae19ac3cd947f0c1e35c2335c7ab0d6a194451a866b2899024e386830701be47b40ed801b01c214e48929679012606bc1bc860f1abe35b46ad82cf859e1f6259ec1cb06324fba54eca9d03591bf62d6852d2cfa59ec18e840688271bf42094b118c425e02583ca0b013a02f45158447088a3994739821b0f1e435a57ecde505e12be6351917e94730544a3d830890872d749b2910490832aaca44483fa7a61e947208a0a907b51a475347958f2a1f143d28a0b0d5233323d1c24929c202f451583e724be39cc2228787084257143d9861322be126a0e7c1cf0e9b0b5c16e8e128e77124c80d4715815602a424991b68d9704f40a791b289ab3a946ef8f3a893f3f8416590368543127c1aa833f09aa076c1aa8c8b0542399226ac0bd0392076c1ee8fcb145616a403e8b8516120ac41e083570c76189430684d11cb2220c889884111ee4f6c151449f83b60d5419f83dd013a127c03e8b5b0b522c4c90480770c421dfc3fa88d71086119c3658b8b17da03bc3d19350893f0d540ed809d054301f42d4833f07ba1d9c30b91e51472488c47788f70dba1c5441f911305420a8c72c8699093e135441e87830e9a0dfc39d4af5976a2ea46458b3c90ef1b5c43b8af5173e2ed45d4844520512bd636b8fa1072259e40fa8ecc90ef1b5c81990290b5221da567d26f086221dc1fd85a92d562efa3fdc1db00e20d143fd8ff3127e40842f447fb83b60f4c3fd4acb817a4e2a547c941005129ce133858b23ee138c25249cd8c42148404440f781ee2732535c46b1929261e29789868497373c1258fe694cf36bc6d4854b1a7d049e27492d0805f02840178126928f333ca87488183565eb40d941958086029c0ca4667a16642c4393906c8ba719fc33b8a351989125e2da85b11cc5112e2fe9374884f04642d4961711b10df66e580010e4a37321afc78f1db10956a888258818f031c12a87cb08ae5da44a3835f1c3216b41be833f084e2be457e845d15e9109e12a835f09061f2c088942b035e43421afc7cb0ba61eaa063c1db0866109c3e58457018e46f412a87cb0896125c088835f0ec247ac3a086672255174e12a87cb02220d7c00f87610cfe45da241c7cb1c32159c32f437da2c209560ed837d208a1f2c2e994570912120c0ed87cb003e0df453382550ba6411449f8e2906220c2c9074255803e0df4533867d0f96174c0ed90450c3a0954799888129ea0c1c24482bf06165cbc4da4a1f82fe190a2e9c37d04aa3ccc0ed8c750ba65e4a440c26d0a420c221bec35f03b609e41be87cb03b61eac70c90dd11021b5c6a048818f960df43d58e1921ba076c8de919f0dae50e21bec37d0912120c3e58255049e0d7c79981db14d65e4c86e888114e61e7c4ca8561198e1d849e08b630e82287c20a4a7394d61f2c0ed87fb8f4e53d43c687fa94d71f2c0ed8a6b21ba386448b4a6b86fa12243e582551e66076c9e0809901ce287e185946686fb287c70c87cb21ba0df40ed93c1068a41b250fc7cb143e00a21bec7cb0f561f2c0ed8e1906fa386486e81db166638640ed91bd233e078c806435f8f960d7c358944086bf0d7c3e581db122e)))) (q (q (ReplayFast.packedGroup 6 0x9c07092c705420dec37e91ed192a549418a86d705120c744a6900686f7076c06f80bb0e1a195c1bd82652bce0a24218809d12e627bc4a789c107fa1f221bdc1d101c242345778ee117220a14a9986d8854308ac09f81db055207441cd83dd0eba1c3418380df00521d2407a819f004e0cfc07080d90a7201c49dc80911ec202641ed801d27020cf44ec85b70ec650d45c884a906f602f4014833f060e02ec3bb88f705421fdc58381370b422c144e48b2486f702745dc83a7162613b458742a9827e0fbc115413f848a08ac3ad870d060e037c3cd80f5033e009c06c9181075604fc2fe860b0c060f3c1548471040e301c9108ad9290645fc361833c85530dec013822b075604fc3b1860b2302076c122875d06f21c3418380df0f361d2407a80e10cae0964428836917f609bc57786db172212a415483e717720e841d3c64727190e861f38b148553408c83e83fb086e45d4154413f84561c3418380e11a5a009c11583ab048a1c3418380f506f646043cd80e101be076c12c808907b20da409f437b804e08ac1d587570eb61c3418380df005247b436b8c4921b20da41bd422b848a08ac00f870d060e1e6c07a819f004e038406c853911da0e84428826f05433f3c814909505423ba21d0c1db07ba0fd421c826f074e0e844db843d15e611bc03b845317610e9e16c913902fe0edc597843103f659e21d0c3a11d7e0e047dc43a187223b6a115c19f03b60914386802901ea0c1c06f801f0f36009c07080d911da0e9c1d09435063a0f2c2078427010210e41158723003614bc5b28684887319cc33f88028103076c386830701be067c207802901ea1bf42d696db01022b3c43b422b83b6037c207862501c21c8c34288110bbe26dc04a85650455109e42883d917020f44af0860702fe442c882440f87ea096462443cba1965bb4b6643a18e1a0c1c0148027033e03d4122879b03b6037c1d380d9003e038447680bb2dc60cf41d08c95021e092494583f510a20f2a1d0c01f081e09643d783a115325b6c9b0440f8dfa47b4a4186d728ce10e41fa43a781b2007c07088ed03b6037c05d870d062a0c5c14382852e9a5b8c51089e507430d5c1d080bd0b5e10845694357887a2cfc23785f52c222cea122c70d0f560c1c2d985390e1a009c07a87ab09ca0c1c07080df0052076c68190dd26c6103c1d381d1048a4c6c18e83570c1e35646e982a11afd0e9e0ed82591e1e0e9c1c88eb6881f437438687a70c721894a3f840f271e07ec36b8f0c881f009c40e86250e1a43741838a930f4e18e427280f501b2037c01481c9040e520c52695e50ee6441419e40f5804e1c3401483070a7203d43d387ab0c72340c86e93630636109c31281c922460d5c77a840f09620a8485844278e1a03d418387ab21ba009c681936301be14e4014831b06ae103c25884271dea2d0476482912ea912c67ec8feb17d623248b5915706323a0a213c3910542428c8c6882922d6455c18c8e9a881f3fb485b82a11ded0d5e1ab903e874f3ddc79b8f8d231a44cc5f543579f4e3b3c818903d20b21a5c36e840e81eb11ac386802901ea16b418c831b2bf903d60ed870d004e067c1ab844100520cfc18380df017603d4499846d013a5b1c1d38b5716b61684416871725490e9e3e383a717da2f0c3098b43123a2b043a4927881eb00a40ed833f060e02ec05e80f515a627243e28fca81eb02f4220833f03b62e1407a43a78b4245a207ace73160a168407a8c512c510d5e220819f004e1c34014833f060e037c05d81db003e11ac1ab831904b2282c18d974d035a409c3cd96e30f5e0e8405e83df08f610844328e7319622b4a1d0c933013a0e843e38a8d124a2bfca438b1287432d1c2148ad486af037c220833f0176076c37e81ad23da1b5c18995751891067e0cf8357004e076c4d4911486af067c01389a68543291482c419f8f1e1c3418380e1003e067c00d8371225906b657987b314962cec5d688d9041e45a20cfc4a70e92009c386830701be076c0cf81ad054209641ab8c2115e638e43d98a4b167614ac5d7435783b60fd2150c1ad094e1c34183801f1dc23ebc01380e101b20a849b086250f1e58bc0e3863b1722195c1028203078223ca150c1c7182e189c8d28357078257c20d6c70d060e007c77081d3094e009c40885c5033e3ebc06f802903b606b45cc86210d1a159489189b72cf24e0414283a105423b0c1c48ee4874300a4150838b07223f1a150c1fb045749bc0ed82a11cc6168458b41ad81be076c12c81ad07ea30820d6c2590f6608ac59d419f8f1e2e92013c70d060e0384013819f035a007c0d991bf2e0e0e84253821b15b21eba1d0c1ad003e1c3418380e1004e06cc8df88db033d06b60cf80270e1a0c1c07080d900520e846678ee1084e0e9c8e785d3047a12c40d644279dc203640708ccf084e2a740d685d309631d7c89d89fc884f3b841248de323da019436b8c4887ab1cbc03b43a18e1a067c013830701c2037c014801d0742437c54e82491bc647b404a43a1a1de076c38683dd074e473c14483a1009608f6124823c8743457c4d2861d0966253c2ee89dc85131c34505833f017a26244b5420990c210da0cfc0270e1a0c1c070819f094e2a7431282090aca461c41d9679074e0e840f381f319d618ec8b8828904ca0f2e1379466851303641378a2c8413) (q (ReplayFast.packedGroup 6 0x418c14a900083b70c8c3f040e99e661f2c12782a1091203a40ed824501565e4c3fd905b21ba1b5c1a28d9a848b0a84127848904890a861e981db118a3c3c241873681d30f4c12781db01d22cca127c2a1049e0f4c62b42a19c32093e1e990dd2e3e026436b85e8848b0f4c4b342358a2a47620e9c7e126da1b5a0cfcff305cd05e65078d9c827b04f4174912e827b419416e8e6081ef26bc66140f581560b02025ca350aaa1d5c3d24027804a012c3e5891b004d012e012802700961f2ca24404b804a020451d8081004a009c07a85612856139c7e687cb049e3ed463a8b6305b6012c3cf83ed076503d60e9802481d3122448d4093a0660b2c7ed4025804a03d406b80dd033e15a42b0856701d21e743d087070102009ca3c95070126054c12684931f3605e4110804b2d51024e338865b05b605e404989190762450c11083b501ed03d601380e7033e546c0cf9191048a03a4012819f0102009c34186d7027a03d40138081033e009407482450d061b5c09e82a90f4246b42dc86bd0d7e465c3ce91ed028e08d4150833d0c7e15b488481c9287a0efc48c42a1804e02040cf802501d2091436b813d055216e43ce82350c7e15b4884976111d908d6154827703dd04f62dc91970e0e037406b814f027a08d48128f9a848b067c074879d004a0204013918b09260aec38a91b70dae08d63d080dd2bce1e740bc88ad0ad2469404281ef8c4614620bcc17918f20ec2074c0271666009401393d302a65122012c025004e25045994025833e009c0128027048a009c0cf879d01d21e840408c7503de0a848db894119a208d4119921b066507be80d8093049238c2074c19f0e0e009c1ab80e905423e6a074c19f06ae07bc074879d0f420204013863b20360ec45b1840b155652244a0833883df009c0f7824486bf195c6a841ef81d2009c42081ef0543250424941ef804e02040cf85610f3a31d43e287010e461b1c3d08643217a406c1d882210816250419940e983de067c3ce87a10e0e1c0404080270e3e0d5c63a80e922160c7408684930e764884150869119820882074c79d18ea1f143d087010bf6182430386010afe42f480d83b104420dbc0744357804e09164a0918a83df067c3ce87070102009cba685ab2cfa2f6c32a86090c0213842c395eb021a039c63a901b04423304074419f80520c1c0cf8153151e009a063c0c7205e0b2c7eb40c785ca0b4c7ce408183de020412280c7004e51e4219892d06ae3f243d08d8c86af0204a3c8241818e0fd2115c1770f250206040822b289e1e943d38245018e009c91494490ace15847da901b0cbe31d43128ec704aa44e2115c027010209143c7878b0f8651243cf8a3d18ea0dda040c245018e0204013822b0f421e7412083570b2633e467f43578e76462a115c027045600a2012c65700490aee8c5856700510aa606582d1185509160f780c70102009c122846f17623b643c782a905760c1c3d083570c7e14b420d8bad06361c5c498435785761e3ca3c85bb0ada12a41618b3b08c25442161caf31c7206ec02c865508be1f3c5d789ff11fd0aee00f80dd027a054c06b894709450aa601380c7048a02045798ed908de51e471c81ef231600a424980bb0ac215a43d095112a0e2cec5d789ff1975091601381ef018e0204120918b0052124c2b385690f3a42f444d846f20b6027446c963110550906013822b818e25020f7c0c7004e07bc1af87a483df07bc0638ed9004d07be06380270f1e1e9ca27922928922ccc2b385610cbe54440a985ce83a7113c013419f96e6009a040c457033e02040e9918b004e00a43c4871524760aea0e9c01f0102462c01380290f121c5406e88ed033e1c1c24991b703a6118cb2a841506e6278435d945283a700a43c48c0716661e848d88c1e835b1f1432f419f804e29bc76c413f8f121f1441f88e081eb05646a840818f12009cb12871d2202007c04083070f4227844e88ed8810311b43b887892a82009c04080f50392447c00f81530d1a1fb4161877b0d961b5c4568c79134103d600f83f513fe0f6457b81d3039a22b2040c941004f09143e2802680d74fbc132806b0481009e07a819f004e1c3418380e101b2037c05d802903b604fc662878d0f160a840408c95035a07bc11583f50c4a0dec4c78a190e4508ae09f802703b61c3401483070176037c0cf808101c203d41508c95035a47b436b822b07de0262115d21b289907be386802901021bf20d6c33f07663af4237843d16762ec422486fd03590206013813f05421c34014824501ea067c18380df03b608ac15480811d7a11bc21e835716762ec49c096db08923b8436b866d171902060ed870d060e037c06c8027033e03d4122813f198a1e2c014822b055207bc1bd974d062a02021bdc3571dbe0ddc439801b022d07be386830701be076c014802701ea091409f822b04b207bc3128cc50f1a18e48e7831701021c8c7068cf681031c3418380df03b600a401380f5048a04fc11582a92db61b5c04042a9a4f20962150c26913ad08ae38691cf2c6610d432b822b051319c400f422b886a038406c80df03b62f344ec92c7063a4fec11583b31b1a27fc2378a4b1c7201e4335422b86d20fd209fc70d060e037c0ed82a9027e09648f686d70c1e02646b5413f845604fc0ed82a907360f74122875d0e1a0c1c01480f5033e) (ReplayFast.packedGroup 6 0xca418e918a920b194c05e8ada91ff069c066426984d2099cb5a8c1b12d5236e20085ae91b32a0c05e860a805f252401748cba0fe0a3c80048c9964a02f433648c58052053c18340a3a71a028c255860b031a161a161c2492cf103a607482c28f4703a43d143a181d20e8245dc0e9159509560748254913703a44db449781d2125a440c0e9126521de074892c8af303a42bc486581d223621d4c0e907511096074842486b703a41ad485b81d238e23ffc0e90ffd0276074809c81c703a4071484181d22bca41fc0e92229048e0748122907703a48a1482b81d2456240fc0e91db120460748964887b03a421e480781d2403a401c0e912990fc607483f08ff703a47e547ed81d224120c7c0e9031d1f6e0748e168fab03a46fc47cd81d227fa3e5c0e91ce51f1e0748e648f8703a448f47bf81d224a23c9c0e928651dee07493508b9f03a42e7477181d25e7a3afc0e92dd11d1607489ea8e7f03a44f3473b81d227a239bc0e912e51cbe07489988dfb03a44a0425981d2096236dc0e9129d1b660748be88d9703a45f246b581d22eaa354c0e916a91a3607489e28cff03a4587467181d22eb2336c0e917d919ae0748ac08ca703a45ab463381d22fba307c0e91585182e0748abe8c0703a456245fd81d22bfa2f0c0e91385177607489be8b6703a45e045af81d22ac22c9c0e91381161e0748b0c8aff03a453f455581d22c4a29ec0e912e914ae074897089db03a455344e781d227ca272c0e915a913860748b58897f03a45a344b181d22d6a251c0e9167512260748a90890703a45d8447f81d22f1a23cc26504c622da237c45304ed118e67a919c88c3245c13b84791955115e01480ab0de9114e2e2800b22c5113e10183b927a1113604780c0888b1cfc3a283ae887f03a44a082ea886b0a5c14f8ff0885b146c060422f81d22c1405e8bc2842b0854117442ba3da0302207d3d508fe207c275840e884f34e43d5440fa1f6466a1f6d37f14161f1435485e087b3195c6e843d3a3f212e40c94367a3b62cda02cc0e900b10d8e6dc83fb1b1d0d1e21087b2868310b43d942bd95463a9a060c2bd018202f494e8b1a86074dfc3e28a0b17262ada15ec0c1017a0af45808787088a0c0c1a38b18860703a43d680c1017a0c0c1a0863315ae160453682bd1602545c4859255224a1654b5b430381820c0c15e80bd16022c643c38445068f184c3df430381d20af406080bd0606457c5808e6315162a02181c0c12d560af607480c1017a0c0c54082bd068e2b5a181c341236a0c0a1a0c34106050d1e06088a32aae0d1c1ec430381d20c0c0604341818202f41a082bd16010d061a080c1017a2a0407480c1017a5dfcac0835115ae0934512434181d20304124830399162b5a15ec0c10f5a0af49d6846e857b1a04060418b8f8a2a4a062ca7525e218748c487ab0ac62ba2060c0e916160c0c531929d17c61d9c0628ad7041e062c0608ba9086610a45df82b108be072476a888706e618fc15e8be12602295454683dd17ba02ec4fc8bbc857b03a458580c1175210cc2148bbf08be221c31f8ed506e61e3c15880c515ae062c1818a6313ba0a0485789cb0d221be438d83d309722f740ebcaa5010103060748b0b0606298c0628ad7031627748af8be103ae2efc074953d22be26741b38f9308be0fbc0e48bf9018225041a082bd10a25544bc983431a7230540d18de683af03a40628ad70316457c5f086131616191c2e083790606298c107929d17c61d9c32689df13b61124a7d88bb257a55c43c38121102603c407981bf120e244421587d710b6212c42b891d06c64efa062c0e913ba075c13080c483af03a45858ba903ae0fb2062c0e9018a4eb45df40c581d24a745f18787081e4c441e98115018a5492207c0e9253a103c5f1430381d22c2c21a8b53049a43b42c0842722ba2efc1e98be3042610fc181925b0222113221fc0e9161610d45a990ed177e084c126915d17c616041e9842713ba51e421f844d97ba0a9c2f6443584a2062a213c0e917522c2c87683ed88522efa062c0e916162af40c58b532f0e298c0e8830313ba0fb4329840f0daa0f4c08a942d255a2f7431d8be706d6516c4e5900f0189103e074876714f22af21f6c0e90f0e1934235821325e2103c5f08907107243ec29e976b0856466c5ee80bb09521ada181c0e903162d4c55e8b0b07da195c1818be10b82191c3e28be30c9a4eb45df82130f0e11ac2078907107221e429e976b0856148c5ee80bb0e1a15ba207c7870daa4bbcbb883d2860703a40c58b53081e0c0c5df440f81d227741fb87c508171d74b6381a912450fb6074818b16a65df43e280e9157a062c5a980e917c6298c30d9525022a0f4c1f585792ead062e07483ed177e2af40dd8b0b13ba1e545f1876703162ddc5f0418b81d21e3c5858abd13ba1e545f1876703161ea42e2861d231258cc029939923e64a04a0688ed17f1062e07481bb0e920fd45f0875d1752062cb3543f587d648421f6c0e9157a560494e8be283bf111c0ef43d9933a1eca1e9c0e9162d0f2e0e4878f089a266a1dfc7c50cb1031607481190a72250406290f6874f010c023830886f7086c2f1435781d2168458743458612330c01443398566462a16dc32300510aee27088068553070c0ce8206854316fca2b424f9cde0b74836402581d2098c1338024848b))) (q (ReplayFast.packedGroup 6 0x15de6268ca9193e15dc3af493385c6289a432ccc92a7e3052231c30b0622118c3e5c14f02b24772219c35708662192230c79f0f421182311c30f0622438a104c2090df910362d085a7081a02f43654209a222054c0ac82090c463a8c2ca851b0d5653c40734623943a44440ac85950f825eac28d4209a222054c0ac893304121256bd58902841344448fd815302b216543e2814704125c4431187cb092a37143d44495860e1e3c186894109291f2e2ca911102a6051c0ac8209060e47ec3e29711222e0cfc254830d061612544da83dd124e1f2c3c789418f8616643afc75f12091f2e3d496b10e921ddc47890fb1282597c3e549418ef62364408857d1146175c21249338b2a146cbd58d108413188c104929f0622415417087c1060d121e243897685d30ba4275817982f2283c50842e992660b74174906092770ba47c1448182a61202448c22328d22242499ce3d05be3972498ca0d2a1522464b7950a8c97083c32785c1254e2d422fbc64b112217da2d8c5b1018124b6129809c90df3b845ae47bd856a1d5a345c76d008e006c0108375139e411c5a795d70d16190496946278c4e03023abc75728a61c0c01447578cfa4644014448b8c3a1ef2206c5a70b422c721a2c02900960ad2193ce911822376c6bd42e18d7e1aec2c842bd817a29da136cf7b1efa1c9c7a0404b861200a40258d75015624b482d41db8052076c45b404b80520c2405586f52d62012c060826d125213ac111886f0cae3a9a136d3630f51012e0258029061202ac37a8071194e0af402780eb096a157c838840d25da08742938029061202ac8d286f50f521d5c1369111222e4f6409d8a9d1c560eac19d86c105c10af60388327057a0d143118dc4868b01c4025832700520c2405585d92d510af615e8308864f16dc110c029061202ac37a87a91252188c498404b80520c2405590ff068a329c4998a3700960884245916d0fc1012e1a289330052351c184804b2f2600a418480ab10de0c9c888404b868a24cc33e86750052351c293804b064e47b2499cdbb12f50c9e32b824d064d24c61118d7509d63714060492d829a3a9a494cfab05be3eac16b8fd6924b0564bcb492392260b943928fe49227372c275909e8f2330ec1718790921b462c184879d0bc5240e36b87c10b7a188c8e547c38f86204244ec55f127521260af8dee86bf0d7ca224825a04a2d223e9ca350f511f460b587d10f82462a3e8c6bf07151f2e03b859916451f1e35085b92e7d1e8e37a87a88e9b0e9474c469382ce352c04e45ff853e374221fc325231505860b0843e81a7034c190843f928a027212fc25f07650e361ee83b30f990e2e32a895a846b1af435f81fd0469067e0cf8cd086cb0164408425f87760ec210cc2df1d61072e0e58218841313a4b018147123d06261c9836482db44944bf4035806a1bf4bd5805102ae053c0a9851b0182050c0b684eb1ee905b601a86fd00a2055c0a98f78828700d437e8051029e054c6b54051806a1bf40288d4302b237fa028c0511c5e00d437e816d1cd20c447358725028505b60288e2f0616388401a97ab1cb6364c7248deb28d614e414b8e4f074a0e5c736961d1c95014601a97ab054a38544c58d4300a2397c28d869280a300d402886fc806b0d5401a41439cbe01460af8dfe806b0bac17b8e2f0286377405282f91cd210fc8c98e5b0d2e1274370825f013a0e2c710820900be1f4c4239141071a350c0b6803500a21f446f5818900fa12ba1c6c2f707163884104843f14e239b41c683951c9e1dc46f5414385ee10fc8c98143063a39ac1758e2f05f239a41c58e210e9a1ae442391830bfe350c02e82828287052c0a18e5f0a36350c349d201018110fe17b843f1c420d541c5443f86f2082617b82f91cd20bac717874d1092082417582f71c5e0be4734874d108e460c1fd8e5506320c6c6ee8e6b00be1ae4141438b8dfa0bdc21f82f906261e8c3498e4b071639b41c687c6871757546f5838b0f8f0edc72747a39cd238bc72a83fb06ba1e8c20a843d07060e0473695d51bd51e8e200837902e2532ca4a8e6b065e3772349c6fd05ee10fc71783131caa0fec21b885d22d6532c18b8e6a82db1bf417b91931cb600d424e827d0cee10fc717825f05f239a4370809d0d260fdc1fd84011caa392c18c831306ee3774710816d014a2812349d1931cb600d4ac78e6d04fa1a4c7178ee7108e21248a08861086e0e541c18deb1c9601f425785cd155117fe4248861108e450437e82f7087e38bc02380611ec2025427485ff0f4629c48c98e6d1cb628fc21b8deb071a07dc72747a3909221841bc84368bff0fec2ff474d8dc222cc3e983fb1bba17fe18c8e5488bb444402c80c10f46009c2dd91cd03c617ec2ff900d23724acc3fd89050b3a1d3422e47a3a222030402c8a1d2ca2456ca28833f2f0e204456e87fb0b4612ac44e909b0b6a2412340c2b11111136e2e290e68937032c1fd8d0888471e0490e430385f215ca0cdc4db018102760cd929d0139066e34087cb017a0c0c51595170ece242444584230f8e1e8c524819a88470f9c34087cb08421ecc05e83031456545c48688250136066c8af849b0c26240a181c6810f9602f4489842308420c0c3d9491faa520302340c681017a247c5158c8b0f8d1a069d686810f65247e05e89130f29246e31180c0922f) (q (ReplayFast.packedGroup 6 0x1ea437a80110612039c3538d3a81cf001c02c848681a7016400383092f563a1a02cc051000e055402c80d3078e00a2069c05901a601440aa83c681a701440a68155000e076c028800700b2035c3d1815501a6157c36b804b2eb63b12069c051029a001c6ba8155044624a4275822101810166028814d02aa001c448805901561bd4a3480eb0bb21ea40258d75009e24a427580c120ea01440aa814d1d8a146a02cc007005237944bc4051800e0164173805900a2034c003883c81a70164028800701ae034c02580e901fa03d43d183a51b120804073821909a903d602c800705cd03a602c800701a6012c0288151078d034e028800701ba016406b80e901a61e8a074c059000e1142069c27f1d4d016602880d3027e035c02c900d0dea3fcc0a780f501ae03a44568a13010a019412080070dae25720a7c05101d2034c09f805901ae1bd48068561029e22b40318bf8829f172c10e8a331991051e7f98026827f0144069804301d63fd47f98007092642f43ce8b3281a7014402c813f28d21bb4003973f0d42034a09fc05101d2016405586f5201a001c2b380dd02d22e3c07ac5cb043a46da074c0251971039e41580bd0fb501660288ff300b1034e78382d71e8502de7ed82d720c501660038cd080a3001c24286fb00a2001c05b9111027e030402c87fb018a5a542dd897f2b2615b448285230b3a1c5ca9540c58d5a51acb9f8dbb098902de02886ad000e040c05acffd02c101460038d86809b034c45b40358ac65332003c6fd006a001c028804d09022992026c035000e055c0af9796806b001c01a802713161bf424a804d006a1bf42dc8007004e1c1c049c9211a75013636b804d000e00d40138ff3153d013600386fd02be054c36b8051028d00d601a80171d7628743568a35009a001c02886fd0126456c0f14093806a024c37e8055131616f40f7409398be00d2026c04d203d00d605a8a1d000e014401a979306bd00d68c880350b7a024a05ac00700a251244ca849e806b456c07480e6800f001c37e40198c0a3aca003c21f04120c2c02880c5000e054c53d400781ea01441858209043e031401a91910d7a1b5c26e86ed000e0c3c186831104ce058c3fe879d28f20e2c2ae84b7029e006405a8791016d053e3ce830f061a0c2c133900d204a21949768927139d03d60288209043e053c0ac9120818b031407a926e843f00d40af815d04121bb4185821f000e513210fc5b902be055c10486d723b9082601a946b0b7600d4bd58d931fe6262ca35830d061601442b68a17072e240c0b74035841200d454a946902ae0f1a01ac6fd04125eac01a805111fa387448140358412057c53d893b00690826028820911ca212437e42098dfa02ac160830b00a2054c0ab8a7b24dd078e01a814705a2057c79841479cbe0b4481940e9932a3fcc04940c7873e09fa062cfdb05c6397a05bc64314824302028c0e9018201442d4809c80a3014405b80c52ba603a406085a30b3a04049bf85810ef620443b382512b562362062c0c7016e014407480c1018a168c2ce86a10d5604040a3858102b20d920a3d21f09d63f54165902c818f02dc02880e901821ab4062d73f0dd640142ca85a30b3a04042c7858b028e548a05bc05101d2030405b80c722ca1b5c062814f1249031e0608307118a200427589a12f62031a062d1ff122613ac169902c816f0c44062830b00a203a405b86f50f521ac41868279189e0e7c1e840c580a203a406080c5029e02ac18886f50f525c6c36b8922816f03042ce85a30b2a004401080b714e6040652986ca818b03a436b8d1080a303a42ca80510dee031408087a30622078c68880c102a6053c06e89230d5e22720f1c59500a21bdc08087a301d208243588573130e2e447d288b9073e1bca080c0c50b2a014401383c71c29031607486d680a303a436b859502021e7402881530cbd0146080879f0f3a1e2432080e90b2a19649e980c50bf6051c0ac910b00a10406074859503c61e84080863f27a64bc40a9935d0ada01546a04209a2c61d747f1410183c600942ca82092442040429685cb002e22b4230856c8413078c3d08701004a16549e9821f25e205644068051a8f201420f1c209082203a42ca947926fe136c10f81e300a2117400b9220843f53b48db405181d203042ce88c90b2a078c22e916301fa15b4482821f1c92014464582d10cfe0894766421f861a3dc410f445d8e02009c317830b0de620eca334411829e05644c5813f2d2a1172104c70701d2165431f8209029e05642b68049224a1332104c701004a08242bb8027062218bc208830b28ce51e41208bfb14021dcc5a545778e0e568c31f859508975eac2b642098c7e18ec2ca90bd016a15b4bd5802681d3082437e85950aee009c0748311061617248d0878b0f96146c225900716f215a42ae85e31a824bb4b8a4577af5615dc4c589848aef1654bd581ef9206146a074c6fd041200942ca802706220c2c07489e10dee2fd43d1814f04de2de480340e98dfa137407481ef08c7056488841ef8b2a07ba074c59504121bf488891fb02a603a4091c79d224d03a637e8209004a5b6c013830b061a0c3c2ca8463096e12cca39911102a60fb4b88911723f612a433e83110aee219476283410f6e1f3412081231d7a03a22bbc595126e18bc6a385e3016a15dc171893317f9) (ReplayFast.packedGroup 6 0x32f4476400b8092001c229934b22ca187c005804b04c62e0c8ec404b800e002c17982fd05f245949a5804928f6098ca36808514a2265caaa83790e9a0e74503817501f6012c0288e4f2046412c839834d08025262028c3eb07ce0d6a025d03320fe41dc1f583e711b5002e8b2934b0d66098c024800700160144025808504fa2db45be404b8096002e8b2934b0c3e0124359845304c629443d48a3508c6002a028d165269601243598263000e0b24025808514a209f4aaa804d8566281a025d16500921acca3d934b08a651b40259047220e1d743e6404b8c3e098c3d4800f946a002e3b991d8800f003c003804b00160c2470e84868097012c055800b00a2416a025c00b001e001c0148e1d12f1003e00786ad1ffa002a007c00f000e514402595cd0015012e007800700163874150804b001e001c0058e1d23161bb4350973f039e014404e85a9018247b40268045011a09641c684651076383a026c00f000e002c70e827b00a208d48c8404b801e001c0058e1d04f62434a2b400f801601444e2814701ad002e00780512f26013402587a10f3a003c0058051000e009c38a8059018215a42b3809d20a6201c2d48f9920ce337482e8ed30826065c82140598096003c2b485670016009c012804d0f421e740288d7d0716285430084dd08261d1c75c404b801e002c028809d000e012c01480ab00b229741a0804f153202c42db8433044502c6005800f000e123c026804b00a200a40558a5d009e1e6c653901b2a324784864897a80b3035c007404d801e002c003804d08ae1e9a026c00b000e41ac00780512f26159c2b08fb50cbe173c33085f904a9003e003800b0612462c376800f2e7e1a8435580b700b2195c026400f800e002c00780590cae361a02cc00b000e515a007c00700160c24007855d016e014404e8707039e201c2d480f528ae03041c584dd0da1003e003800b06121c1c8c58051013a2f3c058906f0652073c376827b060254441a485cf01ea195407e400b80160164028809d000e0d2400782c90e1e1e7406380c501ce047c07a8a0901ba08e42d081290836258c11783fb1c49039e02c800b000e003c07440c5818e01640058007001e0b243ce80c52462014404e8349244216b406ec11f046603d2063c00f000e002c02c82c90f3a031402880c70b5a14b422540c781d20b2404e8349023e03d412c86551c9248c406380cd103d031e94089b3138e0f04103400f818a002c02c8051013a001c00780dd0f52039c08f856f0ae60c946a38c7d073e3f8a007c0c700b2014404e8349018a002c13180070d5a1c04007811f1bb202c419480f504b2195460180fd01d6458c831856d2bd614b44d940eb816203aa07ec09d0b520304075c5ab138e3614347400f8d5a16b432b81610162045c0078d3a818f03140058059000e031c3ce80eb0ab2195c0b080b1201a0c9411d40eb80b2031c3ce80c500a202741a4800b000e37641bd846f01d603d66b08a9b025237d2075c09d0692034c08f8dd9046e1954a2540c780b203140058051013a001c06e87a901ce121408f856f26ca15cc11c8d4700aa031c20c40dd818a002c02c8007224e1bd432b80b102c1031606e800b000e51ac062805901d3195c16240c581ba002c003946b24621ab4b9f86e90dd6401402c8051013a047c05797950466096432a8c03018a4d2c50a936d138d03760058051013a001c164817901ba0ca4074813d025204b472187251c8903a6005800700b2039e32b848481bb002c02c8051013a001c08f86571289002e028979300b2014404e800701ba039c2b389bd0016484c2d480c081cf037402c8051000e45bc073879b2029039e028809d06921ea407380c12f5616dc9f940e781ba001c028809d01ce15942d4893081cf1ea406e800700b24fcc32b920481bb014454a40938c6e114c2b5405980a2037454a80dd00a20274003805928d61e9c04986f480b343740608051013a001cbd58a59127e016206ec007194a3fcc0038ae681af0144bc94093816228c202cc3432809014600380d700a232948c597ab0126387402c86d722da1f1c3e8405181ae016400380e704f601442f1879d28ad01460288059000e024c35086d10d821aec22f833a80a3035c00380e700a2037412982410f9a383a06ec0b10dea014402c80ff0282024c35086ed2e7e1b4406e86bf0126016402886d7127e12dc1c540e780b2024c35086ed2e7e001c06b80511c3a34ecbd58b2d001e004400986d10d7e039c0a48325218a285c1cf8b3507161b5a073c1650b721b5a06ec6ed016212941928cc9057d035e028814d02760164049800701ce1a0c36086bb1fe63a8c01380d70ac20374412919e81cf01648c8809380b201440498155029a039c4a58569009e1aac4dc83f309ba32e451a901e81a7146c06980c081cf01640288093029a05540038ff3016f146c06080b701ce13ac6cd82d71af5039e7b4905e8127001ca28805901d2001c04985b901cd024e02c80e90d5a024a074c0e9000e093a074c0c12f56016400380510cae1ab47fe80e905ba034e83180d31b3503a672f92011a85039ea3584c481a713ac82f4059800e016424380e7000e016406988f50612014470e85bd0caa5eac6e240d3800e016407380d300a2121c00380c10612459470e82e9027a48dc003879b11e9039e00380590592))))) (q (q (q (ReplayFast.packedGroup 6 0x52c04e415782ae02720acc159013905160a2809c82b7056c04e415d82ba02720a8c1510139041e083809c8207040c04e424d849a027209cc139013903fe07f809c820b041404e40d581aa027206dc0db013905360a6809c81f303e404e42c795ca0f2a090c64f024100be163802e893f099c4ab416f82de519a24cc5a50e9d107e003841e892b009457d4493804a2fea162c0071041067e0cf82c4891f0f243e9448b87de2a92243c68915b10a2e003828a86b35ad41ac4485800e355a240c0071a2511fe0038ab688fb001c805446f879255e207bc0f705e10b5616a973c88d3001c2e9446587764d22231c0070d6d1186003866e88bb001c7e14457879215ba228c0071da9112e00388868867001c4e5441d8e3e43c220bc6a72bad104e00384a68823001c2e143f5800e3eba1f9c00719890fc600390ae87a3001c38143c9800e1c321e3c0070e1102562748094878313a4263438d89d213321c5c4e90991030628f80c0870f145c060437b8a3203021b2c4bb01810d7e28280c086b7141c0604349896603021a1c4b701810d062dc80c086731424060408b8116030217fc4ff01810ba627d80c085cf13e406042e389ee030216bc4b501810b4e25e80c085a3140406042c18a2a030215fc50d01810af628980c08543140c0604085810a0302043c0870181023604680c084ff187c060427b89be030213cc4dd0181097e00f869084ab0af424442538b6602f458142518b5e02f453e424f9cf212fa123c66b017a2a1211ecaf10c0508ee7e2847e8473177405e8968846b1cfc05e897c84671b6c05e893c84471a1c2c9422188fa139a10fc5e1017a25b210cc8ab0c6908261f8855483df114c40241e98eda326a0f1c527099d076e2ce8468839f001c4fc41b3800e2b7a0cbcb930317001c55b958482f30ac420e41758c7a18fc8264165800e38ca0a7c0c12e2202720a3d19b0952084cbb580bb1f85050687d919b095220e432686470b82084c3c3976b10f202ec849413f8c0257ca09ec0bd090610a423f412f800e1bfa094c0bd0ff60fd4301411f818216f404e40fd8ece134c30b8899265649cc96b40fb800e062a075d75122f903a63a480dd800e1c349b740d78b6e0302062c007133902667cb809c80d3001c411402180424d2c3a6919280a302f458492f715a5012e02d885b0f6610f424195810fa90086528919326960154aaa80991322023c8b2861f08a6002c003804b0f520bf40628263289601a40108a068097035c8b280991322023c02586b304c6002c31e878b146a1e745a686c126da05b4028908101ba039e3958725209d03769628ff9052a4142028c051086a4b1206bc3870133023c0058099211617fc836409994a20262063d08720961c9c844409984c61acc047800b0132031c3d48a350d92268a063c263015b001c5c14099a6960154359955504c64594047804b0016001c04c82fd0f3a031c27b913d02ee195c0568160818f001c30f8263233a2d7c1ce9408818b047c05cc165013902b6034802100550266131861f0f521e2451a919d0b7a195c2bc8f42811f001c17582f705f2012c9a591650c3e0154359845304c6294413e9555239e1ea41ce8b6d0c7a28d426e808f13221af40b6895906aa0962047c4dd0132023c18d83d081330c5405c94a6811f1dcc366405b87c621dc1ef84290b5d008652180b31939002e005802100972f549a54021801601240108c190d5e4b448ca850700b6012c3d092f080b71e6c978404b800e023c02583c880b317144e681c310fa0c1a025d15f011e001cb3c848b113607ec1838b45056a0c2c18682b1082d0086005802122be2da4a82800b0042012c024915f00b61324534967903e6097a025c1f103d20eca010c00b00422da4bce91fd0a0e0262010c00b28da0124038800700b20084056808f013a0f249f48307239e188c206804b016f3f6c1c990a8815b016400592df0c422f5c32d405980160124283805b0996334c33b90db1202226a010c007016e5ccc0248021001601640d9809983e6449202cc4fb000e01241e4800b23fa465433b809d0042473c038800705660c1ca0b80ad0b1a10340258ebd0b360ddc1da878f14bd012e42087b30d6a19c4097823d0945002ea368049000e002c025800f00b24654264805b0d5e142c04c972f016f0acc4624099813202dc54b8159061102de05b800706a9026600f800707924fa418391cf0cb6167c12c4059801e012c005946d000e01644628099029a0bb405bc2412a3d0266005804b00b2001c1aa830880b3003c025800b28da0124003809d2e5e0f2404c8b11255e5a1c2838065060e0904311840d0099003e025800b0092001c00784cb25be42bc3c78049099619d496f89fb01322314317824714720534892400f8092002c025850b09f6003c8ca80590eb61ea431c80b1076202dca1d92ae816f118c05b830881630eecb1a40598eb60eb492883b2809b232c7ed400f80965ac48a5923d0b8a142c0058007001e021446282670099003e02480b1001d012e005804916d25e742838059009502c600e92ae80b3452c30f8b6d0b8a001c1b580b1010a03144e58b7d140e2c8402c8338818b0d5413382ff016f053488840b1800e1264048801d1705016623182590cb5012ebce84fb00922da4a36804b0f4209043e6908a8097007c0038b83227a) (q (ReplayFast.packedGroup 6 0x16c4726405186a21c4c606404d8a5a12d2025c04b030e08ec3b38051009a06f40f0822f0336087c1118b87049d088e25f81152aed087e1f5804c83c3061c025891b037a196c11d8767009a186c02883eb170e093c248824c837b061c11d8767009a06f40efc8ef149106f60c3823b0096047c2d8822f01ae094c38b85951236088c44a882d183a4d048a4844101de093c2689525255a00640e8865728b602b4306404b830e08ec3b3804d037a077c12985a3149223dc889804a83bf077c0c3823b00a2013430d845b09ba08ba025c051009a186c27a84a903be061c11d876703aa08441298e9d1dfa4494a8395190eba09343a4818300960782108c00701be11820efc1870476165425283cb04a608bc38b852501f906f60c3823b0ece2bac026414f85a21832028c051037a093a028c18704761d9c0288efd009a053c46385fc837b01c410f814f0bfa01340288efd031a095a0a7c21f030e08ec026924500fe053c12741b9849a196a02dc91b098901460388007009a016c129807906aa129406f92f109d602e4386824f00a203bc09196b10bfa28bc21e405b80b617f410f819300a3061c11d804d049e0144b6181de8327093403ac1032a49016e0c3823b0ece013430d861d0b9a08e40ea8649032654648c481830e921d7421e805b242e569c3bc81b7037a06e412788f11072221423582310b4e01ec03a80c3244a18c410884c88463093426541938a72008432480bd030e08ec3b38071000e088c026821f06aa1ef40c9822f0796041c89280b9049a02ec06d80d5110223b4aac8a212c66060c1138a61102d064e10f84a90c92061c11d8767009a186c2cc84fb023e4494126824f07d629240c988f9111a0e1422a90f2843f01e40264197a17a52420c9c61b1116470c9d496c3250d06463e2819083171f140cb937e830f088c23683ec827f019404a404d809a08ec111813f045e050e3e28721031504fe1288187049e050c129813f009a08ec11184df0f8a0fb4505818b08821bec3888c51113e234c2fe83510e61061e128804d253608ea0a1c04d01f608ea09fc2510b4e137a05fc04900a6341a026c2510a0217f43b382230c4a137c05f8249049e013421e8007027e0a040a1820b02de061c32b819194ea12120c3c2510c4a137c21680c10692066c12983d3045d05be03e85a907b200020a1c251044607cc8fe95190f5e002c15a81d6827f064c77e875107a9013612883ef0a0202fc1248881049e17f43b382230c4a137c026800709d20aa448a8efd03060f543a481430cae04fc2d385a104a608bc296845727023b820a1c2510392088c31284df0f4a1eac31c83c9015a0b14129860d16ce09e209fc25109d23bf4309891503460fbc31282a909be0d3c3d68223000201f409f916d028605bc7b7819b221612ea0b7c7ad045e1e4c9359257052e400a0a1c25109be000403e891503460fbc31282a9000e0d3c1118285050e465c01586d105662304809819b017608bc3c99720827f094426f800100fa0d3c31280c120c605bc0cd8315062e3a5c117404d84a2137c1a783790a0202fc124824f0bfa087c11c862500e204fc1b08efd0322061c003825b0cae08c474a822f009a050c8318437062a2174b1c8e928287094426f85a70b52094c0cd910b065e2f6a026c00700e209441f7822309be01342d385a904a6021c0cd852d08ae474455d8ee0809b54040268225028508c605f82510c4a14042fe837909be0d3c09f8249049e07cc12d865707de072455786c10d761afc3b9885107ae110495c8231045d096e00380710cb257348368437044a050c42f8e6f1fd244c44ca825b21610d868af8250827f02fc12881f3027e457c77e413f84a20fbc05f8249049e14042fe87670392088c31284df0b9a0f543a4800706d60ecc1d7848104ea0da40348851088208c41178f6f17ce1c7c09f40bf84a214042fe87670c4a137c217888106fe0de4a46880b2d223bf40c18613000e59e4ae683d5086e1d2c42f913110a60d847a9839d1e0e06248c680bf117d0dfe28087670bfa10f41bf83dd158d0dfe12893011dfa2b1c14096790b2a1894245820b1e0e0dfc1c983911ea642d47578741244d10be12882230ed6098421783dd087a4c0477e450184a2088c26f8c8b049e09245568261085e08bc21e8efd0b421c5c7684459856a116227fc8f30c1a025417444978336125c2c844fb89a6167430b862a89f303e407f8a0689ef129496044eb849a040c0b04257800e0d5426f8251049a040c0b0816901be165408f825704a513a631088fe89bf24b426f811f2cf1139e49684a52cf1137e496862523d208ec32d81db079608ba26ec52d09b7001c06f845689ab1abc1c644cf84f61832226c627089a080a266c19b06f5132e08182428993154c2a88697093a4f3a263c19b0b21131608f865a855f01e415744bf822a4ab225ec27f0692177a25dc0c12a620dea25bd18900422caa25ac19b0b19046608c9790812b046404a44b3823226b2048c1190121045e08c8116894f0464a844259823209620b5c1190df902760b5809c82c7058c04e416782ce02720b4c16901390d061a0809c8117022c04e4085810a0272226c44d0139037e06f809c86ab0d5404e44a58b7602721e5c5b5013905260a4809c82ab055404e415f82be02720a9c153013904ee09d809c8297) (ReplayFast.packedGroup 6 0x7dc068841700e2018c0cf8083052a3c4475081231e423fcc0b08df1069e028411296f7005e1f9c1fd916b1e32524c1988f228247020c05a800903ee034420b8ea100c63c440cf86fb159a0b241bc83a5072e474c7928f151e361a542e884010e721d4c8bc909881a3002404180d1052a0a7c78b40d18012020c78982971e75002603180090052081405a89ed2b9a09b45ff8f470e563e2a004c0b5172a0024031819f01a20d3c06a8205008602d404295e7223a0d3c35081390da103460048ff30246081402180b50d42018c0cf8c7f1e7657347a080d105821b4435e9215027223cc0f8809082730214160868302a24852068c009016a1a841028063010616a4a3181391a51002605a820500122e540318f271bea028405a918b033e0afc15e8f3f1e82150c06894932a363d1a068c03b00c63c9c050819f108e212c8a0914f095a034434d82251e9257547524009816a0024a8d8083069e051411882931e461ca478e4231ad7a3d8a0a2c20500c6020c0a28336801302d4102806323165c2c20b8397001208e45ca82c105a22582102c063033e020c05a8d5f040a35846ae834f0526359420b8d5304623fcc0b08d37014200dc11280c90fce45ac45a949307f635bc1988d668463358404180b5040a1a9c6b68727230a35ba031c083016a018c1028afd02c208c46b08d3705ba0bcc6b683290e4e35ba118c063016a020c1028afd02c208c47898df105ba0bcc79083290e4e3c8a118c295000e018c05a8083040a2bf40b080f506523d1c6fa82f31e8a1b745ca835f119a3cfa07ac0f50139081689a81f783ee0a4414a8efe83ef020cbe08f1280c7018c00380b5040a08c4ae6824f1dfe3d040fb8b95057e3cfc020869f231a20c443a84ad228e150c17a8df483ef0de41c8824103ee3a92127c0b500c60814ae6828d1e0a1ca43958f0b2a363c22118c123250a3c0a055c0ab2921081604180b5040a573478e4205816a020c78982052a361ca4791420581063c4c0b3c72b1e41048e04181231e260a6477d412385260a3c77f40638106048c0b3806318f631fc1498c8282cf02d45ca82c080c702d457e80472e16048c353820500c6060473a95cd0d25018e05a809700c6059a102c0b5008e2bf415e86931cea3f0413381cd016a5c2c70e86a70106485434581e2830306740e1820482d3018c04b4167a42a518a0a7c8f3012d002663f80091851048e05a95cd016a5c2c1cb8417008e5bd47e08afd0d2639d40e68180810702d4527808281ef26740254083816a1b04132808318fe3bfc0918f3b053a358403280f7033e00a48c587570d42010c3488d8502a2059c06a80950582053a0b3c02b08e60dd49fa804a82a3010c0e488ed0122035207bc083016a3bfc0918f3b053a358407b8f410642001c1918f470d260bd45ff40f78d82263407b41238106048c003831f1e7a0edc0a84123824602d2041c0b50106048e8cb8028810702d436083210106058434980f7849e0af2041c34f063e099400380db192a0c8c12882f5016a0c841a681670cee1a8c3528c9701062634136872b0e523e2a041c323063e012c05a832102463d2c0b480f71202286c0bd84a30bca020c568848308923aaa07bc0b50642048c2ca81692b524dc41d680f70f9a3d6a0b4c50f09fa08c20b3d1730169048e5508168816b3d0c05a825b1e3e048c05a918b21d23d0c12d8f1f02ce32342888f7905be0cb414d42df816a059c7a1825b1e3e0edc11c429b8e523e1212dc28d1e0d095e0bd81f707323182091c007063e048c7b68151856203de02583f901ed048e1db8166816b059c12b812302a23fcc356825b033e0c8405a425b85e60ef411c41518246095c4aa832d064608e2091c2571e86059c14d815102460b7c7c1415182ce3d0c12b829b04b6411c7c391931f063d4c7ba8383069e0d343958f7902a237fc22e854b0d69048e0b38f4304ae0a6c12d90471f0e0e8c13a8eaf1f063d4c09182f11e6210043f28ee682473e0c34a80471bfe00dc11287ab23ae23a47ba85cd00420e343d4835b02450a6e12d90471f0e3fcc35695d71ffa3abc1798dff1e623d4c05084010da5095e7a18167072e0edc12d9047008e3e1cad781671e86095c1db8749072e464c12d80471f0637fc7ba854b08ba0a6c75785e50a810a6e0bd946084af059c7a18257076e096e78f82951ad5095e7a1834f02a23de43958f8284a7012c1fd83b51e79094600382b082cf3d0c129951f1ebe0a7c6b580472b5e0de47f98dff05ba0bcc798825b04ae0a6c757839d0472059c195825100950a6e05082dd2dee238c3f38f6d22d60cb4a498f8484b73d0c7a78f5e84af0d3c7a142539f06547c7af829f052635ac78f834f008e0b7c4aa832d06463db411c82c91e620fec1e783cd01aa11cc025425184ca0bf40b08065008e1e3c896416784720cac143840102cd08e660d84150095059e1de832d1eae3d347a98f391cee0a7c14c8d631e021a9c11c8df7023a059ca3182bc847326343948f5081ef0c847a980f706463d5c3608e771e7208e46fb811d02ce0af455a824f861208ee350946284733ce48cf87271ea903de79c8d6302c20a6c07b8f008303473c0c04231878a0edc1de83c316de32145bd863b190210641fc804a845f02c41cd9504843f2e542538d6a83c317bc72941bd870e002c06041878336))) (q (ReplayFast.packedGroup 6 0x1aa40c69202836b02f42d186a90afa1f0c20741a39236066c25d419f8e2e03f20c0c0bd0c4a53840c04195800e04920c0c1db0db105ce2928ef10846154a0b0c4a700fa05bc10f410b821601320a8c3492a0d043e2b5876f0add04261a4977280df2cf40e29385192a00ac8468313010e09ec037409d810e00aa011c023002a524418040918562012a023c46b032639fc0e880070822012c0238091094e027448d865905fe0af469790970c1a0fec3b9903b04ce0ad41778426813b129c1a7891b20da0af432c4091808e064c0e8834f0122339c8368b952852246c90a4091808e1044025836b08d6064c0e880910f56516c3d39329255a12fc3c6816f063a0c54187891b02c102460c9834f0822012c003846b03a21bec1e883c7039e0bbc17c83dd0212246c32c85950e6a235c44587770e921e948e38639255a0c5478695e71b0a48e2023c41100960dac94e800708d6064c73f8047013a043c17781090122102c11995e700f20d8a087c09d03a2011c208929d0326043c34187730816002432b80d3869e19540b780d304f218343348dd8821f0b148c8847881a7034cb5f837a813b0dac23581d1008e073c1e484110096084c94e81931cfe129c00589a500ee0a9c04880090cae02743e481b501861f8c3bd88fb1b3d024648d87a1078e0f441e484110096001c235819303a20bbc17c8289015a1a4413c860d0c764ca425f8657081a126a023c411009611ac0c98e7f03a2054402386570ca2332c11f8243155a1e6c31f810f063a0c5418786f902c2250c81c809082c31d6c94e80bd021205841378d3922fe50c413188031fee3efa084cb9500fa0d8a023c15108d6064c73f81d1008e196c121891b063a2e54253807d06f9011e0a8846b0326074432a804702de0584084837b29ba0302084c1d108d619540c98151008e05bc0b0836b08224a7473f86072d96102c084807682df2e540b741098c8e11ac0e886072d961044025819303360424216826f267215ac04e840d055d0426323929d032602f425481730e92473c03492ad05a60b5c3598109061e52441834173a71a4b3c3b383eb0c05011e003846b032639fc0e884a702c206049568641239e1d2413796b100ee191c0b9860704f65b2c4f28d39008e010c15a830682e705cc3b1838709524e320c0c30f27f6250c81c417388d60744b65860d0b96005c00c819502c70c3c18341618ee609e44288287045e0f6a0a8d29d000e11ac0c98e7f0a4e05441d384a7012229ac48d801b04f601840328657044600641998c9711e60ad43b9872282a3064c73f80070a4e0d3c208929d081601dc025846b03a202f40a88d2514d6195432b85c702c2058c831921522da059e36889810925058e2d085a90cd604540264161842601e40da8c0b1b2e1f8c1ff821882a339fc208929d0a4e102c03b86470326001c1a7804b04260dac0e880090caa195c04e87c900f202ec6048d9b242a078a04ec4110096084c94e80bd047a182c2f6809d0cd6066c11141458cb600bc2d4891a827307149c28627027249d410181a3292242340b04139838a4e14313808d010e524464a81cb005610fc8618180825b001c1aa87230cea07641e8827d01b611f2092c3550011048e3d0888881eb071c26740ed8822012a068c0070792037c04c40b58852012a04ec24d0492129c79540418f8a455201ac279018100ce24187170ce100c6744806d022d00be018802f1eb900c605a882922d60024018803523be3c14797828f1e3a0c5c7be831522ae39ea017c0b5106221d44178861013a00d478280331ee600c48ef8f79172a01047bf8393147e10dc7568257005d010601a8f0500663dcc02080b5106221d434f8b95095e1734414916b0062477c7978c892e823b140178f5106f203b205ac09d006a3c140198f730062477c8c6837907220e2475687711eb9027600480351e0a00cc7b980410062477c6b48f7905223c74360919104de3dec7bf809d0311018eaa3872c80bb00a42b4918a806700c401a80271ef200c401a91df1e0a51b40318d69006601740148f7b0d3209c404ec82922d600c401a91df1e5e528c45980a507f639ec18c8f6a80bb3de4a368d69006200d48ef8f0500120bec6fe805d1cf60c541488f1c81070fec0254063806a3c141c983911efe30647564035800e00240188f2f05ee0be46fe8f7b006a3de4a558f73172a049201ac00905ee37f46b4805d1cf600d47ae8009062a0a5c78e403580120be47bd82f71bfa00c479780351ee63de420b8ead044a0ab201ac00900623cbc17c8f7b0dc20bdc6fe80550d66464caeb83971d5a239c7a84031806a00c46fe912100120c3c177831106aa39ec7bd8f7d02361b746b48f79172a0afc4668f7280bb03bc08d8162806b001c17580088063002400382ec805f3cbc2008f508013020c004807103ee00bc01882951e3a04b404e8ff302cd00c601780b5001207dc068807101ea048c7f98859006a012a017c0b5001207dc0688063033e00bc091804b00622b3401ac3a521b500c60178123001202d40fb80d1082e3a9401880831e26017412e80631e4e067c7f9850f1bea028411281391e720e040b9884104e60e947a491af213200d442b8f3f093a1f5a09cc0b5001207dc06884171d4a31fc1cb974110820e547a4412380c63c9c06883f704a64fd2017c0b50012) (q (ReplayFast.packedGroup 6 0x246c2d8819b06f60e1c03881592cf1053619f80d50146246c007814d029e16c40cd837b070e169c038815983da50bc3fc88df001e169c0cd85b10a720cfc39a87330df61c44263858b282e0c3c31b90d5060d053e19f800f06ce083c06a80bd0e76169c0c5866d01c21fc4409942f244a01c40c18914829b0cfc0078367041e0354051891b017a024c39d818b0cda03844098d4924490386a7d80f681ab028c00a800f008e02f412c848906ce024c12340c5aee6028c00a800f008e02f41a4915f04b2122446c9125097216c412340a3801e031402380d5034e028a06ad6c7018b003c2d480bd008e031427086110e5e01f40c584b108b6194c0a786a9079216b45ae93810002038404a40c581aa053400785a90792189430b820f00fa2e540ac80ef018a16b48858a991b82347c98786090c0e13fa062c00f069e519403e85a901f602f43368495018905661a7807d0b52119c92687f10be64b6a0a6c00f029a053e5f98076829b003c03e80bd0252062c2d480bd0db22674062c0c5009504a6012868c81ab003c02380a2818b4afca7d887b2e05028e12c809780fa087a042d38110dd0056007804703aa096400a807b043d005648d8015010a025c00797cd0c92011c0ea8259017a47a425885ed01ed025e02380bd133a2202042c00f008e075412c8015012602f40428652812716c42d3802e810b246c007804703aa096405e865b0b621cec0c580c4802b003c02381d504b202f400a891b0856021436585b10cb50216007804703aa096400a80bd08561aa40dd820f2b124e8200ac00f00f607540238259043d003e00380bd010a003c0ca892d11b2011c3548015023e246c4ce804b2b020efc3bd400f8c92025c003808501aa024c00787170eba5b1ca8381830952008405180bb02521bec0a0c355061104a62cc85250a9e221446a872c814716642928649260e154448388932622206c98e400f81aa16642928649012e001c00a811f010a065449680470ff608841aa820f0eba5b1ca83818309f212a400780b901764c7c1134097800e021406a8195125a011c05e82a700ee170404980970a4a028c244823d024203da051c0d5012e024c04282a7000e011c05e80a30962267402588810bd9028e03b80d5012e14940038085054e26740258c2f07d6192a04bc093032a24b40038085008e02f435488d9036a1b62049c0150117047c045407f866e0acc4764015800e005200ec07f0c3222a480c4015832a24b41aa8b95002a024c00e815b0cae0b141439712803b06544968355172a005406a859d0126347c05186552155005600e8015012e11e2051c36b078e0f4434880ad050e0914a2e800104e6053a049c35501aa15d40ca892d1416167405186550cae2e5468f87e101264ce48e797b31c1a1b1c361824528ba1834000827302d1024e0428195125a011c05e87490eba0a9c04940a3941602140ca892d008e02f46e187ab054e1d24049c07701461d9c094408581f6035404284d30b3a001c06f84a50126012c1aa82b11c462f4c0a681410719053606f82b105921bec8c58bd30e0a0c0471a856d21420774291853102f24b5c1b687110056529c07f83368283001c075c0df094a03aa049c00701be129404980eb88de5b1a049c00701be0d540a0808501d61294049838d009202e20a0c6730cee1c2c0f140eb894a0842049c047032a24b406a84a501de05040754085800e037c25280d5032a24b40238085012603440258355017203bc0758301029a05060a084a90421053627c84bc828f2d840a340eb817a122411e80eb219a08520a0c0bd029a12c456e871702821e1c48392ee829b345c96e88550299024e252808b92360efa042c91b000e037c252819502b2022c0428301079215cc2b782e9057e14c401583bf0fc20c2404988430d860734306414d817a180c8cd863281d702f42448d0f0479035600380d5032a24b405e814d0cd6041c1e5835501d6013406f80b90a5a4a54385856d00920e32075c195125a02f40a6866b01aa183c075823d0c8e041c1e580470912182c07b86130b8253ec09092bf10f6148c2f9858d251e066a075c0bd020e0f2c97387210a5a125c075860a81ab065449680bd029a19ac00383cb0db603520a6c195008e02f494e818d03b20f2c00381a90e5e03560e581f1029a035430e85210eba5b1ca838c230342138c8f188eb0c7a4ce438f8165234226e20f8c355020e0f2c05c875d0016541a0e5c3cb01be1c3494a41a98796001c3ae96c7034206a40e5822106aa23ac38f836b058a078c99c80d523c6308a0ecd29d008e02f432988c90397001c0dad58101ed063694e8047017a063432980c591921364062804a831b4a7402383cb020e063400383550172037c06d81a300fe00044ce81b4831b041c1e5819502b205340c6891b01160134263819b0e3e072c1c3934b299a0c220e5d1910f820c220c6c19502b205341808071020e0f2c49680470396001c0ec8097003650ec8f191f70c7a18fc37887110e3e07740da818d0df60c2413a946314b507761808e2302f20dbc348418d817a012c0da818d0e5a06ec46988dd29f60e140ee41d9800e18640388047017a09cc1d3918b0562012c0da818d037607642c884d109e621ec44194fb0fc607760ee863283b31c7c191823b28b9072e9c0852d2562025a0c6c0bd15ba) (ReplayFast.packedGroup 6 0x44b2038c07700b2005430e8007001a007c290842900961e3c1f8809700b601c44d5801b2a320ac48e0912c812f005430e80970852012c0a9813b0147001c15880150f1e0fc4006879708be1d9442783330d8e04b204bc3bf02aa47a203bc07701e21e3c05a407780b201dc04b85a70186016400a800d224a16c4214804b0146005405e866b082212e4244409780b201dc04b40a387c609040f0407784b210a40764059802a016403b83cb125a449203bc059002a18742e280c30b4e028c214804b0f1e0fc4078807701aa195c72f80f30bb6079c0f9921528c61332079d5191bd200849c140d58f4210a4025878f002a0fc430e80d52a3223440058021089d03563c780f1000e1a0203bc01501aa01dc2d8912481470054006801f14ea0a042424059802a001c051840d0186016406a842900961e3c15880f101e604263d08123060e0084a8c40f3801a00543aa8759003e0a040d940f1802a18742e28521032d035600a96332a0e06940fa80210852012c3c787a501aa195c1c740598146005430e85c5224a12cc214804b00b258cca83800b00420b8c070860d08ca12da070c1eb12bd01663c7801502221874006801f0f420384a8c800b00420d9410181c700b1038600a81110f421e3c00381a50d02035600a85c5032d028e00a800d000e003c496805b0852012c1aa878f05620fc403b809d8f422ae203bd6332a0e06944d54071802a187400694070356049ca8c4047a826123200ac2a7001a02f400a8ad10d6a011c2d38071031e13b424c861500ee19c42d8819b0126088c12c40778186170400680bd23f2128c208804b04262294912874910262064447817280e3005402380bd001a1ad415380a30ce201c425182c3013a16c2038c00d002a02f415386b5008e028c3388077090618942d380c315a207241a78bf30b62066c0de8ec5002201c409b87f10ff253ec46f89d5009500460cd85b11182068c3689185002214dc2c540a3801a02f405184a3069e0d9a051c00d103a497c3e2804b0fd604f204ec015008e02f400686b517e62b4203bc00d003e050a023c0bd001a011c312892d23d2196c02d84830796076c3384047817a003456886b5000e0d540d7818f09da011c03b87c509061d9c04e805b049a231c251409d8b4612ac7768eeb0d4a0f0203bc65916ea246c2d18eed1fde1aeca314047801a02f408f83cb0b2e19c200bc1810d95005615b8076801f24b4a3f400d800e003400b80fb0146035c00780470856096400a891b039245b404e834f04f21aec96683c924d6027490a80c599ba33843928ce2813b0f240b3400d8146005c06b810900ee191c2e08025079203ec00780470856096405e8539002a246c01187e1069e418c66f90690b420fbc1b5803f1192194c11a874523560384107804b1026521c09092bf122203c407986df094206fc006403f92362f9c54c82d7007d00f6046809c804718240f680c0802f00f40078015014600241a780170cae008c83682bd0f823352011c0150012005c32b8595001e0d3c01e80a300460af43608d3120a1008e00a8009002e195c949800e802f028c062819b002e0054004802303da07cc01e891b01aa2abc35d926724290356051891b018a066c0de40c5802e0054004802303da07cc007834f007a028c48d840d010f33748319215155d008e007834f007a0054011840d0002412421a829d20c61b043e08fac8047028c48d819b01820dec35286d10146246c0cd837b018200f400b82a9001e005400480230d7a1aec2c586370a6a196490a80f503ce00acb6384811d9609cc2df4017802a003c0238016807b0054007804707de005e12c8008802b00541f780150252031400b934b0146246c005803d06be021c60c82010cae17a200ac017067e005405e80d50c15021e005934b0766014c5cb96b30cae4dc201ec129002e002c062934b026612a4051891b010e060cab78c19075a0a9c0078047017a0efc86d807711021034309803d0baa22fc45080c302361b2c60e86d8810f4d2c007804707661abc8ca80490cb6033412c40178252028c00780470856035c1a18259002e021c0f981fb2302053417c82f70ade4d94298802b2a760e7c99c414d814610ac007804704b2005c0fd81f307660eac3a0918102520afc16b8027056a0c44186830b241e1a4200bc129002e24d41768026802f003c02380a308560964094834301ae246c0ac82a9029a098c00b82f90ade14c4015827b038e435406041598146035c09484a9018a0f7403b8647259e1d24386918e829b003c02380a30856096448d82a90146035c094834305ae115c013852f0a620c349034133814604cc09480c52696028c0cd85b1123605340d180c1009e0b4c0298159230a131a0acc00f008e0c74187858b060e18dc32d865904b21b4452b8918829b4d2c5b4814d282e058a0a6c19b0b62246c2c684c70a6a0c4432d8a97060d04a6051891b002a02f40a681290b62066c1bd838702662364346808d02ca0b84b3c81f302b105967b785cb0386067490a967902b307ec5574133833616c4026831d17b504a60a680a3001e011c05e81290316056436587ff081a04cc36c415981ae11840a7c2ed05ee009a0a6c33f008e02f40a6814f0ca6003c2d38047017a1cbc0c584b10e2e1ccc4698dbd133a1b54025414f801e169c19f80d50146)))) (q (q (ReplayFast.packedGroup 6 0x2b60068b26814700342c34097801a15fa042c00d0aa90206006853c80ef00342954059801a1392026cbcf017100ce0f3822a803f246c30e838c802b4b1c0854005801a0f2400280150036115c420800707c24ce43a4877711de36f42309193004e0ac40259295084219fc36a80fb0aa9006e003814e802b003400a8841000a0f2400f801b07e64fcc01982bb091e0b5c35986a50b5202da019c00507920fcc9f986390826007c2348015001a012c4209193069e240402c82410d4a1b440e4909c8037003400a8841000a0f24003801f15720d3c1f082b1056a012c02680590d463b148c2801b00650166006906308420d5a026c52d03a61c7c194826f24e20132019d08101ce420c8244015800a0f2400380df04220d5400a401b8f5e0902002c01b000e016403b82f12326118c53895d5000a00cc06b40778792001c03b80df028101de00680590e92210400d800d0b5a035c00385850cfe108404840718c4e18841c64059801a0fcc3c084130096037425280d70b5a2104210800d0aaa15ec33f401b8792009c02c9339019e0fcc3c6841300960374002800704fa464c59880df0b5a006a02cc0d7004e0014aea95f714e2464c2318033801a210432b8651131e2e541d082411dca0e04839401b801a21041e48027019e001c13e9193069e19cc598872305ee10843f68ef9202d005e1589138802b464c1844005801a0f2400f80fb01ae16b4002846908260fcc29487ab06ee58cc32886570026210400b845d071a25fc3528014802f0034420837702fa004c00d878d05b214a400380170ce61c8c4a980b1108a240443b82f70d4e031a00bc00d1082007c59c827d002b446c77983911fcd001600680d7094a0f2400f80050b8a18743ac801500960c1489c95132a32006c0bf817d0aae121c64e88410f5e1e6c59c81191ba201ec210857e802b001430e8007002a0ac40404015a826563a002c741000a1abc3b0400597e2001c04080150a5e1e3415c8004802b02043a085ad01ae129407d83c9000e47843b08af90e4600542318b310612194431b82b115f244e400d80130616254c04a80b128cd00561e480070ab60bb4511866725da1e6c50f9138801b016494e8071002a003494e83c90066005c00380770e821a148f08bf10ec22be404086af08c20bb454c889680ef003402c8015253a012c09e8787079200cc1ae84290426005c00f80bd08d20fcc99c83770f1a4fcc05181c30c4a0b0c0f784a3010255c42248408806701640258213002e005400680bd027a10a4326878715a217043238077031e13b40428809120e025c45088630a46028c25280d70b5a4754019937c814702f4006801715a213b430a818f002a0f2402c804b0426043a04bc0bd001a005c02c804b002a10a456883c90bae466c3a484a9267201c42b54085817a003400b8059009600542148ad1000e20e487d814680ef005427380bd001a005c02c804b08522b4432385c1079204f41098007003e184c03887670586128c9998121123a22ec2918749010a043c8e781832a75016600b8015001a104c3c783c900b2001c1588179010218fcafb8bbc80b3005400b8007001a0ac42098bf10101005e30e801501f6005c32c83f500e1005e00b8759002a003407d83c90c3a001c3cd805900e20ac4040804704f901c600a85ad01ae1294006804b027a375c45d4059802a003407d83c9017a016454c95190ad608445c881830a4601a4025813d117610a43c387670daa168438b80e309da4cac484861b00f217cc9dd406988be112a02cd12500b2003400a800701a2104415881d704b10166006801f002a0d2430b84c10952005c3a480fb017a012c09e8429123a13ec25186710a5a04543f9858c802f003400a80fb003e02f423484132a0e0544b3b8069009604f425484fb057610a43384015800e003400f80bd002a016435a80170852012c3c78411056203c403881092c66436c03b912504b207d405682c680ef01c432b8059017a003435a8429009600543c783f10c3a58cca8384b700160084029940908ca03844d582e3221d01c600b8059017a003435a84290096104400a801f0f1e187432e94f50f4a09641e887ae802f02f402c800d0d6a02d402c8015017a01c446c892d224a016c1e5801680e3016405e84110d5201c4006800706aa1ad451780ef0145016600a800d003e18740038071012e1484061835500b2012c22f80a3089603fc52040598186003402c8071017a120c00a80e309da192403b40c3802a187404b8521001a016405e80710906038c324801f292203c4426878f0f1a1e2cb03804b0d22084c2f6841d0ce1025e006805900e202f4241801501c6192400f861d0b8a001c04b80c304b2104402582130bda19c425f81d10c82085c5f383f1280e12143d08a210e361162061c0970186003402c8015017a038c2768007224a0354025843708220ac442e84a31be645acbe68b6b299619c46ea85831c050356006805900e202f4241801501c613b432482130bda56043388aad0945025e006805900e202f4241801501c613b43248097009601de10980770bda44941e5867080ef003405e824d2b02128a038c015001a007c079405980b201dc03880d481e71f140c88a0b0e3a11fa06ac4290096025e3c780150c3a001c006801f06aa0ac48c594130042546443881ab02f6) (q (ReplayFast.packedGroup 6 0xfac30d80730bea00e2039c079069e0fac367927e807f2e543598055071a1d7401f40719b4a10046c7403f8d6601541c68023005a012cb19839d007e0d3c253807d1b4a366c20082eb1b1d00fe359805501d60e3201dc4a5049a05b201cc2a31eca1df2015c4ef0bce13d2011c6b300aa00e4273802b0d660154038802d08a6098c1ad842b05d20afc161802303f607f40f98773007611144078691224e1bbc17b87e08077012c131803b075e1d0c40786910a5e190c2b780d9180d00ee1a782630e7a203c348852f077e15bc07382f105ee2724b718087007e0462015c6b300aa01c4047802b0112035c060803b00e64d3a044c6b300aa13a41c6402b972a0154229826301ae43540e38089038600ac2988456811f139c359805500e2114c131808f05fa0bdc2b296790132027c05081e721a90286359805500e2033204fc641006a03043f089f50336383204cc5a90a39023e359805500e2033431e86b300aa069c1c680d708ad01ceaea83f280775bd41f9402d805a54f43c784532502098c02a86b300e600b4a9e878f08a64a0413180550056071c359807100760e3413d90d501ae0302039c03d0073457c1c6402d8072023c016878f00e60d3c03e8b951b3500e63c780550d660be401c878f00e600b2047c02d094e1e3c039cbb3006f0964215402d805a129401b4063adea575c8d7403b80aa1acc03881c723ce069c1d28206806f037c1aa8037017100b6016814b0292002201cd6b1071900de016815b02ba0022016c02d01be114c3c78277013100b631f84da801b00340168db300c6000c17c82eb05ee36bc6c58d3f0dc202840858da90076368401c80371aaa0e748c9403b8706100421b917505a900e6031800d00060bdc69f82f91b5e0bac6c586e1005a36cc050810b1b521a54370808f0a7204bc8a880dc800700b46d98d7707261a74031800d013e36bc01d8db10dba1c946d68dab0006362c1768d3f007209c441988cf0dfe14e453380732582014cb194003813e36bc01d8db10e4a36ac6d6802d1b6635dc1c98063001a0cfc0018c0f18260a9418380bb23a636a48c68829105e03548b588610a8e14ec8ab84370262101420187f7116100ee006803b005a36cc04f8daf1aee0e4c031800d06220c746c58d4d07f605c4a4a409f805a36cc6bb83930d3a018c00682ef05f6362c69f803904e220a48b5809f1a9a049c18d8b6b07f6369a04fc063001a0bbc6c58d77005a36cc1c9869d05f634fc01c8271105245ac0508063001a0c7415586e31b61018e006816b000500b60168dac80770c6c6d3402d9b6a018c0018dab0b52246c32c87a11b5e1c94a1a8db0801b36541a780038006362c003809f007636bc1798327001a34fc0018d8b000e00ec6d782f31aee027c6ca802d1b621ca46d58db50f4236cc34e8393024635340a48d648077027c01d8d94813f027c6d5815f1ac9027e0018d8b000e0bbc6d787251b62027c6d6403b8e4e00ec6d8400d800e000c6c582f51b5e0bb46ca82f1064e027c3938db08007001c001800d007700b46d6400d800636b4a1a8dad007636bc00182a5001a0c1c0a98d64801b1aec3708ffb0d4e34fca3180a1021636a41af800c8077000c17d82f91a7e35dc0508039017a1fa489881891b6650d46d640039b62000c6d5803b0e4a36bc17c80fe8077000c6d580e11b61000e6d880a5019e0a9469f918b0142524c425914f017a000c01d853902390296152814b02ae35340938d3f014a212c8a780bd000600e401d85391aee04766d489911b5903fe6bb82cb06aa03863948d9481ab0b2c4188833229e233c06a8d3f05f61f646d7409f862200b6096802d013e033e0aa8d64813f0d3c6ca40638cae3592016cd951a7e00b46d782c90612018c3958daa80c71a9c35d83291a9a047404f8063132236a4a3180e080c70474031402d805a033c6a6402d81fe1a846ca8d3f0d7604740168063a8c60d02016cd951a7e0b74016811d00061f9c8b587e9228244c404f80ff0d421aec0318d8b231626441558da90cc600eca3184ac80c70b74094402d81fe1bec6ca8d3f05ba1c4429c80cf1a9a00b43f4913100c604a6a358d77007206246d987a11b69018e6ca8d3f0a7200b43f3916b013e165416e8c0f1826362c8c588b513220aac20184051b521b942a48062819f1a8407f86e706021aec2c1926b0f8a1c62016c2dd0252033c6d4802d258103fe6ca8d3f05ba36ac09580b91b6a0cc46d384770dce0cc46d38dab0652245c07f81071b1649ac1fd87b9009603ec1ac841b00aa4282006cdab026636cc6d5800d1b5e1a5409d8d771ff60c4469f86791b16151437090f5000504ee6d58db3001a36bc1728354826736cc09d8d77072604ca09dcffb1a7e0c745d141338b4e36cc0068daf1aee0c441678d8a801b0c440038d8b05f60be469f8d77014200e434e83930312003441885a7229e0352096cd950d7636ac39591911b5d04a601d80ce824f35346c591571b61003600694c682470034a544121801a09a208cc00d06ad043e00683a08217003449540fb801a1092079c00d1511039600680e481e3003442040e7801a0822071c00d0fd90386006899281bb00344cf40d5801a0b32068c00d0f7d033e00691368193003443640c7801a1cda061c00d087502f600680c88007003400140b7801a19fa05ac00d1645) (ReplayFast.packedGroup 6 0x19c058401f80520c3401980310006008400f8fdf1d023e4401b8f9e803f00cc018802d000600ec3528b9505ce007c15f800105220a7465a89611ff100ee014830d0062000c01990a720023a4c81980378d72017c8ab884723060a0a019c03100520d5400185a9098e00dc01d833d08d600ca01dc00300520d542d484c7005a099c15982ef061a0bb401d90cb114e4d94206403b805200dc1aa85a90006131c0194037800600a41aa85a9098e008408c82c301ca00dc1588b85009500c601483550006008418a830b006216a42638037804e1032019c5a9006e1032018c02906160c4c132802d06aa000c0188065027e0afc019803580c6012a018c02906160c4c0018031009600cc352800300520c4c1858031009645cc019d09107f640ca018c0290062006c0148315000600c40008033098e0c2c18982fb04ca00b41aa8175007646542e2827f006a1e6437c803e807700a401882fb0d5e436a019c02900fa0d52018c02900060084185830700660084014830b00620c1a019c31500660d52016c02906aa000c010804f009200b418a830b060e00cc2d48343098e1032019c001232e3a4c08d8e5e805b000c0198029172a0ce41df834306aa00b42d3877b081a131c08a80a319162042016c003006600a45ca83390cb2196c35286d10d7a0b9c029804f06aa008401d8319061e0c1c3d0879d005a0104025849b242a07fc11b8258808320fc3f7841a807700a41aa80030092000403c8033172a0ce41df86590d4a1b44029804f067e00841708b9b01e6038c05f803900960ac41838b7f067a1e84a65902702e100e61f3883501cd00ce014835500060084024926f0b520d0c206819b12360302014c00300420044014804900aa22da014c01100520a1c0018021116e1f84018c3c9001500a601080110052257445b800300721ef401885c90076462c019833b00c207a2019c0210022257445b80030fc200e43869195135600ca01dc0210022257445b80030fc200e42b4866905ea26ac19a803384fe0ba44b040318d22097c180928307de250a014c003007200843de82650d221db40108003002200e43de82650d221f84278870d146a1e840058747076e0c9a008c021000601c401c80730d821afc35e801100ba0aec1598b9506861c3418480df069e031484e803100fd0046010800300e6020ca3686bd0d7e1b0403887bd172a0ce432d801106ca443c014807f01f223b2014c5c500761e843ce963302ee00cc0d388eb04b200fc846804c8023000c0208b950672008401c8073010651b4014959b25420ac4184806b009a1e8435e86c1005a00441d883a8802303bc37d804b0cb62e5435e83b901a6004408180e70f0e521c4088ba71209020ea36835280e7000c01c86d080e31a0c8c885268083579c001803900421ef44fb80408063013c06f801f006101ae00180210612462c17a8325009900d6360803480ab013c024918b0642013201cc6ab0d4a1f82015c31b0361004e18b82da8007004c01c865706be0d6c010944d0006004c08f802b00260d7c189830b00aa18e431d8d0b0196106c041405580720c4c010801306be0b8c1ad82a10b2a0154a3e8b7b1eb50156010800306160c1c02780390cae004c1af82e30542282c5bd831300d6099402a8285002e018e520844a80ab11d47af403980260d7c171835b0542008402a801305421974031811f06be0d6c010834f19be096401c81848007000c009835f033234ba001c0630026047c1af82e306b60a840108071021e012c00182b1107d01c6087800312c202c45bd8431116e0fec1fc82ef2039000e193946700060bec18a8e4f02363a3a031c0630042004c150835b06be035c03882e3131e4dc460c81f908ca0fbc5bd80f10496511c1c18fbc80e3171431c8e47183255bc3d4406380260d7c32b8d2f0cae004c1af82e306b60a8401080559e1a2dec2f4403f809e52440549590805300a4334918a80730c541898018805b3af41d980f080570084564803a802700840158ac90016004c01d83090052036c27b81550059005e0688058802700840158ac90d5626ac1e08013009e014c8c596332d8e16fc07880171d8d00ae2ca84a9067e00ac37d86ab079226ac1e080532c661d2401c402b867e16542548a0b00aa0d5403e802b10fe444c46b88f70e66018c3d587a90ca218e430b8071071616b401f80e3012a0f9c92788f280e3015403187ab172a1ea43c5865121b6012c99c859509520d5403e802b10fe235c19f87330e2200848d78073001612cc4d58d7b1b9e19ec1c980f122be068408781c11b5a0acc913807080e70d54002915f02c1018e35784d513561d74002405586aa012401fcb9502de348a01dc3090052013c0554039a6d23032016c8b706462552010c0212325008e0e2813908990086010801580aa1acc229802d0096008c00f803f2bae018c1c6897f01ae00ec06b83972dea012c131826b04b20d3c00a81d10072512c04b82471392168411e80e9215100fe3598055003e008c016804b007e035c039803b8076043c1e483bf09b6039c99c87490eee23bc6de94fb2a2e0162039c03f08561acc02a801f0046114c131807305ee036412c810f069e333ca25904a80e7035c1df83c90856098c135845716ba14bc29893391a7209e412c810f1d1200e435e86c301e6422201cc079069e))) (q (q (ReplayFast.packedGroup 6 0xcc1f4805b001a00a43b391e511de36f400f4021800a008c1264005800a0092006ca0b26fe06b447086fb0e92165438895fe800b00040058033000a01846458028801724b4b3c862500b653841e5802903b600c2002c09b104e243c22192e1014100061f3802100020014010834b2cde219c434888b24aa5b2439a87490df64dfc01c8066801342f404c4005801a0f9c31280070452092402a915d058600241108003001602b4002875104c203c200cc91b0b62009a006c021001a006403080350ece17c42fa8023009e001c03f803700a609643fd820d005e47c473e85b1119100d61f4834b2a9e23ec435800108f50066010800d04660224010800d000e006411e8021001a013c003834b00fe0f7c9208254803303dc078400d869627241f380012cde219c44587132d925d4411e40058c4a5b24478842121f603c432e87c504421fec01480ad0c26598493e8183000a341c046806e801748341a34009800e545c3c3865b1212242c69a95c50006222c92a85b10c265b244e987492a0e02d2000c441000e0034005800900020194076804f00c6014c04883ed04b201b41dd83b90c7618940fd83ef007e18340b780f5033609e401a81170866011c43980670d0a1c8a000c44100460d2c4e4842107fa0ffc078800107de469c11e4001800e0d2c03c80510e261fd446b8135026e5adc077854d0a9614fc38880011a2a3464457400988820484026800908420fbc0784009888204840268f890012001c0278063012201b41f7803f076e1ecc00c87a9216a0be4b3840198f4226ec183944d00860262005c00d0882579c0058241009a09640e88b951236579c220834b07da01744e4823d00f2014438986fb0fea04d407792ad003225448e7404d8482001c1a580f713920fb401c823d2a4a01e438980ef03c9002e006834b2bce11041f691a1000e002c01c81d107de092412193ef00120c3c58f82388017579c5ca891b00e6013c0488053077601b4009804d01ea00f4ba080350f52465ca8d919100160cd435f82fb05f207e402b400d88820d2c05180932bce00341f684710072014c8d081c910a2073c13791ce812716247af400d81460d2c22095e7172a246c1f680230126195c12c8cfd01da2724210823d03a22144078800d28962abc137820b17bd024e8b68b95028a024cae6926b001a03cc7b140a3a10a422c5ca95cd0b622ca40518247006614948bd8fb70479028e845844128522acc35e95e4804f066c04a4023804e00cc01180a1a53a00a2011c34b0046322c012402380aa48644e48028800b0014011409f800a042204cc0052921025600281bc810700140414069800a03ea022c0050a6d00ce00288d880630014080402b800a028a014c0050ef5009e00280292432009c3bd402986a2009400288a3106e01843bd402786a25dfc45180ed004b00144084021800a009401082590b5210340cd85950445009600285a70042092440880250ef6001464580a2804b00142d48187081900862ca8144803f545c076401b955a016200ac78701d9004e31c863b0089004601b8072801b0f9403c800c800b0f240188005003611840038021060e0c4400540058792001400380310052007c69280d900221f8401287a9239e4fcc00a80270026127c4ae88b7005610ac0fd825880570f240128029000e00c43d4800500224fcc00a87e1002616a4a2e402580660f2401880110fc2009400280291a721b14015929912360e1a015c3c9006200443f08025000a00cc69c86c30d8e001c00f80d91a4a00544ae802b07361da2019c3c9000a001c018852f00660d12008c025000a004435d806922da34e2034c3c9004a00c43d48981091d004600380310792007c06c80051a4a009401480110ad614bc99c852d1a721af43608069004e02445ca834f012a168408c8a0b1392232204ac00506f20f2400380310a7228a47d68fd320b901a6b7a8ae3139d00ce00a856a806300c400d8032802f0fdc00b404b80d2012a047c179009502263ca804a810f0fdc44040838986012a03fcbb3009501f6145804a80e73b5402540718f9e012a036d079009501ae20f804a80cf436c0254065ad6a012a031c4510095018691d804a80bf38dc025405da75a012a02ad25f0095014e225804a809f1e3c025404d843a012a024c21b0095011620d804a80830dbc025403f86e6012a01dc371009500de22f804a806700a406b8b9500120d3c32b906c8063035c014807d00622e54b7086571ad500c61e480310066195c06b8625000e000c2b8852f0c6e00a4012800508ba34e43b988f3012a0114b484033800e000c231403181ae129c014c4a5005100860108302805b001c1aa40298792001c06f8355003f15cc01083088017002c0148001061e0084013400b80520004187802d0006008400589ab07161aac3579125060e468cb19400b805200041878031005a0d540018021003e1034005891b0d4a54c42e2912525e21b4435e909d00da08dc08b80a7016602bc3ee8306803f246c0148001061e00b41aa80030042043408981150336196432d949104b20c1ca6687a1037a579c49796328017002c9374001806600c4016802906aa000c010801f067a0ac417782ed009600dca55800100760a445d0403b9d0a046c70f4037a4de42448538fdb1196347c85283f915c241dc01786552332) (ReplayFast.packedGroup 5 0x4ce2009c009005900465ca80050006168c1a6906280130004001c003253a0212001c00500121eb400a80970006092400b80870192004411685f50be617ac0db801f042a03bcb2480b70c4a031c3c3864d29f61ec443d89071af216c40cd84b52cb2148c31e85330a6a01144c1869107e22ee2008c0090006005404b80c9104e243cab84003800a007c2d387ad0022234c00180e31715000e0028011114221ec4778007002a025c312865b00061d9c2d891e50c2e0f743ba87df0e925eb45dc4011800a00243c38dbd127255c400d80b68013004c01180210022001c01780032f5a013c5cc81a50b8a024400f81110012027a008c01300462ee43b380c70c4a0014322804f000e072401b807d002201b4078803b2a9a00f43a888150405008e00a80968027005404b8005000e024449685a70c4a072401b807d0022004c078803f004610e41409215216a1d445dc4023800a013c00380910b4e031c219806b0f52195c1379033214a22cc8ba80c2803f005404b8625125a016c32d81db079602da00ac0050f5a008c01280e3016e149400a84d10c0245248fa890b000e186c3b3952d25de4cd4027862d088217dc03681bb0106012402c4015800a007c01187ad004a038c05b802900561d9c29281d501fa047c12c8015004d00ae00285250cb203f448d4029800a186c01280b70a4a1eb40718023010201dc00f86570caa001c07e8095005218a43c287830f0e00ac37d83d10f421cb496b926b215a235426b88850186153c42f869b118500ae3c38781000e1d9c3d487490eea23bc47b8dbd24aa1ed43998441067e017c0488acc805300143b380279272077a012c02507962f642d84025804e007c0ea802504b204542359400804b009c00f824d020e0164012858e804f1c440028023003e009c02c824d002a4bbc484888b10fe470c01485b100f63e3c7948e9d177100a60138059002a4bbc484887f022a007c1268023005218fc25f4029896a163403d84d11cb1009e3b3801f03aa08a40dd8259020e0f2c0128b890969009631f81bb257e012a011c005018e007c0ea85950b4e168c034824d1236066c02c81bb000e00643b392bf009e008c31f8533020e1644170802501e2023ca938af928122ee2012c04f000e1aec69c8067011e01042194023800a168c2d38595020e12d2010c0050b46247c034401f803e01640dd92bf000a00dc0ea800700c6024407b876701e2549c5dc81110c3a4494a048003013e4704a8c401f955a007a005c105001618fc1e584070371007e07687870f5a038c05b80052a4a03bc33291f512164bba005c3cb020a2fdc0dc40058056001401080010016)) (q (ReplayFast.packedGroup 4 0x9c078800700164a7400180e701ed001600a800d001e0004003800501ee5b1c01081832f7d001600280110012001c00980f10032013c0488037013a01c2007c003253a002c3fd40038016003c0148905003e000a00ac61b000100361f5800080130024008865880130034004811e8023246c006c00f001600040068767149223bc4458899120a0054aa9400f801200aa006c009000e00341aa8011172a195c012400d80160024000801b07d600343fd81bb005e0f2c00e88c8801700240c9400583aa0006007800104aa0024002824d00b608f4005801b002d003e0008009125a001403a8009125a59e41e5805b0c4a1fec0ed89048007008c001400180120004312802b00590006007800900020f2c016892d000e0024092402d801e006c002802c8003006c00280090002196c496802d847a005e1238023033d003e002800900b624b4014823c800b002404580090f8a003c1198a0b07a21e241e387bb0e221bec9bf8749003600143968a8711ae18743ae801680570f2c0004003a2f6000a014cc8b000500168be8004804f41ec0024025917a000a011c525000900862218002803f1664002401b8b46001200cc4210005005622380028003000c0008015005a004200bc0f1000a000c2d183df0efd005608384b5092e0064170951b04de) (ReplayFast.packedGroup 0 0x253a000c0008005015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41943 : (runProg 6 (evenMask 217) (s41943,get4 s41943 0) p41943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6633 := (m.poolC false [33, 51] [40] 0 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6635 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h78 h84 h87 h91 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s41943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7552 u52 52),(R u1 Z3 1)⟩,⟨Z612,Z4652,Z612,Z612⟩,⟨(R u30 Z1471 30),(R Z5966 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2232 107),(R Z6928 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z163,Z3656,Z7755,Z163⟩,⟨Z936,(R Z4912 u78 78),Z936,Z936⟩,⟨Z1658,(R Z6250 u16 16),Z1658,Z1658⟩,⟨(R u113 Z2513 113),Z7076,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,⟨(R Z1143 u94 94),(R Z5139 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1873,Z6554,Z1873,Z1873⟩,⟨(R u126 Z2768 126),(R Z7296 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z455,(R Z4166 u78 78),Z455,Z455⟩,⟨(R u30 Z1313 30),Z5463,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2022,Z6800,Z2022,Z2022⟩,⟨Z3105,(R (R Z7387 u16 16) u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,Z7591,(R u65 Z28 65)⟩,⟨(R Z665 u78 78),(R Z4757 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1520 30),Z6014,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2272 107),(R Z6954 u52 52),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3707,(R (R Z7826 u52 52) u64 64),(R u1 Z200 1)⟩,⟨(R (R u20 Z1014 20) u52 52),Z4960,(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6322,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7174 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z359,Z3999,Z359,Z359⟩,⟨(R u87 Z1186 87),(R Z5171 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1889,Z6658,Z1889,Z1889⟩,⟨(R u87 Z2833 87),(R Z7316 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z495,Z4228,Z495,Z495⟩,⟨Z1343,Z5600,Z1343,Z1343⟩,⟨(R u56 Z2059 56),Z6829,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u126 Z3195 126),(R Z7418 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3515,(R Z7632 u64 64),(R u1 Z45 1)⟩,⟨(R Z774 u111 111),Z4805,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1572,Z6089,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z6977 u52 52),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z261,Z3763,Z261,Z261⟩,⟨Z1095,Z5014,Z1095,Z1095⟩,⟨Z1775,Z6402,Z1775,Z1775⟩,⟨(R u113 Z2605 113),Z7196,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z384,Z4054,Z384,Z384⟩,⟨(R u20 Z1212 20),Z5240,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1955,Z6725,Z1955,Z1955⟩,⟨(R u113 Z2928 113),(R Z7337 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z530 43),Z4514,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1393 91),Z5709,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6869 u52 52),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3262 u111 111),Z7442,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,Z7669,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4858,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u91 Z1610 91),Z6178,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u112 (R Z2486 u111 111) 112),Z7023,(R u112 (R Z2486 u111 111) 112),(R u112 (R Z2486 u111 111) 112)⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨Z1111,(R Z5089 u78 78),Z1111,Z1111⟩,⟨(R u107 Z1827 107),Z6478,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),(R Z7247 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z400,(R Z4130 u78 78),Z400,Z400⟩,⟨(R Z1276 u27 27),Z5286,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z1979,(R Z6767 u16 16),Z1979,Z1979⟩,⟨(R Z2996 u124 124),(R Z7358 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z589,Z4556,Z589,Z589⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5755,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R Z2204 u110 110),(R Z6900 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3337,(R Z7478 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R Z7559 u52 52),(R u1 Z9 1)⟩,⟨Z616,(R Z4733 u78 78),Z616,Z616⟩,⟨Z1492,Z5982,Z1492,Z1492⟩,⟨(R u107 Z2239 107),Z6932,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z178,Z3671,(R Z7760 u52 52),Z178⟩,⟨(R u87 Z981 87),(R Z4920 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1668,(R Z6270 u16 16),Z1668,Z1668⟩,⟨(R u113 Z2517 113),Z7112,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3883,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1147 u94 94),(R Z5147 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1877,Z6606,Z1877,Z1877⟩,⟨(R u126 Z2778 126),(R Z7303 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z469,Z4193,Z469,Z469⟩,⟨(R u30 Z1318 30),Z5467,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2038,Z6806,Z2038,Z2038⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R (R Z7391 u16 16) u52 52) u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R Z7607 u52 52),(R u65 Z32 65)⟩,⟨Z724,(R Z4762 u78 78),Z724,Z724⟩,⟨(R u30 Z1525 30),(R Z6038 u16 16),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2300 45),Z6963,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3713,(R Z7835 u52 52),(R u65 Z225 65)⟩,⟨(R Z1064 u23 23),Z4982,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1731,Z6338,Z1731,Z1731⟩,⟨(R u113 Z2553 113),(R Z7178 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z366,Z4008,Z366,Z366⟩,⟨(R u87 Z1190 87),Z5209,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z1905 45),(R Z6677 u52 52),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u56 Z2850 56),(R Z7321 u16 16),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z505,Z4328,Z505,Z505⟩,⟨Z1353,Z5608,Z1353,Z1353⟩,⟨(R u56 Z2068 56),Z6841,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7424,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,Z7646,(R u65 Z65 65)⟩,⟨(R u112 Z810 112),Z4827,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1588,Z6102,Z1588,Z1588⟩,⟨(R u45 Z2338 45),(R Z6981 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z268,Z3810,Z268,Z268⟩,⟨Z1099,Z5030,Z1099,Z1099⟩,⟨Z1779,Z6422,Z1779,Z1779⟩,⟨(R u113 Z2616 113),(R Z7214 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z388,Z4070,Z388,Z388⟩,⟨(R u56 Z1217 56),Z5259,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1961,(R Z6732 u16 16),Z1961,Z1961⟩,⟨Z2946,(R Z7341 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4520,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1398 91),Z5717,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6873 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u112 Z3300 112),Z7449,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R Z7678 u52 52),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4862,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z6194,Z1614,Z1614⟩,⟨(R u49 Z2494 49),(R Z7027 u52 52),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3848,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1115 30),(R Z5094 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1837,Z6494,Z1837,Z1837⟩,⟨(R u113 Z2712 113),(R Z7267 u52 52),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z404,(R Z4145 u78 78),Z404,Z404⟩,⟨(R u91 Z1283 91),Z5432,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z1988,(R Z6773 u16 16),Z1988,Z1988⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7370 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z593,Z4562,Z593,Z593⟩,⟨(R u60 Z1432 60),Z5767,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2213 43),Z6911,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3375,(R (R Z7482 u52 52) u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7572,(R u65 Z20 65)⟩,⟨(R u45 Z627 45),Z4741,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1509,Z5990,Z1509,Z1509⟩,⟨(R u43 Z2244 43),Z6938,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z188 u84 84),Z3677,(R Z7803 u52 52),(R Z188 u84 84)⟩,⟨(R u20 Z992 20),Z4927,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1672 u94 94),(R Z6282 u16 16),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2521 113),(R Z7136 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z344,Z3976,Z344,Z344⟩,⟨(R u87 Z1178 87),(R Z5151 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1881,Z6622,Z1881,Z1881⟩,⟨Z2787,(R Z7307 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z477,Z4202,Z477,Z477⟩,⟨(R u30 Z1324 30),Z5475,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2047 u111 111),Z6814,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u109 Z3143 109),Z7405,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R Z7617 u64 64),(R u1 Z37 1)⟩,⟨(R Z749 u16 16),Z4773,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1533 30),Z6054,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2310 45),Z6967,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R (R Z7845 u52 52) u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1070 87),Z5002,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1756,Z6362,Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R Z7184 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z376,Z4012,Z376,Z376⟩,⟨(R u87 Z1194 87),Z5214,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 Z1925 109),Z6694,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7327 u16 16) u52 52),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z509,Z4426,Z509,Z509⟩,⟨(R Z1358 u94 94),Z5616,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u112 Z2080 112),Z6845,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R Z3234 u64 64),Z7430,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3555,(R Z7651 u64 64),(R u65 Z69 65)⟩,⟨Z820,Z4831,Z820,Z820⟩,⟨Z1602,Z6118,Z1602,Z1602⟩,⟨(R u112 Z2478 112),Z6997,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z272,Z3823,Z272,Z272⟩,⟨(R u30 Z1103 30),(R Z5060 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1784,Z6438,Z1784,Z1784⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7228,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z392,Z4084,Z392,Z392⟩,⟨(R u56 Z1221 56),Z5267,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1965,(R Z6747 u64 64),Z1965,Z1965⟩,⟨(R u60 Z2962 60),(R Z7347 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4528,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1407 91),Z5725,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2175,(R (R Z6877 u52 52) u64 64),Z2175,Z2175⟩,⟨Z3321,Z7464,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3635,(R Z7684 u64 64),Z141⟩,⟨Z908,Z4870,Z908,Z908⟩,⟨(R u87 Z1618 87),(R Z6214 u52 52),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),(R Z7033 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z302,Z3859,Z302,Z302⟩,⟨Z1127,(R Z5116 u78 78),Z1127,Z1127⟩,⟨(R Z1861 u52 52),(R Z6514 u52 52),(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R u113 Z2719 113),(R Z7282 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4149 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1292 91),Z5436,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R Z1994 u110 110),(R (R Z6778 u16 16) u64 64),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7375 u16 16),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z599,Z4568,Z599,Z599⟩,⟨(R u91 Z1445 91),Z5789,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2222 43),(R Z6918 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3392,Z7506,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z7576,(R u65 Z24 65)⟩,⟨(R u109 Z659 109),Z4750,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1515 u94 94),Z6005,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2251 43),Z6943,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z192 u84 84),Z3683,(R Z7816 u64 64),(R Z192 u84 84)⟩,⟨(R u20 Z1000 20),Z4956,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1676,Z6302,Z1676,Z1676⟩,⟨(R u49 Z2529 49),(R (R Z7166 u52 52) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,⟨(R u87 Z1182 87),(R Z5159 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1885,(R Z6635 u52 52),Z1885,Z1885⟩,⟨(R u87 Z2828 87),(R Z7312 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z484,Z4214,Z484,Z484⟩,⟨Z1336,Z5493,Z1336,Z1336⟩,⟨(R u56 Z2052 56),Z6823,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u109 Z3151 109),Z7411,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R Z7623 u52 52),(R u1 Z41 1)⟩,⟨Z758,Z4800,Z758,Z758⟩,⟨(R (R u30 Z1542 30) u62 62),Z6074,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u109 Z2323 109),Z6972,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z244,Z3738,Z244,Z244⟩,⟨Z1077,Z5006,Z1077,Z1077⟩,⟨Z1771,Z6386,Z1771,Z1771⟩,⟨(R u49 Z2588 49),Z7190,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z380,Z4028,Z380,Z380⟩,⟨(R u87 Z1198 87),Z5236,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1943,Z6716,Z1943,Z1943⟩,⟨(R u49 Z2902 49),(R Z7332 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z516 43),Z4444,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1389 91),Z5631,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2088,(R Z6858 u52 52),Z2088,Z2088⟩,⟨Z3239,Z7436,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z88,Z3561,Z7664,Z88⟩,⟨(R Z824 u78 78),Z4850,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u87 Z1606 87),(R Z6150 u52 52),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z7015 u64 64),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨Z283,Z3829,Z283,Z283⟩,⟨Z1107,(R Z5065 u78 78),Z1107,Z1107⟩,⟨Z1807,Z6454,Z1807,Z1807⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7238,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z396,Z4100,Z396,Z396⟩,⟨Z1241,Z5271,Z1241,Z1241⟩,⟨Z1972,(R Z6763 u64 64),Z1972,Z1972⟩,⟨(R u126 Z2989 126),(R Z7351 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z579,Z4552,Z579,Z579⟩,⟨(R u91 Z1411 91),Z5737,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2197,Z6889,Z2197,Z2197⟩,⟨Z3326,(R Z7473 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3649,(R Z7732 u64 64),(R u20 Z158 20)⟩,⟨(R Z931 u84 84),(R Z4906 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u30 Z1636 30),(R Z6234 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2509 113),(R Z7058 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3863,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1134,(R Z5120 u78 78),Z1134,Z1134⟩,⟨Z1866,Z6538,Z1866,Z1866⟩,⟨Z2731,(R Z7292 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,Z5455,Z1307,Z1307⟩,⟨Z2017,Z6787,Z2017,Z2017⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7383 u16 16) u52 52),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z607,Z4620,Z607,Z607⟩,⟨(R u30 Z1467 30),Z5827,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2226 107),(R Z6922 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3399,Z7525,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,Z7554,(R u1 Z4 1)⟩,⟨Z613,Z4672,Z613,Z613⟩,⟨(R u30 Z1474 30),Z5970,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2233 107),(R Z6929 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z172,Z3660,Z7756,Z172⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4913 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1659,(R Z6254 u16 16),Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R Z7081 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3880,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1144,(R Z5140 u78 78),Z1144,Z1144⟩,⟨Z1874,Z6558,Z1874,Z1874⟩,⟨(R u126 Z2769 126),(R Z7297 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z459,(R Z4168 u78 78),Z459,Z459⟩,⟨(R u30 Z1314 30),Z5464,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2032,(R Z6801 u52 52),Z2032,Z2032⟩,⟨(R u45 Z3117 45),(R (R Z7388 u16 16) u52 52),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,(R Z7592 u52 52),(R u65 Z29 65)⟩,⟨(R u30 Z677 30),(R Z4758 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1521 30),Z6022,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6958 u64 64),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3708,(R Z7829 u64 64),(R u1 Z201 1)⟩,⟨(R (R u20 Z1015 20) u52 52),Z4965,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6326,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7175 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,Z4000,Z360,Z360⟩,⟨(R u87 Z1187 87),(R Z5172 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1890,Z6662,Z1890,Z1890⟩,⟨(R Z2834 u120 120),(R Z7317 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z499,Z4232,Z499,Z499⟩,⟨Z1347,Z5601,Z1347,Z1347⟩,⟨(R u56 Z2061 56),Z6833,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7419,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,Z7637,(R u65 Z62 65)⟩,⟨(R Z775 u111 111),Z4806,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1575,Z6090,Z1575,Z1575⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6978,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨Z262,Z3769,Z262,Z262⟩,⟨Z1096,Z5015,Z1096,Z1096⟩,⟨Z1776,Z6406,Z1776,Z1776⟩,⟨(R u113 Z2612 113),(R Z7197 u52 52),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z385,Z4056,Z385,Z385⟩,⟨(R u20 Z1213 20),Z5241,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1956,(R Z6726 u52 52),Z1956,Z1956⟩,⟨(R u113 Z2934 113),(R (R Z7338 u16 16) u52 52),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4515,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1394 91),Z5710,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6870,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z3263 u111 111),(R Z7443 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z7673 u52 52),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4859,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u91 Z1611 91),Z6182,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u49 Z2491 49),Z7024,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3842,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1112 30),(R Z5091 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z1828 107),Z6482,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),Z7251,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z401,(R Z4131 u78 78),Z401,Z401⟩,⟨(R Z1278 u27 27),Z5292,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z1981,(R Z6768 u16 16),Z1981,Z1981⟩,⟨Z2999,(R Z7359 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),Z4558,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1429 60),Z5760,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2205,(R Z6901 u16 16),Z2205,Z2205⟩,⟨Z3339,(R Z7479 u52 52),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R (R Z7560 u52 52) u64 64),(R u1 Z12 1)⟩,⟨Z617,Z4736,Z617,Z617⟩,⟨Z1504,Z5983,Z1504,Z1504⟩,⟨(R u107 Z2240 107),Z6933,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z180,Z3672,(R (R Z7762 u52 52) u64 64),Z180⟩,⟨(R u91 Z982 91),Z4922,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1669,(R (R Z6273 u16 16) u52 52),Z1669,Z1669⟩,⟨(R u113 Z2518 113),(R Z7117 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z341,Z3884,Z341,Z341⟩,⟨(R u87 Z1175 87),(R Z5148 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1878,(R Z6610 u52 52),Z1878,Z1878⟩,⟨Z2779,(R Z7304 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z471,Z4194,Z471,Z471⟩,⟨(R u30 Z1319 30),Z5472,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2043 u111 111),Z6808,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7392 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7611 u64 64),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),(R Z4767 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1527 30),Z6042,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2306 45),Z6964,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R (R Z7836 u52 52) u64 64),(R u65 Z226 65)⟩,⟨(R Z1065 u23 23),Z4984,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1742,(R Z6346 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2554 113),(R Z7180 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z369,Z4009,Z369,Z369⟩,⟨(R u87 Z1191 87),Z5211,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1913,(R Z6678 u52 52),Z1913,Z1913⟩,⟨(R u56 Z2856 56),(R Z7324 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4330,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1354 u94 94),Z5609,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2076,Z6842,Z2076,Z2076⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7427,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R Z7647 u52 52),(R u65 Z66 65)⟩,⟨Z811,Z4828,Z811,Z811⟩,⟨(R u91 Z1599 91),(R Z6106 u16 16),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6987 u52 52),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z269,Z3813,Z269,Z269⟩,⟨(R u30 Z1100 30),Z5036,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1780,Z6426,Z1780,Z1780⟩,⟨(R u113 Z2617 113),Z7215,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z389,Z4078,Z389,Z389⟩,⟨(R u20 Z1218 20),Z5260,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1962,Z6736,Z1962,Z1962⟩,⟨(R u60 Z2949 60),(R (R Z7342 u16 16) u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4522,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1399 91),Z5718,(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6874 u52 52),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7451,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z7679 u52 52),(R u65 Z126 65)⟩,⟨Z883,Z4867,Z883,Z883⟩,⟨(R u91 (R u87 Z1615 87) 91),Z6202,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u49 Z2495 49),(R Z7028 u52 52),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3849,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1122,(R Z5095 u78 78),Z1122,Z1122⟩,⟨Z1850,Z6502,Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z7272,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z405,(R Z4146 u78 78),Z405,Z405⟩,⟨(R u91 Z1284 91),Z5433,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R Z1990 u110 110),(R (R Z6774 u16 16) u52 52),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u107 Z3037 107),(R Z7371 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z594,Z4563,Z594,Z594⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5768,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u43 Z2214 43),(R Z6912 u52 52),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3376,(R Z7485 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7573 u52 52),(R u65 Z21 65)⟩,⟨(R u45 Z628 45),Z4742,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1510,Z5991,Z1510,Z1510⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6940,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z189,Z3679,Z7805,Z189⟩,⟨(R u20 Z994 20),Z4931,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1673 u94 94),(R Z6286 u16 16),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2522,(R Z7158 u52 52),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z345 87),(R Z3978 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1179 87),(R Z5156 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1882,Z6630,Z1882,Z1882⟩,⟨(R u56 Z2789 56),(R Z7308 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z478,Z4204,Z478,Z478⟩,⟨(R u30 Z1325 30),Z5480,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R Z2048 u111 111),(R Z6817 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u109 Z3145 109),(R Z7406 u52 52),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R Z7618 u52 52),(R u1 Z38 1)⟩,⟨Z752,Z4774,Z752,Z752⟩,⟨(R u30 Z1536 30),Z6058,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2311 45),Z6968,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R (R Z7847 u52 52) u64 64),(R u65 Z233 65)⟩,⟨(R u87 Z1071 87),Z5003,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1768,Z6374,Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R Z7185 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4016,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1195 87),Z5215,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z1930 109),(R Z6698 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z7328 u16 16),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4428,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1359 u94 94),Z5619,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2082,Z6846,Z2082,Z2082⟩,⟨(R Z3235 u64 64),Z7432,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3557,Z7661,(R u65 Z70 65)⟩,⟨(R u112 Z821 112),Z4832,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z6122,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u112 Z2479 112),(R Z7000 u64 64),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z273,Z3826,Z273,Z273⟩,⟨(R u30 Z1104 30),(R Z5062 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u43 Z1789 43),Z6442,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7232,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z393,Z4088,Z393,Z393⟩,⟨(R u87 Z1229 87),Z5268,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1967,(R Z6748 u16 16),Z1967,Z1967⟩,⟨(R Z2971 u62 62),(R (R Z7348 u16 16) u52 52),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4530,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1408 91),Z5726,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2176,(R Z6880 u64 64),Z2176,Z2176⟩,⟨Z3322,Z7468,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z146,Z3637,(R Z7692 u52 52),Z146⟩,⟨Z926,Z4876,Z926,Z926⟩,⟨Z1625,Z6218,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R Z7035 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z305,Z3860,Z305,Z305⟩,⟨Z1128,(R Z5117 u78 78),Z1128,Z1128⟩,⟨(R Z1862 u52 52),Z6518,(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u113 Z2720 113),(R Z7285 u52 52),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4150 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1293 91),Z5437,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R Z1995 u110 110),Z6780,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7377 u16 16),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z602,Z4586,Z602,Z602⟩,⟨Z1451,Z5790,Z1451,Z1451⟩,⟨(R u43 Z2223 43),(R Z6919 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3393,(R Z7507 u52 52),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7577 u64 64),(R u65 Z25 65)⟩,⟨(R u109 Z660 109),(R Z4751 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1516 u94 94),Z6006,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6945 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R Z193 u84 84),Z3684,(R Z7818 u52 52),(R Z193 u84 84)⟩,⟨(R u20 Z1001 20),Z4957,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1677 u94 94),Z6306,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2530 49),(R Z7169 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z354,Z3990,Z354,Z354⟩,⟨(R u87 Z1183 87),(R Z5164 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1886,Z6638,Z1886,Z1886⟩,⟨(R u87 Z2829 87),(R Z7313 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z485,Z4216,Z485,Z485⟩,⟨Z1337,Z5498,Z1337,Z1337⟩,⟨Z2053,(R Z6824 u52 52),Z2053,Z2053⟩,⟨(R u126 Z3185 126),Z7413,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,(R (R Z7626 u52 52) u64 64),(R u1 Z42 1)⟩,⟨Z761,Z4802,Z761,Z761⟩,⟨(R (R u30 Z1543 30) u62 62),Z6078,(R (R u30 Z1543 30) u62 62),(R (R u30 Z1543 30) u62 62)⟩,⟨(R u109 Z2324 109),Z6974,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨(R u87 Z1082 87),Z5011,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1772,Z6390,Z1772,Z1772⟩,⟨(R u113 Z2602 113),Z7191,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z381,Z4048,Z381,Z381⟩,⟨(R u87 Z1199 87),Z5237,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1949,Z6718,Z1949,Z1949⟩,⟨Z2916,(R Z7333 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u43 Z519 43),Z4466,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1390 91),Z5637,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2090 112),(R Z6862 u64 64),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R Z3258 u111 111),Z7438,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7666 u64 64),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4851,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1607 87),Z6158,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R Z7017 u52 52),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1108,(R Z5066 u78 78),Z1108,Z1108⟩,⟨(R u107 Z1815 107),Z6466,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2681,Z7240,Z2681,Z2681⟩⟩,⟨⟨Z397,Z4118,Z397,Z397⟩,⟨(R (R Z1253 u84 84) u120 120),Z5276,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1973,(R Z6764 u16 16),Z1973,Z1973⟩,⟨(R u126 Z2990 126),(R Z7354 u16 16),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4553,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1412 91),Z5742,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2201,Z6895,Z2201,Z2201⟩,⟨Z3327,(R Z7474 u52 52),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3652,Z7742,Z159⟩,⟨(R Z932 u84 84),(R Z4908 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6238 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7062 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z330,Z3864,Z330,Z330⟩,⟨Z1137,(R Z5121 u78 78),Z1137,Z1137⟩,⟨Z1867,Z6542,Z1867,Z1867⟩,⟨Z2734,(R Z7293 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),(R Z4160 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1308 30),Z5456,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2018,(R Z6788 u52 52),Z2018,Z2018⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z7384 u16 16),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨Z608,Z4626,Z608,Z608⟩,⟨(R u30 Z1468 30),Z5842,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2228 107),(R Z6925 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3401,(R Z7526 u52 52),Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R Z7557 u52 52),(R u1 Z5 1)⟩,⟨Z614,Z4690,Z614,Z614⟩,⟨(R u30 Z1475 30),Z5974,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2234 107),(R Z6930 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z174,Z3665,(R Z7758 u64 64),Z174⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4914 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1660,(R Z6262 u16 16),Z1660,Z1660⟩,⟨(R u113 Z2515 113),Z7089,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,⟨(R Z1145 u94 94),(R Z5141 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1875,Z6562,Z1875,Z1875⟩,⟨Z2770,(R Z7301 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z463,(R Z4186 u78 78),Z463,Z463⟩,⟨Z1316,Z5465,Z1316,Z1316⟩,⟨Z2034,Z6802,Z2034,Z2034⟩,⟨(R u45 Z3119 45),(R (R Z7389 u16 16) u52 52),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7593,(R u65 Z30 65)⟩,⟨(R u30 Z688 30),(R Z4759 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1522 30),(R Z6026 u64 64),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6959,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R Z7833 u52 52),(R u1 Z206 1)⟩,⟨Z1042,Z4980,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6330 u52 52),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7176 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z363,Z4006,Z363,Z363⟩,⟨(R u87 Z1188 87),(R Z5177 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z1892 45),Z6666,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2843 56),(R Z7318 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z500,Z4252,Z500,Z500⟩,⟨Z1348,Z5602,Z1348,Z1348⟩,⟨Z2062,(R Z6834 u52 52),Z2062,Z2062⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7420,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,Z7639,(R u65 Z63 65)⟩,⟨(R Z776 u111 111),Z4807,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1576,Z6094,Z1576,Z1576⟩,⟨(R u45 Z2334 45),Z6979,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z263,Z3773,Z263,Z263⟩,⟨(R u30 Z1097 30),Z5020,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1777,Z6410,Z1777,Z1777⟩,⟨(R u113 Z2613 113),Z7200,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5246,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z1959,Z6727,Z1959,Z1959⟩,⟨(R u113 Z2937 113),(R Z7339 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4516,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1395 91),Z5711,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6871,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u112 Z3293 112) 126),Z7447,(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7674,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4860,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1612 87),Z6186,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2492 49),Z7025,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3845,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1113 30),(R Z5092 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u107 Z1830 107),Z6486,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2700 49),(R Z7252 u52 52),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z402,(R Z4138 u78 78),Z402,Z402⟩,⟨Z1279,Z5297,Z1279,Z1279⟩,⟨Z1982,(R Z6769 u16 16),Z1982,Z1982⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7360 u16 16),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4560,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u20 Z1430 20),Z5761,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2206 u110 110),Z6904,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3353,(R Z7480 u52 52),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,Z7570,(R u1 Z18 1)⟩,⟨Z618,Z4738,Z618,Z618⟩,⟨Z1506,Z5986,Z1506,Z1506⟩,⟨(R (R u107 Z2241 107) u111 111),Z6934,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z182,Z3674,Z7763,Z182⟩,⟨(R u20 Z990 20),Z4924,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1670,(R (R Z6274 u16 16) u52 52),Z1670,Z1670⟩,⟨(R u113 Z2519 113),Z7131,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3885,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1176 87),(R Z5149 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1879,Z6614,Z1879,Z1879⟩,⟨(R u126 Z2780 126),(R Z7305 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z472,Z4195,Z472,Z472⟩,⟨(R u30 Z1320 30),Z5473,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2044 u111 111),Z6812,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7394 u16 16) u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R Z7613 u52 52),Z35⟩,⟨(R Z747 u16 16),Z4769,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1530 30),Z6046,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2307 45),Z6965,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,Z7840,(R u65 Z227 65)⟩,⟨Z1067,Z4985,Z1067,Z1067⟩,⟨Z1754,Z6350,Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z7182 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z372,Z4010,Z372,Z372⟩,⟨(R u87 Z1192 87),Z5212,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z1918 109),(R Z6682 u52 52),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z7325 u16 16),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4332,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1355 u94 94),Z5610,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u112 Z2077 112),(R Z6843 u52 52),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨Z3211,Z7428,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,Z7648,(R u65 Z67 65)⟩,⟨(R u112 Z812 112),Z4829,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R u87 Z1600 87),Z6110,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6995,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z270,Z3816,Z270,Z270⟩,⟨Z1101,Z5046,Z1101,Z1101⟩,⟨Z1781,(R Z6430 u52 52),Z1781,Z1781⟩,⟨Z2626,(R Z7222 u52 52),Z2626,Z2626⟩⟩,⟨⟨Z390,Z4080,Z390,Z390⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5261,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z1963,Z6738,Z1963,Z1963⟩,⟨(R u60 Z2950 60),(R Z7343 u16 16),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4524,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1400 91),Z5719,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2155,(R Z6875 u52 52),Z2155,Z2155⟩,⟨Z3317,(R Z7452 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R (R Z7681 u52 52) u64 64),(R u65 Z127 65)⟩,⟨(R u20 Z898 20),Z4868,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z6206,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u49 Z2496 49),(R Z7029 u52 52),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3854,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1124,(R Z5096 u78 78),Z1124,Z1124⟩,⟨(R Z1858 u52 52),Z6506,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u113 Z2714 113),(R Z7278 u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,(R Z4147 u78 78),Z406,Z406⟩,⟨Z1286,Z5434,Z1286,Z1286⟩,⟨(R Z1991 u110 110),(R Z6775 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7372 u16 16) u52 52),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z596,Z4564,Z596,Z596⟩,⟨(R u91 Z1440 91),Z5773,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u43 Z2216 43),Z6914,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3378,(R Z7487 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,Z7574,(R u65 Z22 65)⟩,⟨(R u45 Z634 45),Z4744,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1513 u94 94),Z5998,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2246 43),(R Z6941 u52 52),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z190 u84 84),Z3680,(R Z7808 u52 52),(R Z190 u84 84)⟩,⟨(R u20 Z995 20),Z4953,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1674 u94 94),Z6294,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2527 49),Z7160,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z346 87),(R Z3979 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1180 87),(R Z5157 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1883,(R Z6633 u52 52),Z1883,Z1883⟩,⟨(R u56 Z2792 56),(R Z7309 u16 16),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z480,Z4210,Z480,Z480⟩,⟨(R u30 Z1326 30),Z5482,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2049,Z6819,Z2049,Z2049⟩,⟨(R u109 Z3147 109),Z7407,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7619,(R u1 Z39 1)⟩,⟨Z753,Z4778,Z753,Z753⟩,⟨(R u30 Z1540 30),Z6062,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2312 45),Z6969,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R (R Z7848 u52 52) u64 64),(R u65 Z237 65)⟩,⟨(R u87 Z1072 87),Z5004,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1769,Z6378,Z1769,Z1769⟩,⟨Z2574,(R Z7186 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R Z378 u16 16),Z4020,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1196 87),Z5216,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z1931 109),Z6713,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z7330 u16 16),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4430,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1387 91),Z5624,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2084 112),(R Z6847 u64 64),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R Z3236 u64 64),(R Z7433 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,(R Z7662 u52 52),(R u65 Z71 65)⟩,⟨(R u112 Z822 112),Z4837,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u91 Z1604 91),Z6126,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u112 Z2480 112),(R Z7011 u52 52),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z276,Z3827,Z276,Z276⟩,⟨Z1105,(R Z5063 u78 78),Z1105,Z1105⟩,⟨(R u43 Z1793 43),(R Z6446 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7234,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z394,Z4092,Z394,Z394⟩,⟨(R u87 Z1230 87),Z5269,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1969,Z6754,Z1969,Z1969⟩,⟨(R u126 Z2978 126),(R Z7349 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z565,Z4532,Z565,Z565⟩,⟨(R u91 Z1409 91),Z5731,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2177,(R Z6885 u16 16),Z2177,Z2177⟩,⟨Z3324,(R Z7469 u52 52),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z152,Z3639,Z7695,Z152⟩,⟨Z927,Z4893,Z927,Z927⟩,⟨(R u30 Z1626 30),Z6222,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2507 113),(R Z7056 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨Z1131,(R Z5118 u78 78),Z1131,Z1131⟩,⟨(R Z1863 u52 52),Z6522,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u113 Z2725 113),(R (R Z7286 u52 52) u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z429,(R Z4151 u78 78),Z429,Z429⟩,⟨(R u91 Z1296 91),Z5442,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z1996,Z6781,Z1996,Z1996⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R Z7378 u16 16) u52 52),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z603,Z4588,Z603,Z603⟩,⟨(R (R Z1465 u84 84) u124 124),Z5806,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2224 43),(R Z6920 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3394,(R Z7511 u64 64),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7583 u52 52),(R u65 Z26 65)⟩,⟨(R u109 Z663 109),(R Z4753 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1517 u94 94),Z6007,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6947,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z194,Z3686,Z7819,Z194⟩,⟨(R u20 Z1003 20),Z4958,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6310,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7171 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z356,Z3992,Z356,Z356⟩,⟨(R u87 Z1184 87),(R Z5165 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1887,(R Z6650 u64 64),Z1887,Z1887⟩,⟨(R u87 Z2831 87),(R Z7314 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z488,Z4220,Z488,Z488⟩,⟨Z1341,Z5598,Z1341,Z1341⟩,⟨(R u56 Z2055 56),Z6825,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z3186 126),Z7416,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R Z7629 u64 64),(R u1 Z43 1)⟩,⟨(R Z772 u111 111),Z4803,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R u30 Z1544 30) u62 62),(R Z6082 u52 52),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2325 109),Z6975,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z249,Z3741,Z249,Z249⟩,⟨(R u87 Z1083 87),Z5012,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1773,Z6394,Z1773,Z1773⟩,⟨(R u113 Z2603 113),Z7192,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z382,(R Z4050 u78 78),Z382,Z382⟩,⟨(R u87 Z1200 87),Z5238,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1950,Z6719,Z1950,Z1950⟩,⟨(R u113 Z2921 113),(R Z7335 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4468,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1391 91),Z5642,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2093 112),Z6863,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R Z3260 u111 111),(R Z7439 u52 52),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3598,Z7667,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4852,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1608,(R Z6170 u16 16),Z1608,Z1608⟩,⟨(R u112 (R (R Z2484 u110 110) u111 111) 112),Z7018,(R u112 (R (R Z2484 u110 110) u111 111) 112),(R u112 (R (R Z2484 u110 110) u111 111) 112)⟩⟩,⟨⟨Z286,Z3831,Z286,Z286⟩,⟨(R u30 Z1109 30),(R Z5067 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u107 Z1818 107),Z6470,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2682 49),Z7242,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z398,Z4120,Z398,Z398⟩,⟨Z1254,Z5279,Z1254,Z1254⟩,⟨Z1975,(R Z6765 u16 16),Z1975,Z1975⟩,⟨(R u126 Z2991 126),(R Z7356 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4554,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1413,Z5753,Z1413,Z1413⟩,⟨(R Z2202 u110 110),(R Z6896 u52 52),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3328,Z7475,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3653,(R Z7743 u52 52),(R u20 Z160 20)⟩,⟨(R Z933 u84 84),(R Z4910 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1656,(R Z6242 u16 16),Z1656,Z1656⟩,⟨(R u113 Z2511 113),(R (R Z7063 u16 16) u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z331,Z3866,Z331,Z331⟩,⟨Z1140,(R Z5126 u78 78),Z1140,Z1140⟩,⟨Z1869,Z6546,Z1869,Z1869⟩,⟨(R u56 Z2750 56),(R Z7294 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4161 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,Z5457,Z1310,Z1310⟩,⟨Z2020,Z6789,Z2020,Z2020⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7385 u16 16),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z609,Z4628,Z609,Z609⟩,⟨(R u30 Z1469 30),Z5954,(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u107 Z2229 107),(R Z6926 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3412,Z7527,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R Z7558 u52 52),(R u1 Z8 1)⟩,⟨Z615,Z4692,Z615,Z615⟩,⟨Z1477,Z5978,Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z176,Z3670,(R Z7759 u52 52),Z176⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4915 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1661,(R Z6266 u16 16),Z1661,Z1661⟩,⟨(R u113 Z2516 113),Z7101,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3882,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1146 u94 94),(R Z5142 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1876,Z6602,Z1876,Z1876⟩,⟨(R u126 Z2777 126),(R (R Z7302 u16 16) u52 52),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z466,(R Z4188 u78 78),Z466,Z466⟩,⟨Z1317,Z5466,Z1317,Z1317⟩,⟨Z2035,(R Z6805 u64 64),Z2035,Z2035⟩,⟨(R u45 Z3121 45),(R (R Z7390 u16 16) u52 52),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R Z7596 u64 64),(R u65 Z31 65)⟩,⟨(R Z693 u16 16),(R Z4760 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1524 30),Z6034,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2277 107),Z6961,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R Z7834 u52 52),(R u65 Z221 65)⟩,⟨(R Z1063 u23 23),Z4981,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6334,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7177 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z365,Z4007,Z365,Z365⟩,⟨(R u87 Z1189 87),(R Z5182 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z1904 45),(R Z6674 u52 52),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2844 56),(R Z7320 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z501,Z4326,Z501,Z501⟩,⟨Z1349,Z5607,Z1349,Z1349⟩,⟨(R u56 Z2065 56),Z6840,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7422 u64 64),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,Z7640,(R u65 Z64 65)⟩,⟨Z808,Z4812,Z808,Z808⟩,⟨Z1582,(R Z6098 u64 64),Z1582,Z1582⟩,⟨(R u45 Z2336 45),Z6980,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z267,Z3774,Z267,Z267⟩,⟨Z1098,Z5023,Z1098,Z1098⟩,⟨Z1778,Z6418,Z1778,Z1778⟩,⟨(R u113 Z2614 113),(R Z7201 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z387,Z4064,Z387,Z387⟩,⟨(R u56 Z1216 56),Z5258,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1960,(R Z6730 u64 64),Z1960,Z1960⟩,⟨Z2942,(R Z7340 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z547 107),Z4518,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1397 91),Z5716,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6872,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z3294 126),(R Z7448 u52 52),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7676,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4861,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1613 87),Z6190,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2493 49),(R Z7026 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z296,Z3847,Z296,Z296⟩,⟨Z1114,(R Z5093 u78 78),Z1114,Z1114⟩,⟨Z1833,(R Z6490 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z7255,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z403,(R Z4140 u78 78),Z403,Z403⟩,⟨(R u91 Z1281 91),Z5302,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z1985,(R Z6771 u16 16),Z1985,Z1985⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7361 u16 16) u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z592,Z4561,Z592,Z592⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5762,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u43 Z2212 43),Z6905,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3372,(R Z7481 u52 52),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7571,(R u65 Z19 65)⟩,⟨(R u45 Z622 45),Z4740,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1507,Z5989,Z1507,Z1507⟩,⟨Z2242,Z6936,Z2242,Z2242⟩⟩,⟨⟨Z185,Z3675,(R Z7765 u64 64),Z185⟩,⟨(R u20 Z991 20),Z4926,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1671,(R Z6278 u16 16),Z1671,Z1671⟩,⟨(R u113 Z2520 113),(R Z7132 u52 52),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3886,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1177 87),(R Z5150 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1880,Z6618,Z1880,Z1880⟩,⟨(R Z2783 u120 120),(R (R Z7306 u16 16) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z475,Z4196,Z475,Z475⟩,⟨Z1322,Z5474,Z1322,Z1322⟩,⟨(R Z2046 u111 111),(R Z6813 u52 52),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7396 u16 16) u64 64),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z7614,(R u1 Z36 1)⟩,⟨(R Z748 u16 16),Z4771,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1531 30),Z6050,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2309 45),(R Z6966 u52 52),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3719,(R Z7843 u52 52),(R u65 Z231 65)⟩,⟨(R Z1068 u23 23),Z4990,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1755,Z6358,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R Z7183 u16 16) u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4011,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1193 87),Z5213,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z1924 109),(R (R Z6686 u52 52) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z7326 u16 16),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4366,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1356 u94 94),Z5611,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2079,Z6844,Z2079,Z2079⟩,⟨(R Z3232 u64 64),(R Z7429 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3553,Z7649,(R u65 Z68 65)⟩,⟨(R u112 Z813 112),Z4830,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1601,Z6114,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6996 u52 52),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z271,Z3817,Z271,Z271⟩,⟨Z1102,(R Z5058 u78 78),Z1102,Z1102⟩,⟨Z1782,Z6434,Z1782,Z1782⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7226 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z391,Z4082,Z391,Z391⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5262,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z1964,Z6742,Z1964,Z1964⟩,⟨(R u60 Z2960 60),(R Z7345 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4526,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1401 91),Z5724,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2173,(R Z6876 u52 52),Z2173,Z2173⟩,⟨Z3318,(R Z7463 u52 52),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7683,Z139⟩,⟨(R u20 Z899 20),Z4869,(R u20 Z899 20),(R u20 Z899 20)⟩,⟨(R u91 Z1617 91),Z6210,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2499 49),(R (R Z7030 u52 52) u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1125,(R Z5101 u78 78),Z1125,Z1125⟩,⟨(R Z1860 u52 52),Z6510,(R Z1860 u52 52),(R Z1860 u52 52)⟩,⟨(R u113 Z2718 113),Z7280,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4148 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,Z5435,Z1287,Z1287⟩,⟨(R Z1993 u110 110),(R Z6776 u16 16),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u107 Z3042 107),(R Z7374 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z597,Z4566,Z597,Z597⟩,⟨(R u91 Z1442 91),Z5778,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u43 Z2218 43),(R Z6917 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3380,(R Z7488 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,Z7575,(R u65 Z23 65)⟩,⟨(R u109 Z657 109),Z4745,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1514 u94 94),Z6002,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6942,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R Z191 u84 84),Z3682,(R (R Z7811 u52 52) u64 64),(R Z191 u84 84)⟩,⟨(R u20 Z997 20),Z4955,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1675 u94 94),Z6298,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2528 49),(R Z7164 u52 52),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z348,(R Z3980 u78 78),Z348,Z348⟩,⟨(R u87 Z1181 87),(R Z5158 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1884,(R Z6634 u52 52),Z1884,Z1884⟩,⟨(R u56 Z2795 56),(R Z7310 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z483,Z4212,Z483,Z483⟩,⟨Z1335,Z5487,Z1335,Z1335⟩,⟨Z2050,Z6821,Z2050,Z2050⟩,⟨(R u109 Z3150 109),(R Z7410 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z7622 u64 64),(R u1 Z40 1)⟩,⟨Z755,Z4783,Z755,Z755⟩,⟨(R (R u30 Z1541 30) u62 62),Z6070,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2322 109),(R Z6970 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,(R Z7850 u64 64),(R u65 Z239 65)⟩,⟨Z1076,Z5005,Z1076,Z1076⟩,⟨Z1770,(R Z6382 u52 52),Z1770,Z1770⟩,⟨Z2575,(R (R Z7187 u16 16) u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z379 u16 16),Z4026,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1197 87),Z5221,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1939,(R Z6715 u16 16),Z1939,Z1939⟩,⟨(R u49 Z2898 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨(R u91 Z1388 91),Z5626,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2086 112),Z6857,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z3237,Z7434,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z87,Z3560,Z7663,Z87⟩,⟨(R u112 Z823 112),Z4849,(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u91 Z1605 91),Z6130,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u112 Z2481 112),Z7012,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z277,Z3828,Z277,Z277⟩,⟨(R u30 Z1106 30),(R Z5064 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u43 Z1801 43),Z6450,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7237 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z395,Z4096,Z395,Z395⟩,⟨(R u87 Z1235 87),Z5270,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1970,Z6758,Z1970,Z1970⟩,⟨(R u126 Z2979 126),(R Z7350 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z573,Z4550,Z573,Z573⟩,⟨(R u91 Z1410 91),Z5732,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2178,Z6888,Z2178,Z2178⟩,⟨Z3325,Z7470,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z156,Z3641,(R Z7718 u52 52),Z156⟩,⟨(R Z930 u84 84),(R Z4904 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u30 Z1627 30),Z6226,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2508 113),(R Z7057 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z3862,Z328,Z328⟩,⟨Z1133,(R Z5119 u78 78),Z1133,Z1133⟩,⟨Z1864,Z6526,Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R Z7291 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4152 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1305,Z5454,Z1305,Z1305⟩,⟨Z2006,Z6783,Z2006,Z2006⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R Z7382 u16 16) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z605,Z4592,Z605,Z605⟩,⟨Z1466,Z5817,Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z6921 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3395,(R Z7517 u52 52),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7587 u64 64),(R u65 Z27 65)⟩,⟨(R u109 Z664 109),(R Z4755 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1518,(R Z6010 u52 52),Z1518,Z1518⟩,⟨(R u107 Z2270 107),Z6953,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3688,(R Z7823 u52 52),(R u1 Z195 1)⟩,⟨(R u20 Z1006 20),Z4959,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6318,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7173 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z3998,Z357,Z357⟩,⟨(R u87 Z1185 87),(R Z5166 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1888,(R Z6654 u52 52),Z1888,Z1888⟩,⟨(R u87 Z2832 87),(R (R Z7315 u16 16) u52 52),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z489,Z4224,Z489,Z489⟩,⟨Z1342,Z5599,Z1342,Z1342⟩,⟨Z2056,(R Z6828 u64 64),Z2056,Z2056⟩,⟨(R u126 Z3189 126),Z7417,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R Z7631 u64 64),(R u1 Z44 1)⟩,⟨(R Z773 u111 111),Z4804,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R u30 Z1545 30) u62 62),Z6086,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2326 109),Z6976,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z258,Z3756,Z258,Z258⟩,⟨Z1093,Z5013,Z1093,Z1093⟩,⟨Z1774,(R Z6398 u64 64),Z1774,Z1774⟩,⟨(R u113 Z2604 113),Z7194,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z383,(R Z4052 u78 78),Z383,Z383⟩,⟨Z1201,Z5239,Z1201,Z1201⟩,⟨Z1953,Z6721,Z1953,Z1953⟩,⟨(R u113 Z2924 113),(R Z7336 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4513,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1392 91),Z5708,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2098 u120 120),(R Z6864 u52 52),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z3261 u111 111),Z7441,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3601,(R Z7668 u52 52),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4853,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6174,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u112 (R (R Z2485 u110 110) u111 111) 112),(R Z7022 u52 52),(R u112 (R (R Z2485 u110 110) u111 111) 112),(R u112 (R (R Z2485 u110 110) u111 111) 112)⟩⟩,⟨⟨Z289,Z3832,Z289,Z289⟩,⟨(R u30 Z1110 30),(R Z5072 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u107 Z1819 107),(R Z6474 u52 52),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2687 49),Z7246,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z399,(R Z4124 u78 78),Z399,Z399⟩,⟨(R Z1275 u27 27),Z5284,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z1976,(R Z6766 u16 16),Z1976,Z1976⟩,⟨Z2992,(R (R Z7357 u16 16) u52 52),Z2992,Z2992⟩⟩,⟨⟨(R Z588 u16 16),Z4555,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1426 60),Z5754,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2203 u110 110),Z6898,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3335,Z7476,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3654,(R Z7754 u52 52),(R u20 Z161 20)⟩,⟨Z934,(R Z4911 u78 78),Z934,Z934⟩,⟨Z1657,(R Z6246 u16 16),Z1657,Z1657⟩,⟨(R u113 Z2512 113),(R Z7065 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3868,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1142 u94 94),(R Z5138 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1870,(R Z6550 u52 52),Z1870,Z1870⟩,⟨(R Z2759 u62 62),(R Z7295 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4164 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1312 30),Z5458,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2021,(R Z6792 u64 64),Z2021,Z2021⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7386 u16 16),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z610,Z4648,Z610,Z610⟩,⟨(R u30 Z1470 30),Z5962,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2230 107),(R (R Z6927 u16 16) u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3415,(R Z7541 u52 52),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41943 ok41943)
