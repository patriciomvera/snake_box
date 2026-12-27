import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 7969822186296669536392) (lf 819734303461523472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228309023) (lf 100062001053750) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 1098979473678565390) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 954846692208443416) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 950340894765252622) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 936856485370658884) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 13087014940) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 8322285596) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556295) (lf 7674485120582419595272) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846348531) (lf 1044936280029069354) (lf 16846348531) (lf 16846348531))) (node (node (lf 15944596496389) (lf 112155286831139) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412501) (lf 927833887450071080) (lf 64324987412501) (lf 64324987412501)) (node (lf 679959) (lf 101165808320524) (lf 679959) (lf 679959)) (node (lf 3350935) (lf 129755526299716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 1279072873654468620) (lf 711652306021744664) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1613893) (lf 954863184882860086) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 97866467393556) (lf 1876163) (lf 1876163))) (node (node (lf 92919001391241) (lf 13086703651) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035920284480454790) (lf 92363272028188) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443753096) (lf 1071972719723921428) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742795) (lf 11006246948) (lf 7315742795) (lf 7315742795))) (node (node (lf 113810124955783) (lf 954855485616971816) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228259879) (lf 7600869293167915466782) (lf 4228259879) (lf 4228259879)) (node (lf 1071970524325265550) (lf 8560027915313891016712) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 134706416615636) (lf 104465953177648) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117110136283269) (lf 109964249792584) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319140) (lf 819749694476828716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023575) (lf 9395634188) (lf 2023575) (lf 2023575)) (node (lf 3326229) (lf 8781695118660283990078) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 105014032031887) (lf 711652310450946072) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 8322285626) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 93469226172458) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 89620398735384) (lf 11476770955) (lf 11476770955)) (node (lf 92919941079177) (lf 100059450884124) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 14161330214) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 765703199339659302) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44533509398541) (lf 107214463778868) (lf 44533509398541) (lf 44533509398541)) (node (lf 11142112670088564097038) (lf 954849988058808350) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912858284177) (lf 855758700152225800) (lf 114912858284177) (lf 114912858284177)) (node (lf 206716105818216) (lf 1044949469739221040) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10268893331) (lf 711647907975233552) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 954857685445673004) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311240331416) (lf 747685508603494414) (lf 119311240331416) (lf 119311240331416)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 1368227) (lf 7822239225953552613400) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 954873078608461896) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 104465953980478) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932933) (lf 107214597963804) (lf 42333143932933) (lf 42333143932933)) (node (lf 3959775243) (lf 113254932676636) (lf 3959775243) (lf 3959775243)) (node (lf 114912724033677) (lf 14161674320) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958095) (lf 107763280150566) (lf 1958095) (lf 1958095))) (node (node (lf 720655664502898824) (lf 10939269178) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439284424723) (lf 7527082322370501181480) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762089264516544363790356) (lf 7231979435594699227144) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1711436585663037532) (lf 882809992917844030) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88520954929301) (lf 711647914283483152) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576115755) (lf 98962489475124) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728715) (lf 747675606690611214) (lf 1728715) (lf 1728715)) (lf 3506485)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 2080612379) (lf 954842291477364752) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 927841584031465526) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 127552879132686) (lf 794719) (lf 794719))) (node (node (lf 79791760605869320014209028) (lf 3473785) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8412526037914533249156) (lf 86865311154204) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906181) (lf 116010825924622) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258153) (lf 1062977066146562152) (lf 7047258153) (lf 7047258153))) (node (node (lf 1171471) (lf 89620801388574) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 756691605259616286) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 87970057420808) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 107763548586026) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 113260637044800) (lf 29139004465157) (lf 29139004465157)) (node (lf 1387172460461703188) (lf 7822338313941447966760) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 581655) (lf 1071944681640542220) (lf 581655) (lf 581655)) (node (lf 3293449) (lf 129756331606096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 83567178907672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 113254932676666) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 134150351650836) (lf 1892547) (lf 1892547))) (node (node (lf 6198790635083801870468) (lf 878301992559493136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 954855485616750620) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996939) (lf 12349341779) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 97867541135396) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394321764490) (lf 810742501865848876) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449600049) (lf 819741997492781086) (lf 7449600049) (lf 7449600049)) (node (lf 44535523155985) (lf 91268592222216) (lf 44535523155985) (lf 44535523155985)) (node (lf 134705476960436) (lf 134152767569968) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7822230218758660702340) (lf 113262784905294) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296204436) (lf 927836086473277484) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385289) (lf 1071933684510490636) (lf 5973385289) (lf 5973385289)) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 855771900802187406) (lf 756688306724732952) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5302181895) (lf 109957605818432) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 1062942981286101034) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 954870333587488792) (lf 13624270987) (lf 13624270987)) (node (lf 128104447402121) (lf 954863182198259740) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 679984) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 11140464678) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090457605750792) (lf 107214463828020) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 900806795214782494) (lf 4362477613) (lf 4362477613)) (node (lf 14027432081) (lf 1071931485487235080) (lf 14027432081) (lf 14027432081)) (node (lf 206715971502168) (lf 12349489202) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10671546515) (lf 79168729743376) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 819754092523339828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 882793497424855054) (lf 761883) (lf 761883)) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 29140078370853) (lf 918817891968040984) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 954876377143345230) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 129754721419372) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 10939269148) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128654404575394) (lf 918844280247222300) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306960629957) (lf 16376291444) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958121) (lf 130853024677926) (lf 1958121) (lf 1958121))) (node (node (lf 936836693155233928) (lf 113262784528442) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100617462112403) (lf 819747495453573160) (lf 100617462112403) (lf 100617462112403)) (node (lf 134705007206549) (lf 720654015100207116) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023663) (lf 1071964475802632260) (lf 2023663) (lf 2023663))) (node (node (lf 88520954912905) (lf 756683910557270032) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957843482) (lf 7822338320538517733428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1663131) (lf 8707610878401625505806) (lf 1663131) (lf 1663131)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 2080595979) (lf 918813493921579024) (lf 2080595979) (lf 2080595979)) (node (lf 21475369008) (lf 7822320307239519846454) (lf 21475369008) (lf 21475369008)) (node (lf 12986944728738600517712) (lf 7674728318260832927758) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 3691307015) (lf 927828389891653660) (lf 3691307015) (lf 3691307015)) (node (lf 119311039013001) (lf 1071972719321268238) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257833) (lf 828753601907441700) (lf 15638257833) (lf 15638257833))) (node (node (lf 2080497675) (lf 86867861594142) (lf 2080497675) (lf 2080497675)) (node (lf 129753983303844) (lf 774706001218994206) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912858267791) (lf 1044923083607834632) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566549) (lf 130853293113386) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 116553870237760) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025331) (lf 810742494819418156) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777863) (lf 8707601870102859120652) (lf 1777863) (lf 1777863)) (node (lf 3293453) (lf 130857453863016) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 86441664369572064459407374) (lf 83569326391320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 109957605818426) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 11007164452) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399558) (lf 79171279937552) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727649128487) (lf 94561892663324) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 1310815) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 104464611000356) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 94562496806956) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449436199) (lf 819742001921966110) (lf 7449436199) (lf 7449436199)) (node (lf 53331750395977) (lf 93467615510536) (lf 53331750395977) (lf 53331750395977)) (node (lf 974903) (lf 15570108464) (lf 974903) (lf 974903))) (node (node (lf 1677910035) (lf 8322285603) (lf 1677910035) (lf 1677910035)) (node (lf 11437512784544503578646) (lf 900814488306450476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794713) (lf 107761535320076) (lf 794713) (lf 794713)) (lf 3473693))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 88521290481808) (lf 774702703086764056) (lf 88521290481808) (lf 88521290481808)) (node (lf 15503794375) (lf 112156629106752) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 107762877497392) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 89620801110044) (lf 1155085) (lf 1155085)) (node (lf 128105521160329) (lf 109955995090972) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114897932) (lf 14161428530) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 1062940778772693030) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 100066497396790) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477585) (lf 954849990743326750) (lf 4362477585) (lf 4362477585)) (node (lf 679955) (lf 1044936277747367944) (lf 679955) (lf 679955)) (node (lf 8389615675) (lf 134152364916786) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 927820693310242832) (lf 12282159239) (lf 12282159239)) (node (lf 101717107974297) (lf 927840484519788596) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007691) (lf 1098966279539032078) (lf 1007691) (lf 1007691)) (lf 3359023))) (node (node (node (lf 40133852209159) (lf 3342701) (lf 40133852209159) (lf 40133852209159)) (node (lf 88255274414894044026257412) (lf 83571205685272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135164195684672269221896) (lf 116007603929096) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 13154648132) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787531) (lf 112161125400604) (lf 112709673787531) (lf 112709673787531)) (node (lf 1417261) (lf 927853678659469340) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 720652915320127496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906709713) (lf 9003083055948826001446) (lf 15906709713) (lf 15906709713))) (node (node (lf 10403094675) (lf 116561319460922) (lf 10403094675) (lf 10403094675)) (node (lf 819754100241744018) (lf 900812289283145768) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9003002018649834406036) (lf 828740406157099020) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577847487) (lf 107764890763326) (lf 16577847487) (lf 16577847487))) (node (node (lf 119309428007061) (lf 774698309066784784) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592315) (lf 927840487606960180) (lf 4362592315) (lf 4362592315)) (node (lf 6510321749) (lf 9529851918) (lf 6510321749) (lf 6510321749)) (lf 3440955)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (node (lf 86871821664394) (lf 79173159223312) (lf 86871821664394) (lf 86871821664394)) (node (lf 614467) (lf 7822347328837284118582) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 8781695092272004923406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875314855) (lf 774711497837576220) (lf 127005875314855) (lf 127005875314855)) (node (lf 7969930299079227113608) (lf 14161182740) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638012073) (lf 765702099828031524) (lf 15638012073) (lf 15638012073))) (node (node (lf 113809185431691) (lf 107213658472488) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288686631) (lf 774706005648179230) (lf 3288686631) (lf 3288686631)) (node (lf 1071971074416656582) (lf 6125057697579801018376) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 68727329169461) (lf 8707746001783609655338) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283283) (lf 8322023459) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 7822230229749414133804) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023635) (lf 828755799320117260) (lf 2023635) (lf 2023635)) (node (lf 3522833) (lf 134156391448686) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 88521357582479) (lf 711652307900809240) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747289221) (lf 113256140750906) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 101166211137574) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 878294296514854936) (lf 2885787659) (lf 2885787659)) (node (lf 57727112224777) (lf 98959939239964) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 950363985986175012) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 107213927219244) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228177935) (lf 86869740568606) (lf 4228177935) (lf 4228177935)) (node (lf 12396576851988690042896) (lf 8560054936911655288840) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023607) (lf 936856480001851440) (lf 2023607) (lf 2023607))) (node (node (lf 2080563219) (lf 6346364587667236257808) (lf 2080563219) (lf 2080563219)) (node (lf 101717107957927) (lf 94564442964012) (lf 101717107957927) (lf 101717107957927)) (node (lf 729113) (lf 130851279847436) (lf 729113) (lf 729113)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 303139) (lf 810731500105793560) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 113258019799104) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 130852622024752) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559941) (lf 107213926793244) (lf 15944059559941) (lf 15944059559941)) (node (lf 1044936279962468488) (lf 6442926108) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 112713566560397) (lf 14161526846) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 936849888703545382) (lf 1958123) (lf 1958123))) (node (node (lf 88520417976457) (lf 100062001020963) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416572945) (lf 774711501327269928) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 127552476479496) (lf 1728659) (lf 1728659)) (node (lf 14020088513050675347548) (lf 15570763880) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10330573011789929414664) (lf 6641539514444890226704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717040857256) (lf 900818886352961588) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810643) (lf 7231862345302922264590) (lf 1810643) (lf 1810643)) (lf 3162419))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (node (lf 99517145063557) (lf 954846689523925016) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455614661) (lf 1071972718918615048) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 15973220462) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 116559171977244) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 113256140750876) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 720654014831771656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679219) (lf 1062942977795948586) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 13087014970) (lf 1220629) (lf 1220629)) (node (lf 1089971177395601554) (lf 92365419659304) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974937) (lf 8781289767206029213708) (lf 974937) (lf 974937)) (node (lf 3252619) (lf 130854635290686) (lf 3252619) (lf 3252619))) (node (node (lf 119309428007049) (lf 810727106085814288) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 100059853570102) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 12349194254) (lf 6241820749) (lf 6241820749)) (lf 3375425))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 7969822190145161576584) (lf 819734305340571664) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292319) (lf 100063880101942) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 104463134605326) (lf 8389369885) (lf 8389369885))) (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6641602578041397330052) (lf 83571205996568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 116009215311886) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274569) (lf 1062957274937262148) (lf 7047274569) (lf 7047274569))) (node (node (lf 918828891648401546) (lf 10939760668) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926672416781) (lf 6641584558137745408030) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028197523471) (lf 8781289765007005958152) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880243) (lf 1062950678538584106) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 112161125400640) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 954855485616947240) (lf 64324987297813) (lf 64324987297813)) (node (lf 778311) (lf 10738565132) (lf 778311) (lf 778311)) (node (lf 3178761) (lf 130855037943876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 10478164980977407000588) (lf 756688302966538264) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 100063880413238) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 12349243412) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 13086752803) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322021408760414342) (lf 900812289282998300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 116009618112550) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1044925280483147812) (lf 7315742763) (lf 7315742763))) (node (node (lf 711647915559436422) (lf 92365419733032) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288653839) (lf 7822230222052832739358) (lf 3288653839) (lf 3288653839)) (node (lf 1712209) (lf 6272640657369000624136) (lf 1712209) (lf 1712209)) (node (lf 134706416615604) (lf 114361557975088) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810731505810817156) (lf 112163273048140) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319124) (lf 819749696624312364) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108004269683425430) (lf 936825693676109836) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3375385) (lf 8781695121958818873412) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 105014031999119) (lf 711652312329994264) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 918844280247222336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 101166479573034) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 107212584779800) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402149) (lf 100059853537308) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 1071972720931880998) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 93469628776486) (lf 15906726093) (lf 15906726093))) (node (node (lf 44533509398537) (lf 98960341893155) (lf 44533509398537) (lf 44533509398537)) (node (lf 11142328850567661961254) (lf 86867861569566) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14027448465) (lf 882780298319101960) (lf 14027448465) (lf 14027448465)) (node (lf 206716105818200) (lf 1062977062656868400) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 10671562903) (lf 756683904920027152) (lf 10671562903) (lf 10671562903)) (node (lf 7010591510958326464662) (lf 954857687324721196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 87970460073998) (lf 761939) (lf 761939)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3260777) (lf 11208351879) (lf 11208351879)) (node (lf 1400995) (lf 819738701508034584) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 109959485063240) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 107764488863812) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 10939219996) (lf 42334217805837) (lf 42334217805837)) (node (lf 7181131819) (lf 116553870213148) (lf 7181131819) (lf 7181131819)) (node (lf 130306960662733) (lf 15570985064) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960233) (lf 114360350015526) (lf 16040960233) (lf 16040960233))) (node (node (lf 7674566190327676371080) (lf 13086752826) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 63225878470707) (lf 810740298346299432) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 7674701293364533772296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056439) (lf 936853188446388286) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929289) (lf 756683906128085008) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834533905444192282) (lf 98964368523316) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056403) (lf 828753600431046670) (lf 2056403) (lf 2056403)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 1946378251) (lf 79171280125968) (lf 1946378251) (lf 1946378251)) (node (lf 21475369022) (lf 954863182198341686) (lf 21475369022) (lf 21475369022)) (node (lf 778319) (lf 129751902421006) (lf 778319) (lf 778319))) (node (node (lf 84122371432583) (lf 3506553) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113556504708) (lf 86865713807388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 9530138638) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047028777) (lf 1071984265401319528) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080514063) (lf 107212987432990) (lf 2080514063) (lf 2080514063)) (node (lf 130303739125901) (lf 756691607138664478) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 101165808287752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566579) (lf 114360618450986) (lf 8389566579) (lf 8389566579))) (node (node (lf 46731190509573) (lf 113262784528448) (lf 46731190509573) (lf 46731190509573)) (node (lf 1387172460461588500) (lf 954855486422417448) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 974871) (lf 6272631652368769122316) (lf 974871) (lf 974871)) (node (lf 3326217) (lf 130855843250256) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 918817891967795224) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 116553870213178) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 747687708834709540) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 107212047859728) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 92365419511836) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 14161477792) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 12349374500) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394321764486) (lf 107213926907948) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449485327) (lf 819741997895434270) (lf 7449485327) (lf 7449485327)) (node (lf 53331750412361) (lf 7010510420318724866056) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 12751192112) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 116554675683363) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 954857684640153644) (lf 1499191) (lf 1499191)) (node (lf 729173) (lf 1062950676525318156) (lf 729173) (lf 729173)) (lf 3375389))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 855771900802154638) (lf 6641602569237720039448) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 6912794631) (lf 109959484866624) (lf 6912794631) (lf 6912794631)) (node (lf 6778560549) (lf 1071950180540858410) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 83569326448664) (lf 11476885643) (lf 11476885643)) (node (lf 101716168319113) (lf 100062001020956) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 1728560) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 855775192826642470) (lf 15906480301) (lf 15906480301))) (node (node (lf 10035389090457605734408) (lf 98962489499700) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 918821191845249054) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 97865662087176) (lf 14027399313) (lf 14027399313)) (node (lf 2056315) (lf 104465550524466) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 79169132396560) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 819754094670823476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 936836692953399310) (lf 680011) (lf 680011)) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88253503491431971867082756) (lf 927825091356999704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 113258019946574) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 130854233047150) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136398098442) (lf 4496818204) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053936882281627786) (lf 927851479636181020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793800333) (lf 950373883738456132) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927441) (lf 134151559610406) (lf 16040927441) (lf 16040927441))) (node (node (lf 936836693155217544) (lf 116553870164003) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 133602945179827) (lf 819747497601056808) (lf 133602945179827) (lf 133602945179827)) (node (lf 134704470204565) (lf 6051171644292049518604) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023615) (lf 1098986073566904388) (lf 2023615) (lf 2023615))) (node (node (lf 101715631349909) (lf 774698304637599760) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104749883086422042) (lf 918833286473154612) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056347) (lf 765690005200125966) (lf 2056347) (lf 2056347)) (lf 3506487)))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 1138823) (lf 1138823)) (node (lf 3959676955) (lf 927820693310537744) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 900819987475267638) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 8560172033800502018062) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 6912663591) (lf 954849988058529820) (lf 6912663591) (lf 6912663591)) (node (lf 128107132035209) (lf 950349691261059092) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 91270471270436) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080497671) (lf 107212987695134) (lf 2080497671) (lf 2080497671)) (node (lf 1062944631225090188) (lf 774706001621647390) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 113813078204559) (lf 1062937482117349384) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 134151828045866) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980840616371454885892) (lf 116561319460928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 99517816152213) (lf 810742495222071340) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023641) (lf 91268860657676) (lf 2023641) (lf 2023641)) (node (lf 3326221) (lf 134155988795496) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 88521357615255) (lf 83571205439512) (lf 88521357615255) (lf 88521357615255)) (node (lf 117111478853765) (lf 954875276826345530) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 936838893184614436) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399556) (lf 79171280199696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727112241161) (lf 94562295316508) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 114359947386960) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 107763145932836) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175854093) (lf 107213926957100) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228210703) (lf 86865714036766) (lf 4228210703) (lf 4228210703)) (node (lf 44535388905489) (lf 7010528434717234380808) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023667) (lf 15838576688) (lf 2023667) (lf 2023667))) (node (node (lf 2080579607) (lf 8322285635) (lf 2080579607) (lf 2080579607)) (node (lf 11437512780695877238806) (lf 918828887084367916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288921) (lf 114358605185036) (lf 6510288921) (lf 6510288921)) (lf 3490077))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 10805821592) (lf 774702705234247704) (lf 10805821592) (lf 10805821592)) (node (lf 13490512007) (lf 112158508154944) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 114359947362352) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559947) (lf 107212987154460) (lf 15944059559947) (lf 15944059559947)) (node (lf 828755251310133384) (lf 112155286781980) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724082885) (lf 1507411) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960527) (lf 1071947978161651750) (lf 7449960527) (lf 7449960527))) (node (node (lf 88520417992841) (lf 107214598045750) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737416605737) (lf 86869740879902) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 104462731952136) (lf 1745107) (lf 1745107)) (node (lf 8255266875) (lf 12752191550) (lf 8255266875) (lf 8255266875))) (node (node (lf 1253401) (lf 954842291477118992) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 954862082686664756) (lf 101717107875993) (lf 101717107875993)) (node (lf 614427) (lf 6125057700878335901710) (lf 614427) (lf 614427)) (lf 3211569))) (node (node (node (lf 13745036271621) (lf 3162479) (lf 13745036271621) (lf 13745036271621)) (node (lf 99517413531813) (lf 900803493190172696) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527523827993837576) (lf 9127485448) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 13959954512) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 112163272884252) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131685) (lf 954875276826345500) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 630578717843881992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941713) (lf 101166478655530) (lf 1941713) (lf 1941713))) (node (node (lf 12013707411) (lf 6442926115) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177462849698) (lf 918826688061063208) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 9002984002601856041108) (lf 78074720927756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 137455464202430) (lf 114361960628286) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 101715631349897) (lf 810727101656629264) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244511) (lf 954862083492184116) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 936826793187737614) (lf 6510321741) (lf 6510321741)) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 1279038238836817932) (lf 918813495263854608) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 927841585239539766) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 8781713106670514438158) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3506557) (lf 110510650499205) (lf 110510650499205)) (node (lf 127004935774343) (lf 810740295393411100) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560226109437932765320) (lf 950367283447365652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 93469494558756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365063) (lf 92363272028195) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228259883) (lf 810734798238023710) (lf 4228259883) (lf 4228259883)) (node (lf 936862535504150670) (lf 738665108900970504) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 112434676543674628493180980) (lf 8560226092389193351210) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 99516071190661) (lf 10939760704) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 810742497369554988) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728663) (lf 93467883945996) (lf 1728663) (lf 1728663)) (node (lf 3178773) (lf 7674728344649111994430) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 105014166282391) (lf 711652308303462424) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412670172896167502018) (lf 113258019799098) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 11141382182) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 810737553325326360) (lf 5033271307) (lf 5033271307)) (node (lf 57727649128457) (lf 98960341893148) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 1044951123033391140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792478797) (lf 130852890460196) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44533509398543) (lf 94568939749420) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449600039) (lf 900806791725056030) (lf 7449600039) (lf 7449600039)) (node (lf 114912858317001) (lf 8781415865796572561416) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781943) (lf 1044942872669356080) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080563207) (lf 684626312090026000) (lf 2080563207) (lf 2080563207)) (node (lf 105015777091751) (lf 94566322012204) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 8781532961585907662860) (lf 14564368585) (lf 14564368585)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 319523) (lf 810731502253277208) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 116554675683392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 134151156957232) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957921293) (lf 98966985670684) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044936279962452104) (lf 8321974300) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886871693) (lf 13154017348) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943823) (lf 1044936279760633894) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697043081) (lf 100062001127478) (lf 114908697043081) (lf 114908697043081)) (node (lf 11215908654132547092496) (lf 810740295796162600) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 129751499767816) (lf 1744981) (lf 1744981)) (node (lf 1711436586065756268) (lf 15839199340) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1261056275853262868) (lf 711647909854298128) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101717040857240) (lf 918833285130879028) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 7674584203072756809742) (lf 1810635) (lf 1810635)) (lf 3309875))) (node (node (node (lf 40134926016521) (lf 3277173) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229469349) (lf 83569326686232) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147973) (lf 116009215295500) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 16375873652) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 116561319460892) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403964965) (lf 113258019799068) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 639585917098639368) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896691) (lf 12349423658) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 13087244346) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 92367298707496) (lf 1482805) (lf 1482805)) (node (lf 729111) (lf 747685508469276684) (lf 729111) (lf 729111)) (node (lf 3260675) (lf 134153170223166) (lf 3260675) (lf 3260675))) (node (node (lf 6789122479188201341064) (lf 819734300911386640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341815) (lf 918834384642457654) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 855785093800116238) (lf 8389369941) (lf 8389369941)) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 7969822190145161560200) (lf 79169132642320) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819284126) (lf 900819985864589366) (lf 12819284126) (lf 12819284126)) (node (lf 14832804045) (lf 107761669537806) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8412526040113757855906) (lf 756691601501437980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 950349690858405902) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274537) (lf 1044949473497514064) (lf 7047274537) (lf 7047274537))) (node (node (lf 918828891447050372) (lf 13087244316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926403915789) (lf 756691602709479454) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 738678308946083848) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315699) (lf 1098979475557613610) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 112155286855744) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 92365419708456) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 974943) (lf 936836692819181580) (lf 974943) (lf 974943)) (node (lf 3211529) (lf 134153572876356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279072873654419468) (lf 819738698689249304) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681079912863791333380) (lf 109955995140154) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 104463537258516) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 878285499884830736) (lf 110512261177481) (lf 110512261177481)) (node (lf 1035927981061849222) (lf 918826688060915740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 10738098224) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1062939679261065252) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600770206283894702214) (lf 107213658783784) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449485351) (lf 810734800788160542) (lf 7449485351) (lf 7449485351)) (node (lf 44535523156041) (lf 747672308155727880) (lf 44535523156041) (lf 44535523156041)) (node (lf 134706416484532) (lf 127555697705008) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 954846693886673028) (lf 954876383787122766) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002839869819446395028) (lf 819749698503360556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 1044912086343614476) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 8781713156148537688168) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 720663361889681550) (lf 756688304174596120) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1630279) (lf 927851479636181056) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 11409817642) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403045515) (lf 918817891967852568) (lf 10403045515) (lf 10403045515)) (node (lf 101716168335497) (lf 918834384642424860) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 14161362986) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 9002776811174164250662) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389073414974177288) (lf 98966985769012) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11142328850567661928462) (lf 86869740617758) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14027432137) (lf 936823494652854280) (lf 14027432137) (lf 14027432137)) (node (lf 1693418338862825560) (lf 1071984262045827120) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10268893319) (lf 810727101253779472) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 94566322274348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 101165808336910) (lf 761931) (lf 761931)) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 819738703387082776) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 954875277631717452) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 114361558630480) (lf 7449944167) (lf 7449944167))) (node (node (lf 80999653353768227677749252) (lf 13086703644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498123) (lf 6442975260) (lf 129204227498123) (lf 129204227498123)) (node (lf 121510062301325) (lf 15839420524) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 127554489745446) (lf 1958125) (lf 1958125))) (node (node (lf 936828446616682632) (lf 109964249595962) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 92487031301390908245950482) (lf 810740300225347624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 8560145008904202862600) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056431) (lf 1062953978012991550) (lf 2056431) (lf 2056431))) (node (node (lf 101715631349911) (lf 756683906530738192) (lf 101715631349911) (lf 101715631349911)) (node (lf 11585104751532957909034) (lf 7822320306140008218676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728667) (lf 91268994875406) (lf 1728667) (lf 1728667)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 3959660571) (lf 79173159174160) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 100062001102902) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 130851414065166) (lf 778271) (lf 778271))) (node (node (lf 92918464454791) (lf 3539321) (lf 92918464454791) (lf 92918464454791)) (node (lf 1368103) (lf 900806791724777500) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 14161133582) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 1099009161700474990) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789811215) (lf 86867861331998) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739076749) (lf 6641602572536254922782) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 10738532360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679253) (lf 127554758180906) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801187861) (lf 116553870213155) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 954855488301465640) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038938879508502) (lf 738667307924226060) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3195149) (lf 134154378182736) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 927825091356753944) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 6442975290) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 765702107344224292) (lf 1990891) (lf 1990891))) (node (node (lf 7379454313395251101828) (lf 89619861864464) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112241189) (lf 92367298560028) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 1310803) (lf 5302214667) (lf 5302214667)) (node (lf 16846282987) (lf 1044936279626416164) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394254614662) (lf 94562295316515) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228210727) (lf 7822239229252087496734) (lf 4228210727) (lf 4228210727)) (node (lf 44535523123217) (lf 8560036922513145774088) (lf 44535523123217) (lf 44535523123217)) (node (lf 974963) (lf 13153894448) (lf 974963) (lf 974963))) (node (node (lf 954862087250813060) (lf 116554675683395) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437260579116744491030) (lf 94564442914860) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385241) (lf 1071957875780075532) (lf 5973385241) (lf 5973385241)) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 855771350710796430) (lf 6715389545532692463640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217785703672605851654) (lf 927853678659469376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304034852) (lf 12349341744) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 13624500363) (lf 83569326710808) (lf 13624500363) (lf 13624500363)) (node (lf 128105521160357) (lf 100063880069148) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 778288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 936839987327270950) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 100066497347638) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477609) (lf 918821193724297246) (lf 4362477609) (lf 4362477609)) (node (lf 941365585509941392) (lf 12349145096) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389615731) (lf 114361155321906) (lf 8389615731) (lf 8389615731))) (node (node (lf 10671546503) (lf 900799095143366672) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 98960341942324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 1044923084010487822) (lf 1007699) (lf 1007699)) (lf 3162407))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 88255274414894044227608610) (lf 954846689523875864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874249) (lf 116556554829908) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 134152767930484) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136398098436) (lf 13086752796) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1053936882281627786) (lf 109957605818396) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 1099005866588143720) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958097) (lf 8781695105466144456742) (lf 1958097) (lf 1958097))) (node (node (lf 1543675923) (lf 116559171977274) (lf 1543675923) (lf 1543675923)) (node (lf 133602810945683) (lf 819747499480105000) (lf 133602810945683) (lf 133602810945683)) (node (lf 9003002018649834406084) (lf 6124958620587021942796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1958079) (lf 1071971072872398928) (lf 1958079) (lf 1958079))) (node (node (lf 119307817394325) (lf 774698305040252944) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 918833288352202804) (lf 1564735) (lf 1564735)) (node (lf 1126020867216195738) (lf 93468018163726) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (node (lf 10671579283) (lf 954842291477413904) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 7822338321638029361206) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 8781532962685419290638) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (node (lf 88859811120682653817520134) (lf 86867861291036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906121) (lf 950350790772703252) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 8560036937906308562980) (lf 15638241481) (lf 15638241481))) (node (node (lf 5301854223) (lf 89620801880094) (lf 5301854223) (lf 5301854223)) (node (lf 129753983303820) (lf 7822194193255813709854) (lf 129753983303820) (lf 129753983303820)) (node (lf 131405532717199) (lf 1071944681372106760) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852564565) (lf 7674728333653995716650) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190675) (lf 10939531328) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 7379508371979579588652) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777815) (lf 8781397853597086302220) (lf 1777815) (lf 1777815)) (node (lf 3375377) (lf 130857722298476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 2483200005) (lf 2483200005)) (node (lf 88521357615247) (lf 6346391613663047041048) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907571875973) (lf 112156629106746) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 765703206855852070) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 107212048171024) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 94564442800156) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 134154579869812) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 114360215797796) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898509) (lf 94564442800163) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449600043) (lf 954849988058759198) (lf 7449600043) (lf 7449600043)) (node (lf 53331750395921) (lf 7231889363602151653384) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880247) (lf 15972810800) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 13087244384) (lf 1677910023) (lf 1677910023)) (node (lf 11437512784544503480342) (lf 927836086473326636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 729161) (lf 127552744914956) (lf 729161) (lf 729161)) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 10805821584) (lf 774702707113295896) (lf 10805821584) (lf 10805821584)) (node (lf 15503843527) (lf 954876376337989696) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 127554087092272) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 92369915805724) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936279962468516) (lf 113254932627484) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724082829) (lf 1728696) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 12349390886) (lf 7449927759) (lf 7449927759))) (node (node (lf 114908697059465) (lf 927848737836482614) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941055115281) (lf 774711498777133096) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728707) (lf 107761266884616) (lf 1728707) (lf 1728707)) (node (lf 2056435) (lf 13154844740) (lf 2056435) (lf 2056435))) (node (node (lf 13745439023113) (lf 79171279880208) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973658265) (lf 98962489425972) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007643) (lf 90169483231246) (lf 1007643) (lf 1007643)) (lf 3244337))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119098552453) (lf 918817891968090136) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877768) (lf 14161084424) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 15570567272) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 113260637044764) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 112156629106716) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 828739306377019400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908945) (lf 11408900138) (lf 1908945) (lf 1908945))) (node (node (lf 12013756563) (lf 10939531322) (lf 12013756563) (lf 12013756563)) (node (lf 8929043885775664726162) (lf 927833887450021928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 7674485122781442850828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 127556100358206) (lf 3162371) (lf 3162371))) (node (node (lf 119307817394313) (lf 810727102059282448) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592311) (lf 954862085371232308) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 1044913185855242254) (lf 8389402717) (lf 8389402717)) (lf 3522875)))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 10478164980977407000588) (lf 954842292282884112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 927841587118587958) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 10738630676) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325701) (lf 3539325) (lf 92919001325701) (lf 92919001325701)) (node (lf 819747502366670982) (lf 819747494782369820) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262138234951729288) (lf 1044951121959649300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 8707628904894762926116) (lf 1925227) (lf 1925227))) (node (node (lf 113810124972175) (lf 92369916002344) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288686607) (lf 810734798640676894) (lf 3288686607) (lf 3288686607)) (node (lf 1071971074416656526) (lf 828752500516749320) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 134706483601589) (lf 9003083058147849257002) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235077) (lf 8322048064) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 810742499248603180) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 8707628891700623392780) (lf 2023623) (lf 2023623)) (node (lf 3277077) (lf 8560172060188781084734) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 105014166282383) (lf 7526983234382605828120) (lf 105014166282383) (lf 105014166282383)) (node (lf 7822338331541218279556) (lf 116554675683386) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 936839992696242214) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 9597722763) (lf 9597722763)) (node (lf 10920940892388331929608) (lf 98962489376796) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1679437) (lf 1062965521542905892) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 134151425392676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175837705) (lf 107213927448620) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449403407) (lf 918821190502973470) (lf 7449403407) (lf 7449403407)) (node (lf 14027448525) (lf 101164196954120) (lf 14027448525) (lf 14027448525)) (node (lf 7986913385) (lf 1062957271447273520) (lf 7986913385) (lf 7986913385))) (node (node (lf 3691241495) (lf 684626312492679184) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 900814491796176940) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 8781587004781436207116) (lf 14564368537) (lf 14564368537)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3506533) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 819738698957897752) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 116556554731584) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 11946688562) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143965709) (lf 107214463729692) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 109955995140124) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 14161576004) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958119) (lf 1071957877524906022) (lf 1958119) (lf 1958119))) (node (node (lf 114909770817677) (lf 107214598307894) (lf 114909770817677) (lf 114909770817677)) (node (lf 1466419) (lf 810740296198815784) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 130851011411976) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711436586065756252) (lf 15973417070) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1261056275853262856) (lf 711647910256951312) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717040758936) (lf 927840484519837748) (lf 101717040758936) (lf 101717040758936)) (node (lf 2056413) (lf 8560027918612425900046) (lf 2056413) (lf 2056413)) (lf 3326259))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413499013) (lf 83571205734424) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 116007872364556) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 936853186835775550) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 6442737692) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964941) (lf 116554675683356) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 828740405888663560) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 882806693443436586) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004465171) (lf 109962102112320) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140480991253) (lf 900812289283194920) (lf 29140480991253) (lf 29140480991253)) (node (lf 680007) (lf 765699906978791436) (lf 680007) (lf 680007)) (node (lf 3293443) (lf 114362363281476) (lf 3293443) (lf 3293443))) (node (node (lf 7969714099905612644488) (lf 819734301314039824) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576148511) (lf 927841584031416374) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820701) (lf 936849887092932622) (lf 6241820701) (lf 6241820701)) (lf 3440961))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269787) (lf 900799095143612432) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 918834384642506806) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832795852) (lf 114358739402766) (lf 14832795852) (lf 14832795852))) (node (node (lf 79791760605869320014209030) (lf 3449251) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8412490009117514285188) (lf 819741997224149020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 950350790370050062) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258185) (lf 1098992669026058320) (lf 7047258185) (lf 7047258185))) (node (node (lf 918828891648401540) (lf 107212987383838) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 756691603112132638) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 747685508200841224) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224480056519836713138) (lf 104465013653546) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 112163272884288) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387172460461703204) (lf 92367298756648) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 974919) (lf 1044923083876270092) (lf 974919) (lf 974919)) (node (lf 3227913) (lf 127557308317776) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 1302559) (lf 83566776254488) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 112155286831162) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 114359142055956) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 107212047613968) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 927833887449874460) (lf 1384489) (lf 1384489)) (node (lf 7181279307) (lf 14161281072) (lf 7181279307) (lf 7181279307)) (node (lf 16846266603) (lf 1071946878650023972) (lf 16846266603) (lf 16846266603))) (node (node (lf 927820697673220230) (lf 92367298781224) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228259855) (lf 810734802667208734) (lf 4228259855) (lf 4228259855)) (node (lf 53331750412365) (lf 828753600028393480) (lf 53331750412365) (lf 53331750412365)) (node (lf 1103514964915290292) (lf 130854232637488) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087250813074) (lf 113262784675918) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098977826827436180) (lf 94562295431212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 1062926485121531916) (lf 6510288981) (lf 6510288981)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 855771900802187414) (lf 756688304577249304) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5302198343) (lf 954873077803057216) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 1044928582776586282) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 927848735823216664) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160359) (lf 927841584031383580) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 14161477680) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676941) (lf 101166210220070) (lf 15906676941) (lf 15906676941))) (node (node (lf 10035389090457605750796) (lf 98960543318068) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288703017) (lf 900806793335734302) (lf 3288703017) (lf 3288703017)) (node (lf 114912724066449) (lf 1044909887320358920) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716105719896) (lf 1071986461069115440) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 12282175639) (lf 819734300642738192) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 819754092120686644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 10738581518) (lf 1007709) (lf 1007709)) (lf 3227941))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 83567179153432) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 112158508318796) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 127555698163816) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000833945388945089052676) (lf 4295254044) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94569476931722) (lf 8322023452) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 15973638254) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960209) (lf 129753513033766) (lf 16040960209) (lf 16040960209))) (node (node (lf 936836693155233932) (lf 112163272884282) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 92487031319405306755432466) (lf 819747495050919976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330671253) (lf 8781505937789120135176) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056383) (lf 936856486981271620) (lf 2056383) (lf 2056383))) (node (node (lf 101715094462601) (lf 756683908678221840) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957909018) (lf 900818887963639860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056395) (lf 8560036925811680657422) (lf 2056395) (lf 2056395)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 2080595987) (lf 900799095143661584) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028272) (lf 100063880151094) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 134149948997646) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (node (lf 3691323431) (lf 918821190502694940) (lf 3691323431) (lf 3691323431)) (node (lf 128107668971721) (lf 1044951121556996110) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257865) (lf 747687701318516772) (lf 15638257865) (lf 15638257865))) (node (node (lf 5301739535) (lf 89620801650718) (lf 5301739535) (lf 5301739535)) (node (lf 95119165653132) (lf 6715389548831227346974) (lf 95119165653132) (lf 95119165653132)) (node (lf 131405666967751) (lf 936836692550746120) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389566565) (lf 129753781469226) (lf 8389566565) (lf 8389566565))) (node (node (lf 83417800140907063963435012) (lf 116559171977280) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740181) (lf 92367299018792) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777875) (lf 90169349013516) (lf 1777875) (lf 1777875)) (node (lf 3244301) (lf 129757942218856) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 10551960982613777367054) (lf 954846689523630104) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 8322023482) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 90170691289124) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793297612932) (lf 107212047908880) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786663433) (lf 810742494416699420) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 1728672) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 1071957877390688292) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 94568939257900) (lf 1187857) (lf 1187857)) (node (lf 2886000655) (lf 819742000042917918) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412305) (lf 765686706665242632) (lf 53331750412305) (lf 53331750412305)) (node (lf 974951) (lf 13959299120) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 116561319559252) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 94566321963052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 104463000387596) (lf 6510288969) (lf 6510288969)) (lf 3440925))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88521357598865) (lf 774702702684110872) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893181639) (lf 954875276826345536) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 1310768) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 107212585041944) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 4295442460) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 116012436029488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 1044926379994775590) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88520417992845) (lf 107214597996598) (lf 88520417992845) (lf 88520417992845)) (node (lf 3288670225) (lf 954849988864278558) (lf 3288670225) (lf 3288670225)) (node (lf 696403) (lf 936849886690279432) (lf 696403) (lf 696403)) (node (lf 8389615723) (lf 127555295051826) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282224791) (lf 918813493921284112) (lf 12282224791) (lf 12282224791)) (node (lf 101717107974313) (lf 918833285130829876) (lf 101717107974313) (lf 101717107974313)) (node (lf 679963) (lf 1071944681774759950) (lf 679963) (lf 679963)) (lf 3457321))) (node (node (node (lf 22541666164743) (lf 3309933) (lf 22541666164743) (lf 22541666164743)) (node (lf 88255274378863047984037892) (lf 83569326637080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 950340894362599432) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 12751994942) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743115) (lf 109964249595932) (lf 95117487743115) (lf 95117487743115)) (node (lf 128654337392778) (lf 109959484866588) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306960629901) (lf 5239505895649074839560) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941737) (lf 8781713119864653971494) (lf 1941737) (lf 1941737))) (node (node (lf 3422724115) (lf 116553870237754) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 92363272175656) (lf 133602945163411) (lf 133602945163411)) (node (lf 8117540287063797563540) (lf 639588116121894924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846282943) (lf 1071984267011932264) (lf 16846282943) (lf 16846282943))) (node (node (lf 101715094446217) (lf 774698307187736592) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244535) (lf 927840485727911988) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 101164599607310) (lf 1810525) (lf 1810525)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1335431) (lf 1335431)) (node (lf 10671579275) (lf 79171280175120) (lf 10671579275) (lf 10671579275)) (node (lf 581699) (lf 918834385984782390) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 8707908115977032499214) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (node (lf 100616656707719) (lf 86869740339228) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769540) (lf 116010825973780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241449) (lf 8781397866791225835556) (lf 15638241449) (lf 15638241449))) (node (node (lf 87420906365067) (lf 107212987924510) (lf 87420906365067) (lf 87420906365067)) (node (lf 129753983254668) (lf 774706003769131038) (lf 129753983254668) (lf 129753983254668)) (node (lf 131405532684431) (lf 1098966279136378888) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852433461) (lf 8560172049193664806954) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235091) (lf 13087014976) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 7527082324569524437036) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728711) (lf 765688905688498188) (lf 1728711) (lf 1728711)) (node (lf 3457297) (lf 134156257230956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 105014166282395) (lf 6641539518842936737816) (lf 105014166282395) (lf 105014166282395)) (node (lf 125908377247941) (lf 954876376337989690) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 91270202916902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 107212584484888) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128485) (lf 94566321848348) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 14161313828) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 127554355527716) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 94564442988588) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449436175) (lf 86867861520414) (lf 7449436175) (lf 7449436175)) (node (lf 53331750363153) (lf 7674611221371986198536) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 16375513136) (lf 2023655) (lf 2023655))) (node (node (lf 3691192343) (lf 684626310076760080) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091763) (lf 954857684640202796) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973286937) (lf 129751768203276) (lf 5973286937) (lf 5973286937)) (lf 3359007))) (node (node (node (lf 4764852231) (lf 3228003) (lf 4764852231) (lf 4764852231)) (node (lf 10805772432) (lf 810731499703140376) (lf 10805772432) (lf 10805772432)) (node (lf 13893165191) (lf 113256140750912) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 129753110380592) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 107213658325020) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044928033423917192) (lf 116553870163996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 130856045183086) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648378493627318350) (lf 855785095410728998) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 114909770817679) (lf 954870335600754742) (lf 114909770817679) (lf 114909770817679)) (node (lf 35737416605713) (lf 774711499179786280) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 114358336749576) (lf 1990867) (lf 1990867)) (node (lf 2056427) (lf 13960151120) (lf 2056427) (lf 2056427))) (node (node (lf 1261021641035644936) (lf 79173158928400) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 833265998702641304) (lf 98964368474164) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825608356753915930) (lf 7010501416418004992014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3309873))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 125905692598437) (lf 927825091357048856) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485861384) (lf 950363984107126792) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 15839002732) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787525) (lf 113262784528412) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416811) (lf 112158508154908) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 76974940848136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857723298000) (lf 882798990016774186) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7748434236364146507923) (lf 6442999866) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089970077883973778) (lf 954855485616898088) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729159) (lf 8559928838321111941132) (lf 729159) (lf 729159)) (node (lf 3227907) (lf 129755123646526) (lf 3227907) (lf 3227907))) (node (node (lf 119309428072601) (lf 810727104206766096) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356211743) (lf 98964368785460) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321693) (lf 1062927584633159694) (lf 6510321693) (lf 6510321693)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 1279072873654468628) (lf 79173159485456) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663171) (lf 954863183003811894) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 90169885884436) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981128999074) (lf 92362869375004) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443769480) (lf 1062965520469164052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 101166076002340) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955787) (lf 107213658521640) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449485355) (lf 7527082316872943042590) (lf 7449485355) (lf 7449485355)) (node (lf 1071971074416623758) (lf 90169080578056) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 134705544077493) (lf 1507376) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 13087244352) (lf 117110136316053) (lf 117110136316053)) (node (lf 828761849185206420) (lf 819749694074175532) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1630359) (lf 101164465389580) (lf 1630359) (lf 1630359)) (node (lf 3293461) (lf 8560226103384309628990) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 105014032031895) (lf 7822131139562495524888) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 116556554731578) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1071947981517602854) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 107212584730648) (lf 10403029131) (lf 10403029131)) (node (lf 101716168335525) (lf 98964368424988) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 1071972720797663268) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590572) (lf 8781505953182282924068) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44531361882121) (lf 819754099167117364) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449600015) (lf 927828389891932190) (lf 7449600015) (lf 7449600015)) (node (lf 14027448521) (lf 9127198728) (lf 14027448521) (lf 14027448521)) (node (lf 1693418338862825560) (lf 1071964470836232240) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3691175943) (lf 684626314640162832) (lf 3691175943) (lf 3691175943)) (node (lf 135802102669479) (lf 918828890305691692) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564270233) (lf 8781695091172493295628) (lf 14564270233) (lf 14564270233)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 1351843) (lf 819738699360550936) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 8322285632) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1507488) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217707533) (lf 100066497314844) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959791659) (lf 112155286831132) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 13959323728) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 104464745218086) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817673) (lf 107214598537270) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439284441139) (lf 7379508369780556333096) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 134149546344456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711436586065690716) (lf 16376070260) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1261056275853246472) (lf 711647912404434960) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 101716906541208) (lf 954862082686713908) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810587) (lf 8781388847497343172622) (lf 1810587) (lf 1810587)) (lf 3391797))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229502117) (lf 954846690329395224) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 14161117196) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 1098982773421408318) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918813498284261508) (lf 10939531292) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055082509) (lf 116556554731548) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 78074452492296) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 936849888971980842) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 109964249595968) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412517) (lf 918826688061112360) (lf 64324987412517) (lf 64324987412517)) (node (lf 974931) (lf 87970325856268) (lf 974931) (lf 974931)) (node (lf 3318163) (lf 127556503011396) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576596) (lf 7822239221555506102288) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341791) (lf 954863182198292534) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 1044936278150021134) (lf 8389369933) (lf 8389369933)) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p36258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c3ae5137a1da1cfa89ac1c7226716f40ff51318a9e44be3888562a14b180c2dc8711214944b63df822aa2570d4420851298c12447c87b512782f2087a892c5bd2195448e1f8840aa243037411050bb821242ea84cc5df2131447e4278851100244761fc840aa237028c7f051199fba220a88bc0970116009283ac6090b6217d483a511587620f9c3f387ef912e1fba3f2c89f0fc9444e44187429067227c419858ca2231ccc39b8636a18b0fdc83290c4a21f42442074803900a200a411c877104544360c2871120f1442e2e98220a213182487b9107909e2144400910587ea102a881c18503b5440610490ff8c1a16c42fb8613108e227c3db8faf88023eba87ec7130e8543ee370844f21f312bc28c4fbb8e623eea87bc5b10bee184a87ac3ef081543ce1af82048ae3067c2b850f181860092877c5430a3d43b62c38474a1d7060c10f50e9842a0092873c5af0a6e1842872c5f72119429e3fc8801113e21443db884f214e08aa871d08d0366214c11587c1900a1f02870c8870fd1437e2fb85b3211a43760ed90db9096436644387a6a1af419411550d58ff2200444f88510f6e213c11585c90c25434e3708518a13718241098611108e227c0d983ff2135427684e87b6a1a31d5c3aa8636a11f155c3aa87068f7f1efc847840ca19f0cdc79a50cd823a146a865c5530c0a15c2864c5530ae115b6215856ca18f396472083311c6d43160de9082a1872004838822ca183034411050bf821242f611090bb81a2058285cc5530ad942de428884ea16b05cc1b850b3841a087a858c21f0f4b41ac3d2505f841206cc82f822aa15f3f040ed50ad839a02ce22985a2816302c400480b2a1570d4420350a98c1a042c11750a78af6184a852c1850f5f153c3d750a38ea21d72850c35f1e95427e36c86dd0c6d427644f8846a1371edc1155099839e091a84bc217022e091283cc5ad0a9e41e284acfb12127102c848c84f211f2144400508d8b66184a845c7510c1a06f41af83fd07ce1fbc44b87b904554226227849ea10f3f5c3ae5085912e2252841c60d07e6084c1155081913220b42b1507f90923ec240ac82b112e205283ec75d1fae3ec2416c887105941ee2a785a70ac63f7c7d850798ac6076c83bc82b112e1e923d7c563105a221c3d7821ea0eb1d743098fd79fae2252839c1c703fd41c642887bea0df0fb4115506d9fb2087a835c8970f5941a642788511115419e1fb8fbd20cb102c831c7b7113e1fe2830c1c70e720f1a82fc21f0f6e227c3d5426f807209ba82ec605085615ba82dc5b903b91f360608d328f07020c3e6888f0f0519ee33e867b0b4540be130867d205d412613083d9077e168c33e90488c6318c4312805d0541416644587a990a21ea282bc0c101f9415632e856b0e51414e3298fef0d351f4e3e987c4a05b19cc8164107819617b2081c1030016041a828c6ab05d1413e32e8722a09b01842d1504b84821012824c0690541411e06382eaa08b10542648428a08717b406184d90209410613283910dfe0dd2406c8451019407680e87c2a07f114424f503d89d617b281dc453004940e620a855d084d40de13286250c5a0a9400a8378a06b0994009801b054a189c1bc50338b76168a818c6c50c6d40be03482a29fcf012c7f3486190fe2182816c06305491e36448878c8eeb1dd4003502b8d6617b2814c87f10d9110e20d84ed0885409e27484d70bd91f6644787d8a04b179c27b487d8e36064c3bf887c90d31a7c33286bf0c3221a44478854a047106c221502180d2168a43dc87510f5407e03182a08fa722443e94871853a0a7c009862505dd1e063c08870a03b223c3e6501b84be0134330828890b718643c0885a8a2f107403285170cee116a80cc6a70d5217b280bc1d10795405637f8722a027002400582a10c4a0baa808c6ab05d5403e20d804d0cc210fa806c41b009a1984220479f83221dfe3bf879e89f7181427844f589f6176c27a500b896613da804c01508a606a4803c5bf093d401611e8250a00721bc3c8c8450f2140063c78fff90fe202a7fec8690d81359e37f83769a83097c0268661050d34ee43687c790fe1f1a42bc647006a09c2176c6b5019a0bb23bcc77910ae1862699c6b105d534be3ca812b913e1eda094c129002604aa695cd2b1a5e350419a8d489a5f0c7c18d8d669a5734bc69d83291a65348e6958d231a5e0c846994d2b9ffa34ac18d8d249ffb0cb418c8d409ff703342f64ff98dfe3fde32887209feb031c35582ee9fe7103c7f8c885110e1ff240cc8771031348615882a91a413fbe244847b0b453fb635982ea9fd73efc1268fe9842e0092250c45108a60a9224dc4a10b22126a7f3c41b0ad619742214fe58d5e1ab42f64fe38b7e08027f0c5bf04053f7e4248fdd912e20aa067c217019d3f6e2fb821d0c223f663d68fd7912e21227eac4a509993f4e25b85209fa3168c3b185ec9f9f1a6424f4fcd87aa067c1004fcb889e12bc29d851a9f93113c28f4fc78e0a0dda7e2c6b105dd3f0e0ee8fc18f6e227c3d14205841a0f9a0fdc2050b2a07ea7dfc1c9042a09327dec60d04123ed27ddc35f07613ee6053849c9f6f16e43a14fb587ee3eba7d9c1fd03fe02841ec4fb18c12169c2f886129f5f06f41154fad8be614d42664fab8be6182429a8fa98b66183a061c0bf018617b27d3c25904dd) (ReplayFast.packedGroup 6 0x18623bac88f0ee920fe44788728c9b2174326461990aa186241ec8590c31175e42185d6907720fc2eb48399082175a41bc83b0bad20d641e85d68b1b20e42c64811906e16323bdc8350b191136408844c800f1dec00347778eee001a14ac25b0529484e3288722a42306f4115c60d0455483e2d986118c1218422b6c5bb0c0a15b2906c1c3048d482e3988fb69f6b18347da51c58b7e471285ac265216940b6130902ca08f098c823501f84c2407a3e6c2630f993fd61318ff49acf09946b344a184c212827f6c2631fd93f1e1328fc69f8b098c7e2428b84be0a2a144c25f051110ee20d843a8883106c22047078aae1c1a0bbc55902ed0a1612f8284850f097c143428384be0a0a151c26105450a9613082a485cf098c17342a184c20a8214fc261053d0a76130829c8aeb154c2ba456f8aa615ba2b9c5530ae512ee20f84ba887b106c21e443f883610fa22dc41d08b50bbe13182ee85d3098c17442eb84c60baa1bbc26506ed0de6132837886eb09941ba437184ca0dc21b9c26506e5423e399908e85db098c1765209838207f28dcc5332371481e22885a2a40b08a42e98506a407113c2a0849e9f5316cc30481dd21b63ea2900c4af09ed47fe01d80a8a3df148c2a2853f23de2eca84cc403213147f62a38498a3f706dc1da51f9851e3b628fbc66f0d3547ae22785a2a28b0e0c75550e58fde1ee2846c1ff0406065c88b50298d7213d23d6c7190f59202e36090291015420630190b2909f1c648f547ad8a9e180c3d6482b905e226a3d6c75d031a42022d2cbbb0c062a642d28a510f5a20ac5db85bb17722ec43d3c609211a213c4258851110e222c3d3860e905744bc415889710922ee482ec60921c922562dc8711225e1d1688c87448f5b2eec2d28a51177218248728849112e20ac8978bb70aa62a6442788511116212c44387a70c1e2ec444a87ad108e227c41d8603228a095c2a58ba7041a1d4410f82210ebe05e482e8bb30982131c66f85d6a38f045c08d8024a28b2eec2d28a510c1243944248897105644bc5db85531532213c428888b1096221c3d3860f176222543d68847113e20ec3018ba7041a1d4410f8221195a1d7c2eb8179098241745d9512f8b72180c897460f8b7201f434591c68b4b45142c885a50b7a16fc5dc8bb717622eec388854f174e1824301820d0ea21d7444a8893112e227c424883b0c1e175c291852b0946434c5da47b7913e1edc7d751f58bae204c44f883aa3d7180c8d25145a28a2ee2309c6090c25451654c8bbb23d62edc2d886090c06184c4238849109e227c44b88510f6e1eb444a888b174e08348f2913b043e08843848b9302f245148658ba1176646f406e86810d1627b45d891ed049e47ce58991f184123eba8f7cfd5176947b62a580a303fa167c24f51e18b6247828f5c71123ca2e9a8f4cba123cf1cc43a151e58ea241d28f1c5b900fa1a2c0ee90590e8d47863a1888323bf225c44a875ca3bb220c39f51db87a2067c89a51d98c1a06cc11551d78bfa061485951d58a5646a28e9c3f1081947460bc90c8a39f15ec8d74817910e205a8e6d0db03ad472e3d388870ffa102a8e4c85321661ed640287b4a38f46b40ee51c58386093c05181fca38741a43a35195a32a27b28e0c5590b4546fe10a8fe8a19b113c2a090cca37b1cc43a351bb851e38da8dcc68b00f6108c23b51b781a2133a8dac0f7004915862a78560a36703745d951b18bfa061483c512d8c1a44b28d7c60d081e1fe43fe889f110e1edc442822b235b162c3a351aba0d61fea3f4c7bb110e1fa48b551a9888e11d28d3c81f0f292d663008b588f5f17f43d751a5831a1eba8d1c381043d1df600388450ef946862fb820921c718348714d3384c634ca8cfc64f0c6d46760d981daa0df1834395858b20de0f1a8cdc0d102c9466603b81dca32f153c0bc8562a32b2ecc08180dd0a6a361287dc5230a5e14d45da90fb1765464e42488970f5a08828c8d12703f9463e068821c9f5f18347d7518d889e434a8c5c5bf014605ac0b480bd020a011c0219189893240462cf81fc905f21444174799900a1e6240fc89f103d077e131901083af077c2bd81d6a30f0a3c8b883b5230b1f943fc51838baa171c10f5181a1b21ff28bfc57b0af20ed28bec54f0b56063438b85fd0ac515b62a9856ca2f703742948146a2f3154c82e51778d1616d403d84470a5a11d28bac85322e7200c2085171869a45be1fa84069da7182484990f69bc33b046f083371da5443e304910ea20716b4881516d8c1243dc427885110020d34208516b851e0ed28b4c53f1f91443e88790f6a2cf0d342075165836e0ecc15981dca2c7061410f51618366457e1fc90d78c1a435a8aec3d120c115c62a98570a2b71d0c1e2c3c51129418e1f981b30816418c84150c38c1a0d4408590c308194566205913b22af42143fd51558c06060c87587a503b545062dc9140a2a716e4301854f030a1c442b19151a2321d0a8a2c19f228944be2a78185225d453e38e871f0c6d45360d081990049452e3899074a29308348754b5981ba08725abc4af0bd92d562f484f895332d545ac8b570c122a6487b9147909e21444009122a28b154c1e885bd075235042b95143864237928a0c1db20b21d0a89fc18d0bfa1c5c3d743c5912e220a1e1c3c30b420f1289ec7b310a2226a89dc7512273)) (q (ReplayFast.packedGroup 6 0x12dc0b28047020907665dc80350a4629443e98bb10a562ed48748ab3231a01b42fb84af0b6624bc49981d90c2605e40c28183108e2edc5c9812b1626146c28e859108aa1b6c8a790ca9627042408e8b13244706cc1048228a31b17dc2d981690212047458981b3231943a601a8bb90fa62ec42958bb5095e148c129811d21d11f4e2d28bb9006a148c52880a50d32126c210842b176e17c42d98fb110923f743e98560a44317c43888fb123db3f7c2af519b8bee46363098209108e04ac11441d98b6643a4084811d162606cc10481d91f8208a2874c6e10a3942ee7ee88490c253a162f587729a171f947dd44ad8ac23f740eac8490c2100d62568a5117724634423881f006a06bc2c481b703662e8458984030e72092c1238109023a17ac5da8e850ee500d601a8a51177207548c64931a17608a20eac5b321b900d601a84ad0b4a2944497893303aa01b4046809902aa43a45dc85b32371075625685a514a22acc0c18b93233607540db89311a15466e5288ab303062e4c0bd8181095a47b46858a51006a2acc0c0817b03062e4c8f68549233547b65dc85f714a200d48c6884b21b22104424881b108e16cc30485a5079e07745d09221177547860e48024a33700d425685a50a961bd45d88e6705b611ac8078e62a1d306bc0d98b13212e43a41225113a3061d72742c6d10a1539f61b481769c67197421f4729a232157a392c7290c3e1c9267ac5ad0e2217ec2b190791fba162c88947d3830a2aca01acbb9006a33d452891e103ad00d667a84ad0b4a04bc1538e651a1e0b4416580a51d0a38cc7298bb10d0e00d47d387d306b533f6252850699eb12b45dc8cf519fa2c4c0368a510b662acc87388471096207c86c81db02d605a42c480d1021204744438bb51c7b174c2834cfd94a216cc0d991ed03b533d667a8bb700da29445dc85b3095a16940bc81d51cca33f45898cb3177218245dd85f50c22211c40f919b1ca605a45d88109023a2ed422388330a161cc41948325174239f41dd8e3c99fb12b452881d500da2ee455990e70412211c0958169021208a267acbb9095a294455981850be229442d985a51cca1844424884b1fba43642b181db0e2e06dc5c98931879e2e82496c5f10e2218447ef85628dab07240bb44ad8daa12b40ae815f02ae2acc09785a5054e2944498892d177217dc8738fa9109606dc0d881b521b22e840eb818303022e4c1e78d3d19ea33f405b877d0fae0d6a36aca5115662ee4873884920d62eec36a8a5115662eec5dc90e7109643644208849210a206c83588470bee182425685b90b4a076c0c1818102f62e4c9108ba1079e2e9c106875119a608843af88370a9213045d95221903e16e4498892d0e62482c3a3870f0e16152c5d8807108ca11ac34188330a8615242e58bb517661334265850501ae1a7c90fc77d107948762328832a437194c21f5219a1b221042dc91ad2205405e30190a29a9f054c04c8fea895b12b45598bbb0c0629442dc85a5125e24cc5dc825321ce3ea442581af0b1606dc420874317421c4c5c983cf1a9e054c046809908063faa439c297202d12b65dd8ab314a22ee4873884920d612b45c9914b0baa21ca256ca5115662ee4873884920d62eec25686d583aa19368408ba6895b16945598bbb0c0601b45289219176e2ee4873884710960dec86c90b70c12094c2dc82a703b605e40c0817b23362ec403884ad0c9a2e841e78f568c9b0344873884b1082212483588470c12180c2dc87310e8e119441985cf044112b640f8931125a0594084811d176a111c28586d30daa141c25185cb094a12b44198bb30efa1cb430284f309ee1f2441e84210d7209ac38786870c99466e424881b108e207c2dd8699240645e424f849b176a2ecc2228421094a141c2668109233548668978fdd1092439c5dc52178eea1e6a90ac711241546e68dc81dca40b0134330828aa3db29448f0c5b9237343644258616a34b211c30b518d8b72185a87bc4a50a09439e2fb920ea14f429c07450df895e146a86ac27b04f2408a853c7770f1d16962d28ab2a137113c24b508d807a01042b7507d80be168a83dc70902f215ca82fc6b90eb141460e58024a08b182c90250138b7a4232804c5f523c13f6e2fe91a49f9b17d483e4d218c12437a44fc60921a9225e306905e91231824853488f80124022443c6091fb522162df91ec90ff16a48dc48778b66426a43ac5f120f521ce30190ea90e314fc8c6486b8c12439a137c64b04dd219e30490f690bb098c438485984c6414242bc645208921561578d2090a3098c809484584b2215a402c5bd1f9908b6306822c8c2f182430b436584ba0d921b3c25d06cd109620a8424884f10542134429882a10a2136c25904d909c612c82708a0f182c28345638a9e158a2afc54f0abd185630486148463183411842298c1a08a2117c60d045d1436305850c8a17182c28545058c161412284c60b0a1109ae12c826a8feb20143fa47e3900a1f8a41cc85110711ece42887b28eef21fc3bb478790fe1e1a404c89110111f1644887c490872244435481d90ee20723cbc8770f2d1f3e43b87ce9023221c4084841910e221241ac8971069206e44b881a8fbf225c3ef4837913e20da3f6c89f0fd91f4644f87d08fef1fdc433480f8fee203a226c84508991e2642287888f3b21d43ce4619911e) (q (ReplayFast.packedGroup 6 0x4c0610a81c9048d21d638c8874a17717c485d52ffa3e6109297ec28d07694bee2a5816a8dab085436a508b8426422a97cc1b325410e268be818d06be0e2297bc68d01064bd63c48864a5e7152c49952f190924172977c2150bd934860db8d20a5db00ec07f52eb8a4e4b962528508a46b16ac91a4fbb9f764b945d351e1839a47828a8c71122a122563988894a5d308248ec52e78ea21d7a8a8d1510abd3eee0de8fbaa5cb41c43f552e38e2647927ddc3fd1f754b862fa915a9ba304dc6e847e18eae1dca1c4c7e107111e3e3e3878ea5bf1af43af52dd861e3fd418b52db8d32152c24d515b8e26456a96cc7130e222fca969d2d325b64b6477a52db85e60bfc6cd52d985f23682969cea125a63a6a96bc2f306023c3a96ac2fb1e654b4e17a8d8e891f16c424750af836642bc8ec52d18096408a338c0791f51123e2d585b914fd11fe247847f0b4519be338866f0b454b169628e7aa1bb196c186828a9f5743747d552cf836e076a966c4230ac14b2e38b89f8a5931d0c8348610a58f16e442090d90e8e162c0ed52c59cba0dfc718430b8616077a961c5ab0e2217ec9275141836e45023f0c82f0fc1456e8ad913aa583064c06b877ca57f08343018220a57b35a467c813d1b854aee227853f093d221e2d88886a5730fdc0de889f913e102a95bc5f710ce3f6493a52b58fba1e0436050a98dc243e283fc1bd21513f7e7ef917c835b41ac83f41a7835a00340d352b38a6a037444352b1830a3482957d1ef0a154ab63888742a55719cc15252a98e221d72953c54902c94a9680b90850f714a8e00580aaa543060c690529f808a03f294ec0c7004933d60c28cf48f6f1edc423529b9fb2417294cc709252f210490552958a7a14728ffc05d23fd4a4e90a90691f614a462f88610a44f1c44913528f82160522946c5a1049942a620090a8a517084c944c3ff04594a1e32d9285808a0a2a941c65725031a9431b5001a0021092326c10d0c9a142293fc10d0451495e10983ff23b147ce40787caa3d3196421f5195841208aa885c45b0b451d163a2855e97771d4441b4bb987aa080a5dbc7ab0256207c5dad19504512ece085822c9727189c39149ed87ce1fd63fa889c8b4b49d47ec8612806b16945dd89ed1772397c2fa803507aa2e4c2d8871323d2222c5d8d0b70c252e8637e8722956702f407e49ed976e2ee401a8bbb0bea47cc5d885af0c26211c424812b20d62acc5d089ed02f2067c5c9918322952e865da803493db2eec2d291f317622ee42d785f50c26212c4208ba115662124842881b20d600d45db85bd040202844f6853724ae00d42de8709219615cc5d9842101ba442c2664ba1806a0f545d08713172547ce2d28bb90bea00d45db85bd0d32029c2d886131092212c8358841156647cc4028b930e26452c8f4918302f2080293ec59d093d47a601a83d323d149ee0e38202a4f3113c28c5277812207140fe5113a0d6421488952758412087a939c4a5106d49c62c985a103f949be023843ca4db16840ff526b8bd213da934c44721ed12b62f885a70a62108c25650bba176158a933c4410cb213da932c68b2379498e0878506976f2ee45db8fb1109242145dd871124ae2aca7fec6191ff91a863508836a26f01ec3459136974300d43a487430d161cc454c83d31741437e08490dea4c34274308525f814207ea92ec59d0b2e496e3b982370bd949662c8859f040149460d78228a44b1a642a5849b05b6012c908c661204547ce2df859f0386127c2a582549ff30e7c7fc83a8a3df208c42651b38386080a8cac5890a0d43ee29390f69b13108424e4bb5838e070c8f98ba0974f0ff4109921094a31a0439f464d8ba608a20a2c4210e1242e2039d06b043900d65288bb915662eec87d90e7109241ac3268a5117762ee4559803513da43ec873884b21b201cc5d88079102e21248359251176e17dc0bc8ba723ca08348e882210c0a46ca039cbb917762944559803513da43ec87388530f32212440d92510bee48942d282a708ba1a6492c8bb3232a040c06e853f23de361c5da863f0dda3624332868d10be2024213810f00e6051292cca5115662ee48738849210a49445db856d0e12495e80b8ba6a4ab06dc88152538806091a928cab314a206145dc85b3177643ec496524fa2a2158a926c047087d43ee01a89ed0a6e43ec5d8524b902e11c2924c1cf0e72100c1e351d18b6e1c242ba842123a211c2923c5e709f1491614c873b0cfd490e02080aaa4831ce42018772a47f00540d1523d90461ef2059c061016548ee2738100a32f1c248cb523983b648de2c58742a0ef41dc0eb5235a2fa1c5c8a852338e6a0dac38352318c6e48be25a86db0a31210e360884310bd1186230873e8ef7153c24f849b088a10843bd8fdd0abd41668289059237948b600d81a2a457189c3904815902a157a73ec1cb1cf948a60638d32a08b1eec4109044a44f414482c920aa44b00d412b51d18b1207728c6c70923a114567f285150975453e2119220a1d312cc2795051836e0772589c4470a0d24ce052869902d605a424d8047125f02f408247d383a241420ecc6b90ded00d601a85230b4a2ee40ec8bb30a62149c5d88bb5014a1a64901849b0b761f4c0b580472046196437086f68fa700d45dc81d9176614c45d885230b4a029434c849b0a4e2ed412990cd023a) (ReplayFast.packedGroup 6 0x14942988af88e5316ac3944f198dea1bcc7a14ef79dee0c0c17a8f189def3cf417e8ef6a85f1874312869a82ef07040bb526d8b2649b2a16c6ef21ba0b6aa07c26504c20f22808c59120213a8e0518ea3281d50ae24f84990ca6408aa14c059007602b2a13c54f0bf220d2470c8f911f6009240ac8e111be0092044c81508dd021e0cf94228003021c0008088a763071c9d847418e8215e43a447298e521d225ddc213177550960e380a107a6080aa11c3d524bd50862ff842322a1507e2a59310a59b17e4966530f856e4c3a9cec305273944863009120a33316e48cc514f8b5e453a82cc5b920b13f3638c8fcca1870fe486152d585e64b52910c5a7244150762dc91bca0a316e482852758bee49d21f2c65d07c934960608d24a837031c1735253839e494a137c25904dd215e0198856a8330d741f582dd06294436301910c8f5b16ac3d654178f7e08b2991c51f0a3a115c99150338aa640caa0ac52b088e141228ac5ed01921452a09c59f0b2a1a64376849ea823071c0538804a80b017c23e845a9d9f50141d444d18a6a134476792908f5b213c2ea87aca72f12949cb4ea38c521884696869a9d2b106c31986210b7a15bc85c819f0e4536ae084806d02c134b62a58daa90ab346475188551d2a0ad4696540f883610742df849ca81b4de41884fb98b7e106c20e86991f71502e39c940a9d9f20744264dab8836107405185bf0931367e2a18ece9b33367c6d582f71b313b3e20f841d21a53a8e68c8d471d460aac767540b838e168a84dc1cf07951d8608c84b70a3515ae29f909a87cb15ac22043e387ca17541f1475b8eb6171c3b0492d8b6224b2a04c615213a08b2a03c5b90e6206dc8de88810fca0ecaa02c39f0dfe1c82221c0470cb2110a299ca1718a214cc624540389be403aa00cb690d163012185c0c106154ffe35b8636a7fb056c37b53fb80ba02a29fcc34915314fde0078104a6df01149b753f58c3a0a1a9f9c0c105cd4fc632a93ef808a0a1a9f6c15904a94fae2788104a7d319cc14f43678df20d9a9eac03127a94f9e33983bb053d4f96328869aa7c7084c8ec53e18caa0b3c9efc03f050d4f4616493d0a7bb028412953db8f921e2403f53d981064f5e3c487c8a7ab039413853d387820eec1d253d18ce6017415153cf8cf20a7a9e6c06305394f2e02e82a0a793017414e53c780ba4f1633982a08f1f16bc62340e58f1e03929e1c61d05dd4f0602e93bf8cf20a829dec05505294eee236868ca77304bc09453b780b204b2987c6410cca4c3c13653b58cca1a329d9c12f01fd4ec61e88202a75f117425e854ca75b031c7e253ab841217dc10e53a98b62185a948c5a725214e9e1ca83c6a74b19e480f43af80c604b21d6c3af0b160eb29d1c2b7057234f29d0c02b1f4d4e76323939d273f34ec360539d80623e9a9cdc487201d4e66407878aa72f111c2958506a72b1bfc1ba5347807605349a353938dbe115428c5391891a194c0208440a71f16bc295861082e305c406280249d9b0cac19e8ecca71b16bc99a538b8b5e185a434c63b10d14e262a186f6a70f29cc2b68a74a70b018c39b53838aee1624308909d04554e062de8097033a07f29bfc5f726fb424c309537b9b423a841828f32a6f30ba417780c1062d3a3e0208653091a10fa692c307008a041268dc15902be13ca68ccd1b056e0ac415d8d189a37346c15c82ad1a49346e7478d1aa6ef3adc6da82ff1e614dd601e80aea6e70ea40b98378a6cf0bf49b35371855a0ac4750535b8cb64d6c143536f8cb60a1a9b6cf7507c23c329b5c79910a50e2e38b838aa6d33ad46d982ff1e5d4d9e1828e9a8fc7011414141d5a0d607521c5d17d031a20c43f1838aa6cb1ac4174536381220092747c2b31d1d4d8694d91489c730a3c71c535f81864c5407e513f8b5644fa9aec02100464442142c65b05094d6e0078011222108965d680db1415086e10d85c904494d660258024a6af16c430953558a124d4e2e28610a6a305e498f534f8d324aea9a6c5f30c214d2e090811f00494d260239347817a03fa9a2c0c101fd199e2d9853700f2185c226d0db20a1105e20b8667089a2194346534384c2097c16b5341809201342b7533fa386184239bc2a50e6e19e43b9533d88564b6a0c9c02923b208bc2e782090422083c02988110326105c90b51798bea17cc5f651418b7615b48bc870902f2450299dc25b04ba0eca99cc68308c94cde2dd92baa66b17d430845cb8f7a208c3dd860d021a111c40885cb0a0d4cce2dc81daa2831cc48a0532fa1724cbc8645331826e141a997c04b03453f3e2a58fcea65b152c807532b801203fa994c67b05494c9e7df9325049a3fac2f484570a354c962cf81cd0a364c8e25b8024a643147c28e859f0bd2093298fc5bb22f11aa635484baa63b16ec24f531b8d021d1a98ccd0908d6394298bc3231c7d4c5602180470add471e98091c6a627193c16b51c7a38e3fa6980824b049207347f452c18132023401250dd808a43727d4c2df1e251dfe05e81268ce314dc33845518b66184a232c5310bea16cc3048fa903b600a4232807108d620cc2e58551099a132c35d883d0efe4b02988c0a502d14c3e34687f70f954c3610487b71f614c2e2a3849aa613482c834905ca60f06cc9585305867a0ed296dc0a525b54c0e72e8e1d06fa38c2872d0e507cd)))) (q (q (ReplayFast.packedGroup 6 0x55362e885c52271552e2fa8612aa7717d4964c5b1259154be4208740aa4b1c5c3a0552187f2512a8b9d1731119512e389840b0ffa210491b944b0b92435a91bc57b246d482ea9d90d697e7482ca908bd704262fcc86189f8aa43482c2ff9525157a16c4309884710a604ac3f688032a665482a92c5ff17e6482c30682092a4232b43a89525289a27da5f9d20b17e62f5c5fb83f30b6254ba5f9d20b0bfe2fcc55e85b10c26211c429812b0fda200ca99920b15722fce2ff860d041232b4a90875117e654962d88613108e212483590852a8e08825f9d20b17e65314a9285bd284a2d8caa4c34d1c9d54862ff920b2a422f52aa3c5ff2a5720dc260875ea41754ac9058b010b6217cc30988531006547456d552b8c02482c894952aa09f15bc82790c8aa57397c83382091882308c1f994fd081654ac737554587f208b2265c5ff0ebe17442655543a27a0882aa0d2fb01664822a9fc43300492ede08684a5176e08826c4c4451b11482e1fc8713241654ec205553d841206cc2dc9154aa771ff4a79c57b29e554e628b85a2aa6f0fe485555358412430aa8fc80307f2103a5f9d51f0bfe54845f95533842654c61f987512a5b08b420694fb863a0fa25f9d51f29f61c945f987131cf5547ea7d8c3f17ea0fcc1098aff0c02419ca8f94fd1cde397c610952b8ff60edc83591a31cb953ee392952d0b5654aca7d8bd707e654be9bf8abeaa571c94a95952d8e2239eaa95cbf729f716ac38b94fb2a462b6aa94c20907f208aaa91c5ab0e2e548aa93c20922c142c68589332aa4b2f2c8338abcaa4708247ed55218b62447c309511d90064472a8fcc3f2a3b0fcc205551b86b2103aa6fc73107ee06f4a6f4cfd8a4e33f295cc5b1257154661f983f7178d54562119514a9db1294a7654ab87aa52aa8d7c68b235d545e1398316aa2b16ac2fc855eaa2709cc16d54f9a9f215eca1f54f987e653e2a88c0a7269d53e6a1f858b29f153fea7f92d917ed481e39d920682030c1c080550f838e1ce41e8903308fa3f8aa86c6590875542e0e383d3040154261a98408aa0f04542835505889e1504a155503838e029c1e98fe2aa030f4c92f52df8bfe4b7aa7fc37b25b21c5c63654fd84260fcca7d857b21ad53ee1f982130816435ca7987fc8e8b16ac3a251b786220c3c35c91b6a9f33fcc3a1515787e6428c8ab840a89771ad425d54f78a523f52a7ac581106953ce4209236a9e30b741f454efa01e0c5aa76c5290a0d53ae0d987bea9d309cc1ee503b883a40eaa73c349081d53961e78872a9c704ac92b4d2f8f1a1e120a2c841102e1d240a2846e842334bc0a3420f8d321bda0c7c1871c51015e02b820f0422001c3ce818ea93f0f3c139949ea8c717fca3154e1836616e4306840b21ae1fe43fd87fd0baa04ac84292a903251fd63a885ff0fe91e8e1fb87a321b204ac3f287fd29bf08bc1da8323081d514619594508f7f0d443df520b8bfe512a0edc7310b721fe43fe87e5108243641d8920b0702076a7e4c5411f91537619e8ec8a9b7115c03554d985ba0c3aa6bc0a5093d5356252881f106e15f487b54d38dc251c2a68c6230c6b18d439154cf94f60fcc53754cd87f20ffc61654cb8c3a1b24177831283a3005414b81d11ace0f32a64c07d03b92e4e30d8b92a98f1a2c73354c597c2296c8318bd4a9873aac7a4837d1c4527b64f690a2a9832a0c620906318bd52fe15284550cf21482a5ec67905b152ee33d82a2a05b0b4c81682daa49f16ac92754b98a421bb428d54b7817a52caa5ac1c7079512fe30682130ea212faa59c05902454bee05192faa423013490854b1872e52be0248288a95b1f941da54ab84e60ea29b9d373074152a605e8122a94f05cc1bb54a5853a0a7c033867aa947033417754a188a640caa4fc08d052e0b4aa4ec25f04c60c3aa4dc35d07d5486e242921aa93316ac89854978cb60a22a4ac6ab05dd51ae2ca85930792503ca3554938c3a18b43915491821a141aa47c0590151523630e862d0e41522e1e183cb03960ddaa2ec2d528ba0b6aa44c6ff0eb1521e32b86590ae952162c98772977718345dd4c618b5616d46305483a81e445aa40c453093d51fe3899460a8fb149c9a6547b9fba44c2912c0a5244951e632d828a82030304080505f8e96417aa3bc6b906294aee0918059257551d613483471d4151ce32f8288a52f4a5c44c54718a861472a37c6570e4151b62279032a8d70a5c01254698b6217cc38b91eca8cf3f5c85154658afa141a3fad46305be1fd2a31c75125bd1fd63fa83e881bf1af406f84ce9f5706dc7d554618b62184c425884121b248e2a2fc44f0ec1509e02e80ac897f42147ee85ff0b561c442af84bf284d47b6298842323da18423acc65f0e4512fe25f8758a8bb0174152545b8d1611daa2cc5352699515e12f839ea8ab1c5c2b1545385be0fa2a28c5d50459513e1e28740a89b084c861544b8816435c3fd85d5210a44e2a24d1570819511e004800b02451efe08583f90f7e08ba8e7c21307e6473ca1f5445a47a141aa21d157082151061ab8410a87f084c1f9912ca87b0ddc1e6543b87e606cc9f18fc120b550e62dc8746a86f1a4434b90d0a86b50d4389871117bd50d65f1871718b950ce1e7827305a550c620e85550b452bae79e852715d5482607780f5004943562de819724113d0e86a82da9e7b) (ReplayFast.packedGroup 6 0x50fc3dd812b0df2210487088470e8e0ed47d886170c2618f415886690e36170c43d881110c6118c346489f80ae2b323d1c89f10ce211c095820907f208b40848fbd0f46015c887834d022a042c5b68c1d1406150c050816894cb0114060830727ea0baa3d1c057158e219c423812b1f7a1e8c5324ac787f241942d88057158e015c42388530fca200ca6f8acc97d70d345564ac78c2617248ec8fb514c91efe3df8ac710ce214c4018847025608244fc83d107f208b42078e610eda0cac7354ac793f20f448ed805715b6084c1f98e610eda39ac57f85f11f622244423840f02562faa3dfc7bf0b62015c3d18a7111fb0fcc9bf489f80ae2b6a108c21104591efe2d880570f7e015c8318a328f7f29c40d983f9113d1ebe2fd816d8e22428a02bcac711fa05b44fc80570412419c3df8179033e307c2d587110f5d1efe47e8ac700ae419c10487bf183e16ac38890d70e86447444650d78b16457a861c54909e91efe4fc816d11fa2b1c02b90670412430c3df8b6b010e54d450050c38e120fe4905840a8f7f05b42de88fd158e015c83382092192176c1fc9535069a505c5008109022a534c60d4057958e23f40b681d313f20dec565805715fa27e40b688fd158e2b2c39881bd2186021c3df89d4a1872b2c55581bd07ee461a563c16d13f20f4472f479f82de1e7a4e3c683243d064e1a8814882db05b40c9820920ce23f48b08a6291fb16c487247a387f246820c9c16d13f2064c518837b036616e456588fd0e620fdc3d1919d20b606cc86b85c929c1064e0c985b12a96214c40188470fca04ac0b694df1449064e0b689f906f616c4aa5884b108e04ac3f28193036643640ee806d07f2271c1178109022a05a42a18ac6832716c40d990d903ba4674306873107ee4a4c0c9416d82da430c88f85b90366552c42590d903ba01b4423812b20c60fe43df822f1392042408a81690a862b5288fd06315b1439688f954aa187549c0b64cb38c0641ac84282210ebe13042638cb3106910de38f84370ae9231638e870682db05b4a9647d98b62552c4298803108e1fb4095953282db0824301816d0b561c44462954b2442479442484210fb241ac84282210eb6034435c953509ea15244dd48c58e22082453794cf25b105b610489f902da16c4aa5884710a604ac3f68803118a54c430182090b62552c424906b04420344423812b07f254d411689bb021229a62a48166918b16c4aa58847025621241bd87d907e61d4446247d98c0608242d8954b109241ac11080d1108e04ac53480dd13760fe41168109022a059c2a18a6a82db180c10483ab13f20dec53794cf0ea2530411090c3005e05b40c8879b0fb243928abc8390fe5439610487512982430c0b686032a3a455c3fc870b0fda0d941f3416d82da05bc8724193a676064aa96ca310b62552c423885302561fb44019533144d54663208270a9f305e496354c5908e21248429546a98341ac3fd87ab0fda04ac104953080af1c442fd85ab0a9e183439883f7037a479c8a892c31102105401b812b0fca20cc7da822f2676015a394c4210e5141ce1e890728f3f1e7c3ed48c5a10a41ac30682090c060884861822b045a1d7c05b802f0b0206e40dd883503221064260879b118a1dd2a4cc829025641ba814d06b210a08843ad80d12051514606d8220a62b02940b5530b80c6048a4e3c7bf138d013e219908d262a4d0402752d98ea2405c449889d02561fb4401952ca4d3149493450e5a1ca420a862c5b12a95430e104954e97eb17eca4c4bf3a03613d25f8c68b0e812fb621580a326152f9e2cb85ec973b152430286cb01f213dc0b3816b096612bc9db4b658bf6428a4fccbf329822f9c5f68bf717ae084c1f98b6517ea3ec4423812b045a04240858115173a27e25b2cbe729822fcc5f68bd707e6084c1138605218627e45b29417021204545cecbf1095e534a5b2c549069a0d245b29561173939fe07c816a97cf53045f395191cfe084c8628bcb0bea2244a8e4e7f978e419c55c4be797ce39fc10983f30ea23a34a6292d89d1b1c9473d4e7f97ce1c94a608bd517a61c441fc8e7f0eda3a342d8954b10a6200c423812b20ea51442064beb865608b25f3cbf329822facab1821307e61d44a2694f90e1215b45f394c58b62473e2fa955f2a952f9ea6289f717ce16f4a128b63069a1a2c8e754f9a89a1d4483a94c513ee16f4a128b63069a53e2ab1cbf329822fac302822717aa16c4aa5885310060fe4206835106920d344f98b9116b61524ab0c6cb01f213dc0b58167096612bc8bcc08d02592fae5f58bcf0b6245e4aa5821307e61d44aafc847112204ac3f6952caabb1d44a24875caab316c4aaa528f86a24a3aaaac40b2122552aa60d5212abe0fe4a6085b11da65554aae8adb0426547483190d71cbe1ff4519858b07a621043a3868b15595556a90955f07f253045f98ed30e2e1c2457b8aff0ada2bbaa60cbf318825304aac9555042654742da90d70ffa162c4208e5f0e8e0f4c3458b8eaabf5484a7e8c4107f23b4c56d524ba496212a838c731037a41c2aaed2b9159955566119067160141c61d887eb216e41c4aaa555b817a05aaaacc70918ce318c2b694feaaaf479c440888b025642dcaaacfb50b92184aaa8c7250bce17745d084372aa1554e2f385dd0ada10ac5d095518cae13c2aa7c603043d)) (q (ReplayFast.packedGroup 6 0x15c6548c4f0e2247946134ca9838e17d42d8805719521c94a1a954b196a47944248fdd0e7242f42a580a30b7e3a1c0fe91eb0a4e05e48988c54a17f05e4a804ca980ae071c1e8911b27ea32a48f290bd9856453c6124ca98b62552c1e880570e2232a485e8c2a9c73175c1fe805714f21c4499c4daba1aa0092659c731238532960de840122d5221650191bd18921a0444249338cb2195c85c493184120ff402b85b12a96211c424884b025641ac42091e3196616f4050925f040605e40d789312755239e0bc92748baf32946d586030aa60ff402b88e724a229ec4cb8995181a2f842de81bd0e26175c05090d5217e479c2da8c490a96507c4998e392a8142fe1048881110604ac83590bf0451175e1ec85d7170949461fe80570b62552c4238849109604ac835884123c632cc05092510c0608243898221246e24c2928c2091f5e2f22659c60304120f6492880a3223632cc4755251a3ea1c4c8f38b6917e230128facbd916ba280c5e451e394be2964832c71323cd239e6528dab07fa015c4738a7b0b7a071ca129381170a2f843898603185a39ec89d9473113238c44208741056e393a473cca51b56239c3a4c5bd284a071c2a980570e72168c22285bd0b62552c425881710822124842906b0c0649d40bc8fb503fa419403687490d162d7489d8b6e8e931d2496c8472a0cb309489d8bd88fd306f420087e91f5d3ed6424906b108e04ac3018209014623ac0fe8cb382124942652cdab0412015c30688e7010e476c6528c51185a2e146068751174e1ee43dd8cb31082152c5018c48994b08242d8954b108e04ac7d785b12a96212c40b88411092421483588470256180c104860d180e2da45fc8751217a4afc659875f0afa15fc65285230a9613243a382bb08e24192473c3fd00ae29d453d8a670b62239caa58ca9217936ae1fe8057298a28a42d8954b1092212c84288410bea16c47338dab1575399e04391db033e2a8456191bd14061a044428adc87fb015c1fe8fb518bd20ee02181a487fb0ff42a494e1041220ec7da85b90366015c6068faf0c061ee43dd906b21b2430473381dc87fb538441d8fb500ae31441fe8c0c8d7b180c35e4e398b3a164c34c94d68baf0a9c60694a51c710ff630182090c1a30b43a894e3174e0ff42a585430f721ef43e08c4918ae1fbc41184a524d20fa42eb831f1949225e98f839b0ad920ee41d8fb500ae538410490a518b6180ca9e8be1112e2e141e78e5e912f30b4a66889727c605e43dd931f108243643078c489ccf01b40b5483b9f6a015c62880571f6a20eca7046bd8d7a038c89e875e907730b43a88603041216e40d9860d2a7a2f84a7185230a96150c6248c57094a111c8f18b85079e32a437a8bbb1076399c44988110e7a405a8f1c5b923c61a2c03e857f23ea46a2a71c7510412183465987b9299a4f8aa70cfb5298b015c5724fb580ae3ed4a6291a129bf0ffc61754cf9f5e303a7dacfb5298b015c57385b92a96211c095805724ae2b3aa60c6f52a25520e2a5849ea60f149c08a92e491d7152c860816291cf16c4475954b1092082447380570c1a4c1c53a8a670ea2152c659530791d63ed62d8954b10964364424906b108e04ac2fa8fb4a5b31084958c7090ae542f6424906b041218343a894c5257d3ed610490c125b123ae02b8acf0bea015c514855129c6211a473c5f50b62015c85e88eb11ce520caa588471092212c40d884121b24c1ca6081b30f4e4ac45c18c4f131a26441e78c0b0e623ed498454c194ea453c53c530794e64c1c623548395be4fd6571914f15b942f602b8713217a54f499cd1e514cd4b0e114810902cd42f62fa80571452154442490851b5744ec56748e791ce23ae02b8abb14b22f6c82e884920d62aec104860d179a1d4495f8cad2989239e2ad85b100ae42f46d588e711d6552c42590d9108e04ac10492d9255b3ebc52f48eb8b62552c424906b041217d486048e78bea2b7c47588e714522b0c29881b30aa21cc4423884910964b2440d884121b23ed26d5c5f50b620f3c95685310c22211c424884b025641ac420881721b24b0c10490c104124b64523868b0e8e162c2c382291b5611d296cc209036607746d58228a5872a843d38a28a17b17d42d88add14e608240d9905d108e2124425812b20d6436411481dd021201b485e52ad94ea1e9c5bf529ba5364afa8c4d161111545462df85f50b624b0c8a892c902f210842919188a4cb153c38985f50b6218349325267814205aa932c731037a479c96491511102117c419520b87a2071c0fd926d2905461e2988c46a2c342dc862515f8d72366417e83031de53f0e0d98fc30451447e38891e4a23b151c21584f29e87029434c8f4325b54136032904ca1cb1c7491950e38bea438a86bc453025941c62938c28a0cb30145d38c249f6b5074385870f2671307602c802496db16fc2a3849e958f16ac9564a038b6a49924fcc54902d523f62d5871123cd227e20691ab044121ee099822090f3499c27948638142080c3dfc2db05a6071495547a3813a066c0fd45c38d021d02231c61910f1038e30080e30441015e23185c300ae308c83380571601170e02b846318820fcc10989f920c6102c54187f907a204ac730822d0eda39ac1958e4c88c71efc2d887a311fa0fcc2d8805713f20dec306889f0e6206f45d390712aae) (q (ReplayFast.packedGroup 6 0x1dee89390c88e93099413083cc8e5305840b581090a46141a31ac7fb20d6460a23bc891081511862a38e7e87fb06cca94416380ae058c62f805702c60ff4607846118ba4c3457343fd80ae058c1fe8a7d08c2317462f8ae71f62212c40b88491fba45f45f183d1038e446c625863518a621048358847025608242f885ab133e152423b856302f2508c83981fb170e1644036868b0e7e161c837847506d214ac905876118b111de2a481c722fa2f8c1e8911b189608242d5927502f211dca11868b170d11de1e881790aba41cc0fd859100da11dc239852b0b12316486f82288c6b16ac2568531084605e4a1181fb170e01b4a2d446180ae058c62f8ae70bee16c4309884702560824a67816300ae0ff453e8ae70bee16c4309884b108221248358847025608242de81c7284a2e1c2308c4b0d161d1c2c594df045511862fb82090146464222fc0d125f5058e22f846102c616ac388854f00ae152439487b70c6a1d2460687310ef622048f3477b837a18345ce474980ae11840b1845f0c6a1ca43db854904121d2438885fb0ef62f840c6917d10623f743da888304462fc4068926717091dee3a483d108c2015c0b1845f0c6a265c2a485ab0e2217ec2ad854f185a405c449889b177620bc25191310abe05e4210950103f6025c3bd84f50d961b1c1438ece8ef70f440fd80972a0203e4078920b1cfa0da42ef83a3073e13c432b82868c6b152410487110bf618d47d8472988c2152422f874902c616ac38885fb00ae183405185bf126223ac60681bd0e621dec340873f0e52220c0bc947a91d7156c4758fb092631d242df80a308be058c2d587110bf6015c0e381fd02f244c47ee882d1092226480b8fb118591ede0b1871100ae31248f28c2488bf11843a494c502c61c442ad80570f6e2b7422f87251576499456189310d162a84050950102f224b42368d5e88bf152447688e90e2217ec3068a47158606f4398845f0d021a2c55080a107aa508c0b5816905b21e8c0ca80f100c6009222fc5ab0a9e1cfc3a28881111620cc85b845f0c21291e5238931959e16ac38885fb110a1ee444188490e7e4e3c57084af1261291e1e8854911da1a043458aa101421e8ca11942502d60b6c0ca80f1072651aa498c58b29a6084c08483ff046122163a885fb23bd1ede3a494c500ae058c2d587110bf6028c2df87b71586071c0fe8179226220b444c8a768f6f1c4465a474982c611841fe8057145208242a485ab0e2217ec53d954b0c6b488442484212051058e02b8461148e18d4571820918b617d42d8954b109241ac860884b1082211c09585490e92311c3db8c0b037a280c1148b83021202840b147b7948e18d402b8c5b15c616c4aa5884920d61d24623884b10821edca1a8bf124ea42fc5c147b7948e18d402b846118b62b8c2d8954b04121d241e88c4718b616c4aa58849210a41ac5718c2b210205e4a808b830d1615245718c5b0bea4304615875121021d7c0bc86b903f613d49c88e748e93212483585bf11ce3ed231ac46100ae18342a487490c6a29cc30187b70b6a22144988be1181a1c4c0de873123ce220444190850eba17345cec833088a111c8548c569263221402b84610e92152431a8a730f6e16d430182092a9624c442483d920d60284860816a910b015c23087490a9218d453987b70b6a18142de8087033e43245ce8b85181a22142ebc7310bad2e7638485b50412015caa58847109604aca97868b1f5e2da23dbc209180a31242d887b72a9529ce3a48057298a2b0c5398abb21162b3a539cac30e6216c40438e670bae2a8231ad31f033a067c31a474988c216f402b822723b6071ca1293810e922f845c28b9d006a0a0ca3a4749a3b61d2465446518d960c5a31ac56d17da29cc32886349953071c9c085bd284a476c230854900ae53144748abb154217d43898a7315ba2fc4441908514ef428c5674a738b7a18142a9931f0856028caa98197093240ec06184b32239291e1fe805714f2015c1fe8a29041229ec6548a730b6a552c423812b255a118402b83fd145229ec6548a730b6a552c424906b148e4ce453d870911ce432a523c05707fa29ec99c859108c2152402b83fd1452082453d85f5195229cc2da954b109241ac860884b102e2104423812b0e121c4c52c8e871c721a2c52383cf1cca14ac8548a769c7315241fe805714e616d471c84210a9229cc03684730b124b0a743c60511ce15d271cc163021246b41144ca988c20ff402b931f02f229ec51485b12a96212483592748e53404439484988baf22043f28ca488c3175c02b846118b616ac388854f298a180c62883fd14f618346548c0d037a1cc471c854b014616fc3bd86810e7e1d1444084211066111424c4e398e62316c2d58c5128423122654c5ab298a180c104805707fa29ec0e38ca91892028c2df81fd02f244c441892fb0f6a463a654c5ab0e22531430180570846157c4168899202e30b2230c5b10bae015c3068e3919523a1c56f8c07189e06f4398854f0e224884aa58847109623ac419884108c2310a743c5b11d0e552c85e88eb90923f748358847025608242fa85b1014616fc4758fb5021205e41149131037a302a85ec5b12a96212c42085f5217a1c448f691e7180942f62d8954b108e04ac1048faf18153a1e57193f515861c440518cb58e624542654ce390bae) (ReplayFast.packedGroup 6 0x2c8ead78b22a9e7070c1224d0b8ea21c4c1af873129e6172489c915b112615ec68554f38e620f9c88a94f30fe12c8e5918b26ab63032409355af8e261c5c5a855ad9afe04c468455ab8bfe037a407c3f907ea0fc45944081901e1e2c0404b238e222c8a74cc2fd1d314b2e96589d2ab53120402f845aa5af50d41fc83f116721c4459a52d5838e070c2024fdf83823f7a965c71125953a6e74d92d725aa3bd274dcea11d720bdc74d482b8e22405c4158bf4a28b085c1224e239c4645147af53bd9d560dfc7a446db8db649e2824c1c704020f2c04580a32215407601593bd203a3e9a50ad0492949274e4e98a14ab4f05e483654d9841a4afc1f480d129b13f5e2d7853128c63f5c9a655a583560802ad1c68b0a564cfaad0c20d28a5567e3a89452ab3b1d4410247b78f6e103250ec3f3212528268a3886693a728744e98867228e2822acdc25500ad566680b817906ba1c241d2559780de487aacac0690541563eac790f4ab270b7418955918bea16cc3db90f4a3b31cc48ec558fa2c220024f6c75113d956360e280931fc14a369468772ab1742dc43355898d8e18da814c5af088e40a2ac3d08d11d5561607980fb0049560e293934d234e211aac0c673203d4ffe2aa85570bc2178c9ff557f8ca61102abec4c308d2109229cc4ff0a710a8e2ca83bd05450f8673783e11c8941261de9048aaf71b2c27a42a3a05e0a8c03385a2a62f55ec72c93171b9d55eeabd832b067a38daabdcdc31b830c946e04f51989214b462b4ea986124f82710ce311c9e0aa471d4e1f9c42387c75e83811d5138867a88e2106fe38a27a8c38306fa3d42abcc1351afd55de0b78190aaeb1be41b25573a6924d1c24c5571839e53142f5824caadf0454ab6c1bd045d55ae329869aaad316fc81d802501261262ab3c10929a5511602c877ea59b08541225077a0ee4b329c1c11507f208b49c19444a1d30714127811b0489013e05185bf0c0a10ac98f8547009e12640cb903b01e243a2ab2c3b706e1558e25a8520aac3005400d8126aabf0c3ca4a8316aaaf17c42f985f715e5554e38c8fdaaa9f18043018c66aa8f1a0499fc5b1267d54ee389953aaa8316c48cd5409841250229b5d36b028d54fe1a693f8aa7b18fc235800127321092a99d497062a0a0aa98cfd9210154be01f952d8caa0a22a94c5590aa606aa0eac5ff01ba075495f54af873a52baa8ec053004e04c404153bb8c7619a49dd5467818e0bba6d6c52f28cd363e6d68d8ea70b39f4a9f85728e6f1cdc9c281cd049915c62de8570aa270d7c7a64345851e0d12a71c5190a3a115c0914d339a66004c15054e1873251caa6fc05d058202ba9bdce9f1d5a0ac47484dad9b5a4dec17f8db69b5b0c141808da09b1f3ae46c7937a9ae335c41958daca9af3a2c1958dcca21719ec88554cd8d660ba2939c5f30a6a18528d3c60b0be649ca893d1a722f520d629b91268afb0fc49bf45018afa140441a54c58e721dcaa51c59f04895246327869aa8f70c24a3c543b80c201942d181f107b53f6e1068fdaa5c30fdc0de912d841244b2948c6ab208d076e0db81db081547662d892e0a34b0fcc10985b128764764948812b028646925d3cba7213a4312a3ac21307e608b2878c22f045a15ec878464d903e04ac32650df8f7a437c41185770a15519e2fa86149c7b14bc2e2ce3d108e17128dcc5a7237131862d88c60a59b16a49665429829a50a281bc6b5294540d61e09035206e0bba9afc55326bd44de2da9136a47316e491c45cb8a5a172a992c1c92649489e2d59226a8c317d4435545789621ada91ec5f528ce552a2e2c10d0a5e515c30b85c90b8a15dc116923d2921517e063930aa8b714dc9c554578a5e185471e8846a8ab1bd437784f4a87f1b2c6f9c54509ed363e1818d8e9aeb35d409e8df2a84315642ab8374a7eb47bc2834e3d903e04ac086822f045a162471e53e38b66552a5f3c4af0a7a2f9c87c520b8b62482a9d5d0910c2d4d4e09590bca673167c1e5516b87aa45aa986c54128bd4ab634a92ac8203011408052fb87f2459a96cc34f02914b0e2fa913aa55b1a3c31b52958d9613dc25894a306294a460d9943ea5131b84898527783d20b6293ac52f188949965c3868b00f645dc23a8c59088a42fa92fc26528ad49460498fe2a49712bc28e520b8be251528f1c75123bf17d4aa591c39fae1d7a8dcc5f10abd46b6257853d09ed46461ab8359153145ae0538fe2a2a3151437b5131895e4a525dac81f025617542e88bb4887310e42b7485f8a6e01e48dc48098d1a1094404885e8c9b043432685890a1542f610990bc8a7712bc29d9278a24f01e40a4511d8f7a04ac411884726a6141a878c5c90c21437e3de812b1046211c9aa50bf895e14f486950bd82164a22854c4af10e1422e2a190d2a0df115487745a58bee1692814c52b24964e3a808c717252241a45f847a387aa1e8a7efc59b038a43c27dac4550b453a1e7ef8fb09cff1a2c3a34e67a11e427a652c731194938e60e0819503f938ce1ff8bf88e5303443944cb587fe4682061c0c3020932a6052846097db43242ba85bb201d061e2f881870e2e51825d8c61f06ed2e762de92770ade10e40124a77809206aa136c64704d90f9602583e494e7200485b938a948f2244206493182f242ca475c56f1c6643223dbcbb11001013e2df819d009d))))) (q (q (q (ReplayFast.packedGroup 6 0x3b028a3c41b25b625fc29585b1228e5824308514788364b6c4bf852b228e242c0e180a1109242144cf85f511da44ec80b89490e2220144c951478b62185c423812b20db045494548a390ee22bc46391471146265a4d3c1851055228e20d92db12fe14ac4d3898708364b6c4bf852b20da106c96d897f0ab6228c209899f11da439e2f9852b271a2124842913b1096436440d88470ea21a1c34185b9041a4794ac1873d0e16160423249a78836107c2a488ed133e439c4d388490c0a41ac27980d1257d451e43b88af118e106c96d897f132e16e48a3852b088e106c9c58849109641ac842881708de23b44cf85f7202e1d4484092bf0ebe1c240bc84c90aea18144c3514792fe451c4cb5215880655c28eec75d210a477243bc997118e14bcb0488771f7225fc4cf938d1092421489d894911da106c80b911f241f1c24af7899290ef04bcb0488c70a5e106c20e88c3241e581c425806d00f221044bf8699093a16ec4c9899f242a21dab04c5f711d9581e46188c70a5e04bc907884b21b2414443bc9531186007c00c812710ee242c20192d9839e095c125407780ee043c96c519381b6464a9dec5a723d94476223852b223946062b98992a28f14ac836c9a711d926a6423947c934f264c2f8820d030a41b4873498ba77a3d7a4b4c213041a234a3d9d0b70f66475c7d8890091ef16e487a9181259d231e4b488f7118e269c2d9898b135226968a3954a92ab094c02b48f791ee269a442cac70e22221444148f7931623dc2aa841d10ce214c401896921ea2554a0585bd134a447c4d456058b7a15baae4c5b102f25722afdc5b12b9157be2de9604aa5f0b3ca9754b3839e50c29abc5e30b454cae2ec866ea3ab16bc8ea52ab81ee49fe04d816a9a771a7c32386bf1a764e82818c6c92061487632b8636806f18f42358036a3a708f4a5951c9833e4c7a899c13319e1442e05e932b0efd436e0db933321b64d5a866c19f22652f1668f82af1d252f0e16992ab05b52ebe9c78447255d2ade12285e92199295624f849b085e40ea49dcbc512762eba4f8c00b051524ee55b893b14aa16cc2be8034927b06dc398941d243a414238dd21105ad118e231871a927724ec5e2927f13e200d47d88853100624f25dfc35123a52ef6227940a92772f1493f89f117862adc5d7820d12762efc5d2d5fb24e524ee5e285f712762ef498f81792392219c5e24b1981ba49cc7ec821a927749fc4f88bc528b62f1493f89f1156e24ec5d2910f006924f61a891d3175d24eeb038a9922162c645e2927f13e2214c3cc884920d614dcb04806d013a024401a8b19038649fc4f8893d127657bc7f58109032558261e981c3178a2adc2fb85bd040205e48598baeac0f2f1493f89f11096205c42085370b5e01ec8c85605833e15ca885d27f156e089c12a910aa3231a2c8768e7ea217211c0959605221646445d28fbd0069464693f89f1178a0f4c01a919126d5442e93f89f10b7a442c0ff5605978a212483588e6ac0705e42d2527f806a49fc55b55ff8216466a93fcbc510ce214c40185f7175e45b454c927f21ea2e9293fd5ff178616f493f94250f5641ac127812b10922c64b00c6130af6420aaffd1471f6149fe050950b02f242cc55b510b838e070c5d2907f1631173e38485708b97172c40885cf24fd16a6810910a811316a42118525088e0222afec55925dd57ee7ec9120ab1b177435b43898e2e0e229acc0a3223656340fd81c126b157e60db9103a3ae1e9488155f78e660dca108c0dd042157d636c86b6abe7028412a55f19db60adc763556f880255baab3c4a32acd08a611488470af618429aacec91be20cbc77a4e2b856a38aa93cc53f24f12136313869a829316cc03b834f0a5e043c0a487950f2e207c4269354976f18045db50a187de42828aac20903664552af7c403163157b686d92cea9c7538c0945043808e410aaf5c653249957a62d183bf29750206029802d0c8a11a4abe81390101579e2de90b8a073391417b8e4e806f00dc81c429580aa19a415982948153016c0f380a886cf05bc1b34e898756074c1ee4041808247a2741ce8908d63a0aaf2c2f51c89578e178865b0d9d578617881029caf1174055487d82de1be41c0887c9c93392418182fd1c81392672482f51cad577e4338853100644aaaeec2091765576e3c880e8abb335042b955d7a3a248da8f9c803224544f689e9080884f192c21391f304dd575692985eb2481574e8f085a28e53111c25287291fa95746223852d0a15037e25280de94e729cc20755bd869656f2887c3f506a2443a2b0c1850ac1573e2dc857cab9b094c0b155cb86921042ae4c7112175571e07185d525bd51fe301818328fd571600980fea9ef180406e94f6ab87043c0c951d1a3a205e40eb519582564652ae0c09d04014dae8ba886696cb4dac30a48398ea2153c388883911362d925dbc20901ba14a45db55bf8e124792853c349214d56f606d814aa95f02841004bb387f22eca9a4c57b2a95438e10990e2a24f17a42ef8547085e03dc2794f1589c24d2270cc65f295d0f0e13282610785385625291270a0d340e70c8e1508d6340a680cd0108d6384269bcf1508d634daaddc605085613c27f0c3d5014e3f821a2c34f068956e6969830f006941de0c2807d20ed56de1f894e6a39b473430955b5a1264172ad9c0bf01fd) (ReplayFast.packedGroup 6 0x212c86c88410c1e24642d8841b04ae075c036846b00463edc91b91e70e564a844a78941039e0f3c20182db274e3daa011c8e50bee14ac45f938b10923f742d881d708d615844b8884b21b22104307891900da1a0420d80110c5e008c00f870900e215d40bc81a3259e253c1e782db1ece09cc379815d05de24ac77b8d9880e31cf42fb852b271621247ee85b108d615844b8807100ea1a1c341884b21b22104842881b108e207c45084130c0a25ec4b390fd0e16132c2529397099a119435d80b70362487a284c8e50a564e2c4258841083648643a092c712e21c240bc85090ae9075e295938b10964364420881720b6075c91b818512e24744284c60512ce12942844229919e01dc4b188e510ce214c4018621125608a44b2841106ae34b4455422980ee23944b18621125618bc00f82eb10ce214c4018849210a211c40f8077220a253c48f822912e2093c81c88d312f508a603b88c7003e00644558127021e08a490a462180ee2394433884b108221247ee85f7038616c420d862f0c66007c310801911ae1d0c8f3872b129e50c448f85bf12e225948be91ed1282259c1e888210e420bbc0938e011e0a0c7479448d780ee2394433884b1082070c2d888d70e8e1caca1885bd12e22386388897a91af1c2439e88d712821c4c4bd48d790ce212c420841b2bde25c4563897a8a13214c4018847103e56d42088329064e1422469c7110eb5233e03b8906917b082411645798a4e17cc2bc85870c2247bc87b48b981463f8a45ac06d0d0246a2452c5af24d2207c4d445c587f21712326c3f52b6908a636895d0821b17dc104852f021a437c3268228902b17dc8b147b382f21c244b445f18a564982238c2cd296101de2388077118e17c445e88b5102a083443385f71092214c8358803043e43d40bc88b90f66255c69688a49173106c2b9870923ca257a40ac5b10022008c00f8019102a0fbc46788b9116d233e7dc8d2d11ae229c29793ab2a3522d645a8900919317ec47048b58be2106c10688c911a617f44ae88cf07de3ee46968925116a0d6420387fb20d6448411089a301a2036c2a284f50d9624e2470c5ab0ea21c448ee48d3841a257446789af07de3ee46968925116a0d6420387fb20d6448423a89a2919322f420d88c9135e34044ae48c9841a440c85281b712bd22f62df85bb0f6624044ae88cf2bf226ba3d9c0110046007c00c87b3116e205445cd59112091ece433884910a641ac40190f5117a475c4ab45f18836378448988d30b7617c43d988c9114a4b6c8b688b88f67573c2f8c0110046007c00c88b711c217c43d9889b02da2412469ca09116e1ce4a59825311a646940b188a69227240439c820d119e244c2dd89af214a26d2489d4b320c6244a6f0c555083a2362680c8f721ea05e43fe92990ae529ce12781c3223526861f7889e92d344f480b48a99216274a452c555083a219c424885320d6200c8eb90f51216229446c88a89217219c479c85310062efa46cc5bf2815141e40d8fd488e301dc23888ef14122682238c07708e223642388507118e01dc2f984a50a5623cc4b4938311a523ce2d7947d108e207c93486d1272e0424317801f0c52006490a82ef1215141e03b84710a0e23662d7857c8a0f231c03b84710a0e14ac45383f106a229ca283c52b0c5e007c17785af083615f447985491042236427dc2df1e1511c603b841b08e2268c2838549136a24043a8820d104224e427d889316b31fb4412c3f128a513ee30187510836107c80b875f0e221ae427d89ae9043152407c957a8a0f231c03b88b5021e141c3fc881f2ba21b4445a862f003e18a400c82ef024e0d44a268913242a0a946f583311bc1141e5df88b488eb181474a4471918e01dc25e85250a0e22d42a6847508e211ac087841b003e00640938e1088e3231c25e854d0a4a11d445a841b0022007c00c84710156049c0878d0088e3149422388130b6a20844128817100611c421189af123e43d44ae48138a4a1294223926288eb22d429284a50b6a111c5ac84751026207c9314b598a4a111c45a84a5097a004400f890101fe083406e91210f56207c9988da292ff0834890491f8aaa10742de940a8a0f149425284470a0e244ca8388250f820454a3a450792fe093c467891f0a4a129422392690a0e1b440848b59242a25725acc73107de43d40db87f90fca4c124bfc91f0a4a129422392690a0e18bc00f82ef12a70cdc1958e40923f47cc412490b854a228e29284a5088e49a4760850690ef151436595ba80ef265c2d888c7114622bc2978877123e582430888530f32242c03b88c29217228c4578877123e231c4cb85b10a5e5824308884b102e45dc4bf88411092106c2aa841d0b7e502c4a991bd23ce1a0424b8545130e23b4384881b20d6106c1068b5929ee05e42ae9180878b1c4456383c5202d228e4cb8877118e106c31486211146242c4bf869b0a563a8c4cf85f5271a2124842913b23ca447c90789489d47247c4bf868b0022006446180af04a601f4688490b9146242c75195cc9147228c4bf8ea30a96230c4bf85b1083610744cf85f5223e264c2dd849900da479483d91cc9147247c295868b133e17d49c688491096421442088172276280c8ea894912a601f446188ed049e476c80b8711132521de4638877115e228c4619147132d3b0619e832b066e)) (q (ReplayFast.packedGroup 6 0x9c46378673196e0adc6714c6f84e20a9c01b8793198a4f2c14f8c7718de0eec81a839e98ef31dc1948cbe98ef0ad41948c7898df32e415a8c7684e331bc76d8c7519261e4c6628c6f190209c415382bb005e03446728ce919aa338c1c69581090a33446468cdd04ba05bc05b8053082a15743ba880710ad324e1cc8cd4890b17842a985d92422403424284f69903098c2ab85550d56196c31b4c6f8ce631bc15d8ce298df31d43c98cc5007e15542ac826300ba00940638c8d006e19261958ce684e300dc3c98cc504c60dec2aa8559194209c46408673193a0aec637803f00ba0094063864899030dec3c98cc504e200dc65082a71db631bc15d8c9d2b0219261958c8084e30a9c13185570aaa154c77b8c9305fe0adc15a8c9d18de560433993911902326c05b81330c9609c43e4879101d2327c355919e806f1e4c6628037192e33b464083230c92325201bc793198a4eb401b4cbb855232ea676c793275a331201bc0370646323201bce9519da3bdc3c98cc501a200da324c6791f8a004c71f82a0806f0bc4358826306f6155c2aa8cd5196e330418b86790c9e18dc7778ce30c9219641d38ce90f9233741dc880d006e0a7c1628c749d2b1e4c9b28cc499db1e4c66293ad19da1ac413185570aaa19e431b827f26c933b664683231981327e64f84c919351e4e74a86ed0f251926a8c82710c9233b277bc031005e324a3c9cc991d2a0bd405c802f1dee338467281410d46131c07487930dd21e04671863b0d813bde3728e949ddf155c2aa92829db70b049e54ed1847a094a65dc2b119753b0618c8cc09d470afc66a4e9d8aae154c7fb4e95863e339a6f9d2111be64032748c545093d3a06374867327fd39fe2a985590b36163cad24e41859a54b253bc5530b2e163c24e849f09c24842336c5530ab229da156c641055a3902327c66d0c9d392e1dd93c89c8319a43464e3f879e0a92327c5570aaa193c9404e3580a604dc0414d9da0620c4a60ec03b0aaa156405e8c1c9077154c2ac883a8a7304e429c4d998c0a13da29cc4c30a710bf67998da105fa3bd26c8d15f1b320bd47814d8b9b160bfc18182f51d39362e6c58d9105e636726c5c2f70602362a65ec2ff060632f270dc0bd2615384684e90bc9c030824a0b4df78b2e144c2f64deb9896108c62e4de9a5c6314a042c02b04d64f5c04248278cd6407229ccd7908d23ffc4138538906b1c44a8a4583821220d2151c5a1054514062c18500922700b4a9e41d58a6a075242fc5b710bd00e601c891280e3169c0384de18b724b3a06fc5ff01bd367e06391d29b2b089c12945f98a8e4aaa044c5f9011116b63ab95f4884f00e421345618b5a15826bcc6452af935b62f993bc8853192c214436787020d9a69ec1511e29349e0a694b68db712d436d4d01807e537a60cc2c727cd305637d9212982317dcaa744bb861a4dba066c0cd09752e766cf8022965b0d441a5803494c3407c3129046828b16d40a24a478c0a2e72431d42510c527fe2dc90ae935f182ca6a49a98b663eaa268c5f309a1268e2da8e7e92cf067ca87465181f219424b2c0a51f9d10a601c842892bf0b540f982d692bb0a94033902092af189415249418412514249cc2130bea291a495c1c32702471a492c03b1565246601d80c102b603f2489c64b25fe09ba483ca1503ee0f7a47dc047088613b498e91e88873181421c48e191c2349c76382bb1db5238647082af05623542470cd3d05663c9246ec8e111ba4dea470d5f11d21237615482ad1e49007e131800b003e031c7f44249a836092246bc6472741037e29480de8493092410b82e6919f233c777832b1bd1233e19283231c35231e18188c7064a0c8c6bc48c79b2a0cac6b648ab9da23d1c19e8df69143228471f831f1c69228619283191c9521ee22e845a8e7b38ec72783251cf11a1e5a7871116a51a0e5a28711168118ce2fb940888ef17dc10695cf08ee27fc3198b2d07e62244433840d108e2124095906b10f651d2319d5cf08ee27fc530820d0bee0fc45df83511002227c85b80dd10d618cc60a8c112152306223bca61041a17dc3418b2d07e611da341c3f10bee102c9bf87fb0b5e41ac60890b302f24712319c5f707e24dfc20585af0ff62004608906b216e42cc30a81790a5e47144ff46218a4e1294a3295828b8b03e4365854910421bdc9c88164843b17f406c818b0439142613983d505a5133608a954489970f54a5744658e121c44af789d280ef06f403b441384e63fe2114c41b0e121c4c38888dd2bde23ea0ebc6810e221d0203bc1152a81008e0118077118e08a40b18963044e25e412988e510ce211c0958fbd129e155420e940b0b7e075a114c07712c6008c46388ab12f214bc2e241d792ca14ac2fb811507f25022011c077004625e203ac731036e20ca038c1852175008e46785b100ee231c20d841d045222fc011807100da01d4309884b03ae1c2420989710b7612742b9868129f1104e03b88bf118e008c47081d78b6201dc03a86131096210420e91e71f6e48dc4a7872b039e40cc4b891b111c901d62fb88e480e323942d8841b0bee219c8e6884b02f2061442090d912e2416c2dd92b1246d008e4b188bf12ca14ac9c588471092207c40d88e50bee142401181d7083601b403c846b11563a042a4872912cd008e4b188bf0a121a04472852b2716) (q (ReplayFast.packedGroup 6 0x1ce43aa83df29160f1c80f88691f8d255e1f88a3890fb155439c83ed03e21d543a585dd10fa255c1fc8713124e1c947148f5f07a628545c489ff07e22cd24ffc603049e274c8a58c3d13fe2e2a5c4d07515f928563a585fb1f9a06345558a95049e2b644ea89ffa2760d64a214957838e529c0f583c690fb0fe42aa887d0bd6494c0f88a890c0617ac929874b2272226c85b8867166d21f62f5855524a61d542ee83f310fa529c49387252b5e39ea493c5bd209d21f61f985eb0aaa494c0e3873907da178c2ee83c710fa0f32483d36d1e9d21f61e9887d1cf61c942de8a1490fb1c24ad792c50b7a406c85c455587e215523b7c063265115561fa81f10e96452c600438b8c061d2c2ee906b210a087c8c6875c840b1d9c73741f18ece08142ee87550aaa1dbc43e81f116720824a9189071cde30fc1c58a7083e308142ee87550aaa1dbc43e81f106e642841ed8b312a4639bc1c58c2083e308143b781f107a621f41298e6e920f060c4ff487d87f20fc459c44859ef20c7c19584848edf1d5c78f89070eca3d720f8c2050aaa07c43b783b716151dbe104876e908b1d9c7a9476f908a0fcc3ab887d1ea61dbc7ae8907863e0cac77d94671bf121f642283f30e963d4ca0b84070ede1fe47ae87ed10af0cdc1f4484596f60ede1a68f1e871707dc0f5904e83e308142aa85e3071607c41ef81f703d6211442b8b0b07e21d9c1db4857908a08343aa85dd07e6215ca91904f1719215e1db876f069a505c390c7211d9121165bd8b3907f20d3410483b7282e3b243b78721867a3cd20f8c5e30aaa08141c583df03e21d542ee8e4f1c761c840f78d0d055e2dec58583f30e7a1dbc73747219c3a0634827834d171907c60fc85bd03e2393c6868e1d1c7606341578b8c8717285448383df0b7a07c41ec87250772397470e83811cf508162aa87550eae17ac2f18721108a1ce40e78403049a0814a33885704ae04740ab814f02a6008c43e838b2a6600341bb886f878e241c1e6438b90fa1ce43a487550eae21bc1c582bf079921f618792d312750e2e2fb87550bba3f1ca5383b9001a21f44908723124e099c145886707164a544248bed20d62a048a48c3e924f50dc16b49218cb64c4a43ec31512760d2417e486f8e920f2c1e38299294e18dc42883151276364417e4857840a1c842aa824f10ad21a630d800d05122e4c711485790ce214c401841108160fc41a88a0c90a3196c32b8e22840b08141f88c40840b211420187210aaa1d541028851294e38940c18a8290a315543908845040a1d5c20185eb039e0934a338739078e0f347838a831882095c0c182df029e389449d830f057e0124a9942058806073c39c85e3049e287c1a88205078e0f340fb83d314290816620874b06ba08143f787fb081921163b38555108a1d541b990a11412308a422c7210aaa300c422824f1882443c506484598060f6c1fa8f528e4317ac9298721048e070c1ed8e5e8e431d5c3b78e790e421e4e6e387918656393a390d4671c8a0c7c72746498fda1fe22aacadb07e21d5c3b287671ef21554a338e0306563caa2aac3f11e0e0c7c79544859c06519c783443b85663cc21dbcedf1e560aa415882af1d623dd46a9803f1c8100a6014887c84e30d7c7a4426b8c8e4e7c422425d8026255a074c751041a455c1f4407f87a2080201bc23d02ae0952002c005006e1e4c66282630aae15542cb859900fe1aac074826b04e240d412e867f243a0ea2138c5570aa651bc1d3426b99b200dc1948ce684bb155c2ac83b706f1096e2ab85530e4103a6377807f84b60014074825d006e034418b826b19ca10ec13884c7099201fa21dca990aa6194c13884bd0d3210ea138d39d0d3e339a135cce504b603a400280d1062e0dec77b825d04d61f2c3c080370f263314324837b0c8e154c6738ce3191a1a7c63b930f273a337422e84bd08761874823425d84ba001401b8cbf0f263314068831706563fd4642425d800a00dc3c98cc5197e0caca0d8c8481d30bfc0028793198a32f41788037197e4a44637400581d200dc3c98cc50b2e1664002825d05e209c441e425d800a096c3c98cc515320c24672825b000a03a401b837b19aa0e341cc8c9919d2339c6688ce30df205bc12e869f0c8600bc2a98665090a1c44490885b0f421f74abb8e892ae912164938868800b121413c825b006e1e4c66282630aaa15643c880c7004a016406885e10aa617646f980048f2300dc3c882bf10a2330c1918c9090a30c941958c86907b0c0c672479199ae0cac644448581d200dc3c98cc50b2e16646408ea30cfd09c632d8c81050e214433f40e981a2176413885e1090a13e412d80370aa603a416793e105e2339464c8ce719ba191463b802f099221b45c48fff0aba1094674845d27ca19cc1928cc081d30344138848504b600dc002407f8dea33aa002cce518ea32646738cdd060604f40138645099231dc436886f1ffe1e1c3c8885701d203b4002818500fd09c632a8793198a03442f085d90d56320418486910de2350427986ce84b700dc3c98cc50b2e1664138825b1926096c63c86ef1975096e63c82a9196e31e4158825b006e034464c8cd519ca339c671838d07321a7c335848519a233a466e86f90c86157420a883d101a215a649cc810dde19fa63cc271198131de34f84c90d8131be1958c8484e3) (ReplayFast.packedGroup 6 0x292e74d831117322a645258aaf172a41dc5cb4ebd808a54b25f2c159007a54bc6c783170dd2047475e80352a5e33ac2a19131264214748b490ef26460fb42ed859108aa4f9484683df1c462f945cd4ebd802e003c05786e91f913ab67518e89023a33ac75e803d258254bc168826529863ab275ece951d7a097c71f4ebd823a150c0b28ea30d2e33ac75e82c317d24a1275ece951c7f047437090ef242a115c71f4ead82b24b046c7831712513a96132825f1c3d3a8e37093889d3314c49c54e95849e3a263708b629cbb33ac960816897d304740b280f524124c94a6d4be58816200485b9557212a18545f2853117d138fe1ed8bc29c6716cc8e64b63823a150c28e90ef0bd2528a5b0c731267d2d7e5b18b5f0a622d82426c61f109938a60048013020919a602a866925ed38962c885930cfd37ce788832b1bd933ae20f8cea9b4f0bd47864d9b9c6239141798e4e9b33107420f85190045365e16693f09b2303041754b7196ea2de45b988a516e133ae20e8ceb0045363600e93f685fb0bf46c68d9105ea36da6c8cf0f1b1b0c0c17b8d9a9b170c8c7614ced8c4e1ceca1e4ceb8a86146a010c00f004206aa673c015001206aa66bc11d28e131d66c58c7499870b9ca0d8cc1819609125d8d28519822ec24f8c2e905ce18744f84c7598ea330c1828e989987363417d8d969983006c00680fc807b07a401e81a2997f00fc1414cbd828604dc6ba4cbb8c3648aa21ac435093532e6aea93a50495328636895d4993f067c0fd4c9d8cf64f2a64dc11f1fa5012602494a7192f187c14449ed841a27b264ac1c524a1324e79282b51d5932463218ffc99130fbc879864908151e86334921e8f031b043c087a0990f16fc9014c858d96208407c85490ca20c5480690371b311a863a786a10ebd31e610081fb0386095263bc603216131d66c58ea51df20be46d34c6fa2e61d1a61fc80f187e0fec2008b32987f38cc5954c218a2a09325c6c3ef1da52e2e1ea95c09713180c88944258c8a00cc2124b5d818e049a5abcb570276050c67c4b579a1204e46e14ab19ca6343c09e8d84943b190415c8fa692bb0db438349498c0a2d5a4a3c6052401250e38f90c8913b08343019543202d21f671194a7131521be1f08e5c90d72acc004877e90d30344ac9479f801248fa338c6cb01f213da242d44f202d11be14c83ca8717002c916416d8f3e1214434820d02da11bc338886f0b7a0e2c424886a90df1d2c43e46718eaa0834301874b0bba21f449381790ce111be3cf848510d20834301816d0e9611bc44e867190de087a237c16d0f3e1214434820d14b242945ef894512921d9430185e70e9617745f0886b20ea2124425870920d642141c58841102e4364840875f0b2216ec0bc86b917b215d43d3842116ba50dc237867113e911be2dc8943128e422c5ee86f70a56111c2a4846f21ce2f6a44ec183229629ea43ed43510fa47945f0487d90fa16ac7ed487da296316a406c80d131521be3da889d227521ae8628be090d312140b6874b179a452c61648658b621c4c422d18923cd175e2eb91bc901b07ac70f479f8f3e05b4572479f890a05b456792e3157519c633880790a6e575a391c10f15f51216242816d15cd12163cf848502da1d542ee8c5f0bee30bc10687232b4e219a3cfc79f090a05b462f85f725e241ac8a48c2e8f3f05b453e4723924e31740c68725286a38a2346c5f726c112160b68be2840b38440f8c5f710d505b60f8816d157e08145fb4429943a219a20ac5b307de4dfa102ca0917ad05b60f8816d082a1d943ab8767040910561f883f5178d05b62f5816d039e100c126875728ce1d5c3b28205082a3bd4213c3351e69105618d83291e2105b60f8841502da102c40090b7218a2af20b6c4270c0610541d581f10e9610a483587ef210a56740b6875d090a074c85992bf0c3305bc017879f2ae912164aa8a372b6a2c92214c4150ff6102a213c1f10eaa1d2c2ee8426882b07c420a442795722c6c5ea8057256e41d412981790e22249c5e9441587f20fc458d42598cf62572102c4851e5507c6102842703e21d543a585dd0e26102c3fd9085227217ec301884504b207ac0fb904f171109660f88427108a1d2c20587fb210a44e42ff85fb0e261d6c3fe88410eca1d541ef82a70ece1c4c3a0863b1ef63de439187590d3e199432e8eb11ee2096420a8429100e203430c88650e5a1a342da90fc8aab445c0fe4205840a109e0f885eb0aaa109c929886900ae2a249718a9490d30fe40f8860310d205e42f58555084e494c43e874b10de255e3899139113622643d48841247121be51c871312d121a62f58555084e494c43e8e1d10d2060c1fc895690d317ac2aa842724a6015c1f88a88884f0fb42aa873910de073c3a485eb049a21a4153887d03e21d5455894a7034e0f341e3855b058a0a6416382bf0eca1d5ca33825702ae053c5ce86f725a6434432b86590e263af47c98f8d1abe3e14236842695630fb42aa873910de073c3a485eb049a21a443e87550bba2ac4827859104ae055c5ce94370eca491437b948721a12ac62aa886f03e21c943b281cf07da17ac126875728ce1c4c7cc8f13063e3cda33bc67708b528561f88ab093ff2b5c1f98a9290d321a4437c87d04a521a643e855507da17ac0e7824d0eaa178c43794a710d121be39c886e90d3)))) (q (q (ReplayFast.packedGroup 6 0x6548e3946b004a0f045ffc11b00d5268610689a091ef083411047a18e6206dc301820d0ea243d41f788f7222a1fe43fd87fd030205ec1b187e50fda41ac842884121b20ed41f492bf202e1d7ca0e905100aa02e438786a30f4111de5ff8477183d319615d91bc95931cd41e34a2f8b7e028ca8249ffa68a0c424c9c1c5040524feaad816890c709cc431490b8012571247cd08520d6571a454c3692581038e10680e28493092481c442985ba51da0d8c93f0362105421446498c92514a434c6b910d111860518460885323e45718429115216c4485840315fe2ddc4e988f391e6552a485c5b115c62bfc549821313fe1d448e748a995c628bc2d989a515fd10a65718ac92b1e2bfa20acc87082a10a40e181b1127e242c4c984030e721d244548b77973a2dda4c9c5f7131e264c01a8c5d08062ddc4e990c51fb2313a485c1b1121624fc20a8429162a22a2485c93f0362105464386cb18ba242c862884920d64afc0688e94962b152407c824f162a05ac0f78c6490671db473c44498b9a1d4c90f81bf089220ca643c1b108ee321c5c6820d08ee317401a83fb2b3e3626ac587f2990f06c423b8b8d03621054178847703a608342fb8c5d0ea2476443391e5108e212438787ed20d6421484082210ebe00bc1fd878187d20f9c35187812aed319636585491042093c8e28c64962b1b2c0e18549104203e41278d88885324fc0d884151bee071c2148c8707a2384471f8b1510ce214c40195b69c7f0eac0e98e3e9d4717742f384f29c7f08342fb83f3112238fc433884710921fb484286192b6e24ea708c20d0bee317401a875123ca219c384884920d642146278221043e1d7c4e980d102f21ae445c83a9201a430a643ca0912172f7c9718c5c885337dc708842913a6242c6434e3f8f5641ac09588492c01321e6438b4088531b2c1d581d3041a03e474a84291c7e2d426c4d11b18cb36246324e958756074c1068c5d1c7f1d44433884710921fb48359085283218641f6915c9c231c946fe82551cf650d496b8ed29bfb1b2c2a480f912de321418a80a1041e4eb40b24df788ee2e345a08ba718b936260b5816727224eb437b4c879c22219a632d00d0625313e106945098670ffc216c84710921fb483590850c31105620a81b1127e30cc2d9857d189e4174423812b24ae212c86c88411092421483587ed0e7208342fb8b41039e100c62e8221043e1d448f2875f01a205e438486b9085a0f3c1e3835d07d60b7ca0c8034885b263c62e875113262e0c3078c470a8a13d42168c65006a350416f949b074d31962019419211e399ca6286f70eae4ab2321c6430ea20834acf959d07d255d417192b4989f1a342d9857d17bd30ce1d585f714f20fc424786131503211c42487ed20d6421430c8a8097d30b8490f4be5a42e55da20ac1b108ee2f4c20a905d1092421442387ed0fca06dc10685f7131a26441fd93090e620ed41d8829306c631743a8959f0ebe0fa41718c9097a72e3453c4b63ab3e1924adb4971823a4a224b6c3fb2b4111de23b8c0a83632b5c0d8893f18562d8c59a897112da219c429880322122ffc2018b772256274a5d9c2db17571a5ca1b909f29892dde1278549238e025c07b816a96c730ac1fc82090bee219c44888471092459c095906b16c62dda5ccc6c32b112e5e2088b958b0e0c9c2864b63976622f44e981090142082486092a692df208480d865092d7036c5b2464da0d64214110875f01a251da107c545041d06c656b864d127e29b4615886710a6200c0d88bd312d61044ada83ed039e0d441a6834913a62ddc5d5854904e61b2c07c8313206e13dc2ee85df298a4eb4126496b98562d8c43341b19856219c4298803109241ac536896f12d616cc2fb81b096c7211c09583fd16692d7e62e947f17bd2bce2d98b410366466c0b1810b13a519365368bff15ae19346154aaf81e246d210dc4e1062d06c60c192a10822473410d821f036206d4013813d0416429a525c3f10c3124fe6278c650b6230cc2be8af292531d44a6c4921849e2d8a45dc0a3190d21460b194eb13a51866106959d0c06405c84092bf2346186236fd4ed1b123f5222ad3f31b1d0f5e03285970bda37dcad841a78a8604746758e951d12069c1eb8b950dbe115445d92c10dca04742a1816519d644c4990851d264612d407a86cf0c3e2484428865707760dd470f48bba9a23a9222ac543023a33ac0d383d70dbe3a2474a84551176056471f48bb84c64b4c187892888ab150c08e8ceb034e0f5c36f84551d2a0f6c1eb811d0a8633ac96081a70dbe115445d83bb0dca4c8245dc6ef05ad1b7e12f90dd2582059222ac3d7034e04746758455039e1b7c16a82d30dc64b04877859d281d1b7e08e83d7034e33ac2a18261258250b40b2445587ae047436f81a71d2a33ac22a826125820b6c37190ef08ae0a9222ac2d505a61a0403692c1127e416445d43d7834e3a2474a8a4b0dc2150c08e8b9507ae33ac898916921de40bc55786ef08aa2e5c5af8dfd1db20cf47b64b9787ae388c9ca94c2972b068c01e804302c9292e52581a6955f097c55794968dbf1b7c8374aaf850a00fc5f44a4b823a1b9490a445591ba238401f9496834f3a2474a8ea31d5a2f9408e8ceb0a86059475e86e9226214748b490ef0bb6164422b845527ca0f7c99781a71c46292c131920905d9) (ReplayFast.packedGroup 6 0x26fe12b95d524a61bb41038e7304420504727435784ae294c4df83571c9d15fe83d80b914a626fc53183f529ce1fec537906b0afe192205cc0b912ab089c4aa48bf8dda0592434c0f913f102e605c83ab10d229c4433884710921fb48359085117e290c5248a38917f16c42be84030e72073c3a488bf14d645b47e78a4494d7095c4dd95d506a21bb43708e530a5e29aa538c3ab150629bc52dca372245295e1b58bab115321cc0e788a905b6353c84b4a378ff21fec3f6906b210a23363d78a4a90d30eac0b6886914ae28dc4669240946f28e49718a36919b1b4437088cc94af16c42be8a70919b219c429880310962104424908520d6211c40f87ed0b622334524d11f1495233652b8a6b21fa102caa68b969197073caea9253147e1b9410390c1062921a65418a6f14b6180c1f89158817341ec83c837b119a232c5418a6f14c608343a890f50e620fbc3fc87fb110a1f943f6906b210a0fa41f39081257e21a405c8361005e09cc0c88a490f360a3c3ba81bf837e0ed23c0d081257e405c3af802f0e1e1e0283cd07920f7219c429880308160fc48828a5ca0f32a0c5378a631a16296a21ac09b086941de1a691baa0b317f482c4ff39fe6479a837c4b310f141660c29058a09f1cc48275059a0f2162c927504fa2e61d0a7fec4cd022a3ff43de5049843e46ac2054fb788163fc47db492b849e24aa49cc3f3127136666cc93229fb703c47ed4f03849e3c0a29cc02d0a710a8e2cd82a2943b0acc9dd404987260122492c02b1439109626484248caf0534492425b8cae096a823c3952911367e0a98d9e8ac317f42b04d79805a35e221cc5bd08711b6e29f86daa05f1b7436c86e1004618da49ec5b912791ca629287288837106c9ac4e158a52385203ac5b900e9250630189409a170fbc6854b1fa57a56b409b9132947b2c7c4ab8a3ca03b40ec24f49278dfe249a7ffc59d0e6a48c27fec823162501fe0e3807e87fb0ff459c4c77901e102a4abc71312ae060c2ea8b8918ee220c91b4ff9928618da7fbc5451fa656ea7edc5492015155612781c3212e404c2de819f0ae215541c886d49fb30f4482449918b5e26427dac73b1f69144628885a29fa712cc98f842b0a8a065cab44b13894a2c4a3dfc19f0b7a0f543df4bb38b5e552a2aac1c3049e425c2aa4649841a1924a734bab8e72073c20187491755174e1e78273293e0f1c6a7836b176514362c4821f0ba614327e7c3cf04e6527c1e383691f9e353c84b92c09f9f0b6c3749437248121a610686030ea24afc1f488690ebd3ece0e1824f1f651efe265827301421efa31ac1830c6927b630189ec9f8f03e40b24fb9a05a05927d5c9d3174a1052338c5490ce12c4e2928b128873067421c4c89aac23efa31ac3ef191218d42054b19a4e62c645d28f93109205e42ea8421210a4ac43ae4f9381ba49cc5d288490ba6206c7d64f8586a23dae1f8955c9ecf16cc3db4f4f8e12432a7a3d09324e53ca62938f2925d510ce21985728ef7177c103877a8ec310cc24d41a78ec2069a794d1ef0c293c960cb81769e2b10c42b947b3a63e1ecc2b64f05882a31b2781c3d5014246ca38dc0a112ca4b6c34c871a9df34b340d34ef78a5e498a74ace9507413bbe2df95109d9757cca854ead8142542a752ce3f0795204610687ef29e219323bcc5e504991dde1478ed688971ddc3bc81bf089620421e4ce3f07913a568cb839e9c7f168c33d95948e33063438c4e1187ea42aa6fbc26104be0b4a38cc7191711321e0e383d10e72503c2018a7f049e092c65c811d0046321a660c6e122d12eee0958bbb2ace51d2651c28f294a3b2a431c3d510c506c683587ef0361320e5af8024986f330c7224bd38c361a5ca2e4b8b8ea225b25afc19b17152bce0e784030e7229fc1c783cc95030fd410848a98e920f3c1e388a905b529fe39c8403213529b66f890cf1de91c863908df0947f3f149d68cc09357328c653832319051c6e250871a9323045488e84cc931b421caa5447f88fe16a243ac1c310ea0f2a0d8d085036121d643a9241242a178c33d901e90eb100c0e18679274a0a8412680690bca502a428c5e50489190e0c688748423472c96741dd912604ac3f694fb117906c6ace9599210103860ee80e10c8628fc1fc820904a629fc0b181b113a6042c1a885350421190e0ee825301c221445a785b90afa2cd20eec0e103ba29b41f88a7f17a62a0443341dd81c2190c4e9835108221fe43fd88010fda41ac84290b710ce30f463689ab041a0fc484090170c061d448ac912103b9190e3218c3d0362219cada884710a60fb440f880308220c9c19492eb186e1c2e37086bb8a86047499046438b720fc4106857d081631b43fc87fb0c061d445b187ed07d22f0416e864c8aff171c62741dd8c861d7a070ca7901c2316c1298af281c3316c0d88a79185608342fb86090b7226444c68c5d16be479486287510d7a1c2c38788471092212c01a87e50fda41ac842884121b24afc840875f01a2130407080d702f61ae435d9419106e16042bf8df71816073c2018739078e0f3c3a381dd17061a14acb4df787f60ed41488293243d190e0bd8642935b1b2c37b49578c06060c4ab49ab935626b461e87a118d92f4e53f8bd314d9036606e80d90e1e1fb4835908521021e043af4c87849e50942c8950107a602840e390970f46)) (q (ReplayFast.packedGroup 6 0x37c204ec6cb22a1020604e89b901010bce10b824c844b0a3c5bc40c3a70236aa040c09d017202040e1824f044a030c12782f12a7e393a112c2f1198640e461b8e7701b7393c17882f305ea38c49438d828103027404080b901b60f4436940db869202e406d8225143e280450586031341089617883491b424fcc77a82df0afe300206dc2f1044a036c1068a1f0c522d8a369c3491e3d18a61fa8a008103027405c808102da0d24178862907a6100c920906126ca1b9417e8bb11d3518a60b682f10c52036c6d08f1f1c9e07dc081872529fe3cda081c1030c0a4d7a314c9f70f2a2802040c09d01720bc4a9f816d0c52100c92086ed0dd24d9436e86e50dc23a6c64480808c530f6478f43c3a38a065c81d40c3a8460654781858f07aa02843d181c3212e2e746fb802521d2046c2ef85eb02c205a42a494c1018503668f48316813b036405c8a092bbe0f0c3148c8713d645b404e89e28c53100c433884b108205b4920916d0da21b8431483d320c2397c1278a0d13e632243898d671ebd18a62d88a9916f62d6c4f1896f16ea43f42bc8b728787577c43388531006212483585f70786109c127847707aa508c3d18179032a02840e1824f212e2e746fb802521d2046c103918f02c111de4338853100644148b68b66884f44144fd43c390ce214c40188491fba44144a78bc713f62534769917d07da24ac23b409d84e6100c1e881c30e720f2c14c887322ba0dac3a4809c874b1bd416c429184e6257a08fc1eb24ed036606c83a50172321c1d5842707a2100c830836b078629fc39c8c8703860a4413988730532027608f86e90dc20b6c011809d1fd64eb4314411f87a229fc14c84030e7221cc139906106d60da41e18c872482575490a85e70eae519c314811f0da616440fa85190ea71bd416d46d3838652cc64146898eae177448f85bd033e3fe2314c0230efe3672148c3d1080641841b5836906ba0f0c53f8739190e070c14888750b2216f42df84110ff641ac31486dd205e4e94150827f049a002400994cb040e0344ad98221097a17f43018f048c531ffc3cb87fb20d60a4492092150bba1d2c2f387570212519c80f80630c3618a436985230de61a2485f8c9b1822009413e831301a223dc0a38a0a8d130424093877f0d12002c22084f88da7042428c81270efe1a24005906e8d131fe43ff87ed0f2e1a2410683f107cd1a265058c3922f630d21d2c0b901b2070c0b684030e7249043a486e100460e94127892b29fe3a321d2c16d24821b9437686e10dd21b6436e83ab01720e94213cbad13de24ec51b8bbe874b100c644802303861ce43a4940d01020f4c13a8873004a3fac3bf80c7062902060e1901b074a0a4472781f703e6126c7998ccb1e5e3cb469f940b0102145c6f843a58e72100c53f83c705420ddc0048c9686c3390c6e293ad1cd5036606c8c0114b6308a06cc0b901b20d8405c83a521ea1fec842906b0ff20fbc1bd87310172093c21387ed041a24ec6588cad0c061d4495f952b0f01109e87a87fd10821cc412781c3084e0284043827307aa3f84630931b05b5109e87a87fb07de109c1a68b8f0c061d444084427849e393a1d2c731049e310488287fd10822b1c61e8553010e16f45bc94a520ed0d861278e4f195e070c1fa91051cde1fe43fe876d0ed61f944208e790e7a0c9412c917f0b7a53fc8f343458ea60b8c1f440d98f6e03641bd8731068a2eb44f783f5041a43d43fc87fb0fda41ac84291210f0224ea1a2c73101b20dec1fa91050ff21fec3f287ed20d642140df8345141622c44598a1f110a567484092bf0f020d8401780d717c90d1605c8351068a09cc1ea83f51e42393411e8def198e44143fc87e503861db43b58f27067a45fc1d68ec7209e0d7412c870903da0e921a2c35107ea1cc488287f90fca06fc3fe88410ff6421483587ed0fa20dec05c8427041a44843c089b113662e3c633828f140645fc1d68c63209e31bc1b0836321521c24342868918d615b40878f05068a0d0410e86d317d11e0610686030ea222143c0442786a244143fe88410ff21f941fa873118822de4563828f140630f48bf8c310b7a067c827931f0e1230d486484270bb621c461c40d981b21ede6008a01177e28dc61140d98e6202e43db8bf713ee2f541fa91050c061d444428351041a1fe43fd89a101b255723dbc7950aff0fd41a88f2b0eda1dac2bf47959416342c50f457f8386332c78f8e4f1e6a07dc11e825929ba37c2213c35107ea1cc4087917b1c2a1e542c494ac86af432c807429186a20d344f340b985220d5c129842702c602e44dc8a34884f0a44129835702c62902148c57f06920d5c05c857f13760a444df941b0bee16c43db8e4f1dea053c17e86e5084d26fe2018867109241ac2fb81cf242a09349b282070442034437282fc8523100c537834907e23caa0dfc291037d26ee2bf89bb10ce214c40191092b6e29724ddc57f14de0d241068a6307de10243fc87ed2b3e2a0a4dcc86710a6200cae5457f8afe0eac05c8a5310ce2124842906b108e1fb449d8a49149d15fe05c8a53221229321abc3570afe219c4298803017226fc4dd95b7137126fe433884920d6211c09585f7137e313ca9a8a38937f02e4aee8a348aff0d5c4aa8a4086af15fc12b80b906ae17dc433884920d626fc4dd89b92baa23dc9b286e51c91) (q (ReplayFast.packedGroup 6 0x2ec5b540b9800e16e43988635036e43d41f787f90ffa1f9442090d9076a4cec8de9051051a0acc340806d017202ec00389230f422e3a05dc27305ad02e60038bf712961e82044c27717a50206040886710a6200c00384112b6a02e40448847103e0d441948327017609cc40784270ca22fec9758bfd0dc2047470640bb88ee020205cd10901010226040800722122f1c4ab8c02810330040408007011209cc0db8731220a0fd43fc87fd0fca210486c83b528724144146868100da0b5a044c1b70e6244141fa87f90fca08941da4081800e02045e589571845020600385b917aa060c5404007817202ec0038867108e04ac0c883f9117a042410488531006539c2668fbd1092421483587ed0bee0204074893b00ae0224110825501a202840b28543175103a6074817d017202ec1ea800710ce211c095819107f222f408482090456162c4258841109241ac2d88273022602846758df70a120b6c340873f0e1206c439c94372466075a0d8c8e727a506460d883f1000e219c429880303622e34424906b210a211c3f68089017205f40dc85f7216605e47ee8081177e56dc0c881112a060f4448b8915127627845a48b510e7209cc050943305b650dc0dd870924664f4c0eb41bba37235b42108821169906e600381b1171a219c4238849210a41ac3f68081101e022459841b1836202040dc817d0172001c43388531006212c4208b390376572c58841bb838e09cc0dd41d7a86e1a5c817877283770f54208835113b6028440282db03ae2cd20dcc081000e219c4298803220a2ca20d8c007010245b45824191a2ce2c2a0bec007225205f407483ab000e219c424908520d6211c3f6808116362334593417d800e3b4c1fc80b90176044c05080071da60fb407483d310ce21243ef808102da531483086e906ba0b6c1338385070e05e40888b22822703a405c80bb07a6020412a8e5e817702ec089834d000e16c4040857d1609044e9b5800682230f4c2de8ecb226903a6003886710a6200c0408c7681af0fd41a48b0e817744a4003402f87a64894a81400781ae18a404080b9000e0eac0e383d10e72503c01780bb0412566c07489b506920d3449d8b8f04e6527c05082d305b6201414c8681286e1a5c34c8c6d18c631842fe86e90dde53141e0811102261c249e992330336065431b802509720b942d641138abe52643a241118842108c4108c6681d302e41e881c70222028440283f906920824089875101d207743d740e98692180c104860d178209cc0d887b9045622f4266858102120c740748c688227180c61e8bad0b561c4413982db0d021a6461881130abe1d14414858b2329044e2108423104230d2088c3ab069a296c5bc40bb86f6020405c89df16a62cdc3018349069a08341f88b17161209cc05082db100a1a0434c8b4f0d0e23245a387af105627b42c2872d113605fc0c58365107220bc44e87db01765454aed402f8172071c1e883ab06f602040be82092b360fe40178111171e02844028c6d0bfa02e45c780a10412505c2068109022a1fec635906b043e05e492c86e121dd0446a0b8407021204543fc8c6b02561b841158fc90af646bc631402f87f2082405c8603225a227ca0b840d037206ec08480b70ff21fec3f6906b1fba421410f8179005e22e4044897312ee30c43ba81150f3630e40c88835251230d2044c7af0c31001e06b8629010202e4003811107f2566c0448c2306920d3439881bd1f7a24ec5c787bb04e60f5405090e125fa0b4a044c60320ce0d241a68ba316d609cc1ea80a10f7e2f4c5e182db183e002434086990a9e1c442208c131042305c41a80891052306c5dd8c008223020405c89df16a62cbc1a4834d0e622c5c584827307aa02843df82db169e1a044648b36800f035c1bd86d30c1a08241fc92e112b2256c61186031c0244b444f840d0222044c2bd85810b1606e43fc87fb0ffa41ac7ee90851082087c350802f000e1dd43ce880703221c4495488d30e7e157c3a6863b138e1092369c0d701022d4c05c8081165e1cc41fa84090ffa21045638b4f0b7a154c3fc87ed0c52277c2028b37041a567c58b87bf19462c2206bc62901ad0626051948281af020406b81892b361b4c10480b90e9e2fdca9183f906920d34636893b171e16f475681791bfa3044824474f8412183430183f928962f541a48751173620443dc822b117a13342c08109063a2fbc074c0e90946534a369c20901721b4c5fb952307f2505c6368407021204542de87f90ff61ff4635812b20d6210494494d30456310460885db246e463485946d387560fe4a90840d146e2f520c4c0d70102277c5a9817d069a2c2405c8081164a1c4c3d68b4f0b7a3ab40bc8969166d05f60408b530756104451b8b3681af035c1fc90671796512c61140d7810202e44868911121e2c944ef8b53165e180c3d6871307ea1cc48828b4f0ff21fec3fe87e520d642145c48841037e44e43ad818902fa41943a085d50e9e1d3431d85b522fe08845a38293009e487c06b8b4a8c5354d43148081166e04bc12a86d301020fc41a880b9025e09548ed8b4f0bfa2d4c343955c8da72cdc1f884051cdd18a6a9a862901022cdc5928081041a44fc1d583f106a2101c3fc87fb0fda41ac8428a4b16a518a6040812f04aa18a402b8b53166e342c592462980ae2cba2bfcd3f0262) (ReplayFast.packedGroup 6 0x39da25cc6650cd63b92240c4fd0dad11de323939f11ad11be22e843e880f11ac2034463828604dc703442982ba39da213c3070f99039e0f79374816f009c05b951d1a5e039a212c1f304ad105e0318b5c880f00b431f8e3525ea4ed21fec3bf0b450fa63e587f7276902a605480ad09021244af44039898600e21c8c3bf29490e1e0198141098a400407643858cb249321b3c2a72b010d96606828f17090d8631f93b485c700eca4742e1821e2b82149c293159e0fec561429387e20fd456042678d66519a112c22502160454509422593ba043c59f420b8d5640dc08382ee840f1c4457141dd8e22513a0ecd0372055075e0b18b44837717f45fa8831105a1ed444c82230baa4aa20dcc71114f106d66158711185d06c681c8e7683230bfc718418197b6108c5ec417b88723fda089c5bd022505be1968ef48227249c86440d781f229a206ad31f18490206345848480eb0344214406f8a7e3ffca364007800e549c037800701aa01d404085b9032101be0378075162e2d4c0b78b3681ab03544338853100601d403780072b6a035c20840d580ea01bc00385b9162e24344888b2f06921cc40db83f5220a084482787f90ff61f9483581bf07622d4c003818102f6180c3d083670fb61df406a820b044101d6040807510ce214c40195cb022505f649e846d19bd044e03780070b7215f44338853100644145cf95b5082245b418d832915320f3c77d93651eb902e639d846e80eb020405c8075000e0d2420887fd21b221043fd90850102074c0be83f11882180c67a88f901c2044c61a8f1f0ada0f3c618860f16f101d605c834908221fe43f68075180208341f8959f184501d600380b9069210443fe90d910821fe43f285b90e6206dc1fa81bf23ce46f41da863d051e393c7958cc9199a08f43b68075127a37c479a8503082d02e6037837b000e2eb449a8937041a0fc420587f90ff61ff43f287ed20d621048eb834501722e8c201817d2a7e0f3c7a9417d88063caa05cc3f1000e16e439881b70f42479c8de83b1076a18f437c829308c502060be808110ce214c401806f0172572c58640b9800e01bc0be895710ce214c4018411069224ea040c08110ce214c4018411069201bc00385b90afa2e42040c16d10ce214c401884b0bee01bc00381d325423b4c4ab81830d1a020420881af07da38cc963820700da1a0415d8247049a095c08e81b1298a1b4405c41b187b61cdc16c93f882fb01bc0be906b0ff6102c20883f106922eb20bec06f02fa2fdc5cd8bd502df1d440b7417d80de001c4ab8183127631048c1816f87e21922074c7d328d90206433884920d617dc875800680df05bc0408867108e04ac00385b900de15f41fe800680df01bc00395cf010101be040886710a6200c00384112b6a01bc0e7817d02de25ec8b6835106360ca45bd8a0d079e03a47358a3f1c8505f60b7808110ce211c095800714120ff4040816f141205b403792410da21b8405cc86710a6200c00384112b6a21248358847103e17dc5eb8c3b064e02e20b7c081000e01bc2dc816f02fa06462be800703a6094c02b95b510ce214c401841122da0c6c1938329160a0f3c1b0417d82de001c0e98cf501c20204ada886710a6200c208806f109242142fb85b9032215f40be419180de219c424906b0bee232a0bec1d3039e154c1f6873904ae2e74074817d1c7e16ec1a6832903624854ac0819083631b7437086ed274a4f2c7e38b708323490490a874b02ae07643af417d84ae2e740e7873914fe0f341c8817c82df020400395b507da219c42988030822074c67a80e128fe01bc39c8847103e05b43b986d10dc21bb4372816f04a6015c590916d06a20c9c58189d925d628f430280f910d23f6c8bc816682df01bc39c8081000e56d41f6816d0ee61b8436c86d110ce074c424906b0bee073c465825702de08343a8864d05de4eb4179416f800e219c42988030822074c67a80e12b6a51fc423881f17a245b419392eb16b62f3c99e8c8481734a840c1850c810302e40b780b9000e418c037808103a626d45a983f1080606445c7834d1e55064620183cf1cc203a412b417d84ae06440be86e50d8a4854a33814f061d064639c81cf08061d242a9827f071a0e5c1e68e671c7e49042dd85dd190a2fb20bec311281a1acc36c924081d31ce40e784030e92174a040c0070172083403781d320c603a40b78bf716a60fc40c184031cde020482482570e1230442b68c8482df180c3a883f1224620443fd40b9800e074c05c80e119ea310205ccc41000e074c05c825300ae2cda05cc17d07da180c2a9806f0e7202e400381d3044e073c4ba897902de10443fd87fd20d6421442090d9022606445bc860f186216eca50877b1c7e494c1268af304ae045c9c24191839e1ce413983cf1c9a0f1c52b825682fb001c20587f902564ba459b806f0172100c795816f92f225d40e784030e720d441a68a0b1f9e2de2089c7090e3e1c743ae874b166e49044ba902e81d3001c0e980e129fe416205cc0071882255c5ea408188163edc3fe858b21b24cca037c007010216e42be8081041a001c05c8c2312b2256c1f8860312ae1d448918bcb0ff21fec3fe87ed20d6421442090d92b3a0fa410f901702de55d437c82e105c6060438787db0fba1df442d8051036a198c397905b054a50e4036806f0d02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda455782fc93bf4afc3a880d112be1ae417e4975a0ba2124835800713be06d44f046bd800e00d45338a7d0d7a297c3a88d8912d91af60038a7d000e00d4533820d12ea26f416f911f14f2100c39c81cf0ea216c42fb861313de479435e895f108e21240bc870914ea1ae43f6906b0c0a3f6c1f582210aea0b9c1ae936724920f3415f8d409137001c44d8c0e81c7038c6294a4986d62b22522c7e51191290e30e827f10bb1b24a0647af90ba1eba520c5b10bee47944f78075147b1c240bc835d074501d610692bf0ea21d7c03a83ea9473099c18a4a378c6e287e86894c50d621a941884a0d8e1205e41d4494b8c06252a4afc5f512bd24de2de8936816f04c405b40a9858a02a23d1c41f143d1e860a887a28e3705643d044078576101a0c4c5bf03111b7e2018a0c81d70b0407542e3829a0b8a1c2c4ed0709112630584488a5314a436f402f805e1c6a51ac08d1a9d287e21c8fd28cd30acc3344a1d8be63ca2506c1cf1971209e15588269417180ca28494d8b7e25324efc0e313bd00a699990511f6200a24cbc6cb01f215243a749019202001c4cb4a09981a001c56549f381ea27ca500c27d01ea0c4a179d41b05e60b9a124c2f1049127ce2a5927e8b4f0bc44f941858b4e06124fdc19f022127e65a18007152927de2ef8b5493e7330c81c4185830a27bea98954a938f16c44c68709138e06d24dcc5b10ea2263488f8709137127ae0e190cc904b17242e388248f1f169c3c749e384c64a747f5498d8bea26321b1d18708290d161fd820d0ea2211c42487ed210a56741a290a30ebe0d8c64849e1a0ba01c44248c5d11f210524efc415102b083440a47cf8b76277a15eca030d1601ec44487cf0579277e05289650d32128405d49db8eda1bda33cc739038616fca818c951c7e0a842f186792481276639883fb20a206dca0e806d076a1a0414682b301762e1a287c299080645741b587390386154c2de8689281616a45af92410a2e143c99349c98aa617d45b78e3f0f4e16ec61249c7833e16f4af790cb08423e4c61349c1a78a1bda3bdc5eb042e1dec7e29484937f067c2de95ef21961084a7b8c268f4b1e9484049bba52e405a4dccac313fa302c0ea819f0b7a432c60349b58b92171c5ac49b383ae28624d8c5370a6a310a4d0cae500ae2a524bdc5f52072257a4bcd0a9184910de0cf843692ef089cae649758c06464c86241a1834210ce2dd843292e7431488f8c3292bf470c862495b8b763c5221bc605086d256639892348f4b1e946f045cb822a172a4a7c34d153d25361e881c70336027c100494b8ea2083441b493783d2561a49ac213159d172e22385b50c1a06f439885cb2089249e57d800718b1248e5a28007152d245e0708afe922b501438048f19306001c47849119682001c549490f800e2a22486ca05000e272247fc9dd000e270247bcb3b000e2a32473ca0f000e2732469caaf09e923361048b3283bb07742fd48cb999e31c409f8c7c81d34c3407448c98e6247ea1fbc3f7289501be218806e91734b7c1a4944891673424728846b1ca922c609d814119dd227e09f8d6e913723e4603489981c22b8a2fdc5fb25510fa632083e9124921d623693d912491a6e22e869a90b706cc2d9919a90873dcc7c583351e1520b6197882c90730c2494843fd877a0ff238fc71f0a62149c622480f901e23fa418c23f0bd920be0a69444905b3e1c6ab846b1ef91f7e18c83211e0d1f763ee87bf8f7e1f7a414c03f0511204617a8db2901f001c4ca480783924b323eec7dd1ae51f7e6f881351e5d1f766d0813b1b651f6e00992a28f7f05040998e068f6f32dc66582ff18fd1e8e18680bd247518d631a8cca8c5318a469f8da1027e3cba38fcc490a4a315a17cceb11e0e0be46d745038e3e140c7644759829e1e8a37dc6fb0eb11ed618393f28f5f4f349e787ad8af629b23d1c063047a52a22bec57d1e3d1e860f991fe8a1b14347508d3f05723cc2387c23d28bd118e231870f1a7d1e7633c8d328c1f094c73b42eb85e20baa2bfc60f0afd1a8e31d8a1d0d46210a3cdc0c1060e4a7a03cc0791a1900e6796846900711c3e3878f2e81db03b4727479580564f6c46b478180b641f2331c66326a91df60ac8e7681fb0bc407e471f8a061c7c750464980aa19223bac5dd20491d6e2ee92468e9f177c935474d838609323a2c4d920791cbe7718f0b06623e2a396ced51a9a0aac755432f8e5a3dfc2368d54865b0cb4197472d88ce11a46ac432d8e5a37941968dec8e5b0ce41998ec2865f380c76f832f1e0d0c167c48eb5060a36ca17dcf0b05f63ad238fc2ab1a7d15fe2bf8da08e1f04e46f8470183ea078c2d146f9871a1c1a369c013001602ba350d00f128e4032326c6a106a20d344e146298c9a18a2350caa1069e272a103c20715cd0ba617882e886fb3d3475a837d1c4d1a1e8f0824c8cc7198c6f683191bc9198e18e8d8a8c9b050c09e8db28b0b1c049ab446388c6355c09d8cfe81db16146e340eb807e4fea001c0eb000603b2324c027010518d60028c7e8c5333dc0a08d568c1f183c67b813319fd183e09b813d1ae5174e1588d288b17050c739455d99d233742ae8c988b0b04dc686457d9eb20aec6a6457b9be60c7c18e8e0c8153017401d815b015114362868d1f05763ada286c2b7056a3562281cbc5056a0aa469444cd9b3e) (ReplayFast.packedGroup 6 0xf6420191c713e6462a27dc075075a093c29043ad80ea06040e1824f0982028c8e285bf0a96425c2fb8007276238e40cd83ad285640ec311898912a2260c81187310a4e551c24d43ad80ea06048e28179000e12f420a882b13360d8e69684aa8303169c03a824f09f605242d881c30bee001c346818118160d8c623841518aa2f7c1af861107f6211c3f287ed103e0eb41f1833124d1060603a824f029216c42fb80070e9220c4a3e884710921af440f881b1fba02848be8bd903021ca2418c007180e25645ed468d800e100caea94350e4a3dec51f8f3706363c4a2d3c075049e13ec290c1c3000e2c5401a8cc3286a1c947d444fb800e169c27d89510e62001c4c783c5133513ee2d880750386093c84b820d0bee001c27d8b9d1d121a340bc819b032a471c01283ed023614841b1841518aa31743088751108e560c4d787ed10ae322a290c00710561482346c075049e3a2427d85a70b6217dc0039423102a1c7c9a6884b10821a346058c4714062e0a346c075049e508c74485a70d1920566218c0716fe1dc462644fb8b4e01d412781c3000e12f42a48b15082a00d46618e89102a05e44158c4b18b214ac27d481580ea093ca11868d8bee001c3468c0f18962e1c62c87718e62568a346c0070ea20f140ee87312801169e64380748a43314c2568c4a878724ac1e185a712ca0eec12444ab814629cc8e285bf0386093c84b8fe1033606541e8868c8893115c2d187710a4106fe3f28449106e12ac1fd81bf243d1dee00389f512b227f23a4c00717ba256460446bd800e21244258fdd108245f48fa468d8492169a310c9ff062d06b62fb821f035a3eaa2d3c02520762ffa260c11d156d0f861fd8776868b1a141a243c79142431a124d3cd10a252920d3c62719764dca06ad0370bd901d603a80070492001c0d38a6680eb0354003817d13ea296482e884b21b201d45e48257179a0f6c8288e4d027a4a6c5f1407581aa05b40038a5920ba2124842906b108e1fb40be89f504ae17dc0e784032482092c9d68bcd189e00d45f183e100e906e62a9894882fb05f400381b904931a34a3f8c2e8373001c533800702fa069e9718a7c82fb001c06a8a5920ba211c304817d07b62f240d38bdd0dc2335c25181b8834f001c82e88470c12069c5ed84a50373001c5e68be319a6252a0d3c00720ba212c86c925517be15248a08bd90a563d5a0bec00701aa05b4920817d0dc22f720bec0d502da49043688007179a083452c905d10923f7483588470bee2f8c897875117be05f45ed8527135d05f600384c1006a21cc4ef41498a8605242cf81c9034d052608e90971df1035606a8007029205f45338bf90b6641740db87312612211c4258d210e121f9442090d902f25074828868100da06141ae83b322ca0a3405d8b6e830b0e9ca7483a282fb05240be905d1096436442088470fca0354003818513b2303a0c2d05d1092421442387ed0b6608342fb8751253627bc80b80d10ebe05e438486b92a2e0f74a0c83a282fb001c53e875102920354862895f108e212435c87ed20d6421495f8a4101a2545c1ee414982fa41744248fdd000e0614617912f01c225844b1908501aa17dc0dc8257140a575436886d90dc21b94614940d029209cc5b741b984920f1c52187090e3a40bc920905f0b4d0616106817d20ba211c40f88490b66073c06a800708061ce43a481850372188412b95d5147e290c437836b205d18864cf8739039e100c3a48a430982314c1e3871d205e490490a874b021204743108c58878f092439c81cf08061d2452183c70b4e1d94919902e8b4f490490a814f14710f1e26082490e72073c20187490dca485408b811b029e45341e344c1904210ac64243c78d8a1b9492092150bba519c5f6830e84931ce40e784030e92575437283c6837341ac40a80e0830b100c82e8849210a41ac42387ed0b6603542fb8751253606144f7901701a21d7c07081790e121ae40dc825724a61dec18a41b98e72100c10681cf173a0c5c18a941904fa1dec36a83cd049a018c4f1417d800e29f453381b902fa56fc124417d800e299c53a886701aa1d442fb8609108e212483590850ebe4afc26484c102fa336c4a543c78806073c84b95d5238e3f14500424981aa001c25e856d270e321412b89bd2baa14dc3768e728373001c0dc91e481b3403c06c417d8d72034430484c70982252c6568cdf04ae152ca7740e38982252a06ac007006a1af44ba855320ba212c86c8841109241ac42387ed0c1203540718605078e05f412b85cd12be25ec12485a7299a0bb441845cd8baa1d44505890c81c741ac003889b01c6001c47c8b8b184d05f6003803512ea417442590d91082211c30486050a920f1c0be82ed27e6216427b43c78fda001c6178c0f12da45042e6893d189505f62a48007006a25d482e884b21b22104424906b108e18244ef8bf9283a41448a0817d1849035600380350d7a21cc06a8257139103564398007006a4174424906b01aa0f1c071c0e3185d0f1e8358007006a23e44ef8c2681ab2e7443984030e72073c003803512ea4174424906b0bee03541e38c2f170e08343d3821f26a2312a4e4d5d50dca06c2439d4cd26ca490206acb9d000e00d44ba84030e72073c82e884920d617dc4ef83c713922dbc57987a701a90f1e3a483cf01720f1c52488731732)) (q (ReplayFast.packedGroup 6 0x16f42a98bbd0291063600b8007010201d461785f70206431442588411092206c2d889bf0e1206ec4b0819f02920f441d6410392c216f40bf8a05184a05241278e891e062fe4614877116dd020600b8075000e30ac61785b1031a281486286432bf621244258bcd02f241ac42088170206069c04080350b9a271a040c1b50376258c4b081c307a229fc04086790359069e29a853712f2309a081c017000e30a400b8007031a28142978c2f218a212c40b8841185657ec0bc8643179a16c40da8075021e040c0d381bba3ce2fe20d6cc25226e2dba0d3c96312c2070c1e88a7f010219e45b791771849063600b8007036a30bc61580750bee093c7448c29034e2f340c68959125a2fe40dd85230a4e575492980d1184e1b943a741a792c625842558c87184a2fe42958731259106060dc8457237d05fe4b080731409040e2fb8007006a2cb44b540d3a392040a043c5f71631005e10685f7000e005c04380d302fe22b44338ba51092260c8358931263d05fe0bf80d3010e005c03a8103030208340038ba51bd208720c0c017000e2864003801702fe4b8c4fa41038b7e1514302842b0ada1e8c279955110ee040a0bfc0d3010e01d40cf931f038645ac10685f70302219c424906b189e05fc5d28867109621042d885f7000e314c4c08985180e2dfc1a291bc83171ce471f8a7e8303034c0438075033e4c7c0e1916b0b62005c1068007143228444f2875102fe06044fe870908ca15c42ed88711426560c293947d19be212c243884119923194639417f81a601d40e18087033e45ac2a985bf07a2481c64a82a114fd034e00b80d3031605fc0d6820d174a069a0d6c77b13a505fe069817e8317034c043801700ea05fc2df81c3000e50d4392860702da1ce42018ce9248242b48f58c211e6e085c7e281271e260c74707417f810e005c25e84150a8a16c400394350e4a42a47c6817f0a5e07c45ee417f800e2864aa989f481a70f0c11185f710ce2124835884b1082211c2d88087002e083403a81c30c12001c5d281ad1f5608840d3817902fe062c2a7911f01a645ac6078999133a2e1c854873123ce46f462c870d0e2a1a140df43c380ea0f440438017041a06b40bc83ad8cf229fa111c017000e274c88f8a18843b001c5f187b317b5021e04380750786088c10e85bd10ce212c420884920d616c410685f7000e2e9410f8179075a4b8c6078c531e9e479a1e1c087041a01d42fb821d0aa616f41118867109241ac0b6940b24821bb428b87bf04410eb6106800717c62e948f28f4f17b5088e0438017000e27d49718a18843b021c00b800703e22f7c88f8be283e3219c4248fdd041a45f47d54087802e01d42fb8007010e099412f88ad12fa16bc0f8884910963f74420821d24be3a540cf898e843b0f441ea895114062472043c20d000e08741118087174a314a043c007044617dc00b808700ea067c433884920d6313c01a884b108208740a485b103aa47944dc8c430e12280ca558b7e8447087403a80870292005c0cf85b10bee001c47389fd142228640c085311fae1c243088035109652ac4208a0313c9087603a80870292005c2de819f0b6217dc00384370c0a432c2b787090e3a40bc0c0886723ca21244258c4b181e41ac4208731189e1cfc50180350d022e1c365827304361bda0c0c00723ca28620a4c5bd0aa6070c1e88739123e29fc2878e3e810f005c003878f010e08740c081a703aa31740ea85f70c2621248358c4f041a4acc2fb8613109241ac0038c4b181e1cc40a4421d810e001c3c7801700ea070c2fb83d10302184c424884b20d6205c6278035034e075462e8c4b133e21fc0408b86834f001c20a911f18a5060600388e713a628448a78a18829303740bc8007006a17dc309884b102e212440d80750c12153c10e84231ada21fc0bf8fad09a21c2438687150832129c25486bf295621b45b4891b0895021e003878f002e083403a85f7097a10543098849109641ac4208087223e312c50c8c0f0a6e313c5018035170e1b2c1ea8273034e0c5c068888702f2104ca2e40878bee184c4258817109241ac00b80750386001c1e8911f133e312c50c8537189e00d493280818806292413980b9148628da010d00d07ca0e8200bc20d00ea070c2fb8007049e16c40108017238a13040bc8073131202044c1947d109241ac22f8222810347140cf807329a215b2039d1c5032e028c5398d2d0386093c9c085bd212e0f0a00bc0750b62093c00380810292005c039826104c625f44c1898928fa211c40f88a280e701d412780810292008c01085bd0b62070c84b820d0bee404c495840307b23ecc0508179032e030c08d8e5d02c2148c068861100e6212200bc075049e02040a480210b7a154c0e185f7000e1524043801704ca18ac4a2897d1312116c9c7852b0b46212c395884113462474a12951312a1021e2a48075049e02040a480230042070c84b90131256100c1ec80a10186046c0b4408180ea070c1278021270216f42a985b1212e17dc003808723b6067c4f581fd011652ec04088eb0bbe48341228b9d1d120fb40a688150e3e184442387ed03021b5488b825f04c656e20c0c00706ba0e34ace8e21170d0206127819f010e16f4003860508ea432c2aa870912fa2474040899a804301d412781811a5a152c2df91c514e60eb401084fb005e) (q (ReplayFast.packedGroup 6 0x59203cc3f9021601e485542f185e23642014c2f10051134617887e288c30bc426842f385e20bca0d3c2f1034d11561788454806b118401a44ab895600d2254c4a90069130617884c0931f50fc01a4345868a00d2044c0890069088e1118034853b0a7401a4989a5ba00d20c6c18d006921de43b80348ce319c401a46218c4200d20f8c1f1006906160c2803481b3036401a498793e600d24c2ca430069260e4cb80348f9f1f3c01a479d85e21e724c0c2f127bd25f617893ee81af035c01a4291852200d205dc0bb006921a64348034813b027401a497ba95600d20efc2f103bd218e4318034925f0bc4497497985e232fa4bac2f11b1925be4b7803492db37f401a496b85e238a24b1c2f11b2d257e178929e92970bc4661465785e2195a4a4cc850069251617893f290d70bc4435493d85e2298248cc2f11231142628480348b8b171401a47e98fd200d249dc2f125212086410803492630bc4821492d85e24812495d1b7006924a61789284923f24a401a491d85e25332328c6510069246e94a8034920b32a401a490185e251e242cc2f110b11dc63b8803491f3506401a48ef85e24f82476c2f127e123ae178936491cb0bc491448db85e24d6a46ac2f115650a16178828491a70bc4a0d48d185e24bca3e6c2f10f99230e1788d4085db0bc417648c185e23fb2186c30d006909d613a803484fb09f401a428b85e20a2a183c307006903ee07d803486130c2401a42e585ca00d2079c0f3006909ce1398034850f0bc4143428385e20a0a173c2f105cd1b1636280348d971b2c01a46cf85e21b3a082c2f102090c5e18b803486270c4c01a46cd8d9a00d213bc27700691b26364803485030a0401a427f84fe00d2187c30f006903be077803481eb03d401a40f981f200d245bc76d1c0522be1788ef527e621644f88d8e915b451401248a9872e0e642b948a795b20d7c56548a18b22167c2ce83c8913703dc394488793ce005c4e1487f9f123ad41808f2e830339dc71883011c9d0046008818090ef0044ac2487380224d2a0a4c011029121b600889e281d30044074406f802201ba42ec0112ba51a1e008868690af004445440c38022030a0bdc01102f521460088baa908b004455748378022399a418c011173120560088a348fd3004481847d3802247823dfc0111fbd1e8e00892ac8f1f0044523477b802250da3b8c01124111d2600887d282e300440b847298022471a38ac0111fd11c3600891168d7f00448a646bd80224442346c01121a11a160088fea8c6f004431b40258022009233cc01111a5190e9df86f68c5f167c2ca91fc8b9b2cf40038a8e8a2f15a4303441d883a203c4a28517118223a400b92f91211145e20e899b083a251440788650b9a254220fc5b326f9107600389030a2e001c40788e30fb2234400382691a16237a188c00711c509a639c826104ca100c0e783cc845309a41a98e9e83ab098c12f949d25a600d2055c3111d3600d203cc7f9100204ac85b9349045d00a686e85e90bbe48149f540238022098c94e4019836e00a2008c0110c86267a008cb9d0046004420f8019015624042d881d5000e239491e822910e218bc12b807883ab24042d88b9d015610744c388ed03aa258a321c00712091076011841d217d18be4618007116d0c562338d648157229c00388ae80f302ac03c88ee85fb0bf418a80348c5730ac6128423184d036e81c8e7701b639122e4c5b107cf0fbc87a835f0ff220043f690b707ce184a2e3c5b1108900d63158035142a2ad401a955912750f9e2e485c707cd069e1e8819f0b7a57bc86583a9034e5044807462b800e00d2311c2f71df50f5e23e848b0b45048e1eb80c500ca048a2e6c739038e099412f940f07a2534428b880d258916de628800715e9169e0038af08aab30b41ff8b428a43265400b88e88a2f251400388da8a1f247400388d489f7411c2b944d1818e0bb47f685ec8983363c82b8e9a835b0e540d6445588aa3a6a257c5b7299112ae2a489ac895309cc32887cf1e85129e30295e6839715640e58369079111d63aa90e488cb042c0878a9088bf273c00b8a1a889716f480d934128e6579a21bd34720590636317818c8437545450684ac8307060c2dc821a83b307641774419931642d47114413812a52021f2c09113250f0e1d4817307410dd639887e886af12bca5c43458c3a09dc42e42bd869e0af214ec00b04fa03d4aaf42238bd2177c279830d09e108761cb8bec843746747e0922283e3137c10d41bf853e0a74313801506e906ee8348740836b0dd44c541a78752069c1d141ad87260d5c2b941a7872657620c6c61d0c4a287a0bfc5b3036657fa081c3031e5d02069ab877280eb3f2c51740178206005c0038bcd02da01d461486e124822fe44328c2e80eb040c00b8007179a258403a80810b7a17dc0bf812f031a30940698c27010e30ba0c6c017000e17dc03a808102062f340bf8867108e207c2238c2f002e001c5e6914b0ba23bda0bfc5b112c625840bf8a05184a24ac9c7840310962fe44209065185d05262de880516be4d8a081c017000e020403a8961033e16f42a981c30bee30bc2d88103218a212c42988410f32063461481a702922fe439881ad16de0f5440290cd00da0244ade9329006a52ac3848a51052106b64b18a0323ce3094384844f20661b6c4ad91108293) (ReplayFast.packedGroup 6 0x196c0e447bd802e2a82383c0bd00c60092357c6af197a355a357ccbd11611ab6606801715851a1e50b8017139519e647281668aef04ac42387bd104651f42bb8cfc8cef3b141928f1c837f0f040df40af88ba02ba338c68d0ee518fe1ec83db03de0b5a2e2c4670c7e0e1a09cc6e5248104d609d813519e504c609c81308b8335d40a1889e81cb03947d345a9877206fa277c5bd0e490ae664984ef05723a7a2c2c007082a316a2bac739079913be15d8c9289b7394c6c281331b95135e10983f32b6e1fe44da8890891f001c560439d832e00921b5c54b26290a6e00b8aba81ab1d9c06a42399572001c5e64131997a35d40988da283bf30b40038ad883333ddc78382f71e5505f61fa83fb1859033e6f88f2b06663bd2014c25f0a92033c01486cb130603e40ef816502fa08e416786870eda12aa0bec029129200a407c88212036033c2a4816500da035c127866103be10ac04785c5277e0664a70876d14fe05f41498ed71bf60c8c790419984be40bc41b876d06d60e340be819915862a841f08ace8473152412f8013003603c47ed867902ca181411c41df808a00fc0b241c98caa1bda014c0cf039203c401482e70f5900a60e481df0a92097c06780f701e21f4c36c82eb0eda1da434386850bbe17a401484f111860a6ca728293116e3c1c18e8f2a8537001c00b8c2d065a0b7c15f8efa83bf03dc07884ef09b61b9412f865b0d861af412387d3019e077c14d8767019e152412f899d002a0234035925d1cb90a6e067854904be0b040b482370ece26742f6829b0aae20c20efce850d0d0726067854902ca07240ef88592186230c11cc0a52019077e176860510b213da0e4c549019e059401f82fd048e0b04331417d800e005c070836d14f6489c50440cf819e17740be86cb0d86072411e823911b6077a11cc17d019e07240a9824f09d2181496d85c10471072608b817d019e13a427786c30cb6181408e811b0a92097c0e4926725b605ac01f82c10739116e33f8636873b176435e85c10b090726067817d09de1b2c32d8549130205aa0bec0cf0c0a152412f817d073a072446184f5113623b44ed41c9819e18140be811b073a07242ed85d9023a045c12f827b04f21f4c012899709ae234c17e85ad0cae13ac9ae92db0b8221742d4845b26560b621cec14f21860bf4461900d11ca083a1b6c007002e317a0e4c17d019e177c2a4892d09ea24a432a81c90ded05f60678605104203e4806817d041e0a1e36c836c82fb045c08d825f1042013401287d3019e181480680f90bde17742ec901b132e0d8c17e946701f20bf424788210842152435886f724821a047f7876b033222641438fdd0abe0e740be8206873b2b9462f8a7b112a2822143c8831092184c8de8a088333001c1498f52819f033c0cc800d048e0a1c33880f909620db6a3382fc850f033c0cc800d048e152412f88c3050e13d432a814f0dee1db439442478cb60a1c36541998a92033c12f811b108a045c012804d007e208427a86e5133212c44cf816b047a236c3b940cf822e046c2a4825f019e0664012804d0cf10666067854903321bdc32a836d001a0a2c123436d8236045c067827304f2097c01282150ab2118413982fd029e06c20ccc0cf022e046c2a4825f033215d4139827b04f2239401282fd132e195c33b86370d7a1a341b6839d0e0d19de34894bc8aeb033c2ba85e903921524123c0f91235072608d854904be24b427a8679029e07243b682468aeb1524338892d09e1066608b811b0d5e1ab44ce40cf819e164c365854903324374480803f133e05ac11e81df8dca1dca0ccc6ef022e046c12f8279004a0e7406781df09da053c96d84d7033215d42e041998332170226bc1952845077e2a481df049e499a0efc1170236097c13c80250d96077c0678997042a163c32d854909ae16ec05292db02d60b64813823d0d1a0a644d18007002e038462f8cf514f5135e067825f022e046c13c8025073a085436581df0cb6152426b828d058205ac11e85c10d7e1b5473e86e506ba19dc4d1c29310f33cac6d782f51e0d19de0038017181a29ec6248d2b108611b4a03439d873a411c36a44d7822e046c01285930b221b0c26b86bf0daa0db431b86dd0cfd135e2c985910a9221e42f386e50cfe257441840cf822e1b0c32d811d0236152412f80cf133a178426b92db047200fc16081530d7a161642e86770e7908e608d86ef04be033c08b8585023a15244d1899d0bc2136c11c49a384be033c08b8585023a15242ec84ef047305ac1278239047a268c0128279135e19ec16c8ced07b526be418845b0e66168a4d1c6cb0cb6097c006828b132e0b6433d82a5149220c24ced5fd1333097c0128845133916162a492db0d32259452a84e909ae165c97740cf8cb6097c067896508a21a32067c549133e179c365825f019e1b8c477869119ae16143e980f1022e0592067c549133e179c12f89990fa603c408b89a3019d26b6372867e93471b2c36182e893331b2c32d85e704be26642c286e519ad26662a4899f0bd6178c33d8999022e1d9c126499f8bce1774022899d809a13ca4ccc5eb0bce177412f828b004a265c16c8999201a21e468d86570489266612f86bf035a1b524cbc397071a1b522c2c83108b61612404c63f08ce199440449938c7e11ac334493392661b3a3f1c16727ba)))) (q (q (ReplayFast.packedGroup 6 0x22fa18ac3151ac63e6c2358f9e862b0c546b0846d1f390c5623483148e430b2c4c042ed85da277a173c2e7118e1c82173c8cf11550976173825d05d1188e78f86231eb528666da8da71e61285e6c195e51c9d285673b8e4f0606360a33cc6790ded284e1ce85bd07c91f861778fc50fc1116e2cb855708b521a63b4953881af035c43486051fb64eda3a1c5b1218a41d4423884b10a6174440f884110061d0c2088b950815284625b8024941b0fc40ef4a059aa24e8c68e49fd882e0b5a4bcc5b307cd1e0e0508978852b01543c1829487ef001c1fb8a9725722c021fbc71307ee171c4fc49b19452005c53d49358cbe0d9400b89b0919b24d410688cc926b24d4545439d833a0e72360c64509921b04801800293eb011432a828a8cef19dc18f83191de115d6201857493971af43b949bd8ee65314afb49b7aa4a44649054575839e15d24d8c28f1585170607a85c0935b1a0c59e8b3b168235b45a14737a98a1cda4d5c32b1c150c4e06380bd0625032e0658ffa933739c473c8d0d1cea393c2038dc6931f2e140038aaa92030fb4a628c3e810b11ac042437f9a3e352c1bf8d5e907b097c13180aa8f431e844fe48119396281450b84f30d0e32d44ee47bd8f4227f45028a190ea2272c1068a170d0e09548a5911f1f56476c4fa47a1940a286450b8687174e27721cfd4c3073e0a6a393c379074d06d650581b50535106614d949307b21062375c5930b3a12648fb464f8c9e1a1a358c5db2b190e861d0829a8d27095432fc7bd170914ce4d885328c9f3d4429b92748c6b0304082458f93461ac435280aa8ad7240c003899a89e726f400389b6893b016401240198b620fd400c43819456001c53a40958702025424e84f30ad6230c16582cd14ee18d22b5c381009a154c90885e10ab217644c78ccb060e331418e8c8d0e0e3b02279c381009a02542a992110bc21764496901b1c820b2c327449d8702013404a85530ab20e5c0d54095870201342a99211012a091c1c084f3012a230c24e8307198a097c3308ccb1d023b02279c381012a230c24e85532422097c2ac887701f229dc60e805d0126095c4d5449d87020254461849c812b163c1c0804d0aa6484412f85e10ab217642b5865f09e61a6416c8487012a13dc336c0c10049197e2b5858f0702154c908825f0cbe1a6416c465f8bc215642ec8487012a21dc27b456b8b1e0e042a992110bc21764221898f0702165c2cc84f30ad626b4640458f8aa60e0490885970b1e0b0c1608e90893b154c24e464f94ee263a2b5c381118613cc3498c8089e7154c6628901088613ca24ed2110bc217644c74381870212741cb8cd48abb31fc41e8cca89e30b0c476449d999612742788cc50cda097c60e881089e313c41c0449d87021274278c4f10c6912761c0855d0b1e165c24c849d000a097c63f856b1202193c3d087ac8ad7001463f865f04be0c342b5455d999619b42ae87270dd6057465746eb84be15642cb858f0932125c47786ea8e4f097c2a985970b1e274c393849919c2307409d8c8c8e4f154c4e984f1069633141c0825f0b2e163c186827f063a15ac6468c1d093913c62788d248dd7023c3b8466d8c6a0e062ab85530702197c39343818cda154c67494350ab2155c1bb83808ad71bac34793fe87030e042b54811863a3232404ccc509e731fc17a8cca87033264674838119a113c62a285e10b2e17642c784f109e6126424b88ef061900ce01986f30dde1b9450688111e1a20247884a0d80660bd44088f3510123cc2505c9e3078605cc4c5829a9013131440448119e16204479749cf939a2ba429b89ce939b14d429889cc940318042ff8b0093ff11b433443a7874e387c14d473b8e764ce433f49f3867a23224f8c19f2c09278e1d48e230535048e302924b024643e248ec91d0ee5048e008812293c30e4ca5349df918217b24edc6ab2bc5041e176891d020e0b9a4ecc56b157503f609780fc82df05bc79549c989ce57824e3c6f1062d1ff62109220885b15ac55d801717c1103e3a491c100490a6e2b58be10ad62f3414d8b1d04260ffc55d91a110ce211c0958faf17c60ec688f842c853715ac14d4019836e001c2078ff30ff21ff440087e51082436485b83b10e8e552c31e8018937f16ccaf693e2915f0d2416f88ae937304bcaf049b5894a149c1fc81150aee08bc878858927e926be1f795548e6b4314848916e8ad7001c55f8abd0b62269411c406f8db6154c2dd946d1f6a1cd403787a30ad5205604c88150e51226e130889a86df0f0c1b7441986f610622e5c52d0b950746a7281d093474de40554993805a264a4cfc0a316d912be0db84ae8e0f098438347a1808a1e8238dc2c50e350c4e63a8312933b4b4c1874999a4be107237fc2650dfe18da42bc045061a13b40824689879e215a23ac4750d1100be2df802e92535434908926f062f363c18b491b82f20d741d34901998a332c17b8ce491b7230c12384f491630bf44af80aa913f2084806865089a300a43284285a036134414284f4913755843834895996e33941808cca8d5f016401144db89b61abc6b481411b851abe09d9578826b2d5c7298dcb026e343a098c1311aae1abc09a8cfa90fb001c5f545c184ea0c5a098c1310b810dbe43e841906de262a448cd5b1a7e0c0468f41919c9e06446c148239a0e34241548d048393) (ReplayFast.packedGroup 6 0xc06cc4251eb500b60038aec80573ccc3c180d91ab63ccc01581371c1639dc001802d0b3100ae0158f5a805b1d6438782fc80573ccc016802b057e1e0a015c02b0006036e4f280071385036679980d9063e3c3a06cc0db01b23b9a06dc02d007e3ccc0018ce50582017407594270b7e0cac70580230382327206ccf3306420cf47bb84cd1c1500ae01582a701b2356c06d8f3281b300b406c86d1000602f41538059007e02b4417853b25d903660168003054e00fca478059015a16fc6728f3305fa008c0e08c9d1dce0ac41428f8e805b00b47994083808e2352016c31700561e0c1948f770eb239da015ce0b06563cca010c8ed060d000e001802d005600849e286428007000c7c080831ab61bd47c786ed1e663e542038e0b02ae39da016c0031f02020c6ad802b00c6382c01686f51f1e1bb406c8f32805b020c015806302ca3ccc7c48e0b00d2000c6ad802101e21ba47ca90ef09fe078401640f19ab63e047c484691f1e126c15d82f0800709bc015802100060a543214003810609bc79980f10056000c097805100c601a40338e0b01ee356c7c78f3305763e241568eb90156266443a42ada01e48444229032852b10a4078426f805600849e28f330dd23e5401580631355078615a8f5b1d72258c18383371e1d03c6041802b004207840788f8f2b0205920f0c0030a96403c18b40f18d0200ac01080f11c164e9437b40f1810604240b240838106057c73b4083810600ac02e80211381020e015805d00424efa015cee70056356c1378f32805700ac1578f328057000c015808308ba03c47c0900f03c23e3c2368f8908520c5a0f0c003201e57ac18b40f1825e264c2348f8f0dea3e22015c02b004e3ae46db8d251e1e0c64799408380aa008409780830f161fdc0788f8f13260ab43348f811d7218f480d8f9707323d6a078c2851e65008679980211f1e3d6c16383608043008418b877d0d0203c47058021062e02ac0608f330006356c0f089990f9a152c7ca84071f02493430e82ea83c303c4705805300423ae479982a7025e21d47c480f786561bb47ca40f1804203dc18b402188363e3c14a8d5b03c2008417e8f330006234c70581650a96403c45580f0852b078401082fd1e660b041678ee70646382c47281550ded078679981e11ab60b04773826f8646382c0a98e7683c309dc2e080211b6e3ccc1538003025e09bc1ad87d50f0e3d6c15382cd057e3e3c77381e10c9109be0108db7004e09dc2e08f33054e000c0978f5b059a0afc7c78ee703c20a541fa83251eee1db47ca40219e6600841838f0f1eb60afc137402180421df46ad4021804211847c04021887e106c001900f0a960082230c41b1f1e3ccc23081511c161bb406c4461883610fc010cf330dee1f34787831d0042382a21fc3491e65106e5028f3286c33b9c142c6e9064a3e52137c3191dcd078622e846b087e3e02078cf8101b3101c7ca40219e660a9c001812f00420d6c3ea87c701b23ae418b826f268e3e046ad89251f1e1a64af540d980423ccc09782a706b61f543c380f1000634946db80d902a6055c6ad8f89140a3e3c23686491dce0afc7ad40d99e6604bc153835b0faa21842e0800306d603647c081e10dea1bb40aa8f8f1f2a356c235836083c336dc7c4816b098a0b3c62184671f1d03c607b82fc8043000c46982fd0156011449740038a92000c32880211e6602ac4cc86e901e203de0a78e7681e326ac7ca402d9702001c5534021862e000e01480210d423ccc001860e804300a42a48f89025e1e346ad8021050a230c7c090c3005a11a4476897d0c1e3e3c30d86390cd23b9c7ad83d1053d00863c68d5b005212f409782a71e66118430781d3000600847c08913140a3e3a010c54904be03dc0788393004207848064393841e1a64a09900722d6065481d41e183c22012010c3d504be508c64f841b07260082230c78d0a92339417e90c30e9e22ac953804d0dee083cabf860508c11e36014878d0142183a3c6c03f0a921df446d46a18052097c410898304e61e343508f8f272218143078fdb0ae2411c0cf81770e191a86014878d1e6603e417e88210a921a0437b86a11c160c8c9e08ee68d430164063812d0c1e22ec350478d9e6603e42a492a70f1a1bdc9d28ee706421db47bb478d8dd256044fa40db855e0aec77395811f1d000e0e985491f1212f409780db01f225bc6db82a70142356c5028f8f08da00043c287890f1a1f5c001800706b5281637482c313eb3e543c1c3251dcd036e0e98549097a04bc4968783050a3e048618d5b054e244c06d459986523dda22dc00713aa275c86288531006448c48642f19546001c5be428b8582166422d4283985a41c461340db93ea24b47bf90dd1f1e011414182a71e620a2c7c382f101b6053c0ac8e09105a35640168d79273238d2178d0dd13ea3e3c79882f70f363c32145c9f521ba3e3c79882f71e1a1e6c4fa815d1ce9036e022828b0c3a0bc406d49df940e0fc4507498ba51a24021d0c98b074126663e686f685730ae450245798a4e15e496444a7a3de3a620d5c1a3094e06aa24ec03b017a1272414c1f305960f7a072c2cb105100c601880e4919f094c014825690eb00ac43a42f990b20be2422c59324f907860e281e103ca26640e088451a4a071c12792d5118f30fc0cc48bf8e3e001c57548ab91ca)) (q (ReplayFast.packedGroup 6 0x131c0138df10fba0ce47648edb1a7e11b405b80070371009e001863b1b423cbc20b80d91d9234fc314802713fd01963b686e100a20bf40228065019e226c0b7406580ca1db409d831d063622da09dcded064e3c1a032c05105fa0114370889b01b2019406dcd29063234c2032c6e105fa1dfc03286e900a2011444d805301b20b6405e956102521db43b486ed1162011412f827704e640bc14d855710ba036c1e981d10276095c2c5413b827616ec3ef8ee51dc63b7c23689de827713cc4e992cb0352063a06dc37107b613bc41b40538dc2014c06d93a501b204ec0d582bb0ba506ae0d582af0dd23b920d5c6e91ab104ee7648d3f0dd210ea06dc0530dc21b7402886e90dda1db406d8f3102763b241598d3f1e3e1094727413b8dba1b8406d8f2b1be24efc00983331f8a3bd206dc0db05760ac409d834d035606e634382248357379476d8cfe82770ac4231813b1db6379209dc2b102761f742318e731eae1c6c77140db9c120c9c7ba40538dc21b7402886ed0eda014c9d2812901b2036c5328d23110e05bc3ef81b882df05bc76440db81b204a4314888681b301644178b5d05f9014e06d87dd08c6299476d866280a3163c01c805104da06ac0298df119fe0ad41358de501b209bc12a80ec84df2794003864c81b348543d7405380720144136800303560c5c06c826f1aba3cd402982b5026e1e544f289e713d20c9c142d09327c509be001803900a209b40d58647062e0364055869f04de1bdc2868285274211dc3e184bd107e0cac1688f3108ba1994240854c84df06ac37a846304de0a161958d3e84df1a7c060805304de34ec23b879513ca279c2ff832b067e3d9a137c2b50a063c7c9f48c190e721f820d5c1ab1d4109b613680510072163c1378de51d920cac774826f8c62268a136c0510b1e09ac19e83231e6909ae70683251be106ae6ea832b1d7503fe9b88f3105523ada042c317105e140a028c05100720c5c055831305c6140cac0850c80ab179c92040518b1e0c5c02881292952115c85f890a80a302ac1339241000600e418b80d900a20c4c07f82ef0d3a015437b942f08321b6c0424055862602ac177869d04ce49040018039062e036402882e301fe06ac0e98055083202161bd826b097a442a02ac69d0c3a0c5c00184fd0db614f4a17924d08320dec13687c3107e015433586d680ab35747c88f8300aa0212028c1ab03a60c4c18b80d9015600e4001828505c609bc02842e3905e50a436d82ee80a30a14774869f1d263b2469488d708ee1f0c3e4883f0f120b8c3ca89e70002014429881271dc613f437a84b90dad0b8e1a886931c750a1637093a5105e1dfc7648e931a52014437687950373050c77141ab815600e40d5858f037209be9e6945f04ce49020dccee91d920ca476f90051c7506ae18b803905c6036400180ff0c8e163c0d58f351a7e209c1d583dd1e3d06ae19281ab200a39e20d5c3211ef103fe75083251d761db41908eb081ef1a5c3bd89ca8073163c18b80d90156030401c800301ee09bc37b82850372485417786250c5a1a74a2e82eb01fe0034021872681ff0a9c07f84bd03560a6c13583d504ae38c20d5c37b07b60dcc40683a7100e06aa175c1f1008e1882168cea11e620fa469f4285905e27f2137c6f501560c5c06c883d018200e40dc82ef0d3a18b43bd92410d3203dc153800305d612f4137829b06e606d416882c706fe11dc1428ea084df06e4153800306f609bc1358eba85d706e488592ed08c60a5207bc31701b220f401c80f70d321dec05580c103720bbc34e9241054e000c37a82eb06f609bc7c58ebb0c9e001c13589cd1e7a2bb2175d49305dd09be001869f01560304153837b04de09ac25e910b25da118c22d87a084df3a8475a832b0c9e375441784170a12347c12b858b08b509ae323939f04d903de01c831701b206e405580c1000603dc37b41b9825209546e387911cf103de17786250d3a1acca49924106f651741ea839b04ae39e47278e311c3a39d413593af261d03664a280aa807300e418b80ab0182036437082ef206e558c28e859d08ae1f8437a82d705b60eeca5f40d98156030494492ec807302ac18b80bd0dc240dc01c8d271c36538c37a82d68073036405594670c4a099c37083170242490415281b9008e00ec16b826f0dc20a9c00180f70072050c14ac45b0d0d06e634e86e1107a0c5c153800310e6188410a84bd17ce13ac29e81b90dee523450582d103c203dc01c8477050b3a4c1928eba84df1bd40f0cf8b1dc60c94797403980723a8207bcd5d1a5203ae1928d3e81b3234c0554003800639da015c6e10251000e06c8f33005603ac00180f706921a1a07bc34913b9036600180f6805707840158f9500061ba479980d91f1d0786001825503c203ac001826f08be1a1c443800713aa0a144e785270b7e029c9a789d0850b00ac7ca86ed1f1109be001825683c309bc0f080eb0006095c12a8687000e0a14799800301b30aec06c8d5a850b03ac00189d503a6117425e8887014e356c48980011f021e1421587c513a624947d88eb9109209cc7ee89c50e2e46e2137c02b04de3e520f0c02b1f2a0784137c6e91f1d0786075802b1f2a000c47382570dda3e247ad846d03e6356a07bc22704a903ae0158f950dda03aa078c04501f6239405540eb9e663e240a18d5b1cee) (q (ReplayFast.packedGroup 6 0x6ac1328385133a097435586cb05de002c8f442658de620b20d5c9a30b1e014418b86f70c3a05440ae8549249a266a073c02d0b6a006403e81e901ce06ac4d1858f0156014418b808d0d6a046c66b894505ae252434086f504ca09a4003833f1e7a2b120f4c25f04e609e413d838d07320b3416f883703d2216477a8f11064a3b0a0f4c6f703b2198c1fa88d505f907663da88d305cd06ae01685b500820fb403e801901ce20f42c780ab00a20c5c16e80c1128a25243b88559042a076430386bf0daa0d741f187f10fde21043fd81ab0e621d1c34093fd05ad06ae20586ac81cf039c36581e904c606ac377934283d3006402083d501ce1b143658345005a16d41f686ef05ae06ac81b82ef1fea1f6c84b94d303d2057c36e826504d2001c2058f3d100216dc8b08af684d31c7c19042659f163b3470341e985ba1b2c35c87e90d1a155c399820b0bde181c462835d07c61fcc3f787ed216e1fec449861308164b9c62f41ab8cc64d1c4ce40e790b21bbc331899d0cae0b5a020c04100fa019466c8f2b03d23de407387730b260cac1928e030ede3b7a073c5eb0eae0934a33831f1e0d0106073807d0032167c2d081cd00ca0f540f4877303561d5c132825f04c620f47a580410dde4db20f4c02d0db21bb437286e9004e3dcc4d18f750052119c8078f7083570f543b987570ef63dd4020827b057e19fc3464041805a268c3798f7308ce11b47b88d53070a010492182f91291039e03e80651ea502e616d81e913c502c61f78f5280fb073c201832f00fa02e41e7843e80fb014c19787390806073c03e80e714fe140c1e880b10da61f844ce814d02b2092a073c07d01ce50bc33994911345039e03e805305f6006439c8403039e143402e8f5901ce0ee436a81ab120d01f619782fb003209a439c840306d21b7c03e8459a85e213433986550c6d01f67ba8ce300a6073c0168e3f08b235642be807d07a20fc44d8445983ea34021b4ca7f071a15d2197c2fb005a00641348403039e10b40b6924102de04e437686e90006163c7988f870052403c7bf832f0986205419085b725c621f217dc02d04d2100c0e786810d16014c05c816d248205bc09c86ed102a0bec2c740b984d2073c20183cf149202e439c94e524920da40d5845908be09ec311868d0271117e13481cf08060f3c52480b90e72539492483690356116496984550d1220c4af0445984e61fa405544578806073c1e7827305b610fe524885088770fc48b38053068a0f3c05c868c867f46f47f890f480330cfc003801915b50cfe00c836c866706a457042bd80a624d415e430584fa0c5a17dc029201e20b200cc1df0bea005c0168019159e2434a2d83331092214c1a8840302de42143cc843b0bba1d2c0b6875d0bf61c242b88ad6804f1b940134019802e2b3c182840305f62b04398833f15aa248466b811d144e40dc2bd8018867f2b3c2fa802d220e4e3a182c00705f600b435d8ad50a5600b42da933510a6200c423881f000e0bec21f833f15a625242a4802910b22514182433f888e2c4c87b832b067e102221fc447108615245698b1321ee0cfc19b8f0685f717d401686d10dc22b542958447271e211c424881f210a43dca0a8ad30ba225242a480290ebe23ac17d4333800e2b04199890c88774b642c18a26835721b400587e0805b06ac0038aef005a16c44d28ad0885345d49f1442586b2014a20dd2a5217906ae0168add035623dc20d8c0523e204ac42390c51895106e0168add035623dc1d58c2507fe312c1d881ab11ee2b740168cb518490cce1a88734805b00b4624416fa48204e401340538836001c4c7805314462ab49f188531006448c54f4053931e106c00385b1155a014c19983d102de48f43848711155216f40cf95ef0746278c4b381ac8667106c0038aad0666263c2d889af02dd014e20d8007155a263c54d871300a6171c19940538836001c2878a9b084a2a14556871302da263c2fa8403248204e436886e100a62a9c5bb85791549109620d80072a422ab220dc41b131e2a8432f8b07084a05bc1ff8b8707630ec44334427947a5672212caa10cbe2c1c10490ff131d106e32f8b071542263c0e9897710b6042c4f244199e5e34fc2348f2c880f11ac6da43f58f5a054417e43e99a7e174c6ac43c1807600fc18b436d86da2b9a1cdc0ff1d920adc749437f8e0a1bf41d341b5a6e606d21b0d03705f90ce6597805718190cce54e800716d10c6e18b831b05f909be18186f51e620c5c2a5900f1e5a09bc19c800706662ba219cc26f06061bd479883170a96403c7968c43066711ac69f815f142909be18b84bd098e09bc996810286432b7c00b85b6863705ac47786788627071481042f1941a1552175c1c1032a0802171c237236502ee14680ba85a3095450b429384a6285a137c4c906063cb2136c4bb0361040e0818f8884d70c0c0014103820636ca0e8cdb506063cc20dcc731003106ae624801715b906a6003801718ad063e4ce84e7015505f698082610e0e1c520b7cb6f000e2a7a09dc3bb07820e7a06cc4590b46019c33f40cf84ce018ca2f9241016f0a94312946680cb0a4c003801702fa1ab2013c6d900ca519c02886dd0dc2014c15386e90dda1db40328427004e02dc0679143116d033e19183271dbd02de02882bf1bf20c9c7a9402780063cc47978f2b1b42) (ReplayFast.packedGroup 6 0xfb414d8051018622bc0ef40c382da16c40ed83e7018505c6468802725b5030e20e80070a96289c0d0824f238a028c039926711a21a6496d941f0096223c0b883a880a310741f680510186068496d834504224714039896d25a1084600381db144d0686003805307b20d3453980e78372289a061c5c900a102c64c3854b06d62414052931125b60d14077811b0486408c06180ce80a3039c0ef402f84e20144003880f005e093c51885b914121cc456c81a107de02c458082111f6e0f6c1ee888502f21c2434c80a515fa4c7c4ad82d08343001c2dc8a090e622b641f78b0104223edc44281790e1210cc57e402f800e203c5048729005e261c56c8269016101461388a09101e1cc4572836d0c060144394802f14f616e48a981df113226ec8ad870903420a6a028c271101e0a641b68ae51412093c53d89570536014434c868f00a60f7414f8a0907c2077a028c24f06da1cc48a988990a96014404d876080a3093c1b6873122a622648a0870b0a960b44052805307ba4f2402883e105050b462dd85530a96211424d849f207e42b42cf868d0d0a1dcc08b82350a2a40bc012856512b90a661388ae5101e28242a58695053210d462d8729049e29ec0db910d06d90a662dd84310936125c047809b0b3e1ca40a9868484e31c2c2a5801705320ccc138824f15ce26c400b8ac300ca4a4c44c914105a22b7a14cc299049e005c2d8870b0a960194aaa8afb159a28cc1688af72282425448b42d18a4e3dca14cc0651cdd09c698085210e5200bc00b8ac30e622b3c14c829b07b60dc41384299959e2b9c3a890090e120684103426987ba17e4468402f94e64834394807306c6449c01783d8847f1bdc47282fc841f1a2c02941ad858611620bbc26104be06aa006d4b1001a0a24a70838d1cfa05dc0c241ab90aa0b5c0294199832e18141ce8877201501ae3e680aa804f009c2f285df033201ac46181ab020e02aa0d5c19900d6230c27686c305d226720ccc83d09da0752035c0270bd617a42f285df00d61b0c36c81070d6d05260e2814880d701ac363866105d202aa035c02705d206ac02384e109da02fc055892d00d61ba4817876d033206b40328268835b0f3c3a48a4880d7009c17481ab09da02ac49680bf09c2011c35e85eb0dee083c3b982cf05861a4480686370e3a2314872895d035a00942c88595209601aa0d5c6bd004e17ac17e899d09be1bbc372804d0ee60a6411f82d903560b4414987e300c603140b883af24b242fa0d5c0290032085410b82412076401c0d5423f8bca0c6c00c823f07ad0c6e16880a105250a6649684df004e177c1cb8721057e0e341cc908f1062389417690c92019009e1f183f5004e196437286ef03aa102c496831b0d1a1d9c42c887905320f3c21f429990f20a64160873b087d0a6643c82d9053210fe0328c3e886f34fc698831f1ab9102e1f1802707272164969431b8706409a176ce25207d009e1f1840b0706009c26e84d30bda1bb417e87670ec62472013c40b125a0e0c026825f07ea0f8c013802906360bf412987e30142031c1c9900d0c0a0bb2013c3e3004e095450a402787ea009c107801888170f8c18b43f587c6230c1fa84df062d0fd646183e307ea0c5c3db902687eb230c1f1899d10b21dd21f1c4eb09da0ea41f18fdb07ea230c205442d84c252943a48e3e87eb13b427083f50cc2194c4cc80aa8817230405543f589da0ea427083f5107a10b21f1c3e31186198412f83a9081610b6348868c88170ea427684e107eb1d9437b43e389da011c26043a989da1d1444a83838aa60254806432f9cf638c41c18e1c85f7028c01642f984e60f3c1d442dd905a09e624d802c84d31bdc3b688c684bb2b540038c2884b71ce40e791ea8417029c01641dd99820062069c52b175d021602780d280a3028c05293c900a60f748fc403991ba014a00cc019005a01f401c805300a216d4345808503b30cfc504408580a2001c01685b500fa021456680652aa9021602880070072014c016868b0b6a00641f791bd1116223485b88031d32516ca84808515ee13444eb4085805a01442da89af0031014601c805300fa00b41b686ad00a217d43458b610a6e14ac2988687066625c4190405180fa1ab401c8053005a16d434591bd11161ea402884af1361014600c836d15ca180c3a8802d0b6a01f4356803900a61a2c8de8883210a1d7c35c81dd18b61cc48ee870903b2070c2b885bd2bde177c302900f00a2093c7448249010a53ca0ecc07d0d5a0db401c8053003200b4216868b23b21c4c2428ae4807301f400c802d007210b42da81d906da1ab439891d922b6180c57241d9807210b403e802d0b6a006400380e725c60f9c56640e7800e2c046858a08819f4b8c0038acd12f228ca05bccf91b9211ac6e64041886e262201cc0e7008202dc01c8df9047a20cc727876d063e1cf40678e44817337e411e8e5e807302dc02080e704f201f408481ab02121db43b387ad041600e412e885903b2014201cc27300721bbc16d829128ba02e40fa825b0cf5082ea79894b0bbe1794139820b007106ae12b81aa816f01040738269016d09ee13982da816f039c020807d1bf2046c78f876d1eba0c7c1928efb016e3b5213cc2431bf209a63b68f1f06563d72073c04101ce08ec12181ab8f2620ca073c07d005a039c15f82c5058e))))) (q (q (q (ReplayFast.packedGroup 6 0x434687890bda1f5c2b2833106b619dc00383f70e262b32198cec903ef3bd41988f3483474074096823d0daa1c144de406183d63f9c0d18173211d00a6029802709561b2c17e8165018e1944014816b05b2018444f8253133e22ec86b4061804e194401483830d964cf44a3812d00c2094c0fb886887230b741c8802701f10e460a682d71a4a198c0a682d7029e34947278e3b0632391206dc2dd037e118c3148047017a06ac12f80db201e484499b85bb2ac2407206dc2dd0c52118c05e8857000612f4013830701b60e447988ec91e5e1a8c77a439182863b8c18c8f0a81b7036c69f421d8732087219ecd291aba0cf467f4049838e080466a8e3f07920124396438982ce136c0df426d862e3fd44ce416182c22c7c0df41ad84da366a0a6c14d029e05640298389077e0ebc2be4095871205340ac8053077e15f4010814f0cc60efc1c4814d02b2014c2be88ed01f2008432a8397107a057433981ad0dd20e6c04a85a107221baa1cdc14d02b2014c1df857d0712053c1cb86e9107a06b401088ed000605742448d4d1eae0e6c7ae409591da03bc022809508590efe1c4804500a605340ac8397107a0574a7083bf05ba406c330838d106e1bda1dfc389029a053c1d7c0210dd21eb21cdc69f07360ea419b8e0487531914261880b1af10e6e78485391bd90e4604a86552422414c24490c90d621af21c4c053029a05641c8814f072e140c28683890dd219cc1518c19000605749f483bf073633fc1938d5287370ad475a8dd5196e3aec82985391d650e460a6814f00a605641cb85030a1a0e2437486730546000c0ae8ccb1e5e34fc6f88f350a723cb4ab5905309120e421cbc4bb0dde14321c4cd4d1d560ad478f414d80a6393c0a684bb0dde0c6a0a6ce4f00a60e24686815b029a1bdc73a82b1278238ea0a6c3891a1a014c3748e79029a00849e38e20829b05344a98dc68713393c029806d05760abc73a8e3b0ce61bd480f816886d7070c12143538c6a02aa1a4cf591e3e0ac476a434388d63cb207fc0ff07363b921a0c50300a50c6e71882b71ce90ba67398e7108ce39d214ccf551eae119c7ac42959e5e3cc42338f2c84cb1bbc13242839aba3e0c2358f9084e334a4770846b1dc909a62a5802c8487201c456423b87ba09cc1ed4221a00e00b2108c44f005907a646987e105ca519a0edc3dd1cbd075e01386ca837f0a5447f81bf09e6075c00389d5121a0fcc87189d683af20440dfc45b0f79069e1478ec882e32cfc0038a90813b0274573892718be0db43708543168a069c0dc84bd005a14c40b881bf02da24043198f8b06563cba0dfcb4503ae36540df85bd07a2067c807807f13c6159449b41bf9b2a16f40cf89f100fe176c0a994d282e3317c0168531097a37ac4948f7c813b0db45738c2f041a2d140b88c5318be16c42fb809d018617c40164171968a2b9c3008c5f0b6205c20d3cc530a92317c4938c2f013a1b84898802d1292234c01382df0069030e8368c2e806708241138977218a212483585f7018600b429581a70a9225240138f7d04420344a2a84f51f0e21643458032834f4314424908520d6211c3f681d3075617dc2d88c270442428c8f1911f0ea24b8c1d880d10e121ae420a829b07da069c47c915c818702742df80a3184e030c971829a83731b8493c844f0bc223644bb4171a8fa211c42480e7903e149c08a930719fa2ed428040e1833e01fa04ec54b013a03844748ae7218a25dc424884b014602147ee8841040e2b8c8dc84210b86126a070c09d12ee03842b585bf0146021462e85b11d0e0a6cb01807e81c312f44bb85bf0146030c20e829b010a3a1c2c240c380fe05e40cf95fb0b0902765458b45218a21247ee809d147644bc5a087b3166502765a28909010a1a0c028d1e5166500d67848f0b08d2119c6988f0d11de1bbc055402f803200d40178acf002e30b2017c0350d5a1484017805115ca0274061829b0e620e2462d8073267a29ec1b68c110b72456a061c0a50d322b94356852107da0d8c0588a7b01861f9c464828d03d20b5a061c52106c64b6c210820d0fde3f742b080e10f9e567c1b6409d806a00bc3568521126a02741b183dd0f5e3b5204ec29b07b20d7c76a81bf1e91014601780350d5a0fb404e80c300a20a6a061c9350d5a14841b189b111921fac85b8017218a2b9a04ed2db006a148401785b1013a0a6c1b180c3053a261413987cf0ca2408a061d2db0842029400b854b02e2009c7688adf198205942f9833301a251f42938507109102c696d80a50d32152c25482d905b605c401384a104760ab204ec6ad00a347641b64035805e0fb400380351412237c5608051053602741ed83d9049e05c4058409d94e6033a028c00711be28241b18a250b66001caaa8acc806b00bc02880c3013a001c12781c314e647142df80a306c600d47448863033e0e5c124880f11ea23c402995571a32149c5b0409d930a0a743b680e70d324b6c3e7809d2045039e02983dd076d030e1f6854b018602940b8824f1da205944a280e703430b7c1a48ef481cf001c56c8a27069206e2061c00700a60d4c06181a111c60d8c07341a18186014c1a9800708121fe440087d10fda42dc2d882df051e06e441283410686184408484ff198223d41b18a2c8187014c1a98007101e0d8c1478409146229143fc4051805e) (ReplayFast.packedGroup 6 0x42a4493852f0c2e214c4018e1080fb01f40bd892300322c04000802f037e2b3457381c315b616c41f783e713b23f84029951b06b220047f990b70e123ec4a2c8aff0ada2bda000c00102f6248a02ac0550031000603e856b017e0a9c0e780192baa494c20186990dca1bb451f82150496397c17e858f093a0afc00040bf80fa2b9c43e8e4e80fb01f4573817b124600642df8b01049e06fc05f8acd00aa249c29793a9108e214c40f8799030e1b44391835103264bac285814700da2bdc22280d10a8a232ca05418780fa05ec4918b01049e06fc05f8acd15ce00642b58055124e14bc9d488531006100c0e3924115b605b4adb843a80ab1b8402a887082f705ec57340bf960201f4573818706a202fa0c3c07d15ce15ac0c3812f04aa00648b78801216e3ec49398aff010a2bda0c3cae700fa02fe0df824f2572248a03ec07d04a600bc12b407d84a6073c12b8b0115b628cc573856b00fa100c1f880bf034206e44ec8187083e3cac48b85f310fa4cf457b41a185e606820dcc6dd0806073c4c2902f0d1a1b9452492330732163a05fc54b07e2100ca6292150eaa1d5c133816d029e054c3d181a1047e0c3c05f84ab053a0b44908417b800e2b6c58082f5037e4ae44bb8acd0372249c26b8115000e2b6c4819475025615dc4238af71f621b2c4a4817b15fd06e60038b0115b606e417b802d021251d409584d7108e252474c8af685ef1b84a6984b7096a0bbc3d642f5800e2c041f98e3d234a249c51993530ff2211ca8d945b00a63bbc01642ed8366074c4bb885f037d0ae615c831f1eda3dbc2e28f6885733bf477f85c51e010ace68b8dd11cb50a1e2df802c84df0b2c1ee424d858a392a11fc27f0d9202aa0e8cef31bde0cdc793414d85b60ae402940f1950e001c59540db80d6001c51040c9a48200ba01cc2d50071031622e88bf0a4a02ca05fc31504f102f60138ea281633d142358f3e812b0c7418f8d0281073ce42358f40806b393c68682bb1ce900a601480350106011c27683850886154c2dd95e112ea25ac082892f017e02f4062893f0b3e114423d81d1126215942b380950722032486e82bf0996094c09c80b10d0903264f183a707720a92062c029006a020c27695e1070a110c2dd8965029902f637980348167315c0038af88107020c01a8265005a152c0594083806a020c059c6ef05b9020e01a89c9005100d606280350052115405e84f1034602cc0164035810600d401484e12bc1031601a834b037d02f60148455008a00d43cd88d50cc502ce0148083006a1514af04083806a06fc01484630106578446a80f10a7621aa041c029006a06fc23180bd005a020c4af887e810700d404181bf0052118c05e814312be2242041c1bf08c600a4041841880d726c451d406180063cbc43f82f71a4a3c2a01ac061004e00a40a692db00690186059802900c201ac37b8699029901ae014806b00c202cc0148045018a4844461892d0b761a644b286f70b3e20142dd89650b3e2344497810504a602fc3b6824c818b0b7496d88ec816715242a58061805200d4023900f06a500d60168029029a000c01a854905ba106437483010166000c180802d01b611a47c5887f05860c947714035805a00a40a6800300c21bd4374841906020bdc01a80c50192036e7c18eb305860c9477040c9805211a4692887e818b0c04059cd1f05860cf40a78d0c80c300a416e815102ba1bb44cd40298052018400180c90166031401680db218609bc37a84071b61036e062802d0166018400180c90206106423483031b61031603082b30052059446982fc816700a4059854b0166018418b88c30052059434c823e8167018418b8027201d0186030899d01660bb4a0182ed005a01841438a190346031423580da85db02cc159c54b00510a1e37880b284e31a3c01640db99ee0bd469840c59b620bd478440b38dde01844ce865b01b60b74908900f0b760744461892d093e167c40288090052059442280b321120a9c0b586cf0d4a03ac06282531da21cda062c0c5046a04b20e8c5dd0d4e24ca06dc02705b9018606d80290de6018206dc02912761bc40b24029837e0a1c17e80db037e15fc314853d082e00a206dc2ed062e0bf400181bf04e215fc31486f50052074420b853f063100a6014800304e218a437a80db0566074218cc02d201e068c235813d1b610bb60df82878de618a2138c62901921bcc00141f78a8a00b2075c00101b603ac2a58549029a0b5c807815d03ed03ae07581aa83ef00b4080cd0d1cea11ac73840eb81b6000407584e10a8a00b408081a39a7e0d0c798410181d6036c00084e10a8a00b413886ed064a0a0a075c0db00021bb408080eb1d923ba418f8ec281d707dc18c83251e21036e00086f30dda0c5c06d81bf0afe00a407581a31e6a393c19d80371e55068e09e83251b7103ae69f83251ab9036e09785490a96403c0168271050603ac1928f3113263cb2064cd3f060633da014cd291d9204f46c9400185ba036c1c881d502d605940148001047e1b9432c8061133a403c461892d108a0bb416c83d51da219c2030c165127608fa000c0db0722059400082870ded000616e80db072200a402982d7201e48442dd8413207e4cdc22e827305360134330838305b205940b581d5025e1b94a3d87e9086e01840d180c50192045c12981d307a6)) (q (ReplayFast.packedGroup 6 0x2ed48d3404f800e0c842e6402f80a200bc00b804f00ca021402980a7014200a40038909041a021c14d83d504e602247dc8bc3032603bc06e4051805e005c0278065010a014c05380a10052001c48485f7041a0144291854b0a9218542e68849094a206c043829b07aa09cc16d892b178626b44e380c101bb00540a440a7800e00bc00b805109fa0894051c2550252371a042c02f002e014427e8007010a06fc112825502520d3c6e14085809e0834003802f002e24242fb80650b62021c309829b1096210450191e7237a00b438486810b7e028c2a58189108a40fc01484a110aa2384341827f071a1a34462883700ef1fa437b402f80a2013c4fc802f037e043c03280190b7e083400380850642180406e8077014e1a64073897f03bd039e3d587b1103e20742944077809e27e401781bf000e0d94032820d010a0c8406e805109fa043c00c85bf000201dc62d8553294a37948858d9280ef1cc403b4085800e26543988019010a000462d8077878a077a027c0510c1601940038209022a04340df804f037a100411887bb0f82210403b873106ea014c05080e7005a111c2da858d03b6153c14d8c5b100a0f540e28bc3005209ca073c053014216fc34c8965094203aa03bc07700a1013e08681bf04120144032800712a228242fb8867108e21240738c07000201d4051804f0052302c3fe8820821b014408a822709fa04bc12a812902f628240868e3d0652370a0bdc05104120194003840120fe38f43dc8fdd06ea172c5db8053005a05ec628405180ca014401685bf000e06a429f844f215233044388eef0bb6178402994a5035e0834147822b005e0c840df957301ba364a115c20d000e2d0c2d88867010e212c000829b108223f48f385cf1221083600386ad01e106be0328eef00a621c425b85e11982042436d85bf000e089c104837512a22824aa081af23d61ccc3d188bb257506a600380b303523024880817080a316d422e801900ca001c0288b4314120824200837523e2014c3dc87bb20d61fbc42081db0536000410689410052087e05081be841b0004139891f03bd076e832800080a3117400c800700a203c40d081bf040a2fe20d0c00700e901462fb845d0032019430988471096214c09588410f3247c45018053010e0a6c028802900da02840df85372b79014600083d5000e09cc0448193033e25ec38480508327000448895c91d9d021e432800080cb021c00b8007136200640178001032633d40ef806518b608343fa87b30641064e00b800713621ab40db800104ae1cc44ab81df00ca0a6c10689bb0ea244543d281db04e61c2448d4087832609440df8007010e042c0d08a5f10b60ce20d0c193037e021c08582090002001c39881bd080247c41ba95410f721eec0298a7b20d6210487085b922aa3f0c4a0941d076a0a6c03682730d020a340d54087837e000400380f113f228ec98486670e121a0c016856d0b76021c2e641938002180c003897700d6255c07889f90b6606dc86d829b0e6241749848179108e212c38487e510824364a0e90510d0201b4014818506ba02ee8b283b30176014a0c3c053294a1dda0bdc4bd000e029c2df817b0b0a17f42d5895917c20f540c385630abe05e42108fe30c5e31e20c3c711000105ee003931f033e2f847dd81de80df0a6c20e8227000217d486292e310ca1c4c424884b20d621044668acf17f2087c38c81c702f230ac088805317e248dc016954100de045412e4131826205960b281be827f3424558813f1afd058e69b846708da34d208ccf1b1e2e11a469c4083893600b408c8163010635120b1c46708da350a08cc49b023200b20a3cdb11d660bfc79640b181623522074c23301d104667a08d4708d23cea074c235046e1a12061c59b0ef102fe2d38c4c80fb2b7c29a8ae480eb00b40008bb3108e04ac40f8075000225dc05f81d315c247c403e40bf822a2c4cab7928b17f200cc567407d92e6097203ac16300ea150c000802d1766211c09586e100fa534c9c9908b021204640a7859d117a07541f687730fc21a340e4899c80fb1b8403a8001005a2ecc423812b044e179c03e8109120222f203ec6e1206e1eb203ac543000200b45d9884b1082211c09586e102c625dc03a8adf229e2b8c2a985bd00fa176c05f8ac3281640dc28987ac817f25dc2de8227005a21940de840114062764117805313e2067c4a18109249a1f8a03ed4d302124a2c5674075a51225240a98028800300040038c5f06da17dc4918209017e01f41f68001000e01d45f1836d1246082462f88671d0e211c62e812b1f5e08ac1168c0f035e045439c946d124d01f6000800700ea05b45f1836d1246082462f856b25f2219c7438a7d108e3174095881f0aa63ebc6078739298a071c46c86d128da111449390fb010a314a03ac001000e0db44918c5f00ea094c53e885b021626ca03ac001000e05ec6078739028e0db44918c5f0ad625346178867108e04ac03e80c3251606fc493810901d201d20bdc001000e0db4491820921fe317a0a3c001000e0db4491820918be17dc05fc02d0b5e184c423812b299e00040038c5f0bee00b42d78613108e04ac1b68923013a06fc03ec007217a30ba000cae700022b340bd8923005e06fc580807d15ee2b6c1f78f4680fb05ec4918019160201f451985b300022b34573802f037e) (q (ReplayFast.packedGroup 6 0x90e03a824300ae0212121c11d048508a604b821f02b207cc114949717e508a611486cb062d09260ef809d046614c412481f31ead092604e85311ce506760ce81b780562b3a0cec21f033a02ec04383d11e3d0676003894e830b04740ee411b850e08cc0fe40bb8002077c08d85b104d202ecaa588650b8e214c11c87091006067ca20841112f6109208dc73104d609a405d80750b7a070c0ef82250002061410f81fd177243540ce82392a76148c0b48117023600920d3c8371ef63cdc7cc876b064a096477541858756014c124834d034d02ee04483ab03be06dc2d980010e624f8c4df807104ae21942e38847109605e403682390e121f9442090d9030a46f41ae8681017509ae0ef92b9010909a60038ad704d242540ef4269875610fa133c8331cdd096e05381b284af00a4036807084ab084428d4251849e015a097c12f1cad02b609780ac824b04bc0924127825e049a127c12f04a906fe097825682d705ac0df416782ce06fa0b4c169037d06260c481be8307060c0df409b813606fa11fc269037d029605281be811f023c0df423385f606fa07cc0f9037d08c62a481be8457150c0df415182a206fa0abc157037d05760ae81be829f053c0df415582aa06fa0afc15f037d056e0ad81be813302640df408d811a06fa08dc11b037d047608e81be822f045c0df40ef81de06fa07ac0f5037d05660ac81be8117022c0df4225849e06fa04bc097037d054e0a981be841f0fb44c5410385823272030c061020506b60d68a16841b276c18442098be62802102c65508e102b622e80ac83b7117422041bd88ba10f2016c49f005906ce24b802c835f126401641a98a7e00b20d0c4870059064e215802c831b10bc01641898a8e00b20c1c5410059026e04d802c82ff11f4016417b88f600b20b7c4790059052634c802c814b029401641298d2a00b2091c4830059043624a802c8217123401640e7892600b2071c49100590376245802c811f023c0164093812600b204fc09f0059035e2dd802c8193114c01640a788a200b2051c41d0c6d028652f800714490276613800715a502265338007144d021e2478bf8810b243c599407586222582039c2a7294901c69f185b30899013e1538e5f059600ce15f802f859a03aa015c007005602145998001000e00ac042802f163a4b8c5a1402f800e02140158b4300e6036c2fb802f000201c44888033079e014c3d3802d112e013c5998007010a00ac5a180db20ba212483588470b66094c304875100ea4afa019c001000e02140158b4300e6036c82e884920d6211c3f68253006605c459988cd23ca42043a8870902f20e8c370835d1cf2567419a83ea80eb477c65680e280e3001c042802b168601cc06d855b0d0601c2039c085000e00ac5998b4300e6244488f800080e700bc0e383d1000202144fd85bd0aa6074c015800716860eac39c8ea516660fb41d8402b810a00bc00380870112071c03a89950e7201cc2de802b013a0f44866819f13f6072c100870d02a612dca69409d800e01d45f08087005e02240e380750e7201cca36802d0002021438981df12d205e4088820f090900ae0038075005e02240398001010e071c39c946d0b7a154c4ca8085037e095404e810b02da371c01594470a22048c2998e7280e7001c03a820918b601cc89f8be080e701cc000809d837e01d4044802f03be42f43dc87ef20d6021417883d10836109c8404073800e01d462d80a1005e08240398be1109e0272039c08700e6165c2f0908a80e701d40428007011200bc17881df07a2316c04386e10a8602743888073113a27b408480d106ba147c3f188a0814300bc00380750e7202240e380870b6a16ac016946d18b501d60038001014200b42d78075014605e44f795fb1855028e03a8089005e071c05180a1005a00040438085000e06840df8255040a07fc6158591244242fc3154075814200b42d785a502f2028c0178089010a001c89a807504a9028e2fb80a1005a16bc309884b10820004044802f07a20f4c029868b0e821c4c14d40a1810e00bc04481c70b7e1ce48f585e110e102260038977037e0224433817f108e04ac85e8a66811325dc0df810b010a001c53d81b30306488c5f087b90f7641ac3f790d92332014c000894103be0bc4139891e810f00cc04383ff04b9021e01980b3000200bc1d591a10762097200cc25b0031021600b802f00660154059406587960f341e88376806700cc0df810f09fa028c019802f00ca05b40b74065805e001c29080010032005c0e7803303be05bc2f185eb24a6095c2df83d1240e0eb423a81791056316a019c007000200cc0328b43022a077c17880738ea200bc1d589772516074c3dc906b0fde42142fd861880cb077c0038995003200040328c5b0b56269caa98a7b06c60a6a032c02f0002100c00c81cf0e72001c2a980730b7640cc4d8920700ca00a417982df014a4f2c2418f0d1d863bd4158805280cb00bc4ab829b130a06e434680c880a306344d14033805e000427e8007002e00cc2d88867108e21248358fdd00a2094c035912f122223345998751257e478c7278cad0d7209ac8d380d7009d01460038001002e1ce459981d310ce212484285b1002e0eac88f89ef25860ec4488817905360fb42a985bd1fb100ce08a8209005e001c00080332a82219c2938581108e) (ReplayFast.packedGroup 6 0x25c1dd8088806b011405480bb1cbe00d405e8307049a025a05ec0351cbe02a472782a705fa4f241de80bd003618c417740bd9b0632bc02e803f0d5e371c099810302ce07e405780e2808b02a472782a706aa06b43ce8a1501821bdc0228231020902a60548e4e8177397c1c68e4f054e16a4054ce3b056239d204ec02b0d8102269e68dc7279e393c0548d0d026e0aec15a809d1c8e38b40448e4281534f4473a82b71cbe4f449e780bb01520cdc73c40a99c5a331425d80a90ded02ee17e809d1afa04cc3798166813b0c7c73c409790de001a044c6730caa52c415183dd0d36046a043c23f010b26240b2407f83ee1bdc0eb827880f308440d490d280eb1dd405e86ca80cb084485f4049844e084409c85190212179c480822e802f1ce42074007802e06dc00382390176021c0ef81d300020a144aa84290e260214194874300aa0972003c1b70176021c00383cf002e077c2d980010bea552c42588531082436440180490e1201940368e3302f2572c17c4065802e06dc0e98955010a001c05d80870052115a024d2370e82416c340806d005209ea003c053002e001c0ef87a703be17d40004007836e02ec04381df002e074c00381f7047e06a404e81bf04ba043c4da8a1d19420212003c001002e077c2d9954b10a6200c032825d009204240db80bb010e01d40e989552b96021403c86d1143a0274365800709ea20bc3748278800f077c21081932442001a03cc739080607a40e795d5248206fc0b68153029e26144c482fd0d1a1b2c37780a7055a095a032c1b70176021c00b81d300aa255404240498092097410886e10a3d01260db80bb010e005c0ef85b303a6019403c8253009200a40b280f901a202742f9947d0a4e212440d92151faa1ba42108256809306dc05d8087039e01d4201804880f3005c0e981df00ca06dc0b480a52a92014a032c1bf021e14bc6e540498136023c342401980ba02b200bc1df011200ac5678049002e09440424017809200ac567800100f2001c7d8884b102e21042fa80bb010e005c0148019050e14dc388913700a6015412e810f01a61b44920845702d900660008079000e00ac56780bb010e005c03284450b2e01fc00c825c80cb100c0008739038e4d5c2d192410ab2155c0618065274a5724a85407f809214bc0158acf06a217d40878b6501a202ec043840300f2001c7d88847103e1ce400b80291dee142c2e886d11f9a4854920823903d21d5403f915d13c20c3a03cc02b159e02ec04380170092154c2de80e1281605b42228079010a0064920825d0da214bc6d6810f255d005e024806d012e044400b8acf0306001c2a985bd0032000412e90c50a5e214c3cc95c283073ec442987990092044400b8acf00da060c12e852f2b85060e0888055012d04460368049010a044404e92730a6a214c3cc819a82230214024824f0b6204440bc80570b4a2b3a088c0970e720214024824f00da04440038fb110a61e640c19073050e14dc0cdc02b251e2b3a0c1cfb110a6200c11c8e872a6e2b3a088c1c70aa616f40888605087205fc2b74097812e021a0bfc7810b4602b40bf4145880606e4a6241398422060c28f400795ae001c6154097817606da024c02b159e02ec043804907a2025c014813904f604e40158097159e02ec043804901c22b5c1e881c700a60d341248203298e0a1a09cc13902f200ac04b8acf0176021c02480e115ae0f440e3802903be0514029834d0492080c14384ad013a03e4118816a828b012409c819b032a00ac56780bb010e025c01480750a1209cc14b8229048504e60158097159e02ec043804901c22b5c1e8802903be01fc0fd8287044a3ec4042884910a63f7440192fb00a609cc0a68243043603e404e404980562b3c05d8087047201241e98053069a04e456b87170e4a3cda09cc02b159e02ec043804907a6025c0148075028a015c042816d2132100c09c844b00a1051601581bb159d012611c802b159e02ec0438097028a014c1348ad70b7a1ce4024426980562b3c1a680bb010e071c0ef8097049207ec1018179050e1a2c4db424980562b3c0ef82251f620214a8f8852828b08e40158acf0176021c04b81df028a092456b826b013a09fc112808507f226d412e822b1f620594423810904d109fe0e3820328d20a1a135c23100562b3c0ef809702ca05ac08482251f62021442383f904d304ac11685d51f9a0002124c09700562b3c05d80870b7a49ec0ddc225010a08e41fc944b0001051604b8029037609d411c8e7f012e00a407c809d01de09dc13a802b159e02ec0438075028a0b6414b824915ae408c12b84231ea9095e11f8278849316f41ce950a828b077c04b802901f202742f987b501de00ac56780bb010e071c03a8681058605242988e9928d2211c4258ad7267e207c2de872b0b0e228ca85927b296a051412e839d029e176c22441bb812e00a411c802b159e02ec04381df00ea0b4c0a682970d02090c07c80f501de0274012836f0e1205240dd8e988487025c0148989062e1bc40b240e18b7a0382114c0ef0049067607c816a812f067404e80970a46087c029823300da077c2d78e991096210440b9190833b08c404bc1b7000e09240ce8239043e014c119808b012e01b40ef80bb010e071c1148e5f03de1a2c121825d0a564754808881915ae2224892870917e1)))) (q (q (ReplayFast.packedGroup 6 0x3c2006c273008a017c054802124221984026846f01ae09cc1c1825f02720384a528053049e238410e81e50bba177c11f800d055a039c2ce80c902f600943f480ef0389017e01092110152067c330804d08de035c139838304be070c03b83990e3a159402f81ff040200741128e8f273605fc10b81450dee406435e407780424844054827300a6070c330804d08de035c1c185710bbe046c03b810b2656414c0708186823702a40e180212422067c330804d08de035c139838304be07f40ff94f3023605fc0498997093a008c17e86c50d7901de1c1827300424844330804d08de035c05481c300a601dc9cd816f01c2168c0c3d4a50ed6097203bc0a9044a008490885710bba070c0cf8661009a11bc06b8273070601dc0c3859d0e0600b40f983a2830f01341c1817b02fe080203bc25f030e168c053902f00ed061e12f86bd0ed21b1437b40a984e6014c12180a8828b3f9433a8636815300849088661009a11bc06b82730706014c0548007047e04cc0a283b7013206dc061805302660fec0c3828f294a1db476c8edd1d8e149c1958333023a378a0a2c1cf031504ce1298004815309cc02980050042484410e85dd04e60f7412f814504a5008601088cf04e6011202fce19072a1b52010c25f0042017c049810b0466068413980a9061a21dc330804d02e60e0c0e0817f0ed21bda054c02100be08cc0d081330cc201340b982730706097c12384f7096212cc00e81c10d7a05fa02fc1330cc201340ed85710e1209cc0b9823b033e008403680070706108402980010d16017c07c8203045e02a42598247046213da117c68b0b6a01b4380844508e620644448740840716d4395926d0e7e08944408889111604ac40c90b708e643142c480c3210627e202fc0530cc2013434585b502e60e0c056878100b2017c395873f1112222c40c90b722ee516c1ab80b2804304cc330804d02e609cc1c1825f048e08bc01081db047608e41758877004a032c17e4021845e09cc02682470cc205cc1c1825f03ee00843748229005a0bf42cf80c901f21d1410180e9049d00860fb822f04e6013412381330cc20e0c12f807f04e209ac3a783070f7e0084829426b87061d141b085ec845f0134330817304be08bc13581db0eca01fc138868c84d709cc0cf823b03f608040e1824e84d33c940124229860e4eb4098417ba9c21be2099c27309ba13ac274860502660bf431493910dee4eb43ee41338cc201340ed805302e60e0c11982fd026604c49d68229044a01fc0bd940b080a097621f82519dbe3cac1578d52838b0bf4063813081531984026817301521984026817304be00940e28203003a076c11d90cc840707f4a5882028493014c121c1bf000908eea7094b1219508e6026866102e607142b8819f07320802117c0f9046201d20b1d48d05dd046613c8163023108a69d288392b021bda10dcd5308d63dc2103c0031ae63814102c69f013900ae01582b883f300ac9ea407d805601f2018c02b006107a601582e083cf00ac2e241e38056229a0efc02b040d075e015846483a700ac4d041c7805623a20ddc02b15c106e60158afc836f00ac56141b380562b8a0d6c02b145106760158a8a819b033435482fc81c740dc071419b84ee0c5a0c9c6270c3610740c9902f0ded064e312869103263af44d14193832613d20cac24f1ce50496296812481d70a9c0754193a0360c5a0c4c1bf1ce5060e86a878e830306fc9814173850e16f40ed416186260e920a1c2bf01d504fe0df8e5e813f0f5409f401d813e00720a0c59f03c600b209fc20b04f504f607a8304803b024c012400f803a003c9d981d4826708cc0994139849e08ca09ac65b130104ce0c4819c824b14dc05940e7814e00b205ec005017a039c37a80ea81cf02f437980e68223137c23740e782c2018c002805302220b0c68680bd05fa2854063827704ea049c29e81a908de039c45941238de60c5a088c3170de602f2073c13d1b0502f673980e7017a050c0b5410f8b2a167c0d9410d865e05cc9624105814a05aa061c02b15c9022623780f5011102ee08e8168813300ac56f408982d6029404c846e808b00140294021907a1a34a2b86bc800b022400280450dd20f1a002c089008a0a9c00280bb0042030c37a80e799e234240b581411a1d030e00282a7008a022405d8021018638dc6bd813d0dea05aa061c2af000a0a9c02280890176008437a80bd827e05aa05dc82301760aac1578e2e817702247158e3680b703049d94005800a02247104005800a02ec655805a81770a9c02280210caa043434d86250dea519c1c4405b854e0114010803f2a5e001432a80bd00b602a435786f50711016e02282a7015e016c05d40bd800a0114153802111de3aa408580e71c9a39a47318d811cca19140158386815306540e081fe800b0114a9788ef007e0a9c0108655040a02a400280c3017a048c073838900b21abc06389970476003411985e9024a038e9d68518817b00fc05e81e700b602ba061c8ef03f208ea05ec655017719bc34d4005994e001463d40a9808a1bd4022952f07a200fc153802104c60e2402c80c7015e043409180168113011404480bb0dea02a205dc367008902a609a8168812f1bbc0c04089854e4f1c022ce4f063600d672f82a7017602a401a84bb0cb601140d6893d0e420582022c2a70612) (q (ReplayFast.packedGroup 6 0x543cf80bd018206041978077208102f6165813e816f1bd403a81bf03ee013408040a1806a139c04d883d03ee14f407d80f3009a01d413980bd01b21bd437680a1004a049c0df880703ae02da050c2d7037e22cc03180b70656028206cc035013601d405e81bf01f607dc097805d00b21bb498b40c18dea0b5205ec3d5013609cc3a9809b006a03cc07d84e7107a09cc0c783d509ca01344f88091004a058c1e1404d8136011a01bd3ed000900d603a81f7013600dc366819b00a601ec29e8035069e0bf40268d3e806b026c01b86cd062e00d404d803704ee014c140865500ea07dc0df857f003202b60f98348806b00dc04d827700a6195401a40378a7a02b401b809b00ea4ee40eb86cb0dda0c5c00280bd1b86373c02982c11b8102b629e80370136011c03a81f70d9627dc18b82fd017a013401f94f3048a073409740978692014a01bc075049e06fc04d8047006e14f404b81f70d961bd437689f705fa1d3410790370ed613e42ec8605015a1c042bf40ad849e485417e81d5037e070c2c88259015a56a42bf40ad800206fc12781c30c4a189c06c8cbb05de002c00d8379015a0a4414d8713034d02b602980ad00f60fa204bc5eb0ece1d3201bc0370136011c0fb86cb0dea1bb43ad82fd298a039c21f8096813700a4060803f04be01d41a5806d0a46026c12781bf038603dc08180d101fa195c009868507da14f46f8814b03d21e5c3ff840c82071bcc17e40f7818223bc07b84e3026a1aac32d86e70516041a07bc075018206fc48c853d009a093c0e181f50aba040c37682e681cf01d429e804c8183063c48c81228137026c3798a14813701d407e80c109ce06c204bc21b1ee901d6118809703aa01d4051802709ea1b1c361809b0dca272a04dc0970146009c27a86c701ce026c07b88590dde2674390829881f301640a9811726020092073c09b012e028c01384f528aa039c0148135043e094c149893b02cd026e04b809b01471b2c05140f782ca08f40b540e98266094c08280528137025c01384f50726025c01394550136095c05288da812f03e404b81590051025e07480f901ee05a4477809681ef03e432b802881d303e4013802902b203dc02980e9068e020a07bc2e9014903ae1438233035d028e05184f481d3056402240e7a6d2051c23393768137026c0c68278819f1af433840c78cb2194c37b4047808e1bcc06740a19b9e345409b8e58808f08fc006804b008e01fe0ae8122808f003402380e6809700340f8800d0096011e0238122809703a4063804b001a01fc067846f0cba0e9c4f181bd0aa6486c03f82630a461084115831701a234f40ad81ab077240d438a80a10b7a49c486a8313004902860e980eb2752212440d80f725720bb405040f78b9a05c42f98fd481d7030c0ce82ed035903a600680e9008e2672074c07f0155031e00580e88097031c02580e980fe003407380ef062d039e03f80cf801a07c402d40c7809601fc00680c709c211bc9e180aa818f012c03f80a3801a0c5a03fc6590221016e18b80ab008e016a026c0c700230164093400d809a003414d801120361984051901501d63d2403f9249000e078c1af80cf036d039607380c281470a9c019800105361c4c7af407780020a6c376816d2482001c12992e303a5013600680110cc203940268077273501fe1298e5e80ef04fc118404d8cc200340728011027e198400680e520360b04167804d04be0294046846f03b6181407c86cb235a1bdc27b84b3004a3b5478f83231bf2054c096876d2601008e12780e90bd9004600680770022134c26e84e109be1984026901b0706097c11881f705fa076c2da800105361c4c0b685ed0196008c1ce8025000e044c36a8751049e26340e94023812202f412782350afd004603b800d00020a6c330804d02e6406c1c1825f0022008c389807f03b618148928199012203dc37b87690146413418980f9023e0aca07bc00d203601dc330804d00fe076c12f8023002244940cc80910c0a064c0b983831c820f9434686e901460c1c07c84d90e8a16b412782e301ed028e05181310e66413203fc00d20360524006901b041601dc01181930022198402681730706097c01680c900fe1a34817908f02161d1411482fc80471b2c03b401180ee1b2c006866120aa1c945d086fb208e003403b819300221984026817320360e0c011904d0262118c07c402384be008c07c80f310ee060c36a824e8047097c3a781c504d1004603b800d203601341c1825f043e008c38089150022093a051c193014613da085c74f02ea21da051c4b1014503ae16682bf01d501de03b800d20361984026846f0416000414d8173054e1c4c0a4810b02863d7c7f382008217070c0a0824f047d01de006901b0cc20134237820b00020a6c153803300ed039e43281b680ef1c4c0fd8fe71cd9008e0068661009a406c210806d043e082c2378001004601dc07385f5205202a429e81ba81cf030c054c3511c9d01de10f820b03a614dc73940238cc20134006901b041611bc0ed809101ca05cc12f81c306d607fc0cb887700461b2c17e405f86b23c7a010c0c3036e16c465990c4801b02a401092110cc20134237827300be0034340810b01c2014c0008077018606dc0ce85b10bad01de03b89f9141232948c2917080ef16c4862884b10a6210440191bd25f6) (ReplayFast.packedGroup 6 0x17b411b8f651ec60ea47b04017829219cc43d82a50586098442894c5002e094c0f6813a80370984005822b0036053c07a86ef0dd214746cc84b5002a268c16193c4803b1b8c2c7401b8ce6006c80f93cb02c9006e16182c90109002e015802302b20c5c372800a8027026429381ba80170044015802302b20c5c4ce949500161b2400e8627002611bc0528053279603fa009c02302be00740158159133a40dc0a9851d062e525436486c5002600e4017803300360e2c1c7908e80370044015802302b20c5c36286c902be267481b81530a3a00740098039005e00cc2ab8627292a02d4005837f074e006c1bd80cb0c0e15cc018802701ad006e01c8317133a525400d81d52aca033a019c62702b20c5c4ce94950036057c37f8035007a00ca01ac0110dfa155c38e8607019500ce008800105360f7c971837d014a03142db401d8056008c0ac8317133a525400d81d5003a1fa41bb829b007a2e4c70f4013862e2674a4a80130d921b140ea86270aae0a949e5821f058a033c00d800b0ece40d409d80cb074215a40d24023806600ac011862d0c4e187c4d18085029e03d4372801113460c2c0d5814d02ee00d447d846f01920a941dd80ce806b095c0418095023100ce03f802b8066003416e800d04be057c0ac8153007e00d4119808f014a043c02f80370dee07243628309292e1fa43aa86bd02f607440158d7080bf00d4052803f04be186c313801d051100de3b6868501d100d60af8035001a20a414c4035807e054c12f801d04e6189c31680531db60d240f980af00260bbc3314033801a057c11f815d02ae1bcc3768283040e0cac0d140238046011c0ae823f04ca0c5a011c17705ba003401986c50fd2008ca33830b02c900ce2c786f680470b7400681ab133a19f447d401d803a05640a982fd0fd21b743d6401d930a40bc008801d02a605640af89850dee1fa4a4a820d001602d4011803186f600c4019864103f236841958d7280673a84008832b064a0ca46ed8dd71ad6374c126903503ce0e7c1d08fe71bb100c64c2837b006200d47538ddf06460c9c0194035856e19040fc8da88063004402980a508de3aec32080311b76119c6de4033856e3abc74b824d1d7d008e1bd8027014a029c029802300663d1419183271dda3e841268f6e80470dec6ee8c8f1bea008c15480dd1bce37fc1fe807280670cac7984027802211bc0118f3106563e42011cddd1c2635dc32581f8803b00740198011004e008c4c2813d0dee11bc0ae8157062e09cc02980110dee00dc0588fa31f4a36fc1a68034806f00dc78c8da5040a3cea01bc01106560d347098d771c2e00d62648098804f009c029827300661bdc0ae831680673fd418586f302c9009e3458023847e095c37b800d0616021a00ecfc5275a03bc376816480334b8c38980c329fa27e2008c011004e00640514011804600d401386cb107a00cc07980fb00ea017c00881250eda018c105801d00a63efc01b4063837e1c540eb8dc680bf1b840194023804e008c00686cb0b1e00ca011c0350046006403a808304f214dc1a880c2806b00cc3b6801900ea06540c480330db21b8401386cb004600644d1800d04460b74417874c8067006401186f7004e1b2a017c03903e606aa013c0230032009c01782790066082c143809300a6096c01a81f305420d2201ac02f0032009c01182790066082c0224033806601d40df8e4e80670d2c03a402f80ea0d2c00c8027052a008e0118033005d008e01a802303e600cc0224023806a1ba4011805f07a2100c0b694c480bf00cc9f4802300a6006403a843f08c6011411e8250809b06b402b80da806701d402681bf0292008c0198006809b00d4000868100ea0f541e9829b0e261d04445888d216e200c0a4946101863844504403580ea00d4029834f00ea00d4029805f009a0064791404d818601d4297853700ca06ea01ac023000e1a0403a81490b6a00d429b812501860cfc02a8a08806b00647ab40338b6a1a0400c80751ce61ba429b95d503b2030a011c01900ea0654127800500a6052429b81d2803301d4011805303ee01ec1a786f500321a2c6a3401980ea00d404d80fb0046014c0fb86f50066006405680448067008c017c24900e9008e01a809b09ce03cc03a853d107a028405b8091004602f4076803303061c94093829b07a60a9c00a806306e200bc70f4033806a026c07d84e7107a03cc03a80a1004602dc29e8091017a0f4c272804d00664354af3839d2a5203b4383943b182a1bec31f403380ea00d404d80f30a7a02840488023053600cc00040bd853600040fd8a130067339c3928713024e0aca011c091016e028401a84e7013620f429e84d509ca03ec079804d00ea093c3e98033031e030416d82d31cfe02f40f6802308fe3054af340c185360f4c0f596050e4a387ca1083710dda08541b9816d0e6603543b9403381220a9c019809b006a03ec273883d01e601d404880b701421354272804d1cfe093c3e980bd03da008caf3839d0df60582011cce7004502f610085930dda05b492d4091816e00d404d80a109ce20f426a84e501f603cc03a8091004a156405e802382da008a05ec0b7006a026c07984e701f60284272804d107a0244012829b017a0b2c72f40bd821a397c0f796050e4902de01a809b01420a6c0fb80fb00ea06fc05b812f00ba))) (q (ReplayFast.packedGroup 6 0x1c143800f28c606a410886e103ba01e400580e30bc2529439740158022004c00481b7000a030c2d88099000601f49a6884b1082419414d88491fba089c15e8667106a01ac0d983d513d5004e0088009036e001406185b10132000c03e934d10962104832829b10924214423881f037e004c15e881307aa06ec0ee800728c609cc02040138022001400181bf038600240db81c7018616c404c807d269a212c42090650536212440d8287001e06a410886e103ba01e4917823d0242178425185e713964ca4ad58129001600b449a81f31db1003e0088009036e001406185b10132000c03e934d10962104832829b0e62212440d8847103e1f940f481bb19fa037c2c4800b126a10fc1da400b8292027a004c0110132000c03e8005018616c49a68847103e100c0e7873900aa07a40dd92e5162633f436884452baa020414381be800b001c001824f000a101421f8e6e800b0044001800f049e00140298009000200640e9829b0b6209cc1e7801300a20044001824f000a014c004800b0026268c05582e5276600ec021813b05a5004e35c91e28017262418b86f30711002600889b90035000e00880090006004c03680150002074c02b85f50b9a005c099804d0016014c03886f302b603c418b8a1504e601da00bc5b100da08cc10f8e990a62014c425868b102e43b499f4015802206140098003002a1d9c3b6801703aa0074136815500b2045c120803f0392033401285590bda181c00f82331e4a0e742de846f09f5007e009801d00060054201876d002e09b4084826f017100760018013002a100c3b6801703aa059c11f86f50de60f0418b801d06d6013c057401d8116023402e826f012d005e008934700760114403808d0f5a098c33640158022004c0018015268e00ec38a817d04c60cb200ac0130006075400a803f01f21c5200ac003062e2674355801f05dd004e0018013002a052402240158052004c0018257001a00240028d0d1cea38c432089250f961fdc9da826707e2001a009c029000600140298013002a000c73840138022000c025800d0112004c364858e802b000c00a8e73002e007437a86ed1d15007623586ed1a29005e00180151ce61084014801708d64c643798d130d3e02746788151065633e200bc6d10006005473984210052005c37a88b30de63a0c34f809d1b0e0544a6b40178dea344200ac00308d23432009c011018e0222005c0051ce6014c29880a48013004404c800b0376030c00480031ce608fc00e87911149002e008822b0016030c04c8003000a39cc0298531043e052410882208017004404c80c30be6005c0db8003035a004c0ce8551108e212c09590d920a201b400a822b02d2042400540158026030c0d6819d00060024176823f1ce5004e00880c3035a16cc00b81b70132004c291822b047e4d340dd8847094a007422387e5103e141421f89f28027004406181ad0b66004c06880990006005401081850375008674c884b102e212440d8847103e14c42f984a5003a49a426781090da21ae40b488b50ded005606180030042004c0e38003023a005412a88070076023c508401380260a6c00b80e50001004e001801b002609cc02980030009004e00b8003024605ac0b38023023a030c009823301d1008e0018123018600860048e72803b129c589401b8022285450b820d0321005e0088017039e000c0e380992baa100c02a80c30da21bb437286e9147e082412580090376018402882fd021220bc00680d304ad005e0038011119a067404c80c30be616c43098847109204ac00d822b002d006e00880990be618340018e73001214c400086e100f21d4402484a329e90056001822b0175004e0088109013206dc74c88470256207c58981bb023a0674005c4012ad9002600880128007001c001802902b200241c983168013000c014815902be054c477800905fa1b943d6400990b223ac37b400380161bd437486ef0012000400d822500060c5c0138159002a004400e809907020fc4142401d83c214c40a48340802b00442db80b303c2140c29280228007004437a86e90dde0034001801d0b6e07842618014803b007400085b125c6555414d8369087d0076061868100024b8c01083690535006e008800100161bbc41e86f50dd2002434082530036009c006801d0132030c0ce90c500de211c424827304fa04ac25f928b0366008408485bd11521ce40e58d98803b003400086ef0dea1ba4001801d00221bbc00186f50dd2078400a84c30fb216da013c9a3062e12d40a7851c803b00444fc85cd03c2130c29880150466052400683408037004400b801b13f217340b8852703c1006e0088213003a16dc05f89391322006a011c14900a5007610983f3003a02cc49c834d00a6052429881e0803b04547fe9417003705241a68052802f004404c80c3033a23340dd83ff022a15dc11640159f063b841928f2c8013004400580150dea1ba43778673054201a4004829f2796005c20182530002006414d898501c2408c34d80ea802f19cc13094c500a21954346401580161bbc008800b0586007416382c902920d1400d83170156268c07a80ef0c5a1acc2378017002a01a414b806706f206d41cf8517134618b41bc839f036a10fc005831701561acc34e903701de008c11281ed04323a7481b8fd080470574129883b1a9a) (q (ReplayFast.packedGroup 2 0x16a005c0110002001400192e30e2616dc1048f848013000c0df80a9000b004400481b70e620264001807d018616c49a68849103617cc0008013002a00140d68e73259226a40d4870903be05e40dd80d701be011c2b940058022005400481b7000a030c2d88099000601f49a6884b1082419414d8849210a) (ReplayFast.packedGroup 1 0x1c0008005000600242d888f280130044005829b000a00043a88009000616dc104835107e23dac20688b90e121c443fd81b9210a57bc3af800d0d72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36258 : (runProg 6 (evenMask 217) (s36258,get4 s36258 0) p36258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h60 h64 h78 h87 h88 h93 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s36258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z615,(R Z4844 u112 112),Z615,Z615⟩,⟨(R u23 Z1589 23),(R (R Z5658 u93 93) u112 112),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2338 45),(R Z7135 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z163,Z3858,Z163,Z163⟩,⟨Z928,(R Z5045 u126 126),Z928,Z928⟩,⟨Z1870,Z6102,Z1870,Z1870⟩,⟨Z2628,(R Z7377 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z296,(R (R Z4172 u78 78) u112 112),Z296,Z296⟩,⟨Z1108,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1108,Z1108⟩,⟨Z2008,Z6742,Z2008,Z2008⟩,⟨(R u113 Z2930 113),(R Z7592 u28 28),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z470,(R Z4557 u96 96),Z470,Z470⟩,⟨Z1317,(R Z5375 u96 96),Z1317,Z1317⟩,⟨(R u43 Z2218 43),(R (R Z6922 u16 16) u28 28),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3328,(R (R Z7778 u30 30) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4904 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1731,(R Z5696 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z184,(R Z3930 u93 93),Z184,Z184⟩,⟨(R Z985 u87 87),(R (R Z5078 u78 78) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1889,Z6222,Z1889,Z1889⟩,⟨(R u49 Z2687 49),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z344,Z4291,Z344,Z344⟩,⟨(R u23 Z1153 23),Z5240,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2048 u111 111),Z6788,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7644 u28 28) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z505,(R Z4604 u112 112),Z505,Z505⟩,⟨(R Z1355 u94 94),(R Z5444 u96 96),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2240 107),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3420,Z7809,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z764,(R Z4932 u112 112),Z764,Z764⟩,⟨Z1781,(R (R (R Z5745 u93 93) u112 112) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4082 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1018,(R (R Z5127 u78 78) u93 93),Z1018,Z1018⟩,⟨Z1953,(R (R Z6366 u30 30) u94 94),Z1953,Z1953⟩,⟨(R Z2757 u56 56),(R Z7489 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z369,(R Z4428 u93 93),Z369,Z369⟩,⟨(R u23 Z1169 23),(R Z5271 u96 96),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2082,(R Z6821 u88 88),Z2082,Z2082⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7673 u88 88),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4751 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1397,(R Z5494 u112 112),Z1397,Z1397⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7054 u16 16),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4996,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,(R Z5802 u112 112),Z1840,Z1840⟩,⟨(R u113 Z2558 113),(R (R Z7354 u16 16) u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z265,(R Z4144 u78 78),Z265,Z265⟩,⟨(R u23 Z1056 23),(R (R Z5150 u78 78) u96 96),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1982,(R (R Z6578 u30 30) u94 94),Z1982,Z1982⟩,⟨(R u127 (R u120 Z2821 120) 127),(R (R Z7532 u30 30) u94 94),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4514 u93 93) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1266,Z5344,Z1266,Z1266⟩,⟨Z2177,Z6856,Z2177,Z2177⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7741 u28 28),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z592,(R Z4782 u126 126),Z592,Z592⟩,⟨Z1477,(R (R Z5612 u96 96) u112 112),Z1477,Z1477⟩,⟨(R u109 Z2322 109),(R Z7083 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 Z622 45),(R Z4853 u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5665 u96 96),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7140 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z167,Z3862,Z167,Z167⟩,⟨Z933,(R (R Z5062 u78 78) u93 93),Z933,Z933⟩,⟨Z1877,(R Z6130 u28 28),Z1877,Z1877⟩,⟨(R u60 Z2643 60),(R Z7388 u16 16),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z300,(R Z4214 u96 96),Z300,Z300⟩,⟨Z1128,(R Z5203 u112 112),Z1128,Z1128⟩,⟨Z2020,(R (R Z6767 u16 16) u88 88),Z2020,Z2020⟩,⟨Z2946,(R (R Z7598 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z476,(R Z4562 u96 96),Z476,Z476⟩,⟨(R (R Z1330 u28 28) u30 30),Z5391,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2223 43),(R Z6929 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3357,(R (R Z7783 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z746 u16 16),(R (R Z4911 u78 78) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,(R (R Z5710 u93 93) u96 96),Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z188,Z4004,Z188,Z188⟩,⟨Z990,(R Z5082 u78 78),Z990,Z990⟩,⟨(R u45 Z1899 45),(R (R Z6253 u16 16) u28 28),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4318,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1157 23),(R Z5247 u93 93),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2053,(R (R Z6797 u30 30) u94 94),Z2053,Z2053⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7650 u28 28) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z509,(R Z4668 u126 126),Z509,Z509⟩,⟨(R Z1359 u94 94),(R Z5457 u93 93),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2244 43),(R Z6979 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z774 u111 111),(R Z4947 u112 112),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u43 Z1802 43),(R (R Z5756 u96 96) u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2531 49),(R Z7328 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1025,(R Z5132 u78 78),Z1025,Z1025⟩,⟨Z1962,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1962,Z1962⟩,⟨(R u120 Z2773 120),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4432 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1203 23),(R Z5283 u126 126),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u120 Z2091 120),(R Z6826 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R (R Z7688 u28 28) u30 30) u94 94),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4757 u78 78) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1410,(R Z5588 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R Z7061 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z894,(R Z5004 u93 93),Z894,Z894⟩,⟨Z1850,(R Z5838 u112 112),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R (R Z7358 u16 16) u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,(R (R Z4150 u78 78) u96 96),Z270,Z270⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5157 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1986,(R (R Z6594 u30 30) u94 94),Z1986,Z1986⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R Z7536 u30 30) u94 94),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4528 u93 93),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1283,(R Z5353 u96 96),Z1283,Z1283⟩,⟨Z2200,(R Z6885 u16 16),Z2200,Z2200⟩,⟨(R u128 (R u127 Z3242 127) 128),(R Z7751 u28 28),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨Z602,(R Z4797 u126 126),Z602,Z602⟩,⟨(R Z1490 u30 30),Z5626,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2326 109),Z7091,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 Z633 45),(R Z4860 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5674,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z7152,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨(R u23 Z953 23),(R Z5066 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1881,Z6158,Z1881,Z1881⟩,⟨(R u120 Z2661 120),(R Z7401 u28 28),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u23 Z314 23),(R Z4235 u112 112),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5211 u93 93),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2029,(R Z6774 u16 16),Z2029,Z2029⟩,⟨(R u60 Z2958 60),(R (R Z7602 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z483,(R Z4567 u96 96),Z483,Z483⟩,⟨Z1337,(R Z5432 u93 93),Z1337,Z1337⟩,⟨(R u107 Z2228 107),Z6942,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3378,(R (R Z7788 u30 30) u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z750,(R (R Z4916 u78 78) u112 112),Z750,Z750⟩,⟨Z1771,(R (R Z5720 u93 93) u112 112),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z192,(R Z4029 u112 112),Z192,Z192⟩,⟨Z996,(R (R Z5091 u78 78) u93 93),Z996,Z996⟩,⟨(R u109 Z1924 109),(R (R (R Z6259 u16 16) u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,(R Z4331 u96 96),Z354,Z354⟩,⟨(R u23 Z1161 23),(R Z5256 u126 126),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2060,(R (R Z6809 u30 30) u94 94),Z2060,Z2060⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4701 u112 112) u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1383 u28 28),(R Z5464 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7002 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3455⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4956 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u107 Z1818 107),(R (R Z5763 u96 96) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,(R Z4122 u78 78),Z247,Z247⟩,⟨Z1035,(R (R Z5139 u78 78) u93 93),Z1035,Z1035⟩,⟨Z1969,(R (R Z6498 u30 30) u94 94),Z1969,Z1969⟩,⟨Z2787,(R Z7508 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z383,(R Z4474 u96 96),Z383,Z383⟩,⟨(R u23 Z1209 23),(R Z5301 u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6843 u28 28),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u45 Z3115 45),(R (R Z7703 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4761 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1442,(R Z5601 u93 93),Z1442,Z1442⟩,⟨(R u45 Z2309 45),(R Z7066 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3536⟩⟩,⟨⟨⟨Z150,Z3817,Z150,Z150⟩,⟨Z908,(R (R Z5010 u93 93) u126 126),Z908,Z908⟩,⟨Z1859,(R Z5982 u88 88),Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z277,(R Z4158 u78 78),Z277,Z277⟩,⟨Z1095,(R Z5165 u78 78),Z1095,Z1095⟩,⟨Z1990,(R Z6715 u16 16),Z1990,Z1990⟩,⟨(R u120 Z2878 120),Z7564,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4532 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1301 u93 93),(R Z5364 u93 93),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2204,(R Z6891 u28 28),Z2204,Z2204⟩,⟨(R u127 Z3255 127),(R (R Z7769 u30 30) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z607,(R Z4811 u126 126),Z607,Z607⟩,⟨(R u23 Z1574 23),(R Z5636 u126 126),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2330 45),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z665 u78 78) u93 93),(R (R Z4866 u96 96) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5687,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),Z7164,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z3876,Z179,Z179⟩,⟨Z971,(R Z5073 u78 78),Z971,Z971⟩,⟨Z1885,(R (R Z6198 u30 30) u94 94),Z1885,Z1885⟩,⟨(R u120 Z2673 120),(R Z7411 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z330,(R Z4272 u93 93),Z330,Z330⟩,⟨(R u23 Z1149 23),(R Z5220 u126 126),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2043 u111 111),Z6779,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2965,Z7614,Z2965,Z2965⟩⟩,⟨⟨Z495,(R (R Z4581 u96 96) u126 126),Z495,Z495⟩,⟨Z1348,Z5437,Z1348,Z1348⟩,⟨(R u107 Z2233 107),(R Z6961 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3399,(R (R Z7794 u30 30) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z755,(R Z4926 u93 93),Z755,Z755⟩,⟨Z1775,(R (R Z5733 u93 93) u112 112),Z1775,Z1775⟩,⟨Z2522,(R (R Z7310 u16 16) u28 28),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z4060,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1005,(R (R Z5116 u78 78) u93 93),Z1005,Z1005⟩,⟨(R u109 Z1936 109),Z6318,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2734,(R (R Z7457 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z360,(R Z4352 u112 112),Z360,Z360⟩,⟨(R u23 Z1165 23),(R (R Z5266 u93 93) u126 126),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z2072 u56 56),Z6813,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7667 u88 88),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u43 Z525 43),Z4736,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1388,(R (R Z5468 u96 96) u112 112),Z1388,Z1388⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7006 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4981 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),(R (R Z5772 u96 96) u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z258,(R Z4132 u78 78),Z258,Z258⟩,⟨(R Z1040 u88 88),(R (R (R Z5143 u78 78) u93 93) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1976,(R (R Z6570 u30 30) u94 94),Z1976,Z1976⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7525 u28 28),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z390,(R Z4493 u112 112),Z390,Z390⟩,⟨Z1218,(R Z5322 u112 112),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6851 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7736 u28 28) u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4771,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5608 u96 96),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2314 109),Z7075,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3553⟩⟩,⟨⟨⟨Z159,Z3842,Z159,Z159⟩,⟨Z923,(R Z5015 u96 96),Z923,Z923⟩,⟨Z1864,Z6018,Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,(R Z4166 u78 78),Z289,Z289⟩,⟨Z1101,(R (R Z5173 u78 78) u112 112),Z1101,Z1101⟩,⟨Z1994,(R Z6732 u16 16),Z1994,Z1994⟩,⟨(R u49 Z2902 49),(R Z7574 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,(R (R Z4536 u93 93) u112 112),Z459,Z459⟩,⟨(R Z1306 u93 93),(R (R Z5368 u93 93) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2213 43),Z6898,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3322,(R (R Z7773 u30 30) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z611,(R Z4836 u126 126),Z611,Z611⟩,⟨(R u23 Z1580 23),(R (R Z5653 u93 93) u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2334 45),(R (R (R Z7128 u28 28) u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z616,(R Z4847 u126 126),Z616,Z616⟩,⟨(R u127 Z1617 127),(R (R Z5661 u93 93) u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 Z2339 45),(R (R Z7137 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z164,Z3859,Z164,Z164⟩,⟨Z930,(R (R Z5049 u112 112) u126 126),Z930,Z930⟩,⟨Z1873,(R Z6106 u16 16),Z1873,Z1873⟩,⟨(R u60 Z2636 60),(R Z7379 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4182 u78 78) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1111,Z5195,Z1111,Z1111⟩,⟨Z2015,Z6745,Z2015,Z2015⟩,⟨(R u113 Z2934 113),(R Z7593 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z471,(R Z4558 u96 96),Z471,Z471⟩,⟨Z1327,(R Z5376 u96 96),Z1327,Z1327⟩,⟨(R u43 Z2219 43),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3351,(R (R Z7779 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z696 u30 30),(R Z4905 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1742,(R (R Z5700 u112 112) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R (R (R Z7248 u28 28) u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,(R Z3934 u96 96),Z185,Z185⟩,⟨Z986,(R Z5079 u78 78),Z986,Z986⟩,⟨Z1890,(R Z6238 u16 16),Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R Z7429 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4295 u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1154 23),Z5241,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2049,Z6793,Z2049,Z2049⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7646 u28 28) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4632 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1356 u94 94),(R Z5449 u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6976 u88 88),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3432,Z7824,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z767,(R Z4935 u126 126),Z767,Z767⟩,⟨Z1782,(R Z5753 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R (R Z7322 u16 16) u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4084 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1019,(R (R Z5128 u78 78) u96 96),Z1019,Z1019⟩,⟨Z1955,Z6390,Z1955,Z1955⟩,⟨(R u120 Z2763 120),(R (R Z7492 u30 30) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z372,(R Z4429 u96 96),Z372,Z372⟩,⟨(R u23 Z1170 23),(R (R Z5272 u96 96) u112 112),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u120 Z2085 120),(R Z6822 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7678 u88 88),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4752 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1407,(R Z5497 u126 126),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R (R Z7056 u16 16) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4997 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1843,(R (R Z5809 u112 112) u126 126),Z1843,Z1843⟩,⟨Z2575,(R (R Z7355 u16 16) u28 28),Z2575,Z2575⟩⟩,⟨⟨Z267,(R (R Z4146 u78 78) u93 93),Z267,Z267⟩,⟨(R u23 Z1057 23),(R (R Z5151 u78 78) u96 96),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1983,(R (R Z6582 u30 30) u94 94),Z1983,Z1983⟩,⟨(R u120 Z2867 120),(R (R Z7533 u30 30) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z401,(R (R Z4516 u93 93) u96 96),Z401,Z401⟩,⟨Z1267,(R Z5347 u112 112),Z1267,Z1267⟩,⟨Z2178,Z6857,Z2178,Z2178⟩,⟨(R u128 (R u127 Z3238 127) 128),(R Z7742 u28 28),(R u128 (R u127 Z3238 127) 128),(R u128 (R u127 Z3238 127) 128)⟩⟩,⟨⟨Z596,(R Z4788 u93 93),Z596,Z596⟩,⟨(R Z1487 u30 30),(R (R Z5615 u96 96) u126 126),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2323 109),(R Z7085 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 Z627 45),(R (R Z4854 u93 93) u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5666 u96 96),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7141 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z172,Z3863,Z172,Z172⟩,⟨Z934,(R (R Z5063 u78 78) u96 96),Z934,Z934⟩,⟨Z1878,(R (R Z6133 u30 30) u94 94),Z1878,Z1878⟩,⟨(R u60 Z2648 60),(R Z7389 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4216 u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1131,(R Z5206 u126 126),Z1131,Z1131⟩,⟨Z2021,(R (R Z6769 u16 16) u28 28),Z2021,Z2021⟩,⟨(R u60 Z2947 60),(R (R Z7599 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z477,(R Z4564 u96 96),Z477,Z477⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5403 u112 112),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2224 43),Z6933,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3359,(R (R Z7784 u30 30) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z747 u16 16),(R Z4913 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,(R (R Z5711 u93 93) u96 96),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z7293 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,(R Z4008 u93 93),Z189,Z189⟩,⟨Z992,(R (R Z5083 u78 78) u112 112),Z992,Z992⟩,⟨(R u45 Z1904 45),(R (R Z6254 u16 16) u28 28),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2714 113),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4328 u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1158 23),(R Z5248 u96 96),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2054,Z6798,Z2054,Z2054⟩,⟨Z2999,(R (R (R Z7652 u30 30) u88 88) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z510 u78 78),(R Z4673 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1360,(R Z5458 u93 93),Z1360,Z1360⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6997 u28 28),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z775 u111 111),Z4953,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u43 Z1804 43),(R (R Z5759 u96 96) u126 126),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2532 49),(R Z7329 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4101 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1029,(R (R Z5133 u78 78) u112 112),Z1029,Z1029⟩,⟨Z1964,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1964,Z1964⟩,⟨(R u120 Z2776 120),(R Z7504 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4451 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1204 23),(R Z5287 u112 112),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u120 Z2094 120),(R (R Z6830 u30 30) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3105,(R (R Z7697 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4758 u78 78) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1411,(R Z5593 u112 112),Z1411,Z1411⟩,⟨(R u45 Z2306 45),(R Z7062 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3496⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨Z904,(R Z5005 u93 93),Z904,Z904⟩,⟨Z1853,(R (R Z5845 u112 112) u126 126),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R Z7359 u16 16) u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z271,(R (R Z4151 u78 78) u96 96),Z271,Z271⟩,⟨(R Z1091 u87 87),(R Z5158 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1987,Z6630,Z1987,Z1987⟩,⟨(R u120 Z2872 120),(R (R Z7537 u30 30) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4529 u93 93),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1284,(R Z5358 u112 112),Z1284,Z1284⟩,⟨Z2201,Z6886,Z2201,Z2201⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7752 u28 28),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z603,(R Z4802 u93 93),Z603,Z603⟩,⟨(R Z1491 u30 30),(R Z5627 u112 112),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2327 109),(R Z7095 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 Z634 45),(R Z4861 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,(R Z5675 u112 112),Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),Z7153,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3873,Z176,Z176⟩,⟨(R u23 Z954 23),(R Z5067 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1882,Z6174,Z1882,Z1882⟩,⟨Z2664,(R (R Z7402 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u23 Z317 23),(R Z4236 u112 112),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1144 u88 88),(R Z5212 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2035,(R Z6775 u16 16),Z2035,Z2035⟩,⟨(R u60 Z2959 60),(R (R Z7603 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z484,(R Z4568 u96 96),Z484,Z484⟩,⟨Z1341,(R Z5433 u96 96),Z1341,Z1341⟩,⟨(R u107 Z2229 107),(R (R Z6950 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3380,(R (R Z7789 u30 30) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z751,(R (R Z4919 u78 78) u126 126),Z751,Z751⟩,⟨Z1772,(R Z5726 u93 93),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z7301 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z193,(R Z4031 u112 112),Z193,Z193⟩,⟨Z999,(R (R Z5092 u78 78) u96 96),Z999,Z999⟩,⟨(R u109 Z1925 109),(R Z6269 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z356,(R Z4332 u96 96),Z356,Z356⟩,⟨(R u23 Z1162 23),(R (R Z5258 u93 93) u96 96),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2062,Z6810,Z2062,Z2062⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4703 u112 112) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1384 u28 28),(R Z5465 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2249 43),(R (R Z7003 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4961 u112 112),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1819 107),(R (R Z5766 u96 96) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z249,(R Z4124 u78 78),Z249,Z249⟩,⟨(R Z1036 u88 88),(R (R Z5140 u78 78) u93 93),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1970,(R (R (R Z6533 u28 28) u30 30) u94 94),Z1970,Z1970⟩,⟨(R u23 Z2803 23),(R Z7509 u88 88),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨Z384,(R Z4476 u96 96),Z384,Z384⟩,⟨Z1212,(R (R Z5305 u112 112) u126 126),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6848 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3125 45),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z565,(R Z4762 u78 78),Z565,Z565⟩,⟨Z1447,(R Z5602 u93 93),Z1447,Z1447⟩,⟨(R u45 Z2310 45),Z7068,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3546⟩⟩,⟨⟨⟨Z152,Z3818,Z152,Z152⟩,⟨Z920,(R Z5012 u96 96),Z920,Z920⟩,⟨Z1861,(R (R Z5993 u30 30) u94 94),Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,(R Z4160 u78 78),Z283,Z283⟩,⟨Z1096,(R Z5166 u78 78),Z1096,Z1096⟩,⟨Z1991,(R Z6719 u88 88),Z1991,Z1991⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z7568 u28 28) u88 88),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4533 u93 93) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1302 u93 93),(R Z5365 u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2205,(R (R Z6892 u30 30) u94 94),Z2205,Z2205⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7770 u30 30) u94 94),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z608,(R Z4827 u93 93),Z608,Z608⟩,⟨Z1575,(R Z5638 u112 112),Z1575,Z1575⟩,⟨(R u45 Z2331 45),(R Z7112 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4878 u112 112),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5688 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z7167,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3878,Z180,Z180⟩,⟨Z972,(R Z5075 u78 78),Z972,Z972⟩,⟨Z1886,Z6206,Z1886,Z1886⟩,⟨(R Z2678 u124 124),(R (R Z7414 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z331,(R Z4273 u96 96),Z331,Z331⟩,⟨(R u23 Z1150 23),(R Z5236 u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2044 u111 111),(R Z6781 u88 88),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2971,Z7618,Z2971,Z2971⟩⟩,⟨⟨Z499,(R (R Z4582 u96 96) u126 126),Z499,Z499⟩,⟨Z1349,(R Z5438 u112 112),Z1349,Z1349⟩,⟨(R u107 Z2234 107),(R (R Z6962 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3412,Z7797,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z756,(R Z4927 u96 96),Z756,Z756⟩,⟨Z1778,(R (R Z5736 u93 93) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2523 49),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4070,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1008,(R (R Z5117 u78 78) u96 96),Z1008,Z1008⟩,⟨Z1939,Z6330,Z1939,Z1939⟩,⟨Z2742,(R (R Z7458 u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z363,(R Z4362 u126 126),Z363,Z363⟩,⟨(R u23 Z1166 23),(R Z5268 u96 96),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2076,Z6815,Z2076,Z2076⟩,⟨(R u107 Z3045 107),(R Z7668 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4740 u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1391,(R (R Z5471 u96 96) u126 126),Z1391,Z1391⟩,⟨(R u107 Z2270 107),Z7019,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4986 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R (R Z5774 u96 96) u112 112),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z261,(R Z4138 u78 78),Z261,Z261⟩,⟨(R Z1041 u88 88),(R (R (R Z5146 u78 78) u93 93) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1979,(R (R Z6573 u30 30) u94 94),Z1979,Z1979⟩,⟨(R u120 Z2816 120),(R Z7526 u28 28),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z392,(R Z4495 u112 112),Z392,Z392⟩,⟨(R Z1227 u56 56),(R Z5341 u93 93),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2155,(R (R Z6852 u30 30) u94 94),Z2155,Z2155⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7737 u28 28) u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4773 u93 93),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5609 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2315 109),Z7076,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3560⟩⟩,⟨⟨⟨Z160,Z3847,Z160,Z160⟩,⟨Z924,(R (R Z5016 u96 96) u112 112),Z924,Z924⟩,⟨Z1866,(R Z6038 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,(R Z4168 u78 78),Z292,Z292⟩,⟨Z1102,(R (R Z5176 u78 78) u126 126),Z1102,Z1102⟩,⟨Z1995,(R Z6736 u88 88),Z1995,Z1995⟩,⟨(R u113 Z2921 113),(R (R (R Z7588 u28 28) u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z460,(R (R Z4548 u93 93) u126 126),Z460,Z460⟩,⟨Z1307,(R (R Z5371 u93 93) u126 126),Z1307,Z1307⟩,⟨(R u43 Z2214 43),(R Z6918 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3323,(R (R Z7774 u30 30) u94 94),Z3323,Z3323⟩⟩,⟨⟨Z612,(R Z4838 u93 93),Z612,Z612⟩,⟨(R u23 Z1583 23),(R Z5655 u93 93),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2335 45),(R Z7129 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z617,(R (R Z4849 u93 93) u96 96),Z617,Z617⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z5663 u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u109 Z2360 109),(R (R Z7138 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z931,(R Z5057 u78 78),Z931,Z931⟩,⟨Z1875,Z6110,Z1875,Z1875⟩,⟨(R u60 Z2637 60),(R Z7383 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4184 u78 78) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1114,(R Z5197 u93 93),Z1114,Z1114⟩,⟨Z2017,(R Z6764 u16 16),Z2017,Z2017⟩,⟨(R u113 Z2937 113),(R Z7595 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z472,(R Z4559 u96 96),Z472,Z472⟩,⟨(R (R Z1328 u28 28) u30 30),(R (R Z5377 u96 96) u112 112),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2220 43),(R Z6926 u16 16),(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨Z3352,(R (R Z7780 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4909 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1754,(R (R Z5708 u93 93) u96 96),Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R (R Z7257 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3976,Z186,Z186⟩,⟨(R Z988 u87 87),(R Z5080 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z6245 u16 16) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z7430 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z348,(R Z4296 u112 112),Z348,Z348⟩,⟨(R u23 Z1155 23),(R Z5242 u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2050,(R Z6794 u88 88),Z2050,Z2050⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7647 u28 28) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4652,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1357,(R Z5452 u126 126),Z1357,Z1357⟩,⟨Z2242,(R Z6977 u88 88),Z2242,Z2242⟩,⟨Z3433,Z7843,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z772 u111 111),(R Z4941 u93 93),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1784,(R Z5754 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4089,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1023,(R Z5130 u78 78),Z1023,Z1023⟩,⟨Z1956,(R (R Z6414 u30 30) u94 94),Z1956,Z1956⟩,⟨(R u120 Z2764 120),Z7499,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4430 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1173 23),(R (R Z5275 u96 96) u126 126),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u120 Z2087 120),(R Z6823 u88 88),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7679 u88 88),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4755 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1408,(R (R Z5501 u112 112) u126 126),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z7058 u16 16) u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5000 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,(R Z5823 u112 112),Z1847,Z1847⟩,⟨(R u49 Z2576 49),(R (R Z7356 u16 16) u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z268,(R (R Z4148 u78 78) u93 93),Z268,Z268⟩,⟨Z1078,(R (R (R Z5152 u78 78) u96 96) u112 112),Z1078,Z1078⟩,⟨Z1984,(R (R Z6586 u30 30) u94 94),Z1984,Z1984⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7534 u30 30) u94 94),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4520 u93 93),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1278,(R Z5350 u126 126),Z1278,Z1278⟩,⟨Z2198,Z6858,Z2198,Z2198⟩,⟨(R u128 (R u127 Z3239 127) 128),(R Z7744 u28 28),(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨Z597,(R Z4789 u96 96),Z597,Z597⟩,⟨(R Z1488 u30 30),Z5619,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2324 109),(R (R Z7086 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 Z628 45),(R (R Z4857 u93 93) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5667 u96 96) u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7142 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z173,Z3864,Z173,Z173⟩,⟨Z936,(R Z5064 u78 78),Z936,Z936⟩,⟨Z1879,(R (R Z6134 u30 30) u94 94),Z1879,Z1879⟩,⟨(R Z2651 u56 56),(R Z7395 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z309,(R Z4233 u112 112),Z309,Z309⟩,⟨Z1140,Z5209,Z1140,Z1140⟩,⟨Z2022,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2022,Z2022⟩,⟨(R u60 Z2949 60),(R (R Z7600 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z478,(R Z4565 u96 96),Z478,Z478⟩,⟨Z1335,(R Z5406 u126 126),Z1335,Z1335⟩,⟨(R u43 Z2225 43),(R Z6934 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3373,(R (R Z7785 u30 30) u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z748 u16 16),(R Z4914 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,(R (R (R Z5712 u93 93) u96 96) u112 112),Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z7294 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z190,(R Z4010 u96 96),Z190,Z190⟩,⟨Z993,(R (R Z5086 u78 78) u126 126),Z993,Z993⟩,⟨(R u45 Z1905 45),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2718 113),(R Z7448 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4329 u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1159 23),Z5252,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2056,Z6801,Z2056,Z2056⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4675 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1381 u28 28),(R (R Z5459 u93 93) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2246 43),(R Z6998 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z776 u111 111),Z4954,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1807,(R Z5761 u96 96),Z1807,Z1807⟩,⟨Z2548,(R (R (R Z7333 u16 16) u28 28) u88 88),Z2548,Z2548⟩⟩,⟨⟨(R u65 Z239 65),(R Z4103 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1030,(R (R Z5136 u78 78) u126 126),Z1030,Z1030⟩,⟨Z1965,(R (R (R Z6459 u30 30) u88 88) u94 94),Z1965,Z1965⟩,⟨Z2779,(R Z7506 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z380,(R Z4470 u93 93),Z380,Z380⟩,⟨(R u23 Z1206 23),(R Z5290 u126 126),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R Z2097 u112 112),(R (R (R Z6839 u28 28) u30 30) u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u45 Z3111 45),(R (R Z7699 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4759 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,(R (R Z5598 u93 93) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2307 45),(R Z7063 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z905,(R Z5006 u93 93),Z905,Z905⟩,⟨Z1856,(R (R Z5855 u112 112) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R (R Z7360 u16 16) u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z273,(R (R Z4152 u78 78) u96 96),Z273,Z273⟩,⟨(R Z1093 u93 93),(R (R Z5160 u78 78) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1988,Z6682,Z1988,Z1988⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7558,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4530 u93 93),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1290,(R Z5361 u126 126),Z1290,Z1290⟩,⟨Z2202,Z6887,Z2202,Z2202⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7756 u28 28),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨Z604,(R Z4803 u96 96),Z604,Z604⟩,⟨Z1572,(R Z5630 u126 126),Z1572,Z1572⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7098 u30 30) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 Z657 109),(R Z4862 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5681,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7155,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3874,Z177,Z177⟩,⟨Z960,(R (R Z5068 u78 78) u112 112),Z960,Z960⟩,⟨Z1883,Z6178,Z1883,Z1883⟩,⟨(R u120 Z2666 120),Z7406,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4246 u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5216,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2038,(R Z6776 u16 16),Z2038,Z2038⟩,⟨(R u60 Z2960 60),Z7612,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z488,(R (R Z4570 u96 96) u112 112),Z488,Z488⟩,⟨Z1342,Z5434,Z1342,Z1342⟩,⟨(R u107 Z2230 107),Z6956,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3392,(R (R Z7791 u30 30) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z752,Z4922,Z752,Z752⟩,⟨Z1773,(R (R Z5727 u93 93) u112 112),Z1773,Z1773⟩,⟨(R u113 Z2519 113),(R Z7307 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,(R Z4032 u112 112),Z194,Z194⟩,⟨Z1001,(R (R Z5097 u78 78) u112 112),Z1001,Z1001⟩,⟨(R u109 Z1930 109),(R Z6286 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z357,(R Z4349 u112 112),Z357,Z357⟩,⟨(R u23 Z1163 23),(R Z5262 u93 93),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2064,Z6811,Z2064,Z2064⟩,⟨(R u107 Z3041 107),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4704 u112 112) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1385 u28 28),(R Z5466 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7004 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4964 u126 126),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1827 107),(R Z5768 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,(R Z4126 u78 78),Z255,Z255⟩,⟨(R Z1037 u88 88),(R (R Z5141 u78 78) u93 93),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1973,(R (R (R Z6534 u28 28) u30 30) u94 94),Z1973,Z1973⟩,⟨(R u23 Z2806 23),(R (R (R Z7522 u28 28) u30 30) u94 94),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z386,Z4488,Z386,Z386⟩,⟨Z1213,(R Z5316 u93 93),Z1213,Z1213⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6849 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z567,(R (R Z4763 u78 78) u112 112),Z567,Z567⟩,⟨Z1453,(R (R Z5603 u93 93) u112 112),Z1453,Z1453⟩,⟨(R u45 Z2311 45),(R (R Z7073 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3547⟩⟩,⟨⟨⟨Z156,Z3823,Z156,Z156⟩,⟨Z921,(R Z5013 u96 96),Z921,Z921⟩,⟨Z1862,(R (R Z5994 u30 30) u94 94),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,(R Z4162 u78 78),Z285,Z285⟩,⟨Z1098,(R (R Z5167 u78 78) u112 112),Z1098,Z1098⟩,⟨Z1992,(R Z6721 u28 28),Z1992,Z1992⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4534 u93 93) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,(R Z5366 u93 93),Z1304,Z1304⟩,⟨Z2206,Z6895,Z2206,Z2206⟩,⟨Z3317,(R (R Z7771 u30 30) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z609,(R Z4828 u96 96),Z609,Z609⟩,⟨(R u23 Z1577 23),(R Z5641 u126 126),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2332 45),(R Z7113 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z693 u16 16),(R Z4889 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5691 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z181,Z3879,Z181,Z181⟩,⟨(R Z983 u87 87),(R Z5076 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1887,Z6214,Z1887,Z1887⟩,⟨Z2681,Z7419,Z2681,Z2681⟩⟩,⟨⟨Z335,(R Z4274 u96 96),Z335,Z335⟩,⟨(R u23 Z1151 23),(R Z5237 u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2046 u111 111),(R Z6783 u28 28),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2982,Z7630,Z2982,Z2982⟩⟩,⟨⟨Z500,(R (R Z4583 u96 96) u126 126),Z500,Z500⟩,⟨Z1353,(R Z5441 u126 126),Z1353,Z1353⟩,⟨(R u107 Z2238 107),Z6967,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3417,Z7798,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z758,Z4929,Z758,Z758⟩,⟨Z1779,(R (R Z5738 u93 93) u112 112),Z1779,Z1779⟩,⟨(R u49 Z2524 49),(R Z7314 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4076,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1014 u28 28),(R (R Z5122 u78 78) u112 112),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1943,Z6334,Z1943,Z1943⟩,⟨Z2754,(R (R Z7459 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z365,(R Z4364 u126 126),Z365,Z365⟩,⟨(R u23 Z1167 23),(R Z5269 u96 96),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u120 Z2078 120),(R (R Z6819 u28 28) u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u60 Z3054 60),(R Z7669 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4741 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1394,(R Z5479 u126 126),Z1394,Z1394⟩,⟨(R u107 Z2272 107),Z7024,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3782,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4991 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R (R Z5777 u96 96) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z262,(R Z4140 u78 78),Z262,Z262⟩,⟨Z1042,(R (R Z5148 u78 78) u96 96),Z1042,Z1042⟩,⟨Z1980,(R (R Z6574 u30 30) u94 94),Z1980,Z1980⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7528 u28 28),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z394,(R Z4496 u112 112),Z394,Z394⟩,⟨Z1254,(R Z5342 u96 96),Z1254,Z1254⟩,⟨Z2175,(R (R Z6853 u30 30) u94 94),Z2175,Z2175⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7738 u28 28) u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4774 u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5610 u96 96),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2316 109),Z7077,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3561⟩⟩,⟨⟨⟨Z161,Z3848,Z161,Z161⟩,⟨Z926,(R (R Z5019 u96 96) u126 126),Z926,Z926⟩,⟨Z1867,(R Z6054 u88 88),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z7371 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4169 u78 78) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,(R (R Z5178 u78 78) u112 112),Z1105,Z1105⟩,⟨Z1996,(R Z6738 u28 28),Z1996,Z1996⟩,⟨(R u113 Z2924 113),(R Z7590 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z465,(R Z4554 u96 96),Z465,Z465⟩,⟨Z1315,(R Z5373 u96 96),Z1315,Z1315⟩,⟨(R u43 Z2216 43),(R Z6919 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3325,(R (R Z7776 u30 30) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z613,(R Z4839 u96 96),Z613,Z613⟩,⟨Z1584,(R Z5656 u93 93),Z1584,Z1584⟩,⟨(R u45 Z2336 45),(R Z7131 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z618,(R Z4850 u93 93),Z618,Z618⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5664 u96 96),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z7139 u30 30) u94 94),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z166,Z3861,Z166,Z166⟩,⟨Z932,(R Z5061 u78 78),Z932,Z932⟩,⟨Z1876,Z6114,Z1876,Z1876⟩,⟨(R u60 Z2642 60),(R Z7386 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4212 u93 93),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1127,(R Z5198 u96 96),Z1127,Z1127⟩,⟨Z2018,(R Z6765 u16 16),Z2018,Z2018⟩,⟨Z2942,(R (R Z7597 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z475,(R Z4560 u96 96),Z475,Z475⟩,⟨(R (R Z1329 u28 28) u30 30),(R (R Z5380 u96 96) u126 126),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u43 Z2222 43),(R Z6927 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3353,(R (R Z7782 u30 30) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z724,(R (R Z4910 u78 78) u93 93),Z724,Z724⟩,⟨Z1755,(R (R Z5709 u93 93) u96 96),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,(R Z3980 u78 78),Z187,Z187⟩,⟨Z989,(R Z5081 u78 78),Z989,Z989⟩,⟨(R u45 Z1898 45),(R (R Z6246 u16 16) u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2712 113),(R Z7431 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4307 u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1156 23),(R Z5245 u126 126),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2051,(R Z6796 u28 28),Z2051,Z2051⟩,⟨(R Z2996 u124 124),(R (R Z7649 u28 28) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4656 u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1358 u94 94),(R (R Z5454 u93 93) u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2243 43),(R Z6978 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z773 u111 111),(R Z4942 u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u43 Z1789 43),(R Z5755 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R Z7327 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4096,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1024,(R Z5131 u78 78),Z1024,Z1024⟩,⟨Z1959,(R (R Z6454 u28 28) u88 88),Z1959,Z1959⟩,⟨(R u120 Z2772 120),(R (R Z7502 u28 28) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4431 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1202 23),(R Z5280 u112 112),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2088,(R Z6824 u88 88),Z2088,Z2088⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7682 u88 88),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4756 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1409,(R Z5587 u93 93),Z1409,Z1409⟩,⟨(R u45 Z2300 45),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z883,(R (R Z5002 u93 93) u96 96),Z883,Z883⟩,⟨Z1849,(R (R Z5830 u112 112) u126 126),Z1849,Z1849⟩,⟨(R u49 Z2578 49),(R (R Z7357 u16 16) u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z269,(R (R Z4149 u78 78) u96 96),Z269,Z269⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (R Z5155 u78 78) u96 96) u126 126),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1985,(R (R Z6590 u30 30) u94 94),Z1985,Z1985⟩,⟨(R u120 Z2869 120),(R (R Z7535 u30 30) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4524 u93 93),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1279,(R Z5352 u93 93),Z1279,Z1279⟩,⟨Z2199,Z6860,Z2199,Z2199⟩,⟨(R u128 (R u127 Z3241 127) 128),(R Z7748 u28 28),(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨Z599,(R Z4794 u112 112),Z599,Z599⟩,⟨(R Z1489 u30 30),(R Z5620 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2325 109),Z7090,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 Z631 45),(R Z4859 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5670 u96 96) u126 126),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z7143 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z174,Z3866,Z174,Z174⟩,⟨(R u23 Z941 23),(R Z5065 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1880,Z6150,Z1880,Z1880⟩,⟨(R u120 Z2660 120),(R Z7399 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4234 u112 112),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5210,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2028,(R Z6773 u16 16),Z2028,Z2028⟩,⟨(R u60 Z2957 60),(R (R Z7601 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z480,(R Z4566 u96 96),Z480,Z480⟩,⟨Z1336,(R (R Z5410 u112 112) u126 126),Z1336,Z1336⟩,⟨(R u107 Z2226 107),(R (R Z6937 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3375,(R (R Z7787 u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z749 u16 16),(R Z4915 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z191,(R Z4012 u96 96),Z191,Z191⟩,⟨Z995,(R Z5089 u78 78),Z995,Z995⟩,⟨(R u109 Z1918 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),(R Z7450 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z353,(R Z4330 u96 96),Z353,Z353⟩,⟨(R u23 Z1160 23),(R Z5253 u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2058,(R Z6806 u88 88),Z2058,Z2058⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z512,(R Z4676 u112 112),Z512,Z512⟩,⟨(R Z1382 u28 28),(R (R Z5462 u93 93) u126 126),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2247 43),(R (R Z7001 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3454⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨Z808,(R Z4955 u93 93),Z808,Z808⟩,⟨(R u107 Z1815 107),(R Z5762 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,(R Z4104 u112 112),Z244,Z244⟩,⟨Z1031,(R (R (R Z5138 u78 78) u93 93) u96 96),Z1031,Z1031⟩,⟨Z1967,(R Z6470 u88 88),Z1967,Z1967⟩,⟨(R Z2785 u126 126),(R Z7507 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z381,(R Z4472 u93 93),Z381,Z381⟩,⟨(R u23 Z1207 23),(R Z5298 u112 112),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6842 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3113 45),(R (R Z7700 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4760 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1441,(R Z5600 u93 93),Z1441,Z1441⟩,⟨(R u45 Z2308 45),(R Z7065 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3512⟩⟩,⟨⟨⟨Z149,Z3816,Z149,Z149⟩,⟨Z906,(R (R Z5007 u93 93) u112 112),Z906,Z906⟩,⟨Z1858,Z5962,Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z276,(R Z4156 u78 78),Z276,Z276⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5163 u78 78) u126 126),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1989,Z6713,Z1989,Z1989⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7561,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4531 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,(R (R Z5363 u93 93) u96 96),Z1296,Z1296⟩,⟨Z2203,(R Z6889 u88 88),Z2203,Z2203⟩,⟨(R u127 Z3252 127),(R Z7760 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z605,(R Z4808 u112 112),Z605,Z605⟩,⟨Z1573,(R Z5633 u112 112),Z1573,Z1573⟩,⟨Z2329,(R (R Z7108 u28 28) u88 88),Z2329,Z2329⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 Z659 109),(R (R Z4863 u96 96) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5682 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7163,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3875,Z178,Z178⟩,⟨Z970,(R (R Z5071 u78 78) u126 126),Z970,Z970⟩,⟨Z1884,(R Z6194 u28 28),Z1884,Z1884⟩,⟨(R u120 Z2667 120),Z7408,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z328,(R Z4248 u126 126),Z328,Z328⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5217 u112 112),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2041,(R Z6777 u16 16),Z2041,Z2041⟩,⟨(R u60 Z2962 60),Z7613,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z489,(R (R Z4572 u96 96) u112 112),Z489,Z489⟩,⟨Z1347,Z5435,Z1347,Z1347⟩,⟨(R u107 Z2232 107),(R Z6959 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3395,(R (R Z7792 u30 30) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z753,Z4924,Z753,Z753⟩,⟨Z1774,(R Z5732 u93 93),Z1774,Z1774⟩,⟨(R u113 Z2521 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4052 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1002,(R (R Z5100 u78 78) u126 126),Z1002,Z1002⟩,⟨(R u109 Z1931 109),(R (R Z6314 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R (R Z7456 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z359,(R Z4351 u112 112),Z359,Z359⟩,⟨(R u23 Z1164 23),(R (R Z5263 u93 93) u112 112),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2067,Z6812,Z2067,Z2067⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4733 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1387,(R Z5467 u96 96),Z1387,Z1387⟩,⟨(R u43 Z2251 43),(R (R Z7005 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z4980 u93 93),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R u107 Z1828 107),(R (R Z5769 u96 96) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,(R Z4128 u78 78),Z256,Z256⟩,⟨(R Z1038 u88 88),(R (R Z5142 u78 78) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,(R Z6558 u28 28),Z1975,Z1975⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z7523 u28 28),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z388,Z4492,Z388,Z388⟩,⟨Z1215,(R Z5317 u96 96),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6850 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R (R Z7735 u28 28) u30 30) u94 94),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4766 u78 78) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1460 u96 96),(R (R Z5606 u93 93) u126 126),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2312 45),Z7074,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3550⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨Z922,(R Z5014 u96 96),Z922,Z922⟩,⟨Z1863,Z5998,Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z286,(R Z4164 u78 78),Z286,Z286⟩,⟨Z1099,(R (R Z5170 u78 78) u126 126),Z1099,Z1099⟩,⟨Z1993,(R (R Z6722 u30 30) u94 94),Z1993,Z1993⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7571 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z455,(R (R Z4535 u93 93) u112 112),Z455,Z455⟩,⟨(R Z1305 u93 93),(R Z5367 u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2212 43),Z6896,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3321,(R (R Z7772 u30 30) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z610,(R Z4833 u112 112),Z610,Z610⟩,⟨Z1578,(R (R Z5645 u112 112) u126 126),Z1578,Z1578⟩,⟨(R u45 Z2333 45),(R Z7114 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4896 u112 112) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5693 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3881,Z182,Z182⟩,⟨(R Z984 u87 87),(R (R Z5077 u78 78) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1888,Z6218,Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R (R Z7424 u28 28) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z341,(R Z4276 u96 96),Z341,Z341⟩,⟨(R u23 Z1152 23),Z5239,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2047 u111 111),(R (R Z6784 u30 30) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2992,(R (R (R (R Z7643 u28 28) u30 30) u88 88) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z501,(R (R Z4584 u96 96) u126 126),Z501,Z501⟩,⟨(R Z1354 u94 94),(R Z5443 u93 93),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z6972 u28 28) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3418,Z7803,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z762,Z4931,Z762,Z762⟩,⟨Z1780,(R (R Z5741 u93 93) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2525 49),(R Z7317 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4080 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1017,(R (R Z5125 u78 78) u126 126),Z1017,Z1017⟩,⟨Z1949,Z6338,Z1949,Z1949⟩,⟨(R Z2756 u56 56),Z7465,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z366,Z4422,Z366,Z366⟩,⟨(R u23 Z1168 23),(R Z5270 u96 96),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u120 Z2081 120),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7670 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4746 u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1395,(R Z5486 u126 126),Z1395,Z1395⟩,⟨(R u107 Z2277 107),Z7028,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4992 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z263,(R Z4142 u78 78),Z263,Z263⟩,⟨(R u23 Z1044 23),(R (R Z5149 u78 78) u96 96),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1981,(R (R Z6577 u30 30) u94 94),Z1981,Z1981⟩,⟨(R u120 Z2819 120),(R (R Z7531 u30 30) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z397,(R Z4508 u126 126),Z397,Z397⟩,⟨Z1255,Z5343,Z1255,Z1255⟩,⟨Z2176,(R (R Z6854 u30 30) u94 94),Z2176,Z2176⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7739 u28 28) u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4779 u112 112),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5611 u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2317 109),Z7079,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3564⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨Z927,(R Z5042 u112 112),Z927,Z927⟩,⟨Z1869,(R (R Z6066 u30 30) u94 94),Z1869,Z1869⟩,⟨Z2626,(R Z7375 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4170 u78 78) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1107,(R (R Z5181 u78 78) u126 126),Z1107,Z1107⟩,⟨Z2006,(R (R Z6739 u30 30) u94 94),Z2006,Z2006⟩,⟨(R u113 Z2928 113),(R Z7591 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z466,(R Z4556 u96 96),Z466,Z466⟩,⟨Z1316,(R Z5374 u96 96),Z1316,Z1316⟩,⟨(R u43 Z2217 43),(R (R Z6920 u16 16) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3326,(R (R Z7777 u30 30) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z614,Z4843,Z614,Z614⟩,⟨(R u23 Z1586 23),(R Z5657 u93 93),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2337 45),(R Z7132 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36258 ok36258)
