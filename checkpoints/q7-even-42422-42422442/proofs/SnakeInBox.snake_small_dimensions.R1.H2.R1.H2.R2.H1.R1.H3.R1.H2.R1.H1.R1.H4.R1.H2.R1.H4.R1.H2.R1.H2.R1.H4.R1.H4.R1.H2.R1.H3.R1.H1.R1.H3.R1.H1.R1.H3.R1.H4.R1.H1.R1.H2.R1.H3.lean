import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s15004 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 97865930522636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3825623079) (lf 140204243271870) (lf 711652309108768792)) (node (node (lf 11543879812) (lf 101166210285606) (lf 11543879812) (lf 11543879812)) (lf 175926223028272) (lf 3391821) (lf 98961281417244)) (node (lf 1302681) (lf 778319) (lf 734173610880778264) (lf 774711498777133096)) (node (lf 26941055082509) (lf 69826438291535) (lf 98959536390160) (lf 1144019866924728384))) (node (node (node (lf 1409359877) (lf 90169885884436) (lf 1409359877) (lf 1409359877)) (lf 35737953542169) (lf 3490073) (lf 810731499703140376)) (node (node (lf 10403094675) (lf 9003074050948594499626) (lf 10403094675) (lf 10403094675)) (lf 5302198343) (lf 3260771) (lf 138546787188764)) (node (lf 99517413499013) (lf 7852597349) (lf 138549404860444) (lf 94562832302124)) (node (lf 11476983951) (lf 139104664576181) (lf 1144001175226662928) (lf 6789032397843495747592))) (node (node (node (lf 11208302727) (lf 6789167521225479897124) (lf 11208302727) (lf 11208302727)) (lf 11584834533905444192282) (lf 3227943) (lf 1134990677303164952)) (node (node (lf 204823) (lf 15838576688) (lf 204823) (lf 204823)) (lf 942163) (lf 3219847) (lf 7084324430306089467934)) (node (lf 57727649128487) (lf 6912794663) (lf 105564055535674) (lf 98960878813236)) (node (lf 1089970077883973778) (lf 8523849851) (lf 1135006070465789968) (lf 7010591485112017682440))) (node (node (node (lf 13624254603) (lf 97867541135396) (lf 13624254603) (lf 13624254603)) (lf 35738356244511) (lf 3359035) (lf 864783491727163420)) (node (node (lf 3959676955) (lf 9002866893062316474424) (lf 3959676955) (lf 3959676955)) (lf 5973286937) (lf 10938974224) (lf 86866653560862)) (node (lf 1044936279962468516) (lf 15772246187) (lf 139651063988300) (lf 105558351282234)) (node (lf 134702859460787) (lf 14020088513050675347548) (lf 711652306021744664) (lf 7010501415318493364236)))) (node (node (node (node (lf 1335429) (lf 12617613324) (lf 1335429) (lf 1335429)) (lf 1396149973103722518) (lf 3318163) (lf 6641584554839210524696)) (node (node (lf 43432789811215) (lf 103365501911082) (lf 43432789811215) (lf 43432789811215)) (lf 12953575609) (lf 3539277) (lf 4832313372)) (node (lf 303139) (lf 1925349) (lf 107212584894488) (lf 9371756729744811786280)) (node (lf 95119232770189) (lf 17114718439) (lf 5100503056) (lf 1144052852273938508))) (node (node (node (lf 10000343173) (lf 7010564470111323176980) (lf 10000343173) (lf 10000343173)) (lf 3825639449) (lf 3440925) (lf 9297969744653746339864)) (node (node (lf 15944596496403) (lf 1098976173398310960) (lf 15944596496403) (lf 15944596496403)) (lf 12101532535098123534344) (lf 3285391) (lf 139646433067036)) (node (lf 8412526040113556504708) (lf 16443580645) (lf 878300893987373086) (lf 864785691287486508)) (node (lf 130853293572238) (lf 16980549813) (lf 810742494416699408) (lf 78074452492296))) (node (node (node (lf 40134926016521) (lf 93469494558756) (lf 40134926016521) (lf 40134926016521)) (lf 11585104749883086422042) (lf 3326251) (lf 756691601501437980)) (node (node (lf 31337759285257) (lf 101167015591986) (lf 31337759285257) (lf 31337759285257)) (lf 1998996) (lf 3441021) (lf 9297933719155262193694)) (node (lf 57727649128485) (lf 1908841) (lf 105564055601216) (lf 1144013269854797876)) (node (lf 31339638579221) (lf 8523833403) (lf 138546787074064) (lf 104462731952136))) (node (node (node (lf 1155085) (lf 101166076067876) (lf 1155085) (lf 1155085)) (lf 69823350956063) (lf 3375425) (lf 810742494416699420)) (node (node (lf 1279072873654468628) (lf 134152767569976) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 680011) (lf 94568939094032) (lf 864777994974527518)) (node (lf 1400875) (lf 13429788191944845590572) (lf 83564762955792) (lf 139646433067066)) (node (lf 134702859493557) (lf 139104664527037) (lf 83566776254488) (lf 846770197829599244)))) (node (node (node (node (lf 1335431) (lf 129751768203276) (lf 1335431) (lf 1335431)) (lf 3825639449) (lf 3457297) (lf 9371702677753190219800)) (node (node (lf 9346855575561) (lf 6789203553321033809962) (lf 9346855575561) (lf 9346855575561)) (lf 581699) (lf 3457359) (lf 139646432919580)) (node (lf 1351843) (lf 1925351) (lf 10939219996) (lf 864783492666884136)) (node (lf 130303739125901) (lf 1941737) (lf 756691601501437968) (lf 103365099544612))) (node (node (node (lf 11074117765) (lf 1098981673104474132) (lf 11074117765) (lf 11074117765)) (lf 106115288703145) (lf 3359007) (lf 83568118677528)) (node (node (lf 10268876947) (lf 12348489776) (lf 10268876947) (lf 10268876947)) (lf 128656485138570) (lf 3375481) (lf 6346436652957855711262)) (node (lf 1035920284480454790) (lf 15906676933) (lf 107212987547678) (lf 94563100852268)) (node (lf 1369129474381414440) (lf 17114783975) (lf 94563100622864) (lf 8560027915313891016712))) (node (node (node (lf 92368171745412) (lf 855774093315014692) (lf 92368171745412) (lf 92368171745412)) (lf 139100905971885) (lf 3277107) (lf 864777994168942620)) (node (node (lf 10330573028832560971784) (lf 8707718984583891894322) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 680007) (lf 3383707) (lf 810734799177547806)) (node (lf 57727649128457) (lf 128108541542568) (lf 107215269249088) (lf 9298023803242437673012)) (node (lf 64324987412501) (lf 16980599019) (lf 105558351282192) (lf 6567707499954620760076))) (node (node (node (lf 42333143965709) (lf 12617809956) (lf 42333143965709) (lf 42333143965709)) (lf 8523341855) (lf 3522881) (lf 94563100622876)) (node (node (lf 10551960965571011592206) (lf 16376103028) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 614427) (lf 105564055535632) (lf 86866653675550)) (node (lf 1053936882281627786) (lf 139104127639725) (lf 83566776221712) (lf 105558217130048)) (node (lf 134702859460773) (lf 139104597409980) (lf 83568118431768) (lf 801717702841729036)))) (node (node (node (node (lf 1597579) (lf 12617629710) (lf 1597579) (lf 1597579)) (lf 532537) (lf 3375385) (lf 774702703892070424)) (node (node (lf 1224988445433233416) (lf 101166478721066) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1613893) (lf 3359067) (lf 1135012667535654940)) (node (lf 1351717) (lf 1925283) (lf 13086818332) (lf 810742495758942252)) (node (lf 1062944631225090188) (lf 2007157) (lf 864777994168942608) (lf 1540191))) (node (node (node (lf 13221798021) (lf 747687701318516772) (lf 13221798021) (lf 13221798021)) (lf 105565532881048) (lf 3490079) (lf 864774696439644184)) (node (node (lf 12147925125) (lf 1540144) (lf 12147925125) (lf 12147925125)) (lf 12249124504285601153036) (lf 3473785) (lf 9297915704756752678942)) (node (lf 22542605918217) (lf 15369543845) (lf 864785690951942188) (lf 94563235102764)) (node (lf 92487031319405306755432466) (lf 1693417238545760312) (lf 98959939239952) (lf 91268592222216))) (node (node (node (lf 2885804043) (lf 6789203550022498926628) (lf 2885804043) (lf 2885804043)) (lf 138551150149804) (lf 3408183) (lf 1134993975837704220)) (node (node (lf 828746454143238280) (lf 129754318340146) (lf 828746454143238280) (lf 828746454143238280)) (lf 12617996333166321254422) (lf 3506559) (lf 9371756724247253647390)) (node (lf 128104447402121) (lf 15906726059) (lf 13086851144) (lf 1135006070465953844)) (node (lf 64324987297813) (lf 2072701) (lf 138546787221520) (lf 738667307924226060))) (node (node (node (lf 94567463469188) (lf 129753378816036) (lf 94567463469188) (lf 94567463469188)) (lf 139650863194270) (lf 3424585) (lf 98959939239964)) (node (lf 86441664369572064459407374) (lf 16778870938) (lf 138551552344080) (lf 1144001175227039774)) (node (lf 59926672416811) (lf 139104127590573) (lf 1143997876691730448) (lf 105558351380544)) (node (lf 9002857885867424759956) (lf 140204578889919) (lf 6346391613663047041048) (lf 1098955282677366796))))) (node (node (node (node (node (lf 1106053) (lf 8707691942095406694412) (lf 1106053) (lf 1106053)) (lf 4228276263) (lf 3252619) (lf 9297870665461944008728)) (node (node (lf 1171471) (lf 12617826342) (lf 1171471) (lf 1171471)) (lf 1441187619047669808) (lf 3440973) (lf 1135006070465789980)) (node (lf 1581215) (lf 1040479) (lf 878288798956634136) (lf 7084324435803647606824)) (node (lf 59926672416805) (lf 1648386740300103782) (lf 3892543504) (lf 9372081002112122585152))) (node (node (node (lf 1409392645) (lf 855765297221992468) (lf 1409392645) (lf 1409392645)) (lf 4362543157) (lf 3522841) (lf 7084360455804573614104)) (node (node (lf 12013707411) (lf 828760191729549360) (lf 12013707411) (lf 12013707411)) (lf 57729259986953) (lf 3309923) (lf 139646433034268)) (node (lf 125906229502117) (lf 7852630117) (lf 138551552344092) (lf 94563100737580)) (node (lf 12819193999) (lf 16443662517) (lf 864783491727163408) (lf 846753704886501384))) (node (node (node (lf 1122313) (lf 846770199440212004) (lf 1122313) (lf 1122313)) (lf 11585104751532957909034) (lf 3326247) (lf 1143997876692156440)) (node (node (lf 253975) (lf 16375513136) (lf 253975) (lf 253975)) (lf 679955) (lf 3375485) (lf 774706002158518302)) (node (lf 57727112241161) (lf 16577798375) (lf 107215269134394) (lf 98961147248692)) (node (lf 133052920774802) (lf 8389615675) (lf 1144013269854748688) (lf 101164197019656))) (node (node (node (lf 11476787339) (lf 846777896021721124) (lf 11476787339) (lf 11476787339)) (lf 69823350956091) (lf 3391803) (lf 92363808899100)) (node (node (lf 86871821664394) (lf 104465953177656) (lf 86871821664394) (lf 86871821664394)) (lf 729113) (lf 13086457872) (lf 1134993975837933598)) (node (lf 1044928033423917192) (lf 9224444023324234301610) (lf 138551552344142) (lf 1135012667535654970)) (node (lf 134702322573477) (lf 1711436585663037532) (lf 756688302966538264) (lf 9002749775282748817420)))) (node (node (node (node (lf 1597573) (lf 8707718963693170966540) (lf 1597573) (lf 1597573)) (lf 1515577) (lf 3547567) (lf 756688304174596120)) (node (node (lf 10671480971) (lf 855777391849898026) (lf 10671480971) (lf 10671480971)) (lf 12953559225) (lf 3359055) (lf 5100748828)) (node (lf 319523) (lf 1990885) (lf 1135014318682636312) (lf 1134999473396072488)) (node (lf 130303739125925) (lf 1958119) (lf 5234720784) (lf 103363220496392))) (node (node (node (lf 11074084997) (lf 97866467393556) (lf 11074084997) (lf 11074084997)) (lf 4362543145) (lf 3473693) (lf 9371756720948718764056)) (node (node (lf 29139004497941) (lf 11945787440) (lf 29139004497941) (lf 29139004497941)) (lf 1663051) (lf 3342703) (lf 138546787237916)) (node (lf 1368103) (lf 15638241477) (lf 107212987383838) (lf 864785691555921964)) (node (lf 26941055115281) (lf 16443547829) (lf 94561892663312) (lf 6125057697579801018376))) (node (node (node (lf 40134926082057) (lf 801730896981262372) (lf 40134926082057) (lf 40134926082057)) (lf 106115557138605) (lf 3211569) (lf 774706000279355420)) (node (node (lf 10330428896601853558792) (lf 855787295239290930) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16376168596) (lf 3506557) (lf 9371720695450234617886)) (node (lf 31338833158153) (lf 7047028777) (lf 107215269199936) (lf 864790089333997620)) (node (lf 64325255864371) (lf 8255266875) (lf 139646432919568) (lf 846754804666581004))) (node (node (node (lf 15944059559947) (lf 1044938478649671716) (lf 15944059559947) (lf 15944059559947)) (lf 4228341791) (lf 3408193) (lf 94561892663324)) (node (node (lf 1279072873654468620) (lf 12752224318) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1007699) (lf 107213926793232) (lf 864777995108745246)) (node (lf 10994736873683535806474) (lf 13429720636300764741676) (lf 711652306021711888) (lf 138546787237946)) (node (lf 134702591025317) (lf 139105000128748) (lf 864774695634042904) (lf 7010528436916257636364)))) (node (node (node (node (lf 1597575) (lf 134149814779916) (lf 1597575) (lf 1597575)) (lf 466997) (lf 3522833) (lf 774702702684110872)) (node (node (lf 26939175854093) (lf 8707664936990316838954) (lf 26939175854093) (lf 26939175854093)) (lf 1614019) (lf 3539279) (lf 105557948629020)) (node (lf 1368227) (lf 1990887) (lf 13086703644) (lf 9372080988917983051816)) (node (lf 130303739076749) (lf 15973843176) (lf 774706000279355408) (lf 103366039068722))) (node (node (node (lf 13221601413) (lf 12617678868) (lf 13221601413) (lf 13221601413)) (lf 106115288703129) (lf 3408159) (lf 1134990677303050264)) (node (node (lf 12147925139) (lf 104466221613104) (lf 12147925139) (lf 12147925139)) (lf 59928551710733) (lf 3408249) (lf 6641584558137745408030)) (node (lf 1384489) (lf 15906676901) (lf 1144021518340046878) (lf 94563235069996)) (node (lf 1369121227708629008) (lf 7852597305) (lf 94563234840592) (lf 90169080578056))) (node (node (node (lf 92369178402950) (lf 1044925280483147812) (lf 92369178402950) (lf 92369178402950)) (lf 105565801316524) (lf 3375413) (lf 86866250678300)) (node (node (lf 101715094462601) (lf 104465550524466) (lf 101715094462601) (lf 101715094462601)) (lf 679959) (lf 3408255) (lf 810734799445983262)) (node (lf 101716168335525) (lf 7449976939) (lf 1135012670153392192) (lf 9371810779537410097204)) (node (lf 31339638464533) (lf 17114816755) (lf 1135012667535654928) (lf 6789068428839538032652))) (node (node (node (lf 42334217707533) (lf 8707718976887310499876) (lf 42334217707533) (lf 42334217707533)) (lf 17114341567) (lf 3547567) (lf 94563234840604)) (node (node (lf 10551960982613777399830) (lf 129755123646526) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1007643) (lf 107215269134352) (lf 1144001175227007006)) (node (lf 1417261) (lf 16980484325) (lf 864774695634010128) (lf 105558351347776)) (node (lf 134702859460757) (lf 2089087) (lf 1134990677302804504) (lf 828739301008605196)))) (node (node (node (node (lf 1335443) (lf 6789140490831622602772) (lf 1335443) (lf 1335443)) (lf 3825541145) (lf 3408153) (lf 774702704026288152)) (node (node (lf 1225005488064806920) (lf 1062952877561839658) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 55530505183301) (lf 3391835) (lf 1144019866924613660)) (node (lf 29140078370853) (lf 1990851) (lf 10939367452) (lf 810742496027377708)) (node (lf 1062952877763674252) (lf 8389566517) (lf 86866519113744) (lf 6051162634893771505672))) (node (node (node (lf 2617319431) (lf 8560036937906308562980) (lf 2617319431) (lf 2617319431)) (lf 101716906541208) (lf 3522847) (lf 864774696573861912)) (node (node (lf 810731505810817156) (lf 1062953972912341040) (lf 810731505810817156) (lf 810731505810817156)) (lf 100344827939107644646129676) (lf 3506553) (lf 9371702681051725103134)) (node (lf 57727112241189) (lf 7449944167) (lf 107213927055404) (lf 1144008871808434220)) (node (lf 98968060313746) (lf 206715166064696) (lf 864790088797028368) (lf 103363220209672))) (node (node (node (lf 9597722763) (lf 846774597486788644) (lf 9597722763) (lf 9597722763)) (lf 1135012671898681516) (lf 3424567) (lf 1144001175226662940)) (node (node (lf 2080612379) (lf 134152364916786) (lf 2080612379) (lf 2080612379)) (lf 2023575) (lf 3539327) (lf 864777994169171998)) (node (lf 128104447385737) (lf 16846282987) (lf 138551552344136) (lf 98961281613876)) (node (lf 11363716797751741415444) (lf 1711436586065756268) (lf 139646433067024) (lf 6567779557548658819084))) (node (node (node (lf 9463480452) (lf 134151425392676) (lf 9463480452) (lf 9463480452)) (lf 1581121) (lf 3457353) (lf 864790088797028380)) (node (lf 12819095695) (lf 8389369933) (lf 139651063988240) (lf 1134993975838097438)) (node (lf 24741897609229) (lf 1135037413930598572) (lf 86863432089616) (lf 1135012667535753280)) (node (lf 9002857884217955877012) (lf 140204511772910) (lf 6641539518842936737816) (lf 9395634188))))) (node (node (node (node (node (lf 1138821) (lf 101164465455116) (lf 1138821) (lf 1138821)) (lf 1396149973103820838) (lf 3285391) (lf 9371657641756916432920)) (node (node (lf 43431850270731) (lf 801734195516145706) (lf 43431850270731) (lf 43431850270731)) (lf 175926222979120) (lf 3457357) (lf 1144013269854748700)) (node (lf 1581209) (lf 778271) (lf 107212584730648) (lf 9371720700947792756776)) (node (lf 59926672416781) (lf 17114718443) (lf 105557411463184) (lf 138546787221576))) (node (node (node (lf 4630683653) (lf 9932505108) (lf 4630683653) (lf 4630683653)) (lf 31339638497305) (lf 3375389) (lf 810731500911099928)) (node (node (lf 12013756563) (lf 855781789896425520) (lf 12013756563) (lf 12013756563)) (lf 12101460469257547055112) (lf 3178861) (lf 5235114012)) (node (lf 8412490009117514285188) (lf 7315693605) (lf 139651063988252) (lf 1135001672419328044)) (node (lf 12819161231) (lf 16980549861) (lf 1134999473395925008) (lf 76974940848136))) (node (node (node (lf 22541666230281) (lf 7010528450110397169700) (lf 22541666230281) (lf 22541666230281)) (lf 11585104751532957909018) (lf 3162411) (lf 1143997876692172824)) (node (node (lf 711652314142883974) (lf 846777896961245234) (lf 711652314142883974) (lf 711652314142883974)) (lf 1999044) (lf 3391869) (lf 774706002426953758)) (node (lf 31339370061861) (lf 15638257863) (lf 13086851130) (lf 98961281466420)) (node (lf 1482805) (lf 8523833459) (lf 105557411708944) (lf 1044938476770623496))) (node (node (node (lf 11476885643) (lf 7010591500505180471332) (lf 11476885643) (lf 11476885643)) (lf 4362592287) (lf 3506491) (lf 92364211552284)) (node (node (lf 1279038238836817932) (lf 9003074058645175894072) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1007709) (lf 89620801110032) (lf 1144001175226892318)) (node (lf 1044936279962468488) (lf 1941613) (lf 139651063988302) (lf 1144019866924613690)) (node (lf 134702322573461) (lf 139105067245757) (lf 774702701744455704) (lf 90169349013516)))) (node (node (node (node (lf 1138823) (lf 104463000387596) (lf 1138823) (lf 1138823)) (lf 4362543157) (lf 3195149) (lf 7084306412609045069848)) (node (node (lf 10671480967) (lf 1098971775351783466) (lf 10671480967) (lf 10671480967)) (lf 106115624304824) (lf 3408207) (lf 5234966556)) (node (lf 352291) (lf 1876163) (lf 1144021517937393688) (lf 1144006672785031208)) (node (lf 103915460059277) (lf 2089199) (lf 138546786828304) (lf 882782498349154316))) (node (node (node (lf 13221568645) (lf 7010591491709087449108) (lf 13221568645) (lf 13221568645)) (lf 4362543129) (lf 3490077) (lf 864774695634288664)) (node (node (lf 10182836929063844724740) (lf 855785088431358000) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 5302231115) (lf 3482023) (lf 139646433083420)) (node (lf 10847144904496058220550) (lf 15638241445) (lf 107212987498526) (lf 864785691690139692)) (node (lf 35737416605713) (lf 1135041812513980596) (lf 864785690750451728) (lf 738665108900970504))) (node (node (node (lf 756688309476966532) (lf 828752495148138532) (lf 756688309476966532) (lf 756688309476966532)) (lf 139101174472885) (lf 3309873) (lf 810734797835190300)) (node (node (lf 10330573028832560988180) (lf 1098981675117740082) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 729159) (lf 3539325) (lf 810734798238023710)) (node (lf 57727112224777) (lf 15638257833) (lf 105564055633984) (lf 864790089602433076)) (node (lf 29140480991253) (lf 17114833147) (lf 105557948629008) (lf 78074720927756))) (node (node (node (lf 42333143932939) (lf 1062952877159186468) (lf 42333143932939) (lf 42333143932939)) (lf 8523341883) (lf 3440961) (lf 864785690750451740)) (node (node (lf 1279072873654419468) (lf 15839232108) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 679963) (lf 98959536447504) (lf 9298023791147809767454)) (node (lf 11611234443) (lf 16980484331) (lf 774702701744422928) (lf 139646433083450)) (node (lf 134702591025301) (lf 139105000128700) (lf 83567715778584) (lf 9002776796880513089548)))) (node (node (node (node (lf 1204363) (lf 103363622862862) (lf 1204363) (lf 1204363)) (lf 4362543145) (lf 3277077) (lf 7084324427007554584600)) (node (node (lf 26939175854089) (lf 97867943788586) (lf 26939175854089) (lf 26939175854089)) (lf 1630403) (lf 3359063) (lf 105558217064476)) (node (lf 1400995) (lf 1990891) (lf 105564055535644) (lf 810742494819418156)) (node (lf 846771849111306380) (lf 7852679219) (lf 810734797835190288) (lf 103366441721912))) (node (node (node (lf 11074183301) (lf 104463537258516) (lf 11074183301) (lf 11074183301)) (lf 101716973658265) (lf 3440927) (lf 1143997876692008984)) (node (node (lf 10268876933) (lf 127555966140464) (lf 10268876933) (lf 10268876933)) (lf 12249124504285601153092) (lf 3424633) (lf 756691602709479454)) (node (lf 26940786663461) (lf 16443547845) (lf 107213658619944) (lf 1135001672419442732)) (node (lf 1466419) (lf 206715971502168) (lf 1135001672419213328) (lf 747672308155727880))) (node (node (node (lf 92369178402948) (lf 1098968476816900132) (lf 92369178402948) (lf 92369178402948)) (lf 138551351550132) (lf 3391797) (lf 86866519113756)) (node (node (lf 10268876937) (lf 127555295051826) (lf 10268876937) (lf 10268876937)) (lf 778263) (lf 3441023) (lf 810734799580200990)) (node (lf 128104447402149) (lf 7315742763) (lf 1135014321366990912) (lf 98961147363380)) (node (lf 64325255864357) (lf 17114816747) (lf 1144019866924613648) (lf 9002677717688710758412))) (node (node (node (lf 42334217805837) (lf 104464611000356) (lf 42334217805837) (lf 42334217805837)) (lf 140200686117023) (lf 3375433) (lf 1135001672419213340)) (node (node (lf 10551960982613777399822) (lf 134153170223166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 104576584825608356753915930) (lf 13086818320) (lf 86866653708318)) (node (lf 26941055131685) (lf 15906676909) (lf 83567984181264) (lf 1135012667535720512)) (node (lf 134702322458773) (lf 1720444884832075870) (lf 1143997876691763224) (lf 103363488645132)))) (node (node (node (node (lf 1597587) (lf 846766899831537684) (lf 1597587) (lf 1597587)) (lf 466985) (lf 3424537) (lf 9297933715856727310360)) (node (node (lf 1225005488064790536) (lf 12617859114) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 42336097181701) (lf 3318163) (lf 5100863516)) (node (lf 88253503491431971867082756) (lf 1990819) (lf 13086851100) (lf 810742496161595436)) (node (lf 1062952877763625100) (lf 13724936101522781798452) (lf 86866653331472) (lf 630578717843881992))) (node (node (node (lf 2617368583) (lf 91270471270436) (lf 2617368583) (lf 2617368583)) (lf 105565532782744) (lf 3260709) (lf 9298023787849274884120)) (node (node (lf 1237015) (lf 12751192112) (lf 1237015) (lf 1237015)) (lf 12322920488879339946054) (lf 3539321) (lf 6641602572536254922782)) (node (lf 31339370061863) (lf 7047274535) (lf 107214463926324) (lf 1144008871808450604)) (node (lf 133052988022946) (lf 1693417238545760312) (lf 98961147199504) (lf 1044909887320358920))) (node (node (node (lf 10403029131) (lf 7010564478907416199204) (lf 10403029131) (lf 10403029131)) (lf 1564735) (lf 3506487) (lf 774711497837576220)) (node (node (lf 1946378259) (lf 1098981675520393272) (lf 1946378259) (lf 1946378259)) (lf 16510402710) (lf 107215269134371) (lf 86866250907678)) (node (lf 128105521160329) (lf 16040943819) (lf 139651063988296) (lf 105557948629050)) (node (lf 103916265447603) (lf 1711436586065756252) (lf 138546787237904) (lf 6789140486433576091660))) (node (node (node (lf 11543879818) (lf 1044926379994775590) (lf 11543879818) (lf 11543879818)) (lf 1441187619047669808) (lf 3539273) (lf 98960878764060)) (node (lf 855771350710796430) (lf 6241755165) (lf 89620398440472) (lf 1144001175227056158)) (node (lf 59926403964965) (lf 1957999) (lf 92361661317136) (lf 1144019866924712000)) (node (lf 9002857885867424645268) (lf 140204511772862) (lf 711652307900809240) (lf 6789203536828359393292))))) (node (node (node (node (node (lf 1204357) (lf 1062952875548573708) (lf 1204357) (lf 1204357)) (lf 1396149973103820822) (lf 3293443) (lf 6346436649659320827928)) (node (node (lf 43431850270727) (lf 828755793683021866) (lf 43431850270727) (lf 43431850270727)) (lf 12953575613) (lf 3490125) (lf 105557411708956)) (node (lf 12886196376) (lf 106994141370981130044981282) (lf 864780748853870616) (lf 810740295796162600)) (node (lf 59926403915789) (lf 1958123) (lf 4832067600) (lf 138546787237964))) (node (node (node (lf 9463472261) (lf 846774596413046804) (lf 9463472261) (lf 9463472261)) (lf 3825639465) (lf 3391773) (lf 810731501045317656)) (node (node (lf 1220629) (lf 1062947375842476080) (lf 1220629) (lf 1220629)) (lf 99135754527523827993837576) (lf 3195245) (lf 138546787221532)) (node (lf 8412526037914533249156) (lf 7852564549) (lf 810737553727979550) (lf 1144008871808286764)) (node (lf 130854635782310) (lf 139104664461493) (lf 1144006672784883728) (lf 846754804398145544))) (node (node (node (lf 40133852274697) (lf 9002776810074652622884) (lf 40133852274697) (lf 40133852274697)) (lf 11585104751532957843482) (lf 3244331) (lf 9372080980121890029592)) (node (node (lf 1253401) (lf 8707691962986127622194) (lf 1253401) (lf 1253401)) (lf 1605780) (lf 3416479) (lf 774706002561171486)) (node (lf 26940786647049) (lf 15638257831) (lf 13086867514) (lf 1135006070465839156)) (node (lf 31339638579237) (lf 8523833451) (lf 5100748816) (lf 12617580552))) (node (node (node (lf 13624500363) (lf 8707691955289546227748) (lf 13624500363) (lf 13624500363)) (lf 8523358271) (lf 3350935) (lf 1144006672784883740)) (node (node (lf 10478164980977407000588) (lf 129754720993336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 761883) (lf 107212987154448) (lf 864777994706092062)) (node (lf 1044936279962452104) (lf 68726792233005) (lf 1144052856904466556) (lf 138546787221562)) (node (lf 103916265447573) (lf 139105067180221) (lf 810731499300290584) (lf 6789167508031340363788)))) (node (node (node (node (lf 1204359) (lf 127552744914956) (lf 1204359) (lf 1204359)) (lf 3825639465) (lf 3440913) (lf 9297915701458217795608)) (node (node (lf 86871016292486) (lf 11408900138) (lf 86871016292486) (lf 86871016292486)) (lf 1597507) (lf 3440975) (lf 138546787074076)) (node (lf 417827) (lf 1876131) (lf 107212987154460) (lf 864783492532666408)) (node (lf 130304812884139) (lf 1958125) (lf 139646432673808) (lf 9395920908))) (node (node (node (lf 10000375941) (lf 101165002326036) (lf 10000375941) (lf 10000375941)) (lf 3825541145) (lf 3522845) (lf 83567984459800)) (node (node (lf 10182836931262867980292) (lf 1098979471933243440) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 15772246155) (lf 3309941) (lf 1144052852273938460)) (node (lf 15503532199) (lf 16443613413) (lf 89620801503262) (lf 9298023798844391161900)) (node (lf 35737416572945) (lf 17114783987) (lf 94562832187408) (lf 846766899026231304))) (node (node (node (lf 83572078723204) (lf 103365099257892) (lf 83572078723204) (lf 83572078723204)) (lf 139101174472877) (lf 3195187) (lf 86865311154204)) (node (node (lf 10330573028832560988168) (lf 12617924658) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 729111) (lf 3359103) (lf 7084360459103108497438)) (node (lf 31339370061833) (lf 15638241449) (lf 107215269232704) (lf 864790089736650804)) (node (lf 64324987412517) (lf 16980599027) (lf 105558217064464) (lf 666609713886167052))) (node (node (node (lf 24740957921293) (lf 1098981674178215972) (lf 24740957921293) (lf 24740957921293)) (lf 69823216705567) (lf 3506497) (lf 94562832187420)) (node (node (lf 1302559) (lf 15973449838) (lf 1302559) (lf 1302559)) (lf 1007691) (lf 13086703632) (lf 9371810767442782191646)) (node (lf 15772000427) (lf 15906726061) (lf 810731499300257808) (lf 1144052852273938490)) (node (lf 103915996881045) (lf 139105000063164) (lf 83567984214040) (lf 93467883945996)))) (node (node (node (node (lf 1335435) (lf 9529851918) (lf 1335435) (lf 1335435)) (lf 4362543129) (lf 3293461) (lf 774702703623634968)) (node (node (lf 26939175837705) (lf 7010591503803715354666) (lf 26939175837705) (lf 26939175837705)) (lf 1663171) (lf 3424599) (lf 105558351282204)) (node (lf 1466531) (lf 1925315) (lf 107215269134364) (lf 7084360466799689891884)) (node (lf 1062952877763674276) (lf 16443662515) (lf 86865311154192) (lf 1540179))) (node (node (node (lf 13221666949) (lf 134150351650836) (lf 13221666949) (lf 13221666949)) (lf 106115288604825) (lf 3473695) (lf 864774696171208728)) (node (node (lf 12147957909) (lf 129754989428784) (lf 12147957909) (lf 12147957909)) (lf 12249052438445024641036) (lf 3449251) (lf 7084306415907579953182)) (node (lf 31338833174565) (lf 16443547813) (lf 864785690750451747) (lf 1144008871808401452)) (node (lf 3959857203) (lf 206715971371064) (lf 1144008871808172048) (lf 8560036922513145774088))) (node (node (node (lf 5033271307) (lf 11006246948) (lf 5033271307) (lf 5033271307)) (lf 138551351550124) (lf 3359031) (lf 86866653331484)) (node (node (lf 12416393365) (lf 9003074055346641010738) (lf 12416393365) (lf 12416393365)) (lf 581655) (lf 3473791) (lf 9297969747952281223198)) (node (lf 128105521160359) (lf 7449960491) (lf 1144021520621748288) (lf 98961281581108)) (node (lf 64325255864341) (lf 1144052860663513322) (lf 138546787188752) (lf 81373255860236))) (node (node (node (lf 81000834017446539126980612) (lf 9003074047650059616292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 17114325151) (lf 3408201) (lf 1144008871808172060)) (node (lf 10551960982613777367054) (lf 2056347) (lf 13086851088) (lf 1134993975838081054)) (node (lf 26941055131661) (lf 16980484269) (lf 1134990677302771728) (lf 1144019866924679232)) (node (lf 6936804533563976614036) (lf 1720444884831944766) (lf 6198817661073102192664) (lf 855760899175481356)))) (node (node (node (node (lf 7158066364012550996100) (lf 7010501419716539875348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 466969) (lf 3473689) (lf 9371720692151699734552)) (node (node (lf 3422724115) (lf 104465013653546) (lf 3422724115) (lf 3422724115)) (lf 125357547602052) (lf 3514795) (lf 5235081244)) (node (lf 99517413531813) (lf 8929278100447367282850) (lf 13086867484) (lf 9371756731943835041836)) (node (lf 12819194023) (lf 16980549875) (lf 1134993975837704208) (lf 6567671468958578475016))) (node (node (node (lf 10134560903) (lf 6567806592340562624548) (lf 10134560903) (lf 10134560903)) (lf 34638576115755) (lf 3211559) (lf 9371810764144247308312)) (node (node (lf 2080579607) (lf 1099008059235991600) (lf 2080579607) (lf 2080579607)) (lf 12322848423038629232654) (lf 3187075) (lf 774706001218994206)) (node (lf 26940786663433) (lf 7449927719) (lf 107214463942708) (lf 864790088797077556)) (node (lf 1089970077883973778) (lf 2056315) (lf 98961281417232) (lf 9127198728))) (node (node (node (lf 11476770955) (lf 8707664933691781955620) (lf 11476770955) (lf 11476770955)) (lf 4362592315) (lf 3522871) (lf 92362869375004)) (node (node (lf 3959660571) (lf 12617973816) (lf 3959660571) (lf 3959660571)) (lf 729161) (lf 107212584452112) (lf 86866519343134)) (node (lf 828755251310133384) (lf 16846250155) (lf 138551552344140) (lf 105558217064506)) (node (lf 103915996995733) (lf 1711436586065690716) (lf 1144052852273938448) (lf 846766899294666764))) (node (node (node (lf 94567463469188) (lf 11140464678) (lf 94567463469188) (lf 94567463469188)) (lf 175926223028280) (lf 3375437) (lf 98961147199516)) (node (lf 12953313433) (lf 8389369885) (lf 107212584484888) (lf 9372080983420424912926)) (node (lf 59926403964941) (lf 69826438324303) (lf 94560953008144) (lf 1135012667535769664)) (node (lf 4228325427) (lf 140204511707326) (lf 711652308840333336) (lf 9002812825677532119052))))))
set_option maxRecDepth 524288 in
private def p15004 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13444be44c585fe253a25dc0db09b112e62658487893e121a23bc2a112260a9423b8480854f0f0417f83dc8097012c153447b929a032a210c0bf13150a9e171822f069613141dd82d7097212ec256849f08f6108415380cb0e670a64390c0a7058d1316171822f00960d2c4c680ce88f30f0417f839b076e12cc26384c507b911d625983b488e70c1405f80f288b70f441e7831e885f12dc23c42a986e60aa2209c473085d012602481070e4e107404d80490456104c029807d12b6187c39b85b71336012c0d7879c8827107430987210096014c2d5807d12ca1c8a154c36d063d0a0e06d88fa8093026c20e80490e42040411580df0d8616bc399830504c2254a024c04901361074080841301b60c14115834b05be263c14181af0b5616cc1508955018610c421a84d1096e11d422d82a9027e08224c7c3cd132d1ec61e6893e8e4f0f3448b44a983ce094a1d0c3a1074e0e22024c41d0136012439b87210456256a024c41d01361c9c0808413060a08ac02483c9095101262db873d035e022402447278e4e263c115834b05be09a43d881af0b5524e61dd89390961263e08086be922f0e3448b496580e21e9224ec3c912c9122e1e4826d126d026e20e809b0c2a08bc17185ad0182263c20f84ad08f6127204dc1010d82122c20e40498092026a4c9c3490771245e13b83fe881f24542354283922e0a0a04dc993013611e425b840e92a706bc044895304f926364c684208917122c2d6498185fa2602245c305093a1ca4396872b08ea022415082ad09a2122a24ec72913261cb2203c95f04110006000849d080d26861d4896a933f02fc066499d808a033a4cdc5b7133301c439d48fb860a09c447d4427898e109c075499784ba25ca363c34b043a0eea23ec0a700d2039a209c6c1083a164c0d786c30d8e1b14024899300e211f404e84730825122e24582be81a3134424540cb81a20b3c065499585e60b94074499386960b7c02482a105512646133827e931f033c0258728931b127c25d83ba93170f0c4c14959860a25624c4c3b712f725ec26244af84c202fc13f84af1245261e492846a930b0bfc0558967129603324c1c26f12130c0c484497f85c625fa4c0c07101cd25fe0668423076d25f621280ea92f7131c2594979885a127c265492f87860e6c1ee4909921203ca254c263125d11662548280848b081c122845908c7131c231445789a2115a4bbc93509611256268849505b124f61d783b1063d24c613284c189822552380c1b5040d1ac617989308cbb0e641db447188e611c2303c4d7092312b4248441d8cba1c0408186b1020a181c10f80c301b60c1420e84b7086a24f24b1c047019d1c0e1d483ec8e031c0c10c865d12c6040411e8700883b0b8c25a841d12eb0edc0668705873225a2380c70304321c0412f895b11c609dc3824973871a0ffa4b8c21904fd1366182827109b124f649e88fa9203084c480496f843223da4b2c30312c925b612f827e92d702dc1644969814e0b224b3c0ab01d1259613683f689b30f0426c88fa92c723dc358443b88e610ea4b0c27111d5257e25b845a92bb12dc20e493989a224e226cc4d91261256e1e4892c92b31304079492d84ce133e4968932895312a4267495787aa0f4c18f49558186248a4a9c46f087203d24a8c0c10199253e06f80e8929b03a44a5c9150835114606d80bf08a203ca4a4c90d0199251e05f892280ab0e34200405380a6000c02a4945886213442348280928701c44044941836e233a49fc38d07f524f6135870092770f0c1ee4389870a0e2418f49398606133c1fb4937836e241a22fc47308bd24d626884ce92670c0c13383f692630c0c13883f6923b09a448e4921924210b2497c3f7125b133c268892b88d209fa494c0e10786249e18280c3036e09ac1228463098e10cc0794925898e1312491c30504c203840794921893e132c1ee4477898e11da48fc4c5098e134a48ec3030782129c26284c709a60fda48dc39907b9245e23788fd0873127c21c4915898e109a47bc2651206130613f84af886212a62688468894f0f041ee44a581b6240c228c0e908621344212444b845a0b8c0674191822a0642223c02f00fd10f60b7831e884712ec24f8420831b045402f818d02e106461ac805f032205c2040c3e9065e0dea03ec07d000a02020e0c1170381079619a83ac8383028c0f281c080b301640b54415882a12a421e440b814606ea204c11711ed0dbe1b7831e8807111c2018914873b102c21140af873a02bc20484ae86d30da40d8844b094d1036206844b8982112a220c111122d100e2018440889f04442524405880a114220bc29300720ce414f44098812105a21fc43f0982113a0e0c3970381246608880390672049225fc36100ce05c2252c337072e07040038128888b111425f84a4922f06ec0de8007061604a248ac10d007a04b219ec4d1086100ee01d833d02591ec61dd8283096a12dc236435d828204d43d841c3822e070a1adc35d06b60be2489c2ad056d0fe616e83f905f12446082865085ab0b541fb490f819e243621884d10831242e18280e1079203d4484c3f709b310e424f84d8920f037c122406580ca05c2482c22304fd240e18280db11f924060db820691ff0b8c10f83b691fb099447dc0c301e5017602e806105f123e618c8309006a04a247bc0a3037d) (q (ReplayFast.packedGroup 6 0x1742234877915622c40e581c9038e230c412894910ad211e423887702f221523f1c7e310ee061442a487990ae1f940c28878913f22640e388489127019417c4885913e20e645e817502f205dc43a88f3032620320a1c143107120fe41f8885114e05d442f488582f205f4425483f912622140c1883e85cf0174017807881db232446d83b311a9039607282e701d91d5e1b983a507d51d561ff84010c4f0ec44ab45bf80be01ea25bc0950f990c7603e8808807300d401c82c6861f0c3c004831d01760eb4164448187de12dc1f642b5893625744ba40e7820608dc11880e7014e0b1c14c82b50b2a19342fd82e30da21b4c4ee86d4856b08c415a80e113e90ad61058231046e039c05382c705320b2419a828b13e610cc24086270b0216f420b829f0b7e0bf415682b7056a00cc03a8365033a16a2313c43512ba10cc24080c30eaa0b7c17489630c4d0ba621b8491086a0c1417447558cfa1d543ab89f780e20bf448949dd808e01c417e847681cf040c11b82310416039a174c08905420b6415ec2e9057d039e07389f70ade179c06d8625057a27724fbc0c305c6033420c833d082227cc4fac0db0cf127ce20880c301e21d1404485b881cf165432685fb01820b8c36886d30daa033403882fd06020a8420c841b092a245417680e6857b10cc03882fd057927c617180cc92eb0b8c4ba49ef93de0e5c20483ad066a0b1a4f7c2c9058a028c01b80ba93db0b8c4d8c41101c210d41a1849b014e26c24f5c38d08020ffc1d882c705920cd44ab49e9800601ea017c02f00660b1a25bc3cd06da12da4f3c93d0801064e018819293cb117431a49e38516233a4f0c02700f5277e1cc897e93a70ddc1f7445d93a6117420849dd882218824edc0db0685122e245846309a612724ecc38d0725275e03882fd01d5096e171825a93a7030c4e949d585620be222ec43908b9274e13589008fdb1fb43fc817b111927461b383de888b0e6c22249cf84d61b624e4c9c913a2273c44449d182ea06043f449cf82f61fd24e4c84f1392210a4e6c1750306226a4e5c17d116d27260bb87de8fdb05d40c087ec929300d41a2c33702510d0e05f894908e50b761a2834305b9262647888cf039e21c20c9c333032604a24bdc0c11201136e4bd84a688bf117c26d4977818225fa497c977093911164c4892e874f037c17f80ea86d70e9c1f8432386aa0c8c1b584450219271e06f80ea936f02ac4db422f845e011406549c5867a0a0a486c90d0821270e002804e93830ecc40749bf85ea10924dec90d050526ee018807893730a8433949b7842203324cec22f133926d622b841893670a5c17c49a786b20dea488c33d082123f622e895f08721ac626a86b08e5f00c4094472d893623fa395c08901e11ca60a388b08e2f0e6c47f46c185920b141f580b50cdb0cc414f461581b603ca303c0c312f916b6044898e88770f0c17a4427892610ec07a4001800204042d686c10cda036c39582fd00e21ca4213872c8a73109419e80d1083f107c078448d8912104c0754427855a022415082bf084e123229bc43b09790ef610983bc889b084c1db436d86e60db2046c2ad05e9022e15084b4803f022c046801e883f0b5c15f441184d6038447e41618082058215ec91501cd096e0238990836301c44d3411d85320ada06ec08906b9027608e86070579026e4ae848e800316b404d81330c2a14e429b8729008e0b8404e866d0e561cb403882fd08ee0a6414e8911058a0ea438b82290196106c20f89150822039c06e8000813b1cbc33682ff0c2a16b4394804705c21cb4395807108ee0a64162807d058e02740f98808813b18542d68729008e096c4d587a281330b5c06740018132027404380850362000422649b18cba0b224d7c2b9135b121421549ab8946013c00780ba9353124421b49a785fa245424080e7134b0bc415b48fb867a24d4358c6b111f511e6171822908f1268e014804e8943005405d448f886a123c25044239322108c47f499b87920fd24cbc21f07752646060821f019d263e15082be931b0f9c17c498b843e03324c1c3c107e9259e19a829e92ab0bc415f4911814e02ac16483a90e2d1266000849892170cac14f473785fe24ea268c039067204a2263c3cd07f512de39b83fa896b0ab408e44ad858a0b2405c829e895700dc14f44a3805200b416344a186022552228c30508a110860708420893f08644c843f785fe259a1aec26f121501660858058837304fc1ae403b828600ea0b5c101122103d618280f4821f043c0dc412d821604b2086c10d02d50afe18082be87eb0c0c1fb40f9860a03e2078c30501e103de18280f6857b0c0c1fa411d86020af2084c109023910b624f842c890b12b42424411895a104216cc4b705b1126e25b84b4892f131c24b4481898e120222ac4c708a90bd626882f488c31344230446788ce12aa183c4a1060d1266251830685eb126417a449789360bd216cc49705b125f61e480e1130523f606180f3860a03ca227c30511f9102e1e68972822f045c20541e383c6113a094c1110251049e088812680cb0454032412582220492098c11302610ac614b82b0853f0a4c14f4171822a05c20dfc117037d06ee08b81ba837b045c0de44bf822a12fa4aac0f105e20afa4a9c0c104111cde1d2839f07110db61b6893c8997118c21944318862) (ReplayFast.packedGroup 6 0x252e06d808901e1224e25f835911252426126866d8752287c16283f1017219b2381c5f90e061b2c35f88d78182127415a84d48e0717e420583cd050e0a2438183ed0d7e1af41cf81b7042206f4462486d838e235a07cc0c304d60b7c04480e105d203e21adc113022a06a2158c35b0561218e4eb894b04b5210e42189cd13762222421c84f10da05e4421485b8186036c484437386e6072c0ea885a86e7218c0e788c486d70dcc1b54a45841a23da0abc157026112be06f83a7048e01a425749078786241a1fac46309a60fd2521c3c1125b08644964a41878220c2110c221015628fe133844a947b08644b6498b823e23360b4819890df03044c54831842e24b2267c22d099d209e116895a903b245450d44038946259a02cc40300b10146006800500a10bde17b881d10de074442d42f785ee209c0e7883085ef07640e688cc815b027c05640fd85ee03f251dc21712d9254610b895092c70b844b1427584ea102a51cc0c301c20f240db8244883f034419e80db083d246e17e82c9058a029c14c82b701c920ae41581d3039a2322415c82f038e20aa09cc139028e21fa050c0a101c51f7e48d82c8824f00ac1968126872f0e5c0de403583ea00d23d5c7ab0fbd0d7e1af817091bb233443781c711b928de171822d076d24ee17f8915124a1314382893a946b109426184c50e0a1cda3d5ca350f5606044034a35830e060c3fa47df90da1f7c3d54a33879a0fb218fc31f072528c6055845091d30f341f54837906e23a40e9887a945f277411c40f384ca030c06d80f2945b24f43d8492b84ca24aa4b9c27312e50ad610f82b490ef071443b4a2b926a266a514c0c3121111a607b84688fbf06143ef495587820f7a07bc0d1067a022407b80f505ae2552513c0a713bd107e1568089083d275607189d4944b087c15a86b094430b8c06d826b068511ce2f5869b017e25f4343444b899e288413f444388ce110a202c26104d21a42151c22d017e0b7c182840504d22424258841908e60bac1dd844b054610d2511c0c304ca03da510c46b122a26524acc0db12b1287e1d482c8943b029c1a143b585be0ed2198c331065e0b12226c39b089912664a5899e853b0a7424c490f85fe0d9c50d897907bd1b1e1ac806481e302fc48780f08997132c123440f85be1b1a140c281081e03aa22cc45910f9130610c84c094370bf403a80ea943301bc07549ad805e01ea4a2ca170bd103ce4a280f2856f0ab44d682b6942f086449848bf878622fc1ee430f80360c3a0f2c2c703ca0b2250ac97901d514e604482ad0a7203aa249c413092527461db84bd08e209fa40bc7fb0f7e024440b499785f624ea213c22312b50f8e04484270b590d861b082b085a7022415682fb060a038413083c301ea0b4421982d3092d0aee1f182ba8b5b0ab42d648ff823e08f2151c2a305b110fe017896685a30c141568089114203c4168849708650f8e14c83990589081e39f897d0ea5043e17d89d0807708b424d895d12be265c47f83e30896081c1048395013e043c21f803a89030f3424040cd85c611a423684570936257410388ff03a20332257c16903290c6e15680d105ea0b4425a4317845a12ba186c30d06360eb20dcc31b062e0a5c0dc4035806a049a4b3c2c912ce0b1a509c4a3053d284625f82f8941f0d640b84a0d822204540ca453791fe14dc2084a0b86120c541d6410b84e2042a504c0bf0e5507de18281f6940f0ccc094472d866e049a1a0c72d099107f61038209021e0d040fe46b1886a1ac2486c90d13d928161e683ee94070a844504a01851623a24ffc83b00a927461e189d082c324bc08f8161009d27f61398054933709bc4cd49fb86ce01cc15c49f984e60a324d4c3370759033e17180cf0776010c1a48164930f02fc4be492b84ce097c37248bf930e0a02450c2ad011203c44d482be887709a421d8405867a24d4202488d835a0a12423c26912b20bcc267443b845a24aa202c26907ea0bcc239434f869a0d3c4ab4311908e0c440c1817511410c4645f817d11190c1e184831106a107f6202830683ef038421d41c383fa07dc1cb81c293eb0c0c49a849505d60fd24f9c9f313f1249e0708926936f03044db49ed85c62672211c2e3084524be118892e939700a44fa49bb82ea272a4cbc2e3132d264617189908313017c0c4494983ea252243ec3c904c60fd241dc3b1075e255c1c483fe8f7b0b4c17a47b784e6102a1ebc29306360c3416382c5016e0eb20dcc3d705f104ee09d87bd037220ec0a387b690a70ddc12883f08f7b04ec3de8853027221f2497c11f02cd0f8e11689f0848701bc03886c48483090c179824087b70f6c17283e28f6b09ac10f89ec870f0b8c4978996863f0e2c1c3831e821709ac2e5403b821600ea1a3c32d02b600ac092415982b226ea098c347026110363da840d0ddd26ee1a3804102611ed6138826d0db510361358764821b0d5c08641b3882e0a7c016816680ef06cc20680768f571fd44278187116d06260c489ba82870cc419a83f0827704ec0a4814102a21eaa09dc143029a04ec3da47ad93f622e20a1c1430f5927ee4388181101127e62d5866b00e21c8a4fac0d5009927ce4f9807500de171a4f9c58300e61a2a4eec0e70475225e4328175112d064e0ba817902ee216446381930ff922ae45e81ff115525d610f862091ab))) (q (q (ReplayFast.packedGroup 6 0x56c00c8013011e13bc04484ef0016006403d80c50f9906e604281b9052a141414981030a8608b413a82c7058a00740f981ed11bd0b0e16381ed05890a5e1638a2705890a5608081b88457030424a41f5858a07d4163401d8526002c00e80bb061a0b2a0dcc0850a55031628980710a89021e1d48852810b021408280850206006400e80e305260a5c14a8013058e0b14526827503da07cc0dc828d018a0fe2042c08502b60b0c04382a10016006400984e300f61474156822b0a4a21f426b84910b5a0afc28780830202013c27f8817008e024c3d2422b8a3e138c1498013058e0b141eb8a4d134613fc0f980470f8d021e115800b003201ec180829305be021c15682fd0a3e0b1c1eb80a7129e10a44ae831b12a2137a18dc2fd129e109406f807106fe0c6c2854275852609d2043c29304c6157c0438275858a0ea45264263947a24ec235422b8016006403d80df04ea0e0427b85610792098c43e842712b61164269853d045606b423185350a76262c123438187021c0c27d438185fa037c14989d7083e109449a887d0a660b1c053837f020214321bfc22d008e11ea13ac381055a0d94005801900f6037c180837f04ea0f761ec8377009109d617e80df04ea0f7427d856700e2275c18d842487bb0bf406f887d09a6245449289d707be13e21c0c7030ac10dfe15682fd143601d44d742c3810a056c28c80df09ea0b0c2ae887d09a624544eb85588587146427a80df0602002c00c855900f60ab417e89d700e2107c212842b0a5a121415c83650636156c08082c286370f0c3c782f4858723a4526429b913a22e40bc88ec810b021428b829b0a3e1552042c4f302b6155c1e4851701be0212160c2c712920b1214ec39908450a6e1e1829305fe0b1c16280a707322484262428f87ba249423a4087879a04044d940858a960a8428b84dd06020a4c147800b0032153c03d82ad00e20bf416380a713021094068831b05ea0afc1c0837f05820b0c3c68085010e0a6c14e451f879a1c9c4d94509842206dc46344518b52214442281770fc10dce1b988dc85a302fc168427587920f0c2b3415b8a8e09d4284815b0aa216ac1718a47147909d6080815b0aa2147c4b7853082b7151c0ad853f04ea158c28f82ff020614c413584510a1202dc14982c688a316ac228427584ea1edc2b24275820a1424171821f0a8e09b428f85ab13b6040c298415b8a8e07140ad830d0b69056e22e853104ea056a2dac2930589056e2da8564824f056c09345b58916147a2d5c2930e4116a62d4818102f6222a2d4c7f702ea1faa2b6c047015608a423d439585c608a41ca44998932039224fc22704521842249c07500de176a1b7c37506dd117e0498818889f0ab417a842513ad0ad63f987dd02ea1f9a0dfc14510fd026e136845f0939012602485b50136040c08080010432073415a80df12da11ac48a89d7037e186215ac2190c26030415a8399075225fc0558714856b030415a842912d227cc07241cd8206000408082190ada16ac0dfc0c112da0ad4236403b8182209c133803b093d026e2da804901de026c35f800081eb099c060896313ea106204dc1010bca0b8c060844f0cde19dc3928267083226e44fa40498b6a012407a81050cea026c2d4845d0b55026e08286750136036c06181bf0e321c6c501871c837f04140618675013606fc06d861b0c32280c30b409b8bca19a4108866f013619ca0dfc0db018602ac15a843508521cac4c0873881eb01240df800101ea1ce4218867281eb03d433785750e6103d60448a23086e124413285ad01ea19c20dfc04914a215fa01dc46d043200ea024c5b50d7e00042c9864b020e012403e82430432201406b82350fae1af41648967073e124c00381bf0fca073440046bf820a1afa392c5e504b615fa364c5b7133219da33ac909020d1876111844a8b6b16d452986c90cea1874060821f0e4a104439a843488bf117c4bd4a538b6a040c00086750c3a087c52a846d14a5295633a861d043e030439ac95d12c61cd2529c96d0e4919d633a81010d920414528c96f0001293e01b890a944b02fc5124209818623f4104492d873225aa381c3c912591afe08187030d910ba617482d905da1caa19bc0db066e260204dc089054202fc04d8962892700e41a2435b86b6288a227c72704f6041a218c2fd00e2036c218844e81eb03d436186bf0d8a0a8406f82ad13ae124c15f40f581b603dc07a842513ae1cc416f835b81860ba2008c011002e023c1ad4a4d803a002c05d896694970a0c5058432870b0e141b148e9875223a2505c91513ad0d0e0708342933b03044ce4439887210424d9c019003a038c4d9431386260d42381c1030e0515d617e841e872b036c05f898481a70b7c174403f807e034c02641d183a201cc03a856883a315d403785ee819b16041cd858c815f0fa4505837a813f05cc03e4025804a027c1ca81d1015d00ee066803a949301bc4024a4788da25744a840cd818203324fdc6a9148e27ec3214a4781820ad42368a3d0ed127ee080896f0df1248e06082b485ab134c21983c905aa248a466c24706ca23324e6c2ad13f526ee068808a87b712e41ef42bb8856104c24284cd07be0f6c17782ba803f02e400f4979801a01ea059c0a701c9007e059801e8a7325e4153441f81b601c429c4337883e109201ac3370069) (ReplayFast.packedGroup 6 0x4a410a885110e6061446a83aa842b071c452818311a107f6112881a8327239c0c18868825304a410a88288253071c0e4881e810b0c3c1458287049e093433b8691010a04a40fe85f50d0a06dc1fc8211032622420fec24d061e1a1434880ff0313117432d4129849a045c1a282c8810b0934127808501db06f40dd8315002a05c2042c345049a0c3c342869105160a1c12781fd085e03b40b8841f0d0a1a4433b88f9031206dc1fc83f7030a02143fe81d70ffd03b63428691000a10e4094832d036e03b221cc41f0d0910be0fe824f049a0c3c342869105160a1c5078005140e107a0fec24f097e0d14126830f0d0a19dc145811905ea060c16581fd13190b2e16588c7039e23921a2c24d061e1a14348824f0cee0a2c14383e9068a10bc0c1839707ed10be342869105160a1c1cb83f8868b0934127828705160c3c1f486850d2219dc1cb8213036e0fdc1fc841f030a0d1401887fc87f306dc45283f911450fde0db88d10a120fda20fc1b710b221741fcc21107ef09ac2fa80ff0cb5078e412887703a6075c42b81e311850f6e11480ab05c612621d5c80b03061f821c2c879030606044084373838a08cc073805286c301c42168487134a275a19bc80110c205ec44a4327838e072c43d430f850e102a032c06514210bd617a830f1152071c42a430f83aa072c42542f5915e21340e788a2854b0b1425582c881330b84217895d01320a92178c21f0432183215cc2f105e60f6c15c42ed87560b2211fc2e3045211120d3c23f113d044e06f82ff142a1cda074c113022a069a06bc4c501d210a2011c21f11bd00761e680d7003a008c187832681d3257414940d7820a008a065c8690392218203bc0050941015e1c2837280470f3412a836100ae032c06f82ff00460f4c1df80d701d201dc2e785cd0ba215cc16f8301055a08a41fb89850f7a109203bc36100ae032c06f82ff00460bb403b863b0ada1dca176c7710ada18e203bc301079a09541b080570196037c17f83bf00ed03a617f86230e9e1d2c18081e5014e26ac3a685bb01d20ab402384250f160bd206bc2ff0202035c3a6874f0b76107c36740d78202037c17f83d3079a0efc49486eb0dd2166418082ad00e2275c21281e512360bd420480d713521e443c981c70f29032e02b836105fe008c17687610196040436d85c5083e1d7a065c2ed00460d8439f80570ec20c043ae82a105be0bfc31680ab0452171402380ca85db015c1b0833705fe0fe40558229072a0b8c08185970dba1b8402383010542032e23d80cb05da08ac20c43f985fe04141fc85710c62107c317432787aa09cc1c6832688570414310433786c20f4c1e6810303ca1b342dc8745014e0cdc3a143f9820617f21b0c3f906c2015c08181050bc2179c49485e887f30f341e983f9081207921fcc0230cf61a1c1e6825512810e1606b82f686c30d8433c80230cf6040c32680e105c6087c13583d3079a28740f2436186c2040c1c243d7940223c21c2c36104520e1432783d3079a079420481b705650e76471828b11d50e161e683d303ca029c02b822905c6267c1ce84bd08990d86063802307a60f3412a868704520d82100c0a712fd015602a831b1075015e10083cd0d1e008c34c80570206117432c420184020e1407f805700460f343b181b707a606f412a820103ca084c06b88c4870b0f34011805704020e140828763077e249a1c2c3cd020a1bb2195c21311910c9e4f3831b86620e4c1958329058908061938057063602ac1e683bf05c608a41c280db017e267c20c833d04021cac00985c8870b0b8c1e686e30b3e037c4db841b122a275c37b43278636015c01183cd020609541e6876307a606f4186c21106190c6e02b8023079a18f418d81030c050c6e1e68633077e09ac18d89368567278c464421583a62172100c76b124e1bea0d2c22913e1015e01183cd0ea2015c079c1030dad015e1e680230ea204141e685c10eb218a402380570e8e0f4c0f28a2f043e26ac13587c080af0f3401182730ea1008e1e6832700461a0c02b827712de1b5a02bc3cd064e008c3a3827b04aa015a03bc2ad13ae1e5c4df4023804604041fc405784be23aa011c327070a10ac02b8327079a09ec12a80230cf208641eb402387a606f446787990f2e0efc01180db05fe23dc0798903040210cc4418915034a117c0754057879a09ec12a83270f321e5c1df864d0d9a0bfc06f85950daa113c369402381b60bfc47b80f31206129410a8433122a249424b80eb07be015c1598023030a01da215c3cd04f6095447543f9879a0e0613d825504320e021ebc25f126223ac13b864c870b097c13286cc864f0f3413d825507a6088c46f8357064d0e0611c88de86ff0404324436183ca1024186c23906190d5e06b81e4864f0f34106827b04aa237c13d8238863710e4232430d836e2312086c357021a0cec2248467070505fe45b87f502fe222201ac417006a0b12165c1d510d90ad64fd877c852b0ad414a884d02ee210214ac18102f6221a149c2e310dd09d617d89cc804b0c9c012424587aa0e120fec18f0d8d019e033836083db0b5c0fe41b980e20bec48a892513ae039417980a70fbd056e06d8a18818b06143ee408186b20202042c7d30faa072c3e840198bde18bc2458642802706dc13580e10186084451882e50489002e0dc808501de)) (q (ReplayFast.packedGroup 6 0x65a0bec91f1335016e02d89e9011d05ee001897882f325744ce417781be286a0b3c1f908fa066a02cc213036e24dc4808241040a0bbc1e582d700b20afa0a7c06f035a0a020a2c01d12e504de11a8166819f087c0674129878612ba08dc089017e0c1417082a101ff0ba424740ed937a2642075c0ab0182097c071c901136a0692065c0df0786243a01ac035082e07d201ac039006a1cb416440c586160c4a042c8b9010a227205ac0c5016a056406588b1026a2202065c137037d03164348857029e04f43d98159107902ee05a886910ae053c3d940b5816a1f0c0a287be816b052c39440b180be06441af83ee814b0f3c1cf83ec810b05dc404406982fe01a40428177100d021644d8069830a05e43f440658156010617189da801f093c126800f002b1344160400f849e0f640248041002a0214034800f061e0a1c126812900ca1d2408180df0db21044219891501d60b9441c83f8810b061c0c0808480cb04a403280df002a0a1c12683c9110a05a41fa8246810b0054143824f08a2073c051406580ca003c126821f08550056126830f001e0054032826d04e21b3407f897480f30294071404180f201041f48857111e05ec0c687fa80f301041f3824f112501060208857111e05f44604041849e019412680ed050e22aa00ac7490206273a007c00f049a045c126800f05160e5c0e4400f801e010400a828b050e0214058883f068a0cda007c041002a003c099828b050e093c13d83d910ee02c443082b3112a075446d83e900f20d5419283688163069c43a81a7038e0e72042c82b0196208203cc8e7038e2362020c0150516093c12680ed036e0caa00ac129002a02ac05380410516093c08282c90ae20f941f4806f05ce076200ac10300820c3c03c81050bfa18d42b8806f002a039203cc22900cb064c020c24f07b20122007c24f049a003c020841d0e0e0414305821103250106082800f00820934310824f0e2a086c0c940418516093c02081d703810106082800f0516093c0328145026a051c08d866b0c2602ac44087c3105e01044e540658516093c03281bb0c2501960d58571044a064a00ac9c50849003e187824f049a019403c800f0e3e1c240d585c2801f0194042830f0516093c0078015020a184405580bb042201f43e94015801e01e400a811b0516093c164822707ca0fa443382e70189005600a80ff001e01941878287049e1b2c135830880530b741a84015801e01e4032824f07b20124042830f051606ac08d8579015607f2007c24f05160c3c0328079005202c400780151396072c05a81e30b6d02c60148065061e02c424f824f083a00a403c8065010a0c3c14580150176074a05ac28b0396089c145811b030a0c9c4334029849a00a403c8065010a0c3c145824f016a02ec0f184930b6d078e04b87b3028a1f0a05dc5a700de107205ac24d005201e41458249039602ec032830f049e107403c828b016a127c0e9c7dd064e060c40140bb820a02ea0e5c1cb0fba051c3d041cb828a053c3cd407980ca0214187828b049e074c0e54015802a001c03c41d78236083c42641c1883a215c43b88b103c607041fb41d380fa074c24986c883a71f643f981c703aa074c3f887f903821f3a0e5c10500ca09341878085049e18ac38485c3008a1c7c037807d00a61e720c3c287049e1f8422881cf083d0196143806504da21d2032c24f07b201240c3806507d206361a282c880cb061c1f3828b049e01944498295028a223c0bd87fa80cb01941e48287049a040c359826f08a205a41fc418780ca0a2c126818d04de075c12481cb028a23040c387fa8493093c03e41cb82061aca0c6c287049e063403e80a2831b107c0c388ba81470eac3fb406587920c5405380a3031a0fa40e0806503960b2c0e3883f02d20922165c28b03ad092606f824908ca10b40728181030e229a0e5c315031a0fa41f280a3049e235443c418d8596215c16583150146064c12683d707d60f3c1e8840905ea072c42f883f030a06343ed42f5862206343f142cb862a028c0c981d5059610bc1f542cb851609341e782cb0812060c17a442f849e0f9c44983450fd90f5e1f380a3062a093c44983450fca215c0bb8848868b0f9c12788d4864f0f9c19342cb849a0f3c1f3840905950c9e145824f1126235414a41938516093c43488b102ea064c44c81cf87ce224a051c3150516093c126841d068a0c9c1eb88691162073c0a388c90f86028c0144327864e0fdc42b8861029e028c3d9802981aa00a405d43f783aa05144614345862a07042458064862b0a1c1368309873a20d40e9887483b321e40e981930fe5075e0c988b0839320dc0e481d503ae20820e4c82f03b221a20ddc22510d104a612680650376001c00a824f01da110408b8397010a0a2c14381290cd219e413683f7112e22b2094c213025209b43358079052904a6470882d03b22192032c085062a09b41a283e907ca0c54143824f049a0e74184806507ee04a44a481c8861319a40db88d280cb0d141f483e5050e093c126888511e601940c28183061220343978874883f06040c28872868b021418a828704da0d141ce43f981c2132c2084345849a0c54042826d068a0fde10f81050bcd0d1614388f5073a072c4694315849a19e41098315050e0e7218ac08504e20856081864e8393208c0e488a48253) (ReplayFast.packedGroup 6 0x40c3024019803618fc00d81010ddd004e01180190026010406d84d90091010638f83950091004e01180190406004c02081a7097603c40638a2f049e029c16482c7066a237c0648a130f8d03c64c387468083008c00c82050027008c00c80130f6a1d22009c0230032080c1ca80ab042201040858013049e22e406d82e307b6024c04b80f08027004c3b742038046006410180bf0036081c102c0ab034d080e00c802300361d4c0098764837706ec46f41e38426237a0ddc28911d5069e06d81c911f610944ca40198046069c08280190c56181c3104019820a27940dd89e501b6292c00c41c984e228a20d3c01b034e030c10341a7834e072400d848b0b89072606d801b0916292c3af41a780361d4c22e8764831b04142bc86430aea19120a9c01b056a04b62ba8780822f28ac51a4023825a063408b83d90092054c12780c7145e008a0a9c3d90092031c12780ab10660294204822911be0a2411d88eb0452237c46780c1040625fc441839902a6262208bc12d022e006c3a9801b0391045e09680c70472045c04d80ab00361714149801b0836245407280710ebd045e055801b0eca08440db8116831b04b40d3818c822f20bc08b88c883bf07f40ef87a4834f040c0f18595018e1b440238595034e1b4a0f1c103029e1bfc24586e2834f07f40ef8964831b04b400d818d034e11e40e4c8d70e7d06be49184d4831b006c3a98783029f0844055839b12ed04b6096810502060632096c12d0202053a0d3c01b0ec6122c3a8414f8036053a0c6c6050bf6122c2fe414f8db61bbc24586ce825b006c3168623091618fa075c2b9143502463dd8091102901b619f812d08860e0a02cc47112e1006e03680eb1342006c0c6814f00b203bc0d385b8829f063402c826901b6006c03680eb134206bc0a780dd122a275c3ad41af8e861d041f1874480b3063400d806d01d626843818058831b25bc00d806d01d6268402c80df02021b6429385290da20f3424082df0eae1b041f486d304320e641cf831f06920ee42598a0b0b29016608086cc8037006c1078059003603ac21381010b2d016600d842707e603ac13d81010dbe24ac13c8071031a2034053843e8037291400d822300da03ac4d0827b00b2168427384e5079a167436087b1073206ba02cc10101d5006e03680eb0202002c111801b0dfa1b8429786f50de20f343d880df06da0b7c3ab86c1075e275c1cc8429063e126c4c9401b80da03ac080800b0446268413d8059079a1ec43608399035e005c00d831913a906be1d783cd0eae0e34240893d06da094c0b78363063e0aac15781c706920c1c4d689670332029c08c815503b606a422984550106034425982bf059a0ee202cc22312561b944fd86f301be01c44eb81c905be246c2128429035e06b41cc845708c2034424d805901160cec1de40eb843201b413d81070e4e09ec03683d903c6081407583a9143e0b142568853028601f402484a900ea2012075c20912b615e407585c28413172c2b882210b7108162ed895b0b8d078e13d806d07b2078c1d48a1f058a12b4429814300fa01242548a4883c7077c0f141fd9356100a0f1c27b0472201403889fb12b61d0c110862e83bf00bc03d8077087d06fe13882088327036c450418f83be045a040c18f0101058617d82ba82b708c40b040af865e02ba0a7c26f05a9043617f815a80bf06740cb805f135901b610c810d032601b2086c10d029e01b408087030dc506ae1a483b4829f290c036c10d00da04040a7896f0dfd053e036810d020208640d5892b029e09fa0d5c5cb0356168202ec05d1359053e0a7846a8373181c301411d85c6126c4ae83b70e0a08ba086c10d0372078c41385c9124610a426a848312660bcc17282ef023a1d9a0dcc10d00da1dbc0f08646823b01c44c080a7023a0b1a0c9c269108e112c106827e821b01b40868a4104f60ad40f081930eda06e403884b3037e28da0a7c1b913f50436521806d04c618d207ac0710395034e17180f480db0fcc0fe8225044e04044b580b707320b1c115829904ba01b406986fb0dee1b8c4fb82fd00e2037c246406d8b3e17642ee85d70b920c1406d82191206030c17e82a105be10cc21a8437029e0b6448a84630936124417589c7048e0ee425a806d0219034e218890301861e1c069878483fb0894113810112d602dc1cc840312ce08ac001800504ba023c0fe8241040a0b7c10c89d084830bfc08988bf012e08d604987a883fb098c0fe4227844a09ec11381068457002c1768967001227fa113c00b003e0e3413b80e8844b0e0400e827b0432095449f88df075e0d5a107c269044618744828959041b029c23682cf0592126c32e420592de1b720fec96f0b2d078e38186328327064c2e541e183c228ea0d5c93b04c206aa0f0c92308d907661d7893e83af09dc4ff401f84ee0e344f5801f01f9072603882fd039209f20e9c1df03c20b220e7c1e703d20b220e5c1bf02250726235846f122a0d8439980e4838f00bc01c819883830ab44c741bf8732246a0ddc48b0ae106ae235827e811b0c04046414f81b6240c0a78433103a17620d3c6070b29064e5208570832312ec2c8418d841a28fa0a7c26501b6053a0c3c4c706e224f207ec40107fe0b6c07e4051804e014403d418580160e220c0c30105c6096c150841901a20af4115417f8b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x145c00f4081811e01d413d8081020e193c51e846b124a0582040c101013a13f427f8080813b003c00581e10a22007a047c659001e148c290801e80eb1a7403a8103020a162432a85ef02361a9203ac0750caa147428d8081803e003a03ac695142e1a2a020c9bb013100ee00d874f0aea1b3a012c2350f4900861e083c90d1d003e0078013004209441ec8049049a01f406480b28043003c0098021004a092c01d85df0b9616dc06585da8077003c0098025049601f4010803b039e041408182870082023403a89f3022e164a020c2610aed00ee2ec85c70206045c2cd4025801e004c00d8021015e17542e983c10b9e174413182ad05420b7c04e837d004a08142d1896b06960e641474025839e0c6c256839903e60a3c16383490365003e01d800f0076009401081050b12163c2c080cd0b1a08342b4403b804200942c2858104460882012c021004a00ec126824b0b1a16242bd858f0afe160c0be810e807700ec01280210b1215ec2c78585020e0bec496891c8077008401d89a10b1900ee012803b08e6194201dc207057608b44ad864f04d20752012c0210202040c0f840218076010401d8021050e0a2c0818105049601f4012808100e202360e98801101a07fc402408180fa020440280e502261da436f80f10e450206037824313e618644c3873a804b0084125807d021a00ec143800f0516040c024806f011a054c024807d100a1f943fd80e502ea0e1401280810fdd023622880a30662269a01dc02102060414047808d00760bec06a80e10bea17a406e85f081c30bec07a84210786038416886ac81eb1a3408d868881ab19342f0823f0c9d00ee010800f0206041401d408d801e040c082808c811f0084007828b02060414125807d0076023406a88050ff6039440981f312ce100c00180050f4a023c25b40e587320ecc16282c9149e203a06ac07313e6179433b84210c95023612485f2807717bc35486a70caa1084345402580fa012403988128043009401d80210d361df4080812d0ddd008601d8025011a0082056c0d508050266038842508fe039439989f6811b2684009816b0d0e069c1ae40218076009401080130d2a1a6433d816b05f60e6c25384c301a21a4c2d686968043009401d810d039e074c05b82c705da284c0e28101018e095c13c840d02e61f2441a887511a6238c0a5802102121054056403b804a006c080803b0cb61a440e884c08077009404689a1052a09a400d803b0446109c13f84690d1902360128101003609540e780b70806036452180bd056625f4347403b8cf203743404025804a00ec2f5862d0c7e004c2f580df0c7201c417e83c913ae109404c863d04a201f43c7808d0c7502661088638807700ec012809904a20104120409980fa009400082530076026407a877c813301f4012800104a600ec04c80f580e602ce50f83a9039e02e41628813100a242c4e04099804a084a01dc0250076026434d87830eca03d43c040998076009446b86870eba01c402380b28077009410982b4804b009400d85f50e0617a2012c22d00760094112804703fa08e43e14025845a089c1ec8251009201cc0d6807d00360a14402846d03d2079c0ee88130fae20040128225008e026201dc01b041200ea165c75705490afe22e876081ff0a8416f8305018603fa15ec2df01120d6a15dc5eb128a178215cc6ab00361dfa159c6ed00361962112c01b04490abe1e48246840f081c2fa416182c225aa059c42312460e6421480b305910aae0f0826e845708ac2e942a3922228d214ac01b0202193c32d84270c990a062a6801b0a3509d600d864e84df171400d858284cf166400d857a84cb1b9c00d865284c7173400d858684c317244c3859e84b3087c31e42498d5e19644c3868e84831a6c33d809b0d0d08be04d85f2845712ec2ea42298bc2181c2f44227803609ec15a895b0d150896351895b0d11088600d858f12b6160a109c8d70ebd0846316857301ea18ea107c10f097209d201dc01b0d5e00ec2f9420d8e2e0bec26d420984120784348420980360f040f784ce840f196c18b8690840b168c2b9804b0b99061e10e82f082a300344e1414d86da131a0a4c379030d051e0a3884f0f76053445a40918292024201fc03f05b9024604887f4829305243d180930f4d052604a80970f95051e0a387af02a221aa0a3c149028e1f1207ec277071a03f20f8c58f0b0607c42c24203803a245a0f8c8270ad107be0f7825f04ce1a420f7c68704da1a6a0eac6910d12133c17982a283a31014343826f0d35069e2c280890d2d063610f81ba82c30e644cb41538f121d9c13786f6821b07c40f782c8815f006c17e82ff0ef5006600d859900e21ba2009c0190082004c0b9831d00de01d42de4019802600640638041015620cc03b8173002a111c3d64041802602bc02040eb827e20f2057c00f02e60962020c0230025006600c8013021a054c020810501b602bc31483c1121e1892057c17300fa07440b9801510121f9414588050ff607541c280af10250106075804082a704140b981d100fa003c40440eb820a05cc081800f0ad601bc18e4041820a074408186030c020bfc1b3804101d50436009817300fa0324129880881e314e408640c9803601bc03a85ce804705cc129401980320634011404186ce0582011c01b02a6175200cc019020a) (ReplayFast.packedGroup 6 0x8dc14480770816040c05281bd015e037c0db88cb04da09ac30280ab00520bf437c40af815e030405580c9018227c420c841b067a0a0c2cb89df058a0a640d886de8193172c37289f101b6106419e8a090ed902be007863512c217f203bc087051208dc118809b00ee004a043c09b010e082c05781050192037402c8a1f0206029c06b88d714421aea06bc6110c0e17da064c0af020a026c043820b0c161edc38680dd05c6287c08180a70d6a09c44ed40af8136021c05780590026032406b88d70e25035e06480238046035a064c233001e082c06986108047029c1648399004502be04d80870e16016438684bb02061ad204dc0c9051208dc0738231041602bc205810301d2039404d80d881cb03942fa40e98bd21a44512864e815f0324144823701ce08c400789ef128203a203bc103003a0ff41ff80af00ee028415882f881d31a3c2f4839b018203a43488a25042903a62f4820b003a0ff410080ae81c3261c32440c9810e197c082820b0206178c17180eb0c91021e07080870191039613685e71472178206cc1890d09032606480e901e2038411980e501da08cc07b80d9093a135424d840f0c8103de32380c113da106419e841102061bfa076c6330ede011407681030dc503962ef85770b920e1c1a585d6819303c417f80e9001e082c00980c901ca037c08180f7008a11ec05382c305920bb40f58a1300be0e440a340f78466003c105817300ba032e065860481cb032407880e9002608cc1058103019a0394066804b023a10d414186dc81cb011410586e505c6252c3b640cd819a17f2064c0f101d2004c119800f04160324081828901ee03e4072856a81f3003c08588ea81ef08cc00785790b42035c208810b014e10cc164891508c607ac09440e584da1274060838701ca22ca064c5cb02060322078c20b01c208cc0748103051203c407ac0f50cb615ec06c85e081eb181c2c785f501862432078c5e90d22193c171802104e206fc49c8141117903a6070800f001609cc4b9838d13fa0dcc1ea83d301d20ec449e836f02460e4c0ce80d102f6055a075c26b1361039626a8141080d038609980dd820a08ea06cc49d05c605e426a40d58d5e08bc34140d384da06ea068c0d301a204e407540d381a21ecc09a87b881a31efc09c8856819f17ec2458604819b12ec31a40cb84d606ea064c4bb0b2d02f60ce819b024610f205ac17f033902be1d781e4813b02bc095809c8117023447f808a815f030406740ad801e070a051c00f11bd027610f89528133003c1b5408f801e274a046c00f03f5022e00781f88107003c5194081852207b203ac21901a501ae1e0800f01be241c2538955048e06d41cc836502d2059a02ec0df05fe09b41e0849d09a62454231892513ae0e9c15782a707be01ac191405580361a42020c78300361aba01dc27110b500d613583f880532534149402386821cda00fc38d04e603a41c6827300a9006604180fc801f003c00f801d12e6007c0118101001e00a400d801d006a00ec056805d00320afc2ba845d04dd006600e801b0dd60064133826501320104068837d03820fec1d781bd0db606dc3cf80950fe100d600d87790b9e1ba404480ff0ee1008e007801f003a245c083401f8046007c1258049001e040c0058029020a073c03e8287011a27cc06f8a35067a034401a80710b5e16cc274808b13fe0df418d40358d8a1ce42d88a090c31007e014801b0046000412880af001e002c00f80db00ea00d4047810d039e02dc4b580ad05da259c21f839901b2002405e82db13fe24fc12e83bf0c2a10cc48a8463124a275c1f088cd0b8900d6014801b0ef21d7c2e780f90ee1007e014801b0046000412880af006a007c08082b30dd61b6c00c80b7058e0e9c14c82b6803f00d4007800b0052006c08380810a0e007a040c029003602043b987610ba2037c4314081801e00a400d80230002094404080af013a246c0f982c70532244c241848912ba104c1d3875d04b609ba04ec00f0052006c005807109e2007a040c00b0036154c00f40358052006c374800f0502002c00f4023801e00d400e8973006a008a01dc01b007616ea01ac08102e6003c01a8256811f006c15c85750ba5020600780598206002c1c6897313fa0c6c0088626806b0f340474029806a003c0a280350052160c2c080590052161401a85810446160c0808239036e23240c783970591016622e857a8053003c01a825304aa1c9c01480590ca100a604087270432028c15680a3003a24fc16d837707d60e64005840b071a09740088393065228b4014816f00ba071c0cc89670232055405381a901060272051c6570d021174346409d813a076c22980d101ee263c132409d8cfa193407c8678810319fc345872708ba195201ac081006a093407780a280eb03bc0834035801e0e34005808101de00d4143801100a900d60408257019200d402cc1a7013900d6007808101de041c01a893f05b6073c05b80ad01b100d603a8081001e0bec077838d0022002c1df805907260d3c01a81cf016a19942be82bd0cc50166007838d00160d941ba83df0eaa133412e805881931a64059c6ab0b1a0af4350409d8b0a1a4c07f869681030204126809d01472684083409d8e4e003a047c3a90595020603a808f01020274328864f0af6092c325820f0cad027600781030a2a)) (q (ReplayFast.packedGroup 6 0x7dc133810101ad0116002808c807f001402284f1013200aa01ec00f0f8d00d600788b88057003c502400b801e016400589d9122e040402e805f001e01da005c00f13b2017400580dd00fe0cb402d809c8017003c1c6809b11de0d4c45c805d13b2016440c804902d2002c4418159033e1f1c1ff8095077e099c01a826e8017003c45c838d11de0fcc01e806d026604fc09a813d018a1f1c43888df00a2034c0158127007e002a024c00f009200ec0d4817b02aa04c206ec00f0346016c01d404b8096011206cc4e100d5035e00d856904f60aaa025c01b0095035600787ac805f003c02e839300920cb401740c3801e0a6a05ec00f009102be00783f08157003c04e40a5801e202204dc00f11d9012e025858e80bb044408a8048808b026c2c2804500ba037204dc09b00bb02ac2ea80a502020172055c0ab01220232055c3f300261612052c0c700ba003c2e2808d01060e7c1d481bd061a16ea04dc59900ba17544c385c48123003c336408d8b8a023402e85d300461612046c5c50ba6161408082a30b3101de11e818711bd00be017824500a7014c1fd405d800a035c2b94015811a0bdc0264007816e0b1a002c007013e001400780150f5900a61ac8333015d00560038015046200a2002c007013e003c042800f00ee001c04f80d9001e0a3403b805d020a001c0a8819f07220594002809f017a1eb203bc007013e0196007809d082e035201cc0390cf501360528077000e019400781050512027c055809d0102068c048805d000a00341ac809b009902ae055807680bb0d6402e40ab802a001a052c077001e0a3408289dc8137067c02e815102bd01de01c874f0e9a19ec3a5807701360404367409b85420194061819280ef00e43a5867b00ca1d340388623008e077a032c0390b760194081859480cb00e42dd80770b821edc01c85bb020a15bc2e184ed00ca160203bc581007216ec25d80590b8500e600d821900ee193413d8931007101de00d82030d0a09ec3818038805300a400a405d815a001a01fc15d007d012e03b801b04f6099c08080ab0b1a09ec131801b0ad2138400780a501360174152804b075215f40fe838b025e0d340b18393002a0f72055c01b020229042b440778876006c2b485890b0628ac21384c30b0226840b0858c80bb01dc02e83ee813b1eac055400b80fa002a040c9c901390196138821f00ca020206ec2670456161206dc77300361a7a044c08901fd036619987ac81af006c2b440398cf2006c39f402982e600e2000c029000102d605a8000800f001c000408b81160002043c087000102c60b980b081ab05cc160407d80fa0002069c173068d033e0908000819b062c00040cb82de0002064c16d000102fe08f8000817b05cc09240af82e60dea056c17302e102ae0ce800081530dd4000409d832a000204dc00f02860e94162400b8016000200ac173002902064c380db017e0b8c181821f04e2072447d86b111fa276c17583c7078a12c405482d9076e0eec19080808017002c05e409980160532047c00b03ad021e005814880ff002c4ff407d80160dba03bc00b055101ae005848080d3002c1d0405f80160d3a02ec00b08b5014e005893c805f002c4ab401780361442004c00f00a6002400b802f00fd014e08a8111141a27240004049832e210c000403b80d2066c000401f903203ec47540018076073401d859300a6000401d80490afe007c25d85b6803f00ec275801e80a700ec00d857e8077014c080805d0076000400d866e8077017401d81030d85017601d805d020617e4025841d0092192c0a786bd0462087c051405d8002006c2f280010036078433540538076003c03e86c51286192a01dc03b0002041402e80db00a6012425d861f124610d4504873c80bb014c2f28a250ced014e01d8059000100ee00d8a170cd500e648c81f4805f005c004807b141900a601c802f0339001e003824f00520a3412e8103020a021c01d8053000e093c0c640538bc217f430285030a02127406784d509360ddc047809910a60f3c2ff831f073206aa01dc105000e1edc003824f00520a3412e818d000e03bc1278377011e0fc41df8053007608a2029c63508ba0ea431540459342004a012c817004a025404b87cc800f04140228007020a0174029802900be18a43a387b501e5017e02f800f051a097408186030dc602ac06080e280bf003c061828d04ba185421a895d00be02ac0d2405f88ba18ca02ec053020a1a3c00780af01a9014e0228053020a001e00380b9023e003c02f839102b5001e08f8029015a0b1c17680071216284c4974053808a00a40818105010e014c014800f03c5014e00986850bce014c138864c80a7260c26a849b12ba257c04e4045808a014c08186b9010e1c4c303870a80a7011408281030192003c029808700d6026c12e817300ee1aec02e86b48193178c043866701c2197a03bc0c10c2a01dc19e8a34810f003c0574045801e0112029c02905190116022821b0052237a022c0af020604140228087043a033406980ca808b02bc08181050052032406b8229008a086c02987c281af03d434840c98af6163c3038582815f00a44fc409b8b4a06442d3406b84ba00a4307861105fe260c269891508c62494305848b00d61822043c6330372191a03bc70b09761c32014c09b001e082c043823101ce) (ReplayFast.packedGroup 5 0xe602080690016040401c8089002100a601480cc8033006405740438162006c34540418146006c2f4403984ea0232010c055010d005e00b809c80330f7400c80210102030a010c0650033002c04f801906b202b403180488033027c035400580160064080800b000a006c06b80dd0036031404280c11246120c4fb8299052d0066002801b01ae03742ba80da800b001408080db0166023a002c5f3011e085c347825f000a00e4021899112ba11b413e81ad0015001601085f305c6023c347825f0182085c00c80db128e11741a18537086a0014053839912be1c0404540218be6023c02080211061012e036815701a100e604f800b0096014402c81ad00de01cc04b4005800a00e2020c0050081022e002808a81bb001415c40db800a0aca06cc00503dd035e002877a81a7001431c40c5800a18f205ac0050d0d02c6002875e81470014316409d800a150204bc0050d29023e0028698811b001436d4087800a1d92041c13b02c6016a03fc00504f101a6002868d00361d8200cc01904be09dc022405f8012017a00cc005002209bc0348101000a18b43b08019030101a613b801b0a2200de03f838d0635004600880690036020c01b86a08107001404180110e4e0992008c06900361a24005808d00d2006c008808705a61a72008c08301de004401540838106025c034408780d2006c350408380d2006c3448083020200143038264810701a41e4801b106217b2034c0050eba0014041826500d2181c3bb4083820200143ae800500d21ddc24e8005035e18da034c005013a1a4c2a4808300561d74197808f04ca104422e84330e962454034877102ee021a04ec00504c60014349877100e21dd404681cb0eb9026e0028106812f006c3514037806e001400d85ed0202099201bc0050136098c116801b0d3a248c23684c9111a025c1cc82c5054a00dc20b80a900ed026e16483991246006c34e84c9012f265c344408d800a036a042c00504b1016e002808500361c3c38885a30aea1adc080805b030e028a042c0050cc2021410c80a2810b0014330820b047a0dfc498865e80b70014080823c809700d404b80a4802b00d4025805a801f003c00a4081801e02c200fc00f003d0006007800080ef003c05a406d801e051a035c00f0109015e00780568077003c01d405f801e01aa02ec00f0101016e007887080b3003c3d14051801e1eea025c1830135012600788b908be2022022c00f11d500fe1e981d880230e34008809880170014025800b0056011400d838f007d011600780d880170014025804500361634002826f001e002c1b287970036162417d858b055a00141e183df0986))) (q (q (ReplayFast.packedGroup 3 0xac0c28098800b0064001c001009a000c002809b071a0c6c01f81bd075a015c20b82c4800b0004101400380260006000800b013e01bc0524001800a000405b809a80030b241d182c705da000c05f8005053e002400084a300fa026c1a681368007001402d809b000e02dc176829f0006033c2518016800b002c080800505920b1405c829f06620ce400a8076800b0244002801b07320044069807100410046048800500460042010c1130021005e02580ba802301a400882a10072002c00b802100ea00e40058011008e0b8402180b505fa01a4038847705320a741624017802e010401bc277006d010601c80c70135) (ReplayFast.packedGroup 2 0x1f400780bd005e00ec018806100f5003e01f838d07f60ec4004807d13b2019c06580c905f2014c03c80a106520cb40074011813e0354032802900d5001601a80a50126007a001c4170016000c0548391053e00cc016805d010606840124003815602f401985be800303640018001000a0e7c1d280130012)) (q (ReplayFast.packedGroup 1 0xd412e800300fe002c080801f000a025401e802713c2003402740038006002401b400380be026c008800f0006001c00e400f807e00241c683fb0762) (ReplayFast.packedGroup 0 0xa000c0008044800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15004 : (runProg 6 (evenMask 217) (s15004,get4 s15004 0) p15004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h78 h87 h88 h91 h93 h106 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u112 (R u107 (R u106 Z2269 106) 107) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u106 Z2356 106) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u104 := (R (R u112 (R (R (R Z2482 u108 108) u110 110) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2484 u108 108) u110 110) u111 111) 112) u128 128)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u112 (R u104 Z2083 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2089 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2092 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2095 104) 112) 120)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s15004 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6991 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u27 Z1362 27),(R (R Z3262 u111 111) u128 128),(R Z4929 u102 102)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z7530 u64 64) u128 128),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z3672,(R (R Z5120 u78 78) u103 103)⟩,⟨(R u112 (R u80 Z810 80) 112),(R u45 (R u43 Z2393 43) 45),Z4054,(R Z5316 u93 93)⟩,⟨Z1107,Z2804,(R (R Z4755 u72 72) u78 78),(R Z5773 u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7201 u64 64) u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1425,Z3437,(R Z4980 u93 93)⟩,⟨⟨(R u65 Z437 65),Z7628,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u43 Z1789 43),Z3771,(R (R Z5163 u78 78) u100 100)⟩,⟨Z926,(R u49 Z2524 49),(R Z4182 u78 78),(R (R Z5455 u93 93) u100 100)⟩,⟨(R u87 Z1186 87),Z2979,(R Z4783 u72 72),Z6721⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7413,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1487 u30 30),Z3501,(R Z5027 u100 100)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,(R u45 (R u43 Z2114 43) 45),Z3868,Z5212⟩,⟨Z996,(R u49 Z2591 49),(R Z4514 u93 93),(R (R Z5599 u93 93) u100 100)⟩,⟨(R Z1305 u93 93),(R u45 Z3108 45),(R Z4836 u72 72),Z6840⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7443 u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1575,Z3589,(R Z5078 u78 78)⟩,⟨⟨(R u45 Z634 45),Z7746,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u43 Z2251 43),(R (R Z3978 u72 72) u78 78),(R (R Z5261 u93 93) u103 103)⟩,⟨(R Z1037 u88 88),(R u113 Z2726 113),(R Z4648 u102 102),(R (R Z5710 u93 93) u103 103)⟩,⟨Z1340,(R Z3183 u30 30),(R Z4904 u78 78),Z6938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u27 Z1385 27) u59 59),Z3326,Z4939⟩,⟨⟨Z309,(R (R Z7569 u30 30) u88 88),Z309,Z309⟩,(R u80 Z1657 80),Z3679,(R (R (R Z5139 u78 78) u93 93) u100 100)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2507 113),(R Z4096 u103 103),Z5351⟩,⟨Z1127,(R u120 Z2818 120),(R (R (R Z4760 u72 72) u78 78) u102 102),(R Z5837 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7240,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u60 Z1429 60),Z3454,Z4989⟩,⟨⟨Z460,(R Z7641 u88 88),Z460,Z460⟩,(R Z1862 u40 40),Z3823,(R (R Z5171 u78 78) u102 102)⟩,⟨Z934,(R u113 Z2550 113),Z4204,(R Z5464 u100 100)⟩,⟨(R (R u87 Z1197 87) u88 88),(R u106 Z2991 106),(R Z4800 u72 72),(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨Z160,(R (R Z7422 u64 64) u128 128),Z160,Z160⟩,(R Z1491 u30 30),Z3525,(R Z5057 u78 78)⟩,⟨⟨Z579,(R (R Z7696 u64 64) u128 128),Z579,Z579⟩,(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),Z3876,Z5220⟩,⟨Z1002,Z2628,(R Z4554 u100 100),(R Z5607 u93 93)⟩,⟨Z1310,(R u45 Z3121 45),(R (R Z4857 u72 72) u93 93),(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨Z247,(R (R Z7452 u64 64) u128 128),Z247,Z247⟩,Z1582,Z3614,(R Z5089 u78 78)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7768 u64 64) u128 128),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u45 Z2306 45),(R Z3990 u72 72),(R Z5269 u102 102)⟩,⟨Z1042,(R Z2756 u56 56),(R (R Z4733 u72 72) u78 78),(R (R Z5731 u93 93) u102 102)⟩,⟨Z1346,Z3202,(R (R Z4910 u78 78) u93 93),(R Z6962 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7033 u64 64) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1416 27),Z3395,Z4951⟩,⟨⟨Z354,Z7578,Z354,Z354⟩,(R u49 (R u1 Z1694 1) 49),Z3684,(R (R Z5147 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2511 113),(R (R Z4146 u78 78) u93 93),(R Z5375 u103 103)⟩,⟨Z1131,(R u120 (R u104 Z2878 104) 120),(R Z4768 u72 72),(R Z6313 u30 30)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7263 u30 30),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1450,Z3460,(R (R Z5005 u93 93) u103 103)⟩,⟨⟨(R u106 Z489 106),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1939 u102 102) u103 103),Z3858,Z5193⟩,⟨(R Z986 u91 91),(R u113 Z2554 113),(R Z4228 u103 103),(R (R Z5473 u100 100) u102 102)⟩,⟨(R (R Z1223 u23 23) u56 56),(R u107 Z3042 107),(R (R Z4805 u72 72) u102 102),Z6788⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z7426 u88 88),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1563,Z3559,(R Z5063 u78 78)⟩,⟨⟨(R Z591 u16 16),Z7708,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u43 Z2216 43),Z3881,(R Z5238 u100 100)⟩,⟨Z1008,(R (R Z2678 u100 100) u124 124),(R Z4564 u103 103),Z5615⟩,⟨Z1317,(R u109 Z3139 109),(R (R Z4861 u72 72) u103 103),Z6906⟩⟩,⟨⟨⟨Z262,(R (R (R Z7460 u30 30) u64 64) u128 128),Z262,Z262⟩,(R u27 Z1591 27),Z3619,(R (R Z5094 u78 78) u102 102)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u45 Z2310 45),(R Z4010 u72 72),(R (R Z5278 u100 100) u103 103)⟩,⟨(R Z1093 u93 93),Z2769,(R (R Z4740 u72 72) u93 93),(R (R Z5753 u100 100) u102 102)⟩,⟨Z1351,(R (R Z3210 u110 110) u128 128),(R (R Z4914 u78 78) u103 103),(R Z6971 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u60 (R u27 Z1420 27) 60),Z3432,(R Z4958 u102 102)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z7596 u64 64) u128 128),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1731,Z3733,(R Z5155 u78 78)⟩,⟨Z883,(R u113 Z2517 113),(R (R Z4156 u78 78) u100 100),(R Z5434 u100 100)⟩,⟨(R Z1144 u88 88),Z2946,(R Z4774 u72 72),(R (R (R Z6599 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7399 u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1462 u91 91) u124 124),Z3465,(R Z5013 u102 102)⟩,⟨⟨(R u106 Z505 106),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1967 u40 40),Z3862,Z5206⟩,⟨Z992,(R u113 Z2558 113),Z4331,(R (R Z5481 u102 102) u103 103)⟩,⟨Z1279,(R u60 (R Z3076 u59 59) 60),(R (R Z4827 u72 72) u93 93),(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7434,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1570 u78 78) u93 93),Z3574,(R Z5071 u78 78)⟩,⟨⟨(R Z615 u108 108),(R (R Z7729 u64 64) u128 128),(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R u43 Z2225 43) u59 59),Z3885,Z5246⟩,⟨Z1025,(R u113 Z2714 113),(R (R Z4592 u100 100) u102 102),(R Z5623 u100 100)⟩,⟨Z1327,Z3158,(R (R Z4881 u72 72) u102 102),(R Z6934 u88 88)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z7485 u64 64) u128 128),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R (R Z1621 u91 91) u93 93),Z3654,(R (R Z5116 u78 78) u93 93)⟩,⟨Z750,(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R Z4044 u72 72),(R Z5291 u102 102)⟩,⟨Z1099,Z2778,(R Z4750 u72 72),(R (R Z5761 u102 102) u103 103)⟩,⟨Z1356,Z3250,Z4922,(R Z6980 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z1371 27),Z3322,Z4935⟩,⟨⟨Z300,(R (R (R Z7538 u30 30) u64 64) u128 128),Z300,Z300⟩,(R (R Z1650 u16 16) u64 64),Z3674,(R Z5125 u78 78)⟩,⟨(R u112 (R u80 Z813 80) 112),(R u45 (R u43 Z2394 43) 45),Z4056,Z5317⟩,⟨Z1108,(R (R Z2809 u23 23) u56 56),(R (R (R Z4757 u72 72) u78 78) u93 93),Z5788⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7230 u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u60 Z1426 60),Z3439,Z4981⟩,⟨⟨(R u65 Z440 65),(R Z7633 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1847,Z3773,(R (R Z5164 u78 78) u100 100)⟩,⟨Z927,(R u49 Z2527 49),(R Z4184 u78 78),(R (R Z5456 u93 93) u102 102)⟩,⟨(R u87 Z1188 87),(R u106 Z2982 106),(R Z4789 u72 72),(R Z6722 u30 30)⟩⟩,⟨⟨⟨Z141,(R Z7414 u30 30),Z141,Z141⟩,(R Z1488 u30 30),Z3506,(R Z5035 u102 102)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,(R u45 (R u43 Z2115 43) 45),Z3873,(R Z5213 u100 100)⟩,⟨Z999,(R u113 Z2603 113),(R Z4516 u93 93),(R (R Z5600 u93 93) u102 102)⟩,⟨(R (R Z1306 u91 91) u93 93),(R u45 Z3115 45),(R Z4837 u72 72),(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7444 u30 30),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1576,Z3591,(R (R Z5079 u78 78) u100 100)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z7747 u64 64) u128 128),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u60 (R u43 Z2252 43) 60),(R (R Z3980 u72 72) u78 78),(R Z5266 u93 93)⟩,⟨(R Z1038 u88 88),Z2731,(R Z4668 u103 103),(R Z5715 u93 93)⟩,⟨Z1342,(R (R Z3184 u30 30) u64 64),(R Z4905 u78 78),Z6944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7012,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1413,Z3339,(R Z4941 u93 93)⟩,⟨⟨(R u87 Z340 87),(R Z7570 u88 88),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u80 Z1663 80),Z3680,(R (R (R Z5140 u78 78) u93 93) u102 102)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2508 113),Z4116,(R Z5371 u93 93)⟩,⟨Z1128,(R u120 (R u87 Z2820 87) 120),(R (R (R Z4761 u72 72) u78 78) u103 103),(R Z5993 u30 30)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7247 u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u60 Z1431 60),Z3455,Z4990⟩,⟨⟨Z471,(R (R (R Z7642 u64 64) u88 88) u128 128),Z471,Z471⟩,Z1890,Z3825,(R (R Z5176 u78 78) u103 103)⟩,⟨Z936,(R u113 Z2551 113),(R Z4212 u93 93),(R Z5465 u102 102)⟩,⟨Z1213,(R u106 Z2992 106),(R (R Z4802 u72 72) u93 93),Z6779⟩⟩,⟨⟨⟨Z161,(R Z7423 u88 88),Z161,Z161⟩,Z1556,Z3546,(R Z5058 u78 78)⟩,⟨⟨(R Z586 u16 16),(R Z7697 u30 30),(R Z586 u16 16),(R Z586 u16 16)⟩,(R (R u106 (R Z2205 u105 105) 106) u108 108),Z3878,Z5221⟩,⟨Z1003,(R u60 Z2648 60),(R Z4556 u100 100),(R Z5608 u100 100)⟩,⟨Z1311,(R u45 Z3125 45),(R (R Z4858 u72 72) u93 93),(R Z6892 u30 30)⟩⟩,⟨⟨⟨Z249,(R Z7456 u30 30),Z249,Z249⟩,(R u27 Z1584 27),Z3615,(R (R Z5091 u78 78) u93 93)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u45 Z2307 45),(R Z3992 u72 72),(R Z5270 u103 103)⟩,⟨(R Z1065 u23 23),(R Z2757 u56 56),(R Z4734 u72 72),(R (R Z5736 u93 93) u103 103)⟩,⟨Z1348,(R (R Z3205 u110 110) u128 128),(R Z4911 u78 78),Z6963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7036 u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u60 (R u27 Z1417 27) 60),Z3399,(R Z4955 u93 93)⟩,⟨⟨Z356,Z7584,Z356,Z356⟩,(R u113 (R u65 Z1714 65) 113),Z3688,(R (R Z5148 u78 78) u100 100)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2512 113),(R (R Z4148 u78 78) u93 93),Z5417⟩,⟨Z1140,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z4769 u72 72),(R Z6497 u30 30)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1451,Z3462,(R Z5010 u93 93)⟩,⟨⟨(R u106 Z495 106),(R (R Z7652 u30 30) u88 88),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1953,Z3859,Z5195⟩,⟨Z989,(R u113 Z2555 113),Z4252,(R (R Z5474 u100 100) u103 103)⟩,⟨(R (R Z1224 u23 23) u56 56),(R u60 Z3067 60),(R (R Z4806 u72 72) u103 103),(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R Z7429 u88 88),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,(R (R Z1566 u78 78) u93 93),Z3563,(R (R Z5064 u78 78) u100 100)⟩,⟨⟨Z599,(R (R Z7711 u64 64) u128 128),Z599,Z599⟩,(R u43 Z2218 43),Z3882,(R Z5239 u102 102)⟩,⟨Z1017,(R u49 Z2682 49),Z4582,Z5616⟩,⟨Z1321,(R u109 Z3143 109),(R Z4866 u72 72),Z6907⟩⟩,⟨⟨⟨Z263,Z7464,Z263,Z263⟩,(R u87 Z1607 87),Z3620,(R (R Z5095 u78 78) u103 103)⟩,⟨⟨(R Z747 u16 16),(R (R Z7814 u64 64) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u45 Z2311 45),(R Z4012 u72 72),(R Z5284 u100 100)⟩,⟨Z1095,(R u120 Z2771 120),(R Z4741 u72 72),(R (R Z5754 u100 100) u103 103)⟩,⟨Z1352,Z3211,(R Z4919 u78 78),(R Z6972 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7192,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1421 27),Z3433,(R Z4959 u103 103)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z7601 u30 30),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,Z1743,Z3735,(R Z5156 u78 78)⟩,⟨Z894,(R u113 Z2518 113),(R (R Z4158 u78 78) u102 102),(R Z5435 u102 102)⟩,⟨(R Z1145 u88 88),(R u60 Z2959 60),(R (R Z4776 u72 72) u102 102),Z6716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7406,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1463 u91 91) u124 124),Z3467,(R Z5014 u103 103)⟩,⟨⟨(R Z506 u78 78),(R Z7663 u88 88),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1968,Z3863,Z5207⟩,⟨Z993,(R u49 Z2576 49),(R Z4340 u102 102),(R Z5487 u102 102)⟩,⟨(R (R Z1301 u91 91) u93 93),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z4828 u72 72),(R (R Z6820 u30 30) u88 88)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7435 u30 30),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1571 u78 78),Z3575,(R Z5072 u78 78)⟩,⟨⟨(R u45 Z622 45),(R (R Z7732 u64 64) u128 128),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u107 Z2240 107),Z3886,(R Z5258 u93 93)⟩,⟨Z1031,(R u113 Z2718 113),(R Z4616 u100 100),(R (R Z5625 u102 102) u103 103)⟩,⟨(R Z1333 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z4882 u72 72) u102 102),Z6935⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z7488 u64 64) u128 128),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,Z1625,Z3656,(R Z5117 u78 78)⟩,⟨(R u80 Z758 80),(R u45 Z2337 45),(R Z4048 u72 72),(R Z5296 u103 103)⟩,⟨Z1101,(R Z2785 u102 102),(R (R Z4751 u72 72) u78 78),(R Z5766 u102 102)⟩,⟨Z1358,(R (R Z3258 u111 111) u128 128),Z4924,(R (R (R Z6981 u64 64) u88 88) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7000 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u27 Z1382 27) u59 59),Z3324,Z4936⟩,⟨⟨Z304,(R Z7567 u88 88),Z304,Z304⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z3675,(R Z5126 u78 78)⟩,⟨(R u112 (R u80 Z822 80) 112),(R u45 (R u43 Z2395 43) 45),(R Z4080 u93 93),Z5326⟩,⟨Z1111,(R u120 Z2815 120),(R (R Z4758 u72 72) u78 78),(R (R Z5794 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1427,Z3451,(R Z4983 u102 102)⟩,⟨⟨(R u65 Z449 65),(R Z7635 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1859 u40 40),Z3810,(R (R (R Z5165 u78 78) u102 102) u103 103)⟩,⟨Z932,(R u49 Z2529 49),(R Z4188 u78 78),(R Z5462 u93 93)⟩,⟨(R u87 Z1191 87),(R u106 Z2989 106),(R Z4797 u72 72),(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨⟨Z158,Z7415,Z158,Z158⟩,(R Z1489 u30 30),Z3517,(R Z5041 u103 103)⟩,⟨⟨(R Z559 u91 91),(R Z7688 u30 30),(R Z559 u91 91),(R Z559 u91 91)⟩,(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),Z3874,(R Z5214 u102 102)⟩,⟨Z1000,(R u113 Z2604 113),(R (R Z4524 u93 93) u102 102),(R (R Z5601 u93 93) u103 103)⟩,⟨Z1307,(R u45 Z3117 45),(R (R Z4849 u72 72) u93 93),(R Z6851 u30 30)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7445,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u27 Z1578 27),Z3595,(R (R Z5081 u78 78) u103 103)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z7764,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u45 Z2300 45),(R Z3982 u72 72),(R Z5267 u93 93)⟩,⟨(R Z1040 u88 88),Z2734,(R Z4672 u103 103),(R Z5716 u93 93)⟩,⟨Z1343,Z3191,(R Z4906 u78 78),(R (R Z6945 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7015 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u27 Z1414 27),Z3373,Z4942⟩,⟨⟨(R u87 Z343 87),(R Z7576 u88 88),(R u87 Z343 87),(R u87 Z343 87)⟩,(R (R Z1673 u88 88) u128 128),Z3682,(R (R (R Z5141 u78 78) u93 93) u103 103)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u113 Z2509 113),Z4120,(R Z5372 u93 93)⟩,⟨Z1129,(R u120 (R u87 Z2822 87) 120),(R (R Z4766 u72 72) u78 78),Z6073⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7249,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u60 Z1432 60),Z3456,(R Z5002 u93 93)⟩,⟨⟨(R Z483 u42 42),(R Z7644 u88 88),(R Z483 u42 42),(R Z483 u42 42)⟩,(R u45 Z1892 45),Z3830,(R (R Z5177 u78 78) u103 103)⟩,⟨(R Z959 u23 23),(R u113 Z2552 113),(R Z4220 u100 100),(R Z5466 u103 103)⟩,⟨Z1215,(R Z2994 u124 124),(R Z4803 u72 72),(R Z6781 u88 88)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z7424 u88 88),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1558,Z3550,(R Z5060 u78 78)⟩,⟨⟨(R Z588 u16 16),(R Z7703 u30 30),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u43 Z2212 43),Z3879,(R Z5236 u93 93)⟩,⟨Z1005,(R u120 Z2661 120),(R Z4558 u102 102),(R Z5609 u102 102)⟩,⟨Z1315,(R u109 Z3134 109),(R (R Z4859 u72 72) u100 100),(R (R Z6900 u64 64) u128 128)⟩⟩,⟨⟨⟨Z256,(R Z7457 u30 30),Z256,Z256⟩,(R u27 Z1585 27),Z3616,(R Z5092 u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u45 Z2308 45),(R Z3997 u72 72),Z5275⟩,⟨(R u87 Z1071 87),(R u120 Z2762 120),(R Z4736 u72 72),(R (R Z5737 u93 93) u103 103)⟩,⟨Z1349,(R (R Z3207 u110 110) u128 128),(R (R Z4912 u78 78) u100 100),Z6969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7109 u30 30) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u27 Z1418 27),Z3417,Z4956⟩,⟨⟨Z359,(R (R Z7587 u64 64) u128 128),Z359,Z359⟩,(R u113 (R u65 Z1720 65) 113),Z3716,(R (R Z5149 u78 78) u102 102)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2515 113),(R Z4150 u78 78),(R Z5432 u93 93)⟩,⟨(R Z1142 u88 88),(R u49 Z2902 49),(R Z4771 u72 72),(R Z6533 u30 30)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7271 u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1453,Z3463,(R Z5011 u93 93)⟩,⟨⟨(R u106 Z500 106),(R (R Z7655 u30 30) u88 88),(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1964 u40 40),Z3860,(R Z5197 u93 93)⟩,⟨Z990,(R u113 Z2556 113),(R Z4284 u102 102),(R Z5479 u100 100)⟩,⟨Z1254,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z4811 u72 72),(R Z6794 u88 88)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R Z7432 u88 88),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,(R (R Z1568 u78 78) u93 93),Z3564,(R (R Z5065 u78 78) u102 102)⟩,⟨⟨(R u80 Z602 80),(R (R Z7726 u64 64) u128 128),(R u80 Z602 80),(R u80 Z602 80)⟩,(R u43 Z2221 43),Z3883,(R Z5240 u103 103)⟩,⟨Z1019,(R u49 Z2688 49),Z4584,(R (R Z5617 u100 100) u102 102)⟩,⟨Z1322,(R u109 Z3145 109),(R Z4867 u72 72),Z6915⟩⟩,⟨⟨⟨Z267,(R (R Z7467 u64 64) u128 128),Z267,Z267⟩,Z1608,Z3652,(R Z5100 u78 78)⟩,⟨⟨(R Z748 u16 16),(R (R Z7817 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u45 Z2312 45),(R (R Z4016 u72 72) u100 100),(R (R Z5285 u102 102) u103 103)⟩,⟨Z1096,(R u120 Z2773 120),(R (R Z4743 u72 72) u102 102),(R Z5759 u100 100)⟩,⟨Z1353,(R (R Z3232 u59 59) u64 64),(R Z4920 u78 78),(R (R Z6973 u30 30) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7193 u30 30),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u60 (R u27 Z1422 27) 60),Z3434,Z4964⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,Z1744,Z3756,(R (R (R Z5157 u78 78) u100 100) u102 102)⟩,⟨Z904,(R u113 Z2519 113),(R (R Z4160 u78 78) u102 102),(R Z5436 u103 103)⟩,⟨(R Z1147 u88 88),(R Z2971 u42 42),(R (R Z4777 u72 72) u103 103),(R Z6719 u88 88)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7410 u64 64) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1464 u91 91) u124 124),Z3493,Z5019⟩,⟨⟨Z512,(R (R (R Z7666 u64 64) u88 88) u128 128),Z512,Z512⟩,(R Z2017 u40 40),Z3864,Z5209⟩,⟨Z994,(R u49 Z2579 49),(R Z4440 u102 102),(R Z5493 u103 103)⟩,⟨(R (R Z1302 u91 91) u93 93),(R (R u60 Z3078 60) u64 64),(R (R Z4830 u72 72) u102 102),(R Z6824 u88 88)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7436,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1572,Z3578,(R Z5073 u78 78)⟩,⟨⟨(R u45 Z625 45),(R Z7739 u30 30),(R u45 Z625 45),(R u45 Z625 45)⟩,(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),Z3934,(R (R Z5259 u93 93) u100 100)⟩,⟨Z1035,(R u113 Z2719 113),(R Z4620 u100 100),(R (R Z5708 u93 93) u100 100)⟩,⟨Z1334,(R (R Z3181 u30 30) u64 64),(R (R Z4887 u72 72) u103 103),Z6936⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z7507 u88 88),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,(R (R Z1646 u16 16) u30 30),Z3660,(R (R Z5118 u78 78) u100 100)⟩,⟨(R Z776 u111 111),(R u45 Z2338 45),(R Z4050 u78 78),(R Z5297 u103 103)⟩,⟨Z1102,Z2787,(R (R Z4752 u72 72) u78 78),(R Z5767 u102 102)⟩,⟨Z1359,(R (R Z3260 u111 111) u128 128),(R Z4926 u93 93),Z6982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7005 u30 30),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u27 Z1383 27) u59 59),Z3325,Z4937⟩,⟨⟨Z307,(R Z7568 u88 88),Z307,Z307⟩,(R u80 Z1654 80),Z3677,(R (R Z5138 u78 78) u93 93)⟩,⟨(R u80 (R (R Z824 u72 72) u78 78) 80),(R u49 Z2505 49),Z4082,(R Z5341 u93 93)⟩,⟨Z1114,(R u120 (R u87 Z2817 87) 120),(R (R (R Z4759 u72 72) u78 78) u100 100),(R (R Z5821 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7239 u30 30),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u60 Z1428 60),Z3452,(R Z4984 u103 103)⟩,⟨⟨Z459,(R Z7639 u88 88),Z459,Z459⟩,Z1861,Z3811,(R (R Z5170 u78 78) u102 102)⟩,⟨Z933,(R u49 Z2530 49),Z4202,(R Z5463 u93 93)⟩,⟨(R (R u87 Z1196 87) u88 88),Z2990,(R Z4798 u72 72),(R Z6739 u30 30)⟩⟩,⟨⟨⟨Z159,Z7421,Z159,Z159⟩,(R Z1490 u30 30),Z3521,Z5056⟩,⟨⟨Z565,Z7693,Z565,Z565⟩,(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),Z3875,(R Z5215 u103 103)⟩,⟨Z1001,(R u113 Z2605 113),(R (R Z4528 u93 93) u103 103),(R Z5606 u93 93)⟩,⟨Z1309,(R u45 Z3119 45),(R (R (R Z4851 u72 72) u93 93) u102 102),(R (R (R Z6855 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7449,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u27 Z1579 27),Z3613,(R Z5087 u78 78)⟩,⟨⟨(R Z693 u16 16),(R (R Z7765 u64 64) u128 128),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u45 Z2301 45),(R Z3984 u72 72),(R Z5268 u100 100)⟩,⟨(R Z1041 u88 88),Z2754,Z4732,(R (R Z5730 u93 93) u102 102)⟩,⟨Z1345,Z3193,(R Z4908 u78 78),Z6961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7030 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1415 27),Z3394,Z4950⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z7577 u64 64) u88 88) u128 128),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1678,Z3683,(R (R Z5146 u78 78) u93 93)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u113 Z2510 113),(R Z4124 u78 78),(R Z5374 u102 102)⟩,⟨Z1130,(R u120 (R u104 Z2869 104) 120),(R (R Z4767 u72 72) u78 78),(R (R Z6097 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7256 u64 64) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u60 Z1433 60),Z3458,(R (R Z5004 u93 93) u102 102)⟩,⟨⟨(R Z484 u42 42),(R Z7650 u88 88),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u109 Z1936 109),Z3848,(R Z5192 u78 78)⟩,⟨(R u87 Z969 87),(R u113 Z2553 113),(R Z4226 u103 103),Z5471⟩,⟨Z1218,(R u107 Z3037 107),(R (R Z4804 u72 72) u100 100),(R Z6784 u30 30)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z7425 u30 30) u88 88),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1560,Z3555,(R (R Z5062 u78 78) u93 93)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u43 Z2214 43),Z3880,Z5237⟩,⟨Z1006,(R u120 Z2667 120),(R Z4560 u102 102),(R Z5610 u103 103)⟩,⟨Z1316,(R u109 Z3137 109),(R (R Z4860 u72 72) u102 102),(R Z6905 u88 88)⟩⟩,⟨⟨⟨Z261,(R Z7459 u30 30),Z261,Z261⟩,Z1588,Z3618,(R (R Z5093 u78 78) u100 100)⟩,⟨⟨Z724,(R (R (R Z7795 u30 30) u64 64) u128 128),Z724,Z724⟩,(R u45 Z2309 45),(R (R Z4008 u72 72) u93 93),Z5276⟩,⟨(R u87 Z1072 87),(R u120 Z2764 120),(R Z4738 u72 72),(R Z5752 u93 93)⟩,⟨Z1350,(R (R Z3208 u110 110) u128 128),(R (R Z4913 u78 78) u102 102),(R (R Z6970 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u27 Z1419 27),Z3418,(R Z4957 u100 100)⟩,⟨⟨Z365,Z7589,Z365,Z365⟩,(R u113 (R u65 Z1723 65) 113),Z3719,(R (R Z5150 u78 78) u103 103)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2516 113),(R Z4152 u78 78),Z5433⟩,⟨(R Z1143 u88 88),(R u113 Z2928 113),(R (R Z4773 u72 72) u93 93),(R (R (R Z6597 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7292 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1456,Z3464,(R Z5012 u100 100)⟩,⟨⟨(R u106 Z501 106),(R (R Z7656 u30 30) u88 88),(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1965 u40 40),Z3861,Z5198⟩,⟨Z991,(R u113 Z2557 113),Z4329,(R Z5480 u100 100)⟩,⟨(R u27 Z1255 27),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z4812 u72 72),Z6801⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1569 u78 78) u93 93),Z3572,(R (R Z5066 u78 78) u103 103)⟩,⟨⟨(R u80 Z603 80),Z7728,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u43 Z2223 43),Z3884,Z5245⟩,⟨Z1024,(R u49 Z2694 49),Z4588,(R (R Z5618 u100 100) u103 103)⟩,⟨Z1323,(R Z3153 u93 93),(R (R Z4874 u72 72) u100 100),(R (R Z6916 u64 64) u128 128)⟩⟩,⟨⟨⟨Z270,Z7484,Z270,Z270⟩,(R u87 Z1618 87),Z3653,(R Z5101 u78 78)⟩,⟨(R Z749 u16 16),(R u109 Z2327 109),(R (R Z4020 u72 72) u102 102),(R Z5290 u102 102)⟩,⟨Z1098,(R u120 Z2775 120),(R Z4749 u72 72),(R Z5760 u100 100)⟩,⟨Z1354,(R (R Z3234 u59 59) u64 64),Z4921,(R Z6974 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7194,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u60 (R u27 Z1423 27) 60),Z3436,Z4965⟩,⟨⟨(R u1 Z414 1),(R (R Z7611 u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1780 u100 100) u102 102),Z3763,(R (R (R Z5158 u78 78) u100 100) u103 103)⟩,⟨Z920,(R u113 Z2521 113),(R (R Z4164 u78 78) u103 103),Z5442⟩,⟨(R u87 Z1185 87),(R u106 Z2978 106),(R Z4782 u72 72),Z6720⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7412,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1477,Z3500,Z5020⟩,⟨⟨(R u43 Z519 43),(R Z7683 u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z2018 u40 40),Z3866,(R Z5211 u93 93)⟩,⟨Z995,(R u49 Z2588 49),(R Z4444 u103 103),(R Z5598 u93 93)⟩,⟨(R Z1304 u91 91),Z3105,(R (R Z4831 u72 72) u103 103),(R (R (R Z6828 u64 64) u88 88) u128 128)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7440,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u27 Z1573 27),Z3579,(R (R Z5077 u78 78) u93 93)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u60 (R u43 Z2250 43) 60),(R Z3976 u72 72),(R (R Z5260 u93 93) u102 102)⟩,⟨(R Z1036 u88 88),(R u113 Z2725 113),(R Z4644 u102 102),(R (R Z5709 u93 93) u102 102)⟩,⟨Z1339,(R (R Z3182 u30 30) u64 64),(R Z4903 u72 72),(R Z6937 u30 30)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z7511 u64 64) u88 88) u128 128),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z3671,(R (R Z5119 u78 78) u102 102)⟩,⟨(R u80 Z809 80),(R u45 Z2339 45),(R Z4052 u78 78),Z5312⟩,⟨Z1105,Z2801,(R (R Z4753 u72 72) u78 78),(R Z5772 u103 103)⟩,⟨(R u27 Z1361 27),(R (R Z3261 u111 111) u128 128),(R Z4928 u100 100),Z6990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15004 ok15004)
