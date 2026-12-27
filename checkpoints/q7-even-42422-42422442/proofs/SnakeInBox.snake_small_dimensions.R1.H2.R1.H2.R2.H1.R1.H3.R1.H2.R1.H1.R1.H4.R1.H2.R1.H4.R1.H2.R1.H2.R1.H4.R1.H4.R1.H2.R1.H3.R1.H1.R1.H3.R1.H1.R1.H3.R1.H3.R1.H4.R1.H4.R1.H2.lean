import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s15883 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7674476113383164837896) (lf 90117) (lf 90117)) (lf 11879653521) (lf 1990851) (lf 3539321)) (node (node (lf 24740957921293) (lf 1153025969620500522) (lf 24740957921293) (lf 24740957921293)) (lf 565315) (lf 1135037413930598572) (lf 138551552901244)) (node (lf 14563877001) (lf 121509793800333) (lf 1711436586065756252) (lf 98967590469676)) (node (lf 1044931881915957412) (lf 1630359) (lf 3227943) (lf 900825489194156062))) (node (node (node (lf 7158066364012550996100) (lf 1153035862943596552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 516147) (lf 15906676901) (lf 3539327)) (node (node (lf 113809185431687) (lf 9003056057440805912656) (lf 113809185431687) (lf 113809185431687)) (lf 1630279) (lf 7315726385) (lf 954846693550620688)) (node (lf 1302559) (lf 1071971074416656526) (lf 140204578824383) (lf 139650057568382)) (node (lf 26941055131685) (lf 680011) (lf 3293509) (lf 7527109346167288709164))) (node (node (node (lf 13221798021) (lf 1153018271025725452) (lf 13221798021) (lf 13221798021)) (lf 105015911276715) (lf 860233) (lf 116561320018004)) (node (lf 9731940489) (lf 128107132035269) (lf 139104664461525) (lf 6862963493724590800912)) (node (lf 105563720712336) (lf 14027448465) (lf 3285391) (lf 1144026465739718732)) (node (lf 11879686285) (lf 8389369933) (lf 3539279) (lf 900825491073204282))) (node (node (node (lf 7379454317793767399558) (lf 1153055654555844622) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4228341791) (lf 16040943787) (lf 105564659540012)) (node (lf 117108257235091) (lf 8634004080183119200394) (lf 8389615675) (lf 109961363914780)) (node (lf 99517145063557) (lf 9003002018649834406084) (lf 3490077) (lf 105565598990364)) (node (lf 12819194023) (lf 140752254075088) (lf 3195235) (lf 1135020368680943694)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7674584199774221926408) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 837768498751226002) (lf 7047258149) (lf 3391869)) (node (node (lf 112709673787531) (lf 8707800048277673082928) (lf 112709673787531) (lf 112709673787531)) (lf 1613893) (lf 1135037413527748780) (lf 954875284275494988)) (node (lf 3959660571) (lf 8117504253868195217548) (lf 16980599021) (lf 918828892184739884)) (node (lf 1400875) (lf 5973385289) (lf 3457325) (lf 1135012669817847838))) (node (node (node (lf 1409392645) (lf 1153002877862707212) (lf 1409392645) (lf 1409392645)) (lf 1396149972701069334) (lf 7449944167) (lf 918841536031588368)) (node (node (lf 13892837519) (lf 1153055660864077932) (lf 13892837519) (lf 13892837519)) (lf 13893181639) (lf 1657384043480219696) (lf 774698303697944592)) (node (lf 10551960982613777367054) (lf 5436465229) (lf 1153061708850118846) (lf 1135009370880311354)) (node (lf 59926403964965) (lf 614427) (lf 3424585) (lf 954868685662224428))) (node (node (node (lf 4765048839) (lf 7674728317161321299980) (lf 4765048839) (lf 4765048839)) (lf 16980123835) (lf 128108541313192) (lf 12886237212)) (node (lf 14027202705) (lf 7969930299079227113608) (lf 1135041812513980628) (lf 864793392700669968)) (node (lf 417827) (lf 941365585509941392) (lf 3211529) (lf 98966649946140)) (node (lf 130303739076749) (lf 1810637) (lf 3473749) (lf 1135012671696896058))) (node (node (node (lf 2885804043) (lf 6494019616045590200356) (lf 2885804043) (lf 2885804043)) (lf 140200686117051) (lf 7315742797) (lf 12886376515)) (node (lf 117110136316053) (lf 100344827939109294114947140) (lf 16980599027) (lf 138548666662940)) (node (lf 8412526040113757855906) (lf 680007) (lf 3440927) (lf 113262583201820)) (node (lf 16040583339) (lf 876647) (lf 3375473) (lf 1144052856703139964)))) (node (node (node (node (lf 1335429) (lf 7674647250169005228040) (lf 1335429) (lf 1335429)) (lf 12148170917) (lf 7852564517) (lf 3506557)) (node (node (lf 774698310208405636) (lf 1153025970157371442) (lf 774698310208405636) (lf 774698310208405636)) (lf 117111747322053) (lf 17114718443) (lf 711652313672171536)) (node (lf 12550627467) (lf 100949364644900102929465414) (lf 17249050845) (lf 1144008873553674284)) (node (lf 10994736873683535806474) (lf 14564368585) (lf 3424567) (lf 105564660367404))) (node (node (node (lf 4630814725) (lf 8707601870102859120652) (lf 4630814725) (lf 4630814725)) (lf 11585104751532957843482) (lf 16577798375) (lf 94568939978796)) (node (lf 26939175854089) (lf 8486430125394151096454) (lf 16846315699) (lf 918813493921284112)) (node (lf 12953313433) (lf 5436465169) (lf 17249067201) (lf 116561118691412)) (node (lf 59926672416781) (lf 1810587) (lf 3440973) (lf 954865387664212026))) (node (node (node (lf 13355786375) (lf 8781587004781436207116) (lf 13355786375) (lf 13355786375)) (lf 16980123829) (lf 7315742763) (lf 138551552344092)) (node (lf 10403094675) (lf 8560262142083443753096) (lf 17114783987) (lf 927847086018904080)) (node (lf 1466531) (lf 1990867) (lf 3178773) (lf 837764092583575580)) (node (lf 12819243179) (lf 16980353229) (lf 3424599) (lf 927851487286640712))) (node (node (node (lf 13624254603) (lf 8707655926492527198244) (lf 13624254603) (lf 13624254603)) (lf 17114325151) (lf 68726792233005) (lf 107215270133818)) (node (lf 954862087049461892) (lf 100344827939107644646129676) (lf 17114816747) (lf 837756402310529054)) (node (lf 6912532487) (lf 1777875) (lf 3178789) (lf 1135019264605519900)) (node (lf 16040386703) (lf 1925349) (lf 3506545) (lf 950363984375562252)))) (node (node (node (node (lf 1204363) (lf 8560226073697495678984) (lf 1204363) (lf 1204363)) (lf 16443154597) (lf 15638241477) (lf 3408255)) (node (node (lf 918828891648401540) (lf 8560226106682844512324) (lf 918828891648401540) (lf 918828891648401540)) (lf 8412670172896167502018) (lf 17114718415) (lf 105563317993488)) (node (lf 1279072873654468628) (lf 100949364644899552838074382) (lf 1720444884832075870) (lf 112162266873932)) (node (lf 12550758539) (lf 14564270233) (lf 3547567) (lf 113262583939150))) (node (node (node (lf 11074117765) (lf 8707628891700623392780) (lf 11074117765) (lf 11074117765)) (lf 12550824091) (lf 15503777959) (lf 13087801496)) (node (lf 10035389090457605750796) (lf 99135754527527676485877828) (lf 8389566549) (lf 6346391609265000529936)) (node (lf 1581215) (lf 5436416017) (lf 3195139) (lf 954873082366558280)) (node (lf 11611234469) (lf 1126020867216195738) (lf 3408207) (lf 113262584037454))) (node (node (node (lf 110511187370119) (lf 1153052355886694412) (lf 110511187370119) (lf 110511187370119)) (lf 138551351525556) (lf 15906726091) (lf 107215269904414)) (node (lf 46731190509573) (lf 13893214411) (lf 206715971502168) (lf 94568200896540)) (node (lf 1315106069256880132) (lf 102762974726248130400632900) (lf 3375389) (lf 12886376476)) (node (lf 11879637135) (lf 2105565) (lf 3490139) (lf 954875284074168396))) (node (node (node (lf 7453250302387237781643) (lf 1153051257985663012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1581233) (lf 139104127590605) (lf 116561320345684)) (node (lf 10268893319) (lf 130305886871693) (lf 9372081034555501134010) (lf 1134993977717522462)) (node (lf 97318121824421) (lf 1728711) (lf 3309861) (lf 105565197156382)) (node (lf 1450033) (lf 1990887) (lf 3408249) (lf 950363985986175012))))) (node (node (node (node (node (lf 548869) (lf 1152998479547695112) (lf 548869) (lf 548869)) (lf 864788446778294416) (lf 1990819) (lf 3187075)) (node (node (lf 42333143965709) (lf 1153019372953288752) (lf 42333143965709) (lf 42333143965709)) (lf 1614019) (lf 1067481769849749676) (lf 139650862661667)) (node (lf 972861642219094152) (lf 130305886822541) (lf 1711436586065690716) (lf 837764098891923500)) (node (lf 1044928033423917192) (lf 2023575) (lf 3162411) (lf 918839887703670814))) (node (node (node (lf 1089541) (lf 1153055654153191432) (lf 1089541) (lf 1089541)) (lf 417831) (lf 16443547845) (lf 89620399390736)) (node (node (lf 13892722831) (lf 1153051262549065832) (lf 13892722831) (lf 13892722831)) (lf 5302198343) (lf 1657385143260479568) (lf 1134990678645768208)) (node (lf 10551960965571011592206) (lf 1071971074416623758) (lf 1153061709118619886) (lf 105565599760442)) (node (lf 26941055131661) (lf 1007699) (lf 3342661) (lf 900825490133680172))) (node (node (node (lf 7231862348606289805445) (lf 1153019370537369612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9224227823600260169882) (lf 128108474212521) (lf 138549405089916)) (node (lf 11879456909) (lf 114912455598217) (lf 139104664461493) (lf 864785696119160848)) (node (lf 303139) (lf 14027432137) (lf 3293443) (lf 1135020365996589134)) (node (lf 15906250925) (lf 6241755165) (lf 3375445) (lf 918839889582719034))) (node (node (node (lf 7379454317793767399556) (lf 1153018271562596372) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8523341883) (lf 15772246187) (lf 107215270019116)) (node (lf 117110136283283) (lf 1679437) (lf 8523833403) (lf 112160387203100)) (node (lf 125906229469349) (lf 8117540287063797563540) (lf 3522845) (lf 918836583665713180)) (node (lf 11476983951) (lf 843877) (lf 3309923) (lf 1144027567935701070)))) (node (node (node (node (lf 1106053) (lf 7674593206973476683784) (lf 1106053) (lf 1106053)) (lf 1089973376486105250) (lf 7315693637) (lf 3416479)) (node (node (lf 112709673787525) (lf 9002947953457562779696) (lf 112709673787525) (lf 112709673787525)) (lf 46734412161093) (lf 1957999) (lf 1135023667417153620)) (node (lf 3959676955) (lf 8707800064226900869260) (lf 141304224719085) (lf 927836091439497260)) (node (lf 58827831861259) (lf 729173) (lf 3211569) (lf 1144019869072605214))) (node (node (node (lf 2483134469) (lf 6272631652368769122316) (lf 2483134469) (lf 2483134469)) (lf 1531963) (lf 7449927719) (lf 10939990044)) (node (lf 7600770206283894702214) (lf 15503794375) (lf 7852679219) (lf 98965710405648)) (node (lf 86441664369572064459407374) (lf 44535523155985) (lf 1148555360443678910) (lf 109964048924744)) (node (lf 59926403964941) (lf 1007643) (lf 3457353) (lf 1135012670757371948))) (node (node (node (lf 9597689991) (lf 1153029266142167052) (lf 9597689991) (lf 9597689991)) (lf 12550840493) (lf 128108407095464) (lf 13087801372)) (node (lf 7674638247921714299016) (lf 8560226109437932765320) (lf 1135041812513980596) (lf 7527109330774125920272)) (node (lf 1351843) (lf 696403) (lf 3375377) (lf 105563719712796)) (node (lf 15906218125) (lf 2072797) (lf 3490133) (lf 1144019870951653434))) (node (node (node (lf 9597722763) (lf 7010528450110397169700) (lf 9597722763) (lf 9597722763)) (lf 17114341567) (lf 8389501005) (lf 13087801524)) (node (lf 117110136283269) (lf 100344237589254090412032012) (lf 16980599019) (lf 139648178307100)) (node (lf 8412490009117514285188) (lf 679959) (lf 3473695) (lf 116561118134300)) (node (lf 16040419471) (lf 843843) (lf 3408241) (lf 9372081008709192351820)))) (node (node (node (node (lf 1597573) (lf 7674701293364533772296) (lf 1597573) (lf 1597573)) (lf 12148170901) (lf 6778560549) (lf 3539325)) (node (node (lf 918813498284261508) (lf 8560226096787239862322) (lf 918813498284261508) (lf 918813498284261508)) (lf 117111478853765) (lf 16040943823) (lf 774702708455473168)) (node (lf 837756402512576650) (lf 100948774286038799349235726) (lf 16980549869) (lf 102266662223930)) (node (lf 90068884532266470469812234) (lf 14564368537) (lf 3391803) (lf 12886376616))) (node (node (node (lf 10000343173) (lf 1153011673955860492) (lf 10000343173) (lf 10000343173)) (lf 12819325107) (lf 15638257863) (lf 107214867202106)) (node (lf 26939175837705) (lf 1646665) (lf 9224480056519836713138) (lf 927820693310242832)) (node (lf 1302681) (lf 5436448841) (lf 17249050817) (lf 138551351246972)) (node (lf 59926403915789) (lf 1728715) (lf 3457357) (lf 1144016572014116922))) (node (node (node (lf 11208351879) (lf 9002947933666353479692) (lf 11208351879) (lf 11208351879)) (lf 16980123821) (lf 7449960491) (lf 105563719753758)) (node (lf 12013707411) (lf 1663051) (lf 17114783975) (lf 954868683783176208)) (node (lf 1351717) (lf 1744981) (lf 3227925) (lf 105564659351580)) (node (lf 11879669903) (lf 778319) (lf 3539287) (lf 954873085050912840))) (node (node (node (lf 13624270987) (lf 1153018272636338212) (lf 13624270987) (lf 13624270987)) (lf 1144019871287689374) (lf 110016824868412175078228012) (lf 109964250579016)) (node (lf 1237015) (lf 100344827939109294114897932) (lf 17114816699) (lf 105563720712222)) (node (lf 1324114368157466630) (lf 1777863) (lf 3195173) (lf 105564391850014)) (node (lf 16040583311) (lf 1990885) (lf 3309941) (lf 950373879980359692)))) (node (node (node (node (lf 1597579) (lf 8707800026287440527368) (lf 1597579) (lf 1597579)) (lf 16443154581) (lf 15638241445) (lf 3441023)) (node (node (lf 1171471) (lf 1153049061109858372) (lf 1171471) (lf 1171471)) (lf 8412634141899923931268) (lf 1144045712696983758) (lf 900803498022076432)) (node (lf 1279072873654468620) (lf 131405532717199) (lf 1720444884831944766) (lf 113261778501710)) (node (lf 15772115115) (lf 761931) (lf 3178821) (lf 138551351378044))) (node (node (node (lf 13221601413) (lf 1153014972490792972) (lf 13221601413) (lf 13221601413)) (lf 16845856947) (lf 1908841) (lf 109964250251336)) (node (lf 10035389090457605734408) (lf 99135754527527676485877768) (lf 7852564565) (lf 864777999537651728)) (node (lf 1253521) (lf 114912858317001) (lf 3219847) (lf 1135017067461705800)) (node (lf 15906218155) (lf 6241820749) (lf 3440975) (lf 116561118920788))) (node (node (node (lf 110512261177481) (lf 1153055654421626892) (lf 110512261177481) (lf 110512261177481)) (lf 138551351525548) (lf 15906726059) (lf 13087801512)) (node (lf 1243039678052057092) (lf 15772262603) (lf 8523849851) (lf 12080840732)) (node (lf 10773348923200854310916) (lf 102762089264516544363790356) (lf 3391773) (lf 112162266251292)) (node (lf 16040468647) (lf 1777873) (lf 3318163) (lf 1135019269169315916))) (node (node (node (lf 1155085) (lf 7010555475006696325162) (lf 1155085) (lf 1155085)) (lf 17248559281) (lf 130307497500845) (lf 138551351017507)) (node (lf 711652314142883974) (lf 130306155323589) (lf 2072701) (lf 94569275523116)) (node (lf 128104447402149) (lf 2023635) (lf 3326245) (lf 1144013272002838558)) (node (lf 3288702993) (lf 1892547) (lf 3424633) (lf 140751649767472))))) (node (node (node (node (node (lf 90119) (lf 7674485120582419595272) (lf 90119) (lf 90119)) (lf 1466419) (lf 8929278100447367282850) (lf 3219847)) (node (node (lf 42334217707533) (lf 1153025970023153712) (lf 42334217707533) (lf 42334217707533)) (lf 1630403) (lf 1135037413930401964) (lf 139650862661699)) (node (lf 1269787) (lf 130306960629901) (lf 1711436585663037532) (lf 105564660236332)) (node (lf 1044931881915957384) (lf 1108004269683425430) (lf 3195179) (lf 927847086958428190))) (node (node (node (lf 1409359877) (lf 1152999579327774732) (lf 1409359877) (lf 1409359877)) (lf 516135) (lf 16443547813) (lf 105564056190992)) (node (node (lf 13892706443) (lf 1153052362060709992) (lf 13892706443) (lf 13892706443)) (lf 6912811079) (lf 1657385143260282928) (lf 1143997877900525584)) (node (lf 10551960982613777399830) (lf 1071970524325265550) (lf 1153061709118619838) (lf 918836588766134330)) (node (lf 59926672416811) (lf 679963) (lf 3375433) (lf 918839888643194924))) (node (node (node (lf 4764803079) (lf 8707718963693170966540) (lf 4764803079) (lf 4764803079)) (lf 12953542837) (lf 128108541542600) (lf 138551552573564)) (node (lf 14026940557) (lf 128106595131529) (lf 139104664330421) (lf 9297933711458680799248)) (node (lf 319523) (lf 14027432081) (lf 3318163) (lf 1144052854018785404)) (node (lf 11611185293) (lf 8389369885) (lf 3391829) (lf 927847088837476410))) (node (node (node (lf 1138699) (lf 1153025968144105492) (lf 1138699) (lf 1138699)) (lf 69823216705567) (lf 9224444023324234301610) (lf 12886376483)) (node (lf 99516071190661) (lf 42336231399437) (lf 8255266875) (lf 113259898847260)) (node (lf 125906229436549) (lf 9003002018649834406036) (lf 3359007) (lf 109964048269340)) (node (lf 16040419495) (lf 876645) (lf 3244397) (lf 1135023667215827028)))) (node (node (node (node (lf 1138821) (lf 7674611221371986198536) (lf 1138821) (lf 1138821)) (lf 1089970077883973778) (lf 7315693605) (lf 3441021)) (node (node (lf 112711552868493) (lf 1153051258790969392) (lf 112711552868493) (lf 112711552868493)) (lf 97926681079912863791333380) (lf 8523735119) (lf 1144030866671910996)) (node (lf 12550660251) (lf 8707854109071898132620) (lf 17249050869) (lf 954857689203769388)) (node (lf 10994520700901422022666) (lf 729161) (lf 3162419) (lf 9298077834343338311710))) (node (node (node (lf 2483200005) (lf 6493992581253686394892) (lf 2483200005) (lf 2483200005)) (lf 34638576115755) (lf 6912794663) (lf 13087473692)) (node (lf 1187857) (lf 13490512007) (lf 16443662515) (lf 837748699420655632)) (node (lf 12819095707) (lf 5436465225) (lf 17249067261) (lf 112163072180300)) (node (lf 26941055082509) (lf 104576584825608356753915930) (lf 3375437) (lf 1144019870012129324))) (node (node (node (lf 10134560903) (lf 8560226075896518934540) (lf 10134560903) (lf 10134560903)) (lf 16980074677) (lf 7449976939) (lf 109964249595932)) (node (lf 1204243) (lf 8560262138234951729288) (lf 1135041812513849524) (lf 900825488254631952)) (node (lf 1368227) (lf 1745107) (lf 3408145) (lf 12886278172)) (node (lf 8707655931444491223180) (lf 14832804045) (lf 3539285) (lf 9298077849736501100602))) (node (node (node (lf 10403029131) (lf 8707628904894762926116) (lf 10403029131) (lf 10403029131)) (lf 17114325179) (lf 8389500973) (lf 105565598990371)) (node (lf 810731505810817156) (lf 100344827885064449117683724) (lf 16980598971) (lf 774706007527227422)) (node (lf 8412526037914533249156) (lf 581655) (lf 3490079) (lf 138551351017500)) (node (lf 12819161231) (lf 106994141370981130044981282) (lf 3457393) (lf 9372081013107238862932)))) (node (node (node (node (lf 1204359) (lf 1153025967338799112) (lf 1204359) (lf 1204359)) (lf 16443154611) (lf 15906709733) (lf 3359103)) (node (node (lf 918828891648401546) (lf 1153051259730493502) (lf 918828891648401546) (lf 918828891648401546)) (lf 125908377247941) (lf 140203773452495) (lf 98966248226832)) (node (lf 1279038238836817932) (lf 100949364644900102929465358) (lf 16980484317) (lf 12886376600)) (node (lf 10994736881380117200906) (lf 1777865) (lf 3506491) (lf 105565599891514))) (node (node (node (lf 13221568645) (lf 6494019602851450667020) (lf 13221568645) (lf 13221568645)) (lf 12819325099) (lf 15638257831) (lf 12886147107)) (node (lf 10035244958226898321416) (lf 40136939708425) (lf 2007157) (lf 1134986279256293392)) (node (lf 12953313425) (lf 44535388905489) (lf 141304291885248) (lf 139650862874750)) (node (lf 11068532859376786243596) (lf 2056395) (lf 3490125) (lf 109964049154120))) (node (node (node (lf 1122313) (lf 1153049057351761932) (lf 1122313) (lf 1122313)) (lf 16980025517) (lf 16040960235) (lf 105564056305694)) (node (lf 1220629) (lf 5302231115) (lf 139654554599654) (lf 1135012668878323728)) (node (lf 1315075282931302404) (lf 51132995510293) (lf 3277077) (lf 918828887084204060)) (node (lf 16040468651) (lf 1040479) (lf 3359067) (lf 1135017070146060360))) (node (node (node (lf 11476885643) (lf 8707718976887310499876) (lf 11476885643) (lf 11476885643)) (lf 12953575601) (lf 139104127639757) (lf 112163273834572)) (node (lf 253975) (lf 130305886871749) (lf 16846315707) (lf 918821195603345438)) (node (lf 11342766215) (lf 2023641) (lf 3227941) (lf 864785697058684958)) (node (lf 1071961176731369638) (lf 1876163) (lf 3252619) (lf 1071933684510777356)))) (node (node (node (node (lf 1335443) (lf 8781587002582412951560) (lf 1335443) (lf 1335443)) (lf 134702322458773) (lf 16443613413) (lf 3473791)) (node (node (lf 43432789811215) (lf 8707908152260916215888) (lf 43432789811215) (lf 43432789811215)) (lf 8412670170696942895236) (lf 7449976881) (lf 918817896531591184)) (node (lf 10478164980977407000588) (lf 1071971074416656582) (lf 1720444884026638398) (lf 116560313385044)) (node (lf 8633913990596238000266) (lf 1007709) (lf 3227973) (lf 105565197271084))) (node (node (node (lf 11074183301) (lf 7010555458514021908492) (lf 11074183301) (lf 11074183301)) (lf 12550758555) (lf 860263) (lf 112163273506892)) (node (lf 9731956877) (lf 99135754527527676485861384) (lf 13724936101522781798484) (lf 105564391735312)) (node (lf 1581209) (lf 14027448525) (lf 3227907) (lf 954875281389813836)) (node (lf 130303739125901) (lf 8389369941) (lf 3457359) (lf 138551351476348))) (node (node (node (lf 110512261243017) (lf 8560226076996030562318) (lf 110512261243017) (lf 110512261243017)) (lf 138550948823212) (lf 16846282987) (lf 105564659351587)) (node (lf 10182981046450943836164) (lf 13758980235) (lf 8389615731) (lf 102264782405660)) (node (lf 99517413531813) (lf 102762974726248130400632852) (lf 3440925) (lf 138550545711132)) (node (lf 12819243151) (lf 2105561) (lf 3514795) (lf 1144026468424073292))) (node (node (node (lf 15944059559947) (lf 8707655929791062081578) (lf 15944059559947) (lf 15944059559947)) (lf 2105537) (lf 139104127393965) (lf 138551351337084)) (node (lf 10268893321) (lf 130306155323533) (lf 14020088513050675347548) (lf 12080971928)) (node (lf 128104984289447) (lf 1728663) (lf 3162407) (lf 864793393640194078)) (node (lf 167129056116752) (lf 1990891) (lf 3449251) (lf 140753058463827))))) (node (node (node (node (node (lf 548875) (lf 7674512142180183867400) (lf 548875) (lf 548875)) (lf 11289920815357025861650) (lf 1876069) (lf 3375485)) (node (node (lf 42334217805837) (lf 1153029268558086192) (lf 42334217805837) (lf 42334217805837)) (lf 1663171) (lf 9298226494919463764140) (lf 139651064529022)) (node (lf 2080612379) (lf 8707854109071898132676) (lf 17249050875) (lf 900814493675225132)) (node (lf 1044931881915941000) (lf 1777753) (lf 3244331) (lf 954868684722700318))) (node (node (node (lf 2483101701) (lf 7674512144379207122956) (lf 2483101701) (lf 2483101701)) (lf 4228276263) (lf 15369543845) (lf 107215269789712)) (node (node (lf 13892706439) (lf 1153055660595642472) (lf 13892706439) (lf 13892706439)) (lf 4899528711) (lf 1657385142991847472) (lf 711647907975233552)) (node (lf 10551960982613777399822) (lf 1712209) (lf 1153061709118554302) (lf 954865385785163834)) (node (lf 24741897609229) (lf 1007691) (lf 3408201) (lf 927847087897952300))) (node (node (node (lf 2617368583) (lf 1153025967607234572) (lf 2617368583) (lf 2617368583)) (lf 12953542829) (lf 128108541542568) (lf 139651064201342)) (node (lf 14026940553) (lf 8560262142083443769540) (lf 134705544077493) (lf 105565197041680)) (node (lf 352291) (lf 14027399313) (lf 3514795) (lf 774706000279355420)) (node (lf 15906218149) (lf 1810645) (lf 3424597) (lf 954868686601748538))) (node (node (node (lf 2885787659) (lf 1153049057888632852) (lf 2885787659) (lf 2885787659)) (lf 8523341855) (lf 1941613) (lf 12886376611)) (node (lf 117108257235077) (lf 59928551661581) (lf 17114833147) (lf 116558433779740)) (node (lf 6641602578041397330052) (lf 9003002017000365523092) (lf 3408159) (lf 112163071557660)) (node (lf 12819193999) (lf 942181) (lf 3285391) (lf 1144030866470584404)))) (node (node (node (node (lf 1204357) (lf 7674638242969750470664) (lf 1204357) (lf 1204357)) (lf 1089973376418857106) (lf 7852564549) (lf 3473789)) (node (node (lf 112711552835717) (lf 1153055656837546032) (lf 112711552835717) (lf 112711552835717)) (lf 97926681115943859833552900) (lf 140203773485263) (lf 83572547616784)) (node (lf 12550627475) (lf 8707854109071898083468) (lf 17249050861) (lf 1135001674298916908)) (node (lf 10994736881380184383522) (lf 1777877) (lf 3227955) (lf 9298113863140357341214))) (node (node (node (lf 4630683653) (lf 7010501415318493364236) (lf 4630683653) (lf 4630683653)) (lf 11585104751532957909018) (lf 16040927463) (lf 107212988153886)) (node (lf 26939175854093) (lf 13893165191) (lf 16577880243) (lf 105562780172304)) (node (lf 855771350710796430) (lf 44535523123217) (lf 141304359002305) (lf 113262583808078)) (node (lf 59926672416805) (lf 1810635) (lf 3391821) (lf 105565599989818))) (node (node (node (lf 11208302727) (lf 8707800028486463782924) (lf 11208302727) (lf 11208302727)) (lf 12953493677) (lf 8255283307) (lf 112163272884252)) (node (lf 3422724115) (lf 8560262142083443769480) (lf 1135041811574325428) (lf 918839886764146704)) (node (lf 1400995) (lf 1728707) (lf 3457297) (lf 98967589584924)) (node (lf 11879669927) (lf 16980353237) (lf 3359063) (lf 9371864826031473524794))) (node (node (node (lf 11476770955) (lf 7010555471708161441828) (lf 11476770955) (lf 11476770955)) (lf 140200551866527) (lf 7315497005) (lf 105565599850554)) (node (lf 954846693886673028) (lf 100344827939109294114947084) (lf 17114816755) (lf 98966650945566)) (node (lf 8412526040113556504708) (lf 12617996333166321254422) (lf 3522847) (lf 139650862661660)) (node (lf 16040583335) (lf 1892581) (lf 3482023) (lf 950373879711924232)))) (node (node (node (node (lf 1597575) (lf 7674728314962298044424) (lf 1597575) (lf 1597575)) (lf 12148056213) (lf 16443580645) (lf 3383707)) (node (node (lf 918828891447050372) (lf 1153055657777070142) (lf 918828891447050372) (lf 918828891447050372)) (lf 117111747289221) (lf 17114718439) (lf 837753103238774800)) (node (lf 10478164980977407000588) (lf 100949364644900102929432590) (lf 9445872513900345131228) (lf 109963243618376)) (node (lf 12550774955) (lf 1777817) (lf 3350935) (lf 109964049055816))) (node (node (node (lf 10000375941) (lf 7010528436916257636364) (lf 10000375941) (lf 10000375941)) (lf 12550824107) (lf 16577781927) (lf 12886237336)) (node (lf 10035389073414974177288) (lf 57729259970569) (lf 7852679253) (lf 1143993478645252112)) (node (lf 1302673) (lf 5436448785) (lf 3187075) (lf 927851484602286152)) (node (lf 11879686315) (lf 1663131) (lf 3359055) (lf 112163072409676))) (node (node (node (lf 1188989884648439812) (lf 1153051256375050252) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 105565599989932) (lf 16846266603) (lf 105563720015902)) (node (lf 46731190509587) (lf 5167996939) (lf 958569) (lf 1144019868133081104)) (node (lf 1315106069726666786) (lf 64327135043605) (lf 3293461) (lf 102266661453852)) (node (lf 12819243175) (lf 778271) (lf 3391835) (lf 1144024269400817736))) (node (node (node (lf 13624500363) (lf 1153025969217847332) (lf 13624500363) (lf 13624500363)) (lf 1581247) (lf 130307900154029) (lf 113262785462350)) (node (lf 10268893331) (lf 112713566560397) (lf 16846250171) (lf 954849992622374942)) (node (lf 1035920284480454790) (lf 1777815) (lf 3260709) (lf 837768497341087774)) (node (lf 1071961176731369614) (lf 1876131) (lf 3375481) (lf 140746884276236)))) (node (node (node (node (lf 1597587) (lf 9002947931467330224136) (lf 1597587) (lf 1597587)) (lf 1098977826827436180) (lf 15906676933) (lf 3506559)) (node (node (lf 9731956875) (lf 8781695128555888640080) (lf 9731956875) (lf 9731956875)) (lf 8412670172895966150788) (lf 7449944113) (lf 927825095786348560)) (node (lf 1279072873654419468) (lf 936862535504150670) (lf 14093884496544365527102) (lf 138550545940604)) (node (lf 1417261) (lf 761883) (lf 3260741) (lf 864793394579718188))) (node (node (node (lf 13221666949) (lf 8707655913298387664908) (lf 13221666949) (lf 13221666949)) (lf 16845856939) (lf 860261) (lf 113262785134670)) (node (lf 9731956873) (lf 110514274869385) (lf 134706483601589) (lf 810742500590714896)) (node (lf 1581201) (lf 14027448521) (lf 3252619) (lf 1135019266484961356)) (node (lf 11879686309) (lf 6241820701) (lf 3490127) (lf 139650863104126))) (node (node (node (lf 7379382255801213173892) (lf 9002947934765865107470) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 138551351476396) (lf 16040943819) (lf 105564660326444)) (node (lf 99516071190675) (lf 13893197963) (lf 8389615723) (lf 12886147100)) (node (lf 125905692598437) (lf 134704470204565) (lf 3473693) (lf 139650057355292)) (node (lf 16040583345) (lf 2105553) (lf 3162467) (lf 954876383585796174))) (node (node (node (lf 15944059559941) (lf 1153018273038991402) (lf 15944059559941) (lf 15944059559941)) (lf 17248559281) (lf 1135037413930598604) (lf 138551351017539)) (node (lf 10268876937) (lf 130306960629957) (lf 1711436586065756268) (lf 12886278296)) (node (lf 792726454291169416) (lf 2023623) (lf 3211559) (lf 7527109338470707314718)) (node (lf 11879686313) (lf 1925315) (lf 3473785) (lf 140753059340392))))))
set_option maxRecDepth 524288 in
private def p15883 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x161429d857f11ba23ca014c179101620340a383e907d610ac40e80cb044605c41128811102605842c3853f0a7a071411e8801019a034c03380090052201a0b0c179101a051c01782f48197202c215881d02ce061401c8161019607cc2ef41858296059c0b28185083605bc108880a85eb064403488f285cf185c2fb429f805e239c0c8428f8b0e160446e423d82ce0574405814b041208cc2ef422788a620720dcc27d104105e60dc8813047a05e4108c22311c106e647281798372052c0bc841b02de00e406581e70422204a065c801005e05944078805019602bc35f421182ce05e40bd859c82f306e40b38165103206140f08813044220440bc84d7103d03761128047102603740b941698a7200220a2c14502e6089c023881303ce2012017c165101e00bc210881b034a20341f8819f029606c4400806f033a23b414f40dd88561132017c19f02ca203c0a58169100e03740118029005e05bc4008817051e206c0d2821110190a3e181828e8423084414fc8110442088c409823d83c2202a06ec19f02d2201c0b2880f0296037440d81b1034a2004406803900de05bc04b82111022086440f806f02ca052c3f7829f06ae08f214fc2e300de05940a587ef0a8205ac11ec81706020bdc458846100e103760cf8169100e052c06e8801007205bc10c8211103e204411e828f05c60c0c40b854102d50a3e01c87ef012e122411fc5150a1201b211ec35306ae205c0b6c28306060a7a0b5c281081e0d5c14740dd833e05a44038165101e052c0d1880d08b6037440f821902de23bc239819d102208d40b54169829600f410b816e81bb12d40cf8165101e068c406814b08b608f43f780d501ba05bc108881102d2205c173816d047d0b9e141829f090e15141e7839106c908fe17f82f5077105b6284823f04b609dc0b5c221102505a606784ab033e0a0420783570a820a3c1718087090e13ec17340dd82ca203c0d1880d033e052c006804108e6067440b881104560a042078357029212ac06782070b1a14dc2a8859b01ba021c147416782ca203c0a5816d033e118c40b828102ce05ac0b4800d004600e401e8801100e068c0d8880d103611cc22d819d04322044126881f090e103c1ab84bc82cf05b40cf8463102e0a040b2880f080e1084212881b103e06c40d28801101a00e40b3806f042e08444038811012e0d5c01784bd85c6150414744a18c061632226c1e910390b9e25e80dd089a17ca0b6c4a1103e052c0b68039038a05ac20d81bf89ae20620b6c16d0422204410b88070942207c0a588010052163c23188170502103c1ab8541051e0b8c0df82e71036108422d816b090e0034126819c837f20042c78463102e128440f816d042e201c014835704222044067880d037e14dc2a880da837f019c0b68211102205240b2880f0b0606340c881bf08a6088c409881d03de202a2a0c0cf0b3e15042aa80da8b1f05b410b88070422204406784a1103e12ac0a481650372071c406881b08a2019c0c885870a7e163c10381bf0446204c40581ef00e105b60b2880f02da106c21088e282cf052c01c81c502cd05b6250881f11e2205c2078281029605a40b681b9038a071c011803d101a200440d8807028e019c22882e706ae064414785830c06166a250c425029617940e384a091c7238c40c48f78a6e160c0c848f5903a23ce0f9880491e3052c020842702d912860b284251036203c2508071103210bc22345818a7e1602477c19f02ca203c0a5800d00de05bc40084210362206a476c1a511d708dc40648e988a2063a473c451038e206a2cec2251015116622b8459077108360cf8165041a203a239c039100200340b2880f029606c440d830f846e11ca116c1c711c508360c6818f100211440e4881a831b019c0d1818c82f3052c256842502de003c10641658b3a0c3c2ce817911ca05920dfc22d11c105960df8463102e052c0b4816502cd239611088e1842220422f2c21902d1177e11288128b3b202c0df822310220894409855782960844470454585060104213829a88e7116c0ce444d8a8a155a214c6030b050c3e0eb88128617088c4084193861e0ebc1854165807a201c01c88010046003c140814b07e6101c20d8421084a059440c881b103e0b9c1ab828f0b36167429b853f0b06177c2f28429101a051c22880670356064c239822b09f60972214c1d5039e2074405844d085205141f684ab041a2042231c14b0082109c0b5415b881a00b40ad407788c601dc0ce48e38942206a470c2330412082c00783f302dd237e0e58485890a0fc424448dd828e011c0b948db8a96236630b856491af106422248d5883e145a44ec36f0ad217f42e845ab8666110444e43db87ba0f6c29183b50639112e2f785aa8893112c1f7844891a70cf427ac2d9063d0b4627b84f508090b2e168837305952346141835f08460a7a22ec45f08ba0ee2467c3990205233630585c491970efc1ad81171193171c2fe855c8b7f0b7c19245478a8e16fa463c13d0e952316074810291870aa416c833b063d23061548322917f13cc29348bd868622ee1e483e091730f5c08584e3024e22de28d88b58ada177430f48b3821208ba458c23d033a08fc1dc423d847a01d40ce48af882e111223ac47508f21012456c0f5024901c640e881b093a203a036c06d00e20ee2455c0d30419) (q (ReplayFast.packedGroup 6 0x16da13dc3ab073a04620b3c34d02cd09d6041832b0171008e1a68022848317bc2f6423d87a2145a0f0c34d079e078211dc34d03c108ce119860884730994112c3d50449038e07580e3004108de16c83b8846b156408d42338c1617e2116c5610bba1842112c8b70249088e1a584b906b9083e3058592841b12440f941fd8c2e173c1b741f389a2134c20241f18756050a0f7c39507c107b630e81e98bde16f20f2c791027a1bea0f1c499117d063e1eb8267031d073e1ea81ce83c303a41b241df86a20ee20ecc06d0041074626d8142839f098c28d418f89b6063c45641bd869a08320dcc5990add06de2fe8590832b11ac454418f916a050a0c6c60b0c12140a0c5c4f109de10120bec35109de12ca0b9c4f304de14aa0b8c34d079a0d920b5c34d06c9059e148836080c70d341b0406182120462005c0610016018a0adc2710a4905662488497080901be1a5806e82af138428041558c2217742b08118828b185c30a414387aa099c28d40f185520b3a06ec60b0c1103362e2860b0b4d030e2fe85c6813318243058618812f0f5426d802b0c12182c30c851a80e309b4292406f86ba171c2fe855d023101a62178522808f12d428040318bba15b2016c60b0ab500ae26d8500805304642b286170ab1008e1e6829106c5001e21c84370709000e01b80968003000c409800104422042002c14302b1000e01488090286000c40581d703c207bc0f6880f101a207440281a1036e161c2fa85750009000e0148809000e2034001881b0352008a001c007101a00a44048143000608ac01181a1101e07740ef8805103a01a4229842b051e0652001c0030047001c4068029101200140238571100a180c0f981668007001c4068001102200a44048143033e068440781dd03be09d4402881d08a610ac46e857d0afe180c30285710bc2008c40f84110956056400183ec8047144c12d4007800220440148809029e07440f4880f103a10ac0a2857d0c0615c400281ad035e200440d8235000d00160148809028605540ab8023006200b4015840d0822205c40388011036207c18188d0800300a4404814300de030c2b886030afa000440580711026001440681e701ba2012002c07110260004405806f018615c430180291012001402388f480e31674000c06f018615cc302858b0ae2180c2c1802910120264407814303fa000440080af100a07c40f1881d101a114c11e4001800201be04c8171101d000604c880f018615c42b985790c0618142ed85830b1616840fe806f101a01c440281f1000101c605680cd018615e42ed85a10ae2180c2c18151005220240a187ef00d20644228881b0396025417183050606205c0388091003201b4258820e80e300a44048031019a054400780370412201c10a816b103d01be066809902a20794038800788b601bc0de819c8003203c01488090342050c40e807108a6127c0c88819104200040038067086a10542878801088a237c15982e30606205c209828c819b23ac04c880f005220240d0822b02861fbc11d8239018615c42b986030c0a160c2c5818d11d207f4400881b015a06140e580948197144c20e8486818708b40784099805220240618801005602640a180cb045609040dc880d03160552065c099019a09d4065821304ad032e0148809018620040a18807104205cc40d81b302b615c43018583019501d603a83b882e7026413a80cd0445030e04c80cd005220240be81d1101a05cc0d4881b04ea095c10a822d0426207c2bc88070bb600b42d080c3012a0b8c181816b102d05ce04c81d1101a00a440481d703ba05cc405417d846602660ec817d03722004066802910121fbc11b823b047220340d4881b030a030c04ac095001a02620bec225019a1e44409817d0b3903c601488090286055c0aa841101e2207a0bec1cf101a076411580291012050c0be88190812076c40e8453031e161c2fa857502ad073e11b81d8819700a44048143039e032c406423d80ce0642116c0291012050c10a8213103e201c208802d02b1089613f882083b303340ec881b104209ec111c50f04b50766116802910121034409814302ae15c43018583039e20342288225101607641118804845b00a440481a9039e20320e2c423099506de2298222819b06dc066880c82e72014023c047028608b40b983e307d2055c0e28222845b050c2be857f0c0618142b8858502ae0f9411140cd833e00a440481430386070440d80cd1001089e1b9837507b5088e0348190842315542f38576841b0f1c1b241cf839e07442ef880a838b10a42b841bf8bb616820dcc0291012069c475418b8ae2180c2c180291012050c0ef8227031d061617c830507710336228806711ee03320bdc2ad004105e60a888aa82e305440148809033e06b40d081af1002203440d806f061d03c60148809004600c40168817100e0d7c06980f082cf2074002c42b08a600120b2c03f06be03c2066c57100522024015802f82860552014c167005e00a40bd881902ca0332017c171005e06e43ce41718432207c0b3802902f606fa0b0c111021e0082066c22d101d00a6405830b101600a42ef40cb80ce11440c840298052155a002c1470afa160c0b98005032100a60148165038e01c2014c179101a051c014820d0196062c0b040cb82f220340a3829f005300a40bc880b101a) (ReplayFast.packedGroup 6 0x1e7c126879c85571c1409987750ea6041c3d58411056a0aac29f82ff064e0cf421b87a70f460d741c68441096a0a8c38281330eea04ec361809d0bc215a42dd842e86bb0d7415a43db882e22bc1fc84ca8557198c32f8705072e04ec15a83c707be16440f282ab0f460e3422086c306ba12d409987750afa17842b042ab869a017401182910a7a039c16482cb01220aac221818b00d90d761e38705072e05ac074825e856b1ea43a987ab078a0ad43d6853507b60bfc22084370f450ad63d4838b0f561c14099877502761b0c15a83df05fe10dc19e87a30f4e02742ec856085ff1eac3828753027616dc36142b58f520e2c15a84b50e0a1d4c0f287ab078a04cc3ba813b0d8616442be856101860d7406a82ff00ba17643d145618e0a1d4c0998775020e15a427ac0f502450bfe3d48705072e040c0798560856b1c143a987a90f5604cc3ba8107056a03541c584b900dd0ad638287530f5604cc3ba81070f520e2c25c834b03ca0f141eb813b0d860ad402a805d0f460ce422085d9019a15a42dd828b0f4a13642fb80f503fa16e415084f5067a1e9a15ac7ab0f5212e41c5834b0e0a1d4c0998775020e0f5c09d86c3072e040c2ee80f3031e1eb42b0832707be208c17f85c306860cf43d187a7056a02742f185888b871eac3d2848503290bfe25c838b0e0a1d4c1e281330eea041c09d86c306b2170c2e480c311b213ac30681230b8e026c04e82fe8ac31eac25c838b0e0a1d4c1e281330eea041c09d86c30b2215f409185670ad22334259835909b20a242b045f383721802035c06b012111d6279852a85530aa418e435f88ea0d7c28b45ef874e0bba2e3c46b0b8e0ba22f6c2d508c5179e1db830c8bcb0a7420f830c8b730a8c2dc45e38e0a040c07984528bc312cc26c44f586da0a8c09187a7013613d22efc3170162129a2eec3730702040a2edc2a3013a10ba2ecc4b30b01175e1b68312889b0984085844c885f03d421745d5891a0c5c18a836d0ba70ea409145d188aa120a027c04f0301173e1bf83248b9700ec14d4311862207b428c45c7874e13f22e2c2ef09d6157a0adc4e702b516f626d85ae8b73027421745b78f4a12142d9c09508d616ca00ac05f002a03b22dac27109e614922d9c08310ad16be24685188b530c1c01d829c88bb1fcc1e187ad05420aa415587a705aa123418888510b72126c016845d020a045a2d1c3a905d5168601b80908b3f0b6c202459d8622166e1d3851883e323640a281f105e90bde04d809d05ed14fe1c7853e8b33186406e855a8b2f07a418a458b89b614622bec09b0b15050e2be809b0285164e086812e8b231b0c3d283370ea61eac36187a5012a1214041846b109d163e00c80ec8b1b0fe4264458b813a1e9c16c84990641033615e80cd06b116262b485bb085d050e1eb81430afa186c04e84530f4e0a84469457d84ce15f40a1458589c6146a18dc45d06360b822c1c2a30625160625c857f888213622bec61f006204a2214c167052210a22bcc1450a31151e18884a30a8e17c22bac4db0a3515ce23584a48ae3233422982b5060915be211829a8adb122c267c2d90639133626783f3099915962738526801300241f644138ace15a44668453060a0a84209456388320a6a2b0c43b08820b2c3d1455b878a055a213c041084e05ba2abc03f053515562ac81188aa7106414c454985ba00820b4c1690a91153e15482c68a8700cc01a83628a8301441c2453f878e0f8229ec3cd0522059c0c98309083a0b6c240442f87a610ba29dc34b119514e613288b8840f0e4c46241918266231a093c3d7024d05260a48206828f051c0c8428d85020a32189c3d306250d761a5835c86b30d2c1ac451b87aa146a095c3d70255048e1eb812282530f5c094451987aa146228fc3d50a3d0c661e98318862f0f4c18b431187a60c4218ac3d306290eb62ee83ac8a6f17742b0451d8bea154a0b4c60502d113ae2f785b289d317bc2c444bd8bde153a229c5fd08a512ce2fe85fa88c3182c23044ab8c1616ba231c61708c512262cb85a288e7179c2aa43ed8bc60fb21d6c5d90759118e2ea83ac88c3175c1d6436f8ba60dba229c5d106dd08e6271810b0471113607a812587ae04920b3c391079a059a21cc3d50a3905be0a5816e85330a0c14c429d85060a720bbc14d02ed0d9e1a6836686c70d341b142e1850e0b8214dc28305350ac614282b0833b053c0ce420982a20822105c151041505f6268817c80ef053c03b4437872a22f2051c0a311a510be09183a9062510ae16c830c8853142c0c9406989a601a220dc20f0acd104e14482c88823063c3d6440f88ce064a206c5650c2e08d2030c3c500c11026083818e87d718441f4c5dd0b690f96147861087c7136c1e2850080e313cc03843db89b60f541a5838b097213642fb85f90c2e182c30a85c50c1214641ac84fd091a0a24233846b0f4e1e9416c836587920cf418342ad87aa159c30c81230a32026c04e848b05590d862fc84d885cf0b9c2db435f89d613a4202435b8bfa16a21a8c5990ac50c3e08382f48617185c30a81cf89c6073a0f0c39303c1022e0458020860b0d2c1ad430185460aea17fc7a711a61e92037c3bf00dd0be614582b885ef230c3d340098012176c2a141e1898a078217ac3d704ce22b2156c8c10f4d0a7e016854c851f17742e5427f8c2e))) (q (q (ReplayFast.packedGroup 6 0xf5c13a45f1832e07da2f7c19703e9172613488be809f013c0c3443389c210ca027c04f00bd170e1328584884b1094265438181ba12ac1e0847107010b2e21d82ca81e30e5419f80f08b7f22341ef88888b43140c1ce85ee8afb0fa42f8449582fe12540c1452b8f7a12e43dd44a5850a0d3c1c241db88de12920ebc1db03ae14aa13ac10b04e9029605285be8623138c24683108a0b12e404b432389320c8a182c3bb06090c6e14485f885bf16842e442bf878215f2158c3c90b8508761c7850482df08740b742af86460c8415782de80e70ee4039831a80a3014415f82b08bf709ac257444787f60fd42234179865205e21b2c283050e0d922fcc38f078e018a02dc283050a0fec1fa8395068e0b1c164805b088d17de141840107ea0e4c1b1806301d2132a2f9c05d0be517d6220863a8be70a0c14283990599161e27683b888af0b1423f84570a4515ce19b85728a0b0f1c1b144f583f613d227fc4ff073a141227ac46d094905b604e84f4807700ec20f816c8a3b14742c344778f0e0a2c3c044518bc611dc3c5414788a2051a2f1c26704c61df223bc2610f95115623b84048097012c05542c588aa11fa14ec2c5083200d414e45e18e56059c39645db871a11042f045d7888219322e9c0c1018e0c222e4c6c10ea2020c3d045c7810602ea2e1c33d07c116862d0808701021b2a2d0c6ad010a1d8a257c13d095d14be1308884895f094c12884af0e0207ec09f8694895f14bc128824904f212bc260c8850442220a256c06d0b410e861e784c111aa018a1cfc873106606c443c418b910200e644281a1034a068c43b88950072211a08fc06d006e024208ac115073e047a020c5270a52134c0c5403d807a01041b1431387ee004420180ed099605aa13dc56b03d215a41eb809d0546114c1d0831282f30b5424682ef04f61462069c38f078e034c25681790b7116de20e84ca8963018c2db816a895f082c25884af0a4916e6265842306c5034e0b5806301a616de01f80ec88bb099c22e830e85bf0b7c01040238722008a01bc03700760d8a2d9c441114907260f98528807300e40e4420d8a4a0834293438189fa02142f743778ad211321aec37707020b32050c2af01420c7a146c35d051916961da85268b230e2c1c687388afb11ac2be457f81060f0c08d457d89c2140a2bdc2a3113915c61d68610886711c4281443184c21dea0b7c03d084a05ba210c43308620e120e4c421039205ba182c28b060915b608483c50235158626d82650ab6026428d45538972140224ec49d0e1914f62ad853b81ba159a24ec0010db212741288700893b04e409f86ed020e1a4c387818f0e2214c424e84370e0e0ce41eb80f506960e2c25c844109b217dc46c827f03fa048c2dc82a10136234c385449d8d261c3c24285b30e11110e2218558892b10ec0fc84a8875f0ebc1f0448f850e0ee2244c35905120c22243c45b090d117645a8438889709ac24c85288887236422643ed870604ba0bac17502fd06fe1f681bf051910be04e85d30629104e04e8122882311ac3aa435d891215ea17fc88706ae218a17bc495091e1012092c10702490ad622585ff09b10ab607a82388557181c27e427b87d2187a0b4c16906b109d6270846282d323341b04143871a15fa053c55911b209fc02bc5d70245000638282ab000207843ce4045855e029c46940018e0a1d4c3d483bf05560f2c0998775020e04ec361839700020f84193804501aa015c3d28083022e15642af827f097a13ac1c5853b05161e8c19f87a7013a0b5418a806584ea1274177405785560f2c382839707c20c9c3a983bf02661dd40838437067a1e8c3d3827b0aa9011600087a906961c143a9813b0d860ab43d28095010620a406c80d7071601143d1828b0882212c2a98854808b0aac1e58705072e0f8419381e502661dd409d86c30cc21974159805d119e0cfc40180f90f4e02740a18825008a02ac02b806502d10ab615583cb0e0a0e5c1f08327069610dc19e87a30f4e0e24151844104f6169415d8055028509ee38281330eea04ec36188d904fe176a0a1c70502661dd409d86c3013a0f5c1cb81030bc603cc2c440018f520aac1e587050ea604cc3ba810702761b0c1cb83df0a5a1eb41c580010f4a025404183370286035407f853b05120a2c3d1845d0591050e382813b0d861d4c3d28083012a1ea41c582ab0f3a050c25a84c304f61e8c14c828b109109ee382875303ca04cc3ba8107072e01742ee82cf08760bd42f984d882871c1409d80950d861d4c3d28083055607943d488270f3a0efc0998775020e214c1ab84d71092213420c8299049a0174467811b0f3e03cc01684e3055900063d48705028603fc06a82ab0a5a1eb41c583df0ea60efc0998775020e04ec361827b0f460ce4000834b07ae03d417a85670ae215a213dc2ab0a5a1eb41c583df0e0a1d4c1df834b02661dd408383d7072e03d420982f482871c1409d86c3056a1e8c19c8441056a1e8c155852d0f5a0e2c1ef834b0e0a1d4c0998775020e0bdc02a82f50ad212cc26c82ab071614b43d6834b0e0a1d4c0998775020e04ec36180f505ea050c2b38569005a0d6c13d835705790bde382875302661dd408383d7072e040c2ee80f305ea099c2b4803108a6187c15184390ada1e9a15ac2ab0a5a1eb438281330eea04ec36182f70a72) (ReplayFast.packedGroup 6 0x7c077835505aa0ca40bc864688c30f2c09c846086ab0a0c1dd83bf077a193c3288533086e180c2eb886706aa226a2dcc13d012105e61e984e302f1169625c83608b3b1234452459b914e0f7c4504357850617d432088a710ce0d5c44d45998506004c00f821d0bf21314076431189c20f4c16a83108b2f0ef41b0448f813a2182230c4e7091d024632d80910603189c09d863882df08740b785f88123024431c822b0c960c0423086810b02138433c84b9078a0e2c1b0c50101ba0d82230c3cb09ce04cc2474301887611042f98672812315d4343848d09c6146430d835b0c3a07a412083010ce618641ff83fb093602b41e980130036192c08480910cea024c16a808307861fd423040918506004c143801b079210dc1a1853506120c1c23e809086030cc41c6844105460c022b9c57310de21ac0d1882e8aeb15d433b4581878e17da2bac13d0c7d0c2e18585588ae715cc0d681a710f515ce41e81a1106d0f3e1e780628ae30f2c1f045638ab215fa1c4c3890b010c062ec83008a5315d425c859888a712342bc436986d20484294436986d2000409e813f08a604f43804529800204f4294427b84f61132034c4e700d1153e151832d091a1672229c25102810da6387813d000100fe01f856282f312340bc8518862315c415f417986220da430c4127891a04a404e8126815f16f416a848d02f2153c30e80af0b2d0e9613d8453074a104a252c107061f0c3c2b98566802b00cc00a4315898a0c5207dc017003e03ec2524573805a15fa247c01b003e044c247452982721bb2053c3c3014d10e61c6827a875f0ebc04280870d1d0ebe34e80810dc504a60dc86210ad607a404e848d02510aa61ca833f075e0aa2190c321091610e218bc2a3065e0c5a1f5c3eb0a050bc62af835109d6184c28184ff074e0bc2282c5a50a510f8e11683e28657026c24c8320814f041c041832b014d117e24c852685c3117c1704077877a141203ac07708b601d40ce412b81ea09841c6809d021609ec0954541800207ec35e44af81f215020d5c1ab10d10bf617e88de83b303dc0ec43e58972156c1f28222881b0c3c040840c84d309a425744e5891a13942de454f891a136c2b985790bd1147e1e287a287231b4c09e86a086fb13844594367841e186428d43478ab6035410284b5043d0c8619e832086070df41b881028503150c2b741bf850206fa0f7c5fd06ce05ac18183910b95036e06780da82f70d1c0f74059873205ec0108059059110be04e842f0cc1145e0688112808f011c0de44e583da0c5a1f6c07307d908ee1c9823a874709fc0a281288677156430380610ab608ce06a823282e30e4c1e685b902e1015e13f88d900ad0c6619d854e862b0f3c27385168253166c18a40318252146c30d861f08a600c41d2812a82530eac1d1889d0255049e094812706da0ea41d5831903da147a032c2d5065602741e18083020e048c27285670ad612ac25e80648bbf1f1413287e2885f09fc46c842e860b0e2418245d98662177a08fc34d023d173e1c485d884f70cbc13d40cd87120332294c5cf0a5117060a285c2844b03d411244e5813a170418a447584da11d20ccc4db0a0501e60cc807886bb01741ae400989ca00221aec39906ba040a3d3c1ff030d123e1a7848e8f4b1b540f086d286430b6419047a388da140a1b1c29706c5175604e85d485af0b5c004442f813a10ba300c1fb0c01119e144846683b707ec0ed442f885e0db418b479f88da1e760fd84a885a30b6419d82a883bf101416881de80af027402b41d986fa03e40ec479184aa00022a2c2610f8d10560b5836707221512034c069082a22bc28b403d8732039c01e441f898a06f2119c4b50379074630c81d083ef08cc26c417783ee014e0298176883b107c20e80628b8317040dc81228eeb0cb4180446788ce0c1a3b1c3c508e214ec3a9c22d0a051cde22687c28df70a5c184460b889a1f0220dc41b0461182625c86fa8bcb110437045a18bca0c2229dc3c3010e046a27ec60b024d103e29d815685d3046c27f807b081d0a4e040811a806f00dc049404385d2182427e403d8526150c01b803d0085122623583c501060cdc08d855f06a213ac30985a084470ef411144658c0e184413a8313851e0b4c2444233846613fa16dc01d06250a5614a85f883370b6c0cd84648d3f1a7c19883390e6d1a7e34d832d0d3d07161b181c502d51d46116811a814f027416a80a702351ce60cb81cc8e1b09042af45c5810617142bf470b8bb61832383c4410f2d1c1614586c48df70eec14586cb888205a2362c38b07760d62361c2d50c290a6644c841f053105a61c6816885f30ccc17c46c1872a0cfc1f046bf8a761132178c60905e1198e235846f0d8906f61c781bc82f70a140bd46618a9602e232fc38f006e15ba32ec3df109d193604288568c2f11043da4615866e021423782ee8c17236c05c436986d21182050c341014103c607887b48c130a2425a85f88c0b136c27087ca882b10542224433878210ca301c3f507f61112210c4210889180623784a887e30fc41f984f88adf0e3c0de856f04390a6e161854305350bce23781fb010a20fa176c2ed07360bca2dbc18702fe10d445745638582158a111c38b044511fe23f85b68bff0fc41fe84c88557138413a82aa8bfb107420f836688ff0fcc1fe847e84eb)) (q (ReplayFast.packedGroup 6 0x1f7c032809d082604d42b5843703d20c5c3e940678fca041c09d83910f8e13840d383c50a8a11342008567005a083c06e856d00c20df4281807f00ce051c28e80da874b15fc09a4367873a0a4a1b1c1db0afa1852054c0a911a50c76044873084f704840a041ed805a07b2131c0990b85082e135845e815f0cdc23584db078202ba02dc10700b507be2e08562832b11ac19b819483db042429d41b38d7e0afa044c089027a1c72044c245011103ee19880fa811304f4044872683170c2c04f4089827a022424e824f0e39022609e86e703160424001827704f209f409f813901120e440fd81a7110a1e3c13287ec831714c413b8279027e062c1c881fb0a5d06c630782410f3d06b608a81ab853e02ea0d4c48d03d9069e1e2851f045a0a4a0d2c0f504f5062e09c86f6813f0424149408989c613843f6407981120b74088809f00f1022e044808a8313103c226412f89e604ba0b7c3a50b1104d639e813d0fb104be086826f0b6a04bc45f4131878e0e3c1ed806307f5010e24684db078211ac16a85790b5a181c0214117871e11fc20e83fa81db0f2411b4075850a0a1c18e801280770ccc14582ec807306940d44003827a00ec1298003093a082c128827904ee09f412487130e3a138c13183bf0072042420082310dde165409a853705261a5201dc2510bf61c82001c25304a2000c00cc42702dd000e12984fb06d2000c00c807500f609e42fd827704fa0924128820b00761ecc09c81090ef611342b3802d02360e7401c840080eb06c40d680748077082c01d8109003209e413b827d04a2138c0c5818906ce08c203ac01904f209dc12482530ae61fc407681848077092412884388033094412485fb06c6098c133877702621c4a001c27d04f21fec03a80190a26145413c85fb04ee09f41248251031621cc43f8363034e210400181ef0076045c13187b080eb0064284851504f209f4124825300e906a61f681a9036606aa0d4c82d035220d200cc01904f209f4439887f0352105a00cc24904a6094400c827904ee09f426043638f6604e4218423f84a60d8a104c1f10ab106c613b87f904f20924129882f0ae603b40d840758ff601d20d7c5c10ab106160d7883c800714241248253047e000c104818481db14542848074806703fc01980ec836306b40d888748803042c20d844c841709442004209895a04d428b4019841608241fe8019033906be42281af105d0e7e0fc839f035e06b442b43ef87de163220bc27d04f222321dac49709a611d2166c41705990c961da852106490ea619b846b07510fb60d2887110fa069c41f43e9810614dc1f485a30afd000e0368002825f0dec1f6407380e604ba1fdc5f90aae06f2182c8c906090fae1e8830c87530ea41d583eb05dd05ae263816a87eb0fd420c84610e3a12e422384e7099a0fec13585310272225c13086ee844f126411382b0839313bc2788159039110661fd846108320fd4223813906762364247414f82120f143a8855a829b05340a781f4891f11343774461827a0fea22dc00d0b1d111e27987af09e610e609e871288331d64200c13d0db50ffe24c82a887f7139c279825880c7106420b806287eb139c3de813d0e3d07161c781c486db05ec0a041e5867a0b642d4842a830306040f24365849600021b1c4fb06d106960d281ad0362068c43641a5834a20c40d08838834b06940d7882a86af12e438240b983f602e21aac36500250d3e19885d483b70cdc0ed4301866e180217fc3c70cbd07b628c81ed062d0b1629e844c832b0f0c0ca83a9074e1d4c2bf41958786020c17785c509d60eac3078502831f041c1494129879a0d8a08bc2ff111d02ae22d80ca803f1e2400dc4b90f0d005e1df807f01b2045a009c01f0c7215d41ab8013003e0484200801b07ea005c2c084c9027602ac34086790c4e12e404e886107be0cc442f405b89b61d8a00fc40100260fd402d84cb048a007a07dc09d09ca04a41b6841280b7004c02d813d0c89016e2ba8357003e004c1a78301031e005c090801b00b602ac1fa84b901f614c41aa8437058a123c0ca862881f70d5c1808121072a10041fd84d5027a03ea0c7c2830bf21a2c02d8391020e03d40c780650d1a1a2429884368603004c2ba813d0c760a0c2fc83ff0c06110418043ff8c8212e4322434f8c9604f43164301865a166a0aac571072e0502049c48d08b9004e223801f06ae04842ba83ff07f60c04343849b091a004c1ef80930ce6016c0aa814081270acc19684410c06227a009c0130ce6180c2d940138c96004c00d843700b619d4049862701062162180c64b069e041429680f50602104c0328675086e10e433940b9810202e2223c249003f007c338801f027a18ca1abc357088e04e431c444782660d5a1ccc5bb0c36153a1abc659027a18ba1aac5310b910d3e143834f0796161a093c331024d0b1e198812882f30214427415587320a0c14282c705920174223409189c616ba00fc091003e04f414186410c5a08742fc85990212035425a86450ab60f140aa401f812215d40098401003e0fd41a583530b7203bc1aa817909f6138425c84c90c5a04242ad83110c0e18f40a285af0c8e14c421b860306ad05e62dc862d0c8a04242dc8091045615d41ff83fb0a66118424d81790b3a10dc31e459d8c06191c2fa859c82f308ac230801306a6) (ReplayFast.packedGroup 6 0x137413f43b18246104c04d88d30f890cee22682c511b212e419d803080cb1c8c130844d00ca1bfa1d3c06d0e1a1e7a1b2c1fb082d02ce429881f0166222a195c2b905461cba160c4e3016108b6116872285770cac3994297852e1b5a01ec34d00790a5e1d386ba84cb1c8c13286f2831b1ca413286f88223122c0c64021852e0444010422d855a1bca10cc7350317062c34c4201820603cc11c86d70886027a014c109005106be0d7809e80530354014844c83ab05fc2fc40a18de61cb4391810701420d920e9c64901f5070e22681908313063c1de83990311051e07781d503a6051a0e0c72d02521caa02cc25b0386070433787c300b2152418641d9887611040c382cf0f2d023e04781d88393189407dc23b01d2131c25f80fa82ff061c0bf82c1086a235a0d3c10709b60aec34b81a70e05038e0e4803080f301e410080e3037a08642db42038e5a05ce18e869882bf080c41f40bd876a09b40a6847502e6134411680bd045a10140af87388753123419884f4833311ac0cc4179866e11bc0bc417580461d62071c21702ea038a133c4090de501de39a826700ed0e9e13286c886af1d9c1ab876480ef1cd439980770e61026604c8286874b12e41af43178062063a143c3bd0aa50a161428287062d0e161d885e68203040407e8384874708f41b982b0873b1abc04e87688737042c18843998972063a0ccc3c103310e4e3ee83930f050d561aa87ea872709943e1437d86fa0da4237877086fb11b420843558f9a09943c643518432085c20a434787e60ff4240432d89b6169218dc3c3078a1f6a02dc7e5026a016c3c343158e5a1c8c09b86f30b8607b60f68618860b11dc3c1422387920f541f5815905a61cbc1d6861f0b5d066e0fd819a823b0efc11185cd01860d44306811d0756154a180c4410b490bee25c873085db1f1c25c87c8856f1e240a7877c85271aec041878284a7064c18483b7060900f620e83048047094c01e802300060d5409e871f09b6041c09f81a70d2906ee236846f0e7d03c626d84b90716038622083608047094c01e83470046049c083832904f603843db81fb08de029c2bf83370f72157c25e84eb0482171c176830100aa10ec15b80f08047008c0838031077e1c5420680e08047008c093c13b0e29008e14981210282067c00c838f0242095c276831505f6049c1c783670376189436880230d9a0e34220832d055e0e64151839f06b60ae4286831a85f7144c28785f905f605521b3c3cb0562143c0ac4127820e07c4093855906cd0d7e1f1806c869f11b423787da8653020404386ce861f0d3417180ed0bc20abc3974293833e097a129c34f0f7d015e083809d0172152c2a68057005a0e6c1494225810204ec36b403d86be0ca427d836904a600f2093c267044900f627d803d06d1038609d86c6806f0d3401b403d8f7e0f2c083871504ce04ec363830f03e208943db8559073a11f408d812700f605643dc4023807a0384011432986be0ca41be813d08121c7a1bec35f06520d3e09e872086531ef420487be858f0c743e142bb8b820cea0f4c2c7091a0d3c0f4861d0b150a5614a859e80870ca402140b188820e3419c81a907320a8c0cd835b01620aea1afc34706ab04f409c86ee868f1c540998778812f0f1404b432b88d61cb2190c4b5097208ec018431f8972053a18ac095079a047a178c3bf078604d2157c32d033711040cd423382ee08ca13fc43d037d077e236807f00d906ee1c7828300260d541e7850b0561066e24684a70bd209fc0a2854e80eb01d415740bd89ee066a035c0bd00d503be27980ee815706ec055418f81121daa073c39301cd01b61e2818e806f01b401b411182220b740ef40fb81f60e0c081406380c61082050c46b01410a4614d821c825b0f1c1c7834d09ce0c541d082550906174422c812d0a4d08ce1388196842b084c10a81bc841b131c14a4167828a0cea094c0230436059a075c063088901660758128807b0f1c1a68437052200f41a1842900da01620e4c0d5083d043e01680dd023208cc27f40a1878a021c178853a81170d141e3834d05b203b4050810f01161bec0b0419783920832022c04502c203b20b9c19702e5039e0738128831b128c2a385eb074e063207dc0fb08e90c7604183a909110c5e18f8012860b116424042f587a617b2168c083060a0452137c3d106bd06ae0d5809e84870cc405c848d0746152a0f2c3c903c908f619e84ce80cb05742b3802d041e0192116c47b08a905de2618479047905ce0bb85ee82b30cf42154147828e05ca0a8c26f117d052e2da814784de0e0c2c940ef84de0434121401d82a2004400e814b01de087a07dc49900260562032c0dd00c901fe11684fe80cf0d1445d406586fa0d1c0304031863a022403f808900ca1f9c18e810702760e44018830f026900c608383d505ea117407a82670372122c24686210fbe0c8419e82d10136133c3e982a1071a00c2032c067063a02241cb813302760e443c381070a5a15c407a80650f8e11342b3802d074a0d0c15887d302561f7a033c31d0112019c03fc1330f0d019e18e839701121f94083813b0722019c3f3853501f61f7c158814680cf022418e8067011204ec1c881070fca03d43dd807f028f122409a407f820e0f141258001031e156446c841302460cac3ef406584da041c45f848b0932)))) (q (q (ReplayFast.packedGroup 6 0x14dc09980e300ba1dcc0ef86bc81c71b34036878081bb09f427d825b01ba1d840c8827d01c606cc3b340e384fa1abc00b80550792038c11d80e90252087425a876505120e342208339056a0af2071c3c909c209f41cc818f06960e2c1de82870c0e18443068275051e0b4c1ac8289009e0d0c2e7876481bb04cc13e84fb01ba038c01883c70642017c07340e3897213ec07180e785260ada071c4b900bf039c162805e81bb0f1413e8397002e0f2419083df01fa0374018834d042a04a410684210042038c07340218f021df41c684410041038e071833901cb0cec3e040e386761f0422085db01ea224c2b48221024903361e284410b9e03342ae860d05120ba206ec38b06960f7c1e48321078a09f400b80e300ba1e542ad814f0c0e184403d828f0ee609d406e835905a6119a071c27d01c60392073c6c906761aea071c44107920f1413e84fb04b6038c0b482d90512013a071c0e30b9e03963e0833b0f01038e2b4860d050e156c1d586c90efa05b43e240638ece00040bc86ae80bf0f14163404f860e072c184404d855a1d2a005c543069a002c02f804f009a018a06fc38d088207da06ec4e106960ef425c828705560c4c30840bd8b821f12059c4db0e5e0ea422985e881431a6439a872b0e5e1a7c0cd408f8b221ccc395872305f61cc427084410b2d01fe16087428053136c0584017805209f400b804582761b7a014c017026e09f400b80290a5a0f7c09d86f300ca01141258714808b08ac09d86f3020e1ccc000825f08da011403cc0a10e5a0bec03f853a808b11b431c8637008a04a403c86fe808b011401840658e660964032825a80fb0f1401882fb06961b14172827480eb13841e2803105f60d2c1c584650aa500a613e80170a6a008c27d850d0a1e141c126825506d20f7c09d86f30e6a1c8c0838265062a170c27182390b8218641b58559041e08c402c807b03460e14111830f0051016602c811a803b0fdc20184c9003900862708360802f008413e801700931b7c09081908043005c13e802102661c52010c01704fa04cc010807500921a6203ac24d0e6501260108017026609f402480618a5a1cca024c017026609f4024853480b304541df80e28093095400080810e6a0124018841f01aa04542ac8145039e1c8a024c001077e062c3914021802e04cc13e869904fa13ec29a801702660f7c1ee83d90042092c08684f30002020423681fb008a00c410a811f007a051c41f4045878a0e2c25c84ff0c22183414784b306b20e2426c828905961caa010c27d002e13ec29a825b02661bfc0ae8021005b08541e2831d0c7218dc391872d038213841068441071a0ce41b084b50bf206f40be828901aa01842ae835b05720a84151872f05ee08f2010c72309c20f1401882fb07160d8421d87a6802f005c13e8759002e09f4011852d0f7a005c13e86c70ef2005c13e80230a5a096412f83f507be0f741ec81410046041c24480490f6e0f1407383b5069a19ac08380f50cce1e4c02281ff0f72104c2b3802d0236046403d80d5017a05c4081821d09220fcc07c80f7004101263358107091200c4266852b071601bc33387b701aa040c3c98383011e11d424c81ff0f720cc4059401784fa005c36f839704fa005c3a586af0c9201243b685070a2214b412682550ede1d8400085c307be08e429c861d01e6026c1ce82410206039406f80750916076c3b388d306ce0de42564049872e0f5c27d8535003e1d84125800108da03d41ef83d903a6063c1cc834b077a0e2c27f86070c2218340fe828f09660a841ac838905120b243b2401f83120f1c11d81c3096a159c2b480dd057e1d9c09485db0ec9005e13e83dd0282007c00b86d50d761e94296824d04aa041c1df86d70d92000410085c101aa155200bc01f04fa050400b87890a5a093412a81e10f161df4000803109c6042404083bf023615640a285e30a35005e00f827d02820f641ee83df002e0934125867d0a6a0004040804701f600c2023c0f5020e0f5c1a583bf0716046c2ac88d903fa048c20982a101360c8c3f0401784fa005a014c3bf0061005e08380170f9214b412a81e10f96000401881f101020efc11a4017889a159c016801704aa07840008031077e027a00bc107089a159c016857f0ad2096c3cd87db02ba0024018823b025212d42ed87d4801319fc33d844d0ad206dc2598567119a083c01681b904c203d408383d706960efc1c5801706de00a408d811900fa035c004835909b20a2421d844106ba1f52004c4b5097612dc10f8205045208bc024842d0011007e13e814107b20f741ef84fb0a6a0c8400f86bb07ae0b14364824b000211b407a81c909fe00c4303860d06960e2c25984d903fa0e2421d82a1059e1b3200fc14106420f1418e801f09e6092c000846d010207ec0ef84ff0f061844307853709d209043b9811b022a06d408280d502a6040c2ee8303070603b43c283310f3e12540eb81d8803f0f1418e80590efa1e0c270801f047603a40948047096a1c2c3c0401f89c20f1427d8031003e0e2c1f2836101aa10ec22085dd059e1e0202cc4fb04b60f1418e833b0f8619c43ca815d04fe08ec103812901f203dc02c85b684ff0f1418e833b0f8619b407a810709f600c4176838b00de035406c85dd0762159c2b488cd01ba12cc1ac828709fe0e2426c840b089e) (q (ReplayFast.packedGroup 6 0xd341c7813904f2000c13b806100a20fd416d852509a6134407581c508b6005400c82470a2e0ee414a84250b6e1bf200cc019030e1bf2028c00904ee000c13c853f0026093c106806500120144318819680cb004c321819680c3008c0018245049e0184004800304f204e429f80510e22069c3764063805200b400484370b2204e403180650d3e01bc38d86ef0e2e0694389406f8272002421b8247093a1bbc025871680cb000c38f4063805a04e40148089001210dc1288245049e018c25c849d0102053c0ef86f080c71cec3a186f902561ca2030c7450e5201fc39d405d88da044201ec2770079014604081fb08da210417e8416809f0944011404b88820e9a014c02d0006002421b86e1005a1a3c37280290dd61104197862b00261ba413581970096022410686da809712e41de86db048a093c36e86d90362055a014c009086e1b84014824905821b72014c009086e1b8401486e8807b08340cb402d801200b401e833d056205541b980a8807b050436f802d001210dc01e871509ce18dc0098232807b008c0508790805b002401e82270096096401e8009086e1b7c34c8733005a023a025c141007a13cc00483c9086e16d4086814b02a20dd41bd83b901360f840f582d3064e03bc02583170e561ccc397838905ce160a025c21501a500f6004803d0e6a012c3998605001210dc36f804f062e014439580b10e5d014636486d102ce0242027c3c50aa618342e7872a80971cd439986df0046092c00080b30d3100f615883730152050200bc7850f0e0eec00b40358daa1f243ea87e109c602740d4401785aa12341b14009802e09f400486de802f00f4004827d002e01840114017806a002400b827d008d005e01e800904fa005c02a87330a1a14b412682550002013c018841f01aa1a6404081fb009606b41e183390bc1013e00083bf00970864391403d801209f436f827d00121c5401e827d006a0024023c1370de500f613e800900960f24171827d008e092c000846d09f614d4279803500121bcc34c810d03f6020401e8699010207ec23683c505f600c427f838b023a1844306860f01b20a3c25985cf09d20d6426c81b5087e0a34002404784fa0024023804b878a080a023c00904fa1a6413e84fb0a6a00b4391810909c20f241e284fb05f600c4047815706960e2c1ca83430c220d84147843b029e0d6403d828906120c64169872f07a60eb201ec215028e0e3c08f803d107d00d6004827d0dbe09f40048715009614b4004804f09e6011c13e824b000208ac083812107ae1ccc236807904fa092c000873308da18dc00b80c7017e0a141ec805505c6014401a808b0382169c397838d08821dd2028c2e300021ccc23683c50c6a030406382fb006213fc1a5838b0c0e1844306806f051e12cc06c83590512174c1d982d304a6118c20384dd09be173c0df843d09b1013e025800904fa14b4032404b801209f429a8023049a04841168734808f09f40908009028100d61e2810e801304ec01a852d04fa00240ba4035801209f400b805504be096429a8133006a011c3b686d50f121f6c08380a701060cdc2bf87e10abe12f42e380b703f2026c13684990be1011e3ac86c7032a1eda01ac00904fa1ef4004827d0eb2002413e853507ea096412f86c7002e09f401a805d0f2500d600b80ff07be0f141e4827d0a6a04cc1cb804705b2013c1418289006a012c29580310d961ed2025c34d02e208dc20184d1095e0582023c055008e14ac01887b90ef21ed419881070199011e07f834d02e208741fc84d100a20402004c13b00c609f4004876d0a5a09340998761009a1dba004c06304fa02d429686d50012092c0008081008e0d3c04a87db090a0cdc32e404780c609f405a852d0daa002409987890496000404084f3072e005c1e483df01fa011c018834d0252083408f87d50842110419c884c8013018c13e80b50a5a1f2412d8133021209f429686d50f1200243ed84430afd002613e852d0f12012c004803080970f2413e852d047604a425a87d50bb60dda004c01704fa14b43c486d507be0f2433e868106a6002402580e30bfe0fbc03d815903260c340288423076607cc0804009838e00243cd404b86a6005c13e852d0f121b541ef83c901c601ec0ac8193061a1f8414e82dd06620274025885d09ae217a071c0470da902d613e80170a6a143c1268255026602d206ec081035502d629a81e100620efc00080b5012a0f7c06e82970d9e1b5c36481ed0b0903760bc80bb8f861e0c0d787dc816b14d40f08031077e000402a80dd0dae1f2c3c5822503f6027c2af84bd016a02ec04d809d06721f8c46187d681bb00040f08031077e037436480df855a1aea06ec08101ba1df4083820900b10376271809f0ab20514228851a80c704ec13e84fb01ba04cc1258397002e000423680df012a121407380e3031e018c1e380e902d60a42071c39700620f1c2a180e9064215bc27f82b30c2214dc07140e7812a000423684b909fe18443068537051e173c07180f706ad038e27d848500020ca4071805d0a82057a06fc0dd049609f4000846d0266005c1e480e701f2063c11d8129096a037c3b240f9879211b413e8321006213fc09486110c1a14dc259814301c5039e000846d097213fc30685cf01ce1d9407bc05d0e99039e000846d097213fc30685cf0c22) (ReplayFast.packedGroup 6 0x53c3e7877f06be1e82013c0810e11008600380ad000a004c1278095078e0d44122801704ee000c13c8139071e0da4040802706aa0da400380ad012a00244198841005a06841cf8021015620ea013c573030a10742434017800a00240098003027a001c013802b002e0f1c29f802f022e04c423585e5114500be19f875f015e1b9200bc005027a005a015c003027a1ba2013c0050012000c09e80ad000e093c04a86e30056009a016c53f096a135c2fc81bd007e2152015c0850db1004e002813d00250086056809506d2021442d4013800a000c01080130062001405680070046093c04a802d0e8a12e40158710805b001c0568013000a008c12780950042020c018802d000e02b40028023049e02541228009027209dc0c6884680271bac002808900420014004838b0776004c266875d09b612e4280832d0c0e05142c58279093e223a009c0ad000e00241278095002600b625c849d0057001c00480850079004e0568012804f12141be88568043001400b804f000e1d0400b8007026a001401080070046091439f84b90ac21c92010c005000e04e437a4017800e1b8a002c021072e002400380050fba1dbc3418685002e04cc2b8878b064e029c08387e30afe0cfc2ae855f0fae0d6c06184eb00361f9c0f08022803711041c6808307860a2c16882f90e0a00ec17580d901ae0a9415384bb096e11a416b40178ede001c01a87dc800b0084002801b002d009607f8280803707840ba401782ea00840048005000e093412a8001072e15c4193813300360bc405d8017094a0bc4182877d07d2187c2288584802f0cfc00b80a7020e07bc3e2401b809a1d82002c1750042002400d853f064e0f1c1a98397000e0d4410a80e9047608740b584b5053604cc004800504b609cc228819f102a219443b8891004a00bc10880da800b002405680070456092c000809500560ca441988291006210c01380cf01b6154423984a10aee05241f3800480571d9c3b681910702074200dc007004205d400d802b00960bc418e802c80971f0c3ed81350a5204cc1c9402b8ece1d843b6818f07760e6401581330c0e17043a5401b8042092c0258007015a092c0008329012a04cc02d8051094a000400380090f12006c01e40518fb60e943c1404b800e02b4004809500021d9c3b68085073200f6238885b10ae17fc065400f86fa003a010c6df00421c8c39a80230dbe0424003872d01060f0c27180ad001215fc2ac855f048200f439983cb04aa000404a87f705ea1cbc360872b066a11bc220879c807b001c0ca872c806b06543f4402d8f921db4084830b0afd0086003872d0dbe008c1e1824d00330c74399401386fa02541b4800f890a1932006c3a107f5001e006813d0276003c363800f000e00240068397056204f43dc8437079204f41cb83e1064e004a007c00f005a001c1e48009001a0e5c1f08327056204f409d843704aa09340f0800100620d2c1c580190d9a1b4436482a307ae03d444e844c8033041c040805700b2110c3e2400f800e0f24004800d072e0f8419382b1027a04ec21b800f0d8e1ee4009c09d00321ed2007c007001e00b41e48009001a0e5c1f08327056204f409d843700261b3436886d508820f141908021058a1b22010c2a30069004e003802d07920024006839707c20c9c158813d086e004c000824b00421f8419d87c4804302741cb83e1064e006407287d48027015c3f0804b0fa1001e0068133027a1de4007802109ce00240068397079210dc0348133027a1e0401682b10f0a0a8c1e98441071a195409d86bb00260f841938255049a07840bb80010efa1e1c0fd808102120d2c1df805901ba156402a877303fa03cc0818213042e086c0be818304de1ffc0034021801a04cc09e87890ef20024006813d079204cc016839705621e1421b8781078a0a8c220800f07c20c9c1908021006b092c136800100ba22fa007c02d004600b40048437001a04ec09e8133072e0ac401e800f0da2024c36b400f805a002421b83c9001a04ec09e8133072e0ac401e810707c20c9c0078255049a000404080590ab2157c25e80b9013a02f43f1400f801e00041258035064201443f185df012d014630283c500a20e340704035806a1fa2028c7d703d21f52007c00f0fc61f84190835e801f027400782430fd100f635d87810f0a1e2c0588023055e136c0fd87910f1100b61e48009001a0e5c1f08327056204cc09e813b086e1abc3a587650ed20e7400cc2a3071a0f5c07a816e801b003409f871500120034033838706ea0dcc09b813f068a14fc1e484370032093401680310de61cac391834b07ae028c07a844d0af61cba016c00d005304fc36f40198dbe1bcc399807700e2096c391808d00e900560048070801f01b414f80b8801b0024016801505620dd42258015005a002419e853f0112000c1d1848b001a008c37486eb09b602642c5400d80120ac41b988d307920cf4001813906e214fc16c83a3086e09141278019001a003c089849301da13e41f8834703c9006603585a0802b00a40168015003217ec00a8695002a00b401480190c46004c004803d002a1a8c01682450d2e138401483c5001210dc34d838d0602022200cc6a5009e1a8c00c8023011209141278139034e1a4200cc3bf0d4a002421b80f10d3500560148013005a0f24004843700c6))) (q (q (ReplayFast.packedGroup 6 0x2c00680070002093c04a8009090a12740438020801b0004127824500160224003873f0e4a1c241d7831e8003003c1cb800b001a0f2c004813b000a00041fa8007026615c400880370f6e1b1c0418017067e01a430b885480230c9c0188779020e1edc33286690d8e15fc00b855d0abe0cfc1ad80c309d6006c3da400f80021c52006c001024e002c0008005000e002438a81330f6e0c6c00f8015032a1b1a000c00b000a001c004800f0242000401883c70022139c0f0836d00190046004800b000200c429f8327078e001c1a8800f020e0c6c008813b02f60d0406480c5018e00bc224872d0e661c1c01687fd04961e54188879880230024005800100620f1c1c7853f001e04840028007028203a411d821d02d612d414d8011002a06540e4805e802b041c36a80a70afe1f842ac88d9004611343e4401180160004018800f024205041e38007047612d400c87da8003002c0078107000e00241df8015072e000427d83cb049a09542b8813b06d20c9c19480590ab2157c46c84eb0e6e11bc01d82ef05aa0044360860a8003005409d8025001e002c0028009004e12e41c5800b077e003c235819509fe181c3088537051e0d641df834b020e14ec08d800105ca092c13a86c8804f041c33d867f0daa029c2bf83370fc215742af835b018613ac00d83ff0fa9009600a800b001e048400387db097204ec00cc6cf03be0004125805e802b0e2c1a9800b001e048400280070012006401284fb079609541b6836900d21cb4043846f0e560ccc1458441007600542d8834106b60caa012c00b077e0d4c0078107000e1cb439984b9057613fc30386110a6e0a3c29d811b000201f41258722803309ec007c00b000e003c01880190f060f0c379813b03c2007e00f86ba803300240028007025a001c09b813300160c6c00c81730e65006600381330e59003e007813b008e003e00583bf000e002400c87830cae194c35d8337004a13ec1e5824d04aa1df41b4809f0aba157c1ad80c309d6006c30a878105aa003a012c783077e007e18e8788803304cc34c8019000a002401e801909f609541b48005003e002c003800909ce0f2c1df815b04e20e0c1bd856500e6041429d855f09d61b0c39740198d32007c00583bf0031007e003872c803b1a54053871a802311343e2400f8d821e12005c011001e007411f801d003e001c00581390eb61d243ae81b30ead007e005801d001e091c3a7401d80161d62007c19f0016001400f800f0bf60972007c00b003e0074003819f012a1aac0048005000e067c134800e803f1abc004819f0016097c003800504ae0f2c0978155064e0074042874b03f609b401188bf0ed2122c217401d800e002c3ad401383f62232005c00b04a20114009401588820ccc14c85aa8027002c12a84fb06d2093412880350242009c00481550282078419386af0ec2063c04281fb08de042c130844d09fa159c1ce84ab067e00ec3b2400b8016004609d80288017001c008824f090a025413b8279027a0054004801f003a14fc1c783c706a2002c0178449049e0014004844b0932134c282814d00a6004c0c0401d8022007c003824f04f2121404a8277027a007424e8013849e091400280090416112c24c84f106fe134c28280a5033a00e40fa805302c618b40204011807e004c12d8035024205043b68397002a009c00280070012126402183c701d200942c0856f02061774008835102d60bfc1c1819708ae148c19281e703ba0732021c7650c12063a01fc015000e00241a4853f007d008e13681e2802b0014004801507fe007e0138007049e09e400f837d090a025409e8245006a002401183c706a2105c1cf86d880470f04044849d06960bcc359839b0d59007e01186b4802b00d409081410eda002401f853f01d2087416188cf0706005401a801f0ec1005600a8004807f004c01a876d03121d82009c027000e092c04a80070012004c3574035806a04fc09b874a806b00d4128874b04a2012201ec27109321592006c38f098a003201ac027000e00240c880350e961a9c1278095001e1d1a01ac1390dbd009e0038027027e1d9a013c007004e093c12886b10eaa12141be8364804f001c3b34023812a12141798368804306ec42b40178f72029c3bc4013800212141a7864c800b004c0028023002e094401080270dad00860098023002e095427d8369049a09440028007004204ec18a4021849a094436486990266037a00bc017027e008400b802782761cd2010c017027e005c0098027004100be2db81d4805b00042428471073e16fa013c13b026e099a010c01702761cca00bc0130012001c0028023002e093c09e8485012a1a4c0dd83af10ad005e0098023000a001c004831b0dae1b3c36a8017072214fc1c783c706a20c9c021819908d61b44306860f067e12cc12086cd071a110426c84a9096a0c840fc85f90d7a002c0bf40178daa136c1a585530972181c3088699028a0a3c099858b0e0a1aec24586cd020e0aa417a86d08027005c0098005027e1aaa009c005000e004c00b8251048a093c010813f0d621a9c35b86a90d5a098c2194021827e1ad200bc0050dbe04ec35740138272001409b86ae800b005c0118017000a00240098277027204f40568007048a093c04a8021004e00ae04182150012210c1108846804f02b404a8027005a) (ReplayFast.packedGroup 2 0x2e0078001049e091400681390016001c0088015010e004c35c40158002093c007800d0022198c0038095090a002442b4013810e0b7c19d83688023001c0058001049e025413b802a801f001c000824f090a002413c869d0e1206ec009400d800a000409c800b000e002400683f50e321bbc105801c801b)) (q (ReplayFast.packedGroup 1 0x40018001027a001400080070012003429f838f078e09dc00583f50a4a149c1bf84d1038a082c22d834d06920b841dc80d1096200cc0b282cd0995) (ReplayFast.packedGroup 0 0x1027e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15883 : (runProg 6 (evenMask 217) (s15883,get4 s15883 0) p15883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h78 h80 h87 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u26 := (R u60 (R u28 (R u27 Z1417 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1420 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1422 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1423 27) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s15883 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6725,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u87 Z1233 87),(R u113 Z2518 113),Z3864⟩,⟨⟨Z261,(R Z7611 u64 64),Z261,Z261⟩,(R u49 (R u1 Z1688 1) 49),(R Z2782 u120 120),(R Z4584 u32 32)⟩,⟨(R u80 Z609 80),Z1987,(R (R Z3181 u30 30) u64 64),(R (R Z4953 u12 12) u26 26)⟩,⟨(R Z1037 u92 92),(R u107 Z2239 107),Z3501,(R Z5268 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6873 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u28 (R u27 Z1361 27) 28),(R u113 Z2555 113),Z3886⟩,⟨⟨Z333,Z7835,Z333,Z333⟩,Z1784,(R u56 Z2853 56),(R Z4745 u12 12)⟩,⟨Z724,(R Z2046 u111 111),Z3252,(R (R Z4990 u12 12) u26 26)⟩,⟨Z1096,(R u45 Z2306 45),Z3639,Z5456⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6981 u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1503,(R u60 (R u56 Z2645 56) 60),(R Z4100 u12 12)⟩,⟨(R u80 Z390 80),Z1875,Z2989,Z4802⟩,⟨(R u80 (R Z824 u78 78) 80),(R u112 Z2084 112),Z3324,(R Z5035 u12 12)⟩,⟨(R u94 Z1135 94),(R u45 Z2337 45),Z3688,(R Z5708 u32 32)⟩⟩,⟨⟨⟨Z192,(R Z7172 u64 64),Z192,Z192⟩,(R u27 Z1584 27),(R u113 Z2720 113),(R Z4331 u32 32)⟩,⟨Z489,Z1939,(R u45 Z3115 45),(R (R Z4912 u12 12) u78 78)⟩,⟨Z923,Z2202,Z3456,(R (R Z5138 u32 32) u78 78)⟩,⟨(R u87 Z1185 87),(R u112 (R Z2482 u111 111) 112),Z3767,(R Z5772 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6787,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1301 u91 91),(R u49 Z2526 49),Z3874⟩,⟨⟨Z277,Z7674,Z277,Z277⟩,Z1731,(R Z2786 u120 120),Z4628⟩,⟨(R u45 Z628 45),Z1991,(R u94 Z3193 94),(R Z4958 u12 12)⟩,⟨Z1042,(R u43 Z2244 43),Z3531,(R Z5275 u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6916 u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R u27 Z1386 27) u59 59),(R u49 Z2576 49),Z4020⟩,⟨⟨(R u87 Z346 87),(R Z7851 u64 64),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u107 Z1815 107),(R (R u56 Z2866 56) u64 64),(R Z4753 u78 78)⟩,⟨(R Z749 u16 16),(R u56 Z2052 56),(R Z3262 u111 111),(R Z5010 u12 12)⟩,⟨Z1102,(R u45 Z2310 45),Z3654,(R Z5467 u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7016,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u94 Z1549 94),(R (R Z2679 u120 120) u124 124),(R (R Z4150 u32 32) u78 78)⟩,⟨(R u80 Z399 80),Z1885,(R Z2993 u124 124),(R Z4849 u32 32)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z2098 u120 120),Z3352,(R (R Z5060 u26 26) u78 78)⟩,⟨Z1140,(R u112 (R u109 Z2357 109) 112),Z3712,(R Z5715 u32 32)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z7411,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1602,(R u56 Z2737 56),(R (R Z4431 u26 26) u32 32)⟩,⟨Z501,Z1964,(R u109 Z3137 109),(R (R Z4919 u12 12) u78 78)⟩,⟨Z931,(R u43 Z2216 43),Z3463,(R (R Z5150 u32 32) u78 78)⟩,⟨(R u87 Z1189 87),(R u49 Z2495 49),Z3826,(R Z5788 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6833,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u94 Z1338 94),(R u49 Z2531 49),Z3878⟩,⟨⟨(R Z294 u78 78),(R Z7711 u64 64),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1768,(R u87 Z2828 87),(R Z4734 u12 12)⟩,⟨(R u109 Z664 109),Z2017,(R u94 Z3200 94),(R Z4965 u12 12)⟩,⟨(R Z1065 u23 23),(R u107 Z2270 107),Z3575,(R (R Z5317 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6942,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1490 u30 30),(R u113 Z2603 113),(R Z4062 u12 12)⟩,⟨Z359,Z1833,(R u113 Z2937 113),(R Z4760 u78 78)⟩,⟨(R u80 Z809 80),(R u56 Z2059 56),(R u112 Z3300 112),(R (R Z5015 u12 12) u32 32)⟩,⟨Z1111,(R u109 Z2317 109),Z3674,(R Z5602 u26 26)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7024,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u94 Z1558 94),(R u49 Z2688 49),(R Z4184 u78 78)⟩,⟨(R u65 Z437 65),Z1889,(R u107 Z3037 107),(R Z4861 u32 32)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u107 Z2140 107) 109),Z3412,(R Z5091 u78 78)⟩,⟨(R u87 Z1176 87),(R u109 Z2363 109),Z3719,(R Z5754 u32 32)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7430,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u87 Z1618 87),Z2754,(R Z4516 u32 32)⟩,⟨(R Z510 u78 78),Z1968,(R u109 Z3145 109),(R Z4926 u12 12)⟩,⟨(R u27 Z956 27),(R u107 Z2226 107),Z3488,(R Z5170 u78 78)⟩,⟨(R u87 Z1193 87),(R u113 Z2507 113),Z3831,Z6070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6869,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u94 Z1351 94),(R u113 Z2551 113),Z3882⟩,⟨⟨(R Z299 u78 78),Z7818,(R Z299 u78 78),(R Z299 u78 78)⟩,Z1778,(R u87 Z2833 87),(R (R Z4741 u12 12) u32 32)⟩,⟨(R (R Z694 u16 16) u30 30),Z2022,(R (R Z3232 u59 59) u64 64),(R (R Z4983 u12 12) u26 26)⟩,⟨(R u87 Z1082 87),(R u107 Z2277 107),Z3620,(R (R Z5375 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6967,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u94 Z1498 94),(R u113 Z2617 113),(R (R Z4084 u12 12) u32 32)⟩,⟨(R Z377 u16 16),Z1858,(R u60 Z2958 60),Z4769⟩,⟨(R u112 (R u80 Z813 80) 112),(R u56 Z2068 56),Z3319,(R Z5023 u12 12)⟩,⟨(R u94 Z1126 94),(R (R u109 Z2328 109) u111 111),Z3682,(R (R Z5610 u26 26) u32 32)⟩⟩,⟨⟨⟨Z176,(R Z7035 u64 64),Z176,Z176⟩,(R u94 (R Z1568 u78 78) 94),(R u113 Z2713 113),(R Z4216 u32 32)⟩,⟨Z477,(R u109 Z1918 109),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z4906 u12 12) u78 78)⟩,⟨(R (R Z907 u20 20) u26 26),Z2176,Z3451,(R (R (R Z5117 u26 26) u32 32) u78 78)⟩,⟨(R u87 Z1180 87),(R u112 (R u80 Z2477 80) 112),Z3739,(R Z5762 u32 32)⟩⟩,⟨⟨⟨Z244,(R Z7485 u64 64),Z244,Z244⟩,(R u94 (R u80 Z1665 80) 94),Z2777,(R Z4568 u32 32)⟩,⟨(R u107 Z547 107),Z1979,Z3153,(R Z4935 u12 12)⟩,⟨Z1016,(R u107 Z2232 107),Z3495,(R (R Z5237 u26 26) u32 32)⟩,⟨Z1201,(R u113 Z2512 113),Z3859,Z6318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6730 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1253 u120 120),(R u113 Z2519 113),Z3866⟩,⟨⟨Z262,(R Z7642 u64 64),Z262,Z262⟩,(R u113 (R u65 Z1714 65) 113),(R Z2783 u120 120),(R Z4585 u32 32)⟩,⟨(R Z615 u92 92),Z1988,(R (R Z3182 u30 30) u64 64),(R Z4955 u12 12)⟩,⟨(R Z1039 u92 92),(R u107 Z2240 107),Z3517,(R Z5269 u32 32)⟩⟩,⟨⟨⟨Z35,(R Z6883 u64 64),Z35,Z35⟩,(R u28 (R u27 Z1362 27) 28),(R u113 Z2556 113),(R Z3974 u12 12)⟩,⟨⟨(R u87 Z336 87),(R Z7845 u64 64),(R u87 Z336 87),(R u87 Z336 87)⟩,(R u43 Z1789 43),(R (R u56 Z2861 56) u64 64),(R Z4749 u12 12)⟩,⟨(R Z746 u16 16),(R Z2047 u111 111),(R Z3258 u111 111),(R (R Z5002 u12 12) u32 32)⟩,⟨Z1098,(R u45 Z2307 45),Z3641,(R Z5464 u32 32)⟩⟩,⟨⟨⟨Z87,(R Z6991 u64 64),Z87,Z87⟩,Z1518,Z2670,(R Z4114 u12 12)⟩,⟨(R u80 Z393 80),Z1876,Z2990,(R Z4803 u32 32)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u112 Z2086 112),Z3325,(R Z5040 u12 12)⟩,⟨(R u94 Z1136 94),(R u45 Z2338 45),Z3707,(R Z5709 u32 32)⟩⟩,⟨⟨⟨Z193,(R Z7237 u64 64),Z193,Z193⟩,(R u27 Z1585 27),(R u113 Z2726 113),(R Z4332 u32 32)⟩,⟨Z495,Z1943,(R u45 Z3121 45),(R (R Z4913 u12 12) u78 78)⟩,⟨Z924,Z2203,Z3458,(R Z5140 u78 78)⟩,⟨(R u87 Z1186 87),(R u49 Z2490 49),Z3773,(R Z5773 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6800,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1302 u91 91),(R u49 Z2528 49),Z3875⟩,⟨⟨Z286,Z7676,Z286,Z286⟩,Z1742,Z2787,Z4688⟩,⟨(R u45 Z634 45),Z1992,Z3195,(R Z4959 u12 12)⟩,⟨Z1062,(R u60 (R u43 Z2245 43) 60),Z3546,(R Z5276 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6933,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1466,(R u49 Z2588 49),(R (R Z4050 u12 12) u78 78)⟩,⟨Z348,(R u107 Z1818 107),(R u49 Z2902 49),(R (R Z4755 u26 26) u78 78)⟩,⟨Z750,Z2053,(R Z3263 u111 111),(R (R Z5012 u12 12) u32 32)⟩,⟨Z1105,(R u45 Z2311 45),Z3656,(R Z5471 u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7021 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u94 Z1550 94),(R (R Z2680 u120 120) u124 124),(R (R Z4152 u32 32) u78 78)⟩,⟨Z402,Z1886,(R Z2994 u124 124),Z4851⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u43 Z2103 43) 45),Z3392,(R (R Z5063 u32 32) u78 78)⟩,⟨(R u94 Z1141 94),(R u112 (R u109 Z2358 109) 112),Z3713,(R Z5716 u32 32)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7415,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u87 Z1607 87),(R u56 Z2748 56),(R (R Z4432 u26 26) u32 32)⟩,⟨Z505,Z1965,(R u109 Z3139 109),(R (R Z4920 u12 12) u78 78)⟩,⟨Z932,(R u43 Z2218 43),Z3464,(R (R Z5151 u32 32) u78 78)⟩,⟨(R u87 Z1190 87),(R u49 Z2497 49),Z3827,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6857,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u94 Z1339 94),(R u49 Z2532 49),Z3879⟩,⟨⟨(R Z295 u78 78),Z7718,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1772,(R u87 Z2829 87),(R Z4736 u12 12)⟩,⟨(R Z665 u78 78),Z2018,(R u94 Z3202 94),(R (R Z4980 u12 12) u26 26)⟩,⟨Z1067,(R u107 Z2272 107),Z3591,(R (R (R Z5342 u20 20) u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6945 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 Z1493 94),(R u113 Z2604 113),(R Z4080 u12 12)⟩,⟨Z365,Z1837,Z2942,(R Z4761 u78 78)⟩,⟨(R u112 (R u80 Z810 80) 112),(R u56 Z2061 56),(R u112 Z3306 112),(R (R Z5019 u12 12) u32 32)⟩,⟨Z1114,(R u109 Z2322 109),Z3675,(R Z5607 u26 26)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7025,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 Z1560 94),(R u49 Z2694 49),(R Z4213 u32 32)⟩,⟨(R u65 Z440 65),Z1890,(R u107 Z3042 107),(R Z4862 u32 32)⟩,⟨Z883,Z2155,Z3415,(R (R Z5092 u32 32) u78 78)⟩,⟨(R u87 Z1177 87),(R u45 (R u43 Z2393 43) 45),Z3724,(R Z5755 u32 32)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7433 u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1621 u91 91),Z2759,(R Z4556 u32 32)⟩,⟨Z512,Z1969,(R u109 Z3147 109),(R (R Z4927 u12 12) u32 32)⟩,⟨(R (R Z959 u20 20) u23 23),(R u107 Z2228 107),Z3489,(R (R Z5198 u20 20) u32 32)⟩,⟨(R u87 Z1194 87),(R u113 Z2508 113),Z3848,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6870,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u94 Z1352 94),(R u113 Z2552 113),Z3883⟩,⟨⟨Z300,(R Z7826 u64 64),Z300,Z300⟩,Z1780,(R Z2834 u120 120),(R Z4742 u12 12)⟩,⟨(R (R Z695 u16 16) u30 30),Z2038,(R (R Z3234 u59 59) u64 64),(R (R Z4984 u12 12) u26 26)⟩,⟨(R u87 Z1083 87),(R u45 Z2299 45),Z3632,(R (R Z5380 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6970 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u94 Z1499 94),Z2628,(R Z4088 u12 12)⟩,⟨(R Z379 u16 16),Z1862,(R u60 Z2960 60),(R Z4774 u32 32)⟩,⟨(R u112 (R u80 Z821 80) 112),Z2076,Z3320,(R Z5027 u12 12)⟩,⟨(R u94 Z1130 94),(R u45 Z2334 45),Z3683,(R (R Z5611 u26 26) u32 32)⟩⟩,⟨⟨⟨Z186,(R Z7036 u64 64),Z186,Z186⟩,(R u94 (R Z1569 u78 78) 94),(R u113 Z2714 113),(R (R Z4276 u20 20) u32 32)⟩,⟨(R (R Z483 u12 12) u26 26),(R u109 Z1924 109),(R u45 Z3108 45),(R (R (R Z4908 u12 12) u26 26) u78 78)⟩,⟨(R Z908 u26 26),Z2177,Z3452,(R (R Z5119 u26 26) u78 78)⟩,⟨(R u87 Z1181 87),(R u112 (R u80 Z2479 80) 112),Z3756,(R Z5766 u32 32)⟩⟩,⟨⟨⟨Z247,Z7570,Z247,Z247⟩,(R u94 Z1666 94),Z2779,(R Z4581 u32 32)⟩,⟨(R Z559 u91 91),Z1981,Z3158,(R (R Z4937 u12 12) u20 20)⟩,⟨Z1019,(R u107 Z2233 107),Z3496,(R Z5246 u26 26)⟩,⟨(R u56 Z1217 56),(R u113 Z2513 113),Z3860,(R Z6490 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6742,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1254,(R u113 Z2521 113),Z3868⟩,⟨⟨Z263,(R Z7666 u64 64),Z263,Z263⟩,(R u113 (R u65 Z1720 65) 113),(R Z2784 u120 120),(R Z4587 u32 32)⟩,⟨Z618,Z1989,(R (R Z3184 u30 30) u64 64),(R (R Z4956 u12 12) u32 32)⟩,⟨(R Z1040 u92 92),(R (R u107 Z2241 107) u111 111),Z3519,(R Z5270 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6900 u64 64),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u28 (R u27 Z1365 27) 28),(R u113 Z2557 113),(R Z4010 u32 32)⟩,⟨⟨(R u87 Z342 87),(R Z7847 u64 64),(R u87 Z342 87),(R u87 Z342 87)⟩,(R u43 Z1792 43),(R (R u56 Z2864 56) u64 64),(R Z4750 u12 12)⟩,⟨(R Z747 u16 16),(R Z2048 u111 111),(R Z3260 u111 111),(R Z5004 u12 12)⟩,⟨Z1099,(R u45 Z2308 45),Z3652,(R Z5465 u32 32)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7012,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u94 Z1546 94),(R (R Z2675 u120 120) u124 124),(R Z4116 u12 12)⟩,⟨(R u80 Z394 80),Z1879,Z2991,Z4811⟩,⟨(R u49 (R u1 Z846 1) 49),(R u112 Z2090 112),Z3326,(R Z5056 u12 12)⟩,⟨(R u94 Z1138 94),(R u45 Z2339 45),Z3708,(R Z5710 u32 32)⟩⟩,⟨⟨⟨Z194,(R Z7271 u64 64),Z194,Z194⟩,Z1588,Z2731,(R (R Z4429 u26 26) u32 32)⟩,⟨Z499,Z1950,(R u45 Z3125 45),(R (R Z4914 u12 12) u78 78)⟩,⟨Z929,Z2204,Z3460,(R (R Z5148 u32 32) u78 78)⟩,⟨(R u87 Z1187 87),(R u49 Z2491 49),Z3813,(R Z5777 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6812,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1304 u91 91),(R u49 Z2529 49),Z3876⟩,⟨⟨Z289,(R Z7684 u64 64),Z289,Z289⟩,Z1754,(R u56 Z2795 56),Z4692⟩,⟨(R u109 Z660 109),Z1993,(R u94 Z3197 94),(R Z4960 u12 12)⟩,⟨(R Z1063 u23 23),(R u60 (R u43 Z2250 43) 60),Z3553,Z5290⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6934,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1477,(R u49 Z2591 49),(R (R Z4052 u12 12) u78 78)⟩,⟨Z353,(R u107 Z1819 107),(R u113 Z2928 113),(R Z4757 u78 78)⟩,⟨(R u80 Z753 80),(R u56 Z2055 56),(R u112 Z3293 112),(R (R Z5013 u12 12) u32 32)⟩,⟨Z1107,(R u45 Z2312 45),Z3671,(R Z5472 u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7022,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u94 Z1552 94),(R u49 Z2682 49),(R Z4156 u78 78)⟩,⟨Z406,Z1887,(R Z2995 u124 124),(R Z4859 u32 32)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 (R u107 Z2129 107) 109),Z3393,(R (R (R Z5078 u20 20) u32 32) u78 78)⟩,⟨Z1144,(R u109 Z2360 109),Z3715,Z5730⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7419,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u87 Z1613 87),(R u56 Z2749 56),(R Z4513 u32 32)⟩,⟨(R Z506 u78 78),Z1966,(R u109 Z3141 109),(R Z4922 u12 12)⟩,⟨Z933,(R u43 Z2223 43),Z3465,(R (R Z5155 u32 32) u78 78)⟩,⟨(R u87 Z1191 87),(R u49 Z2505 49),Z3829,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6862 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 Z1340 94),(R u113 Z2549 113),Z3880⟩,⟨⟨(R Z297 u78 78),(R Z7814 u64 64),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1774,Z2830,(R (R Z4738 u12 12) u26 26)⟩,⟨(R (R Z692 u16 16) u30 30),Z2020,(R u94 Z3204 94),(R (R (R Z4981 u12 12) u26 26) u32 32)⟩,⟨(R Z1068 u23 23),(R u112 (R u107 Z2273 107) 112),Z3595,(R (R Z5363 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6959,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 Z1494 94),(R u113 Z2605 113),(R (R Z4081 u12 12) u32 32)⟩,⟨(R Z374 u16 16),Z1841,Z2946,(R Z4766 u78 78)⟩,⟨(R u80 Z811 80),Z2062,(R (R Z3312 u120 120) u124 124),(R (R Z5020 u12 12) u32 32)⟩,⟨(R Z1121 u30 30),(R u109 Z2325 109),Z3677,(R (R Z5608 u26 26) u32 32)⟩⟩,⟨⟨⟨Z141,(R Z7030 u64 64),Z141,Z141⟩,(R u94 Z1563 94),(R u113 Z2708 113),(R Z4214 u32 32)⟩,⟨Z459,(R u45 Z1892 45),(R (R Z3047 u91 91) u124 124),(R Z4866 u32 32)⟩,⟨(R (R Z904 u20 20) u26 26),Z2173,Z3417,(R Z5094 u78 78)⟩,⟨(R u87 Z1178 87),(R u45 (R u43 Z2394 43) 45),Z3733,(R Z5759 u32 32)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7464,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u94 Z1653 94),Z2768,(R Z4560 u32 32)⟩,⟨(R u43 (R u27 Z531 27) 43),Z1975,(R u109 Z3150 109),(R Z4929 u12 12)⟩,⟨(R u87 Z968 87),(R u107 Z2229 107),Z3491,(R Z5212 u32 32)⟩,⟨(R u87 Z1196 87),(R u113 Z2509 113),Z3854,Z6089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6871,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1353,(R u113 Z2553 113),Z3884⟩,⟨⟨Z309,Z7833,Z309,Z309⟩,Z1781,(R u56 Z2844 56),(R Z4743 u12 12)⟩,⟨(R Z696 u30 30),(R Z2043 u111 111),(R (R Z3236 u59 59) u64 64),(R (R Z4985 u12 12) u26 26)⟩,⟨Z1093,(R u45 Z2300 45),Z3635,(R (R Z5433 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6974,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u94 Z1500 94),(R u60 (R u56 Z2633 56) 60),(R Z4092 u12 12)⟩,⟨(R u80 Z381 80),Z1863,(R Z2971 u26 26),(R (R Z4789 u20 20) u32 32)⟩,⟨(R u112 (R u80 Z822 80) 112),(R u112 Z2077 112),Z3321,(R Z5030 u12 12)⟩,⟨Z1131,(R u45 Z2335 45),Z3684,(R (R Z5615 u26 26) u32 32)⟩⟩,⟨⟨⟨Z187,Z7158,Z187,Z187⟩,(R u94 (R Z1570 u78 78) 94),(R u113 Z2718 113),(R Z4329 u32 32)⟩,⟨(R Z484 u26 26),(R u109 Z1925 109),(R u45 Z3111 45),(R (R Z4910 u12 12) u78 78)⟩,⟨Z920,Z2178,Z3454,(R (R Z5125 u26 26) u78 78)⟩,⟨(R u87 Z1182 87),(R u112 (R u80 Z2480 80) 112),Z3763,(R Z5767 u32 32)⟩⟩,⟨⟨⟨Z249,Z7574,Z249,Z249⟩,(R u94 (R u80 Z1667 80) 94),Z2780,(R Z4582 u32 32)⟩,⟨(R u80 Z596 80),Z1985,(R Z3179 u64 64),(R (R (R Z4939 u12 12) u20 20) u26 26)⟩,⟨Z1022,(R u107 Z2234 107),Z3498,(R Z5258 u32 32)⟩,⟨(R (R (R Z1222 u20 20) u23 23) u32 32),(R u113 Z2515 113),Z3861,(R Z6685 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6758,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1279 u26 26),Z2522,Z3873⟩,⟨⟨Z267,(R Z7672 u64 64),Z267,Z267⟩,(R u113 (R u65 Z1723 65) 113),Z2785,(R Z4588 u32 32)⟩,⟨(R u45 Z622 45),Z1990,(R u94 Z3188 94),(R Z4957 u12 12)⟩,⟨(R Z1041 u92 92),Z2242,Z3521,(R Z5271 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6911,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z1371 27),(R u113 Z2558 113),(R Z4012 u32 32)⟩,⟨⟨(R u87 Z345 87),(R Z7848 u64 64),(R u87 Z345 87),(R u87 Z345 87)⟩,(R u43 Z1793 43),(R (R u56 Z2865 56) u64 64),(R Z4751 u78 78)⟩,⟨(R Z748 u16 16),Z2049,(R Z3261 u111 111),(R Z5006 u12 12)⟩,⟨Z1101,(R u45 Z2309 45),Z3653,(R Z5466 u32 32)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7015 u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 Z1547 94),(R (R Z2676 u120 120) u124 124),(R Z4120 u12 12)⟩,⟨(R u80 Z397 80),Z1884,Z2992,(R (R Z4828 u26 26) u32 32)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u112 Z2093 112),Z3337,(R Z5058 u78 78)⟩,⟨(R u94 Z1139 94),(R u112 (R u109 Z2356 109) 112),Z3710,(R Z5711 u32 32)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7286 u64 64),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u27 Z1591 27),Z2734,(R (R Z4430 u26 26) u32 32)⟩,⟨Z500,Z1962,(R u109 Z3134 109),(R (R Z4915 u12 12) u78 78)⟩,⟨Z930,Z2206,Z3462,(R (R Z5149 u32 32) u78 78)⟩,⟨(R u87 Z1188 87),(R u49 Z2492 49),Z3823,(R Z5778 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6823,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1306 u91 91),(R u49 Z2530 49),Z3877⟩,⟨⟨Z292,(R Z7687 u64 64),Z292,Z292⟩,Z1756,Z2827,(R (R Z4733 u12 12) u78 78)⟩,⟨(R u109 Z663 109),Z1995,(R u94 Z3199 94),(R Z4964 u12 12)⟩,⟨(R Z1064 u23 23),(R u112 (R u107 Z2269 107) 112),Z3557,Z5301⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6938,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1489 u30 30),(R u113 Z2602 113),(R Z4056 u12 12)⟩,⟨Z356,(R u107 Z1828 107),(R u113 Z2934 113),(R (R Z4758 u32 32) u78 78)⟩,⟨(R Z776 u111 111),Z2056,Z3294,(R (R Z5014 u12 12) u32 32)⟩,⟨Z1108,(R u109 Z2315 109),Z3672,(R (R Z5598 u26 26) u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7023,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 Z1556 94),(R u49 Z2686 49),(R Z4160 u78 78)⟩,⟨(R u1 Z414 1),Z1888,(R Z2998 u124 124),(R Z4860 u32 32)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 (R u107 Z2139 107) 109),Z3395,(R (R Z5089 u26 26) u78 78)⟩,⟨(R u87 Z1175 87),(R u109 Z2361 109),Z3716,Z5731⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7426,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1614,(R u56 Z2750 56),(R Z4514 u32 32)⟩,⟨(R Z507 u78 78),Z1967,(R u109 Z3143 109),(R (R Z4924 u12 12) u26 26)⟩,⟨Z934,(R (R u43 Z2225 43) u59 59),Z3467,(R (R Z5156 u32 32) u78 78)⟩,⟨(R u87 Z1192 87),(R u113 Z2506 113),Z3830,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6863,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u94 Z1350 94),(R u113 Z2550 113),Z3881⟩,⟨⟨(R Z298 u78 78),(R Z7817 u64 64),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1775,(R u87 Z2831 87),(R Z4740 u12 12)⟩,⟨(R Z693 u16 16),Z2021,Z3205,(R (R Z4982 u12 12) u26 26)⟩,⟨(R u87 Z1070 87),(R u112 (R u107 Z2275 107) 112),Z3613,(R (R Z5373 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6963,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 Z1497 94),(R u113 Z2616 113),(R (R Z4082 u12 12) u32 32)⟩,⟨(R Z375 u16 16),Z1853,(R u60 Z2949 60),(R Z4767 u78 78)⟩,⟨(R u112 (R u80 Z812 80) 112),(R u56 Z2065 56),Z3318,(R Z5022 u12 12)⟩,⟨(R u94 Z1123 94),(R u109 Z2326 109),Z3680,(R (R Z5609 u26 26) u32 32)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z7033 u64 64),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u94 (R Z1566 u78 78) 94),(R u113 Z2712 113),(R Z4215 u32 32)⟩,⟨Z466,(R u45 Z1899 45),(R u60 (R u28 Z3067 28) 60),(R Z4867 u32 32)⟩,⟨(R (R Z905 u20 20) u26 26),Z2175,Z3418,(R (R Z5116 u26 26) u78 78)⟩,⟨(R u87 Z1179 87),(R u45 (R u43 Z2395 43) 45),Z3735,(R Z5760 u32 32)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7467 u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u94 (R u80 Z1654 80) 94),Z2770,(R Z4564 u32 32)⟩,⟨(R u107 Z542 107),Z1976,(R u109 Z3151 109),(R Z4931 u12 12)⟩,⟨(R Z986 u91 91),(R u107 Z2230 107),Z3493,(R Z5236 u26 26)⟩,⟨(R u87 Z1198 87),(R u113 Z2510 113),Z3858,(R Z6097 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6872,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1357 u92 92),(R u113 Z2554 113),Z3885⟩,⟨⟨(R u87 Z329 87),Z7834,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1782,(R u56 Z2847 56),(R Z4744 u12 12)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z2044 u111 111),(R Z3237 u59 59),(R (R Z4989 u12 12) u26 26)⟩,⟨Z1095,(R u45 Z2301 45),Z3637,(R Z5454 u32 32)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6978,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 Z1501 94),(R u60 (R u56 Z2639 56) 60),(R Z4096 u12 12)⟩,⟨(R u80 Z384 80),Z1867,Z2982,(R Z4800 u26 26)⟩,⟨(R u112 (R u80 Z823 80) 112),(R u112 Z2080 112),Z3322,(R Z5034 u12 12)⟩,⟨(R u94 Z1132 94),(R u45 Z2336 45),Z3686,(R (R Z5616 u26 26) u32 32)⟩⟩,⟨⟨⟨Z189,Z7161,Z189,Z189⟩,(R u94 (R Z1571 u78 78) 94),(R u113 Z2719 113),(R Z4330 u32 32)⟩,⟨Z488,(R u109 Z1931 109),(R u45 Z3113 45),(R (R (R Z4911 u12 12) u32 32) u78 78)⟩,⟨Z922,Z2201,Z3455,(R (R Z5126 u26 26) u78 78)⟩,⟨(R u87 Z1183 87),(R u112 (R u80 Z2481 80) 112),Z3765,(R Z5768 u32 32)⟩⟩,⟨⟨⟨Z258,(R Z7577 u64 64),Z258,Z258⟩,(R u80 Z1671 80),(R Z2781 u120 120),(R Z4583 u32 32)⟩,⟨(R u80 Z602 80),Z1986,(R (R Z3180 u30 30) u64 64),(R (R (R Z4942 u12 12) u20 20) u32 32)⟩,⟨(R Z1036 u92 92),(R u107 Z2238 107),Z3500,Z5260⟩,⟨(R u87 Z1228 87),(R u113 Z2516 113),Z3862,(R Z6686 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15883 ok15883)
