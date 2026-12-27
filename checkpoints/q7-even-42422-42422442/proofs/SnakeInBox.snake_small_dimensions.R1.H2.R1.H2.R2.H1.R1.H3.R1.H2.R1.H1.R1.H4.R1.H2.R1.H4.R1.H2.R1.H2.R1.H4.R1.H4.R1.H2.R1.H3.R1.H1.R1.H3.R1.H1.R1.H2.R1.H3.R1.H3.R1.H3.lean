import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s18574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551887888456) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 134152364916786) (lf 101716168335525) (lf 101716168335525)) (lf 132505178579089) (lf 210015244697710)) (node (node (lf 92919001325701) (lf 14966669354) (lf 92919001325701) (lf 92919001325701)) (lf 103915996881045) (lf 1126021966727823514) (lf 3342661)) (node (node (lf 720655664502898824) (lf 93467883945996) (lf 720655664502898824) (lf 720655664502898824)) (lf 12819325087) (lf 13282160193960349040712) (lf 123154966773776)) (node (node (lf 156132597465100) (lf 11946688562) (lf 156132597465100) (lf 156132597465100)) (lf 13758980235) (lf 16175194349) (lf 918839882200645660))) (node (node (node (lf 872488965) (lf 7600959383852160712768) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 127557308317776) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 134704470204565) (lf 16980517057)) (node (node (lf 13624270987) (lf 1099000916571226162) (lf 13624270987) (lf 13624270987)) (lf 106115288703129) (lf 15101272225) (lf 3285391)) (node (node (lf 46732801155093) (lf 10738581518) (lf 46732801155093) (lf 46732801155093)) (lf 869299194305118368) (lf 8855486620552901755048) (lf 711652306021744664)) (node (node (lf 123705863954585) (lf 1062957274937262148) (lf 123705863954585) (lf 123705863954585)) (lf 114912724033677) (lf 16980549875) (lf 1135020364117164060))) (node (node (node (lf 13221666949) (lf 7600977402648716738632) (lf 13221666949) (lf 13221666949)) (node (lf 130854635782286) (lf 1071960077756121144) (lf 130854635782286) (lf 130854635782286)) (lf 1728711) (lf 3178773)) (node (node (lf 112159850864772) (lf 1062937482117349384) (lf 112159850864772) (lf 112159850864772)) (lf 103916399583387) (lf 7852597349) (lf 3506559)) (node (node (lf 10268893331) (lf 91269397528596) (lf 10268893331) (lf 10268893331)) (lf 8412670172896167502018) (lf 139104127639757) (lf 8265096191712208519192)) (node (node (lf 1351843) (lf 846774597486788644) (lf 1351843) (lf 1351843)) (lf 8781650092016033906830) (lf 2023655) (lf 8265006123018195828766))) (node (node (node (lf 22541666230281) (lf 14161182740) (lf 22541666230281) (lf 22541666230281)) (lf 64324987412517) (lf 14564368537) (lf 3178809)) (node (node (lf 7600770206283894702214) (lf 936852085713534984) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 139100906021045) (lf 16443547813) (lf 1008922877850550356)) (node (node (lf 119307817394325) (lf 8707691946493453205524) (lf 119307817394325) (lf 119307817394325)) (lf 57729259970569) (lf 16175194319) (lf 918833285130780700)) (node (node (lf 11342766215) (lf 134151559610406) (lf 11342766215) (lf 11342766215)) (lf 53331750395921) (lf 16980598971) (lf 8265006135112823734324)))) (node (node (node (node (lf 1335429) (lf 139651667968076) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 129754720993336) (lf 128104447402121) (lf 128104447402121)) (lf 8855446076609906966728) (lf 17114816703)) (node (node (lf 110512261177481) (lf 1728700) (lf 110512261177481) (lf 110512261177481)) (lf 6936804533563976614036) (lf 794653) (lf 3539279)) (node (node (lf 936836693155233928) (lf 101164465455116) (lf 936836693155233928) (lf 936836693155233928)) (lf 1144019871287689374) (lf 13282160193960348811304) (lf 7600923328666862616592)) (node (node (lf 88521357615255) (lf 13959954512) (lf 88521357615255) (lf 88521357615255)) (lf 1679437) (lf 16175177937) (lf 918844280247222300))) (node (node (node (lf 4630618117) (lf 7600977398250670227520) (lf 4630618117) (lf 4630618117)) (node (lf 7315169293) (lf 130857453863016) (lf 7315169293) (lf 7315169293)) (lf 9002984002601856041108) (lf 1843393)) (node (node (lf 1155085) (lf 116011631607876) (lf 1155085) (lf 1155085)) (lf 12416622745) (lf 942183) (lf 3482023)) (node (node (lf 117108257235091) (lf 134149948997646) (lf 117108257235091) (lf 117108257235091)) (lf 1663171) (lf 15906726059) (lf 900803493189877784)) (node (node (lf 106113677861009) (lf 93469494558756) (lf 106113677861009) (lf 106113677861009)) (lf 936861435992506508) (lf 16980549861) (lf 1144030862041055260))) (node (node (node (lf 2617319431) (lf 8855365006862502707272) (lf 2617319431) (lf 2617319431)) (node (lf 102816485367955) (lf 1044942878306795588) (lf 102816485367955) (lf 102816485367955)) (lf 2023647) (lf 3391773)) (node (node (lf 113809185431691) (lf 93467615510536) (lf 113809185431691) (lf 113809185431691)) (lf 138001528610995) (lf 7315693637) (lf 116559171977244)) (node (node (lf 10671546503) (lf 97866467393556) (lf 10671546503) (lf 10671546503)) (lf 5302198343) (lf 139104127590605) (lf 1008893184392282140)) (node (node (lf 1351717) (lf 9002839860469435924516) (lf 1351717) (lf 1351717)) (lf 62127843434573) (lf 2023657) (lf 123156577386536))) (node (node (node (lf 79791760605869319544422404) (lf 116009483894820) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 64325255864341) (lf 1777865) (lf 3375425)) (node (node (lf 44531361898505) (lf 846758103201513484) (lf 44531361898505) (lf 44531361898505)) (lf 138551351550138) (lf 7449927719) (lf 864770297587531792)) (node (node (lf 6789122479188201341064) (lf 1098981673104474132) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 128106595147973) (lf 17114718415) (lf 1144013269854748700)) (node (node (lf 1035920284480454790) (lf 107763548586026) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 62127843385361) (lf 16846315707) (lf 8265069185507607035956)))) (node (node (node (node (lf 1335431) (lf 138552693194836) (lf 1335431) (lf 1335431)) (node (lf 828755251310133384) (lf 13154877508) (lf 828755251310133384) (lf 828755251310133384)) (lf 1745107) (lf 2089201)) (node (node (lf 7379454317793297612932) (lf 14161674320) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 9002857885867424645268) (lf 630813) (lf 3490145)) (node (node (lf 10403094675) (lf 127552744914956) (lf 10403094675) (lf 10403094675)) (lf 175926223028280) (lf 15638257833) (lf 8265042144118633463824)) (node (node (lf 105014032031887) (lf 16375873652) (lf 105014032031887) (lf 105014032031887)) (lf 59928551661581) (lf 16846332147) (lf 1135017065582231580))) (node (node (node (lf 9463472261) (lf 8265069192104676802624) (lf 9463472261) (lf 9463472261)) (node (lf 12819193999) (lf 134156391448686) (lf 12819193999) (lf 12819193999)) (lf 974919) (lf 3318163)) (node (node (lf 5167620109) (lf 127558315638888) (lf 5167620109) (lf 5167620109)) (lf 12416524441) (lf 1876131) (lf 3252619)) (node (node (lf 117110136316053) (lf 828750302298963988) (lf 117110136316053) (lf 117110136316053)) (lf 97926681115941660810297348) (lf 16846250155) (lf 1143997876691763224)) (node (node (lf 1008894837821472912) (lf 101166076067876) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1504262754050629702) (lf 16443547829) (lf 102265185058846))) (node (node (node (lf 11208302727) (lf 8855446073854818779212) (lf 11208302727) (lf 11208302727)) (node (lf 1089970077883973778) (lf 1062977068025610344) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 2023575) (lf 3309861)) (node (node (lf 10671497359) (lf 114358336749576) (lf 10671497359) (lf 10671497359)) (lf 138001260109995) (lf 15906709733) (lf 11275624488)) (node (node (lf 10330573011789929414664) (lf 127553281785876) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 15503843527) (lf 1135039063399416012) (lf 900812289282998300)) (node (node (lf 810740302977712260) (lf 9003074047650059616292) (lf 810740302977712260) (lf 810740302977712260)) (lf 44535523123217) (lf 2007225) (lf 8265060171711282511912))) (node (node (node (lf 92918464454791) (lf 129757338665068) (lf 92918464454791) (lf 92918464454791)) (lf 103915996995749) (lf 2056415) (lf 3506497)) (node (node (lf 88520417992845) (lf 882793497290637324) (lf 88520417992845) (lf 88520417992845)) (lf 35738356244511) (lf 15638257831) (lf 1143993478645252112)) (node (node (lf 7969822190145161576584) (lf 936838893184614436) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8560262142083443769540) (lf 62129856946257) (lf 13690830876)) (node (node (lf 57727112241189) (lf 8707691958588081111082) (lf 57727112241189) (lf 57727112241189)) (lf 114912858316945) (lf 16980599021) (lf 138550948364346)))) (node (node (node (node (lf 1597579) (lf 139653010145376) (lf 1597579) (lf 1597579)) (node (lf 1044936279962452104) (lf 15973449838) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1744981) (lf 2072817)) (node (node (lf 11476770955) (lf 15973736558) (lf 11476770955) (lf 11476770955)) (lf 31339638497305) (lf 2089183) (lf 3211625)) (node (node (lf 12013756563) (lf 8707691942095406694412) (lf 12013756563) (lf 12013756563)) (lf 12953575585) (lf 16175145161) (lf 8855355968876922372112)) (node (node (lf 8191210140627843072142) (lf 103366442352696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 130305886871749) (lf 13724936101522781798452) (lf 1135019264605519900))) (node (node (node (lf 10000375941) (lf 8265096213702441074752) (lf 10000375941) (lf 10000375941)) (node (lf 16040583335) (lf 1071960077353467954) (lf 16040583335) (lf 16040583335)) (lf 1827033) (lf 3326217)) (node (node (lf 79174300680324) (lf 76974940848136) (lf 79174300680324) (lf 79174300680324)) (lf 105016045559987) (lf 1925283) (lf 3416479)) (node (node (lf 954862087250813074) (lf 6567779561946705330196) (lf 954862087250813074) (lf 954862087250813074)) (lf 125908377215173) (lf 8389533805) (lf 105563317338136)) (node (node (lf 303139) (lf 127554355527716) (lf 303139) (lf 303139)) (lf 8781650092566125297862) (lf 139104664330421) (lf 139648580960286))) (node (node (node (lf 13355835527) (lf 1004384090159480844) (lf 13355835527) (lf 13355835527)) (lf 31339638579237) (lf 5973286937) (lf 3309863)) (node (node (lf 113810124955787) (lf 8707664918298619166728) (lf 113810124955787) (lf 113810124955787)) (lf 9224227824150619963546) (lf 16443613413) (lf 15033720928)) (node (node (lf 84122774184073) (lf 6789203541226405904404) (lf 84122774184073) (lf 84122774184073)) (lf 1646665) (lf 69826572574799) (lf 1144006672784883740)) (node (node (lf 1026919682161262724) (lf 12617826342) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 53331750395977) (lf 1108019664322756792) (lf 123157382692916))) (node (node (node (lf 110512261111943) (lf 122608164306980) (lf 110512261111943) (lf 110512261111943)) (lf 134702322573461) (lf 1728667) (lf 3195205)) (node (node (lf 88520417976457) (lf 90169349013516) (lf 88520417976457) (lf 88520417976457)) (lf 12953575611) (lf 15503777959) (lf 8855193839290336739344)) (node (node (lf 12550660251) (lf 11141382182) (lf 12550660251) (lf 12550660251)) (lf 8560262142083443769480) (lf 1657386792662171728) (lf 16107044892)) (node (node (lf 31338833158153) (lf 107764085456946) (lf 31338833158153) (lf 31338833158153)) (lf 123709085556937) (lf 16980549821) (lf 123158187999296))))) (node (node (node (node (node (lf 1106053) (lf 116561923440716) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 12617973816) (lf 92919941079177) (lf 92919941079177)) (lf 123709085524113) (lf 210015244697662)) (node (node (lf 110512261111941) (lf 1099000916034355242) (lf 110512261111941) (lf 110512261111941)) (lf 134702859460773) (lf 794709) (lf 3424585)) (node (node (lf 7674566190327676371080) (lf 6789167508031340363788) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 17114325179) (lf 13282160193960349040680) (lf 138548129792016)) (node (node (lf 157234323775510) (lf 12349341752) (lf 157234323775510) (lf 157234323775510)) (lf 13893197963) (lf 132507192107217) (lf 954868679756480540))) (node (node (node (lf 1409359877) (lf 8265042170506912530496) (lf 1409359877) (lf 1409359877)) (node (lf 2885984269) (lf 129756331606096) (lf 2885984269) (lf 2885984269)) (lf 1098997070630109380) (lf 16980385985)) (node (node (lf 11476885643) (lf 122608164470840) (lf 11476885643) (lf 11476885643)) (lf 12953526453) (lf 15101206689) (lf 3375473)) (node (node (lf 46732801187861) (lf 12617629710) (lf 46732801187861) (lf 46732801187861)) (lf 565315) (lf 16040960235) (lf 810731499300290584)) (node (node (lf 106113677910161) (lf 1062977066146562152) (lf 106113677910161) (lf 106113677910161)) (lf 130306155323533) (lf 16443662549) (lf 1144027563506122780))) (node (node (node (lf 13221798021) (lf 8265060189303468556360) (lf 13221798021) (lf 13221798021)) (node (lf 130854635749518) (lf 1098981675520393272) (lf 130854635749518) (lf 130854635749518)) (lf 2023635) (lf 3277077)) (node (node (lf 1171471) (lf 90169080578056) (lf 1171471) (lf 1171471)) (lf 138001394393259) (lf 7047258181) (lf 10939990040)) (node (node (lf 10671562903) (lf 93468420816916) (lf 10671562903) (lf 10671562903)) (lf 8412634141899923931268) (lf 139104396091621) (lf 10603446300)) (node (node (lf 1368227) (lf 9002812838871671652388) (lf 1368227) (lf 1368227)) (lf 1712209) (lf 17114783987) (lf 105564391079976))) (node (node (node (lf 40133852274697) (lf 116011094409236) (lf 40133852274697) (lf 40133852274697)) (lf 64324987412501) (lf 15101272265) (lf 3277113)) (node (node (lf 1187857) (lf 1044938476770623496) (lf 1187857) (lf 1187857)) (lf 139101174472885) (lf 15369543845) (lf 1135030264486920288)) (node (node (lf 119307280490633) (lf 9002839851673342902292) (lf 119307280490633) (lf 119307280490633)) (lf 57729796874249) (lf 17114718443) (lf 927840484519739420)) (node (node (lf 15503532199) (lf 97867943788586) (lf 15503532199) (lf 15503532199)) (lf 62127843418129) (lf 17114816755) (lf 7600959377255090946100)))) (node (node (node (node (lf 1597573) (lf 123159127523406) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 130854232637496) (lf 101716168319113) (lf 101716168319113)) (lf 8855446076609906966672) (lf 9408965512754617893054)) (node (node (lf 110512261243017) (lf 1827004) (lf 110512261243017) (lf 110512261243017)) (lf 9002857885867424759972) (lf 1024085) (lf 3318163)) (node (node (lf 936836693155217544) (lf 12617613324) (lf 936836693155217544) (lf 936836693155217544)) (lf 1581121) (lf 13282160193960214593576) (lf 8265006115321614434320)) (node (node (lf 88521357615247) (lf 15570567272) (lf 88521357615247) (lf 88521357615247)) (lf 59928820162629) (lf 16175145169) (lf 927851479636181020))) (node (node (node (lf 2483200005) (lf 8265060184905422045248) (lf 2483200005) (lf 2483200005)) (node (lf 12819194023) (lf 134155988795496) (lf 12819194023) (lf 12819194023)) (lf 729159) (lf 16175079617)) (node (node (lf 1946296333) (lf 122608701374532) (lf 1946296333) (lf 1946296333)) (lf 106115288604825) (lf 1892581) (lf 3195253)) (node (node (lf 117110136283283) (lf 738678309751390228) (lf 117110136283283) (lf 117110136283283)) (lf 1613893) (lf 16846282987) (lf 927825091356753944)) (node (node (lf 123705863905425) (lf 6789167521225479897124) (lf 123705863905425) (lf 123705863905425)) (lf 1062963875027697804) (lf 16980549845) (lf 1080987063388209180))) (node (node (node (lf 2617368583) (lf 8855446071655795523656) (lf 2617368583) (lf 2617368583)) (node (lf 133603213615283) (lf 1044949475376562256) (lf 133603213615283) (lf 133603213615283)) (lf 1826967) (lf 3359007)) (node (node (lf 87420906365063) (lf 97865662087176) (lf 87420906365063) (lf 87420906365063)) (lf 105015911211163) (lf 7315693605) (lf 116561319460892)) (node (node (lf 1253401) (lf 101165002326036) (lf 1253401) (lf 1253401)) (lf 13893181639) (lf 9298240007368016167116) (lf 810740295393411100)) (node (node (lf 88255274414891845003001860) (lf 1062952877159186468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 44535523155985) (lf 2023609) (lf 8855301938875533361192))) (node (node (node (lf 79791760605869320014209030) (lf 122606553661476) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 64324987297813) (lf 14564270233) (lf 3408193)) (node (node (lf 44531361882121) (lf 747685508469276684) (lf 44531361882121) (lf 44531361882121)) (lf 138551150198964) (lf 16040927463) (lf 918813493921284112)) (node (node (lf 7969714099905612644488) (lf 11007164452) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 128107132035269) (lf 9372026984762366017742) (lf 12482723868)) (node (node (lf 1384489) (lf 127554758180906) (lf 1384489) (lf 1384489)) (lf 62128917192721) (lf 16846250171) (lf 9371954894725486215220)))) (node (node (node (node (lf 1597575) (lf 139652204838996) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468516) (lf 13960183888) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1728707) (lf 2089185)) (node (node (lf 1006739467) (lf 14966980688) (lf 1006739467) (lf 1006739467)) (lf 1515577) (lf 1024029) (lf 3514795)) (node (node (lf 12013707411) (lf 129751768203276) (lf 12013707411) (lf 12013707411)) (lf 21475369016) (lf 128108608430249) (lf 8855337954478412857360)) (node (node (lf 8191075032088930599054) (lf 828760198708920370) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 114912724082885) (lf 16443662515) (lf 927853678659469340))) (node (node (node (lf 10000343173) (lf 8855365002464456196160) (lf 10000343173) (lf 10000343173)) (node (lf 16040583339) (lf 846777896961245234) (lf 16040583339) (lf 16040583339)) (lf 581655) (lf 3178761)) (node (node (lf 81000833945388945089052676) (lf 134154580099188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1531963) (lf 1925351) (lf 3449251)) (node (node (lf 117110136283269) (lf 1062937482922655764) (lf 117110136283269) (lf 117110136283269)) (lf 97926681115943859833552900) (lf 15772246187) (lf 86871619387416)) (node (node (lf 1008911880453079192) (lf 12617809956) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1504246261309030414) (lf 16443416757) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 9298167931624653324364) (lf 13355786375) (lf 13355786375)) (node (lf 8929061900174174208146) (lf 1071984267280367720) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 9076798002143725928598) (lf 3326245)) (node (node (lf 113810124972175) (lf 127552476479496) (lf 113810124972175) (lf 113810124972175)) (lf 7010609527555859234970) (lf 16443580645) (lf 12080930868)) (node (node (lf 10330573028832560988180) (lf 129752305074196) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 13893165191) (lf 1135037413930598604) (lf 927833887449874460)) (node (node (lf 1026919682362613922) (lf 93469628776486) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 62128917192783) (lf 16443580601) (lf 8855355982071061905448))) (node (node (node (lf 110510650499207) (lf 14161313828) (lf 110510650499207) (lf 110510650499207)) (lf 134702859460787) (lf 1826971) (lf 3522881)) (node (node (lf 114908697059469) (lf 1044923083876270092) (lf 114908697059469) (lf 114908697059469)) (lf 69823350956091) (lf 16040911047) (lf 92368640737296)) (node (node (lf 7969822190145161560200) (lf 1044925284241702948) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7969930299079227113608) (lf 62129856913489) (lf 13825064988)) (node (node (lf 31338833174537) (lf 1062952877561839658) (lf 31338833174537) (lf 31338833174537)) (lf 123709085573321) (lf 16980598973) (lf 139650460008506)))) (node (node (node (node (lf 1335443) (lf 138554572243056) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 16376103028) (lf 1400875) (lf 1400875)) (lf 64327135043605) (lf 2072801)) (node (node (lf 13624254603) (lf 16376291444) (lf 13624254603) (lf 13624254603)) (lf 1405154423310975000) (lf 1826975) (lf 3260777)) (node (node (lf 7748434236364146507923) (lf 882808890453426188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953559225) (lf 16175145129) (lf 8265069165716397735952)) (node (node (lf 8191210140077751713934) (lf 1062950677867495480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 112713566560397) (lf 13724904574675183108148) (lf 1144026463994478620))) (node (node (node (lf 11074117765) (lf 8855446067257749012544) (lf 11074117765) (lf 11074117765)) (node (lf 104465014505614) (lf 1098981675117740082) (lf 104465014505614) (lf 104465014505614)) (lf 1777863) (lf 3195149)) (node (node (lf 918813498284261508) (lf 78074452492296) (lf 918813498284261508) (lf 918813498284261508)) (lf 105016045559979) (lf 1990819) (lf 3359103)) (node (node (lf 954862087049461892) (lf 6789140490831622602772) (lf 954862087049461892) (lf 954862087049461892)) (lf 117111478853765) (lf 7584194637) (lf 123155503644696)) (node (node (lf 319523) (lf 129753378816036) (lf 319523) (lf 319523)) (lf 8191291231262545068174) (lf 9298262528114529304756) (lf 9371783745845017919518))) (node (node (node (lf 11208417415) (lf 1004392886252634124) (lf 11208417415) (lf 11208417415)) (lf 31339638579221) (lf 15101272277) (lf 3326247)) (node (node (lf 10671480967) (lf 846777894142672904) (lf 10671480967) (lf 10671480967)) (lf 9224218816401005428890) (lf 15906676933) (lf 15033983072)) (node (node (lf 88520954929289) (lf 846774596413046804) (lf 88520954929289) (lf 88520954929289)) (lf 57729796874309) (lf 16175194347) (lf 12080021532)) (node (node (lf 1324080283297005574) (lf 114360350015526) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 62127843418185) (lf 17114833147) (lf 138550545711156))) (node (node (node (lf 84122371432581) (lf 1062972118612672548) (lf 84122371432581) (lf 84122371432581)) (lf 103916265447589) (lf 2056395) (lf 3227973)) (node (node (lf 114908697043081) (lf 6789140486433576091660) (lf 114908697043081) (lf 114908697043081)) (lf 106115691405471) (lf 9076870068535266164902) (lf 7084360451406527102992)) (node (node (lf 12550627475) (lf 1062940782262845478) (lf 12550627475) (lf 12550627475)) (lf 8560262142083443753096) (lf 1657386792662138960) (lf 16912449564)) (node (node (lf 57728185999397) (lf 127555295051826) (lf 57728185999397) (lf 57728185999397)) (lf 132505178579145) (lf 16980484285) (lf 138551351017536))))) (node (node (node (node (node (lf 1138821) (lf 123158993305676) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 114361557975096) (lf 128104447402149) (lf 128104447402149)) (lf 132505178546321) (lf 210015244632126)) (node (node (lf 92919001391241) (lf 14161428530) (lf 92919001391241) (lf 92919001391241)) (lf 134702859460757) (lf 794701) (lf 3359055)) (node (node (lf 936828446616682632) (lf 846770197829599244) (lf 936828446616682632) (lf 936828446616682632)) (lf 140200551866527) (lf 108807456308923179341512744) (lf 8264979093723850162192)) (node (node (lf 157234323775502) (lf 1540256) (lf 157234323775502) (lf 157234323775502)) (lf 15772246155) (lf 16175177961) (lf 1008911876090232860))) (node (node (node (lf 2483101701) (lf 8855337980866691924032) (lf 2483101701) (lf 2483101701)) (node (lf 7315218469) (lf 130855843250256) (lf 7315218469) (lf 7315218469)) (lf 972894631594852500) (lf 1974497)) (node (node (lf 13624500363) (lf 1062965522885083192) (lf 13624500363) (lf 13624500363)) (lf 101716973658265) (lf 1013431976446263456) (lf 3441009)) (node (node (lf 83418980840614172431630340) (lf 114358739402766) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1614019) (lf 16846266603) (lf 10200776728)) (node (node (lf 123705863954577) (lf 1099008062188847212) (lf 123705863954577) (lf 123705863954577)) (lf 130305886822541) (lf 16443662517) (lf 1008922871206674460))) (node (node (node (lf 7231862348606289805445) (lf 8855355999663247949896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11289920812058490978322) (lf 9003074058645175894072) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 1728663) (lf 3293461)) (node (node (lf 87420906365067) (lf 6789140484234552836104) (lf 87420906365067) (lf 87420906365067)) (lf 105015911276715) (lf 7047258149) (lf 1335324)) (node (node (lf 10268893319) (lf 846770198366470164) (lf 10268893319) (lf 10268893319)) (lf 8412670170696942895236) (lf 132507057823949) (lf 927828389891653660)) (node (node (lf 1400995) (lf 846777896021721124) (lf 1400995) (lf 1400995)) (lf 44535523156041) (lf 17114783975) (lf 109962437656616))) (node (node (node (lf 40134926082057) (lf 1062965520469164052) (lf 40134926082057) (lf 40134926082057)) (lf 31339638464533) (lf 1843417) (lf 3359035)) (node (node (lf 9346855575561) (lf 78074720927756) (lf 9346855575561) (lf 9346855575561)) (lf 105565801365684) (lf 7449944167) (lf 810727101253779472)) (node (node (lf 101715631349897) (lf 882808890990297108) (lf 101715631349897) (lf 101715631349897)) (lf 99135164195684672269221896) (lf 17114718439) (lf 954862082686615580)) (node (node (lf 127004935774343) (lf 101166478721066) (lf 127004935774343) (lf 127004935774343)) (lf 62128917192777) (lf 17114816747) (lf 8265042163909842763828)))) (node (node (node (node (lf 1138823) (lf 138552290541646) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 134152767569976) (lf 128105521160357) (lf 128105521160357)) (lf 8855446076609906933904) (lf 2089213)) (node (node (lf 6198790635083801870468) (lf 14161576004) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 9002857885867424759956) (lf 696349) (lf 3375457)) (node (node (lf 3422724115) (lf 107761535320076) (lf 3422724115) (lf 3422724115)) (lf 175926223028280) (lf 132506789404841) (lf 8855301925681393827856)) (node (node (lf 105014166282395) (lf 15839002732) (lf 105014166282395) (lf 105014166282395)) (lf 44535388872717) (lf 1085498367919587536) (lf 954873077803057180))) (node (node (node (lf 4630683653) (lf 8855355995265201438784) (lf 4630683653) (lf 4630683653)) (node (lf 11476983951) (lf 130857722298476) (lf 11476983951) (lf 11476983951)) (lf 974937) (lf 1144052859925168320)) (node (node (lf 42333143965709) (lf 116012436914256) (lf 42333143965709) (lf 42333143965709)) (lf 12953526441) (lf 1925349) (lf 3277173)) (node (node (lf 99516071190661) (lf 10738630676) (lf 99516071190661) (lf 99516071190661)) (lf 46734412161093) (lf 16040943819) (lf 954846689523630104)) (node (node (lf 123708011454617) (lf 846770199440212004) (lf 123708011454617) (lf 123708011454617)) (lf 1062962225558880396) (lf 16980549813) (lf 1135030259721961500))) (node (node (node (lf 9597689991) (lf 8265069198701746569292) (lf 9597689991) (lf 9597689991)) (node (lf 837768498751226002) (lf 1062963873886077008) (lf 837768498751226002) (lf 837768498751226002)) (lf 2023623) (lf 3490079)) (node (node (lf 9731956871) (lf 101164197019656) (lf 9731956871) (lf 9731956871)) (lf 138001528610987) (lf 7852564549) (lf 138551552344092)) (node (node (lf 31337759285257) (lf 12617678868) (lf 31337759285257) (lf 31337759285257)) (lf 15503794375) (lf 1135039063399416036) (lf 11274616860)) (node (node (lf 99517145063557) (lf 1071960076413943844) (lf 99517145063557) (lf 99517145063557)) (lf 53331750412361) (lf 2007273) (lf 8265042157312772997160))) (node (node (node (lf 79791760605869320014209028) (lf 1826976) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 101716973740197) (lf 1777817) (lf 3440961)) (node (node (lf 1225023080250834952) (lf 10738565132) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 138551351550132) (lf 16577798375) (lf 927820693310242832)) (node (node (lf 7969822190145161576596) (lf 801730904363253796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 114912455598217) (lf 1974385) (lf 12885426204)) (node (node (lf 31338833174565) (lf 129753781469226) (lf 31338833174565) (lf 31338833174565)) (lf 114912858317001) (lf 9372081034555501134010) (lf 105565599039546)))) (node (node (node (node (lf 1204363) (lf 131956428636256) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 15570796648) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1990867) (lf 2089153)) (node (node (lf 9597722763) (lf 15570985064) (lf 9597722763) (lf 9597722763)) (lf 35737953542185) (lf 1843423) (lf 3539297)) (node (node (lf 10403111059) (lf 134149814779916) (lf 10403111059) (lf 10403111059)) (lf 12953575613) (lf 15638241449) (lf 7600977371862391160848)) (node (node (lf 8191210140627843104918) (lf 1062947379332612146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 130306155323595) (lf 16846315699) (lf 954875276826345500))) (node (node (node (lf 11074084997) (lf 9298086860234290741312) (lf 11074084997) (lf 11074084997)) (node (lf 16040419471) (lf 8707691962986127622194) (lf 16040419471) (lf 16040419471)) (lf 974871) (lf 3211529)) (node (node (lf 112709673787531) (lf 1099008066416705644) (lf 112709673787531) (lf 112709673787531)) (lf 34638576115755) (lf 1990887) (lf 3187075)) (node (node (lf 810731505810817156) (lf 1098966279941685268) (lf 810731505810817156) (lf 810731505810817156)) (lf 117111747322053) (lf 9224444023324234301610) (lf 92369177608216)) (node (node (lf 1008911880453079184) (lf 107763145932836) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 12322920481182758518798) (lf 139104664461525) (lf 123155906297886))) (node (node (node (lf 10134610055) (lf 8855446074954330406990) (lf 10134610055) (lf 10134610055)) (node (lf 1089973376418857106) (lf 1071986466303623276) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 6510288969) (lf 3162407)) (node (node (lf 13892722831) (lf 129751499767816) (lf 13892722831) (lf 13892722831)) (lf 9224227824150620029098) (lf 15638241477) (lf 1008905283517022260)) (node (node (lf 10330573028832560971784) (lf 130851816718356) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 15503777927) (lf 1135039063399366860) (lf 1008898681950502940)) (node (node (lf 1026913085091496068) (lf 97867675353126) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 53331750412305) (lf 1908953) (lf 9298077839840896450600))) (node (node (node (lf 92919001325703) (lf 14966620196) (lf 92919001325703) (lf 92919001325703)) (lf 99517816152213) (lf 1728715) (lf 3547567)) (node (node (lf 88520417992841) (lf 1062937482385784844) (lf 88520417992841) (lf 88520417992841)) (lf 69823350956063) (lf 16040911015) (lf 7527028265980833103888)) (node (node (lf 10671579283) (lf 1062939682751217700) (lf 10671579283) (lf 10671579283)) (lf 8560226109437932765320) (lf 62129722695761) (lf 14227767324)) (node (node (lf 57728185999399) (lf 101167015591986) (lf 57728185999399) (lf 57728185999399)) (lf 114912858284177) (lf 139105067245757) (lf 109964048269376)))) (node (node (node (node (lf 1597587) (lf 139654889193596) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 129755526299716) (lf 12550758539) (lf 12550758539)) (lf 134704738771141) (lf 2072769)) (node (node (lf 10403045515) (lf 1062965522482430002) (lf 10403045515) (lf 10403045515)) (lf 11511056563710483300376) (lf 1843297) (lf 3309929)) (node (node (lf 1220629) (lf 1044938477039058956) (lf 1220629) (lf 1220629)) (lf 12953559201) (lf 132506789159081) (lf 8855364976076177129488)) (node (node (lf 88521357598865) (lf 1098979474886524984) (lf 88521357598865) (lf 88521357598865)) (lf 130305886871693) (lf 112434676543674628493180980) (lf 954876376337989660))) (node (node (node (lf 13221601413) (lf 9298167925027583557696) (lf 13221601413) (lf 13221601413)) (node (lf 130854635782310) (lf 882808893406216248) (lf 130854635782310) (lf 130854635782310)) (lf 2023641) (lf 3244301)) (node (node (lf 112159850864778) (lf 81372987424776) (lf 112159850864778) (lf 112159850864778)) (lf 103916399648939) (lf 8929278100447367282850) (lf 3383707)) (node (node (lf 954862087250813060) (lf 846766899831537684) (lf 954862087250813060) (lf 954862087250813060)) (lf 125908377247941) (lf 8389501005) (lf 138548666662936)) (node (node (lf 352291) (lf 134151425392676) (lf 352291) (lf 352291)) (lf 8781650092566125297806) (lf 2023667) (lf 7600923336363444011038))) (node (node (node (lf 13356032135) (lf 950357387305697292) (lf 13356032135) (lf 13356032135)) (lf 64325255864371) (lf 14564368585) (lf 3162419)) (node (node (lf 13892706439) (lf 8560117987306438590472) (lf 13892706439) (lf 13892706439)) (lf 9224227823600260169882) (lf 15906676901) (lf 16912769148)) (node (node (lf 88520954912905) (lf 9002812830075578630164) (lf 88520954912905) (lf 88520954912905)) (lf 44535120437257) (lf 16175194343) (lf 864790088797028380)) (node (node (lf 10847144904496058220550) (lf 127554489745446) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 44535388905489) (lf 16980599027) (lf 7379562419573154644020))) (node (node (node (lf 92918464454789) (lf 1099000915631702052) (lf 92918464454789) (lf 92918464454789)) (lf 101716973625493) (lf 1663131) (lf 3260741)) (node (node (lf 114909770817677) (lf 846766899294666764) (lf 114909770817677) (lf 114909770817677)) (lf 12953575583) (lf 1908841) (lf 112159850332176)) (node (node (lf 12550627467) (lf 11409817642) (lf 12550627467) (lf 12550627467)) (lf 13893214411) (lf 1657386792527921232) (lf 17046683676)) (node (node (lf 57727112224777) (lf 129754318340146) (lf 57727112224777) (lf 57727112224777)) (lf 114912724066449) (lf 139104664527037) (lf 139650862661696))))) (node (node (node (node (node (lf 1204357) (lf 138552156323916) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 127555697705016) (lf 128105521160359) (lf 128105521160359)) (lf 132506252353681) (lf 17114816751)) (node (node (lf 110511187435657) (lf 14966784056) (lf 110511187435657) (lf 110511187435657)) (lf 134702322458773) (lf 1024097) (lf 3457359)) (node (node (lf 936836693155233932) (lf 97865930522636) (lf 936836693155233932) (lf 936836693155233932)) (lf 17114325151) (lf 13282128667113555558440) (lf 7527136352371890192400)) (node (node (lf 1288063580368977934) (lf 13154648132) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 8634004080183119200394) (lf 132507057856721) (lf 1135012667535654940))) (node (node (node (lf 4630585349) (lf 9298059838636526469184) (lf 4630585349) (lf 4630585349)) (node (lf 7315218445) (lf 129757942218856) (lf 7315218445) (lf 7315218445)) (lf 1098997070630109332) (lf 1974465)) (node (node (lf 7453250302387237781643) (lf 1062972119954849848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416622761) (lf 843877) (lf 3457393)) (node (node (lf 99516071190675) (lf 129751902421006) (lf 99516071190675) (lf 99516071190675)) (lf 1630403) (lf 15906726091) (lf 864774695634042904)) (node (node (lf 123708011454623) (lf 91270471270436) (lf 123708011454623) (lf 123708011454623)) (lf 1062963875027697860) (lf 139104664576181) (lf 1135023662652096540))) (node (node (node (lf 1006706695) (lf 8265069196502723313736) (lf 1006706695) (lf 1006706695)) (node (lf 92487031319405306755432466) (lf 936856487249707076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1827015) (lf 3424537)) (node (node (lf 9731956875) (lf 91268592222216) (lf 9731956875) (lf 9731956875)) (lf 105015911276699) (lf 7852630117) (lf 1597468)) (node (node (lf 10671546515) (lf 8707628896098669903892) (lf 10671546515) (lf 10671546515)) (lf 8412670172895966150788) (lf 139104396091597) (lf 954849988058529820)) (node (node (lf 1466531) (lf 8707691955289546227748) (lf 1466531) (lf 1466531)) (lf 53331750412365) (lf 2023669) (lf 112161460944936))) (node (node (node (lf 79791760605864921497911300) (lf 1062972117538930708) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 64325255864357) (lf 15101272217) (lf 3350935)) (node (node (lf 44531361898509) (lf 81373255860236) (lf 44531361898509) (lf 44531361898509)) (lf 1135012671898730676) (lf 7047274535) (lf 9663905808)) (node (node (lf 119309428072601) (lf 936852086518841364) (lf 119309428072601) (lf 119309428072601)) (lf 99135754527527676485877768) (lf 16040911055) (lf 1008905279020367900)) (node (node (lf 15503515783) (lf 12617859114) (lf 15503515783) (lf 15503515783)) (lf 53331750363153) (lf 17114816699) (lf 9298077846437966217268)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 12752224318) (lf 128104447385737) (lf 128104447385737)) (lf 8855446076609772716176) (lf 17114833121)) (node (node (lf 7379382255801213173892) (lf 14966882372) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 9002857884217955877012) (lf 1024077) (lf 3473761)) (node (node (lf 10134659219) (lf 114358605185036) (lf 10134659219) (lf 10134659219)) (lf 21475369022) (lf 15638257865) (lf 7527172381168909221904)) (node (node (lf 105014166282383) (lf 15973220462) (lf 105014166282383) (lf 105014166282383)) (lf 59928820162573) (lf 7852679219) (lf 1008916274136809500))) (node (node (node (lf 4630814725) (lf 9298077853035035983936) (lf 4630814725) (lf 4630814725)) (node (lf 16040419495) (lf 134156257230956) (lf 16040419495) (lf 16040419495)) (lf 729111) (lf 3187075)) (node (node (lf 5167521805) (lf 122609506680912) (lf 5167521805) (lf 5167521805)) (lf 12953526425) (lf 1990885) (lf 3309941)) (node (node (lf 117108257235077) (lf 801728704534691860) (lf 117108257235077) (lf 117108257235077)) (lf 97926681079912863791333380) (lf 16040943787) (lf 1008889885857382424)) (node (node (lf 864779649745617040) (lf 97867541135396) (lf 864779649745617040) (lf 864779649745617040)) (lf 1062963875027648652) (lf 16443547861) (lf 1144037459110920220))) (node (node (node (lf 10134560903) (lf 8855365009061525962828) (lf 10134560903) (lf 10134560903)) (node (lf 1089973376486105250) (lf 1071971073140834384) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 1630359) (lf 3195173)) (node (node (lf 113809185431687) (lf 12617580552) (lf 113809185431687) (lf 113809185431687)) (lf 102816351084699) (lf 6778560549) (lf 13087522846)) (node (node (lf 10330428896601853558792) (lf 107762072190996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 13490512007) (lf 1080994218402152652) (lf 837761893560287260)) (node (node (lf 125906229469349) (lf 1098981674178215972) (lf 125906229469349) (lf 125906229469349)) (lf 62127843434569) (lf 2007257) (lf 8855337967672552390696))) (node (node (node (lf 84122371432583) (lf 129756533358700) (lf 84122371432583) (lf 84122371432583)) (lf 101716973740181) (lf 1827019) (lf 3473729)) (node (node (lf 79724190736521) (lf 801728703997820940) (lf 79724190736521) (lf 79724190736521)) (lf 1564735) (lf 15638257863) (lf 1008885487810871312)) (node (node (lf 7969822186296669536392) (lf 828752502127525924) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 128107668906181) (lf 62129856946281) (lf 13422362652)) (node (node (lf 22542605918217) (lf 134151828045866) (lf 22542605918217) (lf 22542605918217)) (lf 123709085573325) (lf 2072701) (lf 123157785346106)))) (node (node (node (node (lf 1335435) (lf 138553498501216) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 15839232108) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1728659) (lf 17114734785)) (node (node (lf 10403029131) (lf 15571083368) (lf 10403029131) (lf 10403029131)) (lf 35737953542169) (lf 1827023) (lf 3178857)) (node (node (lf 12013723795) (lf 846777894411108364) (lf 12013723795) (lf 12013723795)) (lf 12953575609) (lf 128108474212521) (lf 8265060158517142978576)) (node (node (lf 8191210140627843104910) (lf 1098976176351641650) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 114912724082829) (lf 9224480056519836713138) (lf 1008918473160097820))) (node (node (node (lf 13221568645) (lf 9371873836529263165504) (lf 13221568645) (lf 13221568645)) (node (lf 12819161231) (lf 9002839868166017318962) (lf 12819161231) (lf 12819161231)) (lf 1777875) (lf 3293449)) (node (node (lf 112709673787525) (lf 720652915320127496) (lf 112709673787525) (lf 112709673787525)) (lf 172627486793770) (lf 1990891) (lf 3219847)) (node (node (lf 954846693886673028) (lf 90169885884436) (lf 954846693886673028) (lf 954846693886673028)) (lf 112713432342661) (lf 1941613) (lf 9297969744653746339864)) (node (node (lf 1008911880453030032) (lf 114360215797796) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 131405532684431) (lf 139104664461493) (lf 138549069316126))) (node (node (node (lf 11208351879) (lf 950340894631034892) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 9003074065242245660740) (lf 1482805) (lf 1482805)) (lf 6510288921) (lf 3211559)) (node (node (lf 10671480971) (lf 134149546344456) (lf 10671480971) (lf 10671480971)) (lf 9224227824150620029082) (lf 15638241445) (lf 12886237248)) (node (node (lf 88520954929301) (lf 134150351650836) (lf 88520954929301) (lf 88520954929301)) (lf 8486430125394151096454) (lf 1957999) (lf 1080956277062172700)) (node (node (lf 8412526037914533249156) (lf 101166210285606) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 62127843434513) (lf 1908921) (lf 105565196386356))) (node (node (node (lf 110511187370119) (lf 1004400584444756004) (lf 110511187370119) (lf 110511187370119)) (lf 134702322573477) (lf 2056403) (lf 3178821)) (node (node (lf 114909770817679) (lf 1098966279404814348) (lf 114909770817679) (lf 114909770817679)) (lf 69823216705567) (lf 16577781927) (lf 8264898028930557345808)) (node (node (lf 10671579275) (lf 1098968479770247204) (lf 10671579275) (lf 10671579275)) (lf 8560262138234951729288) (lf 1657386792662171752) (lf 15033171996)) (node (node (lf 57727112241161) (lf 12617924658) (lf 57727112241161) (lf 57727112241161)) (lf 123709085573265) (lf 16980549869) (lf 113262583201856)))) (node (node (node (node (lf 7158066364012550996100) (lf 7527172407557188288576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772115115) (lf 134153572876356) (lf 15772115115) (lf 15772115115)) (lf 119311307415701) (lf 16980517089)) (node (node (lf 11476787339) (lf 1062972119552196658) (lf 11476787339) (lf 11476787339)) (lf 106115288703145) (lf 193520556769360) (lf 3342697)) (node (node (lf 29139004497941) (lf 1062952875548573708) (lf 29139004497941) (lf 29139004497941)) (lf 12953526433) (lf 15638012073) (lf 8855446040869469945872)) (node (node (lf 106113677910169) (lf 129754989854828) (lf 106113677910169) (lf 106113677910169)) (lf 130306155323589) (lf 13724936101521842143284) (lf 1008919572671741980))) (node (node (node (lf 11074183301) (lf 9298239982621621616704) (lf 11074183301) (lf 11074183301)) (node (lf 130853293572238) (lf 1044938479991849016) (lf 130853293572238) (lf 130853293572238)) (lf 1777815) (lf 3408145)) (node (node (lf 112159649513604) (lf 10738532360) (lf 112159649513604) (lf 112159649513604)) (lf 103916399648923) (lf 7315726437) (lf 3473791)) (node (node (lf 2080579607) (lf 9002749779680795328532) (lf 2080579607) (lf 2080579607)) (lf 117111747289221) (lf 132507057873101) (lf 7822284261949826400280)) (node (node (lf 417827) (lf 6789203550022498926628) (lf 417827) (lf 417827)) (lf 8781650092566125265038) (lf 2089207) (lf 7822284265248361283614))) (node (node (node (lf 7305658333200028598407) (lf 1098994316951322636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 29140480991253) (lf 1777877) (lf 3195187)) (node (node (lf 13892837519) (lf 882808890184990728) (lf 13892837519) (lf 13892837519)) (lf 139101174472891) (lf 16443547845) (lf 16913031292)) (node (node (lf 101715631349909) (lf 846777894947979284) (lf 101715631349909) (lf 101715631349909)) (lf 48933166948361) (lf 17114734831) (lf 900818886352863260)) (node (node (lf 10847144904496058220550) (lf 129753513033766) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 62128917192781) (lf 16980599019) (lf 7600923348458071916596))) (node (node (node (lf 110510650499205) (lf 14966636582) (lf 110510650499205) (lf 110510650499205)) (lf 134702591025317) (lf 2056347) (lf 3293509)) (node (node (lf 114909770817673) (lf 91268860657676) (lf 114909770817673) (lf 114909770817673)) (lf 140200686117023) (lf 62129453998121) (lf 116557896908816)) (node (node (lf 837756402512576650) (lf 1062942981286101034) (lf 837756402512576650) (lf 837756402512576650)) (lf 15772262603) (lf 132507192107241) (lf 1008908577555300380)) (node (node (lf 57728185999369) (lf 130853829984306) (lf 57728185999369) (lf 57728185999369)) (lf 123709085556881) (lf 1139548161054703804) (lf 123158724870216))))))
set_option maxRecDepth 524288 in
private def p18574 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb442404b3b85de10ce0bc819a86cb005409a415188be109c2d5811d0d260544195843306c92ce61a583ba966f0e041d44b35887e066a599c4d90a992cc61bf8480965f03540844b2d88fe182a595c147003d2ca6234851f0d7a0dda1dac34907692c9e0a3811a964b13541a14b2388ba2b7a590c52f04412b4e02184e303b129a628f83790d7b11342ec46b7872a1202355c55907611a8628f83748d3f00cc01b842480a7014c229462f867a1a4a295c5a30a5505b6230816c86f709743174333893629a2197c49b15a509160fb837a83b706ec0ed41bf837e0912123c1bf048d0c8e191832e86630c8c19841cb86460cca0dcc1b903951a2e35b86aa8cf31adc33c464f8d6e193a332c6bd0cc9199e333869e8d03199c34046378d1618da331c6a10cc5190e350864283bf06ec0ef4b1f802a094a576c11704a11a9e22e86a695c712545764ad5838e2b52548c02d152129d60e38a748aab09dc2aa4a7784ee29da0ecc1c103b1075e0e081d686830c941a04345864a0d122cbc4150b2d0b560e282d48237105c08d41d38382074a0eac1c103a907460e081d083d3070c0f444a5892a1292212c41108490e1e194838686870c941a143bb892e0eea1abc32706ad08860e28220877b125c1de43b9892e0ee21dfc497077d0f0624b83c08c1712643054253838e094a12ac1c704a909460e38250849b071c126424f838e093a0ccc49b0331064e24d819294bb126c52e4195893606520cbc49b032d1a9623186a48b87170c5714ab5838a2ad2538c1c514e1298624d8a608337126c0cd4b1d869a114a2dac3fd06e50ce620885b506712c6e134826b138905b60b6817102522bf2562c49b15892c6620d889a8d4b12541fc84a48d0715ec3528682818b0314065801e827f04fc0c14af383822bca58bc5df0bba12f258ac3f1074d2c4e23f85fe8d671acc34146bb8d7a1aec3014b1181fa0e9a585c46116152c3e05b801e86cf0d241b346a58d661a92213c45f084d2c360e0828a95bb0a2c56e828c961716e457d4b0982fa0e042404add807e075231fc6490c7d1a1635e8684885f13ac2b54155806202e20a7c155085e053a35ac49503421ad20a9c1530d53191c33644278822109a353c41115b91956208865488471aa435343398672108a546c4110b722a32213c5ab084d2c1e0a1849b033a064c0b8816d018a2c1a326c9dd03fe1932583c12715f92bee2088afa960b04cc095801e96070df42404b0188c22b7a57fc0870a112bf603d806f003d19d62e185c5097919ce33a86728d0f1aa43434afb8262109a57cc41509012bde278852095eb296c00f4af389ae074a578c49b05f62972577c0d1036d2bb61ff84a48c8f1acc3234aeb8b8216f425e4ae989360c0452e46b586021ad2573c5e50bc612f2572c039026a005405f4ae3882a178c2cb4429882210a2570c4990bce0c143054adf8822109a56ec33508452b6e1f8837d07512b66268854c8d27104421146918d261a4256bc5230afe2ae256ac11304992b4e0a48ad1869e114a325c64b0d7a2b3e334830e959b168c2d78acb8ac6159425e4ac98b4a16c425e4ac788da05b2562c177018a064a561c6910d2619c2560c6bd0d751ae630186bb0d7a19a4186452b882216bc29584bc8b5316842d484bc8c931ae432446b5828629721c2c17d070a12022a8c4950aa1195619a842489f3019c32a86b50c6513de27c84f708a501760e184f900b92afe25b84b90232094a55ec039017d2aee04c80b8957313442a74ab786160ba2330c1c50cc12ad6294866181320882060c0a3090102f605e800501810a6e32a86b50cc20a6a13cc1c7022609e453a4ab388d2147c2ec4ab18902296c1cd80be8cff1a2c33f4aaf817e2ab61ce848095570d341bc4aa98bfa0bb2553c113154b00e409a4aa387361202550c34f003d2a7e191841b066129660e38a5880bb01740f44a9d8a46153254dc17d02f6007a54cc2f905a518ee35b863a952f05ec16b4a9589ba1532549c6ab0d6e1a621a3c325074a0d1a548c323099a106c1994a8f838200fc14081d8951b11742134a8b8732120232ec6b50cb92a2623d83aa8c6318c43574a87864a0d1a542c05d08a52a0e2758520950319f4356c6a10d5918be086858f037e19dc317865d048929fe0e0803b03a115560e0855494fb1ad432a43b78382010c27181d680b30c9c02c83b709e60d5a53dc5250a4e120253cc5cd042d29de0e0859309c2076400382508d630c9402184e306851916192804309c60d12214c45f085118c631886448cbf1adc32f467b87020eaa31ec63d0d6219ea53ac59304a529ce0e0804309c60752538c533014a08822aac4e10b26094c00381d88aa3116c25241dd8aa212b42aa41bd837a012c0ee4a6f8d7a192a1bdc04906f5298e24a8463080612924dbc49714c50dbe4dd838b136d0da61b7836908a529b6295856a94d717ac2f484bc94d329840cd852d82ee007a1bdc4e703bd0dd61bd843b06e914ae296852b0901142e235816e8a1311ac0b844a78a16129c2844a6782ee029a532c49706960df41f683ba94c70d2c1df46c18bc217fa326c8c7119a07d446941738c9a1a4c360416982e610fc0b442d58582028c11042d385aa11fc1694a61828e05d40cd4a5f8a82152425e4a5d82f20652528c5730ae2294252dc0970136120252cc11304a1) (ReplayFast.packedGroup 6 0x1542325c401075d0cf619e842886770cec34f8bb70d7e01120c1c64b0305314619a845d064e01cc1b944a588061542233c4670949313e25e853f0a6b0dfc10f85348683136c1a045b78b6e169c25e4187886a061a626c2d9154314cc1c3446388b62b7a1f9c46306960fcc1b94327864e2a8231dc4db09a20dc231ac63b0c69312e17a881889f306ec02484f8989316dc2d38aca988f0d5427d4c45938a28cc12f895e988713d410b4c4180862d5261fc03f02792416482828a987b12b425785ec987712c425c854e98732d3403c8218986f14ec0578912973312bc5cc4c358a520882619c1e309792c961b58b2483af13740eb45918b2217b2618c933029a2302617c439090130b626c84db085102ee04c80ba86a70d4c1e04c2b89c6145a5a6cb4d043130a640080630e052d365a6808e984f0a7c1904c25878e20ca5a8c37716a20dd2389c34b01910f661ec8712984701cc1ba47f3839e0a423ddc4e10bfd1ec617887f28d971ec436587ba9843088425681d8983f09243dc4b63937a28bc11289ee93d3287411389e88f73050408d434f869e2d8a38dca111436106c4a646cb85e21ee2364c3e307be0f2438d46c78d921b2c00f406d8d8e1b1400f406b8262307a000c06b000201b260fc2a516c1307614882890b2609525d6c30117592ce606a83f5167106660cc843f09493046179877c87ef0fdc252843b087e0eec23e81928f730bcc3dc4b97813e2e5a424c84110912f661e98bd897cb07ec5f24be984d22fa2603c49918212f4626f8c068707050c5e840d9870603624e1c09913852bc60a18af0971f116c2124287850e2e3a19cc45d0671306e12585c29833156430241858c960612578c19f15e12dae1e68b6a982f05e424d85e1090130560bc8192982706740a18171158a2bf2608c413064e11b42df8452981f0214290496388b61a4a49fc93912c6096449f4c0d85961202605c9e5044a2822463c8c711a626e40f789dc9813117c2124a41855e2b1a51cc92f04c224aa4e6ca39148209644e640c981920e0c1dd4c0788420d125acc51116b1301629c85788abb189c2a64347807a136c1a3455b8aba156c25e4c03873e1ac2122c1c7038a0b6a0ddc1bb0489300600480be97ff00ec5e94bfd89ae2fee01d81d4848f163c1234bf989ae083c5fbc03503a908261048bf6910f12cc2a747fd82be06ca3f6c4f103d11ece3d987fd05ee1fb243fc88710ea07b443f4bf789e2014602881e897eb011c0334bf383c6084a3d8c2f505e61ec2215c04908552fc602481de89d31394282442b89d2077a1d9c49f08560eca5f7c50517db199c32d4beb809a03825f3cbe7110d2fa613289ce97cf225c0fd887497cb07f44664be385161084144463d80520c8c31e80b297c30db435846818d0218e25cfc2fd173d06ae23381ab15c52e7e0d18b9e97bf06a41904849909221141e6884e97bb134c275852f0b4612f25edc26504b626ba420c3df10812f661e483cf108521061e983e5108121261e383d91091299e22f85ab0d25036606c8a6697af044404e801e97ab242c4d98229142d27ce29489cb89ba153a4e1c03b017d1a3e211868e935b113421e837706e203fc20548c7935a07f40f888c6935b270c461491f80660242482c2910226095247ec91f135a241411288fc935b089c4d6491f923e272c11189f297a713740ea4bd1833e06525e7c4e103a52f363b586fd816202ac37e49ad845226b251bca5b1685270e0fb89a692bb278c4fe8225135d256600a813a927325644ae89c304d224e24aec26704ca25724acca3712b209ac4df4bcb89ba074a5e4c03902751c160558704978f010400f4bc585fe03123f3c03f08511afe01f804308491aae29c853b0fcd1a1e35f86870d552efe3498bbf15bd2f0e0bc81b097832b7c3498113177f010409a4bbd880a14741bc4bbb880a1ac25dcc3bf077a113c23e819a8cab117432a45278a4e0e1a5dbc039007a1092062cba701892ed62688214818b0314296cba70332065c0a4852c9767031c066801e976301f4038801e973b068c5ce4baf88f60e9a17dc2fb02f20b5a5d6c179032d2eae21f844f06ed033e1a980cf07752ea60038250974f05d40a381948ca7194c1914b2782ea2c9a5d2c17509012e8e2f082d6974316541284b2b82922caa355c3db06921aaa5cfc0d1032d2e7617e8b9b81a206625ccc4b70a9d2e5e11082350bca182a5cac915044627ba5c9c9b313ce088c4854b91844a285a5c7c03f171b13840ec4b8b89de13b4229413d89ba076209cc13d000e04e25c4c40102092e1e002808e970b00ec05c4b83813e007a5c0c52915290ca6194848096ff11440cd4b7d89ba145e01d81d88107020c00f45138a26145c25e4b7b8a5e12f25bcc00303d1194e340865296ef136c1a1435786ae114a5bac38107592dce04a80b896e3179c3054b6f86960ee25b6c5bd0b2d2dae1a483b096d30d1426d83aa96cf066c06dc0d701b6007a5b2c5e105c217fa5b1c1e100bd2d86042816896bf02140b84b5d89361134220860b031a12025adc43b089e05ba5acc51509792d5e23682b102dd2d562718a8696a711440b84b518696102a5a7c5230a9d2d360288212969700f41a14b498d3e08625a3c47b07592b46007813480ab01545684b45806e00c41d74b43807202e25a0c21d05b12cfe52d80ba967b)) (q (ReplayFast.packedGroup 6 0x25e420e820301c62fd445f4c8b83d6132428346578992195c645865a924325ac4768921006a34025f7c4e706c2009c2648cbf037614ec5f74a9f805a132454f84cd19ae19fc29c84a90a031a742804a938992009c0ff8d05064614f429d85991526129a682c67d0cfe1ab434e85990a72129a54fc02d153d2fc60868bf0866319e4013836106621ec420c83890276005455e4d0389ae145a680c0ef16e533fe112897c848f04341234cfd89c2145c67bccf711d9322e33c8667064614ec282464f8d321a74327863700d12c8e25b85ba8f2b2c8c3ca4bed97da141a591c0af0dfd107605e8cfb083a25f23f3cc8b094d1076476822312d613744c287e70bfa1074543c4b70aa51f9e26e8a8f125a1f9c09e827104f626044c18cfd150e2c8c3584cfd932224b44c3842919f91f9e4c887e70086261c20d86ff015602bc3ca441d951e0a0c67c85bb1972107435f4cfd88360dec37f80af152133ee67b80bd11d933e61418b8c99ef2634113897c99eb021467747e780861f9a679c1b7036a050c2194cef88da33ba678c085020133be158817086e711a41b94bb781a203145db869f0201307e0bc8480967b0b3c59e46a98302192460f414f86261aa40a74c59852e0c4a40dc5b3158520560bc8143033a06523bcc779102a124c40d481598b2186c40a4ced88da0aa40b74c158286067460a4ceb82860c04219435388da0d4a674c5b315f5339e01a816898b312243bc4c5181a22eb219dcce708fa0ff432a8c590676044465a80b518a22c12673c47d07fa0cdc05b83a899cb11a41bc47b189861ec2630ca710a5203041104b918432085c0e681e116812bd60e381c505b9094e20a82528c7b0d8431e4a5394a625aa4d4c227135129562558c6094a725f411188ec94a30e8c0ee44ed82822bd21b4c4ed17160da4527c45f068929365278a51149615bc5264a4f949e294c2ba8a54963726cc5c889e69487290c4af4a339466097413389c0946727141308a3294872c6c5214b6d897a29ac2d2824b16d9180601184c106c2106c1988c8b0a0d10c6351868515820ec4218860099c70c7c4c24ce1895613c42dd85d899bf2cc425e4cdd81be336e1f78c8e8a130aa45634077828a01dc2844b7f96fe182a653c2f5159f329c56745458a8a12f2577c19515de066a616c2f904412a06616842915be0e9422e8b4a899b13345404cd989aa0d121c5c38b06ba0c8a540c41b153e2a042cf4cd788362a7c540859a92ef097c131897699ab12cc290405b80ba07a402d8452947702e404b8192939f28ec49e89cf04c6270251dca3b12b609844b44a3b84d6097c51d408d801a001404644c5800a07520dcc4c50371334e2358327003e01dc1b94ccf82ea064a59bc93115aa264a318c145033a032c0c9433b810e11ac19a865507fa0cec1b98129064e02d459b459d821a106c2c781250c621672321c1250c86072a5a8cccf16a2103a668c34d06ed333e2348465081d3336088817e9997120c24284890f2933260e081c305560842429c4910926214a531c1a514c52fc653e865d17e212a40df468189860d8400086810645331e5b08085151e0842662c417082204ea661c143158a064c084817515f93306023802101ca019a65fc4c30376304e19186790cad193e267864f0cf2304c0dc4afb88c22bea65ec53104411aee51d89cf04b2290a0c1c2f502e7060c18784350d7504fe0b9813e997714a429282d8997330242dd493b9276098c4e44cb789ee0d5a65ac111026932ce20884150b750fde06983f6982704841984b07800e001415e8221096e094a3d8c36106450d4e1548b0702ea304a06ec0dd06a518be2d7845f0c5d0d3e03c834e8d971ec436543f7834a0fda5eec1c517b914ae29586a698c7318c1d44cb18b561a9a657c2770b2616ea656c58b0b0a0eba655c50f19530d341b8430386062dc235dc6bb0cd1329e5608604994b155c6484ca389c216ea650c4d7193f00fc0ec4c9d83c6085a64dc5290a99326626c85ba867b2e3419e81d8992f17a42f58b5914d617042ec4af7882e105412845698ad23242412c4d7040a2bda410c381014f0874053435386fa0d4a1e6c821079a2092410c3e5104132565ac82188fe70a7c3f94ac388be2b7a28cc51906e9142e561849e854b0a94285471387ea1c4a209c381014d0ca620983289927057410b4c9181aa0fc4647c37d0779190e321867c8a17022c2854b03892e2c0a212c33f084932362828323191719e434c4af9897a29ac57c43cd87ca0f32410c3d310412bd6222814515e930961ef8c2496a710f45a94b4195362d0400f4c898012006c09a4c8794b602fa642cadf08521174358483387ca0f7c40f43cd879a20ca265c4db150d009601284cb0371320e0898c81807e04ea5e8c04117a131fe339831298fb08a44c6432d8eea0cb43b84c7b87ca127a63cc4e3068931de01f81d0983f19ac1894127824e307a63ac2f50ef90cee235812f06752a8e20885e10bf20afc551869298e7120c3ba47b185ea1ec2638c1c7038a0b4a637c5b90bfd31b62c48b6498d7033c54d4c69847a090402b81e898cf136c26c869298cb00e409b4c6389b61532630c4b30a990b5629482d498bf2ecc0804c5d8972153262dc909044e279262cc3fd066a0ea262bc07d0201315623583fd06f1307e0bd8c1e96d32da41d44c5387fe) (ReplayFast.packedGroup 6 0x13ec5d581e306a228fc51e89c511b607f41b087c48a9716bc0058ae708be16fc2f385e3049e176c18582e70bca11fc5658aef089e17442e684fb03c62d541a8c295003b0a5c39a400b803a002c1928135181101b630980d700da198c36740d7890e1b62036c5af0c26117c2df82ef0bca176c23f847709322b9c5ab8143032a06742cd8b8b033613cc1a6835106aa18443bc840d149a152c06b87b9025204bc03647b98f72109406d4b5789261d0a5aacc0915be311426f8c33076d2c962f38b2515c50bc657185e705e22c96249876a964718245074b0d89ba2ed2583cc6303b92b8e57184890bb6184c40b4ae38bb61dea56ec9f7056a279a129c41704a52ae61808b66956f175c108418f831e03dc0da44cb8a522ae21a0c52309b217dc2a640378822110421b84cb068200dc1bc4ab1831e06ca550c20d15e52a7e208841719012a4e27085d8934f0d844d34a9180723312422c5fd108929d621b8c2e948713c426b820516f20752519ca171216089c4f349e598b62822422c4d91965210e1f383eb10891c4642183e307be1c42421c70f07d6210a4b4ca4317d224f41338968859b0b3460649dd822604da4ebc9091362088c4f244cd805a13324e4c1a31789269e0138cbe8d03009c340459987fa1662264c1a919e10e2e264838a8397133c0e544a784e2129a086c523021909c61388b0690a71224429498f814a2a820a8c45902a125f60018c38927f115463d493b81122ef20e5c02f039524e60188b72919b00fc13e81d084e709cc15f811914e91936466864d13ae233649c88cd03ee281a49cc1f503e6234a0f6c93903da26c40fa89b89273269c4eb81fb13b907b60f881ec9243126c240844503291c762568b22878f0f1c38e49198c3a0baa481c98f131a15bc4c5465d84be197247dc6131187203c409c4890ee91ec60428b568dc718344094199834a0ffc0cc46e1889a339236fc13b003e05140b646cd84ea09dc214414d85560532195c46506551b1e0fd88c282b3056408046bb99e62eb2319c46906ed0d9e27f836687070c94005801d08be1a4c3198c0885ff0bfc1c146af833a050c1838b9a8413082412146ad834a314a2a8c407034a15422cec59d12720974130893a8d3707a411d469794661aea345c6270ef1197613289928657069457140138cba004c36d4019833a0caa009c61b0016007400c801300da1b7a33ec2f318311976243848909061972331c143180d197e192865e80db124c036465f8dc6299c370465d864a002c00e801900261b1c53386cc8c8716cc3494641864a002c00e8b8f12c618ce2d981348653178424d81790651167649c893f04b6097c4e4459b88ee11c42294599816e01fc085458f91f6240c11289188aff03f405e450394f62b62140c03f05020742280c4e1195d129e13882bd18410dee5868adc866f068c24d80d118a22e7c5ce833708f205dc21f845100b612cc27a822104810cde0d180d118a22e7c11d824302ee2c82048c03501210cae0a18cf486470694628414f823e053a159c37906ea0cdc19341ed83da281a14ec47d074d0a0e0a1819d15d109ee35f8b8c848f2a1465b420f882e2e920dfc283179d06f65fc88d080ef021c57f807702d205045e34163804e1ec20a6c1a916bd04961fe83aa821b13442bf854c81f7130c1ad85730a020c8a000ccff000225aa047c3a1164901a601e8ab0804713545a54001811e261c4c280fb12fa089c271804314e62a3c0ec8cf903d6095c13888ed130626444968981098e163c08680011312058c4c5820f040a22fc4bc814d00462fc402486330c8201a40928359083231e20b1c10d0b1e131c0f5857502c622fc101897909ce140c0df865f0d31058e2c78363029a129c34b86990d3619743458663048e166414e82b30bde2ada000c04309c6076412b8a7303d60e843588b5517c210741ac8419117e038c2cd814d000218dc35740fb811e25f41138cff130a25ac13d8987185623b2047c97d044e33fc4c2808f01f625ac13d88ed1a06262a07dccff12d6023c4c580fb130a25f411388ed09ae2a3c01384c90076145c67c825704e2260c49689911302053420d810d0b3a14f432140fb811e03ec45f8bf9131503ee67f896a811f2614195897d044e33fc0de835906c20d6c047837b12d609ec07d8a7f03a200d445b40fb841622fa047c96b007e0a1c14088ed117e262407d80b9001a0054047813b02c61a4a32bc13b026a167e230869286f724b467f896b037a0d6c1b084c912fa089c29b837b19fa264420d88ed117e26244c18a7f01f609a40f5820319f625e41c484e7152219f433f86ad0d3a167c29c850286f72614141899113062614138841b005a06f41ad8361099225f4113853711da22fc4c4898101f60dec67d8389039506f64c2897d044e33fc0de896b11da00ec53f8cf904ae0a044c88a9f1259140633f8500866307dc5f741bd92fa33fc1988027037912a63338506837b07ac264822712d622fc101892112f2139c5f681bc866326144be822719fe0cc425484e712d623b44bc803b0402080c67c8983117e2644549825704d2097428b892d130218062578a58866307ac4c284c912fa089c67f865712d623b4490803b117e33e44c886010a0e24b434c82810661195e0f58657099225f40de8c8b0d321a7433c863706460e240f58cff12d6))) (q (q (ReplayFast.packedGroup 6 0x2b1424d81790bc2034c3188481180e0e1a052c5e102f20b84122849b02f210442f08481084e299c02085ab08be0b846598b6502562ddc53d8c6715d612f4197850f003e1764052826f17e1181e306824710a5178e2488804848f0cac1238611190115a606880a70602004c2198a610292158c00f869f1711158e0e181c50475091e12386af1901091e12382e98c1a320213dc3fd1955091e6298c81091a09ec3a080d108be0c1c5308569002616fc174847f02ee182c2b18221048e178c5df424788be104412342e988be03441838a610026126c1858aef02920ba40058bbf16fe178e3618acc85d310443178cc706160ba4009881b0b6604cc58a88fd0bca178c303872691fb10442408069070229c458281c111f909ee246827a99af123406b427b81ae122413d46d58d4e148213dc6d508be0c2c17480d1060e298400985bf08fe05dc3058563044209ec22f8411060e15a42df824781a2206c2d981330d4e08ec009849b03862cac12346d58c5e104418582e901a20c1c53080130b7e126c5778cc702921b5430585e50bc6002c40d81330e4f16bc1218b0f097a078c0ea8bd48dab117c2088607090229c466b827b849a2efc2e8827b159a322439386d499af0e0440d85b3160a2c540e0839b11f9314e2468c52998f29ec2a6474190261d02629c30b0c5a0c2c63d8013028e052418080a701a205e42f38c5315ea007c461833f867e2b3458a4cc580262eca65fc2f30fdd305623c819a872f0e5c05e40d381a630521a9c01306a532de0a2806f02e132ce2f085bd0496203a657caeb0bb1322e06f8cea9903122440c4c7d838607041084c7b82f20c045774c798b4e306a631c307174e004c2964c5398a62b8262dc20518af0c1c1214c53860a11442194c39872e120207dc4e501f52b2e0098aca9867124c40b45b18b7e16c42d28acb0c16090c0f18ae680cb0f3c0324c2f89121cea615c3050d75307e248880297bf0be45ef412d828a05c203dc12d00f5303e23d847d05ad18fe31488c281db060431f80ec981b11ec1d44c078972007a063c087181d029e05a838102fa031c05345458a7e1512549c4d7152530062df860a9023124c4084b8981a22e24587c0b5161d2fbe1e08b49889e10ca3eac53b0fa91afe4c782cc88b31afc5a4436785ee3062032c45900ca0d9a5dcc2c30582263c2404a99838a071c54c4a0d893609441268af70b2a307a0ebc1ed0c9a00d40eb4727852e31122cdc1c70382273a091c1230b361c9a4fac013176204222b0c3010ac1007600e87c293e3033c1be84fa8ac315845dc494b9296283413189f493571b4414a86d28b1f26ac4f8858f0446271a5edcbc717912d861358a00922306a41558b60921b22e447f890d12222f6c5f74bf597fe0a7c5be44fb8006003405f443d887610f427d4bf18bc20b6a3e2c3610f892fb61068bfc97d3092454b4a3b813228ea5f0c0130ab5005e00b8c0097b722e447f81f712212f1e00a8007017d2f162088480977b002400d813a976b003c001813a975b00fc47c4ba58002266a296c0db0a592e8660589b0866f0cdc0688c5696af11844804a7d83a20a0403d442b94fa10aa4c6c001131928ee01880be92ff00044bf48ed92d631f447649ed806224e451d490195a624024d4c94912ae09744a548e791ce089c4a9427196ae09c40ec490184f61a4a47cc9ed11f208a44d448f991f208944804aaf800e04645574b1f8bba2c7c65e4b9f89ee2e2c0f64b9b97362e7c4a5825f13e92e7e132825912912e6e4d88bdb126d2e3e00a800701712566002895896f3026455e485b84ca216a5afc26b12952d5e25684af163e0882547c4d7151d2d562708516966f08145794b29806a07421abc22512a50456007811506ad1f4e18e898c8b8b09fc5e745658aca171418146f985a62e8416c46f58fa61be41ef86f48fa70fac1f087d280f706a403d8168964b17841708b409647092c2cb4b1588be1a4a4dcca0703f226e2563c0f9158d2b8e0d48085198e084426b821695a30df458a4a4d854e022459449ed937627b41118912947f2cdc4b782611339277609c89dd051528f60888ccd05c204ea4d5c58f044e08a44d549c594b62af246dc8db128b2514500825913792516133825d135d23ee483825d1229236e50689b104c227d2284c1a102861422443c4ab110d1f160fb87c4901f16842cb47c5804213e23dcc00111ea25fc11189748e6b117c229473389ba2a3a367cbbf027116be0e181c50479152e0018ad087730fc41dc400b8a96124c00541238246047c39f4365800a0d92005c00b0c2a1db22cdc1210f05152e30a800b0bb61fea005c61300160d463ec84890eb5002e2ed85e706160b9c0058b2285e32bf40b5406d82421cba005cae3001601b20cac4870eed035e244880e80db122c47d403389261dda005c5bf0bb6179c18582e715c6178c12782ef05e2179423f845f00162b7c3498613064a00cc03680d716ae050c0ca815f0bb21a5c5ac83b680db2b7c185847f177e1ccc0878aee8067117c3098adf06162b8c23f814b177e043c5778b568017176c2f3830b05ce2b8c2f1824f164a0bc4036800b038a1b0c3628c89023e256c15a89448017184c2d785db0bce0c2c1738ae30bc6093c17882ef00da002c57385bf08fe2d5c5658aef0a96113c0a38421026a17442e6803f0066) (ReplayFast.packedGroup 6 0x1b62081c0d102051b76020877c8db703ac47246d980821dea361c2f50e85192632486c28c670f1c38f412b82562a32204c63308110f16424884b10a20f1442a46c3949623841b08a468ac321042b046b9828e333a35ac00d170d07be0f789d88d67285450181ff119d1abe4d988cf03fa2852320c641119d1aa6001800d01711a7e04c8b848c831904509468786c21f9c0b14053809e014a0f7c1ef136519b602480208cd7117c23486448ccb050c0cd46638f9601043ab465f907601043d54197836e065a279c1b509e519561f487108c9f241412746498c9229241b188de8c930d6c1ae88e28c8f191c4e0825b1279191e12c826512b517ae20887348127024c07285ea83df07bc4674387870e242a320c0e9124518f6595819a8c6b0b442ca825489db13b410c46318076010c1d640218042019a308c8b31152106c431460b838a29ac65e40b38042024c66086350165181e0b281b68b07160c5a743d987b2178e1f08842878f0f1c38c44e98ade13a21ecc5e307be0f622f5c4bf072218f22f1c71907ca1c3a2e1c4db169516ae62587f88acb1db4608876a8ac32f6442383db1099156e55f84808a7b1bc4057879a8a6b12bc25b854c8a5714c42f64357926e0d5c4a14509800224ca279c001133d13b60188b4c894b01043e144919652074401f8168885b12bc5434425884a18742168c3288cb0fc41be8c6b16051096212842d8c5210b2231c259120d114e0898bc8886b10d429c853b105d10d641f853d105910b630d842c8163010405580b10e0d05b605a816d02820514587442d8082124c3fd442780262f5a212c0410ff10fde18b8a0282eb051c0ba8aee823f0df41f880cf023d0ede6668480871703c407e823f040a16321a0cc790aca297c5b28c49068216da1c3c8cf01ca248a1c1c15f19250da6002836886f310042a3858c86d30e045b443418bd614d219fc0df0ac10cbe1688b1e865303c45b9432584622e5a03dc2a100f50c8e2f48b22861b16f440740ef81de24e2178c58106810ba6013838a856f18fc3c140ad88c202b2142cc7d17210a0e25a8ce0848b12ac1b4421b98e22d020d0cc7d192900ae015864e80ef0c9403b4183889613b20c0c32706f1054e32a82850d4d0546535855b189d053e0bd8a9b17660784121414996560912099c0d10ac62eda08fcb0f020902a60a1819d158a0bc2020c0a90082047c24986130c36060c40e41319536032a08fc4930c361eda08ec25d130103b604486a081b326044c8826112d502a602081490912183405440d795fa317a056c12f084902a63da81831031016e60d805995960c0a020c0410c36010402d848d015a0684408805901520c2c14140ad891a016c0208059015a124c3128613103a19043f8873d05e6035c0a987da81af16cc231812b02660bcc06b86dd0ef2036c56785570ab2336c40640ad891a204202cc6b500b102a6098850880b3204424980a90c821c0c39e8059100e1f6c056811f052e1aa202cc17909361b743ed8059052e30a40a740a98c4a190439e85b308c604ac099811d12c602a406bc491100d02a619a81790e061b743bc88011852036c55c83e901da2cac0548820811f0fbc1be830101be2d241dd405988ca0fe419a86a70b46173465480ca8083016c24680590082052424485ef0cbe023c06b86d9084e04a409787ef197e047406c80dd8c321de206ccacf061e155c2ac86690cd6202c3328649056e12440c0821b100a02a406c80dd003d023e38080d7197e1cec30c8779061e178c3368cb10d66191c3ff806307d20542020c48d02921784020814311860ca42138129025e0912020c30b11860ca42138a67014a32241b28041011d091e582881a848b05e4180824480b30ba4244805919ae2064244805b048e16fc674800b0cc60c1c30586d909222b344028ac30c5e2b54173c5c31595091e18581b7048e0a0e1738984848f117c2d986d918c604cc56f424595ea2d9a047cb2b18f50166246805b0912023c02c8818819710443178a6b19bd016624484910b7e2b842f38179060a2bd41858c2b08be104424d80cb0286198c229805909e614ac40240cb836e032c40240d38b822bac5358b3081970c1452e81790bce2bd42df8ae1070624841c0833f1655023e371881080b71234122805b06460cac0d283f70c36189460f84a50ef2124c3f8880d100e200417986871831016e24680d7048e05242448283084e299c0208325023a16ac069845f0822126c39d81430032067409483b7158a0c343ec86d90f9228fc57e801f0196330c080808f118e172c0f3805a85072c2c6174149891230ca069c283029202942138a670082126c20881790bc212041948143003206743188129076e2b14069801f15160e6c0e287b882930a0c2138a67008216ac22f830b065217840bc80d1060231ec5308af502922c945df430d852626ac0b642838506124c39e4247848a091c2448c33197e18643bc85e3159e155c2ac8c911015091e2448246814b0ca417080a4848f123412380d70296117c068830114c230cc2d58bbe848f123412340a58b6605e4208849b0bc202945338a8b0d81091e06b814b0db21b6c2d9845f061631ec0a48247014a30ca123cadf014e2c120a9c11f052e1ae41868435085a054a122c247048a184c248880884df240c3bc42458c0e3202069c143033a)) (q (ReplayFast.packedGroup 6 0x223c44c8897005e03ea329c0130a4a0b7c18e815305d6070c436865300721cd451b8aad101a2a6a329c15316fa0e94604863f099e2ab415f859d0b5f1c040a9875a899f223458c88608373133c01781fb06b6194c0dc4273802600e40e18131146e296c2d742238026054c0e189d7173609cc06588810e2a088c43a471590b621622adcb370479094e129855a8db327944f1822711f51b5e131899c88c311844f1825b12851186473822704b6241a16fc77308c20b7c36846c98d922792355c9e513fa096c355427182a609c2364c9fd04ba28ba230c31d07aa0c6c230899a85c7132411682e288c31874175831d08c608a41ea815308c22d541438cf712660af412d899488c31874175831d08c60f544d2826904ba24cc4ca8461057a33da230c229151e0a0418d831d02a602f45ed8ae5010a2d4c23085d88d57239c4a3446387aa054c30e87790d561f4a114c3d510020f5411487790636118c18e86d702a618743558ae50d9230c451d898c8d93054c39184930e6d118e11483d50ef20c6c0a9861d0d561b62114c3d50ee60b7c11486d108c60c6c36444638636271a114c22907aa0a4c23180bd03521b5e4c68b79147605a2368c7790a7614e4403422987aa0c7447683d50ee60c6c36b8229057a1b4418e815315ca24ac12d896c8daf0f54369c31d13191b463b983d5174208a418e896e8d93302c114c2bd04511b161348b628c67099c135896088c70f54400422997362de4319822908c62422319c9fd04b228221eac61d03b90f2e0a9873319ce04f21e3c6c5078e18cc1e583d510a118ce31986c58d921b141e983d70e2d1b16364871507d621321e3c855078e0f84427459b93be28744d38a2681b72c9c06d455d972a26f20e1c55d03861b5a2aec0410d89075e0e281c11725070e2ae831d038a263425c855d063612c430e81c1038615342c2821303ae1b422aec59b097207140e084b10aba2c6a2cdc621038a070458d8c3b038a07045c98b1b074a1b4c2fb859b1912167c5de480f802607145c1406f9796074401d8a32802300440378169101b004c00685ae9017085c650821090130e44401480586ae25741318b6290030c744764691935e26f413189368ce30dfc53d83a68cd3101428c42b3968a0aca0a4c21d02910ece33486710d0a1a441d9465f8cbe14ec3cbc82b00821e5a3c9c0410f2519ee05a867a8f6f1edc5108a270ae228a23dbc7b70aea15cc51647b78f6e288a3ffcccd15590ede2088b931636222c05a85f70be20e741db8a808ff709844b747f994aa134406347f38b021fae66282408f972f5455d8b1a8f431e841bb445784ee1f2a22ac45708aa1ca236ac62f0da91c9621287668bc717dc145433582421c9213dc33504f50ee61be83b887b3178c1ec47698a22327232ac76909121faa041c513043225f404145e38bc6195442583dd10a11c3e38788168fe315d450a412d80ea04b23f7c29102260a2a3dac4690f691c06244842484fb09f464243d987b21c023f3c4af04a11bb61e983eb0dd91f665e08a97177d1f2e13a8ade8f93148c58d474792da096c4b7424b82a62fa2124c2f902a60a343a38291049609240e6821b176601c40f08285048608ec2758b7a8f87087c11d47c1838e070414547bf8636338a218c2fd086116be001800f0b5d1ede2b78a248f6b170458e47b3863e08623d0c0ff06e11e6e2d682a70bba177c3c18b59039e32ba099c1a305fa04cc5ce40b381ca02ca08ac47302291e0e0a989048eeb054c554456182a630721bdc15306f50f162b083c48cab038c32a477382a62462274c4bf09d10fde18a83f684f711a413d477193e21aa23abc153184d1d1e0a987f28e87054c5f146038c7e180a3a0cb0b16ad1cf60a98c6e851f054c147428d82a60a32148c15305210a2e0a9828a8513054c14442eb82a60baa176c15305d90b960a982e48b870e942e1430d8bba0c3239dc15310891cd60a98a908dbf054c53f45b182a6222a142c153050916be36f8134829f16bc0a740d38886034a2b1c5630b610cde17e83368e4f0054557448582a629f208ac417022910661338b5e8507170414141d783d6075a171c2ab15c5036e00980da85c30a8c190415380660b8c047871f0066186439a8727008200cc17082e30aca0c3c3388c730d22106439380410ef224fc24281530ee11cd630680328e4f00cc17186f08e3f1c0c3fc4033811e1c4401988168e331f04020874880671c4404780328e23121c387c4890ef51c0e020877680b716fc02c85a500b504ce21f81328de312243b646dd80821eb236cc31d13351b2e3d0804110691b0e36587b28d070ffc1d746038f7e01043a34557961e0eba032c4ff0d060192296c977132e09ac4b6444d9526145a218cba70a59023e218861b0c52023c3fd4431811e124c314876c877b01043b7418780821d6a0a9c76f02a61dd2047c0410c4a184c378808f0efa0cac3bc83bd00821c0c567830f0e86155c3348cdb14de2b0406181870c050ef602086c2811f184c04786dc830b1134559408f8c4a1b6430986f10ef2023c020874308620bd465383ef06fa155c1de80c303091c0e0208acf0ab21dca047c7790e06023c218c0410dce10c43b947038ef20104185856500822b3c2ab855919ba1dca378c6d90082123c3b846e3808231d2218c55907ae10c460246d98c36) (q (ReplayFast.packedGroup 6 0x68c35c81070212013c0f2405f8926017c24480d1014e08cc0cc871e814f017c20081c109120344249855f014e0fdc0ca871e83cb1004068855f038207940c98a7317a60a720cac0d1080206942a886a503261604322829c80bf017c3bd40a7816a05dc209405f81a2029c176849300be065405a8177082608cc2b28a0e832b10040e080d10abe0fdc0ca810703ca064c5ff8a73053906560d28194814f1004068855f038205e418080a70949013e027848e892703440e084010abe15840f281a3092507962008107016a0792249c401038203442af85610926166405a856303c9166620080d10abe158424981070ac706943bb84870ef5157e01d80350209124e2448041080203442af80b5020e0694249883c8ac32f4c0ea84d70b19157e20081c101a207940d2855d89121c7a0f2c6b913e9017e20080d10aba017c2af858d18b62ff202fc0b7016a0e742c081c109ba14fc0a68bd307ee03442b081e50c12034420081c1041e003c038805f16ba27d20f2c0d10802070424d820302120634304820f0902079420a84848ac32cb4252455d81a21004082803517f2157c62b858d04062f4a2adc0890c89155e2868c428a972b4c1d3420f8936083c2a2c1c1003e123c02183a88a27130c1ad84e5191913266338552897b07cc4ec445f88be16cc1468457052112e623c847308fe025c51b848b82aa05a21b3c6a90172091404c82d880db01b43b342f78e3618fa126c3ad05bd031605b80c4829304641678561049904fe2a5891e80d718a403584250f5d01ae212806b0c521eac3bf813f05ee0d9c3028ca50f3d04fe314877f05ee004409f872e80d710940a4848b00d618fa245c62909161eb20a4c4250c521d22009c0130291020e00980828863004c218424980260922259c0130f3512c6009860a88cb004c23244a5802618f21a0c0130681047e009811e829f004c0a740a9802602a20a8c01302a1091e009824681a7004c06940cb8026032a248c0130ac5123e0098b0e890b004c2a2446380262baa22cc01316cd11360098bb08677004c19d428580260a1220cc0130b6d0fde0098b2a8307004c0c1421b8026086a1e6c01316d90cd600989c88667004c66942e38026325a157c01315f1068600981a08557004c5ac428380262f72122c0131535031600980c4846f004c289422980262c5a0dcc013159106a600985a882e3004c582414d802619d20a0c01315cd04ce0098a6a825b004c199407b8026297a03bc0130979007e009801e80d7004c09940118c4e18a43808077055606a40b88773064201ac008877680d7004c03b8085035233bc0a082ab08da04b4664814d161e01ec62f401180ee06a4008861d199601ac3ed848f0ec105c6009801100ee021466482ab122206a42368cef025a05045ef8463161e06e40978c5e8023189c009825700ee0aac0d4861d002202144888cc902e20b7c07d82eb014e08a41718b0f028233ba114c229028233d2114c013003e2c3c5d6417180ee0aac042891104ae202c0d48321045608dc2648077055606a4190861d04ae02145a9846d089a05340ee8b1a82db2d8c5d0825d12b905360098077055606a400880851222202c664814d028208dc58784c8818f03ec47640778e0201dc3a640ad8962317203bc2af03d606a4056832100ee124403d81d509ae031c50a89d903ea0fda06bca0901ae289a0acc0130aad035e0fa89de818f02b403b81eb0352124403d81d50956135c02886b280ef06a405683210c4e035c58d8bd5013230b425684b3013207140f5822b03da14840638aff00ee05a414a8abc81af189c30e81dd14aa06a40f5846d196e07a40f68ad90ff213440868521097214a40b8823f0b320cd2056c01303d612140ac8be703da189c30e81a902a6070c11482eb002211b402e81e90b820a0c053816d015a17ac0a080d682b3004c0a981a903d6121431382290386187407d801105d617340ac8a41158605040dc8b0f0799056600981a90b9a07ac24281530c4e08a40e1861d01f600443f6887f0832104458a86d502da02b4094824511f2203c0ac44198c3a0bac31380fb03d612140a981b9079a114c46d43cd91f20af446d43cb8e021d6a19ac14119890a6604785fb0c590a56227843f0b69007600e829505321ce218ac3cd104620c41e7883a85ab0b5432e874685ab24bc4988259125504c6252874c81f70c7407d813115b214a418a8a53021a054c2ad427380a207b2111c46d0bb104c613980fb063a054c09882d5037104c618e853502a61c040988ad3027a1ccc1e580071812326431f8251066a26a2098c2eb01f60c541398a550a6a0b7c0a9822305e232640988c688447275c2ae88db04d2099c52c89368263004c10981e102a6070c317845f08b229ac0988a9b08920b742ec8a5904450b5622f890114a509ce16f8b810a522ccc2a6862f05d60af446d81b98c7e1c040a9808f09061d9a07dc2df073a03ec29482d5156a0b0c5998ad914ea17642218449155903ee0a98b7d05be0e941d1831d01f62ccc56c827305be0e244c3896b1312260c20c8957145609940dc4419883206e44c5427381f615340a982df062a0c7452a862f17922ed409c8b8f021e33d423681e902e203bc11d40fb82a62df416f83a507460c741c48a550a6a12b4291852505d6194c39d85cd193232e413988751126) (ReplayFast.packedGroup 6 0x61c31387d68863263c2938b1a85c70ed417140e78976039a211c5730a2505ce10781728027071400943e18f7e260a1e8c08718a906fe2ca81be876b1f040e143b1838e164c03b428584960a12069c44901a50e6e20b8726856700141594137826e0a3a159c009000e0aca1a4ca33170a2c6a19dc21d003d0c8e3c88041104d0b6e3ce83d10f19093613a8c3e837f0b4429540e783720c8a062c0c511a2039c45d40c5818a0d220ddc119051906a612282da80cf0a1c0a98cf9037e2b4c01a81bb03520e6c651806703d6254c1d8842d0ada146c1c4824c80cf06a40a9839b194614040dd8067037e2b4c2d7828704b60cec0f589fd13f20ec4216856d0a360e2434389fa86770cec1cdc15315a60a1c604433b835206ec67c80350a020cec46c424d92a222f4343894e835306ec033829319f200d40a98b55037e16bc14381c10bfa093453b86ab0a6606a2126c24d0bea17f40dd806702a62d541438a77052616bc355839b0582120444f825b10cd09362fe81bb00ce0a4c0a98ad316aa16bc143855505ca1aac30c8a7104990e6e44e825b10c906ee0dd8067052633e401a81bf14f20a1c2d78cf9000a129c29b8067052608bc0df8205073617e434582ec837714dc033815316aa16bc1438a7708c1019e1f083b4809306ec32d86670cb218dc273804909860d844d38505186e019a209c8d5143a277c513859b015e1f12200c94f12820cc44a843f7912a225c24043e186360ed418e8982876b17e417641a98ed206a219dc28702a62b4c19d83b18bfa054c1d7c5351812326219dc6270ee909ee0bc82e4841f082c59440cb84f6083c19d80ca84b309641338a0087530ea4133825911410ea643e825d10ed0e6e1cd8a0913fa096c4a9439b86aa0de412d89550ade25421bcca070ade282a1aac9ff0ade27ea1a9c2b104450d3e2ca85ec81d305740db40e781ce22e2062c0e901890d2636d892484bf1a4412f894904c2255a12fc25f16c10cde2968a39126907f64dc81fd13610cae4ce87fb13250c5604787fc862310e4225816a85fb0bf4385830b87c61de217ec3e107be1c320a6c14d060507962b683df07a61e4c0f242ef85de20c41eb870a85df0fac1e98708853312344094297862a0104187420f8b461a9a0f2cc2507a620a20ccc2690a1106562c2829882e700d454981d88237010408d877b011e0c2c094c4870e3d046e020860d0efa1b8c0b9410394f6136c2a940f38252007a076c5bf16e1039608d801e818b2494072890e8153070427085d10b9a06e410b803503b1017e1ff805e80db137454e406582f20c045d1405f875e0ea426e837f0a99013e0e0804f03460bf421880c5066d013e02f803b006a013c0d283ff0205013e079804f041e017c0218a6700762b6c01f8007038202a403281530bf61c041d783c30ef20794036879f0f1e03b4397876706920a5c1d88c7f0d1101b638081990d2a19cc1aa806d0e5231643af406d8e021a3434a86850ce62dac2ac834e80cb1c043b6835309fa013c107805f008600ec56d8a6701e600fc3bc830f0382001c054806d032a01942d6832b0d1a1a543428ac10ce60de421f84510bb20a4c136831105de15940bc8ba286f31dbc27f87530eb215641da867d1832030c59d874e815311b4054406586f22b6c03284830e590de63af84ff0e95019603286950ce631620cac04300762b6c0278779061e00640e684830eca1cb40ca8c5886ab1cac62c8762869f195462c873080db013c107805f0086299c01f877906a600ec56d80f3069e0c3c3d2878f01da13fc2bc87550a6e00640e68b470e5e01b43b385ff052e17444af4353809e083c02f804300762b6c53380f30ef20d3c187820f0ef2299c56d857b01da0d4c2ac84830f390d4e24187a8869f1c7c351868509061ea43ce878d0ab22daa195c1c1039a0d4c032872d09061cba032c30f03320c3c3cf878f0eaa03b4032430f861e1e7c1e7878e861f0f941e9878a82b315f4347849e81e7013c107805f0086299c01d8adb006a001c00181c107fa298c0ac83750a6e137427e850f0a3e01ec0e98cb30aba15943bc81e5061e19bc21185770afa03b424183d30f3903b63d785590f3d017e027820f00be0ff423480ed0b5a03cc5398089054e29a2079c3fd01da16b40e080f3149a2f4a076cad301da074214ec56b0f6d083e195862c83cb029424187848333115424f419588aa142a0c9c9ef145e089c48a410793c627f4113890681e7054c2d685ff16262ebc5a380f301fa02d41fb819280bf017c0478a67014e0104639871e814f1bc438f40a5856e122441c405f809e126c32284110d5a18b402f838102ee12042f881070cf5017e02786450d5a19ac31684e30382126c1fb80a715a629cc052845709660c3439e807b0a820d5402f410788220e4c60b839f0cd607045698a7309661cf2053c1c10c8a091c569405f88c617aa027c0d10802013c2a3805f020a192c5448ad314e61cf42ad405f809e0704200854701a2157c02f80a709c6041c2ee82290a1a2f841bc4107809e029c56984010a8e03442af805f0736070433d83f7041e1cf41a78644814f1004027854701a2157c02f81c10cf60fdc0f280f9033a187c31083a7175e0dfc05385ff18f60b92053c1c116aa09fc20c850d0aae0de202fca7303aa1b7c5d787ba809f034420081c100be))))) (q (q (q (ReplayFast.packedGroup 6 0x36417282bd12fd0986042857b06a5096615f82e4826f16bc2fd85f90c3a0b9409b825908ce2742127c15302f232d42cf8a3c8227044c30e85fb0be617e42d78153134a21c4437897504d609844998995049e1ee452d8453025e2af4172841f1545093e30e8506825f054c229859f154d044e2fd85f30bf2045c0a98ad3025e07ac4d1887110de268425f81131336082c10088c112f60b9c01d824f01c62cfc1c489a685cf23040b188f4822726940a98ad30b5e09a412e8933132a00fc0898656804f009c024424f804e0d8427c41d186ca1d044ac412f82a60744097419983322692097c2810bf617e42db85ae8243046c39081210c0503ce09780f283b30b9c0a64013902a05d40094117849e045c30c82ec832b0cac5d04117849e045c1724147828e050c3674117849e023c0ec862d0be606542eb85cd022e16bc25388db07520af415f88f90b5e0cac0a9873508a612be0348a66875316bc1d482bd095e21ec13388b4895f21d413382251105129e12781170b9a175c0ec8195094e0af45d044a791b616ba0ecc60d049e0bb208bc24f022e16bc0a98aa105da2a3c0ec851700ce17ec00282ef094e0f862e5894a85df019c1f085ae849f045c2d781530636187417582ef049e0af41eb8a8f0a2e019c1f0c5c113c90f5e30e82eb057a1532195c6c506ad093e2e6831d0b5e093c54785cb07c1093e2d7831b049d0bbe30e831b0b0a03ea08bc5d7022d093e18e8945065616ba08bc5af09a6135c0a984af022e296446d4117895e135c26981530b5e1674127825105de134415e88f9022e175428a83d7158e05ba1ebc5af0b3a0af41eb861d003a2e821ebc5af0b3a0af40a9855705d90bbe26b84d10b5e134c2ce82bd171e23e20f8c4390ef1077e0a981790602092c00982d880970f5c02082ee805b0d6c3db8575046a08bc4a989271376277c01681f10096139c60981de8bd706b40fe446784ce097423345cb8b9609a412d8a008b97255c12e89488b83064c13485bf91ce250a049cad3143e2cdc1168a2b012624a2200c5bf04c6100445e45bf93f22754465833113f516de517895304c627f22dac20103a1058e1b081628b1f1edc3bc413582ea04d209bc5e10b5e054c45388a5138e17e4522863304c228d415e8113057e163c0348bc90b3e2a9200dc2a919da2fe414840098552071c004801b026d16a629285ec8b37280c12e89f68b3307040e28b1a8afb3134240457b8b962d4a2bcc20300a10c8e36583cf064502c614b8778815f02c405745778ac20a2421c45738bc232f22b2c47f18c102be37480af0f0113ce34f84f2829b071410f814c8ac70a2c21c4507857a0b921cbc08f05da0b940da8397182d058e273850706c21a6434e86790c6e058c057866c897f130c26084bf14ad15863238c44897b233c25e8a028abb28444678a15134e27622acc52f0f910e364b28967071a23a22aac55509121b9a2aac08f084a1bba2a5c075003d110e2d78415082e09442a543779112054c569417386ee2b4c0b9444180821e6221bc20517f905ce0b9837782a622220b9c443086e05cc21b844106ee147c579454b90ae217c131885c8a7f18fc39f80410e590c16182804e84e709cc0d6452b8822318430b852a884716242c285810052284c50c84231429118612b8461055a245c13488e88a4f0f7c1f586ea8917156c5094423871a108a233c945137d11260ec829f03a90f5608c8111051906ee122809d084e06ec0bf43b7915e22b453d431788820b82164c62707a90b1e221844905c107fe09e854a8173189c05c41ad83fe1b1a05cc5270a9a02e45c985f703ba0e8c50982f10ef217340b4c55b142902e6293854d11120b1c44581ad02d2189c5c982c9062e142426880bd06322e3c2a480b9012e296c1db829102ba1ecc255842d96e61aa434d43b780161be461e4317972600e42a84169835a0b24293854d1726189c1638889111605a4284854d172606b416481690a4e0b1c444888b062e17c42a48b3e862f0c5c51b8a5b09150c5e190860905f230f20d6c54d130a0b1c0d681b085c329ec663854f0be22ab20d6c5270a9a189c1638b930c4607741d181ad074a258c5c78c650aa106b60d684668593153467142c78ab2155c2a688891726222c29382e1062e0a2c16486170c420b1c21682f90f050b1e05a853f058e1582164c55705c20c5c145854d172600e4444888b0a4e15741db82c785920b1c55643b7802215345c9803905c20c5c4ee8527111622242ae8557076e14d43c142e18aae15542a682e08aab15345c980390aae149c18f83b50fde1fcc2aa4561869e1ffa2aec1dd0be2321a2adc573143115562a68b93002200e418f89dd0c3a149c2a68b930aaa07722abc0110a9a149c2ab85598a4e15342a8455797262b9409c8555874a2c522a8cb9315022e4c31f83470e35153630e8527063614b631380fa8a4f1b4c58d450d81160d121ebc50d0dda0f5c3cf451b882e044454543e38dea1de43e883e30ded144e28983cf07ca1fa2289c7e507a61f8a286c6ed0ddd10ee21d86bc8a1718745c041fb8e021d2a017c02f03f6108a284c0b9012e296c282c5f1198d12ee26e803f03a912ce29c87d483a307440e980070fcd127e1d180bc82d300c401c81688927180464f448d81320552230c06f172511562c38bd488a3061c212875c8873) (ReplayFast.packedGroup 6 0x44c5568cc70ce2185c2c84113956a02e4178831903160902084c109014a05e405c4109804e17dc18c8001197604063138b3281872ad41688aac804f009c16480010186104406583190212126c0d1810117260e945408039146e1a4c5b9847f1669040601381010185042606180270172040658a80a50a520b242088001074a0e641cf888b090217c416885950a562c1a07dc51303e1030e06180270002187431387790a6a032c18f80fb01722e4c0d18b8f18ca0a4412840fb8c3a009c3138a550c2a14a405281bf15b20b240008889111628545818a6d0d6e122a065c0011309031e6568ad8818700040638b9301860b4465e80150c69030e00080270592030c063888b11121adc5818001172614a444588890c2a187431387790a06295450a856b0915031e01380c305920e740638ab501320b4453a80fb155a112c06540fb888a032e0088155168605ac18f816e818f0b241d183a50186000444580b9111219c457882ff155a17c41a740c38022000423e8119014a02e45c9819f09720a8450640a588fe11cc23c82cf18c1009e3df802680cf09ac4a640498bce32f2013c0011636009c16782d117aa0264444888b009200e45a1801100d22c544ee4049800225a414883ca804f000458d8bd50cc212dc327400180020294033854d0636009c02480fb05be0c7408b80c305820b0c063873501322d0c008886d18721de443681530272070c481822f046a084c08480cb027d019e00080a50636009c02480fb063a0404052806702a62b4c0838b4300222c5409c410786ca167c4ac410180ce16bc67b81c90201012631380a48003029418d80270a5a029418d831d0b5e00041eb82d4800316bc0338049039200040cc8ba4820700d409e40498092040c49a825b132d040e12e8269125d04064c8811d1305036654581028187009c17540a5804e0bb2049c8dd17ca2312014c3811789009e04980270c3a17ec2f985f90b5e054c06c802911f2041c0528805062a057c24d827b095e04e2052c5f90be617ec30e8093022e009c06c8029020e2d8c47c82e50b5e054c12c82b902260d5c1358121160204042d7826b11f2023c4da841b0186180c08d80a48187059c149808f0cca06740618b73072e02f42aa82b30e022c0c15b87a505b61e741d98312824316bc04985f90bf600a45b18153004e23e42f9861d01b2041c089835704d60b9415c82590386023c0d981b7093603f40788a5b00d212944da8429016e106c1b788028227057c553410796c623e42d7819502da2e8412c812f04ce040643a80688053024c01385fb0bf216bc0a98101020e044c0af80288227054c569812080531d0464180290d91041e0a981010bf22b4c30e82e5007e07441278c77022e17ec013809301b217cc5a1812f065203f407c82dd02260c5410b82390716163a080c153022e17e42fd861d004e024c06c85f3020229fc01d8329020e044e01d82e502a6070c24d827b14b6321c5c283050949041e30e80270be6054c0e1808f024606d2080c15315a6041c1778193041e16d4080890d098e089c4f489d313d623240fb81628203104c48940d981b2054c54f85af10c2226c1318af7110903662d788f916c61cd41ab826b10e5024e30e802702260b9415d85f9022e054c06c813518ee04040af8383045e024c30c83790ef1024e01381130c3a023c17282bb0bf2054c08b85fb01b204d40808157058231dc1c1822d033606d411782bd0e8205742d786190ef21edc07e8137045e23ec1aa825d0126235a09bc299084904d617282bb057a16bc080815f11b504060a9808f036605d40808c7a81b31874013811305ca0af42fd85f902a6023c09a8137062a057c06c8c7a826b0b9415d82bd0b5e00fc09a89fd145e057c12e8a08826b054c04781350365044e0a981130b5e17e42fd81c907c2083c56981170c321de42db81471456287c46b856f14620cc411789e0828f16bc1128263028e0d52112c5af12a215bc4aa8147845e1002091c1b303061ec2089c61d0bf216bc17282bd04bd040621f86ce81b310fc0a340298db2279412e8192804f1874172802901b2044c2fd85f9004e11d4208815310e62b4c1d68a9f0886133c404888c804f00a42fd8153020223b456980270243299c09c40278202045c2fc85fb004e00a44768261050104062fc811300020af42d7825f044a18742fc85af02a62b4c2148101125a048c02081208203054c56985fb022600a40008027022e094c0808311046a03545dc864b04dd094e0428b28820f16bc0c9810704c616fa112cc51004d00a630e82e50be6044c06c8029000217e408b85af058208944b9886910d60cdc4e28c3912e215d406e42258226000401385fb02a62b4c28b89c3095612b456886190bf6045c137860d0ad501264c986d71261009e08985f90b5e009c024800101322d0c5c283368093009c06c81130be600a60a9800103920af4330886b14e2094a013c5fb11da00a408b85f90bf6044c11285af02a62b4c63b81eb0092072447988f711de23c412e8983041e080445b802711d5012600081128053045c2fc85fb02260894138800102a631dc0f58ad30b5e07244c089911316261c12e80291306083c10088bf009225e2138c5fb11d9089647685af00020724496899104c626020e4c2bd04e1036630e8113044a16bc0e485fb0bf2)) (q (ReplayFast.packedGroup 6 0x44ec41f1800226ca0f7c0011215079e00088ce83b7000416940c180020c82051c001018218fc30e8ad30016079c0ed80670145076e31381da83cf0004569850109261c6a0edc00115a630fc54a871d0e350306060849301822b4c53b8428818300040ed80670c3a2b4c00580a3981e0eb400087bf1406064c06086d10872028c12d82871299076e5698c3f1811070e0008a02830f0f1c0a8415f8002064c29d855c815b000450a400b8c4e18740058779015a1c3a060c00113ed02b629c8192814700042cd818080d700042b0801d0d2d002e30e800b0c4e1c4416480a30c2a00ec26e8c9b00da019c0358b730481028e26e8c9b005a0b240518615000212240338a0f00d6242c4fb89e7056a1c12051c001005a137464d8067141e2b743b5400b800200b406587bf0c3a0b240058b93005e02e41d28b8f033e04a429a80a305162a942a840a389b200741448cb8801718740008c350146222c4448a710a5200b43df8481015a048429a828b001616a2056c7bf0c2e03040a940678632032a004c1e70011014e3df802d0bc5002603385ad0346152405685f10012061c01c4009800200245c9403980022e4a004c0670b5a068c1d28a67007200241da403983460e8c05687790c36019c2d685490a82118c0e1803902be014c0db80ca80a700040ed848e8073000403381a303860e8c05687790c3617c42d685d7052200e4029801f03b71dc414b8a12838715042a48463074a299c1d185f10b5a16c40e185d70a1e0a4403d8c650072105452d8332838711a40af85d906ea0dc41538031011a02d419341878b62105c17085b102220e6c14740ad800202b2033c00100ce1de4056c5471635019e30d80011726000458d800100ce02dc2b681e7030e070c2a485f70be20e8c1d2888b1112284c17081db091e195c3b88969052e175c6114067830e068c2fb85f1015a00044d98067143502b600080ad1725061e00081f703de07c40f38b9316360e8c50981870fc20fac37d41f7800207bc0f881e717262c6c1d18a13030e1f841f283d301961f743ef80f114c907be0f3849d08a1079e00081a30bee00bc2f88b9300a62d0c2a841db80020e6c08889ce83a3119466640c3814a030a0e4c00103dd071e093854a837f000401d8235163506e61d080bc8347000458d419b84da16d20ccc0410f11065601a8579040612ac0ea41938002285a0c0c001143505460008a1281e70004324401d80020a1c00e8b930a5217dc0948b32815b00044458889146d014e000809711162224556401d8bee00040948039050e136400e81dd015a2ccc54e8a511116222450983a50a4a19c451b8a5b0222007c0008889111600bc2e885c70b9e17345018053142a06b410c855b0cc501e60008888805f02e40d180ca803b000401c828709b2071429481210cc202642a98625074a0e8c1ce85850b022d0c01784b50c4e171c2e885cf00f22fcc00f810f02a2326421c856901e606cc00e899882a3105c2d88b9f026100be1c48661038a00e40a8800107620a1c2e881b90b4610e409d89cd02f60abc4578879115622c401788a280f3079c03c416f8002222c5e2416d81fa032a0b5c001124505a612b829b03b5059e0a2805302dd058e0da80ca825318640b1877b0c4a189c09441638c4e010431280a682bf0aa4111415380021a5c2b1414980022f520a3c001146504fe00081b3130902360468154812707f4049413d94e22b4c31883ad0132308209bca61036104d60d9804f036d04be0b48a1281770e8401e80ba82471bfc61b8802818308842c88a710181048626c8c9a823b100c1ff83428237085c0f18219039e04cc1424119851a0f8421c411786fe18c2089c66117a904261058bf6820315bc50c40ef981e29c206cc7f1142500a62f885f7051a06ec0148170818b00ec26e850880f316142c08c47090900b60628119004e01e401d81c7012e007c23f82c9005a09345be8bff17ea1aa406c824902fd036619a804e818b01e401382c9005a093454083a509ba000431f861101b20b8430b862b0189036624a8499018b009c164802d00f203141d1839d00762ffc5fa84dd0002036430e862700da0b1c3bc8a95156614941db8a75061e17642448205047e08f45b982f900d50366164807907460e7401384dd092e036464783bb0b020c5a06cc03b01de2dcc0788b2e818b2df45ff8bf5049a071c55a82d104921a7a03cc61d0002009c062810114e6010c164839f04ea071c3138a950a6a1494445888901b2046412a817d048a010c335881b0c8a01e428f81808203009c06286cd04ea00b4063c00105ed031601382c9005a2b4c61f8bcb027a07ac01a82ad020212dc29a80c70b1210e410b8109045a03142af85548213000450d846108462842080c027175204f2016c2870b2609dc2fb8ca315a63022013c001004e00b45c98bd50a5217dc080402d80022614016800105922c6c04c80bf007a02f42bf80270b9a045a016c02700020e240848b1b1116222408982d1059e01a461c86270b9a00045098b1b01320c7c50a81171686055446787b306ea0d8c2f587cf1422130c016411780022854509831f0c5203e446787b306ea0d8c2f5875109121f32089c00102122c6c04c888911160c7c0138279164232f40a48c390b9a189c2c74109804e00042fb84d9074a0e8c084888b1112) (q (ReplayFast.packedGroup 6 0x7601c81490bee0482007c00b050e003c13f85b3003a051c2fb8b3300da18b42f285cd18020c1c05681eb0712009c071802d029602145ad83d10c8a090434081e6805b002c09f40278016058a00ec00b001e16cc0e6827f09c2075c00e862d1702171c2e6805b064a29c424883ad075608ac1a2836d042d00762d6800f850e2b4c604828715a6003c00e8b8d006a13840eb85f7022e168403b85d10ed100760058b8d000a13842dd871d096a16f411080a90c5a08bc181400f828e17dc1d7400b80ce003c314800b003a009c016825b03b6187405180610c4e2e0409283ad0c62191453984e3089216cc33582e30099003e313800e80230e44120400f819618a400582c9004e1efc00e802f14e600b412d81db00c218543bc803f001e03fc07b801100d601740af406b87821022008c2c90c3a08bc32684b30325003e3bc802f059218a4005801d004e00b412d81db00c200443db852f046a041410e8bf700d612ac007856b1672024201fc629003a009c05184d7007e0752035c629004e054400e81c100c204142af801f019e01cc1e24053845e057a017c0270c520074051829f001600b40ed81c1043e00bc08d80530bd20132029c01d03820aaa017c62900160074013802d03b6087405181cf00c21d5c0e0820301fe113407a80890486054412585e909622f842b383c4804f0184314800b05f2032c07880f9003a070401384d717da340c5fe82050f86061a013c0610c2a18a400582f9019603c407e801d0076070401389c309f62f1c05f87eb00f2076c11d82450436066c27a8471026613843138a6d08760322013c0610c2a18a400582f9019603c407e80f9003a07040138a73018e2ffc5fd8baf0496189c25584ad023e0a743bc402780c218a400582f9019603f407c801d007607041568217023607843138ad316fa09143bc8baf041608bc3db401d8c5203bc035801d00a6002c035801d0bc2092c030801102921cf463287bf004e0a2200ec0cb00c200740a480fd00f2068c03580990016093c2d8806100221efc013825b05160a2455e83a717a2137c3a18c650496043c3da8132803b00bc3df8027054200740a9402f805e01ac09087bf004e0a2a017c02f00c101ae00582f900160d44065806100221efc013825b00d6236c5cd8149027210845888ae4811b03ec0a840618c521efc0304083895a3352030c08d0c3a018400580c104b20be406580270c4e076c0008c9b0a6a14a410e85150342084c0f0822d045e02e45838083010205740ad824501c9020e2948083081a2fbc0d84083826e020a05cc061011a187400582f90182009c0ed86271936145409082c90746034c2768469030a18ea046c06100160304065814900f208940d1809905f2087c013800101a62f0c24085e902aa0682030c61d001602e40658bc30c4e0304033802703b607f423b847100c2070c0a4812114aa01ac281828b015a09cc0fd40618182009c005806703b602645a18289173602e4046872503ce1224391874b00c21b9205cc00b15e2189c06080b901a60524013861d00d60484145835081a7002c57880b9018202645a1802705122e6c1a840b98172030606080d309ae0754063803f854618a42e6803e81a7041c060812701a6189c539850b00ce18a401680010759034e060810701ae031c151862702ae19341178a73045a017431480d316a20efa0abc0d7018229cc3148b5107c6054206bc127020e030406382a314e618745fb84ab09ba019c3148627005a00041d6857901ae1bcc3bc8c370f8d035e36880d6824f1a7c083c0c100ce18a40838bfb095600ec2164107801600b40ed40db94e623342e2825e818f18a453f80a2807f00ec01f802d0519030603380c10c52002a060c0c7039e030401d80cb03820ca434f82710266078c11d40c7818200ec5698b55170a02f4083833d018d0306314800b005a076c02685310146073c0e084630bd20aac099847108ee073406080cb0f7e06c4093846d01b6059c19d40db82c20e0c0ab84f68183032c3df81c1034e002c051802d009a073c0e681db0a62030411a822d01b60a1c09985e9055610f417140c18196069c005802d03b6028c0e6819f1786070410e84a4809b002c0e080a3053e073c01681db03fa05f4060826b0496073412282b7009a14bc13a42b7889a01d40d8404d814607340e0800b005a07f4122829f03b6073c10f81e10486013413ac11b030f0aac3b4846301cd03be17c800a81a7102c0c3402d814609b413a845f014609d413b802d0016051c16780ef039a073c13681c10c7e097c620834501a62aca077ca730852031a000c00101dd04be000812e81b3000406c41138002044a080c00102010ad600084f2856700042cd42af80021662150c0010aed0a6e000855c8533000425e4293800215f2148c00107190a3e0008558850b000422a4281800210c213dc0010c8109e60008348835300040d4406580020192138c00106cd01be000806e83af00040eb426f80021f2a135c00105f509a600087d884cf0004359426380021aba130c001070d097e000871a84bb0004589425b8002303a12cc0011531086e000821a84a70004360424f800231c2126c00112390926000891a84830004508423d800217fa11cc0011431089e000894c844b000444542238002283a105c00105b107f600082d683ef) (ReplayFast.packedGroup 6 0x17dc0c085ef007213742c18359005202b407181ef03ce05ac11c804709ca00840378a730976095c12084cd044d008626081eb004212a431c405581da006a014c02900ca00e42eb851f00b6290c14c4029803602bc07580650036161c01c882509ba00a4541823e8053006c2c380650072209401484dd015e1444306823f0a4615ac1f88b4e8053006c2c380650072137403c8225015e075c0ee810d15b2295429a83ff07e214940418a7b01e208142e485d51802045411f809d032201640bf401b80ca089401c80af03ae0414085805500ae161400d8a7300862b4c106805f0c8a00a456c852508be146c6624029807229cc10680cd0052069403dc0a7009d00a601c86450e822b4c021822503ae01ec22b802880f7116c09b405f8036019402a80390a3e29ca00dc06500aa015c2c280af0216041401c80730036028c0868c0d00be03c42eb86a106e6300425d8b5b02ad006e057805700ca01cc05180550c36042c14a851f0bee00e403784bb0c1a006c027813680af015c02a858503b9015e02b807b014301cc051407b80ae0154032803906b201ec03784bb04ae2a342e6818104be200c14885ef099a090203dc51f00a9015e03280af020a00e40eb804315a61ac4620812b19890156057810500ca00e426e8079044a075c063804315a6015c3588c410dc21174555805500da01ec546842702e202840b7407b80ae04a40ee406d8a4a08a4264405780ca00e426e8079044a04a402b847f0a09015e09480650072015c036812f0ef1015e057810b020a031c032803901ca062c569804314e6075c03d8057040217dc0dd407b8072031c5698a73054e085a032c0af0a5201ec0948065018e041426d822d013e03342a78c9b186a15cc03c80a501de16c456940a583ae2a2c07780430489019603d80af00ca0e7c1fe813080cb04a44f981dd044a01e42f88c6100f6098c5cc80af014a03bc02d822b04320ac4153802d02a6094403240a587fe186c0ee407b83ce134429480af03ae029405180d1020a08b404f8c35033604a456c851f08c6143c03d80e703a6072402d40d189a2161c1fe854e814b134429480af03ae034408285870a9e0ffc00785290b0e2b642f884d10a9e0ffc1cf83c309fa14dc112807904821adc630835f00c2029416581d90ef2088c0ac815502f9034626880af013e08d461a823101aa053406880ed02a2088c2c28779079e047c08d82f5022d03b605780eb81ee032a057c55501d602bc09c807904c2023c11280cb01da17c40d786b681db155403c80af027203ac1ca8589011e0984076803909ba032c0eb806d01e229540a08145180103b6294809f046a088411880ed01e2305c01341398aaa02bc13080eb028e027c06584a30252003c09c80f1046215541308147046a027c0248c00827315cc11e40af8aaa098407581a1028e02bc09480cb046a027c25180f1009208c460040af8252155413081a101d604e40d38147046202ac307840b01be009a055c55503de088c05580af179a0bcc29e41a7843e051a09cc55504c206840a3809f01d60884065808f081604e464580908343155413080eb034200e4294822d0392016c0778b0d050a153a0d0c0790aaa137413081a1044a069c2a78a7b083a023c0d7c18b004d069e2c480ea83431554075858913e5049e09382388263028c06bc1e7026202b2067c091019500de082813509b600dc2c0809f0a52154c06a85730bee263c0d08105026a027c61a852903ae1b8406b80770b2e0b3c06740eb83ce054407581ee83431ac4077419f84fe09f20cdc585099506663bc819782a215c411c4179832e05e406580f900b62ff4133419782f2032c07c80fd0bae29cc06341798196016c07c82630bae070c0f381f903e104c61b082408153161405441278ade02b2090c179024e04841f581308237046c0208744823f1e8c020811e826b163411a81468017002c09a40138016004a0c7c00b0569061e0058322815f002c057404b8016012a074c00b01d1061600587fc82fb002c38c417980160bf20bac00b052d059e00581e482c7002c3cb41618016197a0adc00b0c0d055e0058ab082ab002c2d54153801605d20a5c00b08690516005818e827f002c35d4139801606d209bc00b036504ce00581ae8263002c4164127801620aa090c00b0e0d047e00588368237002c3de411780161fda087c00b1061041e005883c81f7002c3c340f1801618b2077c8c7042a016a072cad306ee16c454540d7887a2aaa069c469149d033e1128480819307cc4ed40c781e60dd405140c180161b0c1848222817307b402d40a98b1203ca053c0a9014d02c60058665032d029e00580a6815302a424386130e0502a6020860d0ef5028e1de800b0fe9024600581b680e705440f3835d048101ae1b0824c80cf00c401a814880c305e4630405d845e085a02dc00b026100462c580ad02921014358824100220174020805b0f11017600580110b1602b40a484050d62090440f805b86c2079c07f80ca802305241c4838f00222eec0a8404d828a2a1201fc00b10660f7c1f28198805f002c058400f803a1384007802f028e17dc2e6814714aa07540018bf714e60e240f4829a805f007400784e103a616b4005801d09c2003c0ea800503a62fdc53985c50c5a2e042e685a5001601240eb8acb1802099c115815f0cc5)))) (q (q (ReplayFast.packedGroup 6 0x28c01d84dd0e8201ac32280f2807701bc01d80490292020c02f403b80de052402b80cb01461ac4120803b00a602b2024c05700de051c0a482af019608f42b9800500e6090402480a3007602b426b82290a22075201dc35b007501260378147047a15cc00285dd0bbe052415780810091020e044800a8103135c11b81d48093032c037814704ba08f42b9800508d20abc0a4805700e6186c3d0844f0042051c04f8015000a0abc0a881050092021c3bc81370b1a08cc22c40738bba177c2718c4106862b4c5398229033e08dc0448c9c80af01bc0a381490196015c11e825308f6176c5a38a89027a049402783ff0c8a2c2c09b4057828e052415780730a66015c3258683001d015e065839300ae04a45698a73001e169c20c8089094208dc555407382920eb4092805680df010c0654049807e1c4c024406d81122fda035c08517ed01a62f88c6080cb062c0c6812c80c7126c09f80b10aca111460a405f8b5a2f3a02ec0d507ea015202cc2771719015e32285b915a5012e025877880ab0d2c4db8b4f08d218ea020c0410aa9014e5fc800a808f0f9c1ee81628083048418587790082149c0b1404381f2002a01fc0a3007e0f6c0b1403d8dfa1e5412f80e9019500ee0a8802181fe0082015c4c51869009610c805b012606b44dc88d28037084c05c40198102071a00bc0390292318453885290be22c1a008c0990035002e0088019001600f41d285c309b60d1c208845d002e02fc04b809b00560094223834d00da01a2015c1dd110e08a40b740258022006400583a5017a170c1a3845d127605e2005c025003200440158043008e00ec5be84dd0b62032c03c82e108fe321c029819d0015014e00c80250056004406580fd008e070403c8b7d0b6200ec02184dd05c211fc04b8179026e060c050833302220a92023c011008e031c0b68024808f00ac00c80470bee17c4008802502f2014c0cd8079044a0e7405b8529156a071426880c3155a0b3423281d9085e053a029c01909a200ac0238011004a01e4112800905c22b5c23e816d008e0024021802b0ef2054403980a316de01260b381630792043c020879e808f0094008802b02f2006452886a10141010e01280110086031c03980a30a3e05e2021c02b0032004430d8a508057009400c80a90cd2028a012c019004a031c2c280110aaa009413d80c700321344015822500f2032c0d782e08057004401280c70d520064268855504f6025424a807300f2032c05183f305c2062c07040258032127c008401980560044012803b00322dca015c047002200941128079005610dc06b80a3008600640c980cb00920fb41fd83f9170a063c048809714b602c423587790c12334453681268093006405e8010808f010c00c81b9002100ae00880250076010c00c80bd16e60e241d0829b17fa147c00880430742079c00c855502d600941c4829b1a062fb40e181f70532011c051806302d100960d18011009208bc11c8043003202ec12081f10132079c0c98b43045a089c0b58047004a035c0568263005613a2012c01900221aa4024802503d61fb2012c0430022006405e804903ce068c04c8b43044e0e240c981f10176090402d82070386099401286510cfe072c2e6825e809300440218019034602ec04c81e70aaa072402480a300c6035c5a1805b04220ac460485d304be14fa024c1c901de147c02d4043803215540c9801104f602540a88b8516e609e40f3803d037e090411c82e9045a19dc0e4842b03ed00a623785b103fd008e1f481508033064c00880210252010c00c8779032e03642758023016e02d401484d519b2034c0248d0303460a3c089823309620a0c1344049832603640cb84eb0a720abc12385b30ee201240c381508053008402180a08047010c0108028803304a43bc8011004204a40bc804303260abc0cb80d909d6028400c802309aa06ac2e6804901e1006624c8193004203640cb84eb0086028c09482af002205440398079004600f426a8cd9016a06ac0a085cd160200640ba81d100d10126114823c80870084008812902f2064c3bc851f01b100a6051801103ce05440398363004602b2010c16d0021006e024857301e10046057801b0326079c01080290146010c029864b0022162c035824880a7014c00d802103261de429c8055168e003c11e8b1500ae1b7408340578036064c29c80570082120c3d34057891203ea02ac01b03261de429d853900a600a4051802102c201542448a67065a090202ac4410295014e02180210036064c0578683080e186c36840438052028c0108072805300840148519003602bc0148105028e064c11a8198805302bc20287790042006c0a48147032600a40218af300a6049a021c02100360524021820d0402057a021c01b0326051c28f805d024d00a605783fd0036064c29d80291006064c20183fd080a120c0b040298042117432140218036064c0f38149028e02bc539804309c607ac0108359005204741fe840506d605843bc853b024e08d40f7816b091202ca014c021003605245398147032602bc0828235032e1de428e81348043006c0a48147032602bc358812900420ffc3bc8105046a065a010c01b02921ac4322812915a6003c57d80cb0017029c005401b80ca00e400d802118060084051802901ad008602a8065003602bc20283fd03ba) (ReplayFast.packedGroup 5 0x33a007c7790002008c2aa40058c36003c0018151002e004c00d8005015a01e411285e100720184545824106b6028c2a4801d0a52075c005800108c611a42ec8371089e056c574401b80020f641e380df00a9005e001800f0072087411280790bc2151c30f801300c20c0419f8292801f162400180390002003c047840b00260c0406f806280270004013400f80f200041ca8c170013186c01340058006002c00084d117f201e411280390a5200142c3854f072a002410e82cd182e009c005800107de183c5f5842f04110026005800317f200e4003c22500f201a2002c585000a1784001800b17f200e429484d10a9e054411280790002186c01380611606012a002c00300162fe41128079002d000e0058001091a002c01880010006151c00483a3074a0e7401480c517f205cc051847908ee2234448835b07ed000e05e8001803600ec2c2806f003600040298038800300ec03c822500d2000c01d806f0002006c26885290a9e075c00283cd09e213ac12182c50c36003c2eb828a800b1784001803b00de000400d84d10a52153c00981d70c36003c30680050a4201dc0688a65061a04142178051058a090a002c5d70baa089403c84b509de13c4275850f17160ee41218aed0596236c35b808c8007032c07a800a800300ec00d84d10a52153c009806f03ae032c5fc81d514e62bcc0158003000a001c56d805b079a0d0421784f1009e008407b82310a8a000413680250c36143c0174025837a03245024021820a090c1ff82c5001e04dc154837a8027006c029803b003601bc01c822500f217c46308013156e00ec0378039044a01e42f88c6100361344294854f03ae08b4278810500ee0e5459e830c8027021403e808f0025006e06580430196008401d80490072089403c861b0be2318401280a3015a05441ad82410036041411680d5019a029401b83c48037032c07a804902a2186c01280ad007200b400d822f0c321de40178c8f007d00b601d8039044a01e42f88c610146032c0b2801300fa016c30c84ff0ef1009602f84030092015c03c803b007208942f88c6100be0ff410e83f505020094077848102f614a402e84db0d7e1014065802d135a0674235804d04360614022405f80ae012401c8105045a03ba02ec3fd080a153a016c057009200e401d822500f217c463080cb0a86152426d805d06ea2eac35f80f7086600b202bc049007617c403f80870c3600e4112807918c2004e01c802d0602004a024c03b09ba0124036800a8093032c010861b007613740eb80cb044a01e4024800b006a2fdc0388057005a017c53d86190a9d017e0c4806480af186c03d802c8093)) (q (ReplayFast.packedGroup 4 0x14005814917f202b409180db0c36070c01e819503ea23fa003c003000a051c11e8573002a176c129800b02922fe405680670002083c197813b0232064c055877904660402002c00b0006019c000826f0c36000c306800b0002001411e82530bba060400380c1028627b45c7815b02ba0954159828d06a1001e30d86190006001411e8011000202444c640058016000c03385ad1719000e0018005000d000e001800902a200e426e800b006a0754000800d0a8e187c2aa8047002500362fb85f1000600240a8803909ba002c084803503aa040c03c8225000200341ea8a7b0902272c1be861b019e022c017400d8c36000c004815100721374005803503aa075c000800d003e033c020874101160da2006c00300721374005803503aa000403a80ce8013000c01c84dd0016042401a81d5020601e411281d7000200242f885f70b1200341ea801f00ea003e04780ce801b29ec35b89ca801317c403c82250002003435b8177001100362c4800300721374005803503aa080c03c82250b06272c53d809d047d001600181d7001617840028103006a13742d8800f0036003410e807903522c241c2805918da153a00dc00b000a040c01a800303ae13740ea80190002005e30d80ce801f1864005800509ba00d40ea80010c36003c009c0a30116) (q (ReplayFast.packedGroup 2 0x2d1c1d68b75047a29c45c684e103be075400c81330195001e0058003000a05240338001000e0754004808b001d002600180050292002c1208bf9015a0004051861b06b6054430c840e800f000c00281470292002c00084e1047a15cc00383390e821ad2003c003000a05242708007039e0374000805b0006) (ReplayFast.packedGroup 1 0x198001002e000c0028149000e29cc271800b00ce1d042864007800600140a381490016019c1578001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18574 : (runProg 6 (evenMask 217) (s18574,get4 s18574 0) p18574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h24 h27 h30 h46 h64 h78 h87 h88 h91 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5678 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,(R (R Z7641 u24 24) u88 88),Z1017,Z1017⟩,Z2091,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z181,(R (R Z6404 u24 24) u88 88),Z181,Z181⟩,Z1350,(R (R u109 Z2328 109) u110 110),Z3641⟩,⟨⟨(R Z400 u88 88),(R (R Z6959 u24 24) u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u87 Z1612 87),(R Z2649 u60 60),(R (R Z4844 u27 27) u91 91)⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z7332 u16 16) u24 24) u88 88),(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,(R u109 Z1925 109),(R u128 Z2868 128),(R Z5149 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5754,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1093 u86 86),(R (R Z7673 u24 24) u88 88),(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2201,(R u128 Z3305 128)⟩,⟨⟨(R u65 Z233 65),Z6528,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1451,(R u128 Z2480 128),Z3823⟩,⟨⟨Z475,(R (R (R Z7056 u16 16) u24 24) u88 88),Z475,Z475⟩,(R Z1672 u88 88),Z2677,(R Z4904 u78 78)⟩,⟨⟨Z810,(R Z7379 u16 16),Z810,Z810⟩,Z1982,(R u124 Z2973 124),(R Z5176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z7738 u30 30),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u107 Z2232 107),Z3412⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z6775 u16 16),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,Z1500,(R u49 Z2524 49),Z3885⟩,⟨⟨(R u107 Z542 107),(R (R Z7203 u24 24) u88 88),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1778,Z2768,Z5042⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7435 u30 30),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2048,(R u124 (R u107 Z3033 107) 124),Z5272⟩⟩,⟨⟨⟨Z158,(R (R Z6186 u24 24) u88 88),Z158,Z158⟩,Z1316,(R u107 Z2272 107),Z3581⟩,⟨⟨Z348,(R Z6850 u30 30),Z348,Z348⟩,Z1552,(R u113 Z2557 113),Z4676⟩,⟨⟨Z604,Z7253,Z604,Z604⟩,Z1853,(R u87 Z2823 87),(R Z5119 u78 78)⟩,⟨⟨(R u87 Z968 87),(R (R Z7510 u24 24) u88 88),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2064,(R u109 Z3141 109),Z5612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5686 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R (R Z7648 u24 24) u88 88),Z1025,Z1025⟩,Z2096,(R u128 Z3241 128)⟩,⟨⟨Z186,(R (R (R Z6458 u24 24) u30 30) u88 88),Z186,Z186⟩,Z1354,(R u46 (R u45 Z2333 45) 46),Z3688⟩,⟨⟨(R Z404 u88 88),(R (R Z6972 u24 24) u88 88),(R Z404 u88 88),(R Z404 u88 88)⟩,(R Z1621 u91 91),(R Z2653 u60 60),Z4861⟩,⟨⟨Z751,(R (R (R Z7337 u16 16) u24 24) u88 88),Z751,Z751⟩,Z1943,(R u128 Z2880 128),(R Z5157 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1114 22),(R (R Z7679 u24 24) u88 88),(R u22 Z1114 22),(R u22 Z1114 22)⟩,Z2205,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z247,(R Z6574 u30 30),Z247,Z247⟩,(R u124 Z1455 124),(R u49 Z2496 49),Z3830⟩,⟨⟨Z489,(R (R Z7116 u24 24) u88 88),Z489,Z489⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2714 113),(R Z4912 u78 78)⟩,⟨⟨Z820,(R (R Z7411 u24 24) u88 88),Z820,Z820⟩,(R Z1991 u110 110),(R u124 Z2983 124),(R Z5182 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5798,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1286,(R Z7777 u30 30),Z1286,Z1286⟩,(R u107 Z2236 107),Z3452⟩,⟨⟨Z330,(R (R Z6806 u24 24) u88 88),Z330,Z330⟩,Z1505,(R u49 Z2528 49),(R Z4166 u78 78)⟩,⟨⟨(R u107 Z556 107),(R (R Z7227 u24 24) u88 88),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u43 Z1789 43),Z2777,(R Z5068 u78 78)⟩,⟨⟨Z883,Z7451,Z883,Z883⟩,Z2052,(R u128 (R u124 Z3083 124) 128),(R (R Z5358 u27 27) u91 91)⟩⟩,⟨⟨⟨Z165,(R Z6234 u16 16),Z165,Z165⟩,Z1323,(R u124 (R u107 Z2276 107) 124),Z3614⟩,⟨⟨Z360,(R Z6908 u30 30),Z360,Z360⟩,(R (R Z1569 u78 78) u86 86),(R u49 Z2588 49),(R Z4758 u78 78)⟩,⟨⟨Z612,(R Z7263 u30 30),Z612,Z612⟩,Z1866,(R u87 Z2833 87),(R Z5126 u78 78)⟩,⟨⟨(R Z986 u91 91),(R (R Z7571 u24 24) u88 88),(R Z986 u91 91),(R Z986 u91 91)⟩,Z2068,(R u109 Z3150 109),Z5633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5696 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z7653 u24 24) u30 30) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 (R u107 Z2129 107) 109),(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z191,(R (R Z6470 u24 24) u88 88),Z191,Z191⟩,Z1359,(R u46 (R u45 Z2338 45) 46),Z3762⟩,⟨⟨(R u65 Z437 65),(R (R Z6977 u24 24) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),(R u124 Z2663 124),Z4871⟩,⟨⟨Z764,(R (R (R Z7341 u16 16) u24 24) u88 88),Z764,Z764⟩,Z1962,(R u113 Z2924 113),(R Z5163 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1188 87),(R (R Z7685 u24 24) u88 88),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u43 Z2222 43),Z3326⟩,⟨⟨(R u22 Z267 22),(R Z6584 u30 30),(R u22 Z267 22),(R u22 Z267 22)⟩,(R u124 Z1459 124),(R u113 Z2510 113),Z3854⟩,⟨⟨Z501,(R Z7178 u16 16),Z501,Z501⟩,Z1755,(R u113 Z2725 113),(R Z4920 u78 78)⟩,⟨⟨(R Z825 u78 78),(R (R Z7424 u24 24) u88 88),(R Z825 u78 78),(R Z825 u78 78)⟩,(R (R Z2017 u37 37) u47 47),(R u124 Z2987 124),(R (R Z5247 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1304 u91 91),(R Z7787 u30 30),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u107 Z2240 107),Z3495⟩,⟨⟨(R u87 Z334 87),(R (R Z6823 u24 24) u88 88),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1510,(R u113 Z2549 113),(R (R Z4266 u27 27) u91 91)⟩,⟨⟨(R Z587 u16 16),(R (R Z7233 u24 24) u88 88),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u107 Z1827 107),(R Z2784 u86 86),(R Z5079 u78 78)⟩,⟨⟨(R Z930 u86 86),Z7484,(R Z930 u86 86),(R Z930 u86 86)⟩,Z2056,(R u128 (R u124 Z3091 124) 128),Z5392⟩⟩,⟨⟨⟨Z173,(R Z6280 u16 16),Z173,Z173⟩,Z1338,(R u109 Z2320 109),Z3618⟩,⟨⟨Z381,(R Z6925 u16 16),Z381,Z381⟩,Z1575,(R u113 Z2605 113),(R Z4767 u78 78)⟩,⟨⟨Z616,(R Z7301 u16 16),Z616,Z616⟩,Z1884,Z2843,(R (R (R Z5130 u27 27) u78 78) u91 91)⟩,⟨⟨Z993,Z7593,Z993,Z993⟩,Z2079,(R u128 Z3186 128),(R (R Z5661 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5701 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z7657 u24 24) u30 30) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2155,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R u65 Z226 65),(R (R Z6484 u24 24) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1427,(R u109 (R u107 Z2420 107) 109),Z3794⟩,⟨⟨(R u65 Z449 65),Z6997,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u128 Z1661 128),(R u124 Z2671 124),Z4879⟩,⟨⟨Z775,(R (R Z7353 u16 16) u30 30),Z775,Z775⟩,Z1975,(R Z2968 u60 60),(R Z5170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1192 87),(R Z7702 u30 30),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2227 107),Z3359⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z6719 u24 24) u88 88),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1493,(R u113 Z2517 113),Z3875⟩,⟨⟨(R Z508 u78 78),Z7191,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1771,(R u22 Z2749 22),(R (R Z4992 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7429 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2043,Z2991,(R (R Z5257 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6036,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1309,(R u43 Z2251 43),Z3505⟩,⟨⟨Z341,Z6835,Z341,Z341⟩,Z1516,(R u113 Z2553 113),(R (R Z4494 u27 27) u91 91)⟩,⟨⟨Z593,Z7238,Z593,Z593⟩,Z1837,Z2795,(R Z5087 u78 78)⟩,⟨⟨(R Z934 u86 86),(R (R (R Z7503 u24 24) u30 30) u88 88),(R Z934 u86 86),(R Z934 u86 86)⟩,Z2060,(R u124 Z3102 124),(R (R Z5593 u27 27) u91 91)⟩⟩,⟨⟨⟨Z177,(R Z6316 u30 30),Z177,Z177⟩,Z1343,(R u109 Z2324 109),Z3633⟩,⟨⟨Z390,(R (R Z6934 u24 24) u88 88),Z390,Z390⟩,(R u87 Z1600 87),(R u113 Z2617 113),Z4795⟩,⟨⟨(R u109 Z660 109),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1888,(R (R Z2864 u24 24) u64 64),(R (R (R Z5134 u27 27) u78 78) u91 91)⟩,⟨⟨Z1003,(R (R Z7636 u24 24) u88 88),Z1003,Z1003⟩,Z2086,(R u128 Z3197 128),(R (R Z5667 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5681 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R (R (R Z7643 u24 24) u30 30) u88 88),Z1018,Z1018⟩,Z2093,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z183,Z6444,Z183,Z183⟩,Z1351,(R u46 (R u45 Z2330 45) 46),Z3654⟩,⟨⟨Z401,Z6961,Z401,Z401⟩,(R u87 Z1613 87),(R Z2650 u60 60),(R (R Z4847 u27 27) u91 91)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z7333 u16 16) u24 24) u88 88),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,(R u109 Z1931 109),Z2869,(R Z5151 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1101 22),(R (R Z7674 u24 24) u88 88),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R Z2202 u110 110),(R u128 Z3306 128)⟩,⟨⟨(R u65 Z237 65),(R Z6536 u30 30),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u124 Z1452 124),(R u128 Z2481 128),Z3826⟩,⟨⟨Z478,(R (R (R Z7109 u24 24) u30 30) u88 88),Z478,Z478⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2708 113),(R Z4908 u78 78)⟩,⟨⟨Z811,(R Z7388 u16 16),Z811,Z811⟩,Z1985,(R u124 Z2975 124),(R Z5177 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5791,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z7739 u30 30),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u107 Z2233 107),Z3417⟩,⟨⟨Z300,(R (R Z6781 u24 24) u88 88),Z300,Z300⟩,Z1501,(R u49 Z2525 49),(R (R Z4074 u27 27) u91 91)⟩,⟨⟨(R u107 Z545 107),(R (R Z7215 u24 24) u88 88),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1780,Z2771,(R (R (R Z5061 u27 27) u78 78) u91 91)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7442,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2049,(R u107 Z3037 107),(R (R Z5353 u27 27) u91 91)⟩⟩,⟨⟨⟨Z159,(R Z6198 u30 30),Z159,Z159⟩,Z1317,(R u107 Z2273 107),Z3585⟩,⟨⟨Z353,(R Z6851 u30 30),Z353,Z353⟩,Z1558,(R u113 Z2558 113),Z4704⟩,⟨⟨Z606,Z7255,Z606,Z606⟩,Z1856,(R u87 Z2828 87),(R Z5120 u78 78)⟩,⟨⟨(R u87 Z969 87),(R (R Z7567 u24 24) u88 88),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2065,(R u109 Z3143 109),Z5618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5688 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,(R (R Z7649 u24 24) u88 88),Z1029,Z1029⟩,Z2099,Z3263⟩,⟨⟨Z187,(R (R (R Z6460 u24 24) u30 30) u88 88),Z187,Z187⟩,Z1355,(R u46 (R u45 Z2335 45) 46),Z3756⟩,⟨⟨(R Z405 u88 88),(R (R (R Z6973 u24 24) u30 30) u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,Z1625,(R Z2654 u60 60),Z4863⟩,⟨⟨Z752,(R (R (R Z7338 u16 16) u24 24) u88 88),Z752,Z752⟩,Z1955,(R u128 Z2883 128),(R Z5158 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1185 87),(R (R Z7680 u24 24) u88 88),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u43 Z2212 43),(R u128 Z3310 128)⟩,⟨⟨(R u22 Z261 22),(R Z6576 u30 30),(R u22 Z261 22),(R u22 Z261 22)⟩,Z1456,(R u113 Z2506 113),Z3843⟩,⟨⟨Z495,(R Z7173 u16 16),Z495,Z495⟩,Z1731,(R u113 Z2718 113),(R Z4914 u78 78)⟩,⟨⟨Z821,Z7413,Z821,Z821⟩,(R Z1993 u110 110),(R u124 Z2984 124),(R Z5183 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5807,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1287,(R Z7782 u30 30),Z1287,Z1287⟩,(R u107 Z2237 107),Z3460⟩,⟨⟨Z331,(R (R Z6818 u24 24) u88 88),Z331,Z331⟩,Z1506,(R u49 Z2529 49),(R Z4168 u78 78)⟩,⟨⟨Z565,(R (R Z7228 u24 24) u88 88),Z565,Z565⟩,(R u107 Z1815 107),Z2781,(R Z5075 u78 78)⟩,⟨⟨Z907,(R Z7457 u30 30),Z907,Z907⟩,Z2053,(R u128 (R u124 Z3085 124) 128),Z5378⟩⟩,⟨⟨⟨Z166,(R Z6236 u16 16),Z166,Z166⟩,Z1327,(R u107 Z2277 107),Z3615⟩,⟨⟨Z366,(R Z6918 u16 16),Z366,Z366⟩,(R (R Z1570 u78 78) u86 86),(R u113 Z2602 113),(R Z4760 u78 78)⟩,⟨⟨Z613,(R (R (R Z7295 u16 16) u24 24) u88 88),Z613,Z613⟩,Z1875,Z2834,(R (R (R Z5127 u27 27) u78 78) u91 91)⟩,⟨⟨Z989,(R (R Z7573 u24 24) u88 88),Z989,Z989⟩,Z2069,(R u109 Z3151 109),Z5646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5697 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z7654 u24 24) u30 30) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 (R u107 Z2139 107) 109),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u1 Z195 1),(R (R Z6472 u24 24) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1413,(R u46 (R u45 Z2339 45) 46),Z3763⟩,⟨⟨(R u65 Z440 65),(R (R Z6978 u24 24) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z2664,Z4872⟩,⟨⟨Z772,(R Z7343 u16 16),Z772,Z772⟩,Z1970,(R u113 Z2928 113),(R Z5165 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5770,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1189 87),(R Z7688 u30 30),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u43 Z2223 43),Z3351⟩,⟨⟨Z269,(R Z6594 u30 30),Z269,Z269⟩,Z1466,(R u113 Z2511 113),Z3861⟩,⟨⟨Z505,(R Z7184 u16 16),Z505,Z505⟩,Z1756,(R u113 Z2726 113),(R (R Z4925 u27 27) u91 91)⟩,⟨⟨(R Z826 u78 78),(R (R (R Z7425 u24 24) u30 30) u88 88),(R Z826 u78 78),(R Z826 u78 78)⟩,(R (R Z2018 u37 37) u47 47),(R u124 Z2988 124),(R (R Z5248 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1305,(R Z7788 u30 30),Z1305,Z1305⟩,(R u107 Z2241 107),Z3496⟩,⟨⟨Z335,(R (R Z6824 u24 24) u88 88),Z335,Z335⟩,Z1513,(R u113 Z2550 113),(R (R Z4422 u27 27) u91 91)⟩,⟨⟨(R Z588 u16 16),(R (R Z7234 u24 24) u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u107 Z1828 107),(R Z2785 u86 86),(R Z5081 u78 78)⟩,⟨⟨(R Z931 u86 86),(R (R Z7489 u24 24) u88 88),(R Z931 u86 86),(R Z931 u86 86)⟩,Z2057,(R u124 Z3093 124),Z5393⟩⟩,⟨⟨⟨Z174,(R (R Z6302 u24 24) u88 88),Z174,Z174⟩,Z1340,(R u109 Z2321 109),Z3619⟩,⟨⟨Z383,(R Z6927 u16 16),Z383,Z383⟩,Z1576,(R u113 Z2613 113),(R (R Z4787 u27 27) u91 91)⟩,⟨⟨Z617,(R Z7302 u16 16),Z617,Z617⟩,Z1885,Z2846,(R (R (R Z5131 u27 27) u78 78) u91 91)⟩,⟨⟨Z997,(R Z7601 u30 30),Z997,Z997⟩,Z2080,(R u128 Z3188 128),(R (R Z5662 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5703 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R (R (R Z7658 u24 24) u30 30) u88 88),Z1042,Z1042⟩,Z2175,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u65 Z227 65),(R (R Z6486 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1437 u27 27) u60 60),(R u109 (R u107 Z2421 107) 109),Z3797⟩,⟨⟨Z455,(R Z7002 u30 30),Z455,Z455⟩,(R u128 Z1664 128),(R u124 Z2672 124),Z4884⟩,⟨⟨Z776,(R Z7358 u16 16),Z776,Z776⟩,Z1976,(R Z2970 u60 60),(R Z5171 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5779,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z7703 u30 30),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u107 Z2228 107),Z3373⟩,⟨⟨(R Z296 u86 86),(R (R Z6736 u24 24) u88 88),(R Z296 u86 86),(R Z296 u86 86)⟩,Z1494,(R u113 Z2519 113),Z3880⟩,⟨⟨(R Z510 u78 78),Z7192,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1772,(R u22 Z2750 22),(R (R Z4997 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7430 u24 24) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2044,Z2997,Z5267⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6044,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1310,(R u107 Z2269 107),Z3506⟩,⟨⟨(R u87 Z343 87),(R Z6839 u30 30),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1517,(R u113 Z2554 113),(R (R Z4496 u27 27) u91 91)⟩,⟨⟨Z596,(R Z7239 u30 30),Z596,Z596⟩,Z1849,(R u87 Z2817 87),(R (R (R Z5115 u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z7506 u24 24) u88 88),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,Z2061,(R u109 Z3134 109),(R (R Z5596 u27 27) u91 91)⟩⟩,⟨⟨⟨Z178,Z6336,Z178,Z178⟩,Z1344,(R u109 Z2325 109),Z3635⟩,⟨⟨Z392,Z6936,Z392,Z392⟩,Z1601,Z2626,Z4828⟩,⟨⟨(R u109 Z663 109),(R Z7316 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1889,(R (R Z2865 u24 24) u64 64),(R (R (R Z5136 u27 27) u78 78) u91 91)⟩,⟨⟨Z1004,(R (R Z7638 u24 24) u88 88),Z1004,Z1004⟩,Z2087,(R u128 Z3199 128),(R (R Z5670 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5682 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,(R (R Z7646 u24 24) u88 88),Z1019,Z1019⟩,Z2094,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z184,(R (R Z6450 u24 24) u88 88),Z184,Z184⟩,Z1352,(R u46 (R u45 Z2331 45) 46),Z3680⟩,⟨⟨(R Z402 u88 88),(R Z6962 u30 30),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1614,Z2651,Z4854⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R (R Z7334 u16 16) u24 24) u30 30) u88 88),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,(R u109 Z1936 109),(R u128 Z2877 128),(R Z5152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1102 22),(R (R Z7675 u24 24) u88 88),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R Z2203 u110 110),(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u65 Z239 65),Z6554,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1453,(R Z2483 u110 110),Z3828⟩,⟨⟨Z483,(R (R Z7112 u24 24) u88 88),Z483,Z483⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2712 113),(R (R (R Z4909 u27 27) u78 78) u91 91)⟩,⟨⟨Z812,(R Z7393 u16 16),Z812,Z812⟩,Z1988,(R u124 Z2976 124),(R Z5178 u78 78)⟩⟩,⟨⟨⟨Z87,Z5792,Z87,Z87⟩,⟨(R Z1278 u27 27),Z7764,(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u107 Z2234 107),Z3418⟩,⟨⟨Z328,Z6783,Z328,Z328⟩,Z1503,(R u49 Z2526 49),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R u107 Z547 107),(R Z7218 u30 30),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1781,Z2772,(R Z5066 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7444 u30 30),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2050,(R u107 Z3042 107),(R (R Z5354 u27 27) u91 91)⟩⟩,⟨⟨⟨Z161,Z6218,Z161,Z161⟩,Z1321,(R u124 (R u107 Z2274 107) 124),Z3589⟩,⟨⟨Z354,(R (R Z6889 u24 24) u88 88),Z354,Z354⟩,(R (R Z1566 u78 78) u86 86),(R u49 Z2576 49),(R Z4755 u78 78)⟩,⟨⟨Z608,(R Z7258 u30 30),Z608,Z608⟩,Z1859,(R u87 Z2831 87),(R Z5121 u78 78)⟩,⟨⟨Z972,(R (R Z7568 u24 24) u88 88),Z972,Z972⟩,Z2066,(R u109 Z3145 109),Z5620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5691 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,(R (R Z7650 u24 24) u88 88),Z1030,Z1030⟩,Z2100,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z188,(R (R Z6466 u24 24) u88 88),Z188,Z188⟩,Z1356,(R u46 (R u45 Z2336 45) 46),Z3758⟩,⟨⟨(R u1 Z414 1),(R (R Z6975 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2661,Z4864⟩,⟨⟨Z753,(R (R (R Z7339 u16 16) u24 24) u88 88),Z753,Z753⟩,Z1956,(R Z2889 u88 88),(R Z5159 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1186 87),(R (R Z7682 u24 24) u88 88),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2213 43),(R u128 Z3314 128)⟩,⟨⟨Z262,(R Z6578 u30 30),Z262,Z262⟩,(R u124 Z1457 124),(R u113 Z2507 113),Z3847⟩,⟨⟨Z499,(R (R (R Z7176 u16 16) u24 24) u88 88),Z499,Z499⟩,Z1742,(R u113 Z2719 113),(R Z4915 u78 78)⟩,⟨⟨Z822,(R Z7414 u30 30),Z822,Z822⟩,(R Z1994 u110 110),(R u124 Z2985 124),(R Z5185 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1301 u91 91),(R Z7783 u30 30),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u107 Z2238 107),Z3465⟩,⟨⟨(R u87 Z332 87),(R (R Z6819 u24 24) u88 88),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1507,(R u49 Z2530 49),(R Z4184 u78 78)⟩,⟨⟨Z579,(R (R (R Z7229 u24 24) u30 30) u88 88),Z579,Z579⟩,(R u107 Z1818 107),(R Z2782 u86 86),(R (R (R Z5076 u27 27) u78 78) u91 91)⟩,⟨⟨Z923,(R Z7458 u30 30),Z923,Z923⟩,Z2054,(R u128 (R u124 Z3089 124) 128),Z5385⟩⟩,⟨⟨⟨Z167,(R (R (R Z6248 u16 16) u24 24) u88 88),Z167,Z167⟩,Z1335,(R u124 (R u107 Z2278 107) 124),Z3616⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z6920 u16 16) u24 24) u88 88),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R (R Z1571 u78 78) u86 86),(R u113 Z2603 113),(R Z4761 u78 78)⟩,⟨⟨Z614,(R Z7296 u16 16),Z614,Z614⟩,Z1876,Z2840,(R (R (R Z5128 u27 27) u78 78) u91 91)⟩,⟨⟨Z991,(R (R Z7574 u24 24) u88 88),Z991,Z991⟩,Z2076,Z3153,(R (R Z5653 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5698 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z7655 u24 24) u30 30) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 (R u107 Z2140 107) 109),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z6474 u24 24) u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1424,(R u109 (R u107 Z2409 107) 109),Z3764⟩,⟨⟨(R u65 Z443 65),(R (R Z6980 u24 24) u88 88),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u128 Z1655 128),(R u124 Z2669 124),Z4876⟩,⟨⟨Z773,(R Z7349 u16 16),Z773,Z773⟩,Z1972,(R u113 Z2937 113),(R Z5166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5772,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1190 87),Z7693,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2224 43),Z3352⟩,⟨⟨Z277,Z6696,Z277,Z277⟩,Z1477,(R u113 Z2512 113),Z3866⟩,⟨⟨(R Z506 u78 78),(R Z7186 u16 16),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1768,Z2731,(R (R Z4940 u27 27) u91 91)⟩,⟨⟨(R Z827 u78 78),(R (R Z7427 u24 24) u88 88),(R Z827 u78 78),(R Z827 u78 78)⟩,(R Z2021 u47 47),Z2989,(R (R Z5253 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1306 u91 91),(R Z7791 u30 30),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u43 Z2247 43),Z3498⟩,⟨⟨(R u87 Z336 87),(R (R Z6825 u24 24) u88 88),(R u87 Z336 87),(R u87 Z336 87)⟩,Z1514,(R u113 Z2551 113),Z4450⟩,⟨⟨(R Z591 u16 16),(R (R Z7235 u24 24) u88 88),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u107 Z1830 107),(R Z2786 u86 86),(R Z5083 u78 78)⟩,⟨⟨(R Z932 u86 86),(R (R Z7501 u24 24) u88 88),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2058,(R u128 (R u124 Z3095 124) 128),Z5395⟩⟩,⟨⟨⟨Z175,(R (R Z6304 u24 24) u88 88),Z175,Z175⟩,Z1341,(R u109 Z2322 109),Z3620⟩,⟨⟨Z384,(R Z6928 u16 16),Z384,Z384⟩,Z1582,(R u113 Z2614 113),Z4791⟩,⟨⟨(R u109 Z657 109),(R Z7303 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1886,Z2852,(R (R (R Z5132 u27 27) u78 78) u91 91)⟩,⟨⟨Z998,(R (R Z7633 u24 24) u88 88),Z998,Z998⟩,Z2082,Z3191,(R (R Z5663 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5707 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1082 87),(R (R Z7669 u24 24) u88 88),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2195,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u65 Z231 65),Z6518,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1439 u60 60),Z2435,Z3799⟩,⟨⟨Z459,(R Z7004 u30 30),Z459,Z459⟩,(R u128 Z1667 128),Z2673,Z4885⟩,⟨⟨Z808,(R Z7360 u16 16),Z808,Z808⟩,Z1979,Z2971,(R Z5172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5781,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z7734 u30 30),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u107 Z2229 107),Z3375⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z6752 u24 24) u88 88),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,Z1497,(R u113 Z2521 113),Z3881⟩,⟨⟨(R Z511 u78 78),(R Z7193 u30 30),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1774,(R u22 Z2754 22),(R (R Z5000 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7432 u24 24) u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2046,(R u124 (R u107 Z3028 107) 124),Z5270⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6058,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1311,(R u107 Z2270 107),Z3553⟩,⟨⟨(R u87 Z345 87),Z6843,(R u87 Z345 87),(R u87 Z345 87)⟩,Z1518,(R u113 Z2555 113),(R (R Z4506 u27 27) u91 91)⟩,⟨⟨Z602,Z7246,Z602,Z602⟩,Z1850,(R u87 Z2820 87),(R Z5117 u78 78)⟩,⟨⟨(R Z959 u23 23),(R (R Z7507 u24 24) u88 88),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2062,(R u109 Z3137 109),Z5608⟩⟩,⟨⟨⟨Z179,Z6344,Z179,Z179⟩,Z1347,(R u109 Z2326 109),Z3637⟩,⟨⟨Z394,(R Z6937 u30 30),Z394,Z394⟩,(R u87 Z1606 87),Z2628,(R (R Z4841 u27 27) u91 91)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u109 Z1918 109),(R (R Z2866 u24 24) u64 64),(R (R (R Z5137 u27 27) u78 78) u91 91)⟩,⟨⟨Z1005,(R (R Z7639 u24 24) u88 88),Z1005,Z1005⟩,Z2088,Z3202,(R (R Z5671 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5685 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1024,(R (R Z7647 u24 24) u88 88),Z1024,Z1024⟩,Z2095,(R u128 Z3239 128)⟩,⟨⟨Z185,(R (R Z6456 u24 24) u88 88),Z185,Z185⟩,Z1353,(R u46 (R u45 Z2332 45) 46),Z3684⟩,⟨⟨(R Z403 u88 88),(R (R Z6971 u24 24) u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,(R u87 Z1618 87),(R Z2652 u60 60),Z4860⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (R Z7336 u16 16) u24 24) u88 88),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1939,Z2878,(R Z5155 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1105 22),(R (R Z7678 u24 24) u88 88),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R Z2204 u110 110),(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z244,Z6556,Z244,Z244⟩,(R u124 Z1454 124),(R u49 Z2490 49),Z3829⟩,⟨⟨Z488,(R (R Z7114 u24 24) u88 88),Z488,Z488⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2713 113),(R Z4911 u78 78)⟩,⟨⟨Z813,(R (R Z7399 u24 24) u88 88),Z813,Z813⟩,(R Z1990 u110 110),Z2979,(R Z5181 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5797,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1279,(R Z7776 u30 30),Z1279,Z1279⟩,(R u107 Z2235 107),Z3434⟩,⟨⟨(R u87 Z329 87),(R (R Z6794 u24 24) u88 88),(R u87 Z329 87),(R u87 Z329 87)⟩,Z1504,(R u49 Z2527 49),(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨(R u107 Z551 107),Z7223,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1782,Z2774,(R Z5067 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7449,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2051,(R u128 (R u124 Z3079 124) 128),(R (R Z5355 u27 27) u91 91)⟩⟩,⟨⟨⟨Z164,Z6220,Z164,Z164⟩,Z1322,(R u107 Z2275 107),Z3613⟩,⟨⟨Z357,(R (R Z6905 u24 24) u88 88),Z357,Z357⟩,(R Z1568 u78 78),(R u49 Z2579 49),(R (R (R Z4756 u27 27) u78 78) u91 91)⟩,⟨⟨Z610,(R Z7259 u30 30),Z610,Z610⟩,Z1862,(R u87 Z2832 87),(R Z5122 u78 78)⟩,⟨⟨(R u87 Z981 87),(R (R (R Z7569 u24 24) u30 30) u88 88),(R u87 Z981 87),(R u87 Z981 87)⟩,Z2067,(R u109 Z3147 109),Z5630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5693 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R (R (R Z7652 u24 24) u30 30) u88 88),Z1031,Z1031⟩,Z2101,(R u128 Z3293 128)⟩,⟨⟨Z189,(R (R Z6468 u24 24) u88 88),Z189,Z189⟩,Z1358,(R u46 (R u45 Z2337 45) 46),Z3761⟩,⟨⟨(R u65 Z434 65),(R (R Z6976 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R u124 Z2662 124),Z4868⟩,⟨⟨Z758,(R (R (R Z7340 u16 16) u24 24) u88 88),Z758,Z758⟩,Z1959,(R u49 Z2902 49),(R Z5160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5766,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1187 87),(R (R Z7683 u24 24) u88 88),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2214 43),Z3318⟩,⟨⟨(R u22 Z263 22),(R Z6580 u30 30),(R u22 Z263 22),(R u22 Z263 22)⟩,(R u124 Z1458 124),(R u113 Z2508 113),Z3848⟩,⟨⟨Z500,(R Z7177 u16 16),Z500,Z500⟩,Z1754,(R u113 Z2720 113),(R Z4916 u78 78)⟩,⟨⟨(R Z824 u78 78),(R (R Z7423 u24 24) u88 88),(R Z824 u78 78),(R Z824 u78 78)⟩,(R Z1995 u110 110),(R u124 Z2986 124),(R Z5186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5819,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1302 u91 91),(R Z7784 u30 30),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u107 Z2239 107),Z3489⟩,⟨⟨Z333,(R (R (R Z6820 u24 24) u30 30) u88 88),Z333,Z333⟩,Z1509,(R u49 Z2532 49),(R (R Z4208 u27 27) u91 91)⟩,⟨⟨(R Z586 u16 16),(R (R Z7231 u24 24) u88 88),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u107 Z1819 107),(R Z2783 u86 86),(R Z5077 u78 78)⟩,⟨⟨Z924,(R Z7459 u30 30),Z924,Z924⟩,Z2055,(R u128 (R u124 Z3090 124) 128),Z5386⟩⟩,⟨⟨⟨Z172,(R Z6278 u16 16),Z172,Z172⟩,Z1336,(R u109 Z2319 109),Z3617⟩,⟨⟨Z380,(R Z6921 u16 16),Z380,Z380⟩,Z1572,(R u113 Z2604 113),(R Z4763 u78 78)⟩,⟨⟨Z615,(R Z7297 u16 16),Z615,Z615⟩,Z1877,Z2841,(R (R (R Z5129 u27 27) u78 78) u91 91)⟩,⟨⟨Z992,(R (R Z7576 u24 24) u88 88),Z992,Z992⟩,Z2077,Z3158,(R (R Z5658 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5700 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z7656 u24 24) u30 30) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 (R u107 Z2141 107) 109),(R u128 Z3299 128)⟩,⟨⟨(R u65 Z225 65),(R (R Z6476 u24 24) u88 88),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1425,(R u109 (R u107 Z2419 107) 109),Z3793⟩,⟨⟨(R u65 Z446 65),(R Z6992 u30 30),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u128 Z1658 128),Z2670,Z4878⟩,⟨⟨Z774,(R Z7351 u16 16),Z774,Z774⟩,Z1973,Z2942,(R Z5167 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1191 87),Z7695,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2226 107),Z3357⟩,⟨⟨Z286,(R Z6715 u16 16),Z286,Z286⟩,(R (R (R Z1490 u13 13) u30 30) u61 61),(R u113 Z2515 113),Z3868⟩,⟨⟨(R Z507 u78 78),(R (R Z7190 u24 24) u88 88),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1770,Z2734,Z4989⟩,⟨⟨(R Z829 u78 78),(R (R Z7428 u24 24) u88 88),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2041,Z2990,(R (R Z5256 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6034,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z7828,Z1307,Z1307⟩,(R u43 Z2249 43),Z3500⟩,⟨⟨(R u87 Z340 87),(R (R Z6827 u24 24) u88 88),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1515,(R u113 Z2552 113),(R (R Z4474 u27 27) u91 91)⟩,⟨⟨Z592,(R (R Z7236 u24 24) u88 88),Z592,Z592⟩,Z1833,Z2787,(R Z5084 u78 78)⟩,⟨⟨Z933,(R (R Z7502 u24 24) u88 88),Z933,Z933⟩,Z2059,(R u128 (R u124 Z3096 124) 128),(R (R Z5588 u27 27) u91 91)⟩⟩,⟨⟨⟨Z176,Z6308,Z176,Z176⟩,Z1342,(R u109 Z2323 109),Z3632⟩,⟨⟨Z388,(R Z6930 u16 16),Z388,Z388⟩,Z1588,(R u113 Z2616 113),Z4794⟩,⟨⟨(R u109 Z659 109),(R Z7305 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1887,(R (R Z2862 u24 24) u64 64),(R (R (R Z5133 u27 27) u78 78) u91 91)⟩,⟨⟨Z999,(R (R (R Z7634 u24 24) u30 30) u88 88),Z999,Z999⟩,Z2084,(R u128 Z3195 128),(R (R Z5665 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5753,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1083 87),(R (R Z7671 u24 24) u88 88),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2196,(R u128 Z3304 128)⟩,⟨⟨(R u65 Z232 65),Z6520,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1450,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3800⟩,⟨⟨Z471,(R Z7005 u30 30),Z471,Z471⟩,(R u128 Z1670 128),(R u124 Z2674 124),Z4894⟩,⟨⟨Z809,(R (R Z7366 u16 16) u30 30),Z809,Z809⟩,Z1981,(R Z2972 u60 60),(R Z5173 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5784,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z7736 u30 30),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u107 Z2230 107),Z3393⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z6767 u16 16) u24 24) u88 88),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1498,(R u49 Z2523 49),Z3884⟩,⟨⟨(R u43 Z519 43),Z7200,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1775,Z2763,Z5015⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7434,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2047,(R u124 (R u107 Z3031 107) 124),Z5271⟩⟩,⟨⟨⟨Z139,Z6094,Z139,Z139⟩,Z1315,(R u124 (R u107 Z2271 107) 124),Z3555⟩,⟨⟨(R u87 Z346 87),(R Z6849 u30 30),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1549,(R u113 Z2556 113),(R (R Z4508 u27 27) u91 91)⟩,⟨⟨Z603,(R Z7248 u30 30),Z603,Z603⟩,Z1852,(R u87 Z2822 87),(R Z5118 u78 78)⟩,⟨⟨(R Z960 u27 27),(R (R Z7508 u24 24) u88 88),(R Z960 u27 27),(R Z960 u27 27)⟩,Z2063,(R u109 Z3139 109),Z5610⟩⟩,⟨⟨⟨Z180,(R (R Z6356 u24 24) u88 88),Z180,Z180⟩,Z1348,(R u109 Z2327 109),Z3639⟩,⟨⟨Z397,(R (R Z6947 u24 24) u88 88),Z397,Z397⟩,Z1608,Z2647,(R (R Z4843 u27 27) u91 91)⟩,⟨⟨(R Z665 u78 78),(R Z7328 u16 16),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u109 Z1924 109),Z2867,(R Z5143 u78 78)⟩,⟨⟨Z1009,(R (R Z7640 u24 24) u88 88),Z1009,Z1009⟩,Z2090,(R Z3209 u110 110),(R (R Z5675 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18574 ok18574)
