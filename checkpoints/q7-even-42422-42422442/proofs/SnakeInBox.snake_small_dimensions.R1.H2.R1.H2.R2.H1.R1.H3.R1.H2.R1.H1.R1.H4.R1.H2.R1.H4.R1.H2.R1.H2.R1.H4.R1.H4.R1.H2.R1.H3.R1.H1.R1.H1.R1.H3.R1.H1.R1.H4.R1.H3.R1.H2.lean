import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s33308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 7010555475006696325162) (lf 57349)) (node (lf 11342749833) (lf 1135019264605519900) (lf 11342749833) (lf 11342749833)) (node (lf 12249124504285601153092) (lf 138550679928886) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824881924623630434348) (lf 9002758780282980319240) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1646729) (lf 13087522846) (lf 134153036005436) (lf 1646729)) (node (lf 7449485355) (lf 7379562407478526738462) (lf 7449485355) (lf 7449485355)) (node (lf 974937) (lf 136355548954736) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 130851279847436) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 16644333688) (lf 12013756563) (lf 12013756563)) (node (lf 12282388631) (lf 7527136365566029725736) (lf 12282388631) (lf 12282388631)) (node (lf 6510321741) (lf 9298239990318203011150) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 747687708834709540) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15100813471) (lf 1008898681950502940) (lf 15100813471) (lf 15100813471)) (node (lf 12953575601) (lf 864791188308672564) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 14161330214) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 6494019616045590200356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3391859) (lf 8781505956480817807402) (lf 1335443)) (node (lf 26941055131685) (lf 1135039055815114780) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920488879339946054) (lf 8265069186607118663734) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298240007368016167116) (lf 81373255860236) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 1144006675268616232) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9150512888952648220702) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 9150503900445091135552) (lf 1728711) (lf 1728711)) (node (lf 139104933028053) (lf 7010609502809062080526) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3691241495) (lf 1144021520621748288) (lf 3691241495) (lf 3691241495)) (node (lf 136352328237224) (lf 9150503887250951602216) (lf 136352328237224) (lf 136352328237224)) (node (lf 794719) (lf 9372081032898448162936) (lf 794719) (lf 794719)) (node (lf 1139548160517701820) (lf 1071947981517602854) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351717) (lf 109955995041820) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 16643981364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 950367285460631602) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 6936777502612443775012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 9002857881465015205936) (lf 13221568645)) (node (lf 33538124849165) (lf 9371702681051725103134) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079631) (lf 113262583201856) (lf 16175079631) (lf 16175079631)) (node (lf 140203773485263) (lf 7010501415318493364236) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43432789794827) (lf 123151745187875) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953460905) (lf 94569274638376) (lf 12953460905) (lf 12953460905)) (node (lf 14564368585) (lf 9371954901322555981888) (lf 14564368585) (lf 14564368585)) (node (lf 16712130743) (lf 6272631656766815633428) (lf 16712130743) (lf 16712130743))) (node (node (lf 1777801) (lf 1117015865977405536) (lf 1777801) (lf 1777801)) (node (lf 16912982188) (lf 9298239969427482083368) (lf 16912982188) (lf 16912982188)) (node (lf 876647) (lf 1004399483456716814) (lf 876647) (lf 876647)) (node (lf 9408965512754617893054) (lf 1071953479075741744) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3691323431) (lf 1144014369366392860) (lf 3691323431) (lf 3691323431)) (node (lf 13893181639) (lf 1117002666804314164) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 15571083368) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457353) (lf 8781695104366632828964) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 107215269134364) (lf 9002866889763781591090) (lf 11208417415)) (node (lf 130304007577765) (lf 7600878300367170224158) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728707) (lf 138552156323916) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171696) (lf 8560081960708442816524) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1450127) (lf 1080963973643788342) (lf 1450127) (lf 1450127)) (node (lf 64324987412501) (lf 7822239234749645635624) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608356753915930) (lf 9150512914241415659596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130805) (lf 9002803822876323872788) (lf 16712130805) (lf 16712130805))) (node (node (lf 1302559) (lf 900806791724777500) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 105564659515436) (lf 140200551833759) (lf 140200551833759)) (node (lf 8929278100447367282850) (lf 1004396186398179364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 12751994942) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128485) (lf 1080969471201902620) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012103) (lf 1117015860944044084) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 765699906710355976) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 96768163708966) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 96768432144426) (lf 1106053)) (node (lf 15637815465) (lf 1117005965339246620) (lf 15637815465) (lf 15637815465)) (node (lf 12249124504285601103884) (lf 7600923349557583544374) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127639757) (lf 8560081958509419560968) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885787659) (lf 1134996726899245086) (lf 130854635290686) (lf 2885787659)) (node (lf 4228259855) (lf 8265006123018195828766) (lf 4228259855) (lf 4228259855)) (node (lf 679959) (lf 139654620758136) (lf 679959) (lf 679959)) (node (lf 9224480056519836713138) (lf 765699907113009166) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801122323) (lf 17046986878) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577388711) (lf 8855301938875533361192) (lf 16577388711) (lf 16577388711)) (node (lf 8389369941) (lf 8855446078252865290324) (lf 8389369941) (lf 8389369941)) (node (lf 114852565098911132447113276) (lf 846766900637040676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1581217) (lf 1144006672784883740) (lf 1581217) (lf 1581217)) (node (lf 12953559201) (lf 1008906378532012084) (lf 12953559201) (lf 12953559201)) (node (lf 15369543845) (lf 1071979318270083114) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 8560054952304818077732) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3424633) (lf 9003074050948594499626) (lf 872488965)) (node (lf 33538124898341) (lf 1144052852273938460) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 9298113876334496874550) (lf 16040714443) (lf 16040714443)) (node (lf 9298226494919463764140) (lf 792721504743063564) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797112474035109892) (lf 13087637548) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362477609) (lf 9150539910550412492830) (lf 4362477609) (lf 4362477609)) (node (lf 1826967) (lf 8265069192104676802624) (lf 1826967) (lf 1826967)) (node (lf 1135043461982863588) (lf 103363622961166) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1499287) (lf 1080976073842098252) (lf 1499287) (lf 1499287)) (node (lf 68723839311925) (lf 9150512894450206359592) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 1044957718224109576) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 846770199171924010) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 131948911951900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 918839882200645684) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 14966734898) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 9002812838871671652388) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 9002866888664269963312) (lf 11074183301)) (node (lf 97318390292645) (lf 864777994169122846) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679561) (lf 136352327729216) (lf 1679561) (lf 1679561)) (node (lf 1080995317913796814) (lf 6936723446222775697420) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671480967) (lf 131952334995508) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 900812289283096616) (lf 1466419) (lf 1466419)) (node (lf 1843417) (lf 9298276011418640646208) (lf 1843417) (lf 1843417)) (node (lf 17114783927) (lf 7010501419716539875348) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 1144037461594194016) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 9372080988917983051816) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 1004392886789505044) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1044932980823097394) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981128999074) (lf 13825064988) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893165191) (lf 1080976068271767604) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 15973736558) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359055) (lf 129753378816036) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188972292462395396) (lf 116559171977244) (lf 130853829984306) (lf 1188972292462395396)) (node (lf 103915460010125) (lf 9150404802561591132190) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 136353267253326) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 6936777489418304241676) (lf 16175194349) (lf 16175194349))) (node (node (lf 1319053) (lf 1144021519950659638) (lf 1319053) (lf 1319053)) (node (lf 64324987297813) (lf 9371765736944066543656) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 9150666036628746534988) (lf 2056413) (lf 2056413)) (node (lf 16712016089) (lf 9002812830075578630164) (lf 16712016089) (lf 16712016089))) (node (node (lf 10551960982613777367054) (lf 1080950779503951900) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139650863194270) (lf 116559775957036) (lf 139650863194270) (lf 139650863194270)) (node (lf 7047258149) (lf 1004406082002976804) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 15839002732) (lf 3391773) (lf 3391773))) (node (node (lf 11342766245) (lf 918844280247222300) (lf 11342766245) (lf 11342766245)) (node (lf 128106595131529) (lf 1135039055815114804) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 10738532360) (lf 16040943787) (lf 16040943787)) (node (lf 3539287) (lf 9002857875967457067046) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 9002812842170206535722) (lf 1597573)) (node (lf 10994736873683535806474) (lf 1080980466318344220) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906611405) (lf 9298023804341949300790) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823917) (lf 103363220307976) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476770955) (lf 92369915904040) (lf 8781713136357328388164) (lf 11476770955)) (node (lf 2886000655) (lf 9371810767442782191646) (lf 2886000655) (lf 2886000655)) (node (lf 581655) (lf 7822320312737077985344) (lf 581655) (lf 581655)) (node (lf 68727597867061) (lf 10738581518) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645083369476) (lf 954870336271843392) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953510057) (lf 7527172394363048755240) (lf 12953510057) (lf 12953510057)) (node (lf 8389369885) (lf 9298239993616737894484) (lf 8389369885) (lf 8389369885)) (node (lf 139105067180221) (lf 1062939682751217700) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 303139) (lf 918828887084204060) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1144014369366392884) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 950363986791481392) (lf 7047274535) (lf 7047274535)) (node (lf 3522863) (lf 6567833613938326896676) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 7010564485504485965872) (lf 1409392645)) (node (lf 59927477723179) (lf 7084306415907579953182) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 9298167919530025418806) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856897103) (lf 1044923083876270092) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9887797121271134789636) (lf 100059182432291) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 62126769446957) (lf 9150593953745941037086) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002143725928598) (lf 8265096213702441074752) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135043461982748884) (lf 747685509006147604) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237141) (lf 1008922871206674467) (lf 1237141) (lf 1237141)) (node (lf 33538661785629) (lf 9150539916047970631720) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 1004399483322499084) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 1062942981286101034) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692598437) (lf 12214255644) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377182341) (lf 1080969471201902644) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807751488355205487820840) (lf 14161510460) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178821) (lf 9002857874867945439268) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 107212987154460) (lf 127555160834096) (lf 1105927)) (node (lf 103915460059301) (lf 1008893184392462366) (lf 103915460059301) (lf 103915460059301)) (node (lf 1843401) (lf 123158724870216) (lf 1843401) (lf 1843401)) (node (lf 1974385) (lf 6936741460621285212172) (lf 1974385) (lf 1974385))) (node (node (lf 9597722761) (lf 139648916504628) (lf 9597722761) (lf 9597722761)) (node (lf 133053122240674) (lf 1080956277062271016) (lf 133053122240674) (lf 133053122240674)) (node (lf 761939) (lf 8855392028460266979400) (lf 761939) (lf 761939)) (node (lf 66528440393833) (lf 90169885884436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537051025421) (lf 1144046259834699888) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823350956063) (lf 918828887084269612) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990887) (lf 14161182740) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 882808891795603516) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 16643981340) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 1080977167783411764) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 6124949611188743929864) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490127) (lf 6936741474914936373286) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188989886728839172) (lf 131952334995484) (lf 104466221613116) (lf 1188989886728839172)) (node (lf 8707709976289488486564) (lf 109961766567966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134704738771093) (lf 131955623329876) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194289) (lf 8707709956493916209164) (lf 16175194289) (lf 16175194289))) (node (node (lf 1450121) (lf 13691805772) (lf 1450121) (lf 1450121)) (node (lf 34638307680295) (lf 113260972589096) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056403) (lf 8265096221399022469198) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 103364025614356) (lf 8523833459) (lf 8523833459))) (node (node (lf 105014031999119) (lf 92362466721820) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702576) (lf 138550008840236) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 1098994318561935396) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 6494001601647080685604) (lf 3522845) (lf 3522845))) (node (node (lf 97318121824393) (lf 1117002666804314140) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 1144052852273938484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 8560027915313891016712) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 107763280150566) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 8707709972986590625834) (lf 1597575)) (node (lf 1053936882281627786) (lf 1117015860944044060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629901) (lf 8265060179407863906358) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 127552476479496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 900812289282998307) (lf 134155988795496) (lf 13624270987)) (node (lf 7449436175) (lf 9150503881753393463326) (lf 7449436175) (lf 7449436175)) (node (lf 1827033) (lf 7600977398250670227520) (lf 1827033) (lf 1827033)) (node (lf 139104933028083) (lf 7010510423617259749390) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558232961156) (lf 1116999922857476160) (lf 116558232961156) (lf 116558232961156)) (node (lf 2039991) (lf 9371846801737359360040) (lf 2039991) (lf 2039991)) (node (lf 14832804045) (lf 9298240000213807661152) (lf 14832804045) (lf 14832804045)) (node (lf 139104127525053) (lf 792724804620124198) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1351843) (lf 1144008871808172060) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 13825065012) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1071979318672736304) (lf 15638257831) (lf 15638257831)) (node (lf 3522869) (lf 8560081973902582349860) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 7010609521500759752752) (lf 4630683653)) (node (lf 59926672416805) (lf 8264898036627138740254) (lf 59926672416805) (lf 59926672416805)) (node (lf 16174932173) (lf 9298276005921082507318) (lf 16174932173) (lf 16174932173)) (node (lf 8523735119) (lf 6272631652368769122316) (lf 8523735119) (lf 8523735119))) (node (node (lf 13758472325) (lf 548916) (lf 13758472325) (lf 13758472325)) (node (lf 11879686313) (lf 9298239963929923944478) (lf 11879686313) (lf 11879686313)) (node (lf 6510288969) (lf 9371900858127027437632) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 855771900063236116) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220745) (lf 1117009268907638868) (lf 1220745) (lf 1220745)) (node (lf 139101174472877) (lf 9150593959243499175976) (lf 139101174472877) (lf 139101174472877)) (node (lf 193520556818520) (lf 1098994316951322636) (lf 193520556818520) (lf 193520556818520)) (node (lf 1148555360443678942) (lf 855780696961564720) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412490009117514285188) (lf 927841584031383580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 918844280247222324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803303) (lf 14966833214) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342661) (lf 8781505953182282924068) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 107214597963804) (lf 134152230699056) (lf 9597689991)) (node (lf 130304812884139) (lf 1144001175226843166) (lf 130304812884139) (lf 130304812884139)) (node (lf 696403) (lf 139651399532616) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 93467883945996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11879440521) (lf 878307492667850806) (lf 11879440521) (lf 11879440521)) (node (lf 33538661834773) (lf 7084369471799921393704) (lf 33538661834773) (lf 33538661834773)) (node (lf 1007699) (lf 9150666034429723279432) (lf 1007699) (lf 1007699)) (node (lf 1693419988264583256) (lf 6567806583544469602324) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10478164998020038606868) (lf 86864908501020) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 1116987273641361452) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 104464342736958) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 12617777212) (lf 3195149) (lf 3195149))) (node (node (lf 26940786663433) (lf 918839882200645660) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098123534344) (lf 1080980466318344244) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742763) (lf 6124985639985762959368) (lf 7315742763) (lf 7315742763)) (node (lf 3424597) (lf 7010555472807673069606) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122437) (lf 138551552344092) (lf 127555966140476) (lf 1122437)) (node (lf 8707709976289488437388) (lf 131951999451166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 131956428636256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 107761535320076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3422724115) (lf 15033720928) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 136350717116456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056347) (lf 9371900865823608832078) (lf 2056347) (lf 2056347)) (node (lf 16980599019) (lf 127553281785876) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843072142) (lf 900812289282998300) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926223028272) (lf 9150539918246993887276) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443580645) (lf 1004396186532397094) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 8560036937906308562980) (lf 3473695) (lf 3473695))) (node (node (lf 128104447402121) (lf 954875276826345500) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 116560447045686) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722466349) (lf 6567788562548890320904) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490145) (lf 129753513033766) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 8560081977201117233194) (lf 90117)) (node (lf 15637749925) (lf 1144026463994478620) (lf 15637749925) (lf 15637749925)) (node (lf 12249052438445024641036) (lf 139650191573046) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016824868412175078228012) (lf 91268592222216) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13490266249) (lf 878307491057238046) (lf 9003056047545201262654) (lf 13490266249)) (node (lf 4228259879) (lf 7527136360068471586846) (lf 4228259879) (lf 4228259879)) (node (lf 729111) (lf 138554572243056) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 134149814779916) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 16644595832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819292327) (lf 7600923341861002149928) (lf 12819292327) (lf 12819292327)) (node (lf 8389402717) (lf 9298276019115222040654) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 765702107344224292) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12953329823) (lf 1080956277062172700) (lf 12953329823) (lf 12953329823)) (node (lf 12953575585) (lf 918834384642424884) (lf 12953575585) (lf 12953575585)) (node (lf 15906676901) (lf 14966636582) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 6567806592340562624548) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3252619) (lf 104465013653546) (lf 1597587)) (node (lf 33538393350187) (lf 1144046255204073500) (lf 33538393350187) (lf 33538393350187)) (node (lf 12322848423038629232654) (lf 9150512902146787754038) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167084) (lf 738678309214519308) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42333143932939) (lf 94568939159596) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288703017) (lf 9298086841542593069086) (lf 3288703017) (lf 3288703017)) (node (lf 2023635) (lf 9298077853035035983936) (lf 2023635) (lf 2023635)) (node (lf 136905641205973) (lf 7231970431693979353102) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237139) (lf 1008916280780783688) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 9298077839840896450600) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1004392885984198664) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 11141382182) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29140078370853) (lf 112155286732828) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 16912449588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1062965522482430002) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 7010564478907416199204) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 103365904662576) (lf 10000375941)) (node (lf 59927477723173) (lf 94568603549726) (lf 59927477723173) (lf 59927477723173)) (node (lf 1843407) (lf 116561118134336) (lf 1843407) (lf 1843407)) (node (lf 140203773452495) (lf 8560027917512914272268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789794823) (lf 123156241842228) (lf 43432789794823) (lf 43432789794823)) (node (lf 16174686377) (lf 9150359772062875484200) (lf 16174686377) (lf 16174686377)) (node (lf 16711885013) (lf 9150666030031676768320) (lf 16711885013) (lf 16711885013)) (node (lf 17114783987) (lf 6493992585651732906004) (lf 17114783987) (lf 17114783987))) (node (node (lf 972865490509791368) (lf 1135030259721961507) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 138551351550124) (lf 9372026945722454507560) (lf 138551351550124) (lf 138551351550124)) (node (lf 106994141370981130044981282) (lf 1071979316391034894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 11812470832) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 12885426204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 1135017065582231604) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 1099008065611399276) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391821) (lf 9003056033251550101540) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 109964249595932) (lf 104465550524466) (lf 13356032135)) (node (lf 103915728511117) (lf 7822239229252087496734) (lf 103915728511117) (lf 103915728511117)) (node (lf 1990867) (lf 139651667968076) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138928) (lf 8707655913298387664908) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11879424137) (lf 1080971125167358006) (lf 11879424137) (lf 11879424137)) (node (lf 33538661720085) (lf 8264961092519480180776) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827037) (lf 9150539935839179931724) (lf 1827037) (lf 1827037)) (node (lf 16712130793) (lf 96766955749396) (lf 16712130793) (lf 16712130793))) (node (node (lf 10551960965571011592206) (lf 918821190502694940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565935550622) (lf 109962706092076) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315726437) (lf 1004399484933111844) (lf 7315726437) (lf 7315726437)) (node (lf 3227925) (lf 13154648132) (lf 3227925) (lf 3227925))) (node (node (lf 57727112224777) (lf 1116998268757737500) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1135030259721961524) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 792721504474628104) (lf 15906726059) (lf 15906726059)) (node (lf 3408215) (lf 8560090982201348735014) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 6936777505910978658346) (lf 1138821)) (node (lf 128104984289417) (lf 1135020364117164060) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871693) (lf 7822284278442500816950) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 96766150443016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2885804043) (lf 1135014319085289502) (lf 134153170223166) (lf 2885804043)) (node (lf 7449600049) (lf 8855301933377975222302) (lf 7449600049) (lf 7449600049)) (node (lf 778311) (lf 139654889193596) (lf 778311) (lf 778311)) (node (lf 2007157) (lf 792721504877281294) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 17047249022) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642841255) (lf 9150449844055423057960) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820701) (lf 9298167936022699835476) (lf 6241820701) (lf 6241820701)) (node (lf 14020088509751603462204) (lf 855774099891798052) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1843361) (lf 94561490010140) (lf 1843361) (lf 1843361)) (node (lf 106115557105825) (lf 1080963973643681844) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074085041038983332) (lf 14161362986) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 8707628904894762926116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 129753781469226) (lf 1409359877)) (node (lf 24741897609229) (lf 756691602306826270) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 9371900852629469298742) (lf 16040714439) (lf 16040714439)) (node (lf 9298240007367613317292) (lf 846764700271607820) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887797121270128132100) (lf 918841537910636588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703081) (lf 9298113863140357341214) (lf 7583703081) (lf 7583703081)) (node (lf 2023623) (lf 8855365002464456196160) (lf 2023623) (lf 2023623)) (node (lf 1135043461982863572) (lf 129751902421006) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10671546515) (lf 1135019269370642508) (lf 10671546515) (lf 10671546515)) (node (lf 35738221912093) (lf 9371873823335123632168) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 14966390792) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 855777398426681386) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414891845003001860) (lf 136347495333916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 927847081589604404) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642281) (lf 1004407183125233724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 97867541135396) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 104465416306736) (lf 13221666949)) (node (lf 103915728511147) (lf 918821190502875166) (lf 103915728511147) (lf 103915728511147)) (node (lf 1843405) (lf 138551351017536) (lf 1843405) (lf 1843405)) (node (lf 1144046262788374734) (lf 8560036924712169029644) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13892706439) (lf 136350381572148) (lf 13892706439) (lf 13892706439)) (node (lf 11289650596080848748562) (lf 918826688061014056) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 16711885001) (lf 8855355999663247949896) (lf 16711885001) (lf 16711885001)) (node (lf 16577781943) (lf 8560027921910960783380) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 1144037463741677664) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956087) (lf 819749693805723692) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876163) (lf 950362885400789012) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 1098976176351641650) (lf 3514795) (lf 3514795))) (node (node (lf 1035920284480454790) (lf 14227767324) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503777927) (lf 1117004865827602484) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052579048063176) (lf 16376291444) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408207) (lf 130852890460196) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740205152082650513412) (lf 116561319460892) (lf 134152364916786) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 9297978755151535980574) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632900) (lf 138552290541646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 8707664920497642422284) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1450125) (lf 12886237248) (lf 1450125) (lf 1450125)) (node (lf 11363716799950764785684) (lf 105564391079976) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810587) (lf 9298239989218691383372) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 97866467393556) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86441664369572064459407374) (lf 1116979577059786780) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139650796011678) (lf 123156845821996) (lf 139650796011678) (lf 139650796011678)) (node (lf 7852630117) (lf 1004407181514620964) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 15973220462) (lf 3440925) (lf 3440925))) (node (node (lf 92919941079177) (lf 927851479636181020) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638143177) (lf 1144046255204073524) (lf 15638143177) (lf 15638143177)) (node (lf 16846250155) (lf 6125057697579801018376) (lf 16846250155) (lf 16846250155)) (node (lf 3359067) (lf 103365233573926) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 97867943788586) (lf 1138823)) (node (lf 129204227498123) (lf 1117009263874179100) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906480269) (lf 9371810780636921724982) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091597) (lf 8560145008904202862600) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13624254603) (lf 11275624488) (lf 129755526299716) (lf 13624254603)) (node (lf 7449436199) (lf 7822320294045380313118) (lf 7449436199) (lf 7449436199)) (node (lf 974871) (lf 8855337980866691924032) (lf 974871) (lf 974871)) (node (lf 66528306044981) (lf 6493992582353198022670) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 83418980840616371454885892) (lf 1008911880586788928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1581239) (lf 7822320299542938452008) (lf 1581239) (lf 1581239)) (node (lf 15101305045) (lf 9372026969911710318676) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527069) (lf 1098968479770247204) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 319523) (lf 1008900880973791260) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 12885426228) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1004407182319927344) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 6936768495413189017636) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 8707664940288851722288) (lf 2483134469)) (node (lf 59926403964941) (lf 7527028273677414498334) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 9371954895824997842998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 1062937482385784844) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11610988683) (lf 100060054863924) (lf 11610988683) (lf 11610988683)) (node (lf 62126769446953) (lf 9298167906335885885470) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288981) (lf 8855392024062220468288) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 765699907515662356) (lf 2023543) (lf 2023543))) (node (node (lf 1319063) (lf 1008922871206674499) (lf 1319063) (lf 1319063)) (node (lf 68723570810925) (lf 9298113868637915480104) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401457348696) (lf 950357387305697292) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204578889919) (lf 1098971778305130538) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 125905692565637) (lf 864791188308672540) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 1116998268757737524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807456308923179341512744) (lf 14966816828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195205) (lf 103365099356196) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 92369915805724) (lf 9003074054247129382960) (lf 1006706695)) (node (lf 95119232770189) (lf 1080950779504132126) (lf 95119232770189) (lf 95119232770189)) (node (lf 1974473) (lf 131954818023496) (lf 1974473) (lf 1974473)) (node (lf 62129856946281) (lf 7010528436916257636364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805698701) (lf 12215148598) (lf 10805698701) (lf 10805698701)) (node (lf 1089971177395601554) (lf 1116985074618105896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761931) (lf 9371900862525073948744) (lf 761931) (lf 761931)) (node (lf 66528306077785) (lf 8560036929110215540756) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537050976269) (lf 1135043458626453624) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228309023) (lf 954857684640104492) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 14966489108) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 1044938478381236284) (lf 3293449) (lf 3293449))) (node (node (lf 26940786663461) (lf 16912449564) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098123534404) (lf 1117005965339246644) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9150666052579047833768) (lf 8559919828922833928200) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539279) (lf 8560054953404329705510) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122439) (lf 131954482479132) (lf 107764756545596) (lf 1122439)) (node (lf 8707655931444491223180) (lf 112160789856286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704470204565) (lf 136353669906516) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177961) (lf 9002857861673805905932) (lf 16175177961) (lf 16175177961))) (node (node (lf 1450145) (lf 13826023502) (lf 1450145) (lf 1450145)) (node (lf 34638307680279) (lf 116559507521576) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728667) (lf 8855392031758801862734) (lf 1728667) (lf 1728667)) (node (lf 8523833451) (lf 8560145015501272629268) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191075032088930599054) (lf 819747494782369820) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047702576) (lf 139649520484396) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564517) (lf 1099000915631702052) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 6567788577942053109796) (lf 3359007) (lf 3359007))) (node (node (lf 128104984289447) (lf 1135017065582231580) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302231115) (lf 105565330604086) (lf 5302231115) (lf 5302231115)) (node (lf 62129722662989) (lf 8781388844198808289288) (lf 62129722662989) (lf 62129722662989)) (node (lf 3408225) (lf 8781695105466144456742) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 8781496949281563050026) (lf 1204363)) (node (lf 1053936882281627786) (lf 1135030259721961500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854107422429315212) (lf 8855355989767643299894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 129751499767816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476885643) (lf 900812289283219496) (lf 130857722298476) (lf 11476885643)) (node (lf 7449403407) (lf 9298077834343338311710) (lf 7449403407) (lf 7449403407)) (node (lf 1777863) (lf 7822338327135587500096) (lf 1777863) (lf 1777863)) (node (lf 136905641320661) (lf 6936741461720796839950) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237015) (lf 1135014321366990912) (lf 1237015) (lf 1237015)) (node (lf 1581225) (lf 7822338313941447966760) (lf 1581225) (lf 1581225)) (node (lf 16980353237) (lf 9372063005305799114848) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 801732003874881574) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368227) (lf 100059182432284) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 14227767348) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 14161412144) (lf 16577847527) (lf 16577847527)) (node (lf 3359031) (lf 8707655926492527198244) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 8560136023695180660784) (lf 4630814725)) (node (lf 33538393350157) (lf 8855193846986918133790) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695949) (lf 9372080996614564446262) (lf 1695949) (lf 1695949)) (node (lf 140203907735787) (lf 6493992581253686394892) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758734477) (lf 1597492) (lf 13758734477) (lf 13758734477)) (node (lf 12953460909) (lf 9298275992726942973982) (lf 12953460909) (lf 12953460909)) (node (lf 8120967257) (lf 8855446067257749012544) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 1098966279941685268) (lf 16712130803) (lf 16712130803))) (node (node (lf 1777813) (lf 1135023667417153620) (lf 1777813) (lf 1777813)) (node (lf 12886450348) (lf 9298167911833444024360) (lf 12886450348) (lf 12886450348)) (node (lf 1013431976714764448) (lf 14161117196) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443547838) (lf 882802294725836848) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1026913085091496068) (lf 954863182198259740) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172895966150788) (lf 927851479636181044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915945) (lf 1098994320709419076) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375433) (lf 9002866882067200196644) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208302727) (lf 1335324) (lf 9002857882564526833714) (lf 11208302727)) (node (lf 130303739125901) (lf 100066161770526) (lf 130303739125901) (lf 130303739125901)) (node (lf 942163) (lf 116561923440716) (lf 942163) (lf 942163)) (node (lf 1657386792662171752) (lf 6567833600744187363340) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1171593) (lf 918841538581725238) (lf 1171593) (lf 1171593)) (node (lf 64325524299827) (lf 7379517376979811090472) (lf 64325524299827) (lf 64325524299827)) (node (lf 1007691) (lf 9298239987019668127816) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 8707628896098669903892) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164998020038606860) (lf 819741997224149020) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115691372703) (lf 1135001672419278892) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925283) (lf 122608298491966) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 1062953976402378814) (lf 3244301) (lf 3244301))) (node (node (lf 57727649128487) (lf 927847081589604380) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098123517960) (lf 1135023662652096564) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449960523) (lf 81372987424776) (lf 7449960523) (lf 7449960523)) (node (lf 3473749) (lf 8560081975002093977638) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11342520453) (lf 139651063988252) (lf 9003074060844199149628) (lf 11342520453)) (node (lf 3288686631) (lf 136350046027806) (lf 3288686631) (lf 3288686631)) (node (lf 9002984002601856041108) (lf 136354475212896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 8707908114877520871436) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 138549740404776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956932425629850) (lf 9298167932724164952142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816755) (lf 129752305074196) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140077751713934) (lf 918826688060915740) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223011888) (lf 9150666019036560490540) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638241477) (lf 1004399485067329574) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 8781397866791225835556) (lf 3490079) (lf 3490079))) (node (node (lf 11879653541) (lf 1008918473160097820) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 123157516910646) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 7010510420318724866056) (lf 68726792233005) (lf 68726792233005)) (node (lf 3514795) (lf 134151559610406) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 8707655929791062081578) (lf 90119)) (node (lf 128104447385737) (lf 1008919572671741980) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124496039062568972) (lf 7379562420672666271798) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016824881924623227781164) (lf 93467615510536) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1138699) (lf 954852741804097566) (lf 127556100358206) (lf 1138699)) (node (lf 3288653839) (lf 7600923336363444011038) (lf 3288653839) (lf 3288653839)) (node (lf 680007) (lf 139654083887216) (lf 680007) (lf 680007)) (node (lf 16577880243) (lf 81373390077966) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 16577454263) (lf 7822284270745919422504) (lf 16577454263) (lf 16577454263)) (node (lf 6510321693) (lf 9372062995410194464846) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675216444) (lf 792723705108496420) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15100813471) (lf 1116985074618007580) (lf 15100813471) (lf 15100813471)) (node (lf 106115691323553) (lf 927841584031383604) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547845) (lf 1004399485335765034) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 6936741473815424745508) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 107763548586026) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1135043453861691420) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879339945998) (lf 9298086854736732602422) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855504637150434525356) (lf 747685508469276684) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217805837) (lf 819749701120606252) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 8265096195010743402526) (lf 4362477613) (lf 4362477613)) (node (lf 1728663) (lf 9371864829330008408128) (lf 1728663) (lf 1728663)) (node (lf 139104664461525) (lf 8560136005003482988558) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302679) (lf 1144024269602144328) (lf 1302679) (lf 1302679)) (node (lf 35738221977645) (lf 8265069178910537269288) (lf 35738221977645) (lf 35738221977645)) (node (lf 1040479) (lf 1004393985495842824) (lf 1040479) (lf 1040479)) (node (lf 1139544861982818492) (lf 792727003643379754) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88253503491431971867082756) (lf 113254932578332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 17046683700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 1099000916571226162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 8560090981101837107236) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 8707718983484380266544) (lf 11074117765)) (node (lf 59926403915789) (lf 819741997224329246) (lf 59926403915789) (lf 59926403915789)) (node (lf 1974479) (lf 123158187999296) (lf 1974479) (lf 1974479)) (node (lf 9372026984762366017742) (lf 8707601870102859120652) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5301854223) (lf 123151745310772) (lf 5301854223) (lf 5301854223)) (node (lf 16174817457) (lf 11274715176) (lf 16174817457) (lf 16174817457)) (node (lf 1777877) (lf 9298239982621621616704) (lf 1777877) (lf 1777877)) (node (lf 16577880247) (lf 6567779561946705330196) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 1135030259721961539) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9298275998224501112872) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 116009215361044) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 846774597218435122) (lf 3227907) (lf 3227907))) (node (node (lf 127005875314855) (lf 13422362652) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512007) (lf 1144024264971190324) (lf 13490512007) (lf 13490512007)) (node (lf 128108474212521) (lf 15839420524) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457357) (lf 127554355527716) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7305658333200028598407) (lf 112163272884252) (lf 107764085456946) (lf 7305658333200028598407)) (node (lf 130304812916909) (lf 8264961087021922041886) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728659) (lf 116562057658446) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921200) (lf 9002803818478277361676) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1155209) (lf 1135014320695902262) (lf 1155209) (lf 1155209)) (node (lf 64325524299813) (lf 9150404808059149271080) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810643) (lf 9298167931624653324364) (lf 1810643) (lf 1810643)) (node (lf 16712114409) (lf 6936777493816350752788) (lf 16712114409) (lf 16712114409))) (node (node (lf 10551960982613777399830) (lf 954849988058529820) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139650863194294) (lf 112161729380396) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852597349) (lf 950357388916310052) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 1071984265401319528) (lf 3277077) (lf 3277077))) (node (node (lf 57727649128457) (lf 1135012667535654940) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012101) (lf 1144037459110920244) (lf 15638012101) (lf 15638012101)) (node (lf 16846282987) (lf 846764700003172360) (lf 16846282987) (lf 16846282987)) (node (lf 3473751) (lf 97867675353126) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 8560090984400371990570) (lf 1204357)) (node (lf 15637749897) (lf 1144027563506122780) (lf 15637749897) (lf 15637749897)) (node (lf 15906480325) (lf 8265006136212335362102) (lf 15906480325) (lf 15906480325)) (node (lf 130307900154029) (lf 8560090965708674318344) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 1144003926154002462) (lf 8707908145663846449220) (lf 9597722763)) (node (lf 7449485327) (lf 9150449838557864919070) (lf 7449485327) (lf 7449485327)) (node (lf 778263) (lf 7527172407557188288576) (lf 778263) (lf 778263)) (node (lf 66528306159669) (lf 846764700405825550) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 46732801187861) (lf 900827140743299136) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 9298023796645367906344) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369933) (lf 9371954912317672259668) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245805) (lf 882795697656070180) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15101075617) (lf 11543085084) (lf 15101075617) (lf 15101075617)) (node (lf 12953460897) (lf 1116992771199516724) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 14966669354) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 9002776810074652622884) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 130853293113386) (lf 2483101701)) (node (lf 59926403964965) (lf 6715371534432717832222) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714383) (lf 8855446061760190873654) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 855771899526365196) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121271134789642) (lf 1080971124496269356) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7583834161) (lf 9371900839435329765406) (lf 7583834161) (lf 7583834161)) (node (lf 1630359) (lf 9298086860234290741312) (lf 1630359) (lf 1630359)) (node (lf 1117027414004498644) (lf 130851414065166) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671546503) (lf 1144026468625399884) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311917) (lf 8265096200508301541416) (lf 68723839311917) (lf 68723839311917)) (node (lf 2089183) (lf 950340894631034892) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 882798996190953514) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414894044026257412) (lf 138546787024924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 954868679756480564) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129453998121) (lf 1062972120223285308) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 8560136017098110894116) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 107763951239216) (lf 13221798021)) (node (lf 97318390292621) (lf 927828389891833886) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974477) (lf 139650862661696) (lf 1974477) (lf 1974477)) (node (lf 1144046262788341966) (lf 6494019602851450667020) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13892837519) (lf 136352529055796) (lf 13892837519) (lf 13892837519)) (node (lf 92487031301390908245950482) (lf 954855485616848936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777865) (lf 9150503904843137646664) (lf 1777865) (lf 1777865)) (node (lf 9372063017957968363702) (lf 8707601874500905631764) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 86871821664394) (lf 1117024662070427760) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592287) (lf 11543150636) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 950367283447365652) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 11946688562) (lf 3178761) (lf 3178761))) (node (node (lf 8486322021408760414342) (lf 15033171996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 1135019264605519924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063144) (lf 16376389748) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440975) (lf 134151425392676) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9740205152082650513412) (lf 123156241842204) (lf 8707718990081450033212) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 9371765731446508404766) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762089264516544363790356) (lf 139651802185806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194345) (lf 97865930522636) (lf 16175194345) (lf 16175194345))) (node (node (lf 11879587977) (lf 13087801408) (lf 11879587977) (lf 11879587977)) (node (lf 11363716799950764670996) (lf 109962437656616) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2056415) (lf 9298276018015710412876) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 8707709960891962720276) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282395) (lf 1134993975837704220) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 131952938975276) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1044957720103157796) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 16375873652) (lf 3473693) (lf 3473693))) (node (node (lf 128104447402149) (lf 954873077803057180) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012041) (lf 1135043453861691444) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 6493992579054663139336) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 8560145025396877279270) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 7010609518202224869418) (lf 1204359)) (node (lf 94569476931722) (lf 1135023662652096540) (lf 94569476931722) (lf 94569476931722)) (node (lf 121509793800333) (lf 9371846809433940754486) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 104462731952136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403045515) (lf 13087604776) (lf 129757942218856) (lf 10403045515)) (node (lf 4228210703) (lf 8265060166213724373022) (lf 4228210703) (lf 4228210703)) (node (lf 103367511432038938879508502) (lf 9298059838636526469184) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528305913909) (lf 90169483231246) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408787) (lf 1008913531800387648) (lf 14295408787) (lf 14295408787)) (node (lf 1499305) (lf 8265042157312772997160) (lf 1499305) (lf 1499305)) (node (lf 15101305037) (lf 9298276022413756923988) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527037) (lf 11007164452) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352291) (lf 1080958476085461020) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 13422362676) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1044957720908464176) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 7010555471708161441828) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 9002812845468741419056) (lf 4630618117)) (node (lf 33538393350181) (lf 7600815249972386922526) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893214409) (lf 9298239977124063477814) (lf 13893214409) (lf 13893214409)) (node (lf 8523751535) (lf 1071944681640542220) (lf 8523751535) (lf 8523751535))) (node (node (lf 13758472331) (lf 426019) (lf 13758472331) (lf 13758472331)) (node (lf 11216124835161333661736) (lf 9371954882630858309662) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5973385289) (lf 9150539929242110165056) (lf 5973385289) (lf 5973385289)) (node (lf 8523817079) (lf 801728704534691860) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237129) (lf 1008922877850550356) (lf 1237129) (lf 1237129)) (node (lf 68723570810909) (lf 9371900844932887904296) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457348696) (lf 1004406080392364044) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204578824383) (lf 11409817642) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 774711505958748292) (lf 900819985864507420) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7822338331541218279556) (lf 1135012667535654964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205487591464) (lf 1044957721847988286) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227973) (lf 8560145024297365651492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 107213658325020) (lf 129754184122416) (lf 2617319431)) (node (lf 130303739125925) (lf 1116979577059967006) (lf 130303739125925) (lf 130303739125925)) (node (lf 1974497) (lf 136352864600136) (lf 1974497) (lf 1974497)) (node (lf 62129856946225) (lf 8707628891700623392780) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879440525) (lf 13087719478) (lf 11879440525) (lf 11879440525)) (node (lf 133052920774802) (lf 1134999473396023336) (lf 133052920774802) (lf 133052920774802)) (node (lf 1007709) (lf 8855446071655795523656) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164312) (lf 91269397528596) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478020865789331144716) (lf 1144052856904466556) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 1008900880973856812) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 116009483894820) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 1062952876890751036) (lf 3326217) (lf 3326217))) (node (node (lf 22542605918217) (lf 17046683676) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460469257547055112) (lf 1135020364117164084) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150666052578913616040) (lf 76974940848136) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375445) (lf 93469628776486) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11342520455) (lf 136350381572124) (lf 8707908141265799938108) (lf 11342520455)) (node (lf 8707709976289488486540) (lf 116558836432926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406084) (lf 138552693194836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177905) (lf 103363488743436) (lf 16175177905) (lf 16175177905))) (node (node (lf 792721504878035080) (lf 14228414548) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 11437260579116744491030) (lf 123156577386536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056395) (lf 9150539936938691559502) (lf 2056395) (lf 2056395)) (node (lf 17114833147) (lf 9002866873271107174420) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104918) (lf 11274616860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028284) (lf 8855337969871575646252) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 14161313828) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 6936723459416915230756) (lf 3408159) (lf 3408159))) (node (node (lf 11342766217) (lf 1144024264971190300) (lf 11342766217) (lf 11342766217)) (node (lf 13758980235) (lf 109963377180726) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 90169080578056) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440993) (lf 9003056034351061729318) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 103365502009386) (lf 1335435)) (node (lf 128654337392778) (lf 1144037459110920220) (lf 128654337392778) (lf 128654337392778)) (node (lf 1695823) (lf 9150503894947532996662) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 134149546344456) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 1008898686447255592) (lf 134156257230956) (lf 13624500363)) (node (lf 7449600015) (lf 7822347315643144585246) (lf 7449600015) (lf 7449600015)) (node (lf 2023641) (lf 8265060184905422045248) (lf 2023641) (lf 2023641)) (node (lf 139104664576213) (lf 96766553096206) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080563219) (lf 1144019866924613667) (lf 2080563219) (lf 2080563219)) (node (lf 2040001) (lf 8265060171711282511912) (lf 2040001) (lf 2040001)) (node (lf 16980353229) (lf 9298276037806919712880) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 846768000148668454) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1400995) (lf 426012) (lf 1400995) (lf 1400995)) (node (lf 55530505183301) (lf 15033172020) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 14966718512) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 9002803831672416895012) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 8707709976285125509168) (lf 10000343173)) (node (lf 59927477755949) (lf 9150341752166807830558) (lf 59927477755949) (lf 59927477755949)) (node (lf 15101190345) (lf 109964048269376) (lf 15101190345) (lf 15101190345)) (node (lf 140203907735783) (lf 6567779557548658819084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891447050372) (lf 107215269134388) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132504104607917) (lf 9372062969021915398174) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901705) (lf 9150593972437638709312) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 10738630676) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319049) (lf 1144030866671910996) (lf 1319049) (lf 1319049)) (node (lf 16913006781) (lf 9371954888128416448552) (lf 16913006781) (lf 16913006781)) (node (lf 843877) (lf 14966423564) (lf 843877) (lf 843877)) (node (lf 1148555359906676926) (lf 1044931881311469616) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1026915284114751620) (lf 1080963973643681820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 954873077803057204) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 14161576004) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408201) (lf 104464611000356) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208351879) (lf 1597468) (lf 103366038880306) (lf 11208351879)) (node (lf 103915728511141) (lf 7084369466302363254814) (lf 103915728511141) (lf 103915728511141)) (node (lf 679955) (lf 123158993305676) (lf 679955) (lf 679955)) (node (lf 13577312605488510992432) (lf 6936768482219049484300) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587983) (lf 1008906383028650038) (lf 11879587983) (lf 11879587983)) (node (lf 29140480991253) (lf 7527091329569755938856) (lf 29140480991253) (lf 29140480991253)) (node (lf 614427) (lf 9372026963314640552008) (lf 614427) (lf 614427)) (node (lf 1693419988264484952) (lf 93468420816916) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85837127663780156267462668) (lf 10603446300) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140200686117047) (lf 1144008871808237612) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990851) (lf 1826976) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 1071961175657136190) (lf 3293453) (lf 3293453))) (node (node (lf 57727112241161) (lf 954868679756480540) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512069) (lf 1144030862041055284) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 738678308946083848) (lf 16040960235) (lf 16040960235)) (node (lf 3490133) (lf 8707655927592038826022) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13490004101) (lf 89620801290270) (lf 129754989428796) (lf 13490004101)) (node (lf 4228259883) (lf 138549069316126) (lf 4228259883) (lf 4228259883)) (node (lf 9003002017000365523092) (lf 138553498501216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111830139851395719213236274) (lf 127552744914956) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (node (lf 12819292339) (lf 139649252048936) (lf 12819292339) (lf 12819292339)) (node (lf 1810525) (lf 9371954909019137376334) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 130851816718356) (lf 17114816747) (lf 17114816747))) (node (node (lf 1319071) (lf 927833887449874460) (lf 1319071) (lf 1319071)) (node (lf 12953575613) (lf 9372062976718496792620) (lf 12953575613) (lf 12953575613)) (node (lf 15638241445) (lf 1044957720237375526) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 9002758795676143108132) (lf 3522847) (lf 3522847))) (node (node (lf 97318121808009) (lf 1080976068271767580) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710789) (lf 131953610063926) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630956) (lf 8560036922513145774088) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3539297) (lf 6567833617236861780010) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 9002803834970951778346) (lf 77978150488493595035746308)) (node (lf 11879653513) (lf 1080977167783411740) (lf 11879653513) (lf 11879653513)) (node (lf 12249124504285601153036) (lf 7527136373262611120182) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091627) (lf 7010555456314998652936) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739467) (lf 954870333990141982) (lf 129755123646526) (lf 1006739467)) (node (lf 7449485351) (lf 7822284265248361283614) (lf 7449485351) (lf 7449485351)) (node (lf 974931) (lf 138555109113976) (lf 974931) (lf 974931)) (node (lf 16846315699) (lf 747685508603494414) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190509587) (lf 16913031292) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282290327) (lf 8265006128515753967656) (lf 12282290327) (lf 12282290327)) (node (lf 6241820749) (lf 9372081009808703979598) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050138345532) (lf 801730904363253796) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 123708011454623) (lf 1134999473395925020) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559217) (lf 954863182198259764) (lf 12953559217) (lf 12953559217)) (node (lf 16443547813) (lf 1004406082405629994) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 7010528450110397169700) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3408249) (lf 127554758180906) (lf 1089541)) (node (lf 59926672416811) (lf 1144050653250650140) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879339913230) (lf 8265096208204882935862) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368015970476) (lf 765699906978791436) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9887652997285959254020) (lf 11544059948) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583703085) (lf 8855392005370522796062) (lf 7583703085) (lf 7583703085)) (node (lf 1827015) (lf 7822347334334842257472) (lf 1827015) (lf 1827015)) (node (lf 9298276040563618513108) (lf 8781496933888400261134) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237127) (lf 1008918479804039244) (lf 1237127) (lf 1237127)) (node (lf 35738221977629) (lf 8855364989270316662824) (lf 35738221977629) (lf 35738221977629)) (node (lf 778271) (lf 1004399483054063624) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 801734202898137130) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044227608610) (lf 123151745187868) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747322053) (lf 900825483422728244) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 14161428530) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 8707664933691781955620) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 8781505959779352690736) (lf 13221601413)) (node (lf 59927477723149) (lf 10603626526) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174915785) (lf 131954281152576) (lf 16174915785) (lf 16174915785)) (node (lf 1144046262788374758) (lf 90169349013516) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671480971) (lf 123158389325876) (lf 10671480971) (lf 10671480971)) (node (lf 1080969475564863656) (lf 864783491727261736) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 16711950553) (lf 9372026958916594040896) (lf 16711950553) (lf 16711950553)) (node (lf 17114783975) (lf 6936714443421567451156) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080612379) (lf 1135030264486920288) (lf 2080612379) (lf 2080612379)) (node (lf 4362592311) (lf 9372062974519473537064) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 950349691261059092) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 855781796473192498) (lf 3293443) (lf 3293443))) (node (node (lf 819747502366670982) (lf 13690830876) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503843527) (lf 1008918473160097844) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803273) (lf 15839518828) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490125) (lf 9003074047650059616292) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 113260637044764) (lf 129754318340146) (lf 1122313)) (node (lf 130304007577741) (lf 8855256897381701435422) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 123159127523406) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 96766418878476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879587981) (lf 1144014371850010678) (lf 11879587981) (lf 11879587981)) (node (lf 64325524299797) (lf 9297978760649094119464) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810635) (lf 9371954907919625748556) (lf 1810635) (lf 1810635)) (node (lf 16712114393) (lf 7010564470111323176980) (lf 16712114393) (lf 16712114393))) (node (node (lf 10551960982613777399822) (lf 1008893184392282140) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019871287656606) (lf 113261241024556) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047258181) (lf 1004400584444756004) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 15570567272) (lf 3375389) (lf 3375389))) (node (node (lf 97318121824421) (lf 1144019866924613660) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 1117024657037197364) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 1044923083607834632) (lf 16040943819) (lf 16040943819)) (node (lf 3490135) (lf 8781496947082539794470) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 8707664936990316838954) (lf 1335429)) (node (lf 8560081976655523119240) (lf 1008922871206674460) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758931085) (lf 8855301946572114755638) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091621) (lf 9002857859474782650376) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403029131) (lf 1144021518340046878) (lf 127556503011396) (lf 10403029131)) (node (lf 4228210727) (lf 9298023791147809767454) (lf 4228210727) (lf 4228210727)) (node (lf 974919) (lf 7600959383852160712768) (lf 974919) (lf 974919)) (node (lf 68727597867093) (lf 1071944681774759950) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 918841539252813888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 9371810772940340330536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 9150666041026793046100) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245757) (lf 1044925284241702948) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15101075617) (lf 900814488306286620) (lf 15101075617) (lf 15101075617)) (node (lf 869299194305052832) (lf 1135007169977434164) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7449944167) (lf 1004406082808283184) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 93469494558756) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 134151828045866) (lf 4630585349)) (node (lf 33538124898317) (lf 92369580261406) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717199) (lf 9150593966940080570422) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856929871) (lf 882793497290637324) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000834017453136196747268) (lf 1135014320024813612) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62125695672361) (lf 8855446048566051340318) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023575) (lf 9371873836529263165504) (lf 2023575) (lf 2023575)) (node (lf 1135041812513980628) (lf 738678309751390228) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282224791) (lf 1008919577168183374) (lf 12282224791) (lf 12282224791)) (node (lf 68723839311901) (lf 8855392010868080934952) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826975) (lf 1004392886252634124) (lf 1826975) (lf 1826975)) (node (lf 14093884494345342271550) (lf 1044928582776586282) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 95119098552453) (lf 139646432870428) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 1008911876090232884) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500509225) (lf 1098994320172548156) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 8707709969688055742500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 89620801110044) (lf 8707908134668730171440) (lf 7231862348606289805445)) (node (lf 130304007577771) (lf 954849988058710046) (lf 130304007577771) (lf 130304007577771)) (node (lf 16175079625) (lf 116561655005256) (lf 16175079625) (lf 16175079625)) (node (lf 1144045712696983758) (lf 6567806579146423091212) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394254614662) (lf 138551552344116) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100067571941522) (lf 1008898681950601256) (lf 100067571941522) (lf 100067571941522)) (node (lf 2040025) (lf 9371864833728054919240) (lf 2040025) (lf 2040025)) (node (lf 2039929) (lf 9002749779680795328532) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 1135039060579942512) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523358271) (lf 900814488306352172) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 1062965520469164052) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 855787294031331388) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981061849222) (lf 16107044892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 1008919572671742004) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 720652915320127496) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457359) (lf 6494019617145101828134) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188989886728839174) (lf 123158389325852) (lf 8781505966376422457404) (lf 1188989886728839174)) (node (lf 6936768500368374268044) (lf 105563719991326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632852) (lf 123159530176596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 8560136003903971360780) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1319049) (lf 13423370312) (lf 1319049) (lf 1319049)) (node (lf 1499191) (lf 112161460944936) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 9372081008709192351820) (lf 1728715) (lf 1728715)) (node (lf 8523849851) (lf 9002857866071852417044) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 1144001175226662940) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356260913) (lf 136350985551916) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 1062972118612672548) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 6272640672762163413028) (lf 3490077) (lf 3490077))) (node (node (lf 11879653543) (lf 1080973869248479260) (lf 11879653543) (lf 11879653543)) (node (lf 128107668906121) (lf 1144050653250650164) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 7010501413119470108680) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 104464745218086) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 8560136020396645777450) (lf 1335431)) (node (lf 128654404575394) (lf 1080987063388209180) (lf 128654404575394) (lf 128654404575394)) (node (lf 130305886822541) (lf 7822338321638029361206) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 8781695088973470040072) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476787339) (lf 864783498371137576) (lf 130857453863016) (lf 11476787339)) (node (lf 7449600043) (lf 8855355976573503766558) (lf 7449600043) (lf 7449600043)) (node (lf 1777875) (lf 9371846814931498893376) (lf 1777875) (lf 1777875)) (node (lf 68727329169461) (lf 6936723447322287325198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295408773) (lf 1080971125838446656) (lf 14295408773) (lf 14295408773)) (node (lf 16711606441) (lf 9298059825442386935848) (lf 16711606441) (lf 16711606441)) (node (lf 16980386013) (lf 9372081013107238862932) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 765703206855852070) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 417827) (lf 1116987273641295900) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 13690830900) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1062972119417978928) (lf 15638257863) (lf 15638257863)) (node (lf 3506485) (lf 7231916400593078714404) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 97868346441776) (lf 2483200005)) (node (lf 26941055082509) (lf 7822176178857304195102) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101190349) (lf 9372026953419035902006) (lf 15101190349) (lf 15101190349)) (node (lf 7584211023) (lf 10738565132) (lf 7584211023) (lf 7584211023))) (node (node (lf 11610988677) (lf 1335348) (lf 11610988677) (lf 11610988677)) (node (lf 106114751766697) (lf 9150666011339979096094) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120901717) (lf 9298113881832055013440) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 846764700808478740) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319061) (lf 1080980471888609364) (lf 1319061) (lf 1319061)) (node (lf 68723570745373) (lf 8855446054063609479208) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556818524) (lf 1062972117002059788) (lf 193520556818524) (lf 193520556818524)) (node (lf 140204310388927) (lf 846773497706807344) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1026915284316102818) (lf 918834384642424860) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412634141899923931268) (lf 1144019866924613684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 14161526846) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293509) (lf 8707718976887310499876) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 13086654492) (lf 130853695766576) (lf 2617368583)) (node (lf 103915460059277) (lf 1134993975837884446) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069697327304) (lf 138551887888456) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 62129856913457) (lf 9002776796880513089548) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171597) (lf 864791194952532022) (lf 1171597) (lf 1171597)) (node (lf 33538661834789) (lf 100066832859176) (lf 33538661834789) (lf 33538661834789)) (node (lf 761883) (lf 9371954905720602493000) (lf 761883) (lf 761883)) (node (lf 1693419988264583272) (lf 6494019607249497178132) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10478164980977407000588) (lf 756691601501437980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216672799) (lf 1080958476085526572) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990891) (lf 116010423418930) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 1098981673909780540) (lf 3178765) (lf 3178765))) (node (node (lf 57727112241189) (lf 900825483422728220) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527523827993837576) (lf 1008922871206674484) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449976939) (lf 720654014831771656) (lf 7449976939) (lf 7449976939)) (node (lf 3391829) (lf 6936768496512700645414) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13490004103) (lf 136352529055772) (lf 9003056046445689634876) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 123155906297886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117540287063797563540) (lf 139652204838996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175145137) (lf 104463000387596) (lf 16175145137) (lf 16175145137))) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 131952670539816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1663131) (lf 9298113889528636407886) (lf 1663131) (lf 1663131)) (node (lf 16980599027) (lf 104463537258516) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627843104910) (lf 864783491727163420) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047702576) (lf 9150485875051465343020) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 14966620196) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 7010510435711887654948) (lf 3440927) (lf 3440927))) (node (node (lf 15637749927) (lf 927853678659469340) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 112162400469046) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 6494001586253917896712) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473761) (lf 127554489745446) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 8707718980185845383210) (lf 1597579)) (node (lf 1417261) (lf 1117024657037197340) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 9298077847537477845046) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127393965) (lf 720654015100207116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 1080971124227833896) (lf 134156391448686) (lf 7453250302387237781643)) (node (lf 11142328850567661928462) (lf 8855364983772758523934) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1777815) (lf 8855355995265201438784) (lf 1777815) (lf 1777815)) (node (lf 139104933028069) (lf 97866064740366) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2080563207) (lf 1144019866924638272) (lf 2080563207) (lf 2080563207)) (node (lf 2039977) (lf 8855355982071061905448) (lf 2039977) (lf 2039977)) (node (lf 1135030266232471756) (lf 9372081028500401651824) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1139548161054572732) (lf 855775199403425830) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1466531) (lf 105557411659804) (lf 1466531) (lf 1466531)) (node (lf 42336097181701) (lf 16107044916) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040911015) (lf 950362887414054962) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 96768029491236) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 8781496952580097933360) (lf 11074084997)) (node (lf 59926672416781) (lf 9297915704756752678942) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695945) (lf 112163071557696) (lf 1695945) (lf 1695945)) (node (lf 140203907735759) (lf 6936714439023520940044) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1171471) (lf 116561319460916) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 9372080983420424912926) (lf 16174686381) (lf 16174686381)) (node (lf 15101272277) (lf 9298167925027583557696) (lf 15101272277) (lf 15101272277)) (node (lf 16712130791) (lf 6125057704176870785044) (lf 16712130791) (lf 16712130791))) (node (node (lf 1777825) (lf 1080987068958376032) (lf 1777825) (lf 1777825)) (node (lf 138551351550124) (lf 9150666016837537234984) (lf 138551351550124) (lf 138551351550124)) (node (lf 876645) (lf 1004396184921784334) (lf 876645) (lf 876645)) (node (lf 1148553160883421374) (lf 1062946279820984368) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1368103) (lf 1135007169977434140) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 1080973869248479284) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803301) (lf 14966882372) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424585) (lf 8707908128071660404772) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 105564055535644) (lf 8560145031993947045938) (lf 13355835527)) (node (lf 97318390243469) (lf 7527091324072197799966) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 136353133035596) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 7010555458514021908492) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1319055) (lf 1080963973643681827) (lf 1319055) (lf 1319055)) (node (lf 64324987412517) (lf 7600878305864728363048) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007643) (lf 9298276015816687157320) (lf 1007643) (lf 1007643)) (node (lf 1693419988130267224) (lf 6567833605142233874452) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10478164998020038557708) (lf 864777994168942620) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200686117023) (lf 100067101294636) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990819) (lf 1004393987374891044) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 1098982773421408318) (lf 3326221) (lf 3326221))) (node (node (lf 26940786647049) (lf 1008911876090232860) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 1080987063388209204) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 747685508200841224) (lf 16846266603) (lf 16846266603)) (node (lf 3539285) (lf 8781442903887011250214) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1384585) (lf 819744752982736926) (lf 130854501072956) (lf 1384585)) (node (lf 3288686607) (lf 139648580960286) (lf 3288686607) (lf 3288686607)) (node (lf 729159) (lf 139653010145376) (lf 729159) (lf 729159)) (node (lf 16577896691) (lf 129751768203276) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (node (lf 12282388647) (lf 7379562412976084877352) (lf 12282388647) (lf 12282388647)) (node (lf 6510321749) (lf 9150666037728258162766) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 134150351650836) (lf 2072701) (lf 2072701))) (node (node (lf 12953329823) (lf 954855485616750620) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421873) (lf 12214255668) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 11140751398) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 91270471270436) (lf 3178789) (lf 3178789))) (node (node (lf 128104984289445) (lf 1117004865827602460) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 136351656640566) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 8781397851398063046664) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3162467) (lf 6936768498711723900970) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p33308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209290bc3bf0fc3210c3f08494a42b1b0c3638560a427468c1bc521189be465223cc4c508f11eb63d787aca41f21243e7c81d0f9d483637a873aa4170d1c1ba5209828e149c90451e18a4e0d5c8f052098a0a14d43f888430ee6481e1a990a6a40b1a4436c52038976141429a52018e56467c29a51ff8b5217d483a51fd897a47ee2d486dca3f314941ac918ca3ef16642e751f5891e0f628f9c6ef232947c62df856123df181c37c871aa3db15f40db51e18dde47848534533897214ca8f5c51b08f146d63d187ab10861fec3b987f9236a059289bc45f226d1df63d7877ca3d313e438f51e785ca3eaa8f2c82b0f39478e35f86bb0ac1478685c9194a2cb45940b251df907220dc38351dd8dde0cbc8ec51db8f461eac42187fb0ee61fe40b284d70a6947661a5918f233145868b08840a3af1e8c1b951d58a5a0d7c0ba84f90e7546ae8d58772a3a710b432451d18dfa1bec2b051a188c61bec344477b8ef646841bb51cf88be146423c51cd88be11e28e5c3a708e9472629087f10a6d471e3d5916f02cd471605f91c382b6470605080f4a37f117c23a51bd8ff61fe28ddc0fd059d46e637a833ea36f145c38f51738b7e45ca88dc5930aee446a8dac4830a6946ce1568378a35f1af429686990d3e1bd48d7476b88b21daa8d8c3291eb146be39c91ad8c7618f42b050c1865243028bdc52522f546ae42187f086b714bc1ad91a9825e05d28bdc5350fe2210c3b9884122f5464e2949192a34f052c0638172a34b42a41ba91a38ff246863fd87aaa33f1fc48cec8431081466e28e86130e41466629286b906961caa8c1c10d2305465e3f890a8a32b149435c83570e55464e26185130a754646395918f9082210c3d18374a31b18d439651798a5245e28c5c2ad06ed462641c8836a30f432c237518590761f6423747d78fae20e43de50c18e0a430485447d990561f628c1c50b23031164259846f219642a28bfc5250dde4574395917d906e20e4422517b82ca124c3955179898e45b23b5c46f0fb220ac3b58158a2ef164c39c51758e0a14d4860d0c1106d45ce35e852d0b72158437e863b0e7145c634c869f0ac145be3fd877a8ed320e43b4516d8a2e14ea8b5c6d922d31fe43fd882ea2cf0d24858916586ea458e3b9916190861e8a8afc52d0d7a1cea8aec6ef0e09456e0a390b102b245663b988430ecd06a601d81a8a2af14641d38476a2ab024431551538b46168425851518bd2191a89ac6c90e7544660cd85a32231445e0cd9117061212c42d19134a22f066c0e483210d7e445a8a7c5570ab6040416a514d8ab6153c02d81caa297010c05e51498b0a11cc35851478aee17328a2c57b07be174210dc19d0122095c10d51438bc6024412d821a8f271e4c3c051418e2a15fc314513f813613ea89ec4cb096143e62cf85e921f2073a89dc5e3042d44e62c286a8902b16640f991048f0b164c32347658eca20543c251378a2611e289ac063039544ce04b8218a2630e441ff83a4a25f067c34182d28f6f1fbc3db477f8f161dfa896c38103de0b1a895c0bd0833102c20c84faa25316542b05127849a086a2fec6530bf944961e28024a24702240575121872211a41d141a7832215cc17281a6a23f021c053511d898212c288dc6670b9d446603181cca22f168c25845e78096179a403c823100d44562ee86228eb320cc3ac511390862092888c35d0c8d1d0e3a18006a21f160c311510d9046203a1ddc393082e0eea2b8c3910ae211a41d24795833201240de47638ec6208c3ad472590621e522fec5d70b1e17f42a1880d10621ffa38ec71d09d21c92885c393077544262c985cea20f066402282690369441602e81ca8f2720cc3c950e7838e0724009854f0439204e0cc90e68e931d24409478b90621e2a218c199009a16240dd405f872a017c218859d079943ee0f38199220a06e42a2854721f54416004800b0396153c10c51038bc60862880c78d0ead43fe1c9804d0b120eda87ec393009a16241dc478d90621e3287dc1cb21f3004c10c50f78c0602bc87ac8110ebb1fbc3ae50f38eb643c641187b4a1df06640268589037143b6407878390461e0a875c5ed013a086a874c68305a9439e2c3868305aa00340de462b8bd20862313c6270a8e18aa872c8430ee5438e2c0871a96ef438c84c4ac3958616b45bb4b2f96822cfc3478b2ea1c74274329909ea1c3027427d50df8bba0e5c20585610c860fe286ec0970bc6087286dc6b50dba43661bc90d7905220ac3d347c1905a175640e87c08ba717542a285d29be3076c0e98df0a1ab14a4263853a87cf064c0c881951edd0f7e1f383df0961434e2f48648a1a31cdc32550cf8bd60862866c14b0049179e1c984730b0a0eea2f2c5e70bca13ea865c7f30b6f20e43eb45b58b6e14f42da50c98296027a863c7d910561daa862c50502ae14cc861c769218320e43f950bf985a17d46184f3b87e6100a786cf0d03f63cea3e8ce2303f638a2399c52d09621ccc27d474b8e961f42246c493091a1caa85ec31d063628f2326c5e90439192e326854f0c9542ee39590b98ef61fec42550b78bda13ea85ac09b043542ce2ec85fc8c33182430c8560a163149c0a390aca15f182c30d8560a15b0d2485350ab828601fc19050a98a4212cc27f8534a14f04840b250a5811e024c27d50a381fa0b4a850c1910351) (ReplayFast.packedGroup 6 0x1fec3b740079046001a3a8c8230ea11f9e41987e68f6720cc3d9478190661e023e2c81d0f891fae41588288cfb20e433e47e590721f923e1c8390f85138642184e08f1f210c3c747a18f42202a3dcc7a10f711d4e3f787528a8720c42a1474390621d0a33ec8210cf9150e3ff85428fd3200c2a147e79002150a270c7eb09c11f963f684e0892b1f9424a47e38fd212523a2c7e70929070e3f18494800f1d1400341938326070a299c5210a654b4e09081658a4e0592968c68301fe0c0416951cb898214648e552cf824a05d2397c5250e5d42b629390aca4a3146c92851778a5a45da94ec4cd253946ee0cf91baa2db14b48b64571807215c2899c19d226544160cd9104a2ab06748aa50dd833a4372874c19f21d14b362cf90d2a19f0674867464d833a19320dec199037906ee0cc81ba87670e4c1d943b987260ee2344c4630d1142d60ce90b48207119408141b7833206da0dcc199037106d60cc81b4839b066c0e641cf8336073a10ac19d042914ee294853a8397066c0e541c9833607220e3c19b038d11f622f847c88ef117c23b447b88be11ea1fcc39707f10ed61c983b4876f0e4c1db43cd872a0f3210ec19d0439085e0ce82168433067410c44338a5610ca3a0c52d0e811ce629687388e7b14b439e42d5833e0b52169c19f05a50b3e0cf82ce85a3067c16850a3833e428a0bcc52f02f105ce297817282eb14bc0ba41778a5e05da39dc52d0e751cfe296873ea2bf1bd48af522f86ba48ba8d0c6c32341450e0ce9142902b066c40a50eb833a43aa87dc24921f54b2e091814282f714bc0bd52c9878612c2963c4cb258b171c37552c3a30a009290cd2190db14b062a885cca4a3117c3529250a2ef1b1c8bb52bf8d4a1a748d652bd8dea44d295dc60724294ae62ca85d0a56f14ac1e084b0a34f0d5490051858a5e469a886c69723091ed688687b4a54f1a5c95351e1828e478295ac83d0f8f1fec3e3518588b2144419a9184a5671f7441e52b18afa173a8c2c705021a4612957c1c11fd54ab63eb83d2a557488c36d52a9818e0324012477390861dcc90352a78a220cd493b45358a4214d2952c147240d4a8e35b86d8a54320dc38252338d6a1bbc28883350d2248cc382529f904e1b5294dd0d706e547b60cc91eca427484c85452978b564a1a924c10523991fe63fc924909922daa924c7f916d614a494b51eb8b5e1b725b4c6f90dee15823fccb6116d22b04282852116da0acc5a6832706f61eac3fd87f90a6d2da65b484cf24911efe41587be96d349245b0833b25362d347ac813723d63bc40868b68a5370c9c5a652918552471e29191c68ee31ebc3b8524f86461c7a924cb6115824a44927929b2492113c5b5524996de148437a92030fe2210c3b9852d148642c45af86c924921cea94dd26f16d62d84948924f0dea44d4560929b16dd4a76092817d0102050a94dc52124061fe43fd87ab16be4a66154834706f1493e560844f16de2dac29092030ff21fec3d5924f16e54a5e0c5916ca38f03148e3529195824a4422a8b6aa52b1b74412884190861494420872aa52714a48b65291a5221bd45b184b90a5a14845b792030b5e1fc43fc88430ff61dcc41786dd25161acc2498b5f0e7644d41a28a43028e0592948cb63097214845b78b73240616bc35a928fa2d21b72946c33b0e3d4636292918ca2f745ec241848121754a2e35b86dca26b14bc1b09134a51302e4012446d88b211b223ac47523960ea431251638a4e458a943c52706f21e8c3d3884310561dcc414816509261b72942c32706f60564941c7690f491e763bb882b0f3a492a940c5dd242949fe2d5905096eb16ac2d78b74a4fb20a44158818a4f7130c8f5476b8a161daa93cc2b306f149de086876aa4eb04340ac4747800e1fbc3a3462b833a18aa23cc45f0a3611e2924c345249149ce0828158a14f149c1ab90a6a4e3050c0948320a40f149c9035259895a050a6ffc6dd0c66496441647dd8ff61f726f9ce171be6075c6ff47c990861f22936c5250d6a49b2881c19d220549be28b92298a520604914526d8c6a198c397926ba33a205a934c6eb234245ca933c4df09aa05628f5c45f23d54996241848105f5498e22c84b7021a1a54285846ea397117c8e5515788be455a930c3bf07b1497e3fe87ad06f54976154925b868e0dc28d1c5212406468c91b52498552492292cc6631037207440d52578a3a184c38d50498d7e16e43755031a0923e5416f9030a4ab12c437585c70799494e28e871aa49314849245251875211d2927c2a9069e0de28f5c6a123d5493628e87208f231ebc3c8524b83820bea924d2132405491e1548378a2cb149c8b252338db220de9198836a38f471c1bb5245a3121e9285dc5252175490e91186d8a32314948c852418dde48fe19a869122e948f62d483d8a477045401252398d3a15828b5c4bb21521a548b55237864e0dd2900c5210a061bbc9005235821a142c34a876aa46720e441352318ede1fec41e50bba1760592917c6c9241b14b4906522d88b21a3c237516382ca458c1bc522b8a5248a6264853aa44f45841bb5225898a473a8e0c0bf238146a627584e32351488e2db8826a44301e40398024a43f1a5436c521d8d6a45fa8bac5210976140c8ba521b88b20e6c235479b90861e6a8c3c45909fe42a434a9186a227444c3cd5219a33a)) (q (ReplayFast.packedGroup 6 0x13ac274835f264a50961af873aa84718b439c54218d1e490aa0fc68f1ed94aae25b92ab08dd50762d48f66a487490c235541b8aae189275bceb705ae3aba3cbc6ab1ed90bae237879705d550663c1875aa82f09bc86e8278a82b1adc35a8c3aa8271a443478bd6a823185413c540ba816504ca088fff04823932a09c221046e08d47285411845208ac72e540ba8163e4c71d822f1f01502ea058e3904763e12a07c221047208d480c540d845208b481e540b844a088c71f54098aa21ab2a03c049280b161c0de5403a7fa50061ac8a5aa7ff16a493653fd86a60d5453f53fb8c2a09c29fcc04b22154fde26a8534a7eb1cbc8cfd19f0a694fce1f583e109614fc62cb859509614fbe27f846ea7db4f9c390871d0dee4fae2c386aca7971f0c20353af8af24eba9e2c229046a40228f3d3c52796479c82e53cb85b60b7c7d953c59f9a4f148404f4ba7963d2a9f4c695279d4f3635c93bba77614d29e5d3cb05b64f329f3c58304da06f29f2c0cd02e54f8e297852d06d54f3e27f932c9e973d5c9e78f4aa7c312dc9efc6950a0e4cb29eec4b70a0e1a5435b932c88db0e6c23652b3a566457290cc6910dde486439553db8d6a1adc61553d9a6d61b629ebc6b50d6e30ca9eac00b04314f4e41d8708a7a317ec83d53cf85ae3c4a9e6c2e51e0d4f2e7a282df1e1136969e58da505ca359a9e5c2db05ae35ca2e2c0910b894f266bb8db305ae36a29e3c4d709aa42ea9e2c2d720d54f0e25b868f0a124cb23cbc7dd0f2d208625d8820a78312ec9b653bf869204844158374a77b141440190c326bd4eee42087f0a197432c93153b9a682109a9dbc68f0db14bde25a92f6a76b043434a932ca767462438253b1812e00929d7c5770e394eb6377910ca7571dcc3f8510f8bc6443a9d4c09104314e9e98787f0a74b0e5c27d53a3a35642a28d3c6b9234d4e863cf91e522de48464239210a73f160c9cec04503794e6e35a86d88b8b151c10c45bd8b7a17142b053998afe1ab29cbc5dd0ac14e563dc8788a72741342348ee28c87190c3208560a72347348df871b022e4e3e2c083b6a55b0434956537f8e721cec316834526fe109a9c6c5a9097a1ad41f983bf0c6610849c087cca14f051c853538b8f92108a9c4c14702c94e1e1e684b0a70b4aac23553838f9a211c98a53818fd61b729bfc7d30efa059a9bec697021a0cd4777537b8e8a20ba99fd33f02c54de68728166a6ef154435453758b0a0eca9b9c6f50a3613148e692bf0e7212bc95d8143041a081c33c537187ea106a9b7d35f26db430c29a536b905e4da68de85348d031a0435453678c26183c1db53658fd61b62974c76923124ba29b1c519239e11dc34583990ec14d8626d8406a6bf051c0ac535da37a14da95dc60f25754d6e1f984e0a6b312742578142a6af0efc89d535589fe12cc1cd92f4a6a701740e753518b5e4a2a9a7d3230e454d368d58534a6971bd49a4c6bd0e714bae35c92eaa68f046c0b146b1877e1ac29a2c58922154d0e35b916aa6831f3c3fb533f8922108a99ec3450e754cee2ee8624a18b12fc862533987321a2c8df53378a2a435299ac4ab08654cce1b08174a6630e64201532f8f9e2124397532da48611ba995c047076d4ca69598700a64f10849078728a64b12bc0ba532389ea106a0e2c1c50d961692990c7c50ed94c6637786b526314c7e3e78778a63b2da427d531b89261b6298cc6330e514c5e931869524854c56210931389b61ca2988c4df0e554c3e872919d24234844853530d8dde4c2e35a87288faf1f5c2355309812e18aa983c74b10794c1635a872aa4931a2c924442f8bca10bc1fc5303a0922da438f52018d6a48023f3c3bf084516c62d887e710094c0604680bca5ff13fc34792fda152432c23552fb8a0a14d40a387f121ca058a97cd20f08414bde1cd846d08021f143ed52f588da16dc3f98534a55b141c1cd92ad08d94bce210865b25e31d2c40f52ef82560092976c6b525d71bbc39552e9a4ce1c12973c5f50cc14b962c283b68f27488c23546b18c6e109a355c6b10a921aaa15ad0a10f260ad2971c3f308454b8627f868f0a6a432c23741038256040a96fc59f039d4b762f286488fd31bd439e47478e8e1fa296dc6350e5d4b66364873aa5af15ec1db5203812202f23b0d2030da91d0e3a18760a5ab013493fc589037949de8b482cca407123c1e951f9a1fe083a8f8c3d3091e1b728edc63f236b1bd439c5181a57e1ce289dc3f3084144c63e48420a24f012c1db50f98c6a0d5439750e78c66108286fc6ef23f14316289853aa18300f402084769be30eb48df4843809211ea41cc5b923e111d622f84749067142c93b48318a064302415c52123b520a629091b49047024c86f48218a42431240ec2b324fd202e27f9180835315d40d448038a42480a400c19b22751ffe0ce90e68ff7067489d47ef833a449a3f6c56d22611ebe0ce90f88a7307646f841678a4e059a166c5210a710b2e0cb82cc8423065c1654195832a08421d0c39107410e8e1c883a2874b0e441d241ad832206b2211c523084511be22c846e88d7116423545378a4214da395c5250e5505ae293816a82c7149c0b141698a4e05a2396c5250e591ca629287288e63149439844278a46109a210c523084110962918424835706440d541a5832206923ccc7af0f311d163fd87448edf) (q (ReplayFast.packedGroup 6 0x39aaa57c2a3241a1b0c37a873d22be48542ee87210e3a52b628d86aca92352b4a488e51045a38faa48c233292152b67388faf04564062a55d4ab045e09047c554ab9caa08a472254a9a41a1b1c917831b03914f6625d93d8a863234c46a9214a76b409c1148fc4a557075c0ed8f92a503199c8a34e49803e004405e4923928216a449148cb8b0606e2464c5e928612246151920d0d861acc8af8e49250213f428d851725561534356871d114e1854a4f82b7276a232c46188911eb623229dac1990592479a955c6f50e7a4aac33890c2a5570c6c94085170a3613f4724920d0d6652a495593b50546520c5b654a9854639248af948316dd4aae8af920d0d8e0a8ca5192810a2e146c27e8e490d861acc9559078a94f05fc0ba52aba95252ac95582d9294d52ae34586950e3a2d3445d90aea95331bc6388f5b15e51b6e25d936b0db5529e5d08b9f158a3d6c5ce548f854604dc1c7528185464a04a41c2bb293d4a0690686f50e7a0a8c39085dd093a457c9cc8fc70d8e529c861c2a3293d3926151920d0d8e128c24e86f50e7a457c296821f1c924e643908fc70bba430ca41948f250244aca53c66b0c4a10ec324512b843e0e3ca058183214a053489552818dea1cf415187210bba067410c801f2501529673a822b2039526e0c69292a917161c0db53b5a76a16ac5624e49a916145c28d84fd1c920a8c90686c70d66457c917949f05820b140e4949b294641e49da89cf15ee31c40d182ed8d2a0bb29dac5ab15ea25d457984bb2769528e9d785cca9372dfc9578ac4a917145c28d84fd1c920a8c37a873d0c5a4834359949f05820b14a458b9d158a526c5cf548b86620b6c16c89cb12ea522c4e7549b8b56526aa48c2451f0939268af922f17fe087c151920d0d8e457c91794911202240c4e883312502147462f80a5293e0b0457c81c9034607047ba8e49294301140da549f83120e3a940c2a3241a127437a873d22be4e643908fc7250152468af8ba0a1c717a410d50c38bba160ca4181bc85470e241514fc78a361a9487191be906712dc4194799a186056a176d263021a1f7c3cc82ec9f1b3e347e382271f390a8e19c86f50e7a52641514eff85be3bfaa44cf9f1c8e08fc7e442a3a41a0ce418d922f070e5224a4882a316fe39dc56b81a31f3e09f47c7549d9c6e3da41198f34a92f42d427d50879f1e0b7c11c902f0e2a40aa73bd0232096088411382251f7a421c9f38e76a9230c6c1519491241a0ce437a873d0d8e48bca4b549b89761b74416882f103646f43318535055e14144b8549783925264a4d9023070e412ca448221292d526e1788fd5070e09f47f04fdd9fba08b47b854998bd2085aa4bcfbd05e23dfa151c2a3241a127494983390d8e1acc37a873d245e2dac4c68505292e0c6c560549796be07447ad8b6d0c76085c0e481c1070e3c6478f827d1e2d3e9e0ee8f709eb712ec2d58f39a51e14d2795c1c11e3d0a8e19c915f16de0e1c8af922f0dea1cf490684af29223cac5ff817926a63ce4151831b15f13ce679c82f11e313cae917915f13a2483419c83230dea1cf453d8fa7190218ec10b8bff028e1bd439e86c322be2e844808903235a4aec903835328fa3d6c3ba8f2b18e608cc3b4810d02a93e9e1c38fa6a92b07f40da50338a0a403e0a3935f0ee61d9a7d3c31b29122e8457c82af03463c12735d00f1f4e08b41158e6a9f4f3e9c1198e3ca01f403c7c182451c9d3ff67fe9495206608847d35495844e08b47c85493803604627fed00f1ffa08e47c15489895e12740da803f0092050a72dd4891c7a088472d5235896e48d2a48d22f28ba3d32a44c22b044a3e4220cc5dd08320534a448178a91f00840119214a91b393c7fe82371f05522e2d592aaa913033432454878d2a4aaaa42c583036d010e0218118a907003c0089214a903143c052815ca6a7167c9a9415fa83242820aac15509ae057a2cac5950d9951fe25d8534a8fb146c30786a50e3551ee21284d30a6951e61af9454a8ef140429a5475885a19e2a39c04908f951c62d3849ea8df01240268476a8db151c324546b839e1b1c2cf8740a78f048435b84bb06ae4f1c9d3d3a70a69516639094590e3d51a60748e66a4ef12ec93b91fa96b72d6c2fb85f516a12d6e5e685f916b54f2e9e587f2a8cf140c29a54658c664c561df9314a8c7136c21054618fd647f2a2fd0af0e41517616886870d0a1cea340cb690d01516e8a981cea2af13048ab4f21850a3c8297cc043008e11da398c639077e0fcc97c8730a8ab512ca2a54598dea4aec8c05457888a2f3aa2ad2a928a7512c0bc8177025a433203dd2150e7d01d603d807500494f9e02293e6a8a31524168544f812e1932a26d0e52549127e24f84ad07e14e8e9d192d29e8b08e47c34eb78aae1ab275aceb51d6e0b7416c8f089d6b3ad47a282e31e0d4fb602293eca89705240958174a8930b6c17c41038292040aa23c79f22de05aa41bc6d9106e1c2aa22c01b0431510e28e94418c3e1c82a1fc61f083550f62d9943b80d650e63a98808a86f0fcc212543584e250ce13c94318122087298bc4b7262d50be30a8720a85b0434777542b89ea1cf29ccd20d0dea1b0c38f93990e414bbe09692eea1cf0fcc1df90e6a85330e434b8b8ca42f048490b4cf98c6e33e2992d3250a76509e24e849f23a94dee9bd86dca64b) (ReplayFast.packedGroup 6 0x3f6aa8ac1ff29fd544e2618476aa23133c23083950d82540e09484b0a8d70c9ca3554cd849e1892a35c10d0a16456a492c92d124a0e6c49e47ef81221fba994c6b522d54b86a3586210bbe1ce2384c7692312499c3844dad8a124ca42374d998a2611da385c47307711c0e38184d50e15363e2fb86609b0f13248b64d8589764b826b4c12102c5358e0a394cc9a8314dc8d58166811b02346c28d9905323502698cd31228635866b18d691b0e08d46b04d69844635a26b1cd8f1ac608a46c24d97aa062b026b7cdad1ade08d41218d969adf358c11e8d6eaa1f53e469143bb808e16041dd55039aee36cc11a8d9c9b5735ac6d582351b25356e1c68d5a9a6f4ff46014d358012002c0674d2f842a085c00595029a5334a469a8d2f048634da693c5ef0ac1348e6918d26aa1b153c10c550ba2c21cbaa84c82b06f153561b6852d0a5e0da4a6a5507833a08642ac80249ad308846b45505801e02f26d6cdad1b1e08e46b448cb808a232aa81c547037154060488214a9ff15f4a7ec045037153ee92f90a8a9f316640e44d31a9f234c469a82351a5d53e6a7c8d63047635a2a7cc2370482363aa7bc59906060722a7ac2451b8d53ce01f81b8a9d307e4a744d299a5209141208daca9e31e1c3a98068a9df1d4c3c34d6d8a9e1892694cd69048e35ba691cd231a52077c6b64d2383c2348aa76c59f03993656a6981ac9a4f358c69381e31b2953ae2cc81cc859719ec07c82caa9d31664a73c05b0399500e296852f27fa500c6014d2383ca348aa72c59f0391530602e81c69af75304296852f14de357e1ac8c4c9a4b34946bd8d2703aa358a692cd2503a607646914d259a4a077c6af54e38bae17faa70c05b0395350e02d81c6811b02346a154df80b653762cc81ca9afb5374a6f8d5f03c235f2a6fc1db03a635b2a6ecd631b2a075c6bd54db89da138ca174b2b8a5614b459554d9818a2c92593c52b0a5a2d0c31c8b26965718dc59554d786a20d2c52d54d5a98236e2595c6351655534ea0c80a6a9a3141425c93a6a99f1d7405354cd8dde45eaa65c35714dd5326a608aea832b17640448194a98f07c4a62c05b2987167c0e554c18a5a14bc1a794bf869a29fa6c4c0550325350e6c4827f1a8552f6295852d0c9535e632b8d3f8b1e16ca046c52b0a5e0a04143828d1af234fc02e808d019d52ee295852d0cce192aa01c52d0a5e500a306c60d0ac152de295852d0bd252daa5cc1470a0a055aa5bc59f0c9d52d62cf9104834b00cc0d242f786b2290a17ac2f709260bd2a59c035074243cc05454af805a4282a56c5e3049e44ca876c56f295243b42ff51d38bba167c33491d2a95300cc850549f8b3e0e4c0ce862b16d2002c04d809d1f4e13ea2a0c53d0a8217faa47c7b90ea9520e31c872c861b12bc39c873b0b3e0c340e7546b8bba1882a19c4c30a361a848df531d8a3a4c729ccc5770afe1baa997c4b928cd44ae25c82cc8bfb158c2fe50c380ba51aa80bc63310961ca4240848f0a6a4d04210484b9092212c3e791bd084211fc29a500d8c66439c35c932ea007131403c811702853d2672e8f93048a40f278dd433042d2dd62f1858304aa1892448c253008a02f220cc8730b52218a15bc25529090a8e90686c322be0a8c15b871d1e922dd42a586f5295a1c8215bcf4916ea106415b851d0a96156431282a32905106637a86690e790ade20c852d1e922dd41cb920d09461bd427d83930ab2008c00f854b0032224415186c70d86127439e915f245e4e641698477291e19ac31282b7049e07340a6817f1e8e3c6c1478f269c7b087413744199e922dd42ac801f0c3e086430f8f4916ea00442a581bd0c3e1bd4151919b0a5a3d245ba8397241a128c27d8023003e1b1c257873d1c7a10640c1814c9c7b0a8c7a48b75241a008c44886c3245e400c1698e3ca017206c3fb50039e9222a45ba4fa78a3614748854f49833a06641518f49057609bc074838e9e93229c7a4819d0546067c2ad81990042003c00e854d1122483436384a3095e1bd439e852d1c7a3e2439086252256039c20c4f89801e007428e80bc9e930a8c162949e9cd716042c2871c9cd32c4c2d58cd09cc327bc2d589789bef260c2d489789bdb2b442d48ac89bd737b40f081db03ca37aa6f6cded03c6075c6fb4b7596ea430a727ce4f1cc2410a6f6cfa71bd939867cf82411ccd393e7278fb3046e39d2727c2350476391a706ce0d202e3eb4110903a9c1b383411182351f1138367cc822920052dee5bd8fad1cde08dc81d4b7b96f6398411a8e4296f7090411d8f9896eb52a4151920d0d8e1b0c24e86f5295e4ebc7e380eb16ea42bc15b871d0b0e09dc15186f511221cf4917945d0c9a002c00d811916f62b147d58eeb05c641725bdc38d1cd52dd6a5494af1c9e39a437a920d05464ebc2a388910d8e1b0c39e915f245e0b04560864905a252645b78b7b087e2dd25bdd00d1fc60a3c82f4ac395822dd45618b7a9bf338340f181d71bf138367f181d51c1939ae7838f1b03ae3d22734c6f50ce21cf2727d4af01d639aa71ece3d1cd2402c1208e4e9cd308a41158e689c7b3e0c7d0822f1c7939ae1518e6b0b0652cca52d4a51f1e3964120901ca94b529411782291c8d5296a528fb2a9671bd410f94990e7952c671b82411e2939ae10f889105461bd439e922f0e3a161c075949928ba)))) (q (q (ReplayFast.packedGroup 6 0x504c5f152c98d964b22b08c58107651d8625e8760ac1f03145e7560d818a108ab05c6f52c130d8c39d56078d6e20da9b2c3510d6a556c1ba848326ca1e9ab02c3672c07418c77b82dd1f795806a0986951a1557fe2c08722a6ff03149bf4e6185623982afec53915811d8623587db0b6e17544138760abf716ac36b50d9a1b21b62afcc5ed07f157de3f5931aab9b15143245137897e44daab7d5cd2ade2fa2892c3952249576e5b495daabeb1ad4aad47598eb21d3a99cc7cd2bb91b7e3f587bf0dbe4ce41e95563aac6209aaf9d1ad0e7157c63648738abdf04143459136abdb08847d955eb8aee172aaf4c351069230caaf3c2a9055a2cdaaf2c68f0e09477e1ba91650f4a137c8ef52ed86b24bb20b4c16905f60a141bc55e38a1a5592af0c5a90cc5577e37a942eabbb0314aae531f818a05ac98f955cabb71c8438f869d215d4bce32d92f31032123c9c0527d8dae49f432d55d986922feaaebc42d01e957561a68c44aba7151c308821d04e5574606780f4ab9f0114ac053778a8a4ddaae6d56f0d2a3442ae5d153039956562a29594ab93154c2ae86cd2a91571e2a585530b953de62a983950ab20e5c7bc55c58a8a4fe2ae1c6b7265b12dc99655c189b6100aadfcd771aa60b746d45345809a4d12adec6690e7156ee8bb94a2ab73151c2a785ccab6f01240dd46658bf21992adad3a106ae0be2ad9c0492b0956c607e82d4ab5f4fc48a355ad838e07240309152ab5712fc89b92e51b3156a6412919d21f1569e04e821cab4b0f14217541b8a92506aad1d0eb09f5568611a8fc8881306640ce826e880b10142698408ab3f31fc1ab8bfaab3b16ac589559b8ca216ac6f652d787ca4b5a916c4b7245956662c181baab2f15e49bb85ccab2b153c31055938bc60872ac8c5470aae1aa296cc35d25b12ba635b86b515d11f5e35b87d6ab1f1bbc57e558d855e413aac5c6c90e7d562624c84faab0f0fcc31c884b0e5d56162c181bcab071c74ac0c5870375486635a9218a4231ddc908557fa03a402411a8f8eaafb0e0c7ac557b8dea1c82abcc52b078210ba3c9c5af0a0e0e6c3c955778976140434a92fcaaeb1a3c3488b86aae7088c79a5571868a0a8a3ebc6b5186d0ff68c485b70a1a12dc347846b07fa1f5a97ec39b25f955be347869117b10ff61fe87009d6f151c75b4475898211d2ab6d0c1028555ae40d87a8aad316a49c055678692300aa6bd4d714fd5596194837522ca1e9426f9563a312558619486910e09557e31b955d25e21982aaec637286d49169228376a8471acca1150db86a2210424190daaab70d448b284df23214d8626a9360aab30b5418748418d6a0d441bc91630f46137c42055578d2255562fa8702aaa743948ce816709be4c129c2c4bd0a0e0e6c34a9384aaa33e6ca009004aa9f1adc35a8c12aa9b5534348868f175955365da8695196d552e10c8547037955261ca8461096139862fc86609bef39842d78df6aa8f14b422f851b0dea4292aa2c0b3016e0092965c4c5022a4b2a3c9c4b70f25550e8a385771ad93bce82f8ef305c2420a829c3c908ad40a624e84af0d9242aa252c497094a050a7c6cf8d20a608e41109028a0a7414c1169006aa47151c2a785d0a4b3049c032521fa90a06dc2c3871aa11f0e6c2d7908e97772efc3198bbaa263385484281e31f7937fe24d925892770f14032486b810224eca914083899a050c041832090d312dc90f47d788b2141c3f245f390d221ac01240718c6601c4331847f2262205a038c6b51bfd01be3eb83d2800301bc0008070873b17cc1ce84008daf1b5c24086dea8e31ad4907c6330e5e483ca1b47938f261b7a6d6c39928e1222e25b8dac91132224445802480ef049c03b8142a48712f4283839b0d2a490aaa0c6c90d860b4aa9fc5f50b520fcc1df92f2aa7b14948ce87e12a771364982446d8a0e11b2876c24521d950c63649430aa7314149d354cd8d6e3d6a8fdc4b923f5532e25d918690631a5c418540d8bc65332595c34b29952c9e5958b26a1f31ae487c5401844250329afd4010e4e4ff297fc4b325fd22fe282935e8cfb116c33e470b8a5a22fa2c2c5850e1546663779198a503164c94054a7824a529a186c061061922460488890a92b00fca4a5537812e0852999c12f266506a60c881a89003093c4005535849e1fea3f6c0350fd94bd625984ff25e9366625f8d98a9371324a4d5325830e4c92928c4c124a154ce25b9526aa6318cca31872caa4b0434a92552f8dde0d448bd552d8ef6059aa95c5330fee206c3325529831a431288ec6c70d8647448d6873c885f117c88e4421877e108204cc4fb013210baa93d2a709be4432a92c4ff09664dba467c3f30fcd22fe2308395099e1af425848af915622bc49585f9129d22b645688bf0d1e233a49dc5530a961744494c4530b9922b634a8691127522ae45585f50bf622b2455c9290bee22aa80bc3f3202d3dee8c4915c9bfb12fc28991be9be737f46f981dd03c63dea7f9c3930aba152c26286a9237d36b63478dac9f831bbc4834f798c8e10ca70bc1fd0371382627c87209bfb385c7f981d51f8137ae28093d89247248c49f45399bd6382429c8f7903be37f2a91c393072a548626683f0aa3f1caca8ec49302c9546e0d09491048652aaa8cc77102b9545e2968461072a540e36495029c1337ac7048f9903aa) (ReplayFast.packedGroup 6 0x5aac369c0c528e11176217966b0da6112c6c3845508a2110cb0d814708ba1e8c3d390e5233a1fac42086b506a21cbc0b28bbb09061dac73486dc90832f143b58cd28da710bc22584510da601e409c95aa8da759ac217844b1b0e115422884c90886586c0a386cf24e20414667832110820aa436948419132226c5888ac901460c9cafa46d386a2210486d86d32c662c7c28795ee999f2c646678cdd178a143c1599284ac3727d44bc89ef1bee27a4b0d89eaad6b2f948b78c32ad6737a478a81d51e455ac607a843f019d5abe613876b17115ab64d790ad13815aae1a483511381334625d8cd0aca3133408b9650ad3749cc8e64cd18f461eac589d19d237a598a22ec45d0ed60c9c668810b1625117622e8bbead2f067c0cd830e885f5a5c217969aad5303d405f8422ad47185419d569b939a5a6cb5156a7864e48dc35a91912d4b1e943b49266ad4727345fd96a1a2ce5a7e1938b9cad37051c26680810252050c5ce8105064e5a6c3d2876902b2143c2248c5cad3757541ba442fad2e10bcb4d969f100605841b387f121ca42c460183511ec15a7e4ea969da78e26c2b4dc4cd010204a418a969b02860414b4e89d512ea5a7c28096a0ad3f1ad47ad8453139d10be217969f215a58b44d8569f885e2dfc4ce9187a16246ac401442f89761334040812902860414b4d969d085e461c4e5442f899a1b24094852d08be10bc95b83bd2d3e5a8622489c6ad3f272428085350fe21f24b06c3f32c195a7619393bcad37267440187fd0f5a114c22e8b9eaacf0d44ab356998f56135c9b4568dad1a1fdab4bcc51172a0d348d189c4ad2b402c3314c5986a23162b46c81b2d1944de345913698c30acc2d58c60a15b12ec1a493bf2c7a0b6c856568d8b560acc331564186061cea8e1c2a106de470a318c7fd0f5a1172317c2b91e8511761a691b288b71ad41a895532c821cba1cfc6f524ad0e7635b968d26a1030e2ea87f681834d5c211845b08ba0e741e986310c5e0304061839eaceb041405094b8acd759acb3a569382a638dab48c43b19515a3e3f592a2a75712ec9d594668c2f185c15f8278ad1b20943cd924aad135a24afd568b93c216ac4bb5689904e4624aab43d5877e0f52b43c6b72c755a1602e81ccad074b2c01256778b561adc947524b82420d4c925566b8d1a59ac19e96771eb15a0619a9556acff481c60751c5828e209441390e50ed247140b1567d974e2b1c9a88b80acf71a4495156798b5e2baab3bc33517251e7609083530f3a481a9a3c0bf268d4bc606292f0aceb1a346255339ac564ce2b39c2bf16c159c63e495dc873f0e7c3a3566f8a220cdc2fd965f24621c1ab36c0c5286d4cc61f99330acd71a344e156698d9e174c7b385a90b5e2c22b33c3332ca54ede25b93b6accb1a3c3b05351897a4d4250aca1513e60e6c5005663a7ee4c12b30d28306ed458e1a4812122c5597e28780a502b557deafb8374acbb459c5fd565b83823c8a0b4c7f10f3643940b456598a9600921d6c3ad08f95766aec83631ec1595e15682091e8559562b481aca5e318dc97856538bee1c0ab28c3ab21824be4a37804eac9f0aa44c1564d8ef60592b25c34d018a5926156952c88070fcc9908402ac8f12eca33522d8a1248b294dc5af0dad332e25e85a9077e11649bd4c61a5361b5a58fcc61199616bc58f4c618b5616a4588468d8d1a31845d147979052462a346c68d18c21e5c5cb8b9d0976519c3fe87ad069a591c22682ad173d591e1bb9645865e2672b09c527173e2e545cc8b7f0b5212f4b09479798c243143cb96438d1e2e6a3cbc6cf218a1e5ab20c28d06f158fe100910698c34c6c6308c7d069a468c4e950ad8d6e0484856516f864e459a856c2f90f3e46f48b790acac7b4a8c412882f21ca46f4856d0ad09ae14d2b1dc50327b1559619389d298c34c6c346956518c158e622c96138d6e0484b0952f18cc64bc421355658a2a48aa98dc34d1b1f0ca434883750f4e1fac6c7956509ae45926c7c48326350ac61588d8eabef57dc8b2468d8d1a2e8c346899d065e578e1b695e2a703124c9c055e3867a3d62346c68d2bc6274a346c68d2bc658b463e513988ee44e48e6468da18a1a32b1bc0c5119d58d61a681668803143438384db080158ceb1983152b3558ce5df85af062a2b42b18cf431bd2077c78a562f82b2041485555e3869a0ca434895e306ea57de3d384832bed58b61a691a2abdf0c9c0a384bf246e45943d287a709261da43f586d92bde0562b15c5a9097a1fac36f848f23f957d624195f48d1b58ac34686cf0d560db419e8b9b0d220ca47ab562b8d1a31d2b14c10502854d9619e8f568d1b1b3c355836d067a1a343478f570d270cbc194899c8d1b2e8c3b589d282170acc1bd40a38a1e051c19386b506a24d94afa923723221a34349811d023e1e8c3d287a70de646743b487eb0e5e05640ad86dd0b1e042c0518746ac4f0aa486d476b896e1a540a3810d064e1daa0b4c6b7069204840b456258d6a3d6ab11c69517a958861a28378ac3f12ec9df561da71a329ab0dc3f3056601c2acec5a92b3958661ab8bf2ac2f0e6cae0484186a22102b0acc0f1762324c35b9242ac270efc9bd47618a0e0e6c2d4876098a72bb42d58c52ac030ca4aab55c1896e141c23547db8faa1f6c8ce87c52b821caa420c6b51082120c86c5413ac02)) (q (ReplayFast.packedGroup 6 0x20e04181a7187d020e25d81a70a02470418a8665192240a40a385350fe21fcc872876901060414a5c80a1014a2d8415c80f5017e35a486d40838a0212ec29a87f121ca069c3678083240e36b2814c1a72052041494789dca1b72e04a658c0aa05312ec28085350fea1fac0d386cf010636b435b899f1bd721a44ee4dad8fea1fac3f985b71702302c34a95c11b5a1b5a648cba7180a324435b86951bd519960d390db23820c5428084bb2cd61bd48fc9029020a19940a385350fe21fcc87287c90ed252e405080a516c20ae407a843f017e058c248812118120fccb5446658a0212ec0d389e10a6a1fc43e4843f0cc940a6b35851b098a140425d86f5034e1b3c0419029239a046c3459271028e14d43f890e5267a0592938cdeb0d6e26ca8fcc4c50a36140425d8c050d6e37ac29a868b0fe646fc8e6876913ae012c08288bf076e0c8caff51c18d9e0c8486d8501034e47048fc86cf099a49c408281a71886532c5c952858d9e13349388105034e4a14947d4cb133d4a160d389dca3f312ec5d38aff1926324434a91c38a6a45a4afd51c18252131429686c908be12c41de85010976069c61e92b70a6a1fc43e4960d1881461eb3887f0a1b7140425d81a72cd6436c18a8453174e301435b911d19224f7c08689d6a23b1bd428d84c527221a2c9ec50db8d9e0c84b3584bb0dea069c3648739088a18b4229850121b6323a653c5010dea302c3648739088a18b465390db818a50dc85dd3410a69337637a947d257e46848d64cd3834e311261bcc072a72276260dd35112ed2fae25d8bf32a7231325e8c353263d2d562d5928a96971adc9254b138d6e2fca588d447249527060d38c3c91bf18b446f48e18dea466a46fc2890cc522ce05096a891631414a66440582a610123f1c6f528fa18c23ebc3cf2cd11d368e6847d098243fa332d5dd13b518c688e873a8bfb160488544d9855e199222dc1a7138510be0d3845513c10dbe78a81d31e45069e217845b0e9a18c40a3845b085e12f4b35852711be0c9c1958315034e0dbc22a8b8b0fae2fac2218121069242c45e890bb0efa0efc26c87e286df0dbc5ef8b8b278e2faa1b7c147097a1bfc293836f17125ad4af493d7024242c485d877d09b21f8c1df945686df051c25e850510061fc43f990e5233a1f0c8588b91116222cc5a586b506a22c4c8bd872f014202ec3788b8326c217f458841a7862a0c9c03f8d87034e2f7c8c38b8a834f1bd41958327064612f4161919b034e2e245aa90b10c2a1ddc38e87eb0d164a8a0d3cf4306de37a419184bd079e27040d3815307a238dc7b18e6b2655237e318845b085e12f48b38cd319ba436c2258455183630dc5c588df11c2028a86dd16700fe051c86d916506ea046c24987ab237a200cb5796b5098a58a485650dba2ce051c1a895e91722141440193bd0ed61fc43f987fd020a30ac87287690f5a13141bd8143268e470a856d1912d4a0dd2734c0490231334e31891672cd6361c66e8cd3185a58b45c54cd3acd6361c1a6863122ce051c367916506ea046c3d287ab089a1da48de88032d5e3064262850f2c5d27060a388030fe21fcc872876902ce4704a5c474d8b52595c7b3463188b610bc25e966b19a618c4734874d215a112c18a96ab0886270409086b723fa209486d8a0313ee0efca9e50db8d6e47f4412919d21f21f24aee8a0ca15b287435a835123fa20948ce92da938327044db938d13711d36734807f097a0f3c2938a171446112c35a8351062a26f42218121140e0efca9e874d0f46209417d82f925461b740df868b0b4e26a443482db14220dcc6fe82a123f139a66c389cc8c63334c22d842f097a39a48568631062a26f2734c42f097a39a4318c631059939a666989a88b0b012c2c24cd199a20dd26acc2451e7d31664148376962701fc16180f5017e44acaa987f08e9b1ad43cf91e50e8a211ca9d453d8db22094589882e877316241dc41a783a23d9c62c820303ee3c54791802d046a0154034874d0e9e1e2c3c081a7214258f429e8d8899a7334c22d845502c20c54aec4cd399a63374b4e96ac99bb0c5422d4cd388b601fc21783cf2cd61b3c0b086f51bd20c54b0586b32052334c7b1804b0b0a4d9c92b871b0a360ed2669c4bd07a24a3c8954ccf8fe244aa62cc3752d322eea22ec12906cd116e217845d08b60f3c36785d31ece16a457b4af188ee4b948e6445b88aa117457a966b085e117462c88030fe2439485887fd0f5a46740a38ad715e2116c57e4af18dea1b242228af1077e4dfa62cc45d12e921061df912b0fe21f2489d445d9082051c21785af097a11725ddcbbb06e9210621783cf0d9e21042e985af1ecd2106420842f08aa16bc62c9627143931661a685af097a0aa4943969906f12f169b487aa977745949c087a696231ad458886dd09aa4daa588c6b5252922661a889d4908310bc2d784bd1082226244dc04903691e4e34a8792913359ac6c386f5085e16bc1e786cf11320c8436489cf139a0acc44d912b0c5a1ff43a087ad2c41226eb46912a8ecb1d940d648998dea3d9c8bb85d1275e15f478a833b06420afc3648f430e76074c1818f229083051c22ec34d05524a1a217d66b085e361c22a84510886117418a884102c231641b38d5917ea45bcb094841885e117418a966b0886114422a8d87089627d44f789e913d6) (q (ReplayFast.packedGroup 6 0x136626c89e08bab12f42938b81175658e45d644d188b6020c060966b00e214740d384c50baa10ec26845d5834e01c406084bd010659ac22d84c50a3a051c28285350fe21fd4872962b2cfd134625e8527136627844ed81210d6e16a41df86df26f61fd4268853288b70c5422d44d997622c4c659445b834e030404187d6885f0aac97842fb8a0a4db4a5c40c180e211244e04083889a01c60d3966b08b6020c25e8071193a361c22a8ca5193e110c35a8c99077e18ccab4938280e3020c03881a72cd6030417d8d8708aa553c221842f248632e4b0e8cb2885f0bec041966b1b0e110c0d384d9085e2eda26cc2fb034e11545d842fb8182116c03881a7175e277c6068cb10d6e1992060c08300e2069cb3580c105f6361c18a844309b21754109961d197117566598793161113665db8bb1085f4e345d542fb810601c422d81a7175e32ec65882138d2a1d82060c45b010601c40d38455175e277c658869524c616dc413929b062a2c1a041c1a70106114461e407188b6069cb35851b098a01c410980c1193a301c6c38455194a327c22183572c5632643e68847077e54c2060c21300e259ac0d384d905f6361c221842f0a1e1ddc4128827105a1fac8ce87c30baa0304369938d21f23022369d211181d03063e4954f097a247c48e8cc7195e1b4c2d483bf07e603023bbcd872a9e47f462346d38a4e304c90b8cae85f7136422d821300e259ac0d384c50a36277c65d8c0d028e58ac3bb88190d6e12f42d486dd104a1e6c090835302d60bec142829b2bc1084e038966b034e020c6c3845508a2325c6498c8d180a110c1ab86d3191d01c6b3581a708b6131428d8071042632746c38455194a327c22186b52c5632643e6884728c9084e0388315034e116c10984d9188a110c43488250f92235c46f85a9271a2c0c1ac82ab24d9237e655863926ad235e66395dd195d21a60d3845b062a01c426c8c45088612f443486b523d62c249c68b0290d31314038966b0a36084c0d3845b09b231142218cc7267232ba217c1a7085e279c9c689da878f0f1c25844d9834e116c1e9c45518890ede1989480842759ac28d8129098a01c41e784bd20060c540d3845b08be1b3c29686f51b0e1b24a8b8913160e277c2588c37028e0ef44348cbb0ba658ac3e688192bba13646548b6107920f1c1db882d0baa0f641e9806707324b2c8df80250d3a1a941fb90af0ac2190c10985ee876f2c1c262962b103213645b08777122612f41e7845f253647ac3458493237e473421883b7022a1604012954507ee13ec04d827305425784aea81cb02d60a6c14c8fd290d31bd4262851b10d101c618a966b034e020c6c3845508a2325c6498c8d0886323c1f98aff0b560aac038445b834e116c46b88df17d6301c9a18c9a97d7237c46b845b0a62020c0d385012aee302c25d85350fe2439495289dc91bf235c22d853101060f3c25d81a70a4e2ea45d68b810a02116409086b70a6a1fc43fa87e10fd60efc5d591fd088a585246bc45b0a62020c0d388d711be326c4ec8b13a19642a246fc1a70a62020c22d88d7097659ac28095770a6a1fd43f589dd11be32e435a91eb062a2c1246fc1470976140429a87f710361fd43f587f121ca55dc17786f50d92329c65985a90dba124c0b28163068a237c3a048d789762ea45d68501073614d43fa83150fd61efc56385af23e1116e2988083079e12ec0d3966b08b6235c60386b713b2141488e95391949235e22d81a70a02235c58981a717d52c4e25d89e7274e26ca46bc4bb0a0214c40418535034e59ac22d87f50fd61fc48728cd3028e235cb3f85a916261b7246bd66b034e14c4041845b0976140429a87f519a61bd428d8c1b00fe1fac3f987690fe21f2426283cf05864e4434584452546302446c88d7077e0fcc9b996752d51334e37a87eb098a146c1e784bb13664a8c345939098371fd43f587f30ed213141e784bb2cfa334c34591bf239a10c40258105076e15248518c1b1ad322fc1918f4a9837306c4d94cd3a5364a8c56c445bacd614c404184bb034e0c5422d8cd3194a2c044ec86b50b5e141479c4cd38a02069c29880832cd6146c18a845b19a61ad425d85350fea1facb3c86dc99a712ec28085350fea1fac58785af0dba123c669445b8a361314094845f097614b4364951709620ef461b8cd313b2141422d4cd38976140422dc53508b61fd261bc6f5098a146c1e785a90b5e225c5848869a3024e4222dc4c50dbd020e0d38c450106069c25d89c119a630dc669845b0976069c2808d691b5a14d43f987f50b6e1fac93188692a72302a6b4c50108b6334c22981a72a9e12ec4f085350fea1fac6f58d6890d3553c4348cb89ad314d43f8919d176e43e45c04cd388b6133404084bb034e04a40a1810519a632945d48c9b0d6a4fa2669c31508b6020425d81a70a02114c94285351ad21fcc2db9263197232ccb128b04986f30dc652445b99a6116a6d6cbb72a722e0222dc1a717d6116a669c1a7062a334c6528b0113b21ad42828f5b08a6327a669c081099a04a40a181052cd6494428d9651062a06ec25d81a70a02114c66985351bd23c543f987f50ed21fac45f8d6905ca1b6436b86b503c62c3a6b4cbb7176258945634cd38a0212ec4f3968b0d6a3ce2648c5012b0d020e0418cd28ccb12dc08693de8107069c04180811879) (ReplayFast.packedGroup 6 0x551426680b70166449418d83130142114422f8449162210fc2298a4b149b2a544b38aaf14a22acc51c83351435292e36d85010a0a140c50046db949a292c5198a5f15361b6c54b4a4d97a2299c1f98a61149a2a7c51a86db8d6e1a442d586da97a312ec5358ab9270628fa533c4bb28ee1fcc3fa87c30fd6101c2fa8a672cf6294a201c4cd0102062496583a92a8a02dc0599125063610bc15d844908052e2e990815c970b1414a5c8b838ed21fcc29b493b968a2c845948b3f167214349b5440383120c4c18d8077020a028422f8081099a2c4449d83ab2b5a072421f84e30a5216649bb91bf1a460e6420143ab824e02041d54403968a2b4c5908b29130a2ce42868335080622fa588c52f01922a8ead692589277049c189831b08be020426690bd0756543cad643ab81ae24ea1d4c18901024b2c15d8449099a114c07a8451087e4dcc18d83ab07520df4a2a8aa314f60c4c5ff808103120aec21f845101ea02fc2298449024242ea551c4cd25960c6c1d48323062602fc0d38aa295cf4dbc13943a9981e025c892842f04f2178c31083a92b2a451c1f8442f886206ec2be83f0834f444c5888b83170a4bcc6128ae7034e12442174b8582424e44502814724952e0e61a8d1902424e42588cb83170a1adc0909391140a051c5884b85937a0cd45c54b8397a230b497984bb0a06124c29a93d90fe21a443e48b852bba2e0a5e8c121272228140a38335179e2f445e35113a6fe4bcc35b9391140a051c588911324970d4c98f4b11966e0d4c5885113a2262c745e88b24a2271adc93e8bc70d22492c88995faa4fb17d450d8bcf0556557a50dc6912d11281650d89a7142e28144fd927d13014e46983938189764e045008a21130e4e0eb3b9476a70312ec35b85032c7614d434887f5135225c43f58b54a5e730b425d9307137225cc4db89bd137e18dc2d583f30bea4bca616cc3118422e2460c8c2d15c649f634886370bea16ac93e537f823612440908143020a4e046108c2d26fe2b8a9c0d3bd137225cc4de937f8b5610ba1d5c081099a0eac801811708f6565c24f537b8d2258ea98fcd1919f64c7c672530789764bea85dcbff06a642ec6818a2519da34740a3931ea17731ec4e885031a812a8e9838aa314a64dec55c4aa3a6fe42ec551537fa6f6291a85dcab312da2a6c25d8505217655729bdc6b70d2258ec53b530794be29845228a6714d6557498395569a83051c6a053738102062415d80f524a2146cb288339063606eca0b536f9a4a56bc29c536d810213341f8845301ae17342cc9258a6d70fcc2fa93cb0a6d4d8eacc827503694d8635a86b717210bc61788f60a2d312ec2d4853322d21b529adc17f024a1af48ea42f19e460bc47a65347833259640dd5085a0963fbc0ed81d903a6421470a8fbd268700fc9a0c57d03754cfe02495d2a67b2e240e08ace9bdb119422f8118977f566c6f685af177d4ce626281172ad94cd634182d0a473146ca3e92390e354c4e02992f1805201aa956d417009256640dd82750a8e3d2604b821c97d73d245f55295890612441ec528f923a369a942c7c9233a109289bc105226d49c631f934aa4db004c0e546a98d5e544c354525584a2472416a801b2a95491e0f094a89e93491c7a48235046e39c27a4d2471cc609047a452478486091411c8e5c97d7491c5f58e3b048e3d225f5c23d17d5491e7cd8e4504763eba8dbc6f5236d1d0e2f58216821f1d0c08752438a0214da911c5230a024d6a90bc51b0dea1c6a908c45f08c61aba8fcc34f25b546ce1b291d8890b0d1c8d9441f890a107c3f247418d921d02212c427084a123c98951f18d9208742f58738a3b304940c08178a3030c0c8c051c9801a002c12882190aae0b528e0c0290ac60ffc8d5c3d1074146060f481c6a2ff0b3c16880150aa2073a8a8d22723314476240917ea1b70d441ba50cb8bc644ca814c5050a693f4e1b1915e9eb746bc1cf4779989a18cc623445b8ef2116c3e7847f084d3d2e28185369be31a8c2618df09c7f559ca6b4deb89664fba236c4b508d901de26680769bd317b4ad34dada0924952682c4bd26c533de28d93908e1314443844cd38a0654ba663d4b7293d32e625b93ce996712d49564ca7a66a1cfa64dc69718e530de1ac8635186d325e2cf915099270d241a88c2a984734149878c22991f4c3c8e44167818a059a646c4df27661e9261bc7f1183743948ce872d0e5e137ca8e448d86a21e8c3d5882b233a46f49fb848c982f1bbc19491d8982716b4a954c0f84ea56641374beb847e38fa5d6c6972ccd2c0e8d58536875b50141d681bc93830e5c1c9841a923f1bbc383491d88ca118c169491387a254aa46fc5f70e0d235e5c1916b182d21a62cd86cc905b0d3492348198bf6101a3ebc3f5013d1e4e23093a48eef08bc8044761ac4633da36fc59d0c911b4e37a87390c7e18f4296845f098a4afc25880170799199623186ac82d312ec1a48121105605a416645d5aaea30a434a8b8e89b31f2487284df09b64cfa1d7c3af08ed13463d9880482cf1ce439d862d068a116c0b384d709ba14d49a0842488b71de487287cf0fe251ea0d3cae70b5630d2060c69524c6488c36b40838a0a4dba038c071034e112c62284d108b6020c0608071034e136421d85a90baa199458992770d6e302a332c4bd0a4e27744d9963913b5))))) (q (q (q (ReplayFast.packedGroup 6 0x2d145918b3315aa50549f0449f8a0a1d2c20194cb09762cd49198b32884702042668189028603f402482bb016e002cac9826e875744640e6859907e10bc618982f10a724dbc2bb914709ca118c27895950d5a0ce438f42f1930a25cc4b8897f27ba25ea07ec31302ae020415d8449099a03f42e082f10756186c2fe95990c220fc4250911926de11fa1d5c2f101fa151c0c48081099a055c0a181050626114c15d8449075627446c289ca8757108c1d58a2488470eac9c089be87571b6cac0879e85e302040c48157075221ac266814301fa151c2e081190bc20aec224843f00360fe42a28313002a073408285df0a5a1db422982f10a72560436d8423093d0bc60408189057611240ab80fd099a10fc2a381430232006c1fc83a910d617842ef852d0eda03ec2328105062614c417895810db6147c27d83ab0dda028407a80bf0e661f1438947338a0a14840a385370fe21fcc87281630912124c09087e515ca235c1f98ade85e302040c482bb0892055c07e85c1099a10fc2a381430232006c1fc83a910d617842ef852d0eda15141898015039a03ec232854921460414298879f0a3e1aac2c58f6907ba1ccc1c783230f8a4ef41788ae48f8b28fc51d85f514651e7e19c94348edb151418984cd0286046400a81cd01f6119428285492146041429885f10c3656642bf861126de147c27d86ed0e2614dc3f9874b0ed235a23a5cad5159a222c5694713947e42f44458a368bbf06241898081099a050c0ab8119002a006c28282bb089204142ef84bb0e26108c17d47138eda114c38985ab0e951db65748a3714664f84515474b954e532c52945df81fa15140c48313010213340a18157023200540e685c10576112408285df017e03d40508b8514f5177e2828081087e0c4c2ef81470a6e1fc48728c2309b2058c2448121244630722f0c0fb057651540b9837d01ae4ab22efc4cd15322a8485e8aa907e614e4854842f0fe20ef49c545c183120c4c04084cd028603f42a485470a8a0aec2248157087e15f42e085770af2046400a801b039a0fe42ef83e10bc11c4e533936114ce532c9ed449f893e14143898d1519c633d49b58d0e8bc313340a180fb08ca169c18984b10b2a1b6cb5985e08db70ce438e45e188ca12c435983130a62147c23f873328960e3c191850514ce42f456995251661177e2968d250c8a177c6ce8dc91b9a371c32a8b2e8bbf13b427183390e4503f60c48313010213340a18157057611249fc81bb01fa15441e186ad07e2169c2cc85e10db64fc42968d25130a177c27f850116351b6e23281188bc316642d383130aa2428c282811908ca4fc4297852d1a4a177c5698b31217a3694a9245df95d2299a07ec18903760204266814302ae10fc08c8015003603f419c837d2896114c0c480810576112418981cd099a050c08285cd0a720eac211c0a12d61100e59f8b211652405c5a343ab862611fc29886da81fb06241898081099a050c0ab8119002a073407e80fb08ca006c0dd82bb08924fe421f810510d60ea41d580a1084609c42ef8b69215e18542e6936f07e2035c25584a702e6100a2efc18903760aec2118271010213340a18157023203ec22493f908ca14c428f84530b9a18841f885e10bbe129c27d44238312020422484cd0286055c9fc81190036119407d80fd07560c4c00a81cd037610fc22984228e2712cc17d8a7a8847096c050818901020aec22484cd0286055c9fc8105062621ac29883a90b9a14e41f880d70956129c0b9842308fe1b6e49d849f8a0a1b6c0a3882088ff25cc9c0898488472da420186ad0e39100e18985570d120fe434584fb09fa100c211880b1661108e25d93d90d6e0bec516440392e62614ae1897e875706ec04082bb0892133421f886b0752114c13c8c0f0b9a178c1f883f90ac2188425584a70dee1a2438984fa8753055c0c48081089213342a68555001e008418d910b075204640a143a9810224a424f4157831202040ab831b0332066cb59889282af055c18d886a82d753bc0d4415783120204965845f0576112426683a9016e02ccaa2912500ee0c6c189842f02ae0ce4928851b26da179c201825b075601740b5440384e21c8c37c821c82d756b4a72808c82af02040c492cb0752551421f8313063601dc08280a108a211242018a4b14c2055c2298a0482af0624040844925960ea4050954500ee041418d8313087e100c5258a6108a2051c0ab847f0eda1f140b5874b066a2f3c5678423178d1d2e0c480810892114496583a90142551403b810506360c4c21f8403149629840a3876d02ae11fc67d8b3b19ca108e1f98b4b018a1e7c3a584228f8b143c2888ce482d70624040844908a20ea405092cb2a8a01dc0828313087e0c6c2018a4b14c2051c3b6815d0ece43943cd816a8edb30c45c48c190a222a5419a8b8a82d704841a9816b169653620abc189010211241d480a12596551403b81050626100c525831b087e29840c4831308a2020415d844902ae30645e38ce502421a4419a8511238a4a8a0abc147031210fc1898077020a0284228850f02ae1d9c3b690e50f8a481c54acc2107e6101c22990be94c312ec17d8a610a0212ec54a89bf1372266c06283f30d2214d4b1d87f1091e4e2a54ac4532701299e25d8f3894c328044d189b714bf1a44b434a4b880602040c492cb0752) (ReplayFast.packedGroup 6 0x3cfa7d7ce291c66089c7134fa9831601c27d0c159004a05140934c59828e0cbc2828c589f0b06048624c1b86a2306a7a0c32706ed3cee2ba83a3272a06a2763cec708d93ce602694729e430ce4a174f13a5de12c2459c3bf07e622cc79d49b9937242a2777c6bd24d1212635c8ee48fcf12ec77787e70f921f3c3f888492cc53bbe25d86b509b6134c9dd4ee98d6a3b9629986390fe21f248ce9314854b0a941bd4ec78faa1f249ab4ec5a56a1c1a653d42b194d3a3e28d84fa99a7051c6694e87890214d271ec18b22f136de92f88029b4b0aa41b84525824a05f48c28525244136561b28f4e9b1315ec3754d69864e5492691c51d0c3e4d3a68cc5872b6d34562b391aa87c7129c24d84ad09424fc410583e30b9d343e2d786b514cd33ee83f901d19eb0a4c7f54c9b8d6a326a343c91d21461a1c27d4ce3a81609bc5b04c9b8d2a4cb2646d0eb0bc6525a61ac14722c530b65d08aa99936321a466caa91199309623182d4984708242e94c218d2e338a5e8caa914a923365e88a56915b22b44664aa998422aec34b8aa898431a4434a8aaa983b0d341a38a5a98330f44a594bd18d1e293a5e7c52d2a052f1634b8b4492a7254c7824b8b848a15bc6ca4b7784663e024a9cf25045638a249cd54d199232d434b8bb2919b24e4466869712a52d2eab78d1d17ce1a5c68746df8962179436f4b35825204941b14b3386a2051c377832f23222cc62499164965f1d0ca4c87389653173c2e686c122792c86590940f28023ffa590cf931f5e089c7c249bd8cde26f258dc14b02e52c4637a95ba95cf07fc8f64aaf80e6020409a93869543142c93a4a9f899e1af4092852f030248ac27284e909d612c49a4805f02e52a6e193850522b52a5609f813309611dfe0168d890efe4282530c25d29291f963f295ac949b15bc12294a8891f1f248ce913b091e1ca246fc511066e237a01ec03d0231292e6db95ad1fdd28de1be8387209528d6377918c946712ec9004a2d978a0dda515c48126d1281635c834b215927e603181ca937b45cc37d934893771ff43d6848493734a143f8448d8f461234414919d09024c424bfc6351835256e83e8fb3045a407249dc3511836475a3bdc77b25a524a68608af08e7f1af439f48d78b324412445c21f042921ae33b93f30ba5208616e82e11e251f9618391168f9744640e6806109611f160a3879c85cb0b947a08f211d1d0b96172828d05363c62172ce8b050e3a1a16bc7e50f8a1f2c17282d71dd11f963f288211f620b847d0482185b20b9c7d447e59d8a3b1c16d8ece8f971f1477282df1ddd1f1617482e305ba416a3cfd4912956091c1188e3887d71954a7141ab8dd20fac2e940378ae60ba401b81aa82d700bc0b5806a8edb3d647b0837f1e851d2e09787410e6713e40bd4713831648aa36dc357201918461af82a28a4b036c243c14902e505462fa83f30a2218cc3778525077e439c99387cb090e1f0c8c487e5080e054438345e1831a48aa093c12702fa03240b945df89ae32322e0c6b92b69147e37a80990e71127e17e82ce88ff07540ef8fe0885f3af416e8f4c87570eac2178ed105b23eaa217c2e305ae3baa1d5cfb31de20b7482e43a99c220f4483941578cae196484d404f809e03f42288b9c809f114407e844918ba0624027815707520c6c435842f020a03f418983aa885f020426680770286048caa243ab88a231ec5fd93dd18dd069ea8c87de809f0c6c07e845115ea062415d804f06720e3c040818905760c6c189845301ea013c1d58339034e0daa1d5c339099a1bd4add92ad298237fc1d54423859e46ec07f814287570fc42188538834f0aec0c4808101ea4ab494e404f8102062415d845101ea114c18d886b062603f41d48449099a069c94e80771bfe050c0918af5009e10bc00596b0809f013c178c1c70a71013e1f282f1009e4ec413941a78102062415d845101ea114c18d886b062603f41d48157089213340828131034e032406383ab255a0df4a2a94a7009213cc2118ae7165a2b8c58e8b3927ba2b3a211c6ab04b2087432685470a9e173429c8b371672504c5bb41a788a203f463d845108a60c6c07e8449149a02040c482bb08a2114c07a831b087e02fc1898449099a069a1d5c1cd2b8a0eaa178d595228d03f618d83a902ae062404082bb10d603f409181272a8a03d417884bb0312020415d844902ae0ea443580fd024e048caa2847f087e03d405f84530252049408d85350fe21fcc3fa879b0f9216dc3f5849f08464c1c9318a530a3e2d54522451f817e28ccaae8a34884712ec211896912ae2d544ad44238846260c5a589bc8847108c4dc95dd136d108e25d8422893f12ec24f9307142225fc5aa89ba893f28dc5318b55154d11fe27f85010a0a27e2211cb5512e9100e34b942c85e302fc092811b14f631cc4e884b325f503f60ab818901020aec22484cd02860c4c07e8009001602dc024804b08a610fc1d582f104f209cc19c837d010213340c48143020a0c4c10e864d0a8e153c2f585cd0e7a14e423f85050846100cac78b4488472bcc6c294cb15a90bc62668081031203f40a182bb016e114c024800b08920bc48a3854f2b2a0ce471e42f1810213340c4814301fa012c1f884ab062600241d58049057614e42248157020a02dc229843f05e217c4005842306725ac48ea849f2b1e)) (q (ReplayFast.packedGroup 6 0x24f61c9893d286625528acc393128e50cc49a512d87260044011801f003217cca198878a2330d848af50bfa9aa5442795c5131fe51e4e37a87929cbf08149a14e538d8214bc09795489ac70d646b14e0989e213b42584dcf89c613949f84d7f897249825dccbb9046e08ac8004bb99cbe08847294b7d89d638225b6c637195d2d9ea37934096cb146c8df4b638aca0f445dc4b57898e1baa3e7c2491c2d1eee1009580892b1a5c6f543d596ae0e4ca1941c38a460efc22c85070736070c3f084950f861eec3e783d496af130c6e748a7a8a206ea3a2cacd1e550bce18e8b5708a6060c5b28ac103822dbc35b8b5705de14bc5a68b63088a4d4425e8b67104a20bc29183bf0f362db4179921916e60d7ca138a4a85e7229c177834505e62b346bf874496db229c17782f5068a512c56682cf1fc92d760e08ff696af2b045b281c10dfe2d5c1a08feb131a0cd45a64b57863a04945b286ff03064614177819b159a375c88c912d039253040e38d4322fe0d7c1be854526ee05cc00480f516fa06e427b80bd23ce2dbc219844916ba2d5c85f8b4e96cb2dc4799861116e62d9418e8ac116d62dbc25d8b6d2b522d525b2cb731e662dac1aa86b9088a2d9c648844d16c944867998b6aa22f18cc24749b98c6626e2744c2ad1d11439e35c8355192142fe8fe88250f9246747b28b6696fb1ae435b8b7ca0b755ac3304f65877e18cca31930a99670efc6594f398b523d92799cb711e5f145c3894f2d8856192a793c00b03790dee193837a9e4b16bc8fa91ea99731a5435b8cb89e1b306c8cb4f03828e0c9c8b2491f8bea1bbc48f8633091e20d2759c12506ca05d2745c4b70d1e581a744d2270e5922ce2fa909a87ab0f5403388b28e631ae41aa87309c6b0d84ac54e318fc21f54b0b4e2f8a2a1782716c5dd2b9a4cea713d46f280901be25a839b077e01ba712c147117e45640b241f983f2537a70fc4e90bdd34560178d149bc314b4a7295ad09e24d226efc2c5071d375e18194e49b9f50cc350851b1cd64c0a5dec1c929ca1b1c8da4acd839253040e385530012514a3c9c01f004605343c947b38d6e1eca3e8c5510ba11ece08687b287070e0c15147b9a90a522c38e47b38a16521a1dcc51b0dea5162165c5770cce188a0c9c40f25ad00ae0c9802b0466089c11890e70be2087c16590bf1ea23cdc0fd90ee85973c541658e2f0fa243ba165d39d220e16247864193805608cc11390e7043e064c1658f15077238a48c68f3c877307ec57391071c610b2e0c9802b0466089c873821f05960f441dc87b3220e06d401f8dce8f6707ec1008de287733c140758e22875b13148df42cb832600ac119822721ce0eb41658f05220e38a2165c3ad032600ac5668233043e441c1dc8e2d06fe0b1c3d98e250b220a4470f80d91b9e00bc0ee82ca8f670ee4716878b1c3e0a643388e348f170c0ca6043b9851e0a5c14a8e251c6a52d470f43ad805608cc87383b9005e1e2c1d68e2301c637721d6c78b0f6608cc11381fd05220eb23c5c233044e3c146f181eb0f160a4478c43b98056089c87383b90b221ee40fd90e7077216440f78f00877300ac11390e707721ee40fd8acda1ce3c523dccf0503d23c623d9c7b31bbe079c6ee47b383e207f4780478b9c52034474543b983a200ac119822721ce0a4416583ad1e8607f478a43ad9bc6373c06a8dd685970154a1d80550ada16cc2fc806d1a29064e01582311eb100ae87385f1043e3c0c015905b1e52011411e8f2503f606d2015c7b31e5a15b41d690e71e0617c410f87b9032608040fd82031bc23ec47928f2f00563ebc1dc911683273ccc2b683cf036a441c0db8009001a012401f8e270a8a15242be8eb31bc20ffc797846917721ec43c5872503263ccc56681dd1e2e073417782ff05963c9a566cacb23962b321dcc8051d6601141dc4bb9807244823d9d0e71e061056026821f24fd0eb68738f03075a07ec20a43b98f660ee220ac3ad21ce3c0c10f841515ce3cba20ad0e71e06087c44d8e891bc2439c781821f21de3cb41e88eb32942389c1ff91c10f621e2c0da800d291606dc799854908d210540c9c2e11e4e0b4c17782ff1e2e01542c881dd032510565de8bb90a323ce21d6d0e71e0617c410f8fb11f5e01140da821f21ce3c0c2f88fb11f5e011479294051e6615ac7448de1075a1e542be85891e5e3cb48d583b9805e0f441d18d1508ce0fec08c801b22950eb610f90e71e0617c47d88faf008a3a246f08eb300563cb487f83b9082a0eb2015c21f21ce3c0c2f88fb11f5e011479294051e6615ac01591ab8f6e202488b518d8afa4e7288bc1d103d2080c78b8f2f0b220f4432c85b2805700ac10f90e71e0617c47d88faf008a5014799856b22420f441018f2e9d13439c78185f1222e3ec47928faf22c607ac78b828501a23a228b1c21f227b00fc0da5117a1ce3c0c889c21f2929442e0f991f6a1cf08b479a47b9843e522c2c3939d21ce07ec7d8406d8f721d5403650e783f63eba82dd05b1c56389c1188e32a17f3c0c78882311e113d8e2348f629c2f00fc70b50bd80824e3a85dcf3504563c52851c4ab0dd5417682e8f0304823ca282ec22f04563c2282dd05b1e6208bc7aa505b848e08cc7945017a02e389c1108e22a02f08dc1128f02a01b38dc7a182251e693ec67d8823f04663c927d8cf31044a) (q (ReplayFast.packedGroup 6 0x39147ff8e4d046239727ffc24704663ffa722ce63200a08bc81e4e399c7208dc11f82251f1538e671c8e450442395271cc227047238e28c3d0ff1a3246fa8a7c57f242144a62a285470c8d443e7fd909903ba387285fc4b52435405e1b195f106d136262bc86ac8d8b1b14894430b861645fa4a9d01712a50ece1d993751b11424628184bb233e4c325c5c3d1074512361a8848c891700cc5c5441f8916107a7f9c18328f13d6e1288d2e80df141c0374f3b80763cea597c6c9165d394e7298f5a9fbf08dc9234f878a023e1a1d2c57507493f0612a910e96af1af45ab42cb8bba0b2a7bcc2fd05a13d960fb94f68d1b1bfc3464f399ef203f2795c44301f91eee01f87ba9dff097ca8a48cb84da232a04ec09d2bf137c628c8df09d33111407e4e8b886e03f2729c43901f938c6882854f226536b607e8dac99ef131467b48198a1a20626ccc4bd23d5170609085c09a83141c97b46178176185a64dc3512c310e9601d83a4984304f41074b858a0a465a51ad35d0f5525560928951a006515249ac1211c4924b61019580925715bc8504101820243a2492d14f0bc9241e11c823f1c4523fe16e82e11f990ebe28c83ae91e74e4c82c48f183ae074c82848bb9dfe3b420bbd53702ed22a64549537117523be3488c2091c715bca5748bb917622a40bbc1770296085245dc8a906fe54dca4c82e4915322a4326944f033a002c00f837d28a522ce1be944a9153092c7a18f23050e3daa44fc9710382266a440c54925811f361a78a348c8b041494e449d818a58d2247c935128d109e25b84590a460efc718435b893a46d207ec42711f603f41ad8fa9091d109e07e88ed06b623cc42e8505018a0d346a040fd81fa109c22988ee884f03f4247842711f612ec1ad88f3059a1fc422687c92c6e23c2213c48f0d9e15742a595292936063447b89070d4e507a07ec48f01fa062432240fd90ba114424788fb06b6109c0828b850d9e112407e88f1014a22a2213c189091e109c47d84bb06b623fc42e90290fe21f24479864508925774478464591fe1b3c47795c72839109e1c98d9911ee123c367855d0a96526c48386a724950d6e4408125084e14bc24786cf0ab215742a588fb09920604aa486b306b623b4322916d286221744838f2b0a220cbc47b86a727863a2c25b868f020a50849ac922909d614540b988f101a20ffc741464588aa23cc48588ff0c6615642a98645091e06043e648958a16043464d47cd91fe1b3c22888ef2b8e3ce2368c7cd108e3d921adc52f09920604367835b09d61782213c8810a5e123c367855d0aa61b440928895084e23bc2669549113e0c4c366489f891e1b3c0bf852f112a109c47784cd06b6217428284eb0c22241c7f988f70d1e4f6244ac17f024a14bc24786b30d6a5524a13890a884f123c479885d077e05fc09284bb0a0a14d477287f112161f241af8179017e109c467863724ea23c2368c88111e6123c47688951216217440187f50fd61fcc2db84bb0da24a8c46a920111ee498c45d46d191e6123c47688951216217440187f50fd6049425d852f0da21b7435986b72a92235426288f70d1e4af448346d18d160e4c36888bb0d2245ac48388f70a360eb244ac85d0d6a200c3f8919d109718e41a7872e891f123c440890310960c74476484b9f8214a4481951111aa00642a981cf003e123c067834906da240c47980c506c63a640e0831f1129123e2478903109623ec225889f116623b40c291790a96156422584550c4223cc1c98553264a19144a8895508a2249431b85f5212122ce4969325121d227e225845511e615642a987270c8a23c422a818522f2152c2ac844b0c4218e447f88b3120d212e247890311e615642a9884b0e4e24ac85f8fc108aa19142638e5322f2115431c889f11c6239442c850d065e247a44fc0190aa6131c72981cf06961ae422a872706da46cc18f80bf1fbe483c44f4fdf855207040708fdea17f06147e0c48f11f524ae495818511f524ae47d84c722f2112c729892b11b64774432484b9096123c48188fb11e2252e28a818521a9212e481918d07f6123c48188f30ab2154c2a5894b08aa06144a8864522f2255431086371165123e481884b091e4634485448f920642fc47888f30e4e0e4c00885590046154c31c848f1f8250cc47b88bb108223bc229885d02321914930484ba17e23c442588ff11e6140444091870a6d212e44088f3217e114c47888ef097251dc3f887c92c6d123e28083f31096123c39487f11d0d42fe85f8902a4fb1ae4a3252698c661ae439450bf8a6223cc22488ef077e12e442e9159063a23b429a87f121ca1f248ce90bf11aa42c4440918d121649a493ac44d11fd49a61a59530a4c3043477e525f818a3a423c9c52d0f25492e347818d1ed924d634789348f2718443c9435b86b6253e1af94a686b70d6c9254937926e1a3c4a74925830a112c8628924a4970494ae45233a03a410c113907ca43314647f9520188c20e542628bcea3ef131428d8476a3eb1a3c4884dfd9b32501c6fe474b86c21d2a8ebc70523124a7a399c361226a04bc3994f8789664bf2720c4b924111e7ea8d879e97732ee47ca8f87044a39028cbd34d271145668cb886f0a22142c8ac51978a06465a8eac4f90e35471635e9608a3830db47e951ab85660dca8cbc50509fe44b28c6c1250e15) (ReplayFast.packedGroup 6 0x1c1447686fb11d612fc62391730d7a2e4c37a833d0e7e3a8437e84f109d214b48e58c430986473437585610e12041418f92f715d61aa475a8a95027a168c07985388e1320c438284bf188e23b437d88eb22e613a439f8ea11726472c62184c30d7a4734375868b235a0cd42888773187e20cc38487f30a6a12e42298c3c906717c42fd96730cf11dce4188705097e11346234705863a1dcc39f8ea10e0a237c34883350a2213e4274894f0bc229dc0a3900f106631ba807c4f9129e13a42f08a770df61bd498f81050626403c5fd48df89d2178463d47738e7e3a84382833511be0c7499686fb0dea13a49248147263e041445f83130ece1dcc5ff524989f2253c53d48df8e0a3a8439f86ed247e237c8e5c6972305237e18e8c728e0b1cfc75086f5063a2e8438286ab17361a3c0c48f6c8e0b13e44a78a4709d217845ce81471742200c3fa87eb0fe61314924833706260c6c5a68b7f158a013c9a88b94897f12fc41888df172512fe750873f10620cd438288df097e310c8e595251889472e2748712897f20c439f8ea1097e1c1446f84cf066a13a438991caa64f0f0c54a51cb828e311492487f31e951c169b08705264e472c53b5327a64e4d86382883109d229bc9148c44a39b4b0435186ea8e0b1cfc7508335097e144441886f50dda13a446f833d1eb2133c29b87f323121c143458697239a310a939c28f1e45472e9ad84be91bf0c7425f453b83823fac1c38fe0897f1cfc750851110621bec37a86ed09d2237c6248b930d220cd4382883d0ede1f749318c43239629bc25f923f188912fe25f818109d214ea8e5cb93066a14440a3927291bf1cfc750851109f213d437684e923962e849938b9d0a4212ec4a78a47028e40a43f985b72312237c5a6936117361a3c23583fd0e020e645cb85f10176106a9b0cba1097640a437687f32312237c5a69361009e2e529b0c4bb205213143fa84e92c554d769038b7ea69f0c6c56251cb8e7e3a8428886fb0dea13e437684e9066a472c4a785e118f629dc34881470e0a20f43b787dd24c631bc939d273263d4cb6376923ea3971bec37a84f90dda13a44a7932d23954d3653d952518e5472e19a85110dda1c14383868b0d222aa42fa8a7b098a317c0a3924923961fcc2998c54a65b0cd441e876f247e29eca9288bf18e6041498f4ea1933a1cfc750932d139a4d0e9a1831d13a14d0e52f831313614cb6750932789d2178297bc6fb25ed4bee1c490709d4320c44e1473f8dea274c27c873f129e3a8239fc6f50e7e20c462586f509d2178463e473f8dea1cfc53e52c18af615e48df473fa5823a8418993270dea30041a986f50e7e4bea993c6f5068a0d7418e92fb828e321c60084bb25a643943f89028a5833a8418e8ea10dea0c4c60086f50e6a3a8427c94a714fa321c0a386b70f3a0c6c57d52458d2a321a750c8310dea312a418c6f510623a845d15139a48a1c1a750d1391062591437a836d067a45d493f83631e9e20c4b2286f506da0cf489c917524fe0d8c37e92fb1d4203cc81c527f82fa3d628d8c36320e145d61a38b7ea27344e418c8831174144e627c913926660c6441896450dea1bec37684e9030204dc98f8b9d2c8645d289cc31910620db437d86f50dda13a45d08a471f5259145d0899d148e2e749de9175020a1a3c98f8b9a9b1f0d345234a0f85363faa418c6f506da0cf48d88831026e1bec18c82d1141e1bd4274831f0d520eaa507c4cf0d7a1bec37e84f10a5a1bac099870b24fd20c696083290dea0db419e883108ce1a5c6c74831906246c437a86fb09d2283a6c7c6ab2101283e09b931f18e520c68d8883125820ca437a86fb0dda13a46c7869106ea1e948c495610a12144409b813f2272283a990d221028546c696086f506da0cf48d8522b8b3a0f32418c83125821bd41b6833d0df613a4915813726424c9c98f86ab2659283e4b28a13030245d4507532d86524202993c31910614c8618c86910df604dc37a84e9263e2aa2915c34d10620c6427c93332582257428884f926661bb42748a7b2ac220f48de8803245629da98fc4c522714c56092818102e94c4602e945a90630d1c4185303a6a63faa418c34d068a4b044d88a5b0a221bec19486fd09f21bb4274812502ea06045fd8831247e2fe45ff84c50d7a382498191cd826e4732981c8d311aa1a2c35187050ac220f41e191bd0a662fd2924c5110dda13a43b4918902b2492438246a98862161c354527f8dca4fc416b819924fd4bce0249340a5830db4979930306c60d1437a833d0dea4b02981d2f306da1bd419e956525fa41c2960d56525814bf61a68a7c9d4341bc140828d1d414bee39a9070a5ef0c6416852f382fa1bd4ab295e29d433a847a49014a5831bf483883030e6a3fac83f8cfb0536087404b8ea8984b11946124a2b86ea464451587aa85ef0bdc5b952b58caa175c1ff85fea53f07a46eb5285843e526293fc57d0ac149d61289498a4c3167c0e5924780261932880c5630bfd16ce0f594e08157440405545418f6e204440485410b65486e10193409cd3117c2328e688bfb01042fe520f81e2039413944618b2611828f5c46308be15e437286ac96f31a5c3488b78a3bb2d643478b5288c3118c2308577272d467e33585dd0c91465e029806aa29f07c4a6f503d8e2a453a7ffc4972b1139761118e709c8b)))) (q (q (ReplayFast.packedGroup 6 0xc6c0c494850eea208418d948503123b6445282211dbe22ce1749034914b521478342f7894a181c19c831b290a0bdc1be82a3114a0c6c16288b29043208475782df1d7522ce10b92fb1771229619c831b094a521417b87750c0e184c8a088a50346254c4598d471aca0b846b849539ace35241708d7291670bdc19c831b058a062425294850c0e1c4438c8fb112a5229617b84a506720c6c1628189290a3b6c4a942f7894a0ce418d82c50312114c56087d1123a22941be82d1059e22cc1518551002a073417b491d8672184c30391410e2233dcb088b5116a62d3c18e908f16b1229616284530fa20ce42528e9906360624a42837d0546580c7cd812528960bcc8c29257114a48847c144a586360ce41628189094a19e4189891d21c634bca728fd0923b0c4c16284a50cf2113418d833906fa0a8c48e910701ca412ca7685391f0638cc560491d858a062419c84a50cf20c4c1be82a3088a0c6c48e80f526a63b049c18b769d830b1456093830a71247609a80790282036c0da817916ee2d347cd891d05a24cd434285511dae2aba252c31308a6129419c831b063a548c10b44a5858a062419c831b23da114c3e88fdd0eea111407e844d063a2ddc7fe8dd32712035c0728dff094a0df4719940329f23b0492c8ecd05c23e3438787170af242942e880252032131497c4fdd9db64cd48088b768fa30ce418d91ed06fa0c741518177169a3e6c16885490fa13e6e5b9960282ef06240bb8f9a96e72dcc5af48b391660b3a732cf6d05d23af272bce571cca08ac7db4e659f6e0b7c1108e649caf3edc16f8e57046e0b7c8034e5b9cb65232760c2dd1d820a3c1108fdc8c1f183c309943323c6012c963938ea4af53046a180f4a023495c1684f838a724bea76ccf8320220ba476c5257859e1bdc00d800d24ae02f29c5cdf116d14d7eac294050e39412e00480130179164602a8591287938661628ac12096386482881e301ca382a70cc1e103be039470c504b858a3f147cf81e501ca37d2340c70d0d0219e42ce859b1c11408e1fc8ffe8eef394482187771ccd3946728901d047639627cdd4f9050640247f0828f20950a0e1418fef04fa3f52141c27b0506408a7c5d57f1f1657b48214f8ba78a088c7cf4b2196424d7c7cd8223047a3e2a7cdcf9b04623e029afcb21281e090caa850bf8122450c8678720a147567c53b50198aa216e4356449b8936428a7ebd3d503713f464838f669f9f18b454988411539141e28390be9ee350d47a482530f7603d269bd35f1a6d3dbe3fd87430e41397628d86f70d3a1c7a72acf6f1ee2088c7ba4e4b9c963f441108fd69c9708d41148fce85ef0bdc8424dd3803a54126e8cdd103b607646e94dd19ba207947254e51844a088c73a4e459c8a394472a82251cb93956728901904763952728c23d047e089c7284e919e6a3d0c13f8e90a713006c00680bc9d9b3b347615383a90a47b40db867928ea4e062a285470c9d3a3e22f8e8ea5a7154436595589ecf2b047a18f2306de076c8f68f6686df0dbc7a150c7a20e06d401f80f49c73025ca2791031c720862853c00f004204627cac10d24c6431c1db476d854e1db27a2c015001204620d3c10d0a16069c9314f31898a2d92719cf451f2935660158e331ab23cfa71cc67908a6548a719c02b1e6135661108f10920f35644838f11046e38ca6accf051ab238a25bbce3916ed389e10a95371067026c0b947758eea291c3088ba506460c4c1be936b10651dd64ce81470646429c713877521ca1da43f8965f172e112c5ce85050a6611245ca50a786262dfa713c147214e4b4cab88ba496e72dcc1ab8a4296cb146c96a8e2716c911f628d847c9e4f085c10a85471e4d4dfe4018bfaa6e7389c8df536d8a0a4db2731c221044e3f22726c221046e396271dd3731f3d1e162ee86670f092dde7318e3b048a2dda71dce3b045a39329b5c35516fd3e569b58f949d9b3b041138ecca6ef4fc42e85373a01208ac7335371a0aa4dbe1228e66a6db4f040ad536ba08a08b480053698016524a7dbce471f3e08947c74f459e8a3edc110901e9e8b089c7a253618b0e4e7276dc2d1059e155ca224ed789c613b438d4ec19db63b5c11c8ec0a6a30a84a448239046e39fa1c5cf69071641521adc35b25252c5e5a085a9162d4cb627c84eb28814c7e1e992d8a5f72b5c1aa8afca5ef529c2759228a5d31af41e9873aa58b13d439a8432a54f28bc9538ad715ea2be44ba814727554a9e18e8ac515ae4a9c4ba52c387a64712953d16f15d54a8628c9370a4d706148bc500fa35e403a924c34b27994016935865a9cc738e47cd90050456398a3dac5090dde1ad434792a1276d180e2b683a10f6a180a85acba1064e27427d8d0b52b453ebe7d88faea47f30745f9835314dd4736852914a93171fe44c551ad90520dd2807c4cb0d7a4b12762c6831ef13ad628892e89d430e247a14d6d8ca6538a1d0c56d006a0e825c1c56903c6428246fc5451ad91a6634c86888f2b15f40ff85ce89bb160c135879482ab14145c18154880f137426f8ec5080d20ce97d8f6090630a3c78e46fda0e240741478fea80f71bec37e91ad00f51dce821873f9d521c261428fea8e0b12cc95346a98bea32ea25fc12725850f4e39f8ea110621bb425f8705188e2e4c3548c49247e0f4a354c4bf10621c1462383d31062) (ReplayFast.packedGroup 6 0x394e30f92529c8716b43314cf3855a496a210c6370841294e55c952714a531be193832f14ad3196193832f17c52d9e15686628cbb17d43d287a92312206caaa8b670cb92e6e15685f522712a7691484eb26292a4e6388a7598e61cc45ae8c6f14ea110c7d48b9b0c9633cc1568a932366038482b4a938896316c54e8aad271a2a4a5cdc4430992062c8b6844b18b635c41568bf918ea31941a385f50c6e416c1b94a7598de2d743988fa9062a29d422884432b3a174c3258cf3212d29d622182ad0316361c6b8844b18b62e6c41a883f0f921eb41b9834514ea319475d91d89737062c6c3844b18b631d4b008b9a952711445494e39838249945aa4c6f96ba31bc40187fd0f5a0ab47294e2f81920192627c2ad06f52d763988c428f9b46743e6473193962d740bb831d18ea38bc62d8b5d1c7231cc1898bf90d6e1cc4637937b17351cc6a4d9325089e0c4c63a8c77189e11045fc86ef0e6138e65ae8a751c7211546374d1396064a925aecc7116ba38bc62d850f1c86526c637861118ee38bc62d817f024a0c74639863509761ad4a3b93f50fe20d143e48d1302f1390e7178c5b18ea2d74721932518ee1bbc9928c77062638bc62d845108863b62721cc7518de390c63b8635063a42446394e4398de05fc092935b06be31cc0bc84bb28ee1fc43e48d13817e0334aae8c6496bb344ca4d8b5d1c5e316c2878a7518de14dc3f8930f1c85344e6388b5d1c5e316c2878a7518ea1bbc2fa90df108a46243838335173533e6155905096bb31c453a8c770a5a38e463784c908a20c742f0831b18e613941898af30ba65674ad68b5d17f133ce67c86390c6a33ca67cccf91a253b665fc8c4f0e631cc46324ecd8d7a3b069cc92e08f3b1ae43ce4ebb817e5572717ce2f07f61d146374631aa0239d203dc07b0c610e16821838520e13abe87490809a6334c49994e6f9ede3ca272dc51d0672187cabd47458e8a272a719c3d326911d1662d8e3318861d1463882ad0a0a14dc3fe87ad1ca70dec5cd47459c66310c72d8a750e8a31cc7298bf91cde31dc743c6c906c205f496784f90e7539be1a791a31735394e40187fd0f5a0d1c91b8b9a8e8b0c642678e331886396c53a88f517f21d14729831f15e6378419e8d71255d1d166218bf9068e0d945fc88f5063e05f43a28af29c6714147378c71063a31cc25d85350fea1fac72184bb16aa38ca737ce5b14ea0c741898c7302fe04945fc8e6f18ee18441af894f18ea05e427c90c306362bcc5cd86ab03821a447fd4e6f89760d5473791a718e939be0bf850528fe3d843f8919d260a1bb41be919a9cb714140a38e3918860d342268c71055a20a41bb8e57864e2e6a71cce391c870c4c5fc46b1818a1ac271cd2a521ca1fc418e880318e538ce18d8af29c3b0ab41a783770f461eac8ce91bd1d0e4b6a70cd23703821e8c3d58e158f3646f493285349ae702ec30e827297b32ff48b78bd896830d345a04d71864e0cbc5ed4d6785521dea6b2ce4f22863e2a6b1c43301f935264bf88029a8f0d3c63b4d3189f244d2607c7f320512ee62828d6296f302d49444b73955642c465b497fa89a1fc21acc35912fd1b46a3086d096cf1a2c2d38b56927718d4156893a96b30c9c0854b4190520c9c8c54b17962e2d12591cb59168217e45914b5396a62d9c7d682471c852d9e12182451cdd2d662fd85f7163e33a25a9ce7b1f7e090483a4b518dde1ae40908357232a2114423918923ca1c04a248706969f18d431b8d06955f51bc8c395810e99254e2fc958c914718dca9f42d785ae228a494c681172524767c58ac0914b502c1378ac0904301149a047d196f2477216bc19f03320b5a194c3292ac91a06b228ba28cff38447d981e320f1181e73a907d0466407210dd389008505de10d867302ed165e82c8fcd03be3872178c6b714cd05de18d821b0c2a05dc17882c503120c4c92b8f6685eb070417a417785e2086c30a817706360b14a428e4e85e3086c30a817706360b14a42914305e1138e76182e71f3912966988ac086d7131409c892885e33e2c70c421b82ee0c74189831b03120b141c7871d043619e42228dd701fa0bc41b584e309ca146c75b84a50b2e0bdc07a864f0c223d2469a8c0f1c8a4d8cafe45978e6e19fc36644a582ee1c741628189063a0dac28d8eb704360c6cae784a51c323dc49fd44a5843e4ea4590436b858a06240bb838f06260c7410d844501fa0bc433c87212af61be432742f782822aba178c6790e3a15142a885550c7a1ab428d84c50e420dac0928680843705dc38e844d063a0c4c18d8189058a114c9d792b90ba240642cb851b098a2d9c39093351c1204c409a8af108ee011ca08821b07562d320bbc44d02ed086e07a953716ed05de10d8339058a06241be831b062604c409c82a311360bdc56084a502ee05e406482f0894b2dcc70a8a3703be3ef217bc2c50312086c19c831b113604e418e82f7094a452c0488d58894b03d471c8b7685ef086c19c8453058a181c8a087112b6633dc9b4821922960c4c8dd82f70eea395c72d42f783120b1410d83390c0e4504229871119ee4da48a581390ce603d4189837d05460c6c92b8ec084370c4c252861308a6181c19c91411d320c6c1628189290a0bdc6e993890436412c808882115821f4448e837d05463e6c0929185038e488429c48218672)) (q (ReplayFast.packedGroup 6 0x252c6008505024a05f480186ef11aa234ca2a83451455252e18c8f7106da0cf40be872706da27e46ca493d82fa3dc41b6833d0e4e0bbc1a58d9491ef13ac0a2969a91eb23d418c8bf891eb395c177836d0e4e0d941a586b9099e04940be9185289642b447a88f7020a4c82450cc850c6e31b23e9c1610fa6252c37f893d18ee117c261927b2866012c18f817d1141252e3e9836d1062294a3e9c7d302c23f444a586f50d7a14bc22f84c30d4249eca198fc70dd6449c09283de9297457c1b08bf9063e05f45de894b1e4530ee148901c95e70a447f54aa998ce4d5c6284843a5aa210a4a5c1c115e51f4e4a587d294a70cf40be831906da0d945298f4e8fa70fec0b0836d099e049418f817d1fa21bfc55487d3127a117c80188a1863214bc1b6836514a656b4a2a8f1f11ce07044504aa982fa0c7c26783fb155234c46f08745165a596c5fc4c3596fe07045624aa98d42147437a90068fa71d14686416182c2062c264929302c20a7e0c58f8c842f2aa45fe416182c242d410b87d3186a42a43f98769021a499c3f8919d069e0a7ca418c81088a31a261ac16117412fc627591e8957f0aa454fc31515f11f4e0b08c7a842f085c644816182c211545f887d3042e30d40a38351157e4e8c6b48a9e957f30d45ce946b157d30d618c8ad11c7e469453b4bf18fa6085c18c8a7f180651ac5d24831865e322a3e9c161042e20c43e949f986962fea418c125099e14bc1b6817d063e0c641b292cf02f213ac27984f913f21fe41958125099e14bc0be831f06320d94967817909d613cc27c94c1106227e630a82bf13f21c6a418c33b1cde20c47a749f98dc21b9422984b100be19e23e9c16108aa085c3e989f919162e8c7ee8319180127e625991cb28ce1fc48ce89f923322a7a4fcd1cb063245d44fc4a9f86322dfa3e9cc7d18fe0d3c18c87d294a70d1c60147d398ca0c7c8478acf05521f4a4fccbe51e322fc23e9cbe322a22e222dac5b5287200020b0c1611c7a1f4c52989f9042e1f4c64290a90ffa1eb47ee9299153d27e663c87d3842e0ab43e9834f24265a7c554810d17391f4e156850b13f231fc25990a9145a1ff41a387ad18060c5c3e94b4fa1f2458467949f9864e2e923e9cafd16b22e9214fc10d053d1e46258915313f10a7e1938aa882c3085c3c887d30632058418f8c8314fa2bec60082b318690586221831f02c2320c7b88c6b15f6300431982b306961ae4a85837282c30584225829e969316b465947d38632085c3c88fd1065e062c1b683671c7e0cf47a747918f221f4c7e88c8318fa29f431a8f0c8fa71e447e887d323c2334c55fc31917f51f4e53b90a90fe246748cc831914b51e4610b8c8b042e31fc8e58ba4853f0db461d8d1f157e33bc22191b3063e0ab41a38d07169e02fc5a4955d03821f4c3c8829ea11f0cbc2858697223a4eb282dc351090612040b290b923f12aa6156834f15525a941bb5035a56611ba7fec57722153f760868f9b864e2812744c635069e1bbc7444aa98c6a0d3c74442179fba085c85a8f9b08ce0db40c58d870d560cf45548f569f37085c7fe8f9b1fba0c9c233934ca03304940be918502e613ac0a4871f0e36488413280f4a0231474803ce5325193ff67ee8327042e05f47cd90a90fe61ff43b487ad154205149998eef246d3f7610b8ba09fa305f47c64b3f855a0aa459f461d865e321a306c61d0c193f360c08f589f37085c63d4f299c4e3ca278cc32f23493bbe1a38bfe95bf051c53d48f18a722292410ce5120851e3e8da860b24290b5e78c8f3d03ba378a10bc78f063e133c35e852d06da119c1e992e9269218fc18c8217214e582459a82d70ce2157c233854d0d5e06740cc800f003a0db456f855f08ce153435790a7033a06641b688f102fa483c0a142d7833a005c3758dad0cce19bc272871b067a208416b4adf8c26185438a80bd28161fe2478c19d03321fe45bb844d1ba50b5e0ce819906862c8416b42178f1e0f4c9a492e9063e18fc07e863d099e1af42e386eb235e19c410b48338c9a513c41942179ee20db419e8dd70c760f4cade821715b650d4326800b2b01085e10b948b16422b047d988f11fd5171e18c80fd099e1af429685c70dca45cc777846302460b3a56ec13d1eb12086138882104e9048e00a8123270d2b6e13895cf04e92b461938a4690832b7c56d884115b92a7e18f8ad08f1f1e3c1b692e9153e3d9a75dc5511d75363e0e08fe0953f114454f4a5386322ff23d4d1d126911e3e3d48d8f0f1e294c18c91c094a71e3c2598a531ee254945cf478f863e3e6c8af934b068a0d843168bfd0f1e3b6e1938b9e8f1f05f40928af7173e0aa492e81c11db61e8c0a2878f02e602fc14f4f9b9ee23a1c5fe83472349363e63c87a986da142c3d484b30a6a1ff43d68f9b1f9a3dc4156837725fa549c6c74fcd9ece457a7cdc4b30a1614d43fe87ad055a3f347438f9a9f9b58848af4f9b8966142c29a87fd0f5a0ab47b8837719e645d48e58c009f1b0db419e8f591ee30db419389288f535a7c3d44f6f89e605ca3d4c36d25d23d9c97483d3269218b41a284cf0d7a142c18f817d1a62579c6f08f6f021a2fec1b987a30f4a1ea43cd85b710363dc4345846f15ea07049324f718dd6169c3314f6fa67a3c8a7b3c31906c53c1e9538b3a9db759845504ed9a8da173a75dc5570c91) (q (ReplayFast.packedGroup 6 0x1dae3b58160910b1cc44ee43af898a0eba0c9c047032521fe4018160842f1b3c10b487d8c7a18ec31f80fd0ac121369a5863b0c7a49c407e9170905336e4525451f8a5a147a34dc1d1210919160cd8acc8c3b1b3c466460f851a233a27ac5ab162d0f5e754828520850e5e2d484bd07ad0b9660e837482c3085c172816118e50dde22a8a9285cb0b942258397042e187432282e5072e085c1bb8abb028e1a6c68e964b0886340a1bbc2e5042e1a6c1bb8ce91532051cb25844319c10dde34d82e50c1e0d3427a82ad0a222e6c1bb84df0f4a1da48c48159226e555234dc45505c919167c282e4879b0f34009814c872f3cbc172c21718f6085c0b08c73042e19147778505072e0b9430e83750f5646f429a84b908a63152172c69b024a05f48019185098a085c322839706da1bb48dd8115088a03f44148365120233740128321236a032416192bb05ca3d9433c48299202515234dc69b0c8b085c0b08c7302520e5c414817d2006191474c86c906c25a5ca2a4645842e20a485a83150a0a322457c834f055228b424084b9215a191462a483182061a8a414c217105229ec643834d157e3162414c505072e085c1b690b51202240c53d8687069a32242468da5153d1a6e10b8bff0d362e821e3c52b0d960f1a3e9d2f928de09ca3cec27f20391a8e092817d230a4c82343c6c9236a18f431d86f5077214deb519238872f0e5c27ac21719010e5e10b868709ea0e5c29b90b50a0a387229bc505042e2af40a38797064e2fba1cbc2171a362ac41cb893a89eb085c34386a309ea141429b834f062a2cfc85a8a3506ed0e5e1938be0872b0e541cb8d628efb1a744a54687842e320410b90b50d0e3a1c56f84f50a0a1e5c53d46878d0e1a8e10b8161152613141b684f50d461bb6092817d21551a8e10b90b50a0a041408b8115024a085c480890317fe33cc0be87a5230a1da47d0469b842e45bc53d4687842e1a6c28286a3064e1bb43438a688ddb141451a84848d47141410b8a5510622e3234dc21717c22ac48b78c2e8d0f051c3cb465da0120a3c7f0460f842e29ea29bc217191113d610b8c7a865f1af4351869b09e9085e10b8455065d13d635e83d32be50cbe10b832f0987144c389432f842e38f418c82170fa605841b68537098613d41978d1118522dcc68b877d0d7221348fc44f5a2ce30a45998c2a898735c429b84c30d7a0f4c39c862d0c1e30a45fe82ad09ea0dda307d0b121ca1e8c6798bd88a6f298c5538aab065e14dc5a78aac8a6f2a9c19786bd07a64ba439c834506ea18b419782ad09eb19742258c5a89870d245fc42178fa61e7410b8537063249ec08286a10a3620a428284f50ef61a1c3078a9b11ce130a343c1470a0a0d448bd89f90dda493a307c77b24f604145c888d122b60c8c1ea44f5a4f604143bd887d064e130c4468a0510fd130ea1986a1063e10c41c984c32092146c8f7927b06da183c09b92391dae13d427c868706ce38fc443487d8ef649ec0828a5910fa29141a583d50d720c8c8564829a4f604143bd8a772bd220a419388f51109221e7af8f0b05be3d1a442d433072649ec08284c30d42412428d91ef186625248ad860f0a1e48e49c58ce6905350cc1c9927b020a130c35090490a3647bc4618b8907aa183c191923922b62da42878df1178d14de3ce82170fa6058418c88290a0a22148e08c93110e0c9c29b8829110a4704443916f1855221e2828b87191e2f72442c7450a0a298c5278327110a2ab41a58a3506e922164428887269649c48078fce90532f5c5528c27064e42c487287a3063e497459642178632085a29bc48d06e9085e3e9879d02c214dc10b877b24f604144148e3f145624f45bf4a2b8ef649ec0828a2b028e2a6ca9c905b173d28ae5d2916f180524f619389f890531dec93d810514fe291c7cd8a5a842f1dec93d810510525ad4b4f96a1042d23d60a38b31215920a65328a511f362ad23bdd43324f61a84261845f0a5a1af49a592170dd60c7c09883df223514de3bd893d0a0a23d40a38c9317b220a429b87f121ca42c45c38b59063e2b8247aca63155a0d2c47a477ba2be0d143bd88f5028e14145ec85370fe243948588b41170d23d628288f5149d1dee8af834517ae34245528c27064e051c3bd4831960642c23cec319145620c418f879d0a0a334c2468a6b064e2b5494c8b8e94d7141424690da8f3b051c5998b3b0f3a30c2418ca2b028e1f4c6368831063e29acaf48c331ace2cf2535c505028e52fc8d646a389861a8c2df86ea94570c643e98c6d15661f4c2828c6f063e29b463a8a2b14d628fc0e08c70945714143778a2a98eb0d3c536c31f0a0a29645368a41297e3862638ca2b06ea1bbc3d187ab1c2a29aa559ca5114ca2acc60b8ab498db0c641b692c2875f045c1d74be5971247845f24c0f8c6e198a3cbc34d0f2d1dee156877a93f322fc71287690906303a49ecaa5184e45bc5eb48f78a0a23d651a923691bb18fc9a447d382c21f4c46e818524d611548628d7118ea3a2463848dd8fa6058447a84c3127a1a8493d94330726012c63688dd0a0a04940be8115230a0c645bf88d3064e25540128345024e0dd494188f691bb31b4a1983930e4e0db40be831911ba27e2636d27b28660e4c082872706da0bbc7cd88b714a705f44fcc36512a9252e8088cf6927b23d47b8893d0632) (ReplayFast.packedGroup 6 0x31020a8c11f02a221fc18e811f2a520c4c0c68564913b225464347678dde1ad425b868f23ae0c6c5df45658d561cc42b28f6d1746051c91a8aa128524c3c3b34565828e15948f08b7e90ff2e9408f8151063a047c0a8811f028e54a4398923519110bae2d48d0482a3054418c82ea908f062c8c942eb80ca130c49c82ea8db73ea465a415180ca0a9422a86db00ca47845fe844b08a2110c6038c0502a2302236dcc11198a112c22884431946325436d8cac8acb1a5c55092310ac921161c69042905b09fc75447a78c6a18e465547a5a89e41fa1c6c38d1eb11dae3778c88823f047c18e87a4823f047c3b587a514ee0c4c3d38c7b27ae1cc498b8b9c8f4f0c4c63d8b6b0f4e31fc5fd8c7906aa43e442387eb23ca38e418d8af48f4f0ce40bf81250a364ce430a82bd1e421c7437c831b2b0250d23d2c11f042e1daea4d806524de29ba368c6b50da11d1ea948b608de71a5c34a8d208de31a5c2b2462f80ca23aa2b2c51122b912760328a6e85cb45f4934411f823e0b94189821685cb0b94189837b80ca2e4a172c31300ca29bc0328c4b06320a94172837180ca3122172c181053e0d148d49228854b0194626411f823e0a945fd8c7f18fa2e74288835525d621148c4915d0d220c7463d42a5823e085e0328c44823f085c08f82a5063a2ffa152c11f06e211541528ba326d6063428886ef25d621148c48707173e2e842fa9337172d0a961aa82a5063a321a152c5112a524bac39888450d2e3dea08fc37105ca4dac5d1811f0d1e0a92172c6b505c90dc66018ba506e20c7464443718d6e0b9698b82a5aa521cc214fc691023d085e0328a6f06ca2a720b2c065188d058672f8e10823f144490e411d831a3d62051d07f26063aa2032c11f062a028c032811d158a21fc3fe87ad1059047608e806582c20aa40328a2e82c3028c032816115a2230a0b0c87f0ffa1eb41bd882d1589047e051887f0fe2439408f90b116fe028c0328c1d11ed047e051887f0ffa1eb40328ad105c90476051834d11ed028e1528165053e5a7c0518351028e058435a829f23220dd4aad90ad2bee135437986f10f461e94241811d023e04143458c1b2aa61da45dd858f02b61594018808708f2085c3b588c511821d1a10bc93112661d1a051c3511666051c0b0829f128625145f18c650ed63c0cb5395f71a16120c082868b098a028c8e78ce482cb059414f969e82cb18bc49d82a506e20c540a3829f02c2085c44e8165152612dc3b595e717be2b3c1a6929682cb0a7c5ce829f2bce1b240a3812902c20d347a087a30f4e43943f581650906124c24e8c672af224bc59b91fd162924be09486c92af24a5c6cc8cd4913b1b240a3829f1d32476c44e892f12a21dac1548ace92a30aa4596492f853e0d340a3892f0ed6051c14f960f2a5924be8e38cf0913b0d3436491db06da1a1c497929111390dc649d82a5062a0a7c59e8161053e051c1a682a92a5a0dc406287a319fa43940b28483250e16bc21f8cd692770a9414f965c909740dc16e8f9e8c5f0a9414f8c7d02c20a7c98d8b9c854b0a7c53b806580ca0a9443f87f1233a058435a862f109647e45cc8445173d18be1a788f6854b0a94032432b81fa033474c8f38854b058414f834f2d3e1ad449d918f0d6a212c63c844518cd0196032862f10fe1ff43d6832b0549242e275812691ab400cb41462f80ca28140be8d31024a05f41958217043e389c015836d06763ca47aa83210c5e3cdc0f781fb1e3a4174715829101aa3a32317c21f04420894784939f1c55183e94e8115224912169c78278864f117cad2905309610196307862f1d0e242c43f87fd0f5a1fd43f587f30b6e058425d895100ca0c9c90584851db50c9e5bf8c4f17f901960b080652546482c3458323064e1c7430a8b4c80cb058446a8b7f11a62d7c931807f057e18540328bf892a321fc3fe87ad12a20c9c562929916fd254643f87fd0f5a482c4ee8ad6921721fc3fe87ad0fe616dc0b08f71241623545bf88d311ee498c1a2891f17f118be307887f0fe616dc0928161121624245d288f724c605f41a289511a8d173696085cc8c1f183c7438a0480cb114c092817d230a247c801921725961b4c95f8025095619e40648f6500c9183e14f8bfb0c1e0a7cb4f816124161e9c3f587a30f360d1c0be8c7916d60ab471c862f15e9183e222845302fa085c1b6832105863d0c14f969f089a482c3d187c918ba319c628860f1551281614f8c7e93bb0aa4461429f82c20db47d4829e92ab209436e493d8a16143c62d42c98856192214fc29f0a2e0b2449e494b8d6e43624a4c4b70d1e40d21bbcb5521ae46aa175c6ab067a4202164c2c906da3ea40b042c982c2130c10b83771292194453a80c1262e16a42d582c903161adc6c3845116320c5460a42c982c2252410b84c30ca229d425b850b021a1a5419382eb05920bb435581a106da0cf48f3437782c2130c10b86b5262e0dda4a4cf2f042e130c4a586ab064e0db44a4818126c9252e22a8b4a92930c9c2618161042e0ddc2859263246a1f6426f883b2ac2115455c493da452291a49dc2ad23f20d3c913491f82fa255247ac50d123d1dfe0ea877e8c3b18745e8468186521a02473c5631ad923461c38ea0919b159c5c548c39b6e0582446c02d17050e861ff83a08d331aec34c405d80ba4602443c5691fbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x410c7d981df148a035c8398ea900a629a483c83a9153e087c0b54a69a0862a6c12d879c9277281449d4a51a89e1cfa527c2851d5124ee49d8add1c2128ae3368a50927728ac73a907d208608fc556893b079e29a483983e520f20794035caa900d63aa249dca2b1cea41f4527893a955b39d4014907d208608fc7d981df149a2aae3c3875d223e3aa4554c0df1eb112062409042954f09ec7f54aa5a01651da550c66926752a7e7d985691c22014c82181df005a41cc1d4919702d61d547c587a11af22a768aa907e953715dc33986252676178c395907e952f0c0c8384a858ca634fa035c029223e1d648cb40058ea6029c002806a929340744a4828505023fac52a907e950329b480e4a758b06098470b480794b2221a3a8c1e5100e1d446bc806b232e41fc02a8ea923a63faa536c27b1fd609fc2cc81ed14d744147544a69806a08fc1ff83a121e602c2532ce75208600d47d98e4f03be06a40b58787000a533a531c8c11d5117467d98575006a06a444381ad03a2074c83c8feb0aee53a42cc85d105fe1b948f34a598f0e1d7488f894894ab07aca624a518b260814958415f9cea00a48218fb31c9e077c2ba815f0161293e014811d0a6208fc2b683ff01621d6c3af90f10e92345495a907920fe19b422b842d1d520a141448feb1eca41c201bcef1006e3eca402c1e5050240742f183d10ace35e440288090f021d4c44393131f663aa412a9132806f069401b8eaf0755292e2b183ff183123de044808711ee4072522c581265528d675480d31eb128b6146907e945703a47ac4a15853241fa504c9f7018a258a502c0f31eb12776240901c92a338447d9867f03aa15dc8858fea9293036c754494585223aa24a1c2ff23cd24ee87f907292672bcc7544931981a0704583492fa2fa57920e1c4b5038523dea568ea891eb1ae4aad48c3885a434a460c0dd1eb1227692392de91330a1c7f5411d823a3f344e6434b938627541a589b090ff3fac423c29b20fd1f6e3ed89c29087270c1a789d48fbf0ea483c47db868e26c23b7c5172af5144e31a85128bd717ac7a4411d823a11544e6476785024072395c299203905860ed81d303b241e40b08fb28e53258c4b0839b12c91b6e06e8ea88d530a647544513944618dc506449d845639d21d9d4c71fd5028e13d827f0502028a164c5e31bd244fc10e411d87661aa41d9811d0dea273426485170e4236c424e95f1179e1674164449da47e46c21d9c11d2936273208ec3b3023a27321d9c95d139a132424e8713031601c422885130db627f45088a1f13de0e6c35e83b320e51b6e389851303161144038849d138e1b6c4e842c98bba0b22383c8f5141112764e1889909391b6e35e84c70db60ecc83e90730bea2852378c7c9077a44ea36dc6bd098e3b02354c9c3093a22644ae450b83e63faa24ec36920e11206140907e876f1aa464e429f80ca143c2888ca282bb142c91687df0fb21dc441d815d09be579211bc02b1ea9060611b8f0882a307647bf411f83022e7414f831d076e0a7c0c08151023e087c63d86b506364c5c57a8731034613147d98403a916210c0da43b7853e0c4c08f829f043e0d040bb818102a231ec47c86b506360df498b8731076e29dcacf8c7915ea0abc51b43b7898a14bc09295c9123d0e16a808f8a86870e147ac42e5a5aa4dca14fc2170303054408f818129360a7c18e814705ca112ca948731127a114422a8343076e2fb45e68bc3271a110c5ea43b78dde1d9cb378bca86872fa43b38be685cb051c22595290e6224f4086845108aa0b941a1889519da0c4c66f80a518720e6c23683570d721f6a1a1c10d175a4eb44a4883d096a1dbca408ccc85cb0b946758f951a390a7ea4d952908960a7c18e83430e621aac10f86510c4e2d6c1a0907b17461a3c5d04343863a087c1a0845517d21aac10f84550c4e2d2c9e88bc8853f112ca94829f063a0d0c44e87308687087c32886270e621a5c2fb831d043e1aac1a0907a853f54a414f831d0e62087c3558341190e1a54840429faa521cc4086844b0a161bbc9d686f1090220d441e919d0ede1cac1a292f708aa2a5c05285fb053d0b96086850b275a252425a8cd88303054408f81811e5e087c03282e508961154313849d108e0d0c5da91e106322e021a1c21f0686019418c83b7196e328c08680a51dda086c73843b7927a051c377870716a220f43b780651816301c08683b685cb087c1a180651f52112c0c5887f1992328486280a512721aac36d8e730436100a0c0c151023e060471e884700ca0b945248a8f150e1bbc9d686f1090212d441a8a81233a1ca422a8a8b0c6610f454242e5843e0d0c26380650632112c22a8f2b0886189c24e82e5014a230473842e580ca328c5d48c5b193e326460386ef05ca1bc224ec49d0bee17e4651449d998a17ec64f4181823e3cbc24e821f00ca0d0c49c86ab03023d5a460cdd32712086c351418180ca06045248a8d151e54cc543449da18a060424e46f3843e0cea203c21f068105465d2811f18fe0a9418e82a502a21cc4a4d86ab29361bcc10f834121010a7e203948082a354a4152411f823e0c74460411f82a22dac4608151023e0c4cacf829f0672231214fcc7b2b3e31fc461829f18f92316abe907091872f945f148c182a2085a17cc2e105f10546797815090ff3ea45d9456580ca) (ReplayFast.packedGroup 6 0x141fd821f04ce093c73a901d061a1d6c3c1829919f63aa440a9079111a0364708416ba0fe014c83e816b043e06940f5901d045a52547d941eb843e07ac70b90fb0a8e3fac899806a83d741f47d9824501c639d20d2c16b043e41fc83e8053000a0fec12681eb203a08cc73a80451dfe41e42b183eb034a13460e881b487d743bc0f38cf483d7014c87d81ea849b41f40b58fb3045a4074122821f0c61069670881a520e505ae83f907d00a600141fd816b20f2239c40790f1049a0fac70884d119f607f43e782490b0e162484090730ae2226c77844d1a1f6407414c848b81b23aa21f5c24d20fe00141fd88e710221d7440790f100a6345483983eb1fd60a6c67d8ea9049254da1f5c053000a0fec0f390fb21de407412f8e75011200a4057424da0fe00141fd88e710221d740298fb3049a407414c8ea9061a035473a430d8066448a126c00507f6239c40787831f662234708824d1fd6075c526829b040a39d2126cfb3111a384402981f1229a350c3f78e750066595417f8139075505ae0b5805320fe09340ff824923d905ae83e907f02d639d41f5830d1fd50fae029829b14c50c367d980531b6236cc40a81f30b323aa40e594f9010e018c030848b0cee2ca42bc894282d741fc029816b049b407467d81ed902a1aa20b5c053049a05ac0f5cfeb05360c320b5c05302bf20540f98ea929f20c0c14e907080d70a6c754405380d6014c821815f03da01ac2c18053007e410c140901d04aa07aa035c1ed000a104c7278fb31cea1034839803500a6410c0b581ed000a104c7278e75081a41cc01a805320860fb4035420581a23aa20f6d04303da014c102815fa0fe29540af4205a0fa0014029820501ca39d4821823f20f20fec47388110eba00141fd80db1d52021c0564205a086014c0f682050afa00140af83ed0b3211342e741f987da28aa0f6d07d20863ecc11c800507f607b473a827900660fac7f581f920f219640f0888721da1e1c2eb85d90eba41fc80e80af010a18aa1f5c033208608e402981d314b224aa0fcc1f900a507b6072805282bf3fac08ec0db149d014e8218e1100a604740f6815e815300a404393130eb202a21efc28720fe4c2452741ed843e00141fd840d082641cc73a8e51005e07b483f93091d52021c054875b21e2345483c83df0e1107b600284131cea1034839880520f222642cc81ed24da440a0afc11d00a638440af904287bf199c2c985dd03da446c15bc4350c91057e00283fb081a104c8398e75005e02c43ad90f11a2a41e40af8feb050e41fc1ef8a8082bf07b453682b7203904760298e11208600141fd907d023a39d4014823f01621d7c3a483eb02be40721f5c23f0bb229b483c86592201057e1fd823f02be41fc1f58a5088130a14a278ea887d7513c7548289253e41c21efc66d0b26230c75487090b2615f496681ed086a173a0afc3eb050e239c2b6856b1fd641e4839908103da0134ac0411da0fa014c821811d043e057c919430daa6e3aa20afc005081e2a74839856d1c2200141fd815f20f207940d2c3a91a2a1344542415fa9fe07b444c411da0fa014c7089043000a0fec20790730ada057c08e90790cb207941d485411a290476821907d023a41fca7f81ed1fd645540c9c27b2039057e05d8004823b103c839856d07f60fac40790f1050e34547f590790b3207b4a7f8253203a09fc53540539c22410c00283fb1b6236cc7d9802d03be014c2098e751c9e057c83980b1072616043ad8783110e52bc0d290790ae642040c9811d20fe177416586670b261c34204901d04f63fac051819b0f0a1b148b8830d07be57aa204cdb12612331c39f411d8502047480e41938726410c209840904de187c08e907f0b26183434183ab0dca452208ec28d21ba3aa2029ce1120863ecc0ef802d000a0fec83e823912561e1c3ae8053016239d2029c00507f6410c83e8fb30ade08e4708802d03be24ac3c4874907d641fc02980d71d5209fc8aa901c80d32a9c80e4053800a0fec821907d1f6615bc11c802d03be24ac3c4874907d641fc3c387b7081e41cc68a90790b2604743a9827111863aa40298068823b194433685ff0bae41fa002c00501e20472089c76302250476002811d007e24ec2c190430ba22a840dc819320fd1746002811d1276410c12a894883d706e40c9c1eb113104767d99043000a039473a8e4f006604741f6816b900e41e208ecfb3000a24ec0728e750066393c82190bd20e601ae52c85d0800b28140024037805a534c44640059c22410c01b8e75000a24ec08e83cf02d641e40f2845316ea2084035416b9276410c3398b75150104767089043006e39d4014893b000a160c87f9073023a41e41d485670ea21d6c0b58aa1100a41fa0b5c21f04aa029c044901c823b410c49d811d0a6219cc5ba8457203a0a0483f911b085a07b44994037a0860014448901d127609b40229301105900167088037079e410c7d981df005a24ec0b58e751c9e299483983e520f215a444387510f0e1d6c002416ba0863ecc0ef802d01ae3aa48cb874f0eaa1e043d0816b20f215a44468d79043e2a747c5416ba0863ecc0ef8193153641cc10f81a8806f38448218fb3005a24ec0b58e751c9e00dc83c8aab110d00de49d816b1c9e39d470890431f66077c0168577155606a4839938f224e003401b416b9c22)) (q (ReplayFast.packedGroup 6 0x504ae5411d80c253e2031c00500ca01a4014806303ce48cc5b082b5146a09d2031c02920fa407400280651f6608b45b082b904e100a680e80690052410c03194b51059018e01489dd208500a680e806900c652d47548dd70051018e80e907f1eb20a6436d40618b3253740318060807b56040268d19007901a67f5811d2086082c08e8069208504760c982c1023906ae7f582a1051e0d0a0c9c00500ca3fac83e81ab2086064c73a823f16c2082c13a419395ba0a5c0d590431fd60474107819304a60f7a0d5c11d03f606ac73a800500ca41f408e8fb3056f091415b41ab9fd603540d542b785722d8215ac79d20850a5e0028065052e410c83e82b51cea08fc08e8b61040609e215ac29720863fac1428a348327064c82141ab83563aa214bc209023906ae0d58846852b180429f8604849f12e45c2424d89f6026c32641f98dea510a0b0c6f5249900b601694f111c504765028feb2086058483c811d03f1082e14282870f4a3aa20fcd04303b607e41058ac1050e41fc12781db0499082e821907d043e48cc11f8e750b8a53f20fcd07d2086196414a4161940a3fac0fc8e111cbe07e4708907d2086082c0b08ac101ca09e20fcc1f92086058483e8297050e41fc0d483cf07ca41cc15a8e7503e2523c1d042b584160584126c24d15810a5e83e9043041605845608271050e41fc2c988c3149d093e204827483f307e408e904283f3410c127907903b641f42b186511c220a54229844d21fe41cc1d481f8852b384483e8563208600140328fb30472097e01682b4849f410c143866d20fd093612981928417087c11f82391cea53fc7d94205807e56020fcc02f0b2107c602a92f083db13a499141eb961201944c141cb9976019450b406180c22ca20d4c57d221106960e481c70a8a00240dc4191838e0724009950c82d7261c0e089be816310fc86940af88863b62056d64f13c102a62978f12810f4bbc0bd4085965e1eba036d2a7130d014e022804d0835000e0568003016100f68fb93ea800f08e483a4005800e0014206800507f6014c003803d04c229d45739079032207ec465403d807a014c003866b000a36c46d98fb300da07440428e11298e3fac0eb90790aee0f8c88d928107de1b8c09a84b0810b177433580670cfe25442c982b680db3ecc003803d00a600141fd80851c22021c80e806d1cea00cc115830d0eb61e0c85081a90ad241cc83c820b07d2446a043c0072a6a014a042c05300ce02147f581a5000e00f402980051b6236cc0ce824f295a450c88190eb1d5239d400f809b015215dc2c9931d059502160338053000e00f42cf919f0cd6001420991d3086a39d47548ffd015101ae80e8029852a41c2003c053000e03c47084007800e3fac029803d00d600a47548291203a0924a4c402981c2014a003c00500a600f483e800720f200a473a806b03ce52d487d8ea9203a022c525808680d7001c83c803d00a63ecc035867f03ae0eca035c00500a600f483e800720f200a473a8033048a0fec52687870eba0c34057901d010a1932014c0291f66011412f84d102d640740358e1100db531c7f58291040901ae0148fb304be0fec03580670b3e079c0e590ef00a241cc1d48d15005e01b2014c16b203a08b40148e11298e01ae0d58fea80530fec44687870f6e34542079072800f41f401e805300d63fac0d58e7503d6001c0fc8053007a07442be81f3203a164c3378795079e00141fd802903e21d6c87883a1010f10c4839400783d6014c0358feb1f6607547088007203a0a44245400780d63fac0f58fb303aa38440028053007a06ac73a803320fa09140e885930cde0fec86988c31d5210d402b80870b9e02bc2bd875b000e41ca0f5c053007a01ac7f581ab1cea164c337907d03d63ecc2be81ff0f2a07cc80e81ed03f307e470841ed800a0fec01481ed0eb607c20f9c2490bd23f5a0f8c089046602ba0f6c3cf21e20e841f2907283d70014029803d00d63fac0d58e750b2619bc83e83fb048a00cc52687870eba0c34057901d010e434c2168ea8800f00ec00341ab82d6069680e88c1128905ae2f487ee80d700f42c980530cde36c46d981f329ca072c0318061165244a436481ab0f2100f6029907f02d600f47f5829b1d5252b467d403d80d641e4029816b007a29d4130800507f6079c46590ef032339d483983a911ee159ca59403d82d6014c0028fb3007a064475494ad0349064643f8fb3007a05ac0028191034b407411584131ce906460b5880100a502a683c800507f6384433f80a9081a0ea2035c16b00a6064467d805302d606447f5907f295a01aa0c8d07f102a3aa4400872a807b3ecc0b5800507f600f483c8569032240740d28feb03ae104c73a830d283252a20d2c16b034a384483f805303e20a647548297152e53020d2c00507f622343c3875d0f6e0c3468a81ea83233ecc01e81a502d641fc02994ad1d52064450741eba0e6105c73a41919f6641e42b4800507f636c46d99143220639d40098085006602bc3ad87832142074433f81cb038e04262d0830702821e4201ec03d203a33ec02981ed20fd00f6029816b20fe52b475481eb229e283a003d0f10f0606441c88575074a001c0d6846701ee042401e8ef083d705ac7d981a500a652b4754907f1c2207ac0ea88011fd507ae560829b0a1506960b5907f00a6) (q (ReplayFast.packedGroup 6 0xc6c0d5806f17da337c6818b49168906ae1e98459156e2f9c5a58cd917fa33fc293810d096a141c09083bf1d8e1f54a1187e080df021426d831b0886063c191842d06b6115408e95290e6224f422885f5185a01bc08681ab18a901be5e08ad317a616b4037418f885a02141ad845509b604741e992d92a521cc42289325088611bc0c78b4b17fa2ae466d84271a01063e237845509b61144042831b0ba6110c216835b023a0f4c96c95290d561cc40c7932509ea142415d90990c3a1a542ea876117861adc09081c28a13115421686271e6617e484a446f89b654a435584db2a52492c398411daa521cc449e8451264a04745e58ced19d22a6466688ef021a12d423787d508861f243588ce0823b0f4c96c95290d561cc4228831b0ba62c7c08e8bcd0f66307a08ec11d213113f635b931689bf0df4151433f843e0cfa08ecc5b0d1e047225bd0170fd10e867428e9f05ba3a521adc085085a0f4c26d818f2a520e8428b833902ee0d6c8bc84431c5a1c6c75b86490a8a50221d0c4db010a10b419184cb2a521cc422883d325b24c942f0844308aa13f426f83a1096e14244e886952cca16a40378a0a8a1325a45fe8a1f1696281c213c6b70242109a25bc9f313e226d44f78697096e1adc2fa8836874327f44b189b713fe27a44fb86b702420e8226fc9ab134626b44d096651351136e797833c89970df4974448b9ece4ba2230ce6708c24152240cf3508db3c8c13d8f42835711b46a087d909b64f4a042c1ab063a02120d5c48b13aa270c042833d064649bc18c895d035626c2235c6c106c911861ff904c810b122c042443580ca30fa042c323085a021479789ff144a14344d58a27086a1144a9489f114260e6c25a8697256611aa21aca250a16289a042c08529360214a948461010a10b4191873108a2120422887310a12280421a845514411186042842d030e4314398845108c212065018a2913ea599422a8a2288c302140c390c50e62110c228842d064611542658481086a2882042cf2f01090ea638a9054810b10b428a84df098602141d484611f5225ba230c18b08a201c42304515a4de0cf2285c45508861c1c165450986da221434784b7010a457441a883d233a1f7423592ed0e51137e7d4841089a33af47b18f6c89970c8c3da448b8a62121e191811e8903316c50089f713fa1bbc042892f26311186032896112b212f406a443593e6084c4d6442d8a2a1c4a214ccc500ca2882208ca8f00ca25b2207c63511410e3e71f838e881301945f9440180ca27121f7c06513a50216284808487d72a1c032896487cb12f491e43e3961601c451843df828e29ba1ebc7a716d90ece6f18f3d03c63c121c7cc4d19360e3a1d4cfa912bd0e862918cca871f2cac52e438d80ca27421aec06512b90d0e286834d1736137cb26431180ca275215ac3231d110a5e3e1918908010a26348960684bf01944ce41ab824223d20c9c065138d04764778bca81ab1bbc35a9563240902162868c5a80d701944d84005940a0012014c00501c2001401481ef1fd500a675483df000b2aa4035904300c2384400280651d521dcc014907903ca2c2432b907f24c21e72014c06b005215dc3b98db11b660472035caa920863aa4516877300d641e48218e111d5207446d88029056a325c9669143010a10a473a82551f660a2444390710f0e0c0c14b875325be10449898009087e4e3c1d4406b87ae07dc7f540618052018433a8061035600a40c99535203a01ac40a83b31f6619fc06a82bb1cea08ac560406b80520184a9a901d1d5228540c981ab00521774930834300d5064e0d581ef00c30c440d5806104be3aa2030c0610326410a188c31120fe0e341ae431186ba0c440d5435d80c2410c7548193945a19a40144061835601840c9825f83120e3a030c1ab032638440309079208600a4188907f0cae079400280650502407486583a1043e097c7d9431186224d4a0c9d0431d5228b48218ea9035600a42ee859f051209fc323835d20e101860d5806120fe064c1c6d043005243743b34193a0fe064c75440619b6636c401481f700c10d7680e835d113901862bb8061071906ae1f183e5005252b40d5901c87cb0f8c7f59043005209ec86e901c87c73fac3b98ea907bf00a4a9a8c3a8767079c1309484871f1e2c1c743a58d9259021d0c25521950e36a7580190b32451c2bb85cf0996066c2ee84612976478c3e543438b3e4444a72430d805e2332183c4630df60a5c39d42cb9986019450f42b79526284214bc52d0e6a093207fc0ff059d0a2e5b48689215d097e2b4825e841704ac2434069801a0b3a031c61b0f1d00a6031806903d201a4014926100d2018c014907f04163aa4882854f1e91082e87d8193851a410a0afc5e91e35018e031831b02bd018e7d9907d00c6410c11c8029000a01945b0827901221934031800500ca3ecc83e904304722d8413c907f051a28d20afc063208600a4034926120fe0a2c14690710f163aa2031cfb300c60b0483e800500ca03ac15b8e7480c701a40149261071a018a084c2451ce9018e83f806900523ecc002806520fa018c08486530c6a41e458794dd29f2004c8f84109a0fa00140328b092ce609140758e7480c701a483f8db31b62057c33f94e10212350a014c069203a018c01482c109020ad418893531d51016e02d81350626) (ReplayFast.packedGroup 6 0x1424233832a8a13142403d80651892310c44a8b928a1301ec282806518862e4c18c810d17e6142421f843b0aee30f2284cc410a1230f422490e7187d14269aa8533187e1fc422687c9233a49f462344bf824a05f425f4507989230f47748c40865701941958c430632294a152c07b0549135e03d8065067a312c5c9833524fd10ce267884d0d7a49c429386ea85e70f242588737086507be94e8115024a05f4801843f01fa02048c288d505e603240f780f485e700948928e2e857b14cc2d6969482ff05f4759407b85e60af4189817f129e13e4a1286b30c2215cc1a0807b120a4dec45b417f929e13e41af873d02fe04940bc944f21864d6c3088c8717fe0a0c18d8ba115f20cd429d42bd82fe0494179835f02f2184428280cd01fa0af426b86b70a0e13f4398891f26f62412283c8b702fe04940bc80cd01fa247c5d18b9f0e623614347810522d24a745ca44d782fe0494179835f02f2033407e935b0c22240448f8ba10e6230b48c142bd82fe0494179835f02f2033407e935b06262ffc469891f16fe2c4c398407b82fe04941af817901920af44a784f90e7a18fc07e9427029605247f986a300f6551499f43b591a22112179c1b3062605dc18e844505e6135c0bb845307690bce2828c8717fe32245d082f3066a0d5402783411189135e5d28c0314be322a1dac5050d6a0ed42838a5f09ad141e5d1936b14650ed6600924116fd0bce1798bfe85af0b5c64342f398aa32244248c6885af2e843b5910c83670c6c189831d0366020403c8073024a05fc8c2860083670c4c1da8bfd036614241c3806106622e7a0d9c531063a0ed41898bfd15ee0cac0d9817f05e60ce402785d30a0e0704030855f0a720b5c2ff8dd101ea4ab40a98eb08abf04940e381c90c06049c2a28551098a1ab45f8450782fe0494a53944b02f2191427584f701920334283853885e705fc189831d076a2ff457b81b3024a389c1798595294e157c27986048b2b0df43dc8f8a8abf05fca5386450c1a14e21dac31b024a05fc8c281b3063a0c4c1da8339009e157c0398079027205042ea455f876a0c7402781b306720aec189817f024a14c42af80610b2a17442e385ff01ea4ab42e245ffa7ce573c38e45d1a3764cd42e28bf101ae05ca2e3c505158a479c3458ad715f22bf457686b922d116562e9859505560b5e16b800d2b32560a16bc125230a0b5c09d85d1009202ec2ff42d7824a050c26282d700ba495c0b984eb27d9157e02785d306720aec195817f024a529ca2581790c8a13ac27b80c9019a141c29c941711265512283c19908625514a1f8456876b0c74189817f0a0e020489e813902820ed42e3837d0abd141e0bf81250a0e0e0407081788a0f05fc0928e2703660c7418985070c3a0df43dc891d0b2b049429782ab0c5604ec30185390ba62204a51859527e20f0c6e78e0923d61c7a315d29d0ba60eca30ec17f294e1914279860d0c0a14e457e4605824a14bc2e984cd0c39141e0bf81251c4e06cc189860506fa1ee47c585068c0b05fc0928e2703660c74189852f294e05e432284f3019a192c30686050276187429c92fb158218d4823902104423ee230ec5d311024fc436693f28c0b0c4c94e85d30a724bec302460d89f213ac90f460595820a9c57c93ff15d916e609285b88c0714bca608f6f2b5906ce18e831302fe04948c281b300e601e403f80810c0304e40a083b506fa17562e393470abd171e092852f0292040c0b982d1019a154434281228abf05fc09282cf06b60eac45b43b580f20cac0bf81250a5e529c0bc945509e603342aa855f0d9a0bda0d9c12502fe4614189852f0636171c15d804f0ba606cc03083b50276174405b80bb1bda56b42ea85392b6e15142a486cd0bfe05249f281228bff010c9a3890b155d1756562833515f5174695680f4876b013c0a185c5098a02dc05d87310d560ed426841b38636013c2e982bb024a05fc8c2837d289605e432280c9019a192c2e8813b0baa4bec29c95b703664d1a2eac829146e0a1c84445d182fe04940bc80cd0c960324a2582cf294e13e427b8645009e174c15d832b230a050c9ac88a91bfe13142d286ab0d1217440cc826b268e06cc69345d18ba614e497d8f608b8f0d0403085c7066e0cc45d145c796e20bcc19a8b7e8b8b5a4c75e45b982e6496486645a1821a491440545918b52299a2bdc06515d5121687f84848aef4d5461f43fd80ca0cdc625414f866e591c3fa87eb0fe6462425d85050a421a3c6c287010daa053c1fe88e68ae70d7c0c18dde87af19441eb405b8636016a2b8c56315090ec635283b087d71cc41f54569882e29122a0c6f70d3114fe03791b68a4f16e42e3412388ca048a291c1dd0b21145661289248a1b392c72a450b87fe180a284c2bb05820bca283c2f316bd11f62578b350e750ec61d8847c89eb01944e544dba9f6272a25bc6f5096d109e1a8842689af315c7728c6a89ab21bc0328914899725bc0328a90871752249a8936f071512d610f846f0ff612369a89371291111be71d8e4d1f6d10b6544806512cd109e3d1848d21ca467426b84d52a3d0fce61b90a882cb05944e7435ba30a0cac91041c380ca06ae03789cc831f01bc622411d87e62062042c02b1ed101be26d80850996136ca4d84db06b654a43988451010a4c9422a842d07a64b6408e818f0886)))) (q (q (ReplayFast.packedGroup 6 0x264c28085c18d6a4f622d0c54f078e0fe22cbcd7729ea34f22cac595046a090c79f45959e0a08f47884577848e4152290c33103463c22270ce291c5608d4711448596f65404706447f9f8a41e41208e7c87e73c547b482451c6d0e161c284b4873b1a545e243838b3e52d4a7080f486bf14641d643398556390a175d1170c66205c32d42c986b2333a15dc2ab1825084628d95da83b32da4a2f41b3898a10c4a3795810759060e6e58dbd08d23542036cd931b221e42030cf07029e01b2027c31b063a060c57c818300c254a4398804f08aa526c2258aed15ee2becb328aee83070184a94873103060aec027952929361aac2648455062601bc29485e109ca56b40d98c8703b22e820d9c5d305d63fdc0608c34830701844ce89d12a521cc4189804f08aa112c4d882eb138a271c35b938480c30c740c18af5030631ec030818302ee0aec02785d307e631e20c1c2c9030601840bb81b3063a084457c85050976148457e93a7145d08460c182c900c205dc0d98313009e08446448a7b18aa53445ff421189760bac10888b1190a54e453c42119806084452d42c983060b240838af5063a060c16481070e6201849178177009e2e745fd8c7b05d61eca164c061245e2ef41c18e5b0dea1844296817706720aec22f851b1cba1e4cabd877b05922c4402784c506d62abc965826f0a72551c0a68e8f1126186c411806283070c4c4ba89b1057601840bb89cf03820aac242406980d2229a030c57700c2053c27040618aee053c57a931f0aee053c0308bfb06be4d6c0c1812502f2033407e88f9173a31ec48f84fd0e6101862bb814f08fe0aec030839d17f501861e992e926920df4a728060873b15dc0a7804f18a229dc1ce8c7a80c3410c0308feb03a6076c7d98e5f20f115de4e689d3268626722b9c31312e50fb60a783ec8a630c6c298455f863a0c4c572453186262b8a290c31315ad0fb618d897485d70744175421187da1ad436b86dd0976047c5fd821117390fb6412882f261e46f49bf41d983a20cd434b85211fd241042e983ed03b2383a242c4851fc114264d8835513a9138623f811e890b1ffca7294c12012415c14c8e9c88ff31f419a8b9c876722046c442d3876613846ee81e51e1d012e025848482a31424169847f02a1148619a869726fa36bc8209077027256b40ed81e51c0107260e494f92b5a151435f92110dd514261698df503a6380a169ce0b08fe3e7a00ac1c9038e154400a82d28a0f2ce4083898489c30ecc0f081df1bcd135e2cb857d221d11665678ae309fa2602195cbbf15a62f9c2d68bc085af0cdcb29414f829e0c7464384bb00f629f418992091801053e0a7831d00f629ec03d8a472482297c53f931f14b5053e16b8147063a01ec189832b2c8e1fc43fa87eb029e297c348853108a62fd494d831b254d0cae5ff812108a60d4c1278c5485af0c7416b8107098a0c4c19596470fea1fac22c84d72c8e1fcc8c4968114be2ff226bc4bb173e2dfc5aa934e88b32e5c52f8bf686572e8462f8c81066a0caa202c97f1e950cae2fa8f4b0fe61da48c488bf052f1c0c34587c3020a11ec1cc8405052d0bae2d78c5285af0b5c25d832b028e40a43f890e505d60c4c26b42eb889a0b5c19584bb20521fd43df87eb0fe61da408384c508920c4c22c83352cf622fc5fe8bf5020a0baa22cc4bb20521fc4872814726b90cae16b807b14fa0cac2268a78865701ec083844914e2131428285330b521fcc3fa87eb0f7e34140828a47066a1a4475a42d780f60c7453d8449062631547208bfe84230b6c2e041078e6207bc195810707a64b6418e81770a11053e872935c820f07bc398831d065605dc85487f50fd61fcc3f881470966141c16b8705116a22e45d295390d6a46248ce84b308b21414290868f1b0a4c3497f86ef22ba1b54083858f0ace13840a785db101a1c942a182110cf90cae259807b02ee29f41958a7f148e0f4c086869725b237ac52d85b7104e0c74b3d8a7a865701ec0bb8a7d09664eb452341ef86561cc418e81ef028e0c4c29d82a3068a4e8c5bf8b1317fd14ee1898731063a07bc284d0a90fe243940a385070e0a4d72283c5a11745135e9038c0087e716ac67c432b8e620c7419584d707e632245898ba489af32045898b9e86570c7439881ef80f629ec52384fd0626296a03dc07b0656019462683d31726135c624850703de141425d88ed11d619442848c3d123e14cc1b087f517e61facb3d92a318961a2c1cfc39f19ed07be152807b00ca311c26b807b00ca312425d88ed11d60494282817d230a14d43f987f50f861fac28384c52006247c1b08bf30d6e2d548fd8a6715d630f42d3807f0892183c0f7843f07e230fc05093311881141e28284d700f601942838c48854b0cac15244d7865601ec26b84cf024a0194626817d06320c7c3018bf30ef62e4c5758c4b067a14ea26bc4d7099e0cac092807b0a5e01946218c4d06320c7c35e934b1bc22fcc575862d0382157c21f8c411b0242a422484b10fe21bc461f455f80ca01ec1958c4d063e2bac4758433188e0aac9a5862d0a0a0af461e453b866a4aba284c453188d141ea3f87f30b6e310c9318b92865701ec032832b18921ad425d88eb0e4e23b42828509123e0d14283843f08a631043bc93f48a0f312435a8c3d0b22311c2228506865701ec03288eb0e4e) (ReplayFast.packedGroup 6 0x27625d90d906f2124c3d5882b237a14d428092bd12c501b637a86d3073d012e1c68c4880772e9c5d88bb717561b445d9400f912e0194429400186260004229800e8003117c2628129001e4b2427680010a9e146c025803b0e3e099423a403b8096117c2628129001e4b241e780010aa2146c233871500da56c423983151b7e06cc6bb93c9007615d41d187b70f0e06b410f844911bd01b622f84c502524b246d9831522ae354c0d988df1aee099c1718d3d02a62672025c45f098a04a400792c909da00042c6851b0dfe1c8476b8dc7079e0bbc233833b043e098c125825d1a7a36346bb85d9006615bc2858dbf08e60c5408882ff05fa360c6dc877f299234ac0eb83e91b81009e032807b1889003e18a8313098a0004025800f0a362bc423b80270d9604a4036936703d501b6390806d1c11012e013851b025215542a9800f098a117c08a81d9013a012a0ecc6cb179e16748da409d813a00040ec81eb8c3e0b1a0efc331064a270a0ecc09d0a361c4c262845f02520f1c22b409d8a361c4c18c8115004e06cc2aa855300020ee415f81d90c26175404e8db31aee09041148d3d2286363204ec027022a076428d85530aaa0ee4309812908be131436584b10796454c08a92d306d20dac04e41d98aa615541dc800f0252131428d845f00971c845be84ed097e454c1b492d2804f0c4c09480010d96131422f80270b3a012a0e2cd771b82078c69540278d9604a4000800f098a146c22f80270e1e071457881d90097012c25841d9822a04a41e585a30272027480b92d2838b1b2c0138715025215542a98001001e131422f804b09620f2c0e2811508e600945bc92a0838b04a422f84c50d960004025806d0961027e518806512ad01b607880f31bfd012e0798d5c804f146c09480010d96151400784c508f20eb408a9127004e15542a9851b08be12c41e5802516f2012c132833a80970fd438d84f901c2027c125833a8003131422f81290d9615542a98545001e146c0008313062a06cc02592c909620f2c0368479075a04dc08a8139224e00945bc80f5081a025c139833a80db04a422f84c50d96012c258859d22a64fc428d831503660c4c00087150cf201b47cf90571fc2414482a81d70ca607aa036c12908be1314365804b09621674000831327e21c5433c91530a360c540d9806d03d6055c84a8655212d02762aa855302fa461446a406d8a7204f41b7404b8a360c540d980010b1a0bbc0368715009602742c98d9d1b060a1c6e4409d9b8e36746bb8d831b82158c11c877f1a5604f46ae404b8b3e166433c8d9d009635da036c479004f04dc6ae400180023cc43658129098a117c1898315004e454c2cc83031af635ac0368dab1b6a07845604027862a0c640008f31098a146c013809d038a07646928d7d02720fa423b41d98a3600047988315004e129404e41c59e62365c28d8d251afa0dac30985d2804f0c5418c831300023cc43658129098a146c22f92c927e212c41de83cb038a1a2c01381d917d61fe4560853900ce04e41b58477089a0e644cb898f132a4a6c3e0839683b3009c0008319062a117c262812925924fc436584b10b3a3cc428d90bf0cf22c845618ac11f8a41440e98ff6804f003c000831508be131409492c927e21b2c25883cb038a15542a9851b0e1a009c2b490a5247611da013c00f00020c4c18c831508be131409492c927e21b2c25883cb038a1c34798851b03b2009c1b588f083b33cc428d845f0c263234a058ce3114a1fe44cb881d1329071679885450a3611e41d681150272449c29c8ac1038a105c3fd88a4838b15542a98b7917d502762768720800300042a794350a360272000c51b0002027618a81b28003000430f86150d9615542a9800f0252131428d845f013a4b242588af107960454aa2409d84b636746c694bd05023722025cdc9094e07146e081e1164d000628d800f0c3e09bc025870d004e14a430a821f098a117c09483c708ce115c04083cf1aee34f46ce8d2b03be000479d874f1b7e1e0496b88871b81012e30f8129098a146c22f8479075a012c96484ed0e3d009e262845f02520f1c04e86cb0aaa154c96484b109f62bc41e5809b2475003e01385a1022e11e434e83b10a36004400781d908be1314094851b25f251bc2d08027267259441d7800b078e17440c584568ba318542a7821d04ed0eae0f08dee804f146c09493390316003c00883af022e0ec423c85a10ba249ec28d965108be04a42628315004e4ddc189946f25f2430400690e90755174634e851b0dea1b2439c887d0c8638b439043ab8756262c2e885da8bab1fe456089931322265c4cc85d5131d176e4b889a7135e268c4d589a10bab140468745d180ca17441988ac7175202942cb45d180ca19fc73a80a5160116862d083130675168608b84790e2a1c3c1d8851b08be04a426280270d3a4ce41d78011001a003c00590e91062053474785a10ac217b407987d28b8f25d42e2c07b023d165e6ea8e4703c639f2013c11708f21a2c28d8315062649ec262946f25f20ebc013800d08ce171c38a8597043e43a4088cd771aa6371c6d480f90ade0b743b281108b2f165c2e245c7822e11e4345927b0a361314a3792f92ca20ebc2e38db31aee34f412085c48b8f14ac29485c70c2a115a2e3c4ed0a361c822e2c52d0a521fe44c889971332)) (q (ReplayFast.packedGroup 6 0x13c0a285590a9618a47248019128e21bc49385fb014a39fa00cc15d072601bc6fe81d88023091425d80110046007c00c8313023621e4472807b2412222208dc313048a12ec027814f10b2046c0c3886528ee1fd43f5967b10ad061e0ae80fd0ab2152c0c3411b82ba046c90c8e48830f146413b415d87460cec032855d0236152c0c386a70aa60e5443b815d0b96106484c415d82ba10f407e433b82ba03f4220836b030e246c027815d0ab2152c3118e8b115e0cea1b5c3af07620e8c027814506d617dc2ac854b030e0e2a1d8c3af023647d448c43af82ba03f422083c1075e157408d854b030e1a9c2ac890f0c420ec21e0ce8b02b90ebe1fd83a302ba03f41e0843d075d0f062a581870ab218842ae811b0d4e0ec602788ab21390ebe08d891912222434b328916874703f4220815c872f2a9497342458236240a0aec24502ba0e5c1cf886112222c4c45e439f80ca21721cbc11b10ee019448c4395830e046c0088023003e006443c88770d1e17ca122c4d502bb05740278145048a3a641ca85f710e50e5602785590a96061c74c838b8c460cea1b5c187023624dc4a6433b8aba046c2a581870d4e22b484e424582ba061c43c415d809e05140c3853b128e0cdc08d8941091e1cc42ae854b0d4e00440118119118e06f4931810d0fb23b3c0ae883b048a1c0a0c3c11b1e560dac03281871282041c48c418786d60194795818706760e2c26a88831242200c3f883591d32245a1c5c36b1e56013c0a2810702ee24fc08d80fd0ab2154c2a5843b087e249c3128e490b96248c2fc80a51cf50dae79581870676046c0088023003e006443d88770be62144437836b06264f1c42c436b823621dc43080711e1a18b406f8394830f061c42e807b11f5061e192804f028a03f400885590046007c2a58019030e1104a8384370c4a0212192c32510b90d3e15695e0867721741928793020e145c47d432580ca23b20dcc46111e6316a08dc11b009e007c74c85590a960d0c3128e4903720cea18bc04f071605120dcc3170236013c1a18e491d3215642a586250022007c10c8325058206e41a7836b22bd0d0e21d80fc823703f421d8e9901fa0e4c08d86ff06860e5c032887310ca44b4156904d073610fc431439782363cac1cb84d48687046c79584d506860e5e430807b11060e4ca198911096603f429592092a2223621a1c0fd0dfe3a64032887310ca44b485487f710360c5c35e91b50c5a2d9c7308145057210fc42a85ad10c50c5e74c80e11e71046e79584d522b23a6407e83930ab2152c310811b00ca0c5c439886510f20a842fa9093087e03c443189131c35046e795811b09aa2484430891b00f62ee444143179e563a6408d854b0ab2188426a915901fa0194439886510f621e42fa86ef20aa10fc159886310aa12e4924831710b1046e2a58e990ab2188479584d501fa14aca88870b231a046c1cb8065068621cc4328879055a17d482a439789aa218448d8883080a23621a1c2a11d320194439886510f221447a58343069a1ff419687ad028a49e415c8854871b090c7cf436b809e0c941bf81d8869f15642a583410c52076219dc219064b013c0a280110a9606f45bb42e3809e0d02143c3d311b909de4e084390c4507662ac801f0432076213ace4504cf09d40a2425b9f223e741708ec2822304449199009046241520f5c25b2405076613b879f0289072e0e5834d1abd072e53f834f14dd06b621390da82cf10bc78a4145931a01945b0831d039626340d6814500ca2dc40b386ab0fa23db20d6c1ad16d5072e0d686ff224106b64c6807b148626340328b6106262d7c4c68d4916dd0636249916a82cf06345b041458e8e01944c64111a466088c11e902a819f256c0678fc904623e3a067c229048640aa007d22f001e18bc42d409d8af625d2036cc9d00ca27ea00bc06513ed003e9008001002e1bd4917851b08be13145e786c90a5a44d48da806d0bca190400781230799003e37a851b0d9246d4900845f098a2f3c000922f002e3f1c03685dd0e361a2c29685e5028a190406783230e760d1489a8319013a003c0888167035a25ac630831512ad06b60d695f7143106b6b248449141214043cb416793be278c4af89db0976059a088c6f50a361b248da920108be13145e78001245e005c7e3806d0bba1c6c345852d0bca0514067864106461cec1a29135063202740078315022201940d68cbd160e32a4afd80c526f220920d6c51b098a27e408283dd08ed04460328a89151a28c428284bb238501b632483c100d9033e28d87211cba4e5a04ec6f50a3601bc3908e5d1f8e4e5c8da400fa4020004007406d898a3f1c3be8560801f005c0078065245e311a00bc6f5245e4af425b83b90c7614da007d22f2402005c007885f0d0e278200bc6f5245e000422f84c5179e48043648129002e4af425b806d089e1cec43682fd19b9005e37a922f0a361b240e5887100de1c8472e91b5085642bc30c8e2c801f0c5491792010d9204a40888017003a003cb4b887106c2476c036884f019e219c04e925e822348bc900811105fa0d844e78cdd096d04463f189ce813b0c6492881d10a3606cc37a922f00024804364852d0252131422f8137027a11e423b91570d161a748a287e50a720a84088809d068a5a5c3a0830f0a2a1582088d22f10ea0b2c95e92bf096d) (q (ReplayFast.packedGroup 6 0x13c201831d02ee0b140a2821b16422fac04880bd2296011c23d959104e100e60278145130e26044bd857312e2261428185fb066612ec1444007863a015c01c8229000a001c075803b01a2015c01c800704520624027814500b60744027814521de226c6ff952101ed016e2cb80fd011a0904a9a8f8e807700e4003822903a2013c0a28ae70ba600ec02d808c807708a40e895b9000e013c5738039028a00ec3f780ce81a3001c0e8804f028a034407194a11f89038e0d08243276a42542f187ee81a3074402781451cfa091c1209095290a3f1202bc039000e08a40e88189009e05140718081063a44f408785d308fd00e61c38007809e051400380d10eea068c114802b0236182438c871103a2521418e80391f3e35d47e28d7703b607947d88f7f1bea015c237411b809e051408d848d031208a4189831d000e046c0a7804f005600e40e8814521de522c863913d036e0d7c2a2968509ae2d2c1578e0b1fc20774828414f80560744027851d029e43bc10cc1ed243d053e02789070289046e00381d10312013c0a291072a023562068c2e3000d00e60e884490ba5001e18e822903a2013c00385d30072016e22495428073013c01c81d1000e47b40a28beb012208a418e95b90431001e01c81d1009e34bc0088039003a0c7411481d1009e051408d809101a235bc0a780812442119402d80070656068c07b92ab1ee9001e11a8fad000e40ea11ac245046a090c82742459f7e08f47cc414f83120b4a07bc1d106560cc407b411b80720c7411481d10312013c0a28b7b021e14e471880f4821f0744040832b0a4203de0e88df7143e16b44f840d1a28600e60e8804f028a00e418981890235015e008801d062608a40e8804f00e6016ca73846516f2237a01cc04f028a07440a78229063a502c010803b1c1a14340ed80388077104caa1403983a2013c0a781450a1a0f9c010940b063a0c4c1148e0d0a72075c9558081027200ec0688f81066215a476182451d263e5c16c80390afe015c04583911f2244bc34180f70d5a119c0874271809e4ea2122c4e31f2508a610d82c503a2013c114822d9a5e053a114c2c5009e0e140a2421b809e05dc1a04215950601944b1415585c60cf2084d2731ec103f607e8229093903f67d9822f1c8d02360468fb31c8e091c7e4408d811a042483e408d8486090473f402b81fa013c7938389009e05140158389011a3da2083c04f028a1dd41a040fd811a03f40278145070e0e246ac40fd81fa0e1c18b808d809e1fec189804f028a0e1c18d948508de0c7402788df0636451ca42837d070e189c26f808d0712007403793892096073408390a3024a0d6c7c14107809e39dc0a2408d809e189c0468731020e137496a83890e2a1342083c04f0ff605540468107009e506c18982d10c4e05143ba821b06fa0a8c2849602811b013c31387150e321c4422f847919ee594423a85e30bba08548e69301070e023210ac04f0c4e1c6438a871119ee11d42f1822d02ab013c0a2838708dd041e02786270e2a041c0aa810508f105560278215028a02941918154845b13743a64215842a0c4c5fb4215938e013c3138389009e05143ba871500de0c8c62e807b14e6048426f8c630d720d5c9d089f905f23db20ecc6bd08d5071e30a814481ab140c25d80d4834b3cd478a822b1c6d067e094830e83373c547a682df1ed9007600e806510b506469968144803b0074475414d91fe22ea010c2711642051200ec191070e066c02781450eea06740cc846f1f12374c0cf801d1f3e402416f822d0752416200ec19d0332421c03781990042007473182210e22102c6ba8d7711f2216c27d807b0299067e0ce8199033e3eac8098221206d066e1718191809e051445b8191034a071c0ce819b0df9071e1998904832306440d2c381009e05140ce81991f1506460bb88b7009e05140c8833110b506460ce88fd054624242ad85550c8e064431a901a832323f4484855b03361554323863520de0a3c7f341878a8a51b20aec011033a4ec2065c3c9019649620a7d485036a011413a411b838e495c0d2904b08262c8201dc08100fe44f419585d31c19008e01d83130312013c011845f098a2d9408d82c1029e56b49f194031ab5053e02781450eea0c4c61a804f028a3c0478b82291e39046e01184c50076013c0a2877516ca3e2a011c023020e267201dc04f042a004402781450eea008c189803b02361d0c0ce831b032234bc875800b0036024404d8d29097e3a3c083899b12b20d4c44f83811fdd046e02787fa8077013c18d8d2f028a1dd40c4803b01fa2fac86580f481fb013ca80403b809e05143ba831d063634bc0bb80810ba60cac2424023973a007ea4d8e3d0316361c225845508a2110c01d8065135e26ac4d089a513464e344d4401980322ed403289ac803300645f18313171e0c6c56a831d17da26b435b807b0f8a295a00cc31b15aa0c74027814500de112ca94845508a22f343138bdb17d20cac2e98bc30bf20e6c4a9908d01d64b545a9401190ba0574008851b064a1e4c1228393003212ec18984c5075a11dc3458105004640a400f87f52d1e23a2011c15d0022146c1c983ad0d160064282807b064a1e4c12285c1111d007e19280190626091425d804f028a03f417d9539014a10ec46d401980220c94a4d88fa80230e7c47683430022) (ReplayFast.packedGroup 6 0x17c19e8149040200120a4c6811385017e02981af0332017c096c17d0149017e226843b1d7600c402983d3036206bc0cc873706c20e74168812d0192031c00c844908ca040c02f80a908e20c7c356412d80620f4c1ce81f904a202ec1e6817d0259014e05d80310292147437a843b051e05ac39b839d2b0208140048053089248ac277817102fa03d20b8c3610a5e05c425886e7064105ae0a4844d08760a3c01886f50a3a02ec2978431083613bc27b92dd0d8e1cea0a4c0bb03320cf40a48267029f17a410e800b0036052c11a4149889a049c03d80bb0c5a00c42f8817d1d0e11241c181a912ea07b40a789e50a0605220a7c16b029d07b65fe80ad1b1d05ae28182b3057a27120a7c42913e605ac15985ad1fb505264f082bb13ad01d60cc8074825b066410580f500eb01d4102412b868e3112093c44b01f102e6063864d0172034c06e82748173066405c80e104e9044e1fe83b881f3085c4e64031887600c4226864a8063001c225844d02ca00c403282a51982044c24380f920fe0cd45d741138c665a42018c44d02ca00c421d85128077160c1084031889a001c01889e708760594156864b20ae03cc7b5403181f2112c003803113be00ec25c844913ad00ee28186ef03da14d2018c0f9089a0594003803103320fec01d8113025a04ac21d814f0c963a0415a907f065a000c3ab878d055a415c1248261205a065484d403b867a05240a5803b0d020012089c1650432140c3e687d50fe214cc0be812702e6461405f80cd022611244f680db036d086622589cc83db1fc48ce88430e59044e4dc89eb253a041424a89a481f3112c018844d000e0f244f28a2902ca18d408980bb067e03e41d8907e8227112c018844d000e0f2451481650c6a03e47408113067e41fc123822f21363f0481641139452279431a82ad20ae0974340907e81f310ec3254031889607b4018811304ba10ec07c8065089a0594156864b0a26415a0f6c0070de6147410c8031072601140fd877682270a3c05d839504ce07b4151843081f303e40038c4481f3001c03d89c28063001c22683fb06d60a3c05d843b04a21c740b2864b072a1bdc0f686f90892161410e844b21fa006c23382d5004e144c740907f20d23bf400180f900620b6408941a3899e068a1e6c0b502961f5a1e4c06500f632fa1e3c9df13c6275c4ed87e713cd0f06027833c87730ec44e143b59eb255cc7a143b1865a274a1d7c56707a2148a1d6ce6d1c420b847414165800e059210fc6b5097614f210cc21f043108b610f822c8423087c88a414584220512172c21f05c9013e02781448437086c0a243a9843e53ca0fcc1f902890e8e10f8aa082ef05dc0a2406380c605121cfcadb02890e767298144872b510c0a24393843e4d7a1c5c21f1ba50e166b981448703087c46f437d843e4d821b5c21f1e4d0d6e10f889a86af087c8f64353843e50121a1cd2302890d0610f8ae68677087c8dc4337843e1d0a199c61702890cc6aef8144865f087c3fd40d181a20512195d4db02890c9610f8d2e862f087c7984313843e4c22187c21f29090bee10f940685f3087c8a542e3843e43ba16bc21f10250b4e10f90ce804b00940a242c78c160512135c26b028909b6136814484c309840a241af835e05120dec21f03790996132814484bb09740a2426984d20512129c2530289095e12b814484c7098c0a2425984b2051212ac255028909461288144849309240a2424b849605120dac21f03690b0610f82c6857f0afc0a242b9843e189a05ec21f017909e613c814484e709cc0a242af8c3605120d8c1b1028909be137814485470ae40a240b38166051205bc0b702890a3e30f8144817702ec0a2428b96360062144c2312001086687794852942086205cc0b9014909de2ca8f551e1208e479b42718bd2008a008c011255108460088210848b00444184235802212fa114c0110b71086e008828a8153004405440878022021a0f7c0110f5106de00888d483470044351418980220cba0bbc0112031018e0088062829f00445bc411d8022478a08dc011123d01d60088074821f00441dc40fd8022149207bc01125dd038e00889bc81a30044aa240a580225152030c0110b79016e0088b6880af004441c403b8022488201cc0112429009600890ae804700442b0401980220092003c31b000e25d401d802300320c4c01c8007031201ec282805700b612ec0308a3b17fa4e9c5a140618312001c01c803b003207bc0118057009e0514198805b06262ba425d807b10060ed43f887f30fea46743b487eb0db21b74345865708f2041445f92672616290202dc50500f60c742af8a3d191e2d1a01dc019000e0fb200cc31d0072001c02d806108a2112ca9487310032260c4c3898512f259944bd401980b60c7403095290d561cc402780390896189c22885d300de001c0a280a500322b245658b9f00762b4a052c5d306620e7483d8b2320ed018602d831d0072001c02781450a62260459b8acf16722cec2fb83330d6e1a4428882d7106e20f425e87c7162a112458e843f014a0474592405b800e526c57a405785460d14027814506621db457b403b866e47fa01cc44d063a0c4c01d845502ee001c3988507007214ec22c403b8022013c262845502ee001c189801d080600ec02b891f00c1015e162804f028a0df46b2403b898a))))) (q (q (q (ReplayFast.packedGroup 6 0x57e5ab859300de007426384550a7e112c76681ef02be0c040d4415f80de131c22a853f08963b340af41ef840608242dd85c304f2008446481ee863717a42ee8020860310f486942d5866a270a162c1ff0581060e27884e50b0e0c6a015c02b08be11249a241538ce62dd2015c02b068e0b14015815304a2362c3dd8e69079e0ed20a9c02b0f7600ac01f8153040256620a9c4f109ca1c8c734804f092e00ac72f845f09461bac16a836a805700ac24b84a107e239a416284f109ca47ac38f8152815b0aac0564153a3d60b5422f8d3b030636c46a8815311090b56232846305aa0c02015c49709420fc4224802b009e00541ab43b5802a013c05c846308ca0cf416a86ff076a0f241e685d90a150d5e8f584f109ca1c6c19e402b86ae172401543cd9a5a34e41708d328793353c6e182e11b450ed66dd8d4d05c23682180c25f0d020c021b5c9391b950b1602284a1092e0394162431b8e424842180cd4b1b5e0b846cf42c5a4360fc2153c2a7005d03fe37484b1060203fa118c2311cfd09de12f899e845b410c2bb8e668303097c5c98181058a013c05c822d06d604449f38776845b0b1402780b91aca0b1405c80e904f1060605c82c50636013c116818104ee450c1da42439eb23da41218f148783205c40f87c9237a1084269853282ff001c0bf43af9e360082017c02f075d0ee60038fa884e3067413840cb80e6032a1d8cb7704e50e7600e8526860f1b0c1834395800e1bb2137c77704dd09e65f582788707075c6fd4371809e0dc2120c95f151a0fac0608a4883030904270823b030109062708f3704823c121bdc07b12ed0db64f1807b1979089e72c82271cfd0d4e71b8f69047e3d0a005c00b0e2a101a005c6f306a6002c445837d07123eba015c02b0de509c62c98270868f08048b141df83be014a19fcc0d00f626ca19dc6f507390cb62bc937685f71bfc1e041bf8632133c18f804f067a1b941b1915f071e0bec0df82df2262097434d431783ba076c70341bf837e20a217dc319009e0cf41b1915f071e04f409c831f040a0c6499a80b91e8e3c2c16e8eb885bf15ec15a42d780aa00b2140c0650226257213ec4cf0dd509ae09d87e484cb04c409d915284b704e429c4015802a071c1e0425986c648fc031421984b607b60f68edf05be3b820f6c2dd1165018e1118218802b018c00a817d03d9018e031826b009e0cf405c87150299085ea6990a084233e3c1088edc83db0054031826b017207f40f6421185d240ba0fed2d10d0604047bc8174802b018c12c826b04ca005409e816100fe120417f8d42802b018c1358265009e07f40e8815104220bfc00a421181720534adf8715207a1f9437384c50d5507f6031825904d6099405c81fd05660b5c10b8edd04fa0a0413d827f1dee3bf476a82111d090b5e05c826504d6018c15982591f1e09f4140827b04fe580c7e58f7f04223a5210bc0b904ca09ac03182b304b20b74809827d050209ec13f960320d23f9474f821186064d4a0fec04f03fa1c5419e41fd80c6096413582650172013c0fe813f05b2084418c831f05ae005493d91cf05063b341b3421184ca09ac031804f04b2085c10842d99f3e3b8c1749058842302e419082fd05fe0a0c32e8210842f0c541b1821683fb018c13581fc85af02e416b82b5021a0194582417182e20ad40328a3115b2390457f406380c6041412c82650646013c18a813705b20bec0b882b500ca28c44fc8f3504fa3d0a17dc3231a62171a16cc137027209ac132963085af0c8c0b882b500ca28c48198ad8856b255c089897680c704ec09b813104b20994031903d1d223cd46ae8f43262209ec7914063809e018c19e428981720b5c947421b9f3e416416f903680c704ec09b813104d6007405c8323009e46ec16c82b500c60d9414481790b8a033417d4063858e0abc03180390962167410d42fb82ca192c2898fcb20d20b7c84f42d9817230946d382d79aea0b7c6e542bb82123cd215acda91aee0b7c6e642b390963b8a152c38f2c090a5e24c84a90285070e0a68137033505360a68fab038641aa144c38f06ce099e8458fbd05be418a124d05f05be420a111c2231f760b847d1422385d20b7483042199dce3b2416f8ef4842f46ec99a80b928ba0e3c108d08b1f7a0ba477b41fd817207b67328f1483870ba4775417180de28e40898b0682d730946aa8d4505ba355a0b0c167017105267be8ebf05c23dca089c11300ca26c40a481c300ca0db4191833d001e272c1a691a48293070c032832302c1044e0898065064605240b0c1ad13a90526089812100ca01bc19188f51439049e08a80188227019403789cd02260194191961f13a1044e1a4836d067a019403783230ef627348d289ca820f46242fa82968173041c029405f80721cea029c37b133900ee01d8053208a088c80f4053847a0a2201dd06d202a089c81c402980a6049c03d8031089a02e401d851d0dea1bcc942871f00be0bec16b8103005101d607b8e2f003100a6379830f00ea00a40ef899c8173014c018844d029202e419f833b25d2147421d871b1d76161c18b86ac817300c40b0814900a6049c03d80310172044c39987db20e105260298031089a1cd43799285249a044c919800503fa0b0202fc0c70799014e018805304ba049c03d844d01e207e40a4800480a7049c03d844d00a6) (ReplayFast.packedGroup 6 0x17a058c0a700ae19b42c980b10ba5075e2a481c3014e513c12b824b062a083416880f50386094418a817703ae013c05c813704b105de0e181550dea075c053944f04ae00740bb41d7814e17a40aa801d0e2e15e401c827082db029c2f481550386005400e81ed242d029e0aa86f52be2015c0e1804f0642029c10687390d860b4439e852d04a202e480b81d7029a4d640b682b683af070c0aa804f0dea1cf480b8de92be2015c19080a703ee083439c86c3095612bc296801d026e075c28d8e8f267204540b7822883af070c168805704a202e49b4821d1d6e066a053c1550dea070c027873d002a092c0378679014e31e480b807b139d07560e180150496058633c80a702c9055e1288160814f055c84b90950caa414201ac0350fda43cc05340338066085a0e6d541093e1cea0e1c0070de5017e00e83d300bd055e0ab90550ca6196482b41c1825e14bc3c841bf8172369c6ba82dd1aa10126024921a815b02b44bb41ab85aa312a0cac2c504c100862a6855b0c4200820b8c00b045905ae0b580b882470dfc02b832105fa0b0405c825d0385037e15f80e904e5015e02b80df06324cd208ec1d505ad03fe05c83351bf203fc16e81d71df103fe6fc82dd1da6078c6ec40df82aa015c18e831f099e007406f8d19048a03fa06fc057063a0c6409183650dca0c7c0378171027203fc08e80df226105c6267831d0632048c00e80b9048a0a92091c319063a457c1b18123038206aa098c07b031d0476037819d00f625d207fc0570de606fa055cf7f05d23fea02bc05702a901a682a8e67209a402401a8089032a0ffc055405780ae457c18f80ff086250cc003831900de3d6c0348171002a097476b8063023a04c40d4c0df071d04c605c908b20c60b8477b411d863e133c0828137026239a47a292cf2b960e3c140869b052a25da02bc31f01fe001c02b92f303b209f202bc319000e0d9407f8319063e015c00384cf0d7a4d2c375811d035105c688380b9061e0d6c119411da53a0d8a07fc0070de602e40e180151dae0c641448057063e0b442a485510aae1aec08e80ff07c2173a02bc0070de6015a091c06f004d037e013834a80c713ac8ea4057802a3b5c26790490632114c02b85410d760b3c222812280af0074226801508a60afc2678433063e001c18c80b905a2015c33c84450c5a018c03980df020a3d1467b851b155e13e40bf838f06ce0b34818817104923ed20b8c1e50755037e0318073002a015c18f831904fa128c257849b1dae133c0a180df1545018e15f801500ae19e4222801d099e10cc824806323de193a031c31f0632133c82481cd057e005402b86790c5a1114168801d089a114c2198007017213ac0bf838f06ce05c4111806304b60b320b8c01d08660c7c18c84eb02fe146c15f8445220e05c409b813926d25742166c06f0646067415a809f126a21020b8c01d099e10cc18f8007063205fc1b3838f2092073415f801500ae111433c82d108a63b5c05c8ef30c9e151c0dd8171007e0c5c1e481e51bf5015e18c82d1002a3b5c00e84cf0866412418f800701721b8c02b85bf09ca139c27484eb0a36008c0bf838f06ce11141668dad0262018c3368f5b0bdd0b3605c80091e8a4d04031421984020ea20f6c69d0d4a008a0e9ca3f02262c320a4c21903a605240ed82cc83c316cc88280f483a707b40f081d30619034e02483b0810f034c05980b7010d0a56191811f0b8a0e3c4fc8a6e8007000c14a430d9da63f8c1708ff4859b3f0c76582e11f4907064d8800713860c7c4ba87db253207043d187ab0f3646f493282cc84ef001c13b4307939e001c4e189bb21510c0622f8664832f0d5c498807b032d0b2e1ef89c2856f1c3c38b8579003a09c425190b7007109c68da82711bd20c1a093c117024d000e87a8002854f575c22b423fa14a0e0c1394227824a1172086c10d1961084e4f189d7110a084c4ec4225806a15b41ff90f6837b01941e541b5817201bc63c8bfd059632e415b4197838226ca0c0c181173d002e9a8800b044e39fc0cb823d1d0249d473a400b854208fc11d822520fa40ac05c800b213a06d402491c9063506d611f8415212606f40da857d212a0d1c0f48e1b054e3fe20cbd3510542089c73f86550bae08f473a80b9001610547418e790ad60e441d681d1060206f42a4857d24aa39f4736858f032e19ec2d8854304021a543d8830d1ba90c0605c804906010eb605c81b506b60c068e483ac85d71bbc2fa82ea846708cc18043cb817201bc1918a93028e549491a8cbc875f409c84b82931fed0e0e04d90e086db02e403789b306da277c65c8884833b2c1c0328980804306640ce802084cb09941d7437b87060dea1e4cd910fca3f621dad0050e5d0ebe1e5925887070e0c7f681d51c250e0e0f1838286f73ed47bb81dd1bdd0dae2738e1e86af0dec58343359f8a3dfc0ee8df484670eb4119909d0637419c1708efa8603404c76e82e1205d067e0cf8320823b007408e827c83e30f44404875303e1024604880bc841308bc79a415f80de1dba057c4c3000e115471e80af0916061422190d509d2057c9a441ef86360eba0afcebb030e1aba057c01d08aa131c037853f16ae112c76681ef02be13a49a4917708a202ba0afc15f01e643520afce3300de00745ab84c708aa14fc2258ecd03de057c01084510351)) (q (ReplayFast.packedGroup 6 0xa019c01b002214bc0e18015009e00fc0098315006640ac6c58e051dba4024135825d1faa04747c740338036004403881c3007e00d4131825d057e00cc6ed929d1c423b446118089006e3be2019c01b02aa070c00a812f062a0afc01c871704ba098c297803f027600cc70d8dc51cfe3f240448037212a4fc42e683b2806704ec00d812f062a05f474380e102f205cc18284f30606070c15f816504ba098c00d852f007e004c43584b11e5a0ebc32985631d5a37cc7408fcb011600ca01cc17d00c6048c0ba403580220c5400d80710a5e070c00a804f007e3b8c82a8d9b04d6176401182690862346473380890069008e7058fe100aa05440168f9e80230044011801b03860054027801d013605fc15180fb06ca046c02140118022008e00d817d1d7900460e1804f003601c401f83d302aa00441b6812502fa461404d82a30a5e0054009801d237604ec7a28043001a119407d820b019a00e4a25871b00461ce4054922b08a606d40c38fa7013e09a41568068813f02e4156821a804746840e182a3002a004c00e87370d8e0dac01181b101ae017a01cc013003a1c5c75b84fb013e0fe4361803927d60e1204fc7390a3e113436f40438026010c06981188023013c092817d230a026c151852f002a004c00e806f08be485c08d84c52596400c0db8395046a004413284f701ea07b42f782f3017618ec8688326810b070c027818e80e3070c02780650262006e02b801b12ba070c027801b0226270a00dc1c3009e01bc07c80650386013c53780710172200c3f985b724c6006c03281c3009e310c0aa84bb0646020c08281c3009e200c3fa87eb00ca11e428d868b03664a8c18a8bf280e3070c1b8401b80ca070c0278c4903860054009801b057e0ec4038806f0386013c216806501420c8c165936c80e3070c02780a6803702e400d85a70182070c0278a930162017c151809b010a174c22480d900e2051c09b809f067902c60e1804f00de0c8c05080bb01b201c40a380b1026e11e434586d7104e20bc3b491bd02b6200c287806c81b301940e1804f017201bc21682151516141425d947705e2299c3f98a5d0d6a46242659681001e1042058c1c3009e0a7c03280b900de0c8c0a3815b0ed21dc43f9883f100632fc1db86910e05006e00d81c3002a004c15183b10176028402780a700ca070c02782cb00de0c8c21682150a0a12ec3cc9476814f03a4038401b8386013c19e803f010a07140e1804f0136019416580a70036117c262800f0fca072c1b4837a803701940e1804f150e090400d85ab057e2a2a053c0650386013c1658085013600540098071026e027c06f81bc813f070c191800f08f2047c3458505097640a43f987f50ed21fac0ad95fb0142059415f805e810b070c027809b00ca02e4037819d07c6200c58982fb097604dc3fa8b0503a611e43f5800f0d164e6c587407d81e6021201fc03f2c7e01f402783870712004c79a8f1504423d0a03ec05700fa0c8401f813d2c7e04e400980b91e6a059c17f82fd021101f609e8013040e07d4240403f807e04f471b405f802611bc03e4059874202e201fc05f007e0284009805908de08ac0768f148137015c190405980be016401f80a10026005413980d91d560a6484d94c705223fe203ec01504e5017e02c803f0142004c815801508de03b40d24059807e028400985f101e20ec201ac0b920b241341128697006900fe02c8a61007e08040dd813d0a8a53842364059802604f479a401b802a004c05c832305da069c0d080a104e5004e02f801b00ae070c12882570496013c05c807d02a20c8409482ff0612004c46b80f5027e04dcadf81bf029a4fcc196401380be006c0e1824b04a201f40a88057009e0c8418180590026072c898407d827a017c02b81c3009e0c8400d8251049601f417f836e80fb04e409e81c302ad016602f80570386055400a804f003a049404d8321027a04e40a0883303aa016417e824480b304942978179259e512c02c84f300c6057403e832c8137017c00d805703860944125804f02a20c8417f83030612026c09f8137037e070204dc12500be20cc0bc88d703a9017e00980570386055400a82570496013c00e805f062a026c106809f02fe03d41b28f4900c6046c75b409f82fa017a04dc05f024a07540be883280bf015c0e1804f00960a0402f83230026047c28281c302aa013c1658251017248d44018c430fe61da40ac810508f20c5499a82a480bf070c02789c28037070c02782df00260c8c2e3401380ae070c128824b009e029c05880130036049474381768037004c00d854502da152405881c302aa029c37a852d00ae0944125804f0172017c04f8539064204f409c86c9241a37a47bc81490e2e05ac126405f802602c40e18251049601fc1074013803615140aa80a70dea193400983a5039d006e053864d0026006ca61831525bd006e0aa86f50386013c053847d0bd2017c058805704a2092c00d809b06c605de4198c210641026e0aa80a70c9a37a437a852d01363a3c7438315013d006e0bb81c302aa029c3268de90dea14b404d8e8f26d2006c0588251049602e40e6814882ef070c0aa80a70c9a1bd4296805704a200541258717060208fa04fc0570386013c05c8323013e0ad40898147161648d458240b1814e17a40e1804f02ee02c418a81d706c6) (q (ReplayFast.packedGroup 6 0x3e4057804b0076115462380070886310422588a3187d00ee22a8007088601944e480af0096273c31b953f0896271a014c007013a01ec25c85030052270c4e780030a6616a43fa87f70fd6206c94589b11c6a18b41a74029800e01ec4e18065088a2724001809d097a519c3fe87ad0fe21f24032869300520efc467913b051a0a741b94029889a271a001c11f005e01944e7800301621bfc04e80e300521a041568065007618dc4e4403b8972519c3fb881b0a060af41588075018100a6003811f015e000c058809d01c612e4a3387f71036140c156862d057a198415880490be20a8c01f802908ad000e08f80b1013a111401d800280eb0a8c024403b815e111401d862d000e0a84032843b01f2273c4e384b9072d00ee0668ca7269213e496284ad01e605ca001c0cd023e02c437f803b08761d2c00180cd099e049418f817d01fa050c301820b230a03d417c80cb01a100ee08f80b10dfe1904097843b0006053c003843b000610ac03287db0c82033401d80a5029200c4084814501ca02dc074820b253e01d2052c43b007e133c766403b800600ec15c8149014a037a01dc03b0212029605b80e9014904be066812f06c205ec0bc814b043a03a421d810901be05262c18620828b033405983f7219102c605880e381c6047e003804a81c7001c05780f88163001c025802f00ca0fbc3bd911913960c1c4d840a3800e0d9204ec401000e30f2044c18d2a110126003809c805f0a1c26786bd005e0e74375402f863e1b940a2808501c60124058801d099e10cc0c483191c6618f414386bd0a5a194436781c900860bdc0ed804f005e16d4051828501a60f3c044807108624dd4189811e828b001c00e84330069038e003801d099e10cc35e80e30dd6062418c852d063e07241e982a1015e00d40a28043032e019426d89cc828b001c8e24141800e0b02073c35101cd04fe0038fd281cf109c1bc406d800e276403d806c8047039c011406f800e03e202fcf8705ce4d5201ec057027e017c037803c80bf017cad0413f8092017c82a4021865e0442005c00b1ccd000e0018020827b000c0c1413b80060642098c003072504b600187de8077000c01d412b80060d0a091c0030661047e0018332823b000c0a2411b800607e2051c0030145046600182368227000c5f8411180061dda087c003073d0436001957a8213000c13a410380060f52080c003021d03fe001827881f7000c47040f780060caa076c0031cd5037e001826e81b3000c38f40d780063a8a069c00320e5033e0018f508193000c39040c1800640fa05fc00320fd02e60018ea68163000c6d840ad80064102055c0031c5502a60018e96814f000c78e409f8006379204dc0031d490236001901a8117000c74d408980064072043c0031ce90216001907880e3000c754406f847200e2034c0031eb1017e11e838c8027000c0098606800b000c002405d8006529202cc0030dca1c7202bc0031ac9015673c822f204901463ed806500f604ac19f404f80063842024c0032085010e0018fea807f000c0f7403d80063eca01cc00320f900de001851b1d1e3ffc1728d60806b24a434081aa8067000c7a9403180060442016c0030e39008e00182428037000c067401580060232009c0132056091c72c4013845e08c2008c171000700fc0e1804f00360044082817d024a050c2628003017201bc032807b0219000e01f81c3002a0044082801b02fa004c134825d01ea4d64011805d024a050c262929d21fa013c018809b0406015c1b283d30e7200a403782a70ca200d48c280cd02de055401681b90dfe3db4001856b2166203c878827b1c063fc45b18ff6806305540e1801304d2097401f801b02fa03d4008810526b2008c0b78345019a02fc0928143098a4a7487e918500ae013c05c806f06463a1c17e85c500620f1c27a802d1eda0b842349064805b1c3c38b8eb72045008e00e825d04d204940be8057002a013c0aa80a502ea512c0d7806321d200f40cf855103c1004e00d81c3003a008c15f805f016e04b400881050066006c0e18023057e017c00e810301a2032402c80b90566013c01b83030136074413f81c300460afc02f801d0022041400d8033020603440288015007e004c8158e05005a3e3a01bc011020a00cc00d81c300460afc02f801d02060344064805901720acc009827f050a3f52019c1c300460afc02f80b70022041400d8013003a02e401982d9042200dc052830b04f602ac05c403782fa006a019c01d03fa3b1408080868047015c03880330022041400d81c3002a013c01f80b902fa049494e8023006e0a8c611809b02aa210c01c81fd2c060c0c07f8974806f0044082801b02fa02e415981fd05b1008e01f8011020a006c0e18015009e02e4743809b05464154159917f004500ce00d803300ca01ec042403380ae006c0e182a100be02cc00e80b701ee02ec0088105009e00fc05c817d02864a74262803304262782019c2ad139d004602b80710036070c027803f00223a1c01982a102fa0c5401b826901ea03340218165055a02b2021c2a1002a3af402495b7270219e201bc01b1d0e070c0278843062a05f4150803f003a01bc02f80b7017602941818151033a25dc4c2898912f60ab435a8c9102ca11144be40359c36424c84a802f1ff1000e0e18015002640ac72c902507fe) (ReplayFast.packedGroup 6 0x5e26180148007005422880150896110c0c28155013a000c012811f22f2005c2d6802a802f00dc032814d005a014400b86b906aa17d41da402d80ca00b440b87c9233a4d5c87c8100805b0ce4015c31f0091009600a844308960274001806502aa00942d484bd0d6e2552012c14d0f92467487c8c6326ae03ea00ac02702aa005403785051a250086005833a8033002c08d401580ca038a009c637018a01d2008c40f02c900369a2804d0b123e9c0d981fb00220134006934521fe16247d38013002a006427680c8803300440cc804d0b1200349a290ff1f4e06cc009874d002a0064074810d02121a7418a927b004a17a44348020804b00440268589001a4d1487f8fa700261d3400a892d02c1008699381ec80330044026800d268a43fc2c48fa70026005426081b30332002c03b92cb028600640f481fb0042094caa3816305750086084815d01e900563a6869d0366066400582c704c209b4386802500c20f0c00a829700ee4b2c9ac80f5003207a404a80990b4900563a6869d0332002c01283c3036609541308015201207a46ce8fe1152a0a4c2cd9056802b1d3434e81990016009426081b3078609540f48133004205f400a40218a5a1b1c2584015862a037c1414013826e4d142f3804d0b123e9c0d990ff0332004400a81e901b2045401984f90dea17ac0094015a68a01342c48fa70366179c0cc80110016049c0f481fb0166045407a8097012a036437a8013862a08d406f82ba80230104008808125c9004601685fd027211e2005c01301d200840158011001600ac018400b801600f405a8014807b00ac0674013807a056c0728012807b00ac1a9802b065e4032010c021005700f4015807c807b00f453a804582b6004a01ec02b01d60172015c33700160cbc0644017802e03fa00ac2d30191002e00580a10056005401e80f3001600f48898013048e00ac7b4403d801600ac05080108057002c050803d005601142c18218808b03c425a403d8016028428d851d268a03b425a805d0cea5032015c00b0026028401584b501e652c2015c00b002608ec050851d007a00ac0a98341022100f602a904d0cea2dd2015c00b002608ec050851d00560444705905116ea0f440bd402b8b06002c00980a10a3a19d4a0680f30055002e00580eb007a0114098400b808e002c28d851d022212d40a9934516ea160c73e8e7908a602741e882191ba9011e150804a8073027401b932f0fe21f2422280388087113408040398162194406288cf02e500de4e98065019500ce1e292588013006c01b80590cf200cc01c8009063e23240874039806e00cc00d803d06fa004201bc1c7006e006c0104037838e4f9c33a8056806700b40e3801b007a4f9c08880c30059008e266809c803703cc33a82bf00360fcc01182be803703ac33a82c3057e0c94a4e4013806e03ac009832f0065004e00d8013006e03cc85d401b803600da019c013011e00da00dc0f30155004e01b80130cea00dc0278047002600cc0b3801b006e00e4070809a8073160c04e80e1089202a4a0683a301160a4c05c40338026160c02380370072010c0798033013a11241d180a705360a4404640438026059c01b4039865e004e00980048067006c01b80f30065004e00d8013006e19c401c8047009e037406b80d3010a021c02180bf03e215c2009c013008e00dc2be81ff03e6010c05f829b00d201c2023c03721f6011c0798118808f00dc0f386750281006e02d8037000a113416182e30126011c048801a812700dc00282c305c6016c00a408f81e60fca02dc0370cea001201bc09f025a05e402384170b020eec1c580bd03d6023c049818305720e0402d80368307027c096817908a615a20bfc451013905e6002812d02f205ee229809c825b0014226809f019f00f44488030813f00440028453013e027401e90ff02f1027e2068673088e04b404e4033813e00cc1e880ce81bb021402781dd0085035e1e7812d089a43fa04dc09b07a2035a034c0dd00d1047608e86bd1a6d05de092817682f319cc096417784160a2a0bad1650bbe0dd20b9c165089a03da0b8c7c9018a59b497184d9083d0146506806501f5001e003805082df001c0d4416d800e15920b5c0070355059e003819482c7001c113415b800e077a0acc0070429009e003802680a7001c0294157800e10d20aac0070811053e00384ca829b001c1eb414b800e1f6a01ac00700690526003923e828b001c3f2413d800e24e2097c0072a99047600383208203001c65240ff800e326207ec007175103ee0038cae81f3001c5f940f7800e30fa071c00714dd037e003836681a3001c66040cd800e3132065c0071895030e19781c68057082471b400d88be00ac87e4009863e071c016869f003a03dc22982bf088a03fc68c81bb040a002400681a31a6a03d4016813d0dc2016454a922b0cf1030600389e700f6330205bc081013902c6003856513910296000811c80eb051c282845b02c6120c24893b90a69012e02580f328d1012e7a180eb1c6d00fe00389c28077030c6bf4029803a0402001c0070076000c04e802900ca274c01f80f910b6012c4e48075139e03ec08089c7139655dc12f40758b520ab41e08c0e80974af44d886b7088a273c2c885010876271a01fc1851b0d00ee01480071896270c03d926f01f100a60038029013a)))) (q (q (ReplayFast.packedGroup 5 0x1a840b791bb0052037c133831f036500a60be831f0366066a006c02d00a6131428d82ef00de047c0b484bb0d6e00540be8043005205940039277055a02dc4a584230d160084006404382fa047c037816f0026010410f868b022500b601a802b80860074015802d023e040c01780370026019460b8276805b00ac02182ef00ca01bc01680370052052c6688012805b01bc52f8052805701bc0b280070056047c25d8377009201fc002402b805a01bc021817d000e059400e84c5024a14bc22f831f009246ac3d187ab233a46f402380370a0646642998013016e1af40a184b1022e00ac0bb80c7024d011e029831f05de146c3bd927b0d4206cc8dd80a304cd00b600a806f005a06b4009402d80de587c08f81210692010c017877b02ca00dc28193bf02ea477c25c868b0bea009c016835e808701944e58007234a01ba020c0a3259d001e1778006801b46fc006819a800f001c0a4403d865205aa005c00b025500e6005813a8067002c147403180160aba016c3a7013900ae1e2809c804f064c07b401f80d603e200ac35d01c5004e18880cc80230bac01b400380ca000c00980e2800700440378015004e000c08f88030fe20d6400f4003804e2ee401b800302520054360800902ca0b241ac809d0fe255e485492430e89009e282802b013a12e429a87f50fd61fcc01380370006019418c8315023e012401a85af01061b5c082868b0d2204bc912818101fa1314083402b800600ac36480270252005403284cd256e55e418c86ab027a372a013c02b00060c6400a80030d92476c007811f15262c4c02940118022009622180b0802b00440b64013802205b422180268023009403d80650022059400980e280230044037801500ca01ec0714015818a051c00a865100ca00bc08f8173260e200c24487f109b2488a00ac06508a6009403d8015005a00e40a74015804a1414229809d002214cc3f8919d0f920efc31c8425227603142268014805b0044004811f00ca0304068814f0a0a12ec0a390290fe21fcc0b88042804b0044037401580ca01b40ac4011802200dc012811f002a114404e845511460592008c025023e005401680490022057c01885f10c6e0aac2d580330cbd00460168049004a047c00a841d08aa059400882ab0b56198c019c8170f924d5c0bf40318a2e002c0918164805b0c54001402b80ca0332012c3190005005622581568007000c22a80148007000c0b2401f888a059200bc45502c9000e012811f002e19445498155002a000c00f80370772112c0ac966502fd007e08f8651152613f400f4025802a062c0aa8003015e037c9fe865100ca110c0a6864b1eb9) (ReplayFast.packedGroup 4 0x5940068017831613248b680130da20092006c165023e014c01b803d14350026033807f016e012402980ef001a009c004800b08aa110c0b280b1077e004408f86d107ca004c3de8d87231200dc01a9556802302bc8bc8011002500260398079003a03bc06d8177002a01fc02480b700ce01bc25c912b0fe21fd48ce87eb0f7e3c9408f80170b5a05940178009002600dc8f98319003d005e03380b700fe012403784b9001a009c89587f50fd61efc792811f099e1ff43d6807300f2007407780db02ee00546bf929507b20f6c05883bd07320e6c295844502ca005c01f8b5d049e117c09a8319023a12c200bc0650216272ca198034801b01fc02480b700ce112c226843b00de0594058912b0b5a00ea005c5ad002d001e015803500de019400689cb09fe12cc177802900ca00344e5806f000e0bbc0be8125004600843458f87004e00640054021800e05f4092802300ca00344e5806f00560bbc010802700be014a011c023016e050a005c0390081001e0378065001a272c015815b020a001c05d800a804300cc01080630081002e40592f50d160e640054029802a05a49d3811f027e004a003c065001a272c013802b000e041403784b300a632e408f831f009251dc3f887f30f3616dc6f582db05e90036016851b05de014c006877b24f6)) (q (ReplayFast.packedGroup 3 0x5400692bd0025003e25d8003007e0d34044400d8016000c01f8007003e0c6408f80530002272c994806e8003000c01f800b000e007c18a804905520c6408f805300120114037801d08be1314007800d002a14bc0a28d310026035401b851b000206cc00880a50b9a00c407686a50b150046001803f0016001c00f83150092002400d8150801b1a34073800c801f000c01f800b000e007c18a804905520c6408f805300de05f400a80e726360036009800f006d002e2258027001601240bf845508860594058831f023e005c4518036801705fc22580270316002c00684550886059400880b0801b112c013811f08aa) (q (ReplayFast.packedGroup 1 0x240298319062a047c02482a90002272c34a800d006a1aac002801b01590036005806f00a6000c01f8007003e0c6408f831500920aa400089cb001e) (ReplayFast.packedGroup 0 0x16000c01f8007003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33308 : (runProg 6 (evenMask 217) (s33308,get4 s33308 0) p33308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h64 h72 h76 h78 h87 h90 h92 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,Z7570,(R u1 Z3 1)⟩,⟨(R u92 Z1029 92),(R Z5170 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1964 u40 40),(R (R Z5661 u29 29) u93 93),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2758,Z6804,Z2758,Z2758⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z4212 u29 29) u93 93),(R (R Z7796 u64 64) u128 128),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u23 Z1152 23),Z5268,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2213 43),(R (R Z5747 u29 29) u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4542 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1389 92),Z5374,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2331 45),Z5848,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3179 u64 64),(R Z7293 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z810 76),(R Z5083 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u92 Z1656 92),(R Z5588 u90 90),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2554 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,Z7411,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z7609,(R u65 Z31 65)⟩,⟨Z1096,(R Z5188 u78 78),Z1096,Z1096⟩,⟨(R Z2017 u40 40),Z5688,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2781,(R (R Z6916 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z247,Z4310,Z247,Z247⟩,⟨Z1201,Z5295,Z1201,Z1201⟩,⟨(R u107 Z2232 107),Z5765,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2984,Z7137,Z2984,Z2984⟩⟩,⟨⟨(R u43 Z531 43),Z4588,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 (R Z1461 u90 90) 92),Z5394,(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5872,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3208 u128 128),(R Z7317 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z883,(R (R Z5118 u78 78) u90 90),Z883,Z883⟩,⟨Z1754,(R (R (R Z5605 u29 29) u90 90) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2616 113),Z6506,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,Z7435,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7658,(R u65 Z65 65)⟩,⟨Z1112,Z5207,Z1112,Z1112⟩,⟨(R u104 Z2083 104),(R (R Z5710 u29 29) u93 93),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2827,Z6938,Z2827,Z2827⟩⟩,⟨⟨Z315,(R Z4449 u90 90),Z315,Z315⟩,⟨(R u72 Z1244 72),(R (R Z5316 u29 29) u93 93),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2270 107),Z5782,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3035 107),Z7189,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4700,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z5413,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2495 49),Z6124,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3263,(R Z7340 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u23 Z941 23),(R Z5137 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1815 107),(R Z5622 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,(R (R Z6688 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3656,Z7480,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4152 u78 78),Z7710,(R u65 Z128 65)⟩,⟨Z1134,Z5251,Z1134,Z1134⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5730 u29 29) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6977,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4499,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1317,Z5357,Z1317,Z1317⟩,⟨(R u45 Z2312 45),Z5820,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u92 Z3082 92),Z7236,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z724,(R Z5064 u78 78),Z724,Z724⟩,⟨Z1617,(R (R Z5454 u29 29) u93 93),Z1617,Z1617⟩,⟨(R u113 Z2521 113),Z6300,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3412,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z1002,(R Z5153 u78 78),Z1002,Z1002⟩,⟨(R u104 Z1869 104),(R Z5644 u90 90),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2713 113),(R Z6766 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3716,(R (R Z7511 u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R (R Z7577 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u92 Z1033 92),(R Z5175 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1969 u40 40),Z5665,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2768,Z6824,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z200 1),Z4246,(R (R Z7816 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u23 Z1156 23),Z5272,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z2218 43),(R (R Z5751 u29 29) u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2942,(R Z7055 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z469,(R (R Z4550 u29 29) u93 93),Z469,Z469⟩,⟨(R u92 Z1395 92),Z5378,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2335 45),Z5853,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3183,(R Z7298 u16 16),Z3183,Z3183⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),(R Z5087 u78 78),(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨(R u92 Z1663 92),(R Z5593 u90 90),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2558 113),Z6440,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,Z7418,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,Z7628,(R u1 Z36 1)⟩,⟨Z1100,(R Z5192 u78 78),Z1100,Z1100⟩,⟨(R u104 Z2025 104),Z5696,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2785,(R Z6920 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4328 u29 29) u93 93),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u23 Z1206 23),Z5300,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2237 107),Z5769,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2994 u90 90),(R (R Z7144 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4636,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1532,Z5400,Z1532,Z1532⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6012,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7323 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z906,(R (R Z5123 u78 78) u90 90),Z906,Z906⟩,⟨Z1771,(R Z5609 u90 90),Z1771,Z1771⟩,⟨Z2645,(R (R Z6532 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3617,Z7442,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,Z7665,(R u65 Z69 65)⟩,⟨Z1122,(R Z5237 u90 90),Z1122,Z1122⟩,⟨(R u104 (R u72 Z2088 72) 104),(R (R Z5714 u29 29) u93 93),(R u104 (R u72 Z2088 72) 104),(R u104 (R u72 Z2088 72) 104)⟩,⟨(R Z2836 u87 87),Z6950,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4454 u90 90),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1254,(R Z5343 u90 90),Z1254,Z1254⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5786,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u107 Z3044 107),Z7194,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4706,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1578,Z5417,Z1578,Z1578⟩,⟨(R u113 Z2508 113),Z6176,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z7348 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5141 u29 29) u78 78) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1828 107),(R Z5628 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,(R (R Z6708 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3680,(R (R Z7485 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4166 u78 78),(R (R Z7731 u64 64) u128 128),(R (R Z162 u8 8) u12 12)⟩,⟨Z1138,Z5255,Z1138,Z1138⟩,⟨Z2175,(R (R Z5735 u29 29) u93 93),Z2175,Z2175⟩,⟨(R u104 Z2869 104),Z6983,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4512,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1327,Z5362,Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z5832,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u92 Z3098 92),Z7246,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R Z749 u16 16),(R Z5069 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5458 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2526 49),Z6316,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u92 Z1017 92),(R Z5157 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1879,(R Z5648 u90 90),Z1879,Z1879⟩,⟨(R u113 Z2720 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3724,Z7537,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,Z7586,(R u65 Z23 65)⟩,⟨(R Z1067 u29 29),(R Z5179 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z1983 104),Z5670,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2773,(R (R Z6855 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z226 65),(R Z4262 u90 90),Z7827,(R u65 Z226 65)⟩,⟨(R u23 Z1160 23),Z5276,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2223 43),Z5755,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2959,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z483 u12 12),Z4568,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u92 Z1444 92),Z5382,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2339 45),Z5858,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3193,(R Z7303 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5597 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z6462,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3543,Z7423,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7635,(R u1 Z40 1)⟩,⟨Z1104,Z5198,Z1104,Z1104⟩,⟨Z2041,Z5700,Z2041,Z2041⟩,⟨Z2793,(R Z6927 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R Z273 u8 8),(R Z4421 u90 90),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1216,Z5304,Z1216,Z1216⟩,⟨(R u107 Z2241 107),Z5774,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2998 u90 90),(R Z7174 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4673,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1536,Z5405,Z1536,Z1536⟩,⟨Z2435,Z6056,Z2435,Z2435⟩,⟨Z3237,(R Z7328 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z922,(R (R (R Z5127 u29 29) u78 78) u93 93),Z922,Z922⟩,⟨Z1777,(R Z5613 u90 90),Z1777,Z1777⟩,⟨Z2650,(R (R Z6598 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3632,Z7459,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,(R Z4124 u78 78),(R (R Z7681 u64 64) u128 128),Z88⟩,⟨Z1126,(R Z5242 u90 90),Z1126,Z1126⟩,⟨(R u104 (R u72 Z2093 72) 104),(R (R Z5720 u29 29) u93 93),(R u104 (R u72 Z2093 72) 104),(R u104 (R u72 Z2093 72) 104)⟩,⟨Z2840,Z6962,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z380 72),(R Z4466 u90 90),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5348 u90 90),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u45 Z2298 45),Z5803,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3054,(R (R Z7201 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z679,Z4720,Z679,Z679⟩,⟨Z1582,(R Z5435 u90 90),Z1582,Z1582⟩,⟨(R u113 Z2512 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3353,(R Z7363 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z989,(R (R (R Z5145 u29 29) u78 78) u93 93),Z989,Z989⟩,⟨Z1853,(R Z5634 u90 90),Z1853,Z1853⟩,⟨Z2678,Z6717,Z2678,Z2678⟩,⟨Z3686,Z7492,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z4174 u78 78),(R (R Z7775 u64 64) u128 128),(R (R Z167 u8 8) u12 12)⟩,⟨Z1143,(R (R Z5259 u29 29) u93 93),Z1143,Z1143⟩,⟨Z2197,(R (R Z5739 u29 29) u93 93),Z2197,Z2197⟩,⟨(R u104 Z2876 104),Z7005,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R (R Z4524 u29 29) u93 93),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1371,(R (R Z5366 u29 29) u93 93),Z1371,Z1371⟩,⟨(R u109 Z2323 109),Z5838,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),(R (R Z7264 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z767,(R (R Z5075 u78 78) u90 90),Z767,Z767⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5462 u29 29) u93 93),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2530 49),Z6342,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3458,Z7399,Z3458,Z3458⟩⟩,⟨⟨Z1021,(R Z5162 u78 78),Z1021,Z1021⟩,⟨Z1887,(R Z5652 u90 90),Z1887,Z1887⟩,⟨Z2734,Z6788,Z2734,Z2734⟩,⟨Z3758,(R (R Z7551 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,Z7601,(R u65 Z27 65)⟩,⟨(R Z1091 u87 87),(R Z5184 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1989,Z5682,Z1989,Z1989⟩,⟨Z2777,(R (R Z6877 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),Z4277,(R (R Z7848 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u23 Z1164 23),Z5289,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2227 107),Z5761,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2973,Z7087,Z2973,Z2973⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4580,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5389,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u109 Z2360 109),Z5864,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3204,(R Z7308 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,(R (R (R Z5601 u29 29) u90 90) u93 93),Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z6484,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3570,Z7429,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7652,(R u1 Z44 1)⟩,⟨Z1108,Z5203,Z1108,Z1108⟩,⟨(R u104 Z2078 104),Z5705,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u23 Z2807 23),Z6933,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u72 Z286 72),(R (R (R Z4427 u29 29) u90 90) u93 93),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u72 Z1239 72),Z5308,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u43 Z2247 43),Z5778,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),(R Z7180 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4684,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1560,Z5409,Z1560,Z1560⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6094,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3258 u128 128),(R Z7335 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z932,(R Z5131 u78 78),Z932,Z932⟩,⟨Z1781,(R Z5617 u90 90),Z1781,Z1781⟩,⟨Z2659,(R (R Z6628 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3641,Z7465,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4144 u78 78),(R (R Z7687 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1130,(R Z5246 u90 90),Z1130,Z1130⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5724 u29 29) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R (R Z6970 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z385 72),Z4476,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1313,Z5353,Z1313,Z1313⟩,⟨(R u45 Z2307 45),Z5811,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7216,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5060 u78 78) u90 90),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u23 Z1592 23),(R Z5440 u90 90),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2516 113),(R Z6261 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,(R (R (R Z7369 u16 16) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z995,(R Z5149 u78 78),Z995,Z995⟩,⟨(R Z1862 u40 40),(R Z5639 u90 90),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2688 49),Z6750,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3710,Z7504,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4184 u78 78),(R (R Z7790 u64 64) u128 128),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1147,(R (R Z5264 u29 29) u93 93),Z1147,Z1147⟩,⟨Z2204,(R (R Z5743 u29 29) u93 93),Z2204,Z2204⟩,⟨(R Z2888 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4534 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1383 u28 28),(R (R Z5370 u29 29) u93 93),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2327 109),Z5842,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3139 109),(R (R Z7286 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z775,(R Z5079 u78 78),Z775,Z775⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5496,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),Z6352,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,Z7406,Z3464,Z3464⟩⟩,⟨⟨Z1025,(R Z5166 u78 78),Z1025,Z1025⟩,⟨Z1939,(R (R Z5657 u29 29) u93 93),Z1939,Z1939⟩,⟨Z2750,Z6795,Z2750,Z2750⟩,⟨Z3762,(R (R Z7563 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z7573,(R u1 Z4 1)⟩,⟨(R u92 Z1030 92),(R Z5171 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1965 u40 40),(R (R Z5662 u29 29) u93 93),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2759,(R (R Z6805 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u76 Z187 76),Z4216,Z7810,(R u76 Z187 76)⟩,⟨(R u23 Z1153 23),Z5269,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2214 43),(R (R Z5748 u29 29) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,(R (R Z4544 u29 29) u93 93),Z455,Z455⟩,⟨(R u92 Z1391 92),Z5375,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2332 45),Z5850,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3180 u64 64),(R Z7294 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u72 Z811 72),(R Z5084 u78 78),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u92 Z1657 92),(R Z5590 u90 90),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2555 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,Z7412,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7611 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1097,(R Z5189 u78 78),Z1097,Z1097⟩,⟨(R Z2018 u40 40),Z5690,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2782,(R Z6917 u16 16),Z2782,Z2782⟩⟩,⟨⟨Z256,(R Z4318 u90 90),Z256,Z256⟩,⟨(R u23 Z1202 23),Z5296,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2233 107),Z5766,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2986,Z7138,Z2986,Z2986⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4604,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1519,Z5395,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5972,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3209,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z894,(R (R Z5119 u78 78) u90 90),Z894,Z894⟩,⟨Z1755,(R (R (R Z5606 u29 29) u90 90) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2617 113),Z6518,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,Z7436,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R (R Z7659 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1113,(R (R Z5211 u29 29) u93 93),Z1113,Z1113⟩,⟨(R u104 (R u72 Z2084 72) 104),(R (R Z5711 u29 29) u93 93),(R u104 (R u72 Z2084 72) 104),(R u104 (R u72 Z2084 72) 104)⟩,⟨Z2830,Z6941,Z2830,Z2830⟩⟩,⟨⟨Z318,(R Z4450 u90 90),Z318,Z318⟩,⟨(R u72 Z1246 72),Z5324,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2271 107),Z5783,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3037 107),Z7190,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z613 76),Z4701,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5414,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u49 Z2505 49),Z6160,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z960,(R (R (R Z5138 u29 29) u78 78) u93 93),Z960,Z960⟩,⟨(R u107 Z1818 107),(R Z5623 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2669,Z6694,Z2669,Z2669⟩,⟨Z3672,Z7481,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4156 u78 78),(R (R Z7711 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1135,Z5252,Z1135,Z1135⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5731 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6978,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u72 Z391 72),Z4500,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1324,Z5358,Z1324,Z1324⟩,⟨(R u109 Z2313 109),Z5825,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u92 Z3087 92),(R (R Z7237 u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5065 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5455 u29 29) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2523 49),Z6304,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3415,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z1005,(R Z5154 u78 78),Z1005,Z1005⟩,⟨Z1873,(R Z5645 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2714 113),(R Z6767 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3718,Z7517,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,Z7579,(R u65 Z20 65)⟩,⟨Z1034,(R Z5176 u78 78),Z1034,Z1034⟩,⟨Z1979,Z5666,Z1979,Z1979⟩,⟨Z2769,(R (R Z6828 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z206 1),Z4248,(R (R Z7817 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u23 Z1157 23),Z5273,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u43 Z2219 43),(R (R Z5752 u29 29) u93 93),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2946,(R Z7056 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z476,(R (R Z4552 u29 29) u93 93),Z476,Z476⟩,⟨Z1397,Z5379,Z1397,Z1397⟩,⟨(R u45 Z2336 45),Z5855,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3184 u64 64),(R Z7299 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),(R (R Z5089 u78 78) u90 90),(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1665,(R Z5594 u90 90),Z1665,Z1665⟩,⟨Z2574,(R (R Z6446 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3498,Z7419,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7629 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1101,(R Z5195 u90 90),Z1101,Z1101⟩,⟨(R u104 Z2028 104),Z5697,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2786,(R Z6923 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R Z270 u8 8),Z4340,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u23 Z1208 23),Z5301,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2238 107),Z5770,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2995 u90 90),(R (R Z7169 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u107 Z551 107),Z4644,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1533,Z5402,Z1533,Z1533⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6028 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7324 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z907,(R (R Z5124 u78 78) u90 90),Z907,Z907⟩,⟨Z1772,(R Z5610 u90 90),Z1772,Z1772⟩,⟨Z2646,Z6572,Z2646,Z2646⟩,⟨Z3618,(R (R Z7443 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R (R Z7666 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1123,(R Z5239 u90 90),Z1123,Z1123⟩,⟨(R u104 (R u72 Z2090 72) 104),(R (R Z5715 u29 29) u93 93),(R u104 (R u72 Z2090 72) 104),(R u104 (R u72 Z2090 72) 104)⟩,⟨(R Z2837 u87 87),Z6954,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z333 72),(R Z4458 u90 90),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1275 u29 29),(R Z5344 u90 90),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u107 Z2276 107),Z5792,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3045 107),Z7197,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4708,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1579,(R Z5431 u90 90),Z1579,Z1579⟩,⟨(R u113 Z2509 113),Z6198,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,(R Z7351 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5142 u29 29) u78 78) u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1830 107),(R Z5629 u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2675,(R (R Z6710 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3682,(R (R Z7487 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4168 u78 78),(R (R Z7732 u64 64) u128 128),(R Z164 u8 8)⟩,⟨Z1139,Z5256,Z1139,Z1139⟩,⟨Z2176,(R (R Z5736 u29 29) u93 93),Z2176,Z2176⟩,⟨Z2870,Z6988,Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R (R Z4514 u29 29) u93 93),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R Z1330 u28 28),(R (R Z5363 u29 29) u93 93),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2317 109),Z5833,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z750,(R Z5070 u78 78),Z750,Z750⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5459 u29 29) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2527 49),Z6320,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z1018,(R Z5158 u78 78),Z1018,Z1018⟩,⟨(R u104 Z1880 104),(R Z5649 u90 90),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2725 113),Z6779,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3733,(R (R Z7538 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R (R Z7587 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1078,(R Z5180 u78 78),Z1078,Z1078⟩,⟨(R u104 Z1985 104),Z5671,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2774,Z6858,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4270 u29 29) u93 93),(R (R Z7829 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u23 Z1161 23),Z5279,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2224 43),Z5757,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2961,Z7070,Z2961,Z2961⟩⟩,⟨⟨Z484,Z4570,Z484,Z484⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5384,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2356 109),Z5859,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3201,(R Z7305 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5097 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5598 u29 29) u90 90) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z6464,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3546,Z7425,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7639,(R u1 Z41 1)⟩,⟨Z1105,Z5200,Z1105,Z1105⟩,⟨Z2048,Z5701,Z2048,Z2048⟩,⟨Z2795,(R Z6928 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z276 72),(R Z4423 u90 90),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1219,Z5305,Z1219,Z1219⟩,⟨(R u43 Z2243 43),Z5775,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,(R Z7175 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4675,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨Z1537,Z5406,Z1537,Z1537⟩,⟨(R (R Z2457 u16 16) u40 40),Z6058,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3250,(R Z7330 u16 16),Z3250,Z3250⟩⟩,⟨⟨Z928,(R Z5128 u78 78),Z928,Z928⟩,⟨Z1778,(R Z5614 u90 90),Z1778,Z1778⟩,⟨Z2651,(R (R Z6600 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3633,(R (R Z7460 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4126 u78 78),Z7683,(R u1 Z89 1)⟩,⟨Z1127,(R Z5243 u90 90),Z1127,Z1127⟩,⟨(R u104 (R u72 Z2094 72) 104),(R (R Z5721 u29 29) u93 93),(R u104 (R u72 Z2094 72) 104),(R u104 (R u72 Z2094 72) 104)⟩,⟨Z2841,Z6963,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z4470 u29 29) u93 93),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1304 u90 90),(R Z5349 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2299 45),Z5806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3066,Z7210,Z3066,Z3066⟩⟩,⟨⟨Z688,Z4724,Z688,Z688⟩,⟨(R u23 Z1589 23),(R Z5437 u90 90),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2513 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,(R Z7365 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z990,(R (R (R Z5146 u29 29) u78 78) u93 93),Z990,Z990⟩,⟨(R Z1858 u40 40),(R Z5635 u90 90),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2679,Z6726,Z2679,Z2679⟩,⟨Z3688,Z7496,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4176 u78 78),(R (R Z7781 u64 64) u128 128),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1144,(R (R Z5260 u29 29) u93 93),Z1144,Z1144⟩,⟨Z2201,(R (R Z5740 u29 29) u93 93),Z2201,Z2201⟩,⟨(R u104 Z2878 104),Z7007,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),(R (R Z4528 u29 29) u93 93),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨Z1372,(R (R Z5367 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u109 Z2324 109),Z5839,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3119 45),Z7267,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z772,(R Z5076 u78 78),Z772,Z772⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5463 u29 29) u93 93),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2531 49),Z6344,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,Z7400,Z3460,Z3460⟩⟩,⟨⟨Z1022,(R Z5163 u78 78),Z1022,Z1022⟩,⟨(R u45 Z1892 45),(R (R Z5653 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2746,Z6790,Z2746,Z2746⟩,⟨Z3759,Z7558,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,Z7602,(R u65 Z28 65)⟩,⟨(R Z1093 u93 93),(R Z5185 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1994,Z5683,Z1994,Z1994⟩,⟨Z2778,(R (R Z6880 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z237 65),Z4279,(R (R Z7850 u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R u23 Z1167 23),Z5290,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2228 107),Z5762,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2975,Z7098,Z2975,Z2975⟩⟩,⟨⟨Z512,Z4584,Z512,Z512⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5391,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u109 Z2361 109),Z5867,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3205 u128 128),(R Z7309 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5115 u78 78) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,(R (R (R Z5602 u29 29) u90 90) u93 93),Z1742,Z1742⟩,⟨(R u113 Z2612 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3572,Z7430,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,Z7655,(R u1 Z45 1)⟩,⟨Z1109,Z5204,Z1109,Z1109⟩,⟨(R u104 (R u72 Z2079 72) 104),Z5707,(R u104 (R u72 Z2079 72) 104),(R u104 (R u72 Z2079 72) 104)⟩,⟨Z2815,Z6934,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z4428 u29 29) u90 90) u93 93),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1241 72),Z5310,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u43 Z2248 43),Z5779,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3028 107),(R Z7186 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4688,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),Z5410,(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R Z2484 u128 128),(R (R Z6098 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3260 u128 128),(R Z7336 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5132 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1782,(R Z5618 u90 90),Z1782,Z1782⟩,⟨Z2663,Z6646,Z2663,Z2663⟩,⟨Z3652,Z7466,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4146 u29 29) u78 78) u93 93),Z7703,(R u65 Z117 65)⟩,⟨Z1131,(R (R Z5247 u29 29) u93 93),Z1131,Z1131⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5726 u29 29) u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6971,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4484,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1314,Z5354,Z1314,Z1314⟩,⟨(R u45 Z2309 45),Z5812,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3076 u28 28),Z7223,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z695 u16 16),(R Z5061 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1604,(R Z5441 u90 90),Z1604,Z1604⟩,⟨(R u113 Z2517 113),(R Z6264 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,(R Z7373 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z996,(R Z5150 u78 78),Z996,Z996⟩,⟨(R Z1863 u40 40),(R Z5641 u90 90),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2693 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3712,Z7507,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4188 u78 78),Z7792,(R u72 Z179 72)⟩,⟨(R u23 Z1149 23),(R (R Z5265 u29 29) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2205,(R (R Z5744 u29 29) u93 93),Z2205,Z2205⟩,⟨(R u49 Z2902 49),Z7027,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4536 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1385 u28 28),(R (R Z5371 u29 29) u93 93),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2328 109),Z5845,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3143 109),(R (R Z7289 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z776,(R Z5080 u78 78),Z776,Z776⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5503,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),Z6356,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,Z7408,Z3465,Z3465⟩⟩,⟨⟨(R u92 Z1026 92),(R Z5167 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1943,(R (R Z5658 u29 29) u93 93),Z1943,Z1943⟩,⟨Z2754,Z6798,Z2754,Z2754⟩,⟨Z3763,(R (R Z7566 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,Z7574,(R u1 Z8 1)⟩,⟨Z1031,(R Z5173 u78 78),Z1031,Z1031⟩,⟨(R Z1966 u40 40),Z5663,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2760,(R (R Z6817 u64 64) u128 128),Z2760,Z2760⟩⟩,⟨⟨Z194,Z4230,(R (R Z7811 u64 64) u128 128),Z194⟩,⟨(R u23 Z1154 23),Z5270,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2216 43),(R (R Z5749 u29 29) u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2934 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,(R (R Z4546 u29 29) u93 93),Z459,Z459⟩,⟨(R u92 Z1393 92),Z5376,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2333 45),Z5851,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3181 u64 64),(R Z7295 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u72 Z812 72),(R Z5085 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1659,(R Z5591 u90 90),Z1659,Z1659⟩,⟨(R u113 Z2556 113),Z6404,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3493,Z7414,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R (R Z7617 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1098,(R Z5190 u78 78),Z1098,Z1098⟩,⟨(R Z2020 u40 40),Z5691,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2783,(R Z6918 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z267,Z4322,Z267,Z267⟩,⟨(R u23 Z1203 23),Z5298,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u107 Z2234 107),Z5767,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2989,Z7140,Z2989,Z2989⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4620,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1530,Z5398,Z1530,Z1530⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5976,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3210 u128 128),(R Z7320 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z904,(R (R Z5120 u78 78) u90 90),Z904,Z904⟩,⟨Z1756,(R (R (R Z5607 u29 29) u90 90) u93 93),Z1756,Z1756⟩,⟨Z2626,Z6528,Z2626,Z2626⟩,⟨Z3615,Z7439,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7663,(R u65 Z67 65)⟩,⟨Z1114,(R Z5235 u90 90),Z1114,Z1114⟩,⟨(R u104 (R u72 Z2085 72) 104),(R (R Z5712 u29 29) u93 93),(R u104 (R u72 Z2085 72) 104),(R u104 (R u72 Z2085 72) 104)⟩,⟨Z2834,Z6942,Z2834,Z2834⟩⟩,⟨⟨(R u23 Z320 23),(R Z4451 u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u72 Z1247 72),(R (R (R Z5341 u29 29) u90 90) u93 93),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5784,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u107 Z3041 107),Z7191,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z618,Z4703,Z618,Z618⟩,⟨Z1572,Z5415,Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R Z6170 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3321,(R Z7344 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z971,(R (R (R Z5139 u29 29) u78 78) u93 93),Z971,Z971⟩,⟨(R u107 Z1819 107),(R Z5624 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2670,(R (R Z6698 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3675,(R (R Z7482 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z139,(R Z4160 u78 78),(R (R Z7717 u64 64) u128 128),Z139⟩,⟨Z1136,Z5253,Z1136,Z1136⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5732 u29 29) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6980,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4508,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1325,Z5360,Z1325,Z1325⟩,⟨(R u109 Z2314 109),Z5830,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u92 Z3093 92),Z7239,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z747 u16 16),(R Z5067 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5456 u29 29) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2524 49),Z6306,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R Z7389 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z1008,(R Z5155 u78 78),Z1008,Z1008⟩,⟨(R u104 Z1875 104),(R Z5646 u90 90),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2718 113),(R Z6770 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3721,(R (R Z7521 u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,Z7583,(R u65 Z21 65)⟩,⟨(R u92 Z1035 92),(R Z5177 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u104 Z1981 104),Z5667,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2770,Z6834,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),Z4250,Z7823,(R u65 Z221 65)⟩,⟨(R u23 Z1158 23),Z5274,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2221 43),Z5753,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2950,(R Z7059 u16 16),Z2950,Z2950⟩⟩,⟨⟨Z478,Z4556,Z478,Z478⟩,⟨Z1403,Z5380,Z1403,Z1403⟩,⟨(R u45 Z2337 45),Z5856,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3189,(R Z7300 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R u76 Z822 76),(R (R (R Z5091 u29 29) u78 78) u93 93),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u92 Z1668 92),(R Z5595 u90 90),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨Z2575,(R (R Z6448 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3517,Z7421,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R (R Z7631 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1102,Z5196,Z1102,Z1102⟩,⟨(R u104 Z2032 104),Z5698,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2787,(R Z6924 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z271 u8 8),Z4356,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u23 Z1210 23),Z5302,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2239 107),Z5772,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2996 u90 90),(R (R Z7171 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z556 107),Z4648,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1534,Z5403,Z1534,Z1534⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6034,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7325 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z908,(R (R Z5125 u78 78) u90 90),Z908,Z908⟩,⟨Z1774,(R Z5611 u90 90),Z1774,Z1774⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3619,Z7456,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R (R Z7672 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1124,(R Z5240 u90 90),Z1124,Z1124⟩,⟨(R u104 (R u72 Z2091 72) 104),(R (R Z5716 u29 29) u93 93),(R u104 (R u72 Z2091 72) 104),(R u104 (R u72 Z2091 72) 104)⟩,⟨(R Z2838 u87 87),Z6959,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4460 u90 90),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1278,(R Z5346 u90 90),Z1278,Z1278⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5793,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3047,Z7198,Z3047,Z3047⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4712,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u23 Z1580 23),(R (R (R Z5432 u29 29) u90 90) u93 93),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2510 113),Z6206,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z986,(R (R (R Z5143 u29 29) u78 78) u93 93),Z986,Z986⟩,⟨Z1833,(R Z5630 u90 90),Z1833,Z1833⟩,⟨Z2676,(R (R Z6712 u64 64) u128 128),Z2676,Z2676⟩,⟨Z3683,(R (R Z7488 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4170 u78 78),Z7772,(R Z165 u12 12)⟩,⟨Z1140,Z5257,Z1140,Z1140⟩,⟨Z2177,(R (R Z5737 u29 29) u93 93),Z2177,Z2177⟩,⟨(R u104 Z2872 104),(R (R Z6991 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u72 Z396 72),(R (R Z4516 u29 29) u93 93),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R Z1333 u28 28),(R (R Z5364 u29 29) u93 93),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2320 109),Z5835,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,Z7261,Z3105,Z3105⟩⟩,⟨⟨Z753,(R Z5071 u78 78),Z753,Z753⟩,⟨Z1625,(R (R Z5460 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u49 Z2528 49),Z6332,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3455,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z1019,(R Z5159 u78 78),Z1019,Z1019⟩,⟨(R u104 Z1882 104),(R Z5650 u90 90),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2726 113),Z6781,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3735,Z7541,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7597,(R u65 Z25 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5181 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1987,Z5679,Z1987,Z1987⟩,⟨Z2775,(R (R Z6862 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4272 u29 29) u93 93),(R (R Z7845 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R u23 Z1162 23),Z5287,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2225 43),Z5759,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2962,(R (R Z7081 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z489 76),Z4572,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5385,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2357 109),Z5860,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3202,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5098 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5599 u29 29) u90 90) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z6476,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3553,Z7426,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,Z7641,(R u1 Z42 1)⟩,⟨Z1106,Z5201,Z1106,Z1106⟩,⟨(R u104 Z2076 104),Z5703,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u23 Z2796 23),(R Z6929 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u72 Z277 72),(R (R (R Z4425 u29 29) u90 90) u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1227 u8 8),Z5306,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2244 43),Z5776,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3005 43),(R Z7177 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4676,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1538,Z5407,Z1538,Z1538⟩,⟨(R (R Z2458 u16 16) u64 64),Z6068,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3252,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z930 u90 90),(R Z5129 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1779,(R Z5615 u90 90),Z1779,Z1779⟩,⟨Z2653,Z6612,Z2653,Z2653⟩,⟨Z3635,Z7463,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4128 u78 78),(R (R Z7684 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1128,(R Z5244 u90 90),Z1128,Z1128⟩,⟨(R u104 (R u72 Z2095 72) 104),(R (R Z5722 u29 29) u93 93),(R u104 (R u72 Z2095 72) 104),(R u104 (R u72 Z2095 72) 104)⟩,⟨Z2844,Z6967,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4472 u29 29) u93 93),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5350 u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u45 Z2300 45),Z5807,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3073 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4732,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u23 Z1590 23),(R Z5438 u90 90),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2514 113),(R Z6234 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,(R Z7366 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z992,(R (R (R Z5147 u29 29) u78 78) u93 93),Z992,Z992⟩,⟨(R Z1859 u40 40),(R Z5636 u90 90),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2680,(R (R Z6730 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3707,(R (R Z7500 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4178 u78 78),Z7787,(R u72 Z173 72)⟩,⟨Z1145,(R (R Z5262 u29 29) u93 93),Z1145,Z1145⟩,⟨Z2202,(R (R Z5741 u29 29) u93 93),Z2202,Z2202⟩,⟨(R u104 Z2882 104),(R (R Z7008 u64 64) u128 128),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u72 Z400 72),(R (R Z4530 u29 29) u93 93),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R Z1381 u28 28),(R (R Z5368 u29 29) u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2325 109),Z5840,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3134 109),Z7270,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z773,(R (R (R Z5077 u29 29) u78 78) u93 93),Z773,Z773⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5477,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,Z7402,Z3462,Z3462⟩⟩,⟨⟨(R u92 Z1023 92),(R Z5164 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u109 Z1925 109),(R (R Z5654 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2748,(R (R Z6792 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3760,Z7559,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7604 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5186 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1996,Z5684,Z1996,Z1996⟩,⟨Z2779,(R (R Z6883 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),Z4294,(R (R Z7851 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u23 Z1168 23),Z5292,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2229 107),Z5763,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2978,(R (R Z7117 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u43 Z525 43),Z4585,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5392,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u109 Z2363 109),Z5869,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),(R Z7311 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5116 u29 29) u78 78) u90 90) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1743,(R (R (R Z5603 u29 29) u90 90) u93 93),Z1743,Z1743⟩,⟨(R u113 Z2613 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3575,Z7432,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,Z7656,(R u65 Z63 65)⟩,⟨Z1110,Z5205,Z1110,Z1110⟩,⟨(R u104 Z2080 104),(R (R Z5708 u29 29) u93 93),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2818,Z6935,Z2818,Z2818⟩⟩,⟨⟨(R Z298 u78 78),(R Z4432 u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1242,Z5311,Z1242,Z1242⟩,⟨(R u43 Z2250 43),Z5780,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3031 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4692,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),Z5411,(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u49 Z2490 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3261 u128 128),(R Z7338 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z934 u90 90),(R Z5134 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1784,(R Z5619 u90 90),Z1784,Z1784⟩,⟨Z2664,(R (R Z6650 u64 64) u128 128),Z2664,Z2664⟩,⟨Z3653,(R (R Z7467 u64 64) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R Z7704 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1132,Z5248,Z1132,Z1132⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5727 u29 29) u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2862 u64 64),Z6973,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u72 Z387 72),Z4494,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1315,Z5355,Z1315,Z1315⟩,⟨(R u45 Z2310 45),Z5813,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z696,(R (R (R Z5062 u29 29) u78 78) u93 93),Z696,Z696⟩,⟨Z1605,(R Z5442 u90 90),Z1605,Z1605⟩,⟨(R u113 Z2518 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3378,(R Z7374 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z999,(R Z5151 u78 78),Z999,Z999⟩,⟨(R u104 Z1864 104),(R Z5642 u90 90),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2708 113),(R Z6764 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3713,Z7508,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4202 u90 90),(R (R Z7793 u64 64) u128 128),(R u76 Z182 76)⟩,⟨(R u23 Z1150 23),(R (R Z5266 u29 29) u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2206,(R (R Z5745 u29 29) u93 93),Z2206,Z2206⟩,⟨Z2916,(R (R Z7030 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4538 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1387 92),(R (R Z5372 u29 29) u93 93),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2329,Z5846,Z2329,Z2329⟩,⟨(R u109 Z3145 109),(R (R Z7291 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R Z5081 u78 78),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨(R u92 Z1652 92),Z5507,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2552 113),Z6384,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,Z7409,Z3467,Z3467⟩⟩,⟨⟨Z1027,(R Z5168 u78 78),Z1027,Z1027⟩,⟨Z1949,(R (R Z5659 u29 29) u93 93),Z1949,Z1949⟩,⟨Z2756,Z6801,Z2756,Z2756⟩,⟨Z3764,Z7567,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3795,Z7576,(R u1 Z18 1)⟩,⟨(R u92 Z1032 92),(R Z5174 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1967 u40 40),Z5664,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2762,Z6821,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z195 1),Z4232,(R (R Z7814 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u23 Z1155 23),Z5271,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2217 43),(R (R Z5750 u29 29) u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2937 113),(R Z7054 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z466,(R (R Z4548 u29 29) u93 93),Z466,Z466⟩,⟨(R u92 Z1394 92),Z5377,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2334 45),Z5852,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3182 u64 64),(R Z7296 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z813,(R Z5086 u78 78),Z813,Z813⟩,⟨(R u92 Z1662 92),(R Z5592 u90 90),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,Z7415,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R (R Z7626 u64 64) u128 128),Z35⟩,⟨Z1099,(R Z5191 u78 78),Z1099,Z1099⟩,⟨(R Z2021 u40 40),Z5693,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2784,(R Z6919 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4326 u29 29) u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u23 Z1205 23),Z5299,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u107 Z2235 107),Z5768,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2993,Z7142,Z2993,Z2993⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4632,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1531,Z5399,Z1531,Z1531⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5984,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,(R Z7321 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z905,(R (R Z5122 u78 78) u90 90),Z905,Z905⟩,⟨Z1768,(R Z5608 u90 90),Z1768,Z1768⟩,⟨Z2628,(R (R Z6530 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3616,Z7440,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,Z7664,(R u65 Z68 65)⟩,⟨Z1115,(R (R (R Z5236 u29 29) u90 90) u93 93),Z1115,Z1115⟩,⟨(R u104 Z2087 104),(R (R Z5713 u29 29) u93 93),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R Z2835 u87 87),(R (R Z6945 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4452 u90 90),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1249 u87 87),(R Z5342 u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2274 107),Z5785,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3042 107),Z7193,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4704,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u23 Z1577 23),Z5416,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2507 113),Z6174,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z7345 u16 16),Z3325,Z3325⟩⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5140 u29 29) u78 78) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1827 107),(R Z5627 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2671,(R (R Z6700 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3677,Z7484,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R Z4162 u78 78),(R (R Z7729 u64 64) u128 128),Z141⟩,⟨Z1137,Z5254,Z1137,Z1137⟩,⟨Z2155,(R (R Z5733 u29 29) u93 93),Z2155,Z2155⟩,⟨Z2867,(R (R Z6981 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z393 72),Z4510,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1326,Z5361,Z1326,Z1326⟩,⟨(R u109 Z2315 109),Z5831,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u92 Z3094 92),Z7240,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z748 u16 16),(R Z5068 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1621 u93 93),(R (R Z5457 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2525 49),Z6308,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1016,(R Z5156 u78 78),Z1016,Z1016⟩,⟨Z1877,(R Z5647 u90 90),Z1877,Z1877⟩,⟨(R u113 Z2719 113),(R Z6774 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3722,Z7536,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,Z7584,(R u65 Z22 65)⟩,⟨Z1038,(R Z5178 u78 78),Z1038,Z1038⟩,⟨(R u104 Z1982 104),Z5668,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2771,Z6854,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z225 65),Z4252,(R (R Z7826 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u23 Z1159 23),Z5275,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2222 43),Z5754,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2958,(R Z7065 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R Z481 u12 12),Z4560,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1412,Z5381,Z1412,Z1412⟩,⟨(R u45 Z2338 45),Z5857,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3191,(R Z7302 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R u72 Z823 72),(R Z5093 u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R Z1675 u128 128),(R Z5596 u90 90),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2576 49),Z6460,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3536,(R (R Z7422 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R (R Z7632 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5197 u29 29) u93 93),Z1103,Z1103⟩,⟨Z2038,Z5699,Z2038,Z2038⟩,⟨Z2790,(R Z6925 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z272,Z4364,Z272,Z272⟩,⟨Z1214,Z5303,Z1214,Z1214⟩,⟨(R u107 Z2240 107),Z5773,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2997 u90 90),(R Z7173 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u107 Z557 107),Z4654,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1535,Z5404,Z1535,Z1535⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6044,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3236 u64 64),(R Z7327 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z921,(R (R Z5126 u78 78) u90 90),Z921,Z921⟩,⟨Z1775,(R Z5612 u90 90),Z1775,Z1775⟩,⟨Z2648,Z6594,Z2648,Z2648⟩,⟨Z3620,Z7457,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z87,(R Z4122 u78 78),Z7678,Z87⟩,⟨Z1125,(R Z5241 u90 90),Z1125,Z1125⟩,⟨(R u104 Z2092 104),(R (R Z5719 u29 29) u93 93),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2839 u87 87),Z6960,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4464 u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5347 u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5795,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3052,Z7200,Z3052,Z3052⟩⟩,⟨⟨Z677,Z4716,Z677,Z677⟩,⟨(R u23 Z1581 23),(R Z5434 u90 90),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2511 113),Z6218,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,(R Z7362 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5144 u29 29) u78 78) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1837,(R Z5633 u90 90),Z1837,Z1837⟩,⟨Z2677,(R Z6715 u16 16),Z2677,Z2677⟩,⟨Z3684,Z7489,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4172 u78 78),Z7773,(R (R Z166 u8 8) u12 12)⟩,⟨Z1142,(R (R Z5258 u29 29) u93 93),Z1142,Z1142⟩,⟨Z2178,(R (R Z5738 u29 29) u93 93),Z2178,Z2178⟩,⟨Z2873,Z7004,Z2873,Z2873⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R (R Z4520 u29 29) u93 93),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1360,(R (R Z5365 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u109 Z2322 109),Z5837,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3108 45),Z7263,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z764,(R Z5072 u78 78),Z764,Z764⟩,⟨Z1627,(R (R Z5461 u29 29) u93 93),Z1627,Z1627⟩,⟨(R u49 Z2529 49),Z6336,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3456,Z7398,Z3456,Z3456⟩⟩,⟨⟨(R u92 Z1020 92),(R Z5161 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1883,(R Z5651 u90 90),Z1883,Z1883⟩,⟨Z2731,Z6785,Z2731,Z2731⟩,⟨Z3756,(R (R Z7545 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,Z7600,(R u65 Z26 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5183 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1988,Z5681,Z1988,Z1988⟩,⟨Z2776,Z6875,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),Z4274,(R (R Z7847 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u23 Z1163 23),Z5288,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2226 107),Z5760,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2965,Z7086,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z500 76),Z4576,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u92 Z1448 92),Z5388,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2358 109),Z5862,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3203,(R Z7307 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5099 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5600 u29 29) u90 90) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z6480,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3569,Z7427,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R (R Z7642 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1107,Z5202,Z1107,Z1107⟩,⟨(R u104 Z2077 104),Z5704,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u23 Z2797 23),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R Z4426 u29 29) u90 90) u93 93),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1238,Z5307,Z1238,Z1238⟩,⟨(R u43 Z2245 43),Z5777,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),(R Z7179 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4680,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1539,Z5408,Z1539,Z1539⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6088,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3255,(R Z7334 u16 16),Z3255,Z3255⟩⟩,⟨⟨(R Z931 u90 90),(R Z5130 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1780,(R Z5616 u90 90),Z1780,Z1780⟩,⟨Z2654,(R (R Z6626 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3639,Z7464,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4140 u78 78) u90 90),(R (R Z7686 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1129,(R Z5245 u90 90),Z1129,Z1129⟩,⟨(R u104 Z2096 104),(R (R Z5723 u29 29) u93 93),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2847,Z6969,Z2847,Z2847⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4474,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1312,(R (R Z5352 u29 29) u93 93),Z1312,Z1312⟩,⟨(R u45 Z2301 45),Z5810,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7215,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z5057 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1591,(R Z5439 u90 90),Z1591,Z1591⟩,⟨(R u113 Z2515 113),(R Z6250 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,(R Z7368 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z993,(R Z5148 u78 78),Z993,Z993⟩,⟨Z1861,(R Z5638 u90 90),Z1861,Z1861⟩,⟨(R u49 Z2682 49),(R Z6732 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3708,Z7503,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4180 u78 78),Z7789,(R u76 Z176 76)⟩,⟨Z1146,(R (R Z5263 u29 29) u93 93),Z1146,Z1146⟩,⟨Z2203,(R (R Z5742 u29 29) u93 93),Z2203,Z2203⟩,⟨(R u104 Z2885 104),(R (R Z7015 u64 64) u128 128),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z406,(R (R Z4532 u29 29) u93 93),Z406,Z406⟩,⟨(R Z1382 u28 28),(R (R Z5369 u29 29) u93 93),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2326 109),Z5841,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3137 109),(R (R Z7271 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z774,(R Z5078 u78 78),Z774,Z774⟩,⟨(R (R Z1649 u16 16) u64 64),Z5478,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,Z7403,Z3463,Z3463⟩⟩,⟨⟨(R u92 Z1024 92),(R Z5165 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 Z1931 109),(R (R Z5655 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2749,Z6794,Z2749,Z2749⟩,⟨Z3761,(R (R Z7560 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,Z7608,(R u65 Z30 65)⟩,⟨Z1095,(R Z5187 u78 78),Z1095,Z1095⟩,⟨Z2008,Z5685,Z2008,Z2008⟩,⟨Z2780,(R Z6885 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z244,Z4300,(R (R Z7852 u64 64) u128 128),Z244⟩,⟨(R u23 Z1173 23),Z5294,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u107 Z2230 107),Z5764,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2983,(R (R Z7127 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u43 Z530 43),Z4587,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5393,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R Z2381 u78 78),Z5871,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3207 u128 128),(R Z7312 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5117 u78 78) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1744,(R (R (R Z5604 u29 29) u90 90) u93 93),Z1744,Z1744⟩,⟨(R u113 Z2614 113),Z6498,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3578,(R (R Z7433 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,Z7657,(R u65 Z64 65)⟩,⟨Z1111,Z5206,Z1111,Z1111⟩,⟨(R u104 (R u72 Z2082 72) 104),(R (R Z5709 u29 29) u93 93),(R u104 (R u72 Z2082 72) 104),(R u104 (R u72 Z2082 72) 104)⟩,⟨Z2821,Z6937,Z2821,Z2821⟩⟩,⟨⟨Z300,(R Z4448 u90 90),Z300,Z300⟩,⟨(R u72 Z1243 72),Z5312,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u107 Z2269 107),Z5781,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3033 107),Z7188,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4696,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5412,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2491 49),Z6120,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3262 u128 128),(R Z7339 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z936,(R Z5136 u78 78),Z936,Z936⟩,⟨(R u43 Z1789 43),(R Z5621 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2665,(R (R Z6652 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3654,Z7479,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4150 u78 78),Z7707,(R u65 Z127 65)⟩,⟨Z1133,Z5250,Z1133,Z1133⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5729 u29 29) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2863 u40 40),Z6974,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4497,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1316,Z5356,Z1316,Z1316⟩,⟨(R u45 Z2311 45),Z5814,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7227,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z697 u16 16),(R Z5063 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1608,(R (R Z5443 u29 29) u93 93),Z1608,Z1608⟩,⟨(R u113 Z2519 113),Z6296,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3380,(R Z7375 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z1001,(R Z5152 u78 78),Z1001,Z1001⟩,⟨Z1866,(R Z5643 u90 90),Z1866,Z1866⟩,⟨(R u113 Z2712 113),(R Z6765 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3715,Z7509,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4206,(R (R Z7795 u64 64) u128 128),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u23 Z1151 23),(R (R Z5267 u29 29) u93 93),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u43 Z2212 43),(R (R Z5746 u29 29) u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2921 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4540 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1388 92),Z5373,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2330 45),Z5847,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R (R Z7292 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z809 76),(R Z5082 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1653,(R (R (R Z5587 u29 29) u90 90) u93 93),Z1653,Z1653⟩,⟨(R u113 Z2553 113),(R (R Z6397 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R (R Z7410 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z1028,(R Z5169 u78 78),Z1028,Z1028⟩,⟨Z1962,(R (R Z5660 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2757,Z6803,Z2757,Z2757⟩,⟨Z3765,Z7569,Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33308 ok33308)
