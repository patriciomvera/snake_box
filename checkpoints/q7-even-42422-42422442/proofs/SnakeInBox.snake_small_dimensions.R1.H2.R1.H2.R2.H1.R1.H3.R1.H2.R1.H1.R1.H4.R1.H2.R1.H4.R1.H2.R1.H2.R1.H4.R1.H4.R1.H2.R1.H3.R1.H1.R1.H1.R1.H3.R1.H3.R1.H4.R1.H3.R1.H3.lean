import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s18357 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 954875276826345500) (lf 90119) (lf 90119)) (node (lf 1360121175547920422) (lf 134151425392676) (lf 1360121175547920422) (lf 1360121175547920422)) (lf 6241755165) (lf 3359023)) (node (node (lf 1400971) (lf 7822320312737077985344) (lf 1400971) (lf 1400971)) (lf 16711622809) (lf 16577781927) (lf 3342709)) (node (node (lf 10478020865789331144716) (lf 14161084424) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 57729259970569) (lf 7449976937) (lf 954875282128011340)) (node (node (lf 128104984289445) (lf 130856044576830) (lf 128104984289445) (lf 128104984289445)) (lf 102762974726248130400632900) (lf 68727732019261) (lf 1144050653250650128))) (node (node (node (lf 4630585349) (lf 1144037459110920220) (lf 4630585349) (lf 4630585349)) (node (lf 35737416572945) (lf 103365904662576) (lf 35737416572945) (lf 35737416572945)) (lf 1843421) (lf 3506497)) (node (node (lf 112711552835717) (lf 8265096213702441074752) (lf 112711552835717) (lf 112711552835717)) (lf 1423172670715166748) (lf 1117020816129425608) (lf 3359103)) (node (node (lf 1400995) (lf 1062965520469164052) (lf 1400995) (lf 1400995)) (lf 1663051) (lf 16443662549) (lf 900803493189845008)) (node (node (lf 1053936882281627786) (lf 6125057697579801018376) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 974871) (lf 14093884496544902529118) (lf 9371720692151699734552))) (node (node (node (lf 7231862348606289805445) (lf 9371810772940340330536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416491669) (lf 107764756545596) (lf 12416491669) (lf 12416491669)) (lf 1925315) (lf 3457357)) (node (node (lf 14094074003) (lf 9150539935839179931724) (lf 14094074003) (lf 14094074003)) (lf 1441187619047669808) (lf 16846250155) (lf 92369915805724)) (node (node (lf 1035920284480454790) (lf 950362886608748582) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14832738501) (lf 2023667) (lf 139646432673808)) (node (node (lf 33538124849165) (lf 101164197019656) (lf 33538124849165) (lf 33538124849165)) (lf 5973286937) (lf 3293449) (lf 9372062965723380514840))) (node (node (node (lf 92919001325703) (lf 7600959372857044434988) (lf 92919001325703) (lf 92919001325703)) (lf 16510288038) (lf 15638241445) (lf 3440993)) (node (node (lf 1677910023) (lf 9372081013107238862932) (lf 1677910023) (lf 1677910023)) (lf 125908377247941) (lf 1135037413930598604) (lf 864783498371137576)) (node (node (lf 57728185999397) (lf 1728562) (lf 57728185999397) (lf 57728185999397)) (lf 16040714443) (lf 1121531563521802424) (lf 1116998268757737488)) (node (node (lf 103915460010125) (lf 130851279847436) (lf 103915460010125) (lf 103915460010125)) (lf 1007643) (lf 3473689) (lf 1135001672419213340)))) (node (node (node (node (lf 1335429) (lf 1144026463994478620) (lf 1335429) (lf 1335429)) (node (lf 3288702993) (lf 103365233573926) (lf 3288702993) (lf 3288702993)) (lf 14832804045) (lf 3227955)) (node (node (lf 15944059559947) (lf 9371846814931498893376) (lf 15944059559947) (lf 15944059559947)) (lf 16711622809) (lf 7047258185) (lf 3424633)) (node (node (lf 10478164998020038557708) (lf 950362884863918092) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 12101532535098123534344) (lf 202317522370664) (lf 1117009268907638868)) (node (node (lf 101716705222793) (lf 1098994320709419076) (lf 101716705222793) (lf 101716705222793)) (lf 121510330671253) (lf 14020088513050675347516) (lf 900803493189877784))) (node (node (node (lf 2483200005) (lf 7084324435803647606824) (lf 2483200005) (lf 2483200005)) (node (lf 106114751766697) (lf 127555160834096) (lf 106114751766697) (lf 106114751766697)) (lf 942183) (lf 3227973)) (node (node (lf 918828891447050372) (lf 9150593972437638709312) (lf 918828891447050372) (lf 918828891447050372)) (lf 12953559213) (lf 1117020815994978472) (lf 3473791)) (node (node (lf 10773348923200854310916) (lf 950350791846445092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13758980235) (lf 16712114389) (lf 1134990677302771728)) (node (node (lf 59926672416811) (lf 6494001586253917896712) (lf 59926672416811) (lf 59926672416811)) (lf 2023635) (lf 140204511772910) (lf 7822284261949826400280))) (node (node (node (lf 11208302727) (lf 9150539916047970631720) (lf 11208302727) (lf 11208302727)) (node (lf 16443220133) (lf 134153036005436) (lf 16443220133) (lf 16443220133)) (lf 7852597349) (lf 3457359)) (node (node (lf 10182728842672787832836) (lf 9371954907919625748556) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106115490054320) (lf 8389501029) (lf 112163272884252)) (node (node (lf 22542605918217) (lf 14161362986) (lf 22542605918217) (lf 22542605918217)) (lf 14832738445) (lf 2039929) (lf 1144006672784883728)) (node (node (lf 97318390292645) (lf 129751499767816) (lf 97318390292645) (lf 97318390292645)) (lf 16711885013) (lf 3293453) (lf 900812289282998300))) (node (node (node (lf 110512261243017) (lf 8265060173910305767468) (lf 110512261243017) (lf 110512261243017)) (lf 35737953443865) (lf 16443547845) (lf 3539297)) (node (node (lf 10330573011789929414664) (lf 9372081032898448162936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8412634141899923931268) (lf 9298226494919463764140) (lf 1144021519279570988)) (node (node (lf 57727649128457) (lf 1062965522885083192) (lf 57727649128457) (lf 57727649128457)) (lf 15101173961) (lf 2056315) (lf 927851479636181008)) (node (node (lf 8707709974640019669132) (lf 129752305074196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 2056403) (lf 3473693) (lf 927847081589604380)))) (node (node (node (node (lf 1335431) (lf 1135020364117164060) (lf 1335431) (lf 1335431)) (node (lf 4362477585) (lf 103365502009386) (lf 4362477585) (lf 4362477585)) (lf 778319) (lf 3178813)) (node (node (lf 24740957921293) (lf 9150503900445091135552) (lf 24740957921293) (lf 24740957921293)) (lf 16778756266) (lf 66527500509225) (lf 3187075)) (node (node (lf 15101075609) (lf 1098994316951322636) (lf 15101075609) (lf 15101075609)) (lf 14564270277) (lf 7852679219) (lf 1144037461594194016)) (node (node (lf 8560118009301034123428) (lf 1099005866588143720) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9003002018649834406036) (lf 139105067245805) (lf 1134990677302804504))) (node (node (node (lf 10000343173) (lf 9371720700947792756776) (lf 10000343173) (lf 10000343173)) (node (lf 12886352040) (lf 134152230699056) (lf 12886352040) (lf 12886352040)) (lf 1892581) (lf 3375433)) (node (node (lf 13825556614) (lf 9372062987713613070400) (lf 13825556614) (lf 13825556614)) (lf 12953559213) (lf 7449960491) (lf 105564055535632)) (node (node (lf 11611185285) (lf 116009483092004) (lf 11611185285) (lf 11611185285)) (lf 59928551661581) (lf 9298276040563618513108) (lf 105557411463184)) (node (node (lf 59927477723179) (lf 6789194527430081380360) (lf 59927477723179) (lf 59927477723179)) (lf 6510288981) (lf 140204511772910) (lf 9298059816646293913624))) (node (node (node (lf 13356032135) (lf 7379562415175108132908) (lf 13356032135) (lf 13356032135)) (node (lf 134153036562596) (lf 129755526299716) (lf 134153036562596) (lf 134153036562596)) (lf 7315693637) (lf 3391829)) (node (node (lf 117108257235091) (lf 8265096221399022469198) (lf 117108257235091) (lf 117108257235091)) (lf 1663171) (lf 68726792233005) (lf 123156241842204)) (node (node (lf 57727649128487) (lf 950367285326413872) (lf 57727649128487) (lf 57727649128487)) (lf 8707854107422429315212) (lf 13872496543863466033208) (lf 1116987273641295888)) (node (node (lf 95119232770189) (lf 93467883945996) (lf 95119232770189) (lf 95119232770189)) (lf 16711885001) (lf 3457297) (lf 1008898681950502940))) (node (node (node (lf 7379454317793297612932) (lf 9298113870836938735660) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1581241) (lf 1892455) (lf 3375473)) (node (node (lf 10268876937) (lf 950360685572194312) (lf 10268876937) (lf 10268876937)) (lf 5302198343) (lf 1040495) (lf 927847087293972544)) (node (node (lf 128104447402149) (lf 116011093704764) (lf 128104447402149) (lf 128104447402149)) (lf 15034056904) (lf 16980599019) (lf 1135020364117164048)) (node (node (lf 7449485355) (lf 8560081973902582349860) (lf 7449485355) (lf 7449485355)) (lf 6510321749) (lf 3227941) (lf 1135012667535654940)))) (node (node (node (node (lf 1597587) (lf 1135023662652096540) (lf 1597587) (lf 1597587)) (node (lf 3288703017) (lf 11811569712) (lf 3288703017) (lf 3288703017)) (lf 1585320401457348696) (lf 3375425)) (node (node (lf 80999653353768227677749252) (lf 8265069192104676802624) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 35738221912093) (lf 128108608430249) (lf 3441021)) (node (node (lf 352291) (lf 950356288330924052) (lf 352291) (lf 352291)) (lf 15638143177) (lf 66528306045013) (lf 1144050657881211000)) (node (node (lf 1400875) (lf 15839420524) (lf 1400875) (lf 1400875)) (lf 974937) (lf 1139548160517701820) (lf 7822176175558769311768))) (node (node (node (lf 11074117765) (lf 7822284270745919422504) (lf 11074117765) (lf 11074117765)) (node (lf 1378164161560985618) (lf 127555697705016) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1925351) (lf 3490121)) (node (node (lf 149536802742284) (lf 9371900862525073948744) (lf 149536802742284) (lf 149536802742284)) (lf 35738356260913) (lf 15906726059) (lf 138551552344080)) (node (node (lf 10847144904496058220550) (lf 1071972720797663268) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 12249124504285601103884) (lf 17114800375) (lf 116553869918224)) (node (node (lf 59926672416805) (lf 8781442887394336833544) (lf 59926672416805) (lf 59926672416805)) (lf 6510288969) (lf 3318163) (lf 9150539907251877609496))) (node (node (node (lf 40134926016521) (lf 8265006130714777223212) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675520786580) (lf 130857453863016) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 6778560549) (lf 3539285)) (node (node (lf 14295441557) (lf 9150593983432754987092) (lf 14295441557) (lf 14295441557)) (lf 97926681115941660810297348) (lf 139104127590605) (lf 138549404860444)) (node (node (lf 31339370061861) (lf 14161412144) (lf 31339370061861) (lf 31339370061861)) (lf 1504262754990153798) (lf 136905775456441) (lf 918839882200645648)) (node (node (lf 97318390243469) (lf 101164465455116) (lf 97318390243469) (lf 97318390243469)) (lf 1007709) (lf 3277077) (lf 864785690750451740))) (node (node (node (lf 2885787659) (lf 9298276000423524368428) (lf 2885787659) (lf 2885787659)) (lf 12953526441) (lf 15638257863) (lf 3482023)) (node (node (lf 14563877001) (lf 1044951121154342920) (lf 14563877001) (lf 14563877001)) (lf 13490512007) (lf 139654017663206) (lf 1116999922857476160)) (node (node (lf 128105521160359) (lf 1071972722408276028) (lf 128105521160359) (lf 128105521160359)) (lf 1990867) (lf 2089211) (lf 1144030862041055248)) (node (node (lf 4228210727) (lf 103365099356196) (lf 4228210727) (lf 4228210727)) (lf 6241820749) (lf 3162407) (lf 1117002666804314140))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008918473160097820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1360147564766560298) (lf 6789194543922755797030) (lf 1360147564766560298) (lf 1360147564766560298)) (lf 8389369885) (lf 3457327)) (node (node (lf 1663115) (lf 8265042170506912530496) (lf 1663115) (lf 1663115)) (lf 12953526441) (lf 15503777959) (lf 3252619)) (node (node (lf 10478164980977407000588) (lf 950340894631034892) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12101532535098123534404) (lf 7449976881) (lf 954875284275494988)) (node (node (lf 101716168319113) (lf 1044951125180874820) (lf 101716168319113) (lf 101716168319113)) (lf 102762089264516544363790356) (lf 68727329366077) (lf 1144052852273938448))) (node (node (node (lf 1409392645) (lf 1135043453861691420) (lf 1409392645) (lf 1409392645)) (node (lf 4362477609) (lf 11811668016) (lf 4362477609) (lf 4362477609)) (lf 1843417) (lf 3522881)) (node (node (lf 94567463469188) (lf 9150539929242110165056) (lf 94567463469188) (lf 94567463469188)) (lf 1423205656265465900) (lf 1117020816129425576) (lf 3383707)) (node (node (lf 1351717) (lf 1071972719723921428) (lf 1351717) (lf 1351717)) (lf 5302231115) (lf 139104933028053) (lf 918817891967762448)) (node (node (lf 1417261) (lf 6493992579054663139336) (lf 1417261) (lf 1417261)) (lf 1777875) (lf 14093884496544902398014) (lf 7379562404179991855128))) (node (node (node (lf 1105927) (lf 9298077839840896450600) (lf 1105927) (lf 1105927)) (node (lf 16443187365) (lf 127555966140476) (lf 16443187365) (lf 16443187365)) (lf 1990851) (lf 3490125)) (node (node (lf 1220629) (lf 9298113888429124780108) (lf 1220629) (lf 1220629)) (lf 1441187618913452080) (lf 15772246187) (lf 105564055535644)) (node (node (lf 1384489) (lf 1062965521677123622) (lf 1384489) (lf 1384489)) (lf 15906480325) (lf 17114783975) (lf 864783491727163408)) (node (node (lf 59927477723173) (lf 103363220307976) (lf 59927477723173) (lf 59927477723173)) (lf 8120901657) (lf 3326217) (lf 9372080980121890029592))) (node (node (node (lf 110511187370119) (lf 9298059827641410191404) (lf 110511187370119) (lf 110511187370119)) (lf 16510288038) (lf 16443613413) (lf 3473761)) (node (node (lf 1253401) (lf 9298276029010826690656) (lf 1253401) (lf 1253401)) (lf 117111747289221) (lf 1135037413930598572) (lf 864785697394393132)) (node (node (lf 57727112224777) (lf 950362887816708152) (lf 57727112224777) (lf 57727112224777)) (lf 13893214409) (lf 9187586568371679461560) (lf 1135012667535654928)) (node (node (lf 6936768500368374268044) (lf 134149814779916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1810643) (lf 3490073) (lf 1144008871808172060)))) (node (node (node (node (lf 1597573) (lf 954876376337989660) (lf 1597573) (lf 1597573)) (node (lf 401453) (lf 127554489745446) (lf 401453) (lf 401453)) (lf 16980353237) (lf 3277107)) (node (node (lf 42332338626571) (lf 7600977398250670227520) (lf 42332338626571) (lf 42332338626571)) (lf 136901614182553) (lf 8121032777) (lf 3449251)) (node (node (lf 1581209) (lf 950367282910494732) (lf 1581209) (lf 1581209)) (lf 12101532535098123517960) (lf 202317522370608) (lf 1135023667417153620)) (node (node (lf 128105521225897) (lf 14161576004) (lf 128105521225897) (lf 128105521225897)) (lf 134704470204565) (lf 14020088513050675216444) (lf 918817891967795224))) (node (node (node (lf 4630683653) (lf 8264916056523206393896) (lf 4630683653) (lf 4630683653)) (node (lf 105564995944616) (lf 8781713125362212110384) (lf 105564995944616) (lf 105564995944616)) (lf 942187) (lf 3260741)) (node (node (lf 112161729912964) (lf 9298167925027583557696) (lf 112161729912964) (lf 112161729912964)) (lf 1548461) (lf 1925227) (lf 3539327)) (node (node (lf 11611218085) (lf 116009482993700) (lf 11611218085) (lf 11611218085)) (lf 15772278987) (lf 139104664461525) (lf 1143997876691730448)) (node (node (lf 24741897609229) (lf 6789149491433807593480) (lf 24741897609229) (lf 24741897609229)) (lf 2023623) (lf 17114808566) (lf 9150449835259330035736))) (node (node (node (lf 13355786375) (lf 9371954888128416448552) (lf 13355786375) (lf 13355786375)) (node (lf 16443220117) (lf 15570108478) (lf 16443220117) (lf 16443220117)) (lf 7047258181) (lf 3490127)) (node (node (lf 10182981044251920580612) (lf 9298276018015710412876) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 565315) (lf 8389501005) (lf 113260637044764)) (node (node (lf 57727112241189) (lf 116010288300080) (lf 57727112241189) (lf 57727112241189)) (lf 15906480269) (lf 66528306077753) (lf 864785690750451728)) (node (node (lf 97318390292621) (lf 130851011411976) (lf 97318390292621) (lf 97318390292621)) (lf 14564368537) (lf 3375377) (lf 918826688060915740))) (node (node (node (lf 756688309476966532) (lf 9298077842039919706156) (lf 756688309476966532) (lf 756688309476966532)) (lf 66524816023593) (lf 16443547813) (lf 3309923)) (node (node (lf 10330573028832560988180) (lf 950336496316022792) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8412670170696942895236) (lf 1135037413527748780) (lf 900827140743299136)) (node (node (lf 57728185999369) (lf 1071972722139840568) (lf 57728185999369) (lf 57728185999369)) (lf 13826097352) (lf 8523849851) (lf 1135017065582231568)) (node (node (lf 8707709976289488437388) (lf 6494001601647080685604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 2056395) (lf 3490077) (lf 954868679756480540)))) (node (node (node (node (lf 1597575) (lf 1144027563506122780) (lf 1597575) (lf 1597575)) (node (lf 532529) (lf 129753781469226) (lf 532529) (lf 532529)) (lf 1040479) (lf 3244349)) (node (node (lf 42333143965709) (lf 9298077853035035983936) (lf 42333143965709) (lf 42333143965709)) (lf 16778756266) (lf 108807751456828358694338600) (lf 3375485)) (node (node (lf 15033958552) (lf 14161117196) (lf 15033958552) (lf 15033958552)) (lf 15638012101) (lf 1126035163149394130) (lf 1144037463741677664)) (node (node (lf 8560081976655523119240) (lf 15570985064) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9002984002601856041108) (lf 1139548161054703836) (lf 1143997876691763224))) (node (node (node (lf 11074084997) (lf 7379562412976084877352) (lf 11074084997) (lf 11074084997)) (node (lf 105564995944616) (lf 12616958002) (lf 105564995944616) (lf 105564995944616)) (lf 1925349) (lf 3408201)) (node (node (lf 26939175837705) (lf 9372081002112122585152) (lf 26939175837705) (lf 26939175837705)) (lf 8523358271) (lf 16040960235) (lf 107215269134352)) (node (node (lf 15369347237) (lf 950367284521107492) (lf 15369347237) (lf 15369347237)) (lf 12249124504285601153092) (lf 2023543) (lf 109955994845200)) (node (node (lf 59926403964941) (lf 6936768480020026228744) (lf 59926403964941) (lf 59926403964941)) (lf 5973385289) (lf 3162371) (lf 9371846792941266337816))) (node (node (node (lf 1122313) (lf 7527136367765052981292) (lf 1122313) (lf 1122313)) (node (lf 134153036562580) (lf 130855037943876) (lf 134153036562580) (lf 134153036562580)) (lf 7315693605) (lf 3424597)) (node (node (lf 14295408787) (lf 9298276019115222040654) (lf 14295408787) (lf 14295408787)) (lf 1613893) (lf 139104127639757) (lf 123158389325852)) (node (node (lf 31338833174537) (lf 1062965522348212272) (lf 31338833174537) (lf 31338833174537)) (lf 1695823) (lf 13872496543862660726840) (lf 1135001672419213328)) (node (node (lf 130303739125925) (lf 8560081960708442816524) (lf 130303739125925) (lf 130303739125925)) (lf 14564270233) (lf 3490065) (lf 1116985074618007580))) (node (node (node (lf 900812294652502150) (lf 9371900847131911159852) (lf 900812294652502150) (lf 900812294652502150)) (lf 1515689) (lf 7449927719) (lf 3408241)) (node (node (lf 12416393365) (lf 950362884595482632) (lf 12416393365) (lf 12416393365)) (lf 6912860231) (lf 909391) (lf 954870336271843392)) (node (node (lf 101716705222823) (lf 950367286131720252) (lf 101716705222823) (lf 101716705222823)) (lf 696403) (lf 2072827) (lf 1008922871206674448)) (node (node (lf 4228259879) (lf 8781442902787499622436) (lf 4228259879) (lf 4228259879)) (lf 6510321741) (lf 3260709) (lf 1144019866924613660)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144030862041055260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605713) (lf 8560118009296671146032) (lf 35737416605713) (lf 35737416605713)) (lf 1585320401457348696) (lf 3408193)) (node (node (lf 81000834017453136196747268) (lf 9150512907644345892928) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 68723839311917) (lf 136904835899561) (lf 3473789)) (node (node (lf 417827) (lf 950360686377500692) (lf 417827) (lf 417827)) (lf 15638012041) (lf 13724918087124272316500) (lf 1144052852273938467)) (node (node (lf 10994736873683535806474) (lf 1099009165123027054) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 729111) (lf 9335178535360133824700) (lf 7084324427007554584600))) (node (node (node (lf 13221601413) (lf 8265006128515753967656) (lf 13221601413) (lf 13221601413)) (node (lf 12685090981) (lf 129754720993336) (lf 12685090981) (lf 12685090981)) (lf 1990887) (lf 3539273)) (node (node (lf 149536802742280) (lf 9372062992111659581512) (lf 149536802742280) (lf 149536802742280)) (lf 35738222010417) (lf 16846282987) (lf 89620398440472)) (node (node (lf 11342766215) (lf 1098994318561935396) (lf 11342766215) (lf 11342766215)) (lf 15906480331) (lf 16712130791) (lf 123151744991248)) (node (node (lf 33538393350157) (lf 9002803816279254106120) (lf 33538393350157) (lf 33538393350157)) (lf 8120967257) (lf 3326211) (lf 9298113859841822457880))) (node (node (node (lf 40134926082057) (lf 9150449846254446313516) (lf 40134926082057) (lf 40134926082057)) (node (lf 16577405095) (lf 134155988795496) (lf 16577405095) (lf 16577405095)) (lf 15906709733) (lf 3318163)) (node (node (lf 14295408773) (lf 9371954912317672259668) (lf 14295408773) (lf 14295408773)) (lf 97926681115943859833552900) (lf 139104127590573) (lf 138551552344092)) (node (node (lf 26940786647049) (lf 116011093688370) (lf 26940786647049) (lf 26940786647049)) (lf 1695947) (lf 136904835801273) (lf 927847081589604368)) (node (node (lf 130304007577765) (lf 103363488743436) (lf 130304007577765) (lf 130304007577765)) (lf 761883) (lf 3293461) (lf 918828887084204060))) (node (node (node (lf 1155211) (lf 9372062976718496792620) (lf 1155211) (lf 1155211)) (lf 16711688377) (lf 15638257831) (lf 3506545)) (node (node (lf 14564139161) (lf 1062965519663857672) (lf 14564139161) (lf 14564139161)) (lf 15503843527) (lf 131407344877774) (lf 1135012670153392192)) (node (node (lf 128104447402121) (lf 1098994320172548156) (lf 128104447402121) (lf 128104447402121)) (lf 1728659) (lf 2056435) (lf 1117015860944044048)) (node (node (lf 7449436199) (lf 127554355527716) (lf 7449436199) (lf 7449436199)) (lf 8389369941) (lf 3162411) (lf 1135017065582231580))))) (node (node (node (node (node (lf 1106053) (lf 1117004865827602460) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 8560081975002093977638) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 3522863)) (node (node (lf 13624500363) (lf 9150485886046581620800) (lf 13624500363) (lf 13624500363)) (lf 12416524441) (lf 9076870068535266164902) (lf 3375481)) (node (node (lf 10478164998020038606868) (lf 950356287794053132) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12101460469257547055112) (lf 7449944113) (lf 1117004870861127756)) (node (node (lf 128105521160357) (lf 1062965523690389572) (lf 128105521160357) (lf 128105521160357)) (lf 102762974726248130400632852) (lf 68726792364093) (lf 756688302966538264))) (node (node (node (lf 2483134469) (lf 1144050653250650140) (lf 2483134469) (lf 2483134469)) (node (lf 3288670225) (lf 107763951239216) (lf 3288670225) (lf 3288670225)) (lf 876645) (lf 3547567)) (node (node (lf 112159649513604) (lf 9298113881832055013440) (lf 112159649513604) (lf 112159649513604)) (lf 1423205656064000028) (lf 1049465172316979368) (lf 3408255)) (node (node (lf 10773096719422698307588) (lf 1098994317488193556) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13893214411) (lf 16980582645) (lf 927825091356721168)) (node (node (lf 33538393350187) (lf 8560027915313891016712) (lf 33538393350187) (lf 33538393350187)) (lf 2023641) (lf 14093884496544365527102) (lf 7527136356769936703512))) (node (node (node (lf 2617319431) (lf 9371864816135868874792) (lf 2617319431) (lf 2617319431)) (node (lf 16443187349) (lf 129754989428796) (lf 16443187349) (lf 16443187349)) (lf 1990819) (lf 3359055)) (node (node (lf 15944596496389) (lf 9371900864724097204300) (lf 15944596496389) (lf 15944596496389)) (lf 12953559217) (lf 9224444023324234301610) (lf 107215269134364)) (node (node (lf 26940786663461) (lf 1098994318696153126) (lf 26940786663461) (lf 26940786663461)) (lf 13758931085) (lf 2089207) (lf 918826688060915728)) (node (node (lf 59926403915789) (lf 9127313416) (lf 59926403915789) (lf 59926403915789)) (lf 15101272277) (lf 3178765) (lf 774711497837576220))) (node (node (node (lf 92919001325701) (lf 9371846803936382615596) (lf 92919001325701) (lf 92919001325701)) (lf 2015398) (lf 15906676933) (lf 3490145)) (node (node (lf 31337759285257) (lf 9372063005305799114848) (lf 31337759285257) (lf 31337759285257)) (lf 8412670172896167502018) (lf 1067481769849749676) (lf 878307491996762156)) (node (node (lf 31339370061833) (lf 950367285863284792) (lf 31339370061833) (lf 31339370061833)) (lf 15101190349) (lf 1121531562716496056) (lf 1144019866924613648)) (node (node (lf 8707709976289488486564) (lf 96766955749396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 2056413) (lf 3391773) (lf 900825483422728220)))) (node (node (node (node (lf 1138823) (lf 1008919572671741980) (lf 1138823) (lf 1138823)) (node (lf 4362477609) (lf 96768432144426) (lf 4362477609) (lf 4362477609)) (lf 16980353229) (lf 3309875)) (node (node (lf 15944059559941) (lf 7822338327135587500096) (lf 15944059559941) (lf 15944059559941)) (lf 1540266) (lf 8121032745) (lf 3473785)) (node (node (lf 1843353) (lf 1044951121422778380) (lf 1843353) (lf 1843353)) (lf 13490512069) (lf 202317522337840) (lf 1144030862041055267)) (node (node (lf 128104984289417) (lf 1062977069569114216) (lf 128104984289417) (lf 128104984289417)) (lf 9003002018649834406084) (lf 14020088513050138345532) (lf 927825091356753944))) (node (node (node (lf 4630814725) (lf 9150359772062875484200) (lf 4630814725) (lf 4630814725)) (node (lf 11879678120) (lf 129754184122416) (lf 11879678120) (lf 11879678120)) (lf 876611) (lf 3293509)) (node (node (lf 1695883) (lf 9371954901322555981888) (lf 1695883) (lf 1695883)) (lf 2072765) (lf 7449976939) (lf 10938974224)) (node (node (lf 125905692598437) (lf 950360687451242532) (lf 125905692598437) (lf 125905692598437)) (lf 8634004080183119200394) (lf 16980549845) (lf 92361661317136)) (node (node (lf 59926403964965) (lf 8560036922513145774088) (lf 59926403964965) (lf 59926403964965)) (lf 135254427451590) (lf 17114808558) (lf 9298023787849274884120))) (node (node (node (lf 1368199) (lf 9372062974519473537064) (lf 1368199) (lf 1368199)) (node (lf 16443023509) (lf 15838576702) (lf 16443023509) (lf 16443023509)) (lf 7047258149) (lf 3539279)) (node (node (lf 10182981046451145187332) (lf 9372062994310682837068) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1614019) (lf 8389500973) (lf 116559171977244)) (node (node (lf 31339370061863) (lf 950360688256548912) (lf 31339370061863) (lf 31339370061863)) (lf 130306960629957) (lf 13872496543863466164312) (lf 918828887084204048)) (node (node (lf 130304007577771) (lf 134149546344456) (lf 130304007577771) (lf 130304007577771)) (lf 16711950553) (lf 3408145) (lf 927833887449874460))) (node (node (node (lf 900803497552822404) (lf 9371864818334892130348) (lf 900803497552822404) (lf 900803497552822404)) (lf 66524816023577) (lf 15369543845) (lf 3342697)) (node (node (lf 10330573028832560988168) (lf 950340894362599432) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8412670172895966150788) (lf 1957999) (lf 918839888039215168)) (node (node (lf 97318121824421) (lf 1098994319904112696) (lf 97318121824421) (lf 97318121824421)) (lf 15034073292) (lf 17114833147) (lf 1144024264971190288)) (node (node (lf 3288686631) (lf 8560036937906308562980) (lf 3288686631) (lf 3288686631)) (lf 137453719142602) (lf 3522845) (lf 1008911876090232860)))) (node (node (node (node (lf 1597579) (lf 1008922871206674460) (lf 1597579) (lf 1597579)) (node (lf 401425) (lf 130853293113386) (lf 401425) (lf 401425)) (lf 1843297) (lf 3277117)) (node (node (lf 42334217707533) (lf 9371864829330008408128) (lf 42334217707533) (lf 42334217707533)) (lf 2048170) (lf 136904835915977) (lf 3391869)) (node (node (lf 303139) (lf 950349691261059092) (lf 303139) (lf 303139)) (lf 13490495625) (lf 2007157) (lf 1135043456478969976)) (node (node (lf 8560118005452542083208) (lf 1071986467847127148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9003002017000365523092) (lf 1139548161054703804) (lf 6346436649659320827928))) (node (node (node (lf 13221568645) (lf 7527136365566029725736) (lf 13221568645) (lf 13221568645)) (node (lf 168228701880338) (lf 103366441533496) (lf 168228701880338) (lf 168228701880338)) (lf 1876163) (lf 3424585)) (node (node (lf 1225005488064790536) (lf 8265096218100487585864) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 1581121) (lf 16846266603) (lf 123156241842192)) (node (node (lf 8412490009117514285188) (lf 1044951123033391140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12249052438445024641036) (lf 8523817079) (lf 112155286536208)) (node (node (lf 33538393350181) (lf 8560081958509419560968) (lf 33538393350181) (lf 33538393350181)) (lf 8120901717) (lf 3285391) (lf 9371864807339775852568))) (node (node (node (lf 22541666230281) (lf 7600923344060025405484) (lf 22541666230281) (lf 22541666230281)) (node (lf 134152767963284) (lf 134153572876356) (lf 134152767963284) (lf 134152767963284)) (lf 7852564549) (lf 3473749)) (node (node (lf 10268876933) (lf 9372062995410194464846) (lf 10268876933) (lf 10268876933)) (lf 46734412161093) (lf 139104127639725) (lf 136350381572124)) (node (node (lf 57728185999399) (lf 1071972721602969648) (lf 57728185999399) (lf 57728185999399)) (lf 12322920488879339946054) (lf 13872496542763149099064) (lf 1144008871808172048)) (node (node (lf 130303739125901) (lf 8781442889593360089100) (lf 130303739125901) (lf 130303739125901)) (lf 16711884953) (lf 3522833) (lf 1134999473395925020))) (node (node (node (lf 900812294652502148) (lf 9298167914032467279916) (lf 900812294652502148) (lf 900812294652502148)) (lf 1515673) (lf 16040927463) (lf 3441009)) (node (node (lf 14563877013) (lf 116007604043784) (lf 14563877013) (lf 14563877013)) (lf 13893181639) (lf 8523735119) (lf 1008911880586788928)) (node (node (lf 97318121824393) (lf 1044951124644003900) (lf 97318121824393) (lf 97318121824393)) (lf 1745107) (lf 17114816755) (lf 1117009263874179088)) (node (node (lf 7449485351) (lf 96768029491236) (lf 7449485351) (lf 7449485351)) (lf 8389402717) (lf 3309861) (lf 918844280247222300)))) (node (node (node (node (lf 872488965) (lf 1117015860944044060) (lf 872488965) (lf 872488965)) (node (lf 4362477613) (lf 101166881374256) (lf 4362477613) (lf 4362477613)) (lf 193520556818524) (lf 3440961)) (node (node (lf 81000834017453136398098436) (lf 9298086860234290741312) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 68723839311901) (lf 128108474212521) (lf 3506557)) (node (node (lf 1351843) (lf 950362885400789012) (lf 1351843) (lf 1351843)) (lf 128107668906121) (lf 16712114419) (lf 83564762955792)) (node (node (lf 11611234443) (lf 15973638254) (lf 11611234443) (lf 11611234443)) (lf 974919) (lf 1139544861982818492) (lf 7379472332187444281368))) (node (node (node (lf 13221666949) (lf 9150449844055423057960) (lf 13221666949) (lf 13221666949)) (node (lf 12685090965) (lf 130854232637496) (lf 12685090965) (lf 12685090965)) (lf 1892547) (lf 3375437)) (node (node (lf 1225005488064790536) (lf 9372081006510169096264) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 1441187619047702584) (lf 16040943819) (lf 107212584484888)) (node (node (lf 15503532199) (lf 14161313828) (lf 15503532199) (lf 15503532199)) (lf 13758980237) (lf 2040055) (lf 136347495137296)) (node (node (lf 59927477755949) (lf 96766150443016) (lf 59927477755949) (lf 59927477755949)) (lf 6510288921) (lf 3350935) (lf 9371900836136794882072))) (node (node (node (lf 79791760605864921497911300) (lf 9298023798844391161900) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1507494) (lf 130857722298476) (lf 1507494) (lf 1507494)) (lf 16443580645) (lf 3375457)) (node (node (lf 954846693886673028) (lf 9298276022413756923988) (lf 954846693886673028) (lf 954846693886673028)) (lf 117111747322053) (lf 130307497500845) (lf 139651063988252)) (node (node (lf 57727649128485) (lf 127557509644338) (lf 57727649128485) (lf 57727649128485)) (lf 1958095) (lf 1121531563521933528) (lf 954868679756480528)) (node (node (lf 103915728511117) (lf 127552744914956) (lf 103915728511117) (lf 103915728511117)) (lf 1007691) (lf 3408153) (lf 954857684640038940))) (node (node (node (lf 11476770955) (lf 9372080991117006307372) (lf 11476770955) (lf 11476770955)) (lf 12416524441) (lf 16577847527) (lf 3539313)) (node (node (lf 972878684850651272) (lf 1071972718918615048) (lf 972878684850651272) (lf 972878684850651272)) (lf 1646665) (lf 139654017663182) (lf 1135014321366990912)) (node (node (lf 101716705222821) (lf 14161510460) (lf 101716705222821) (lf 101716705222821)) (lf 1744981) (lf 2056427) (lf 1144037459110920208)) (node (node (lf 7449600043) (lf 129753378816036) (lf 7449600043) (lf 7449600043)) (lf 6241820701) (lf 3244331) (lf 1144024264971190300))))) (node (node (node (node (node (lf 1138821) (lf 1135019264605519900) (lf 1138821) (lf 1138821)) (node (lf 4362477613) (lf 8560118003799113007142) (lf 4362477613) (lf 4362477613)) (lf 16980386013) (lf 3162419)) (node (node (lf 1155085) (lf 9298059838636526469184) (lf 1155085) (lf 1155085)) (lf 16711622825) (lf 1908841) (lf 3408249)) (node (node (lf 10478164998020038606860) (lf 950360685840629772) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 99135754527523827993837576) (lf 7315726385) (lf 1144026468625399884)) (node (node (lf 128104447385737) (lf 1071972722945146948) (lf 128104447385737) (lf 128104447385737)) (lf 134705007206597) (lf 14020088513050675347548) (lf 864774695634042904))) (node (node (node (lf 4630618117) (lf 1144052852273938460) (lf 4630618117) (lf 4630618117)) (node (lf 4362477585) (lf 8781695110963702595632) (lf 4362477585) (lf 4362477585)) (lf 942181) (lf 3178821)) (node (node (lf 112161729912970) (lf 9371900858127027437632) (lf 112161729912970) (lf 112161729912970)) (lf 1581245) (lf 1117020816129196200) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 14161182740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15772262603) (lf 16712114405) (lf 954846689523597328)) (node (node (lf 26941055131661) (lf 90169080578056) (lf 26941055131661) (lf 26941055131661)) (lf 1728711) (lf 14093884494345342271550) (lf 7600923333064909127704))) (node (node (node (lf 1122439) (lf 8265096200508301541416) (lf 1122439) (lf 1122439)) (node (lf 12684927125) (lf 130854501072956) (lf 12684927125) (lf 12684927125)) (lf 8929278100447367282850) (lf 3440975)) (node (node (lf 46731190542357) (lf 9298167931624653324364) (lf 46731190542357) (lf 46731190542357)) (lf 12953526449) (lf 1941613) (lf 109964249595932)) (node (node (lf 31338833174565) (lf 14161330214) (lf 31338833174565) (lf 31338833174565)) (lf 15906611405) (lf 2023655) (lf 1134999473395925008)) (node (node (lf 59927477723149) (lf 127552476479496) (lf 59927477723149) (lf 59927477723149)) (lf 14564368585) (lf 3244301) (lf 864783491727163420))) (node (node (node (lf 110511187370117) (lf 7822338316140471222316) (lf 110511187370117) (lf 110511187370117)) (lf 1515577) (lf 15906676901) (lf 3514795)) (node (node (lf 10330428896601853558792) (lf 9372081019704308629600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7822338331541218279556) (lf 1135037413930401964) (lf 918841537910636588)) (node (node (lf 57728186064937) (lf 1044951124375568440) (lf 57728186064937) (lf 57728186064937)) (lf 15101190345) (lf 1121530463204868280) (lf 918844280247222288)) (node (node (lf 8707709976289488486540) (lf 103364025614356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1728715) (lf 3440925) (lf 918839882200645660)))) (node (node (node (node (lf 1204359) (lf 1117005965339246620) (lf 1204359) (lf 1204359)) (node (lf 3288670225) (lf 101166478721066) (lf 3288670225) (lf 3288670225)) (lf 794719) (lf 3326259)) (node (node (lf 42332338626565) (lf 8265060184905422045248) (lf 42332338626565) (lf 42332338626565)) (lf 2048188) (lf 7047028777) (lf 3506553)) (node (node (lf 1843393) (lf 1062965519932293132) (lf 1843393) (lf 1843393)) (lf 15638012103) (lf 202317388120112) (lf 1144030862041055299)) (node (node (lf 6789194545579406164104) (lf 1071984268823871592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8117540287063797563540) (lf 14020088509751603462204) (lf 1116976278524887064))) (node (node (node (lf 9463472261) (lf 9297933724652820332584) (lf 9463472261) (lf 9463472261)) (node (lf 12886352044) (lf 130853695766576) (lf 12886352044) (lf 12886352044)) (lf 106994141370981130044981282) (lf 3342661)) (node (node (lf 1695879) (lf 9298276011418640646208) (lf 1695879) (lf 1695879)) (lf 16980091053) (lf 7315742763) (lf 13086457872)) (node (node (lf 15369314469) (lf 950362886474530852) (lf 15369314469) (lf 15369314469)) (lf 1679437) (lf 16443547861) (lf 94560953008144)) (node (node (lf 33538124898317) (lf 91268592222216) (lf 33538124898317) (lf 33538124898317)) (lf 1777753) (lf 17114775790) (lf 9371810764144247308312))) (node (node (node (lf 1630343) (lf 9372080988917983051816) (lf 1630343) (lf 1630343)) (node (lf 103366442385556) (lf 15972810814) (lf 103366442385556) (lf 103366442385556)) (lf 7852630117) (lf 3375445)) (node (node (lf 10268876947) (lf 9372081008709192351820) (lf 10268876947) (lf 10268876947)) (lf 1630403) (lf 7315497005) (lf 116561319460892)) (node (node (lf 26940786663433) (lf 950362887279837232) (lf 26940786663433) (lf 26940786663433)) (lf 130305886822541) (lf 13872496543863466164280) (lf 1008900880973791248)) (node (node (lf 103915460059301) (lf 90169349013516) (lf 103915460059301) (lf 103915460059301)) (lf 15101272217) (lf 3440913) (lf 954855485616750620))) (node (node (node (lf 900812293645844612) (lf 9298086849239174463532) (lf 900812293645844612) (lf 900812293645844612)) (lf 66524279021593) (lf 9003074085041038983332) (lf 3285391)) (node (node (lf 10330573028832560971784) (lf 950349690455752712) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1630279) (lf 8523735119) (lf 918841539252813888)) (node (node (lf 92919941079177) (lf 14161477688) (lf 92919941079177) (lf 92919941079177)) (lf 15034073288) (lf 16980599027) (lf 1144026463994478608)) (node (node (lf 4228259883) (lf 91270471270436) (lf 4228259883) (lf 4228259883)) (lf 1810525) (lf 3178789) (lf 1116998268757737500)))) (node (node (node (node (lf 1335443) (lf 1117009263874179100) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 134151828045866) (lf 35737416605737) (lf 35737416605737)) (lf 1585320401457348696) (lf 3350935)) (node (node (lf 42334217805837) (lf 7822347334334842257472) (lf 42334217805837) (lf 42334217805837)) (lf 1548349) (lf 136904835915945) (lf 3416479)) (node (node (lf 319523) (lf 950350790772703252) (lf 319523) (lf 319523)) (lf 128106595131529) (lf 68727597867093) (lf 1135043458626453624)) (node (node (lf 8560118009301034107016) (lf 1099008065611399276) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 729159) (lf 1139548161054572732) (lf 7084306412609045069848))) (node (node (node (lf 10000375941) (lf 7600923341861002149928) (lf 10000375941) (lf 10000375941)) (node (lf 168232929878050) (lf 12348538936) (lf 168232929878050) (lf 168232929878050)) (lf 1876131) (lf 3457353)) (node (node (lf 149534722326536) (lf 9150539933640156676168) (lf 149534722326536) (lf 149534722326536)) (lf 35738356260921) (lf 15906726091) (lf 123158389325840)) (node (node (lf 1368103) (lf 1062965521542905892) (lf 1368103) (lf 1368103)) (lf 12249124504285601153036) (lf 16712130803) (lf 113254932381712)) (node (node (lf 26941055082509) (lf 8707655911099364409352) (lf 26941055082509) (lf 26941055082509)) (lf 5973385241) (lf 3293443) (lf 8265096191712208519192))) (node (node (node (lf 40133852274697) (lf 7822284272944942678060) (lf 40133852274697) (lf 40133852274697)) (node (lf 134153036398740) (lf 129757942218856) (lf 134153036398740) (lf 134153036398740)) (lf 7852564517) (lf 3490133)) (node (node (lf 117108257235077) (lf 9372081009808703979598) (lf 117108257235077) (lf 117108257235077)) (lf 97926681079912863791333380) (lf 130307900154029) (lf 136352529055772)) (node (node (lf 57727112241161) (lf 1098994319367241776) (lf 57727112241161) (lf 57727112241161)) (lf 1504262754990153802) (lf 136905775554793) (lf 900825483422728208)) (node (node (lf 103915728511141) (lf 96766418878476) (lf 103915728511141) (lf 103915728511141)) (lf 761931) (lf 3178773) (lf 1144006672784883740))) (node (node (node (lf 1138699) (lf 9371954890327439704108) (lf 1138699) (lf 1138699)) (lf 2039993) (lf 16577798375) (lf 3457393)) (node (node (lf 12416393353) (lf 950367282642059272) (lf 12416393353) (lf 12416393353)) (lf 15503794375) (lf 1144045712696983758) (lf 1008913531800387648)) (node (node (lf 128104984289447) (lf 1062965523153518652) (lf 128104984289447) (lf 128104984289447)) (lf 1728707) (lf 17114816747) (lf 1135023662652096528)) (node (node (lf 7449600049) (lf 101166076067876) (lf 7449600049) (lf 7449600049)) (lf 6510321693) (lf 3326245) (lf 1008916274136809500)))) (node (node (node (node (lf 2483101701) (lf 1135030259721961500) (lf 2483101701) (lf 2483101701)) (node (lf 3288702993) (lf 8781496952580097933360) (lf 3288702993) (lf 3288702993)) (lf 193520556818520) (lf 3473729)) (node (node (lf 112711552835723) (lf 9371873836529263165504) (lf 112711552835723) (lf 112711552835723)) (lf 68723570745373) (lf 136904835670185) (lf 3539325)) (node (node (lf 1368227) (lf 1044951121959649300) (lf 1368227) (lf 1368227)) (lf 8560262138234951729288) (lf 139104664576213) (lf 864774695634010128)) (node (node (lf 15772000427) (lf 16376291444) (lf 15772000427) (lf 15772000427)) (lf 581655) (lf 2089087) (lf 9297933715856727310360))) (node (node (node (lf 13221798021) (lf 9298023796645367906344) (lf 13221798021) (lf 13221798021)) (node (lf 16443220153) (lf 12616974396) (lf 16443220153) (lf 16443220153)) (lf 1990891) (lf 3391821)) (node (node (lf 3422724115) (lf 8265096220299510841420) (lf 3422724115) (lf 3422724115)) (lf 1441187619047702576) (lf 16040943787) (lf 878307490654584856)) (node (node (lf 15503515783) (lf 950360687585460262) (lf 15503515783) (lf 15503515783)) (lf 130305886871749) (lf 17114783987) (lf 138546786828304)) (node (node (lf 59926672416781) (lf 8560117987306438590472) (lf 59926672416781) (lf 59926672416781)) (lf 8120901705) (lf 3514795) (lf 9298275989428408090648))) (node (node (node (lf 79791760605869319544422404) (lf 9371810775139363586092) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2015416) (lf 134156257230956) (lf 2015416) (lf 2015416)) (lf 15638241477) (lf 3408225)) (node (node (lf 1677910035) (lf 9372062998708729348180) (lf 1677910035) (lf 1677910035)) (lf 125908377215173) (lf 139104127393965) (lf 774711505823563816)) (node (node (lf 31338833158153) (lf 129756532932658) (lf 31338833158153) (lf 31338833158153)) (lf 13893198023) (lf 1121531563521933496) (lf 1008911876090232848)) (node (node (lf 130304007577741) (lf 129751768203276) (lf 130304007577741) (lf 130304007577741)) (lf 614427) (lf 3424537) (lf 1008900880973791260))) (node (node (node (lf 13624254603) (lf 7527172407557188288576) (lf 13624254603) (lf 13624254603)) (lf 16711622825) (lf 16040911015) (lf 3277173)) (node (node (lf 33537050976269) (lf 1098994316682887176) (lf 33537050976269) (lf 33537050976269)) (lf 40136939708425) (lf 139654017630414) (lf 1144019869408149568)) (node (node (lf 97318121808009) (lf 127557509644350) (lf 97318121808009) (lf 97318121808009)) (lf 64327135043605) (lf 2072701) (lf 1135043453861691408)) (node (node (lf 7449600039) (lf 130852890460196) (lf 7449600039) (lf 7449600039)) (lf 8389369933) (lf 3260715) (lf 927853678659469340))))))
set_option maxRecDepth 524288 in
private def p18357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x111a341c68b0c6917b631285ec8c131a0c3044b7b95fa039a56ac41315a92de629e82810ac92dde144855e93a71b7c3a5822504660d9c1b284a710a6029c04989d295170f2c545438386e60e0a591cb230d112dd6049810696e70e3457882df09c92d2e5a582c296e30e842a94b6f891a28a25b6c48f14512dae29a885e96d319142e54b578e961b7c1b4823310a6029c1128b5696cf1a2c33a4af787922bda5b2c2810ac12d8e029874b044a02ea5b0c40d0816214c16a88568b6f000c32d85b6951714b454544eb824213aa5afc05501d92d7629a8b5b956e217a0b5c16b134d2d661b980c307092c462a984ef16221a3232bc6670cad2d5e04989d696ab18942ea4b538dbe01cc5a989bc8c8b1a8c3224b5380aa01643ce4b51882614d45a8460b8242182a57cc40701df15cc2928af881cf03bc1cd80e696a313c428685a7169f2b6c3384b39855a2ce25a6c3e107b204125a5c0eb168f2bf430e4af786ea2bda578c37515e12aee1ba8aba967f0bc41844b198cd2188c1614b118a1a19de33c8676905f103c4174b0585be0e3257bc52316092b7e1db8b1895170dd42058b1089ff28140b584fe906310342cc46058c4a1812106c26b041920be56f8b16841b0834160482d8d52180e33c86029053066414946df8dbe0a9c59f47c584ea2b023cac37516211b7e41486df168e20bc3ca88310a8a15e457b8a8b05291e5656b882d0f8a04343ca826d167e0a5c29a82bd8ad60acc15e4b498aa22cde59b8694968f0ab459f4b4595a2186a5a1cb290aa10af620982bc8f8b2cfc15387c4965f0dcc0638b2e9683036c069801a967f0a3436f828f0102130259ec48b06112cee205859a967315cc1474b13864a0fb2581c255151e0e4a3e2cab7106220a415987c49057103c1fa856b16251f1656b882d0a6a20ac20787c5162e197435186a116052cae1fd8b2a966f1a5c3434b358bd6199c34e4b2b8ad614d41b983b50a2e2caa584cb090a992cce2a28b1e96630f941474b2f8a2e0e121c8c3750a5a0e42596cac3057d2cae1c286510cae1a5c33386870d4a1a742a685a10a02161a594ca7d0d0d2b2620783bb07ea2b22593c6870aa12c9656d86848a7f14fc2a1844695bf2b7c1604b238d16198420d46238c4a188a590c6a90c9319e43244b1f8ada16aa58ec05701d92c6e296840b0b2d2c6606380ea962f0eec1fb841a962b13bc2844b138b462b7420d4b1181b20e42587c3bf0916154a586c37907d92c2e23d84a496130e7418440e986120e7c0744b0780ae03a220cc3b908312c162058390960713c42d34b0187ee0ef257fc4f10a192aa61ba8aa895fb1a2c2ef4afb8996297a29bc53b0a6e111a57cc2ad0b2d2b0e56186a08aef0d7427d45758aee15d42234af78af216c257ac37508120e42579c37507212bc616e838c95df0fd4576c40f0cba1072575c45b09c52ba61ba838c80eb199c332407380e6001403a4ae7880e165a572c211057d2b8e23a8ae188b6129228ec51d0a4e111a565c0c706e62b2a566c3b706e62b3256fc6650cce188256ec65d15b71a8c3504ad9853a2afa56bc53d04ee097a15ec5a30d421a8c30c82bc95ab13c42d24ad384260afa568c6970d29194e3458652959f0dcc1d8838514fe299a566c38501d6194434b85dc95970e14329868b0bce0412564c58b083629d653a8694958f14542c54ac58a7a15822f2c6970bc92b0e35186189583151412f4abf8ad6162a55ec3c90ac1049e01681269577102416e838e8907120c24083ac957312fc27c4ab78af22ad62a285aa95671a3c558c6670bc517c630385ee8157116c25140a7814e001c055434d85420d342f84aaf87a20eb2556c4b303d12aae23d8177153118563378614955310141c84aa78a7a0f4424f8562954b02040d04aa385960cc416d462d8cb618b2550c5f90bdd1a0603c809a85b30b2c1bf82d88b7b0f1c1d6438b807a0e2a2b3c5bd0d01157e2af83a50acd184621f84f88b6716cc001434f88ce138a1a6c6830c250bb6166834f05d90cfe1a6833f07d9181e34886068b3b184430345958b2a0f942ce4a9f859a0bb254ec47509492a6e23a84a28cff18ac337867e8c231a443084a99809a05022fcc6910bf112d62708263896a12dc1f6413f888e006c09f84470a8e098a549c16d023a2a5c09a843108662a4a54bc005000e050421c81a08c1712e40d04235817e08d22dac5b50c1517162fd85c4952b0b3401f846d05d1176e166803f08da0baa2dcc0cb0b72176a2fdc6910bf52a4e0a0800d0341172632d85c89523171c314c6830c512a3e08e803f08da04d2546c6830be12a2e04084eb897e0682273c4e7086613aa544c45f09412a1e04283ec895319e431b44a7895210c42534a8586ea0f141d649a582a205144d24a83897e13ea260c4c1034112f62be857b088d0e2e166838b08d20bb225dc4bd09760fb2540c3d301f929fe32f8a7d8d2e194253dc3fd0706040c329868b0bcd29e61fb8103083229de2f28a758d2e197a325c323066916fe2df864a94e70a1406c80fc94e315e42d644ff935226c40aa89b489fb13fc21c84fc94df151c22344d989860fb2269c4d309b2111a536c22714d7024c05c44db89aa136c2234a69850a03f2533c40f07620fc420d4a6587e6107220bc3f306690ef61de841680ff01fc1f64a63822a049a530c0370149) (ReplayFast.packedGroup 6 0x15c2118a9917051586089842308421d2c3cd885d1752214402b856110aa0d9442984e7099627245288857134a2d6e023806c8ac31e6c3a58ba910a2015c1e0856110b6217424582f1061218c456d8b5b173315ac29a8b988ac321743a587d90ac2214c27380a7172f132c5d3456197522144089836510aa0bc43cd83c10e96015c42e8423084208cc5d588570a52158457485330a720b4c42f83050ad613bc5cb45618a520a1c2b04bab97522144089879b0fb229cc42e84030e96015c2118233050e14f45c1c3c10ac2159428a848717060e122d5c5790b5529461be82d505ce29425d4c11306d2214c42e84cb09ce1d2c3ec80a7174f024c4ef4b9f89da2e7a5d2c5990b2e0fb423184b709c92e8e2b4856d1732217a5d0c51516b12e7e10a850c973b15ac2084b9b874215425ccc4ef08212e5e2088adb0c612e5620085e50c5e040c5c9c3df06692e4614b808702112e3e2a08512971b0f742084b8b851e0a342be8634971319241ab4b878ad62e1629a8410970729f40744b7f887614c2275c08109d52de61cf83048b4714d42d144bb8a2a2dfa1b0c4bb06c20cb2562c2ef074e0bd41f6885506422b125b9c3310a1520ae29a882a85cf00d41734b71842a02ea5b3c32707d929ce0638857081229ca5b2c359164216825b1c38314fa197c34245bf8b7e19ea59ec2f116792d5e29a8b538ad6168a59bcb4d0b152cce265850a954b0f4424f8aa5063d2cbe34c858a964f11a41744b2385e20d6258bc4f306b12c161db851707f60e145668a7d07422c9a53fc3f10a2e1a1453f8384960714b45744b01898e16521c8c0c3072117c62f8823895e313c42d34adf88be0ba256ccafd0c7e0f0c5b88ade959f15341ce8302959715b42d44ac589e60d52555c32306a92a961d5856295472ba457980db05d12a6613f8232952f0f742c64a7b807a0ba253cc4f1082129ce1e480c30a522bca119c1130fb22d5c1194a6588120f2434b49a5806200d41c746a380960eb234bc52915d11a46279850a8d170dd45b9440f881e2992344c3fd15950dce1b98a7a8cf3103c53c466f87e22b3a093c459024d19b62018ad88cd7103c58b466788a22a8a11ac14f1349046e08d82348cb7048454b45a5879629ca20fc40f083d08de08d82368473046c11c419b8232066a16bc2cb05ad0b6e16582da82530454094438586e60e121c0c37307011076207841c8b47104c2d145a188261692208c4130b410d66208835886ab10441aa435788220d5a092c1150249174e33385d28bd7199c2f546398cce18e2320c6790c81174633c85d08c7f1a2c344462f8d2e18fa300c6a30c01185e30b866c8bb3185c31745c18cb617022ddc66f0bb116ce34885b2885f19ac21740038b76000a09cc11702711066207841895270f1c2048af08b4f104c2d343bd88160ef2328c3d516f118d60908aa48c4b047c54c45df88fe2a0a260c12109810b9616682e485d70b34175451386f2144a060c37b018104d608e81348283047c0a0439586ea0e521c7c375071d0e4e1ba8392865b0b4419642e7859a0b9a174c2cd05d1068609081a08bbb047c55545d583922a4a20dc45d0a6210ec25143bd86ea14ac58243af8a6a2ccc42f430789220c1a13bc3af00b60ef413b83c906ea14a406c855f07260c5c54043bd90b2214413b83b9081e0ebc02d83c906ea2ce442e84030836198434586350a5203642af8393090e0b4c07e8053061509de14083ae80b7016c5ab83af00b60f4442b8373167221742018859081e0ec42ea879b018e0ef432f86970ca20e1428a82771589175602d8859081e2ce442e83af10ae0ec420183d108361b7c2ee82890cd218942ea80c316c603f22eec85907622174201840f0836197c34b865106e60e341c2405b90ae0ebc59c885d08061b7c42885dd074a0f541e6879b10b2031c02d840f077a198434585df01ce178e133825e8bbb178c119c6df0e9608cc1128b5281d318cc2ee80e895670e7c18445e390ae04342f149d396ce18d234ac69d0c87199c32146578cae1a72332c5150abd178e42888590bc61b7c02d80c7081e0ecc1b983af1672217420183bd0cbe198434b868b0ca2177c1c280e70a2a099c56245e3875e1e6c2f1838d8a7a0e322f1cb39075e1e6c36f87c50bc518de23084a48bc72174201885107662164342865f0d2e19441b983850512030c34a86690c4a175442f856b0b1603fc07e874b00a6089405e438d8a2a2d92183c37500b60f0c137866507420e7407685e10bc619e433386370d1e0c1c2aa82d30a2a0e32350c3c308062cba342c40f08350ebe55b83ae879f2cdc2c543af90b6217c29a8b3910ba0ebc3cd86df04de0f3c1e1856b082612342a986850d461a842d084ef13a6215205bc093016d19961ba83c304de12443328553073e1a3434786790cce18dc2f1830701ce0b4c061838e8ccb0f0c137805b092203b45598552879f1b7c42d885f082614d41d7879b10b22c041e1826f0cca199c347848d0aa50ebe42d885f0a6a2ce442e841308061b7c58183af079e0f2c1e9885910ae214428b849116461532581cb0310b2216c36f848d0e9608cc5ab8225094e28a2581c85b10be1b7c24683bb0a6a2ce442e84130806106c33286670d1e154c2a682670a2e215c1ba85150a2e215c06c8b0297032b0c1604b7f81862bca5bec5710ade)) (q (ReplayFast.packedGroup 6 0xc5454a45c38bb2170a5dbc02f17452ed61e4840b0a462ba25d9c31708be00d41754bb18772107a5d7c3bf09160e325d6c03508be0c5c17449cf8972119c0e984e48153074401c80a89353122c36349a38cee198a4d0c46508d216521edc3db02ba05440b489a087b70f6c0b1814b135107064e781c114410f6e1ed89a2838327d40e089d6939f273c4fc81b713b5273e0da81bb139d003e002800f01b90a0e141822905912eae5aa866893d7024c05e43db82ae27aa084c07f16ba028a080c10107b604222d6c5ad0b5e150c2ba4ba987e61a125d3c0af015a006a5d2c03b174701ec0524b9f887a110427d4b95886613ea5c8c29f020d2e261fa8684970704841464b7d87ba0d525b5cadb08212d861f2829096bf00140524abb878e2aea5aec03700760e3a5acc07b01612d0e37282d6811b103426f8598800702340014b3786ba0db2594c32306ad2c7e54685c6962f13442c64b0987762c2258acadd0d092c261da83c30f6d2c0e23c847707592afe16a83828caf195c55f40eb878618fc57e8553074203aa260c28f09820a32580c00703412bfe0ea860a958b08a40f54aa784de01540734aa58a2e1542001c09301120b5c2ec8002953300e40514a79842a2bfa539c081003529461538b8a869f12e41a749e984de2d7a4eec07d0341272616883ec90bf11ac29844e9897213a242ec4c3010a068242dc3a504bd216629a855090af118c42ac4b3088d214e2bc828e90a30f7c19b47d98ad629e23cdc4cb0fb51d2e0ad8a1c8dcb17642fb46e388ca0ba233cc3810ccb2ca42a640e981b20e3a02dc0e9021a016a2c9c0750d0909de03d80a280b709dc02d8a8b01d109de074805b01b209da19cc5e515a22cda13bc85910ba0fd4074805b079609dc42d83bb0d0a198431f86830672214424583710a13102457a838f0a2a0b4c56743398fb2216442e83f504ee216c1dd86850cbe2b4431780e900b60f2c55d885309ce132c4f483390a2a163c2c380ff09a70f7419b433981d20f2c55d885307260b4c19c80930e9509de3ec805b04ee0dc407483cb0a522bd21c6c63f0d062b3a13bc0e904ee0a2c02d8529154d03d602c84911611016e42c84d310a2215c1f883b10d0a197432f866315b629f433b805b01860e0c1c282d50a2a214c07a885b0cf2122c5b0874b0dc60c941c6885f0a6a13c420885090ad2131c2c9438d973e15b437283a90b6103d642b885907e20ec4342865f14fa016c061838501d203d41c6405b80b61d2c029885910ae0ec41f886850cd22d545b8405b89a60dc407487d900b6199413980fd0746103437183250ae60fb2372c56d07d91b8e269836e8ccb216442b83b107e21a143348b550cca014c5b8874a8ccb199433cc85910ba134c428885707620fc434286610c7e216c245851716ba1532332c7d900b603a432cc3d5051603f2325c2f1162d18ce2368a9e89a7215c3ec805b01d221641d883f10d0a197c53e82850c5e179403486330e962a0406183850a2a134c42980930cf204241ef829716020cda269c85907620fc4325885b0d0a197c53e80e900d20a143198a8101860e0c16983850a2a179432e8adb0c8a0f4c37186e5081a0d8c42a8659158a0c7c24c84d3081a0cec2c944d3881a0fb41bc84d306a22e442cd46598ada2dac5d1464f850a01a4540464b81d201a41f883b105161a1432f8a7d1502030c1c283830a2a0b4c552463381d201a442c83f107622174342865f14fa18cc42d8517070a0a140618a808c6703a4034885907e20ec4145849f0c662d64540463381d214545bb463195b619142b584ef08220e741ac45e7896613922b0c049032113de169851515d1126e23a84fa87d72d0c1c2439f97121aa21c8c35516421042076c39f01d908ce1f58350820704f42a3848481d31d2c3cd81130842108c2b0863110a6126c42d83c30206215c1ba87d90802024c1c88a730bd21794320823310aa0d9c4288057091603a2119c64b05a62c0a081c79b0936216c1e1863110a6158408984210e960fe408183a90fb2024c0638a730bce194c1c1838505aa1454428863110a6044c1b3885506461e6c3ec80c70e96024c05383f90936216c2b08421046615b42cb8593052e131c08483af866e19042f441038f36126c42d83c30c62214c3a587d90126031c081885100ae0b5424589c882071e6c08987d9018e1d2c31888530126029c24d885b0ac20ebc1fc83c308420d9c42a8b1f10be13bc1198515070a193c32c8adb0bda10441f081028467217c42a84ef13c208cc37186e50c66127424c8b7d09ee12cc2c946338466278c4ee854b04e6276224dc6310ac2044c2118421046618cc42b8af70a462ba401e849b1532157a24dc49f09360ba2319c74b0c62214c08987d9012610042b0842308421e6c0638a510c660ea433285e714e7042414b8573174919963cd83b70ca62a64332838494a31f643cd80c7076e1d2c3188853012608cc243849f10a2015c16a89c9972a03a2319c23304fe1592318c5610226108c210874b0f360da41b2885110aa015c1e082f11392216c24583090c6218cc3418adb14fa19d41d787d914a2215c2968ae906862e8c2c94a51875e031c1fe83850a2a2e8c2c98ab5098e2c5442f49c98ac2044c21184211392215c2918ae9068615cc2c949c98a7a044c3ec83fd0f3629cc1b488510e96) (q (ReplayFast.packedGroup 6 0x16c215ec10d0e721c9c56b877504da2adc3bc853516721ddc14e82bc990709b46044aef80a205023b9c7730eee0acc5774c81971a1972577c56b15de2b6c56a4c6387722f5e2878c630cf50abe2b982af0b312c9e20289a5164d1096212842b17ad31fe23d86248cff0c4c172460986fe0b6433f851a884f17f45468609084d31f6257819a98f7088442140cb817e032a5edc02117b6017258ec3c1163930162658213180931e60238b58973f09c4240c25d04be120431240c9817e032255ac9c3060229022bac47f173e13f427d8ab5086615d263bc4ef17192f6e5ed811498eb103c2fccbab017110a65638aa8847317e43038139085208e2035c18901ee01aa5a0cb4115512ace023806d000f001c0584a878af22a1a1cdc39b15651e561e58794989f0eec20f4b8d8c8a2b6c5c64551878609b42a84aab8186313a2b6caab08210e5e2b68ae686ab19c433d864500ea107420f83d7072e0d52535c32306ae2da45354af185662bc25c6c35906ae0e745c64be389ea0acc1088be298e70c0416b485f897218d2129c85f04a52fe629e828117f131c61fa841c87030ec41c04abf87662afa284c3bf0a1104f608e813c82130dd408440f5877e03d21c6c3bf0719125624a855c9377160c4dd4c6f82ee08c2636c53b0ac90b4616882cd06a131ae2b5858c98d315ac2d04af5899a16321e4c3c915e927261bb89c8835f06bc506485f90be093a633c4df0b3529d653a858c87030fc41c04c6580a603f2631c075083d3186171838e98bf14c459f4c5d8a2e153262dc05701752c3622384bd161929be2a08a6e97ef122c5fb46658cca0e1217dc2fb0759316658184a295e713bc3f443c7818e0e121cacaf3072a0f1c54a4c5788ca2a7a5a8c48b16a1315655b87d68b27164c3104b5184262d42629c0cf01812d3630d85e5169931462968aa8989f1454554469f85321a7a59dc52d1675313655b87fc98972adc4534c4988ca118c5744b35966a1632623cab71081311628a8392971f13cc10145218a422e3a552c3b515490fe628b83f886e7024c16a83729887100404b81068b73046c05f85b89883084405d4c3f889a04a2213c239084e04a22dcc5b90c19309e27985be96bb0244083432d84e6189203fc07f06591a7e10e82c28bdb2d7405243338666309c2c344d38996100c04981070bd217b4320869f09a530f61dd8b8885c30b845f74ac98ad22b222dfc50d0b7e0d625cdc39b173530ee39b83670e6530e61ff858d07ba0cca61bc6770d3530ae1698c2a8607122c1df863f06060e7458743af81260ebc59543f987f20b542458ace950f2a1c1f64c358256093a619c46505c92b3e1df8ace905b20b41014679876a19e2567c3810caa29f42548687159d2a1e2bc8a870522130e261832c9863089c1614b8184222e02617c67316652aa61e28aa895570e745554c2d842a3012615c0c317d115561178a2c89ef02544ef43038c7e1a0c2aa84f7060530a6245850e984f0b4c28a8bee984b145c2c54c2389161432608c4311821308658184a0983f10f40a043eb876a0faa60ec1cd09cd18ce01f8632983726841724c198636129a60bc5470a82136a593c3c515522c9c5f449fd862a269417441b5836a27f260ac11d0242078a592cb25161d2b160958ac4896f12dc23283ed0afa138256fc31315bd12de23284b709c1304e25c84e0982310e42704a578b06295a2cec56b18210a862ce82a098232fc45ab466f8a2a19ba607c56d0b3116f617a85bc8ac3065c2b0806c950f15e45438290981b0474127468b878e1a2a605c30101792e061598b8116ad30162798c050b7e142a604c2130a6a13c41598be2980f13cc60285bf166530162798b289807088c10d86de9803088c10e86de89a716341ec84d297ff151c17d8a8497fb0f0c136855297f7254c4cac98d0a0a26525fcc11f04c11b3e36686cf00352c4629a8b108a9f153c1cc8554979b14d4590c4ef0b4e2c845944abf87f22afa5bac11f17992cae2008b7493d30f0c4f444e589721392141c2b1050502a603e80a8824f09c442d4115822a049a333c0270ccd104e2098b2a97d30f145f443bd878e0ef258dc573055a2c6a5fbc4190cc619dc287413d825e04f22dec3750b790d861f6808306c12fd603485a497e715cc20683ec96e3015c5b84b6b96d61972292c5250b291b9e26584cd0dcd2fc63528ad10b0d2fbe1e2840515d127c616680e9879603a24f6c3b3077e1c221edc17f026908d61ed89f1046a27b40ad89ac97db15cc2cc4a058a8a0eb24f8c3db136a27c40a48a0497d70f54167c377059e14f41d644e5839a139209ec25d027a12f41474b3f855604ac12849d3967e274c2874be9880a0e3a344c3b70d11163e10f8be88b1316241ec858e97d313342854a7f877629fa176c03b08ca0bb241cc83d1072145c41f4be7916213d444d4be582420a4a57fc07d15fd2f8e1608ac30b4d2f86230803902692f7e288823897bb11840c3803302692f6e2e085f48be302fc28885f097b3144405f823897af17c40944bd5809205025e9c04908f605025e8ca8d17852f3e1dc8880979b050400984468133172404c4bcb82ea012423f81409793144411b4139808a04e25e3c34b166d2f1623f8624978700940924bc187aa15925dfc01f14c52ef625c81cd0c692eee259847f0aed2ee60128a628bb3) (ReplayFast.packedGroup 6 0x260411b85ef17c60de41bb891d122a0474124842b0b6a17fc63e819b124212ac0f68467122e11fc223442b9792249211bc5fb0c0e066c2158236930307c40f7898097c700940ac8124927f07b449f4bd38b0623ca5dfc5fb18f90a86150811a96bb0dd41d383a3063e0d143194b4385fa01ca42ac47506f20ddc22d8854966b12cc27d4b27836e06fc49b4ab99572225227cc431086613e21afc3a706be0fb255cc551119916861608ac30b412ab627c8ab915592c561f4829294370ea41304a0787da15cc25a4a0388e604e24d8c3f507761d3658a8b868ccb1f84265874c80f701ec1ae8c968aeb047c2ba4641842a301a016c02d13610e0e1db838289870f1459342db88b20b6a1a7c1d3069d0f1e1db83c685b3115416c4085810a130a2c6c365159104fe639813e80070b2c00143dd876a199216dc02d05b50ebe20083af07be0f7459a8b2a875f10040498337075e19041f0869b0b1926fe14c8b5c8c4f00bc13b44af895e01e431385fb033526c622c8b43022926b62298a6293571024630460988aa182227fc9b1135613fc0b38165135926ae4d889ab140605a450349b1977e26c40a78151137d26c65df89b102ae286a5dfc14d02aa054c4da4bab88a62efa3bbc2b30eed2e6e14c82be971b0cc45204217842e32325becb3f03412d261538b48848b2fa41228bee96f7191c353868c96bf2ba4126838e9393102c4e44b5185661dca5a4c27104a519b629a8b490cd92bb65c68aec87a30f4418f4b25818631920d4ca11144206a452249f1881227c2587c5170de527262b989c8859f0f341674a778a5229da564c015002602c2562c275167d2b0620289f085630ac45624a7787962f4a51bc3e9075917e62fc8684913f13cc44f487d88162ba243cc1c907b521d61d9848b18b91576121855c90e301ec5af8b5890df190419a486b97120e645a9486384262da2347cadb15e11a3617884ef16fa2e12254c05709162c3c346868f09522ac41cd47e1967203d23cfc4fd145d169e29a826d164a169a3a9c2b316a113066428a4e81eb03d402d8863021e21d207acad710f203d43cf826d156e21f42608273056628da260c4c1052e218c43a87530fc22b5c43c80f50f3e09b436f8c0300aa2e6c16188710c3a031c5bd44c18ea62b5c43c80f50f3e09b455b887d0a6a2f8c43780ad0981218e07a841514a2044a07acad701ea21e408688750216016c53382750cba2b6c560877510f90c2e2a0825e81eb042c07a42ef9592103a07ac05b10e20bbc07a43098126103c53b810081eb043443a87530fc203d443180d915762a04327886b00a6300c2078bab13d50bbe02d810d10ea1d4c43887e107ee03d4431828501b2300c55d886b0126322a07ac10d10ea2ec407a86df0ea619a45aa85a500a6042c620805a81eb043443a87530cc21a0c31f83b907960dd402c830906160bbc169853d10f203d428a8bd381b20e4a184c4870922194443c42ef86120bbc1d641078996041a5b4cb2d0b412c2e13686a0960f13c45c34413818e104a582c3c1160d2b2653b8b2a89b3136414a417b82f62f4a555c07b14c1233e0108c4286b3015c17880bb16d20d62464c2110c2f13d453544938c2e124a16cc02b05b108e605f823890db05dc58543db80660f6a422c845012a025c38e48458e4602443c54247848e0e523dac2fd00d91dbe30e868315fa0e6e1cd8b1c8aa3154459c88ce8aa3154440446a1818e2c122a8c55115921ed22a8c2b50aa232744644551853a1dbc64d826d08060a742f28a7d15a21a844628b9b108a09cc64c8ac704be187443685330c7e02442a88aab02012e6e136822100aa0b0c30e863f15fa27a40738aab17352b262bf8549056a043456488c89937186c32f866b1192326c08687b4993709b464c4ac7855604ac139828f04a215a45634ac9919e22544668809053a326c4228c9d0f6a0a143b7821b10da0aac59f828f0a2a2b2264ec0e3082a044a64dc8090ede2254467829d0442323456b88cc99330b0c108876e8dcb1b9408a4c97809a02c264ac6a90b412d9627a8b64990332045334b2f8a06141c4c74b17929e160c4ab429f88060a7c58b421b87ee024410d8c8a8707031c1c146958d2a16321e3c3fd078d194e32983e1165d2d1e5a380e68b670a741614089811216cc31382da879314a41e4400d805e01b400680a49927102c1f64c9187aa0a2407e42af881a137c1574c8f80ca03f2646c66b04d62c62645c5f90839322616180bb04ce31925c8c0911721321e02b80bc974b0d145d24c8586ba13f262cc46118b131ce08f825c9887112c6394c018af20a4257ac9cb14b20c0452945a78a6a169a557ca4714222a860fd8a08827b04f41284a57842a1d8210ccc0100b6086410f87428107020c05848519522026a03fc07f07d9010606a80408ebb1294251853d155d051e51a89f9028e282234eca5714b51756524854b148503ee07d83ac8273007c09c8aa114c5104622981c517710e7e27a839f0821041e14e8403012631ac34e85eb0c862144083456d8c8a2b6c2b642bd857a1d741538ad704e2097459c82c9051a0a3c2ea857b04a214c42188a510506189256ac403053e2bd2415c19d00351de614f8c428eef15ac56a47758a6a2bc215ecb3905791dce1dd882a857b0af455b87730ef1164e2c982be8e732d9c223472786c2)))) (q (q (ReplayFast.packedGroup 6 0x22216cc5ab05b229c2255c5350d1e1972251c2bd0ad60a74159821109e22da2248c0570ede16ca1afca9516bd0cce277856b07fe132c191856d0c7a1a4c199408589e213cc46b4083810a0fb2027c04f074e0fb41af808285b71b9416d4485938627e40b18a4282d312144fd89a702d227d20d7c1a7144206bc4eb41a7834e28440dd89d0890b12144e08159137912160af874a88e72c0409a444f881615bc28f8596802f002400b80dd1819069e0d381a513b511261ba8c92887710c45bf442f88c2128a101c199040510ae1b384fc884b13cc5354419887618421dcc40d18cd054626581508703198431f865f14fa0ee41c083010a990f3e1fd856b04da14d428b83cf15490d8604985eb0c862e4c595434f857e18643108adb00ea21aa19cc21105662cb45ab432d8806024c265815116550b9e42e83ec85b30ea41b042cb850a323a15cc40306710a865f78a7b155103b61e0868315fa03b41824257808e0d7411c423b88a2009c16b4239810202c211bc44d02c6298a0e7c409162506de2308181094905762308181094505461ef83e10d2a0cda097c48304c9049622f845d15d1046e1fb8418822f04343e84105880615a41f285e515a2041425d858a817f09d407e40438166027201ac035017e10940218117024a17bc30389270236258208cc45f0cfd045e05f893c82070c541734043817e010c4a48b270197068c42f40bf8206045c05f80350232010c4a480cb037625e428289748197081436f81d301962fea08fc1bf12ed045e05f80431292092411d80cb023e045c156834e822f045c4c6411f81960e8c05f8249075208ec2b180431292073c01a811906ea0e9c0818a8f1092047c2338257026a196c242411f9242265c1bf89848207032c05f8119132a02fc021894902320e9c0818256822f265c2a58968819702fc08c8b2e817f00d40218949017e045c0e7824904762f7406581bf0dbe05c450d40cb874603f41a68375124223ec4c2895f132e25a4011837f01ca032c3cc85d702e208e44a14117817e046408b80bf069a047c4c583311331047e0dd808707c602fc1f3834d06a200d408c811f01fe248c2818920823f1f2c09587da822f25dc2818978817f010c4a4804983a6217a01ac119008625241d383a9006a01240a780bf022e095c0e9848517ba240208bc049028a24f205fc049028a046405f89390a0624da05fc049029a046405f81f512d502fe05f804902a204641218237010e0f8c1f3834d06a20fa414b859b1332045c2818922822f03fc08b81f51335045e2c188070662140c4c340bf809205440a7814d022e04640218949023e02fc48e896312ee25e44ba8243095a11cc1a6895b12f625cc288844f06fe0b2c217862d0ccd02fe0e7823b17ba259a024c947006b050c63f82a1009204bc2db815d036e2c9c49a8167125a08fc495893b065a02fc2888bdf0c1a183c3168567057224cc232803485730b641bf84910a3500d61ba8035062a0baa0aec049054204bc0118119057205640ae8967047e257421585f113210ae649c81f712610a86024812f089212ac23d82b901fe0a8215cc92f02ba25d2150c2b912560a8449842b982ba25744bf82a185720a822dbc5b702ba056c47c45b791de05a449a44ab8092050c08c8bd5095616dc0fb89388b6f056c0fb88fc895724c40ad88f4809301240a1862486ef160c4c8434d86ea0c4c2ed4237846e263a12bc12106f20ddc25c8467088d012609781430232010c4a4837508f601240b2816912ce263c121823b132225d40dd80ff046e074c54787dd06fe260a11bc5031319012623d812f028604640218949009223f447c8167023e23c40dd80ff048623fc11b81d30a0223ea11bc375151e1f741bf88f68093050c0218949086200cc09a837706f60484024882a825f010c4a4812106ee0dec11b812f08f6247c0b488ed00660124539412f846e050c09188ed02d204ba11bc143122a0574097cc7f123d046649380431292046427582ab12f9046607f84ab00862524090820509d6021c15581eb10aa068c0978947023208dc2bf82a50c262a345e1893c8233051408c4237846e12ac2128043129213ac0d18205010e0aac0f58121025e251c49e8145024a0d340928257065e304212bc5f50b92084404e423780862524090820509d612ac04382ab04ae07aa097c47f046e04bc12c4257825e095a2dac5c90c1912ae22b823b07d20a3a22bc3a904bd11260db81bb125d10b6155805a885730fc09484571321109e5df85ee884b00940118914865b1134224893a84ab171c0f7ca8d187d010e4b0819907d2010c14b8292825f0de41bb8856824705bc5ea411982a224d2021c1190086048c097893f047607b44a0412f83da24a2091c119034e01e4091802503de02fc097891a808704640d380790086095448d892d004602fc0f742558086069c03c812f004602fc0f7823703e224e211bc47f065907be2128427033504be0d38079123a245411f8025124a115c09482370bdd010e08c8043123608ec48e4043824604640d38079004602fc08d81ef008608ec4b8404383e2010c4b5411f91e208ec4794119834e01e41338981046e17bc5f1842b004602fc08d8043823218342da85ff18fa066c255842d03da16dc021894706f20ddc08f847f0282111c097825508c624da215c1a700f2) (ReplayFast.packedGroup 6 0x2e641788391020a1a92122c23f053a013c1b28369080a0dd413684290b6608141d9834304c6091432b4429880a0f1430c861d15b60c0c3b68b990ed10ece027826d053a10a415583b3146a0d141224429809e09b460484258d1e1d542668a2c87670aac51a81eb0482090c55442e196f610141e2830285b331cc1018b82857f14bc16f8bee847f14bc1704203847a08fc554404f95ae080c04485b9080a1c3456b82bf009e130447442bf8b72101415f804f8a8a2a142bc804e857f0a7456b85b9057e04341b4836509fa2acc16c86110f8222ec46a805709e6272a16cc6110f010afe15f870d15ae0b6414e8ab711d10b6615f85b9080a2b5c1d982d911990ece56b85b90e1a0afc20283b305b223a21d9c40102a20afc2dc840515ae1e0416cc54505b22a1215fc70d0b722b5c15f8297053a183438a871711961dfc147828d119215f42bd819d11a62ffc05784470a5e2d021b0c40308490afe3868ad70566084c15f86190c422b6c1d983610eee232a1d9c7770efd0d8620085b9076630ac1b044258bca2b4421284288e4f13d459142fb8a8e0bea387c4f515d91c361018ad7163602222dcc63d15ae080c044821300530f2c071837501b209d412e80fd0906048c5ea817513ca27d450c80290b711c0e25e84d9088d1c061598ad28dcb035c4d5469f85561e8215cc29d0571130615984f10981195e1558a34882f268c53c42ef881e0c2417784170cbe030c1f082d315a231142c544178126103c177865f07be18bc20b461f897a1ce2269c53b0a6e12f45b3410586ea0f7c190810507d90546049815109a517a61ba8c490969030606880c085070a0c30d869e84c7098c27140b5964a02d2212c0c30201080e212861f052e17a414785690566080c27886031929187e59c85e915ae195c30f87be8caf18442f4460184e62df2212c10d084917fe1398b3e8bc714cc2f145e995ae2adc2f4829d0e0117a656b8ab7084a17a408687c08bd32b5c55b87810422031c59c88e90cae0f1c426851504e62cfc43d8091020217a42e880b8884b17fc3728a670cba1804212829704070acc146821309e2080a2ffcad7084a0a7459c88e28b270a3412e885b08ae067c2418b74884b2b5c15a85ff0dca299c32f8a7d07620ff4089827504be09742a386250cce10942c945ff95ae1b9415a8b3911c6044c13a825f0a6617fc1598b2d16a51b9655b8ad70dca1c0659c88e88dcb2adc56b88e5056a299c32f8ad107fa0a743c08227056221ec137c2ab158e09ba098c0d50262093a333c2ab0ccd1a561598ae48d1f084410387548d1301644f5467f85320a7407a40bd81fe02f2339c3e91051199e0958b3f1742093a32dc3ad09062bba1e3c3fd078d194e56d8b9c878f1a2432983c68caf09a402a8b470b65190e30786928c7b0ad4089461f818e0ece10982b307662d3415f46138cae0e122dbc5b715a9184627882b30ad6218a2c9c2b30b250ece27882b310c50dce1d983728c1b0a6414e87e08bff08443bd44258422081c3a842cb81aa0b2a158c5e515a20ac220cc5ab14e2150c541426f84622882044c089021a09bc1a788d884df0224086834f084a02240858419108e09ac604826e88330af4113827d156e236c27882b3149e288c20c84f9045e2ce462f442581120434085834f11410d5e10a842481132ce404442b188060ac44df41078a1619c4339864515a22a5c1ab4089869e042c04485ff0c1a23743dc88d9057a041c11380ed06d222dc02b80bb0b96183e56d87768c1b042c04485ff0c1a320c3dd460d821602242ff829d06720af22ffc7a911462294450856b09e22e1435485d10cee0af410a8b71166622041b480ec865b2dec34185ea811317fc15e8ab70f7a236c470870d0e1e237c1368227053a16cc30d85e5065a03b41b480891171181e1558c348bff042c62545f1891a27a41d08bfc8bd70f0c02b8b3c8baf09cc11845b7968a1a7a2c7c4f10a1512a627e8a5c853f133c07a407580ea103a085cb390215049e0498c748217042c09342718ee607dc5c34127854e2b5c5288271173e2e0c12f8b3f02561504298824f086a049a141cad10bca1de41f0829e8217043c085426f956e236a085c10b069e09bc56b88d884df0d3c55b88db0f6e2c2415e8a510a6a0a0c423848d04de08942548b11116a0d8c468456f95aa30dc2c7456d891612ee1788215184d10761fb841c869f12b41a784ba8acf2b7463844bb82161fac56b881709760acc3b98b3910310d3e256851f07ee2b5c59c8ab70ace0fdc15e821104ea09741a7825f08ae216c241866b0a66189432e865f15b62b44578821b11c221cc14e8ac68acf2adc45188a5114e0eec278874c869f237c46e82b3053a0d3a10bc299042d147e08584ac8a3714d42b584f116d630f225dcab7103512b620a84a382261246528848985062e7a162cb9105630f8456a42a9868a07aa09ec21d173503b609e888d156e231407688bf16722b5c4618b51118104f6154827102790aa615e8801058a0aa40538867012208244eb413d96721c0c3808ad704be15045a4812794a20a340ce8a6108ae049c12e828f0906189425e813d08c60ac216cc57907560e9c39340ed9672230c210810f111a200425188c5018b15e416c4089853a30c430f85d10c3a2bf4113805709222c7407380bd01da122406f80e1018a)) (q (ReplayFast.packedGroup 6 0x76414e405f86e20cc4520811306220e2c071805f01f90316062825f014e15fc20385730b2e276c3f0859908c6139450881ab13f2090c12683db146a279c4e180e5108a0444117437d938627e4242814908b621b450440c5818a043c11840cd862a2902062c1a3019a07340ef81db13b627e41be8b6101890df6508814312fa0dac14f8a411866101415cc2910ae612da14fc079022a17bc2fd819b09620df2066c0cd084203161b380c5053d033652282b906d6033414e42b983b22a544ed8a4105720cc43fa429d942208a40f4829d06fb0d7452340cd8392072c4fc89db021a050c20885f50c5a0dac1f089c307d629040a184110be616ec01280cd06ba290c08cc501148d03360c58adf023228d401e837d13ce039406643eb866208ec39a80570f150f860c683c3948614041e0c257148d0ece54a8a40857305fc0c082b880bf050c0c4817d031605cc4e189f914862824022801f046e17d42e0805f07430bf41b8433986ba2a0a181c1f514110b0657987f285732ad452142b5880e303a158c21504261cc214fc4fd148e0a662788298853b077c5228501148631bc550429989e6204a14acbcb1411098e3ef88030e76029c04a89da842f085c455425f89ce08ac522424b87fe31aa124c4f10e81091e2788792845708ac3f084cf100d08ae266879a8423084414f88c6843f207c2658802843707c452342178996223a108c4cd099621a2106c249048d081e10f813681cf015c1e0868315fa039a100c1a3045d05d626684cf112504f60018091012e1d62084c05700aa20ca080c2c71469039e5bc8b04816b024c41a40858b8a31f2027c5150a2e1e54044402986fe0222001c2010052000c1598085009e02d413582630cd2188c32e8adb0ee6168c2b4813d16721d1c07a82ab17ca1ae408440859672098c33486230d2a084402780850cfd02d605a804f04c6198431f83bb10b2145433486230cba2b6c159813d041a08441388b3901ea2b143a340b585660c0a001c02900060a6407340038052080400180b504ea097442d84570e9e1adc35a84830212189205acb39020202d2084c27518a60aac42d829d04b904060278211010b0aac04240b5809e19fc19c80f48053080412f802904c619a45aa865f15a2179414c81a3056a042411782850f8a2ce4347885b016a1e0c56a84250ad2217c14a40b5812202d40804109956e013c10b821b0e9100a655b8028817f029c20481088053097c100822b050a000c10382990346013c3be80910052236c59c825d10b6239c165851704ee276c4eb89e302ea092c05f402986fa00a2115c04f0006212c135820703460ad411582751439097e12f8201156e0ae4131865f009e0fdc1dd8755167209d415884808573098c3348b550c46197c568804f07ee0eec59c8c5304ea216c22b825d18e6120c026862505960ac434786e901ea19fc00d8081052a15a46448c2501b221ca158c27514fa17fc30386670a2a030c06c82b911c1097e1008003156e314c13a88770e221c4c42d825f04ba0aac2a38625053b013414682cb105504f6159813c850715ac56a4201800618f209bc48b0765000e59c82130006039c14b8085009d039e027853501c32bc45618700810b0acc146828f033215a42d186a90d56180c3118201058204dc133825c8007000c1e18ab7010a0ac408680030e55037e02980be80072adc001810d0c1a0a7404283fd009e1f0c063826d01be14542ff884f154e01542f085d11881037e56683a107d5000e086808501be1c6c3e182270005037e1fe804f056205442a883690f660ac4027851707fa0f8430d86871862178c43a4003809e09b406383fd076a2d2c16183a101be038430d861d07d6179453e8afd15b21464080828301ce0c0400143e18bca2b442c583e10ad22e4434f828e87872adc3c14085810a2b5c04443b389de1434338864515b61a321c8c21315e213c44164085963602121c1c21314ad00ae01586088273052409c4303905e013a170c579052908de00f823684770cc411d42d98af6144a158cb0b009d0a0e1fe83828217042c3f5426f87961b92131c66b009d091620283c503d6079403e85ec847b109c5dc4125880a0f141ba82d9024a04be2bd8520824b1c0c2a3812e810b04340424105824a3082042c105156e091411e808509821f0a042c04f1906013c1368549056a2ae4113804f056a10141e2808506ce29b445e83030b9d091611e829d0806013c0a886110aa108f611e804f06ca0da412287c30ea61ec2122c227056a09b4042c4fd010a28f42eb8a2e847b08f411f836515920da4202837505b20914133825f0a8e15043814245844e0a742018405078a013c15a82c30c36187456882b1060609bc3ce423d844e0a7402782b508060f141b28369080a09b42d986190c36187456882b1060609bc430863110c904160278ab7020a1ca46418782820b2adc1228367053a0f1420281050bd208f4308872a847b0a7420283c5009e09b41e182630ad619b42db851515522a8c092823d148a290c265848b0ecd08f6155823d0cca28ea122c04f156e04141e284050bd209141368c8304c70a740278549056a2ae42658283148a0aac3aa42458e461c94199872a820b013c1b48365020a1ca43b887830ed609b41704105809e0da41e28365053a101412287250e561c8427785350ad6) (q (ReplayFast.packedGroup 6 0x17d431688cf068a2902010ca45004a003c0108a0901de276c094813502f6003c012814308c205bc50881b300f20004197801d010a050209ac1290286003c0128021141203bc09a81e9045904d601880248253003c0128021141203bc4ed8475148a04a44fc8461030206dc0b78a11026a05ee02a89c2826b0004197801d026a171c0a0416f839212fc239414180f206cc04d413585fa18a411d8313148104a6000800f004a008450480ef13b611d4522832f038a10442fa85c900f60ce450840ef80ea02ae508809583f228fa03ac4bf00e900960078095004a2ef45574025801e025401281db00ef05b41164025812a003c00089f9004a2ef450881ab0696276a012c0250539017e03d8b1f1771009602f80ab012a27e45218001065e2bfc30589db00ee009412a809a81570254523800f039a098a04ec97d0c6a110421f8439086604841a4861e80a30504028875c812b291c522805f096101ee012868080eb072c4ee405f948e0084504802783fe28fa010c5dd001f008451080010696003c0d181a700ea017a007c021004e003c01980010696276c1a18a41065e01d452380551486112c03d8a1100f20f8417e835d16b604341b7407b801e0f0403ac021004e119c0078033144207c450881d30269009e01080010696276c1a18a41038204a403a8a47004200041a581c113b60d0c5208027001e0cbc04d807904ae284203ac0cd1441015618d8186806f11fc19c4021948a28840108a09006e120a010ca210042003a01bc17b001d00862818a4704ae007a007ca21001e00dc02a802080d707d402f4055834600041a581a700aa017e2758a4680ab00041a3850514860c0c25c8aeb08f605c407780aa804300dc00789c300422882021c36309f50086000832f06860d2c52089db004202cc04e85c70c52233c5218043141207d452380310851010e1a18a41023a0cbc23d817115c202ac17e836305ae2b2422a83b31492284425c851c806f003c5108a45008600dc50840438766120a01bc503148e120c018c4750671007e0f68a10801f270c5108001065e27e400f815b001e0d2c4ed81c1016602745e885c6801f270c51089f902b6007c000832f148a06e44d685f50b92003c02189da801f288452289c30a06291c0078a2109d601ec2408a10801f00041978a21148a27e40dc801f02b626b42818a470bea18b41a28a41119e290c23a833903c9000601b800100aa109c4fc803700aa03144ed816f001e066c397400f80aa00dc4fc816f09ce000402f841506e20c5452080c513b601d40d580951422139423183bd149203b41bf89e7006203c4128800f00d501d60b7805f00aa00dc10284c70fb60a7c276850b00ea19ea0b7c05f082a015401b81cd14222cdc045c08b148d04d609a816f060504a62e38a8d02510156510800100be10540fb831b00a907be07b811283bf00e413b400180020ae401b419b835607ba062c1df014d000651080010336290c01b8467018a00dc02f841503a6086a0cdc0371442273c21440c58bce023e2828a468003270c510805f082a023c0fb82fd000229041898054811f00dc22b805e80ab0ff4521403780be105401b842b00a900de01b805580be105459b8a47148614045224037818a270c047803713b6291402f897d030217740cd8a0906260c3c18c8a4106621cd43e5805502a61e2c51a80fb0ab23162062c05f0336023c01b89db148a0bf4212825f1481023e06289c3144200dc4ed8a4500be105404781eb0bb229041e18370811f03144e1803713b6291451081bf00be10543ed808f06e1031601b89db148a28840df80b30e6a1cbc19880c514820c4c241c507148508e60268238806f00dc522805f082a029c0e58a11166e291c0fd8a0907d717742584037976e00dc01c8ba2806f291451089f900be105405381e500fa029401b89e707d6270c0dc815b175617cc2dd81f51412120c258c5011485120e00f8c7f02f228d407280c9146512060f68a0888b3268c5d444579442105459b8a4703e22bfc508442b86360dc212dc25b0759109602f841506261094521421b94222cdc10d4429876628421e1c2fd011e11440df83e100f20f0c508442788ce076c1ed44258a020faa204c1c909d50ff628283eb966e291a1f0c02710a20b5a1e1c31b07850ece0f68a0908f605c43124099804e06fc198823b15220272000c9db144202cc01389f90382056c08a8bdb0bea000404c42b980be105459b829f977a0a7652382638116284212fc9f913860cc40e2825f005904a64fc8459004e04a20fbc19b00bd061e23a81870c6d07be5de8a10833710541b8411184362842066c1f7147d017e066805f0e75033602f8111019a2adc215405f80be0854510411186d60d74066ca4714e20922062c087148a07ac19883b2811f0cc4066408b83fa28fa02fc0c510061cec13181a306e2017c3e881110636290c14e81cd03be076c50889db13f2022c047814b14122f2c52384b1033607bc2fe429d8fa2123440e8a450a4a087a088c7d1138604440ed89f904bf12140a485dd141104463e88803148a087c2b982930392072c24289db06262e3202fc0c506e2098c114805f00d2044a02fc0c504c6050c0d1836d12fa017c0e681df03b628444ed89f9053e29045b082b880bf031413182291006068c1b68a45043e165402f89db0396) (ReplayFast.packedGroup 6 0xd62045cad7054e0ab455b83651592022c14b81010fe622cc45887af003e0442080c08b06d204542b581010fde1d8444d84ef0ade10b2080cac906d20404088c111005504062b5829700ea0fec612869315b62e1c16080c70556040402d41158f5a1d8c457889d065a221a045c36506d20a5c04580030ffa1e4c4128741102617ac136863b0c4630c2088c23f0249022e1b480030146208c41387fb0f221cfc196881080db0fec045404b878a2694036804b1509041e3ab80030e6504164d2837500e604142b041018e3e1ebc3d182070f4d03ee5d78674809f152402740ef89e2227a066c197031e0c4c23d8a88818b000c11182270e5902ae321809681470a5c308409d8c5e2b4461c40978996092a04ac6750a1d023e136848b00ae0e6a045c3ff01d901d61da851707f6184a02ac7430e3e0146183875680570224085402987f63092013c0030e821cfc38e83cf0579007e28b83c6803b209427a880e800300ac521801f003a270c0148bbd1422009c000800300d6276c048809300b6076c4fc8a3f046e17d431688cf14820d0c59b81fd148d00ae00f85dd141200745de8a1103f601445234029803e00745de8a1100522eec04540299412007c00e8bbd1422009c00080030ebe0fdc01481fb148d00a610284c709da0d7459b822f0eb6137c0838762803f009c4e1801d1442007c01480b30432276c0ea8bc7022100a600f8a21005228245e28a4700561414521402b803e00a463f8a088053009c00f89c31442053c00080030e85007e00e801f1776015200fca21003a282401481930092007a014ca09003a00ac51040278052009c00e8bbd1422022c5dd801c80e3074c54740299442009c0148a4300e22f14047407184f20b22014c02712fa0074038845b0051009e5048027003a2ef4055406b86960312015c02b00a312cc1ae849a806f00dc36840439152000c40e403780061bd2018c043129d0076018801d006e014402aca21019a291a018ca4512fa007403580551442141c5218171006101560358a45003a05b402a816d12fa14040188a4280d728440008003148a00744fc81ad00a228840f2850700b6290c035807182f20b22035c0010006016c36f815902b628d44e1827b18310146522801d00a205dc5218501148e0d742ba4051803a014402acbc5148d014652283eb003900c6230802988f6014200ec01d004f28840148a08803b291400e8a4300aa025c508401d804e00741148a09148a050c0c0818d13f2270c2298095142200c44ed81c509d6280c5234031813a029a013c0010006291400e8075144201ac03a8a090062009c03881d10c4d009e018802700ea00740f781908063009c03a8a21141200740c9803100e101d60138a43148a01d42808a470146300464240a3839208ba03ac07513b6009c5218001000629144fc81c500b607a404bc0ef023101d60138a45148614045238075166d01ae4ed81bf012d00c60e8806a804f000400180271442291401889db037e007404bc05b025607aa018c027141200c40228071803e2882018ca4514122884000800313f206e4038805a804f28240008003148a00740c089f9012e276c0e2805b03d200c40138a46812f015450881cb045d015604a8a08808b01f40e88a98803b01145228a21003a120a014c1f3147d00760228a091442291400e89c301f6140c02a8a46803b00045108029148a03ec0fa8a47022a0bf41898a41012e276c059801d0b8608ea04bc0970052028c36f40fb948a288404b800100521b7c038c1e503ea00c4523402b83ea291a014c145029e05344fc89c3146a090c1208a4913ce28cc28880290a9201c417e831700562902014c9e71492129c18b831d14820e4c014407192fa05140a7814d13f2270c51a82890066156c2ac86a300e1028e0e8801e812f068c0df81b913b62f844fc40778346028a022c077026a276c5048a45000203ec0a386df151e024404b8745099a05044188746803b011400e40fb941201dc09a89db148a27e40e286df03d203ec4e18a3f03fe0f0207dc9f908a6282451f81ff148e04e4238833880ef282403b812901f604044e1816f028f07240554129941204044e1817b028d04060a98a3501f70b1c1184077941203ec4e18231025201dc5218155020101de2308077030d04a6094823081f725f40a4815702a627e45218a3502ba11e423b82c701f6044a0c3c879155d05ee16381ee82df0f6c5ee846b0abd05061f28232826b04d40e5822c826b02ac5044129858e051a08ac461153901ee2ae856480ef118454d405d87520fa42d4401d803a0172021c035121100964bd897306fe2472010c2fd06d5003e17e82e88003000400780250042010c0ed84670966138c03b8a0912fa103409480aa808700940078021000227e403d81430086270c5e58a090296290c18d8ae2808712cc029848506fa11d4021407b93f20084012800f00020cbc4be834306960d1c52089db025228440d5807b163e0452094c4b3039a0b9c2b9857909f2138a010c1291412003c0128021081202aa094c00f004a00840b68bc4804300845218025001e27e4094848502960a52094c001001e00945228021148601d44ed81c5065e10442fa85c900f62844077c339190a11f42d5407580ea27e4042c1d903bd01d603a8a11035a02144e1804706ba2d62042c32f046e))))) (q (q (q (ReplayFast.packedGroup 6 0x89c35741a583d205da0d0c2b30e1e0f641eb8b65073a0e7a0cdc26d170106460d481a5037a284a0c7c88f0006200a0bcc0030ffd05be37080030d8105264e38149141505b60e38a2c82bf0e64329413f8ae6054209ec21509e22cca097c49718d9049e4cf898b06fe249a08dc9fb1472057c4e3410f89e229e45a78b9c81bf135426d85370929034e1208394817f0d0c15440bd8a7e16aa05bc8090996209a048c25d0122004c60f4091829e067c0ce812f012203d40a380db01a614bc09f4091826604f202dca370b6100a655b851f0052000c37f80b68053037c256802907a6147c1fb8003017a02442b989c9077a112419080bf0e1e016c376888b0b7a0cac53740bf88160fdc20780930cbe18bc19a833705a6131c1c7859901860a5c184409181be00a42cf851f0006024437d841d023619742de8adb0a661f6202dc5730892167c0018abb152605e41938329055e093427e84f100b606844ff8a15035602fc4f040df9672167c08740298052037c2cf80bd024e00a40b680030a3e12b41e580910df61bb40d38297170505b61ba859f064a2fcc04881318242053a014c0bd1672147c001859f095a024437d8bf90051049e59c811b87ee167c28f800301221c3c37840df951612b205ec51f00061ac42cf80b79672024628f80bd00062b5c0d68091095a036405b88890c9e2aec420811b157102de00180bd0a3e2b5c0d688b3116230f4330863f0d06024425680d9079619a45aa80df1572066c05b81311081037e24585088123147c00180bd11662b5c45884ad114e29fc06182750616024205ec51f095a0fdc00180df0179046e107812681bf043c0d68ad7023630f432e8adb0cd22d5425683cb01b209c406f80ba823712b428f83f700061c3c44d811b0366221208dc51f00060fdc387889b0df212b408d866916aa030405780ad003609bc448819b016e20f4098c0530b49043e56b851f095a0fdc001810f026202f638780bd113904c62b581310a6a30f432e8adb02dd04c628f84ad07ee000c37c870f1136314c0a7808b02d9043e56b81ad0a3e12b41fb8003021e1a1432e86450052064405ecc5300061bf40bb8275017a053a014c3f70a3e000c08786850cba2b6c2b58029026214d40b7cb8702de0d3a098c51f000612b4451818f02ee09d40a78c53017b02bc0988104805315ac1fb8003021e1a143348b550cbe2b4432e8adb0df21bcc37585170a6a29fc0148271070202f20d9c0d90c9e0f2c1ba82fb04ea189412e41ad8006147c56b87650a3e000c3b0851b0ec5069e1fb82ee8337083c34441919166221c393889c831f22c444d8be71901061e08e81468303129c1e98c5882f710dc08e84450a62051a0bcc375039d05de0538b8a82e3175451a416f987a198431f865f15a20eec1fb85170b0e14042a6416d815e04120adc215171d0566159839082ab007c521415393fa040a098c0a70261005e053801682a3029c59d414f814e0a320a5c0a704b1051e0538250828b007c1cb413d8556164a09cc3a909a504d62be84d8825306cc25740918122094a07ac0a7049d0386048824e819b007c51040a7855a0242045c3d30115028e36980030ded024600f809101460a9c06640a381222adc00f80a3054e22b4001882081470a9c04880a7003e028c3f640a7803e024415380030556016c141869315b62b5c58388a881232adc15380a7012202ae4598003104d024615380a7052e2b5c08a853501c20a9c0538ad7022a0eec3f882ab07ee03d41058763012217e2053cad70252028c15380a7015604a2053c7ef0556016c053876082532adc14b812900060aac3f184cd043a04d456b8824826b000c1fa8bf70ffa000c09a879307762e2432f866915a2188c2c482c30a2e09ac40d8bf50fad04d61dd826d026904a655b82a7025104d658c8b88815715ac1fa8297055602aa094c7f30556016c0538764815702ac02d410f87622f3a082c12114e503364558003103d029e20180a68157133453a8c3c814f107432f85e515a20b1204bc1890ac9022e13a80d500ce03f203ac2311449007e55b801e80ab08544de404f8caa0f7c4374027829626ba00fcad7054e013c0138003003e1d82027c2ad054e0a5c0138003003e022c3b287590ec614d403a82bd078a101410682030666025c265875b0d321a6c1b3863f0cee041c1df848b0a9a143c28a804f040a2fbc02a8105019901d6001876300ea031c086871e804f0a9c013808b100a20943f7829701560ab44114027803e022c01383c5080a04341068203021e1cd4398871d04da27dc15682ab026a029c39789d909a206ac51d8129141d009e153810d052e007c09a857f004e1cc209ac01f055a1cfa094cc4909d1007e153810d0252007c0458297055a0aac45788910fde04f402d401f8252022c14b801f0f4a1e1c20082ad02a21eb200fc1390252022c14b82ab00b6007c44a813d0fe5007e04582ab014e04a402d81390afe007c2688134827b13441d7401f8ad6022c02d82970fce007c09e802b06c2173410a80b8827304a404582ad05561fc4449805b014e024c273817513bd04a609c857f044e000c09441398006022c15682ab100e08ac05387e1026b139c27b412981160aac11584e70aa9022e086808a81f703ec6144119956e209208ac823000622ba088c81100062272080c21509e6) (ReplayFast.packedGroup 6 0x1244012824d014e07841f48099106a08bc022c045052502660e482fd03c2029c0128241049a04ac08f80ed0092071c00182bb12e62aac11682270131072617e81e1014e0094120824d0256047c0768049038e12440e481d5808a2c520e4c2fd0392000c15d897312120cc463d80988393224c41f816702ca07244c1831b11ed0726198890d063623aa0e3c49112c625344b2896d0b0619cc4a48045120e0cc444988430006088404c40ed87d20094053824d07c603b42cd4049823e087c4a4804912a600941208969014e25dc15d824d132e0ea4130812b09220dd40e3883902ce07544c641c7804a09041d48261025609341d18c7f0ac5047e05383e901cb072414940c9921e06f448240a98152047c4a740a98376071c4a94025814e0fa407680e5004a090c05381e105fa12440958203043e25240e480a9129a24644a8894b12a6241407f8023066208ec3e587e70c5609a42dd80c8843f029c3394203892208c44a740e5814e0fa414980e5006a02a41018049121d080e18d85071219039601a8205004a090c1f483e707c62a0410f80a9120e00c4481820302ca0aec072849102561e5a012c025043e02a60f080a88447244401a8956824f1244118402584460092076c049052500c60538030804b029c0f083e906ea0f8c2cd8491024e000c1148233004a2294449822b07d20f8c053859b0006024c3b1402586ea08bc2c1802501d908ce487897701fe2482093c1e1014e0fa41f1859b06ea049c0768819133208be11683311312160c4b9422d9212160c488422b92060dfc4854229924a244407f897a83c30f9c1f181e106a2088e024821f814e2c520f0c04503c22c5210ec825005223920e0c0a70381086e20083ff103d086600f840717d905b6510816d13ad06ae0b1893c80971014025405f8356017a0efc27303bd07c600f81f0842f0acc5b241f783ee2212108c23f024908364a189450b0625020ffc3e907ce07fc1bb8974841700a43e342078fde00a4454420391d60fb20ffc98d07d907f61d2826483f71d7c014873081a3034400d41f980061e4a0fbc0030ff107d61528003054507ce4be8913037625620d7c003005222aa0bbc0a7035d037e06f8176817f02fc0bb4091812205da0f8c24502ed0236046817683df2ab40bb41c3838605da0d1c1a3151d07b626b817683d713540bb41e183c205da050c0a102ed07260e481768397072c0bb419f833e05da04fc09f02ed04ae095817683d3068c27341e783d605da0f2c4dd02ed04b60968176826704cc0bb41e383c605da0cec19d02ed077e333817683bb0ee40bb41db89be05da094c2af02ed002e20283c5003e2bdc2918bb5089e07640948595007a15c41a186e300161a2a0ecc01f134214ac5f741d796420e745b241d588f610ba06fc12b04e603d2005c00b01bd074e0058ba6817b002c05e41d1801616b2092c00b024904e60058138839b002c29b41c580162c320e1c00b182d06de005851c82d7002c25e41618016111a00dc00b0035046e08d816b02c2058c4e0416b82d627da0d9c211043e1224001821683630bf42524129803e2b9a082c6bb17f21b52051cc1502ed021e0f28176802b10c45ca4013820a002e00589c9010e002c0098ac102ee0dc413a8bf50121004e21a808708821384248800b059a0054251801f17d229840db81b300261bf43778b970d89004e009800304da302442986dc810f2b241b28491001627c4089401389220732005c0130006110c0d88435167214c421e81290dae002c25089a914b5002e00583671591004e0098b3909221bf2009c491002606c458786f88027028c0098443036210d459c853108821bbc2708086814716340054013865e002c56480a306ce004a051c435167211042708443036214c4043c4890dce297a009c1b10df21bcc1fc86ea80172ce4248800b0dfa06c437c86f30a2e021c3778443086a14c422084e115f5002e05181d10776000c043800b09da004c36482130033116459940138006070a005c00316721b6c0d88b39014607140e88435010e11042708003088614c40058019002a004c36783bb0d0a197456d851714be132c3bb8a710e0d074604380a303622ce438487170e0a0ec45d482130cba198c56d86770eee2ccc38c81cf89da29c20d3c0a71489021e0518491010e00a436240878922021c26380a3038a000c0e68ac9034e2fdc1b186c6839b06c436b80030df1071659c83f107ea1c2a043c0870252028c2488b390362000c1a786fd0a2e1be2094cb390362002c00c801500261b6c36b85170d9d021e0d884911672028c22184350a62021c5188029034d021e0d884911672110c21a853114be05dc0d182cd14aa114419780a3038a285c043823103ba075c0a189e3140201e411e4087942e08140d182cd14aa297c0d8843d036608c40a1808703b205740bf89e314b6273409488ce810f0b3452a81b1087a10d40d28a01010e00b416d82fd14ce12843348a5b16aa302a0e2c1b109222ce422184350a6205dc0d182cd14aa0cbc0518ac9087a07240e58a0105a20d8c1f782310942050c52d802d05b627b41808a67139a197c0c48a7d070a030c07040a38922028a0e1cb390db506de35f80030d7906ce35780030d6506c62488beb059e044a0d6c1c313e906a605381e702ed06460c881a9141a06c451641a78d8a)) (q (ReplayFast.packedGroup 6 0x1e3c39e80c9156e209400684f1016a084c261804b018614cc57886a70d52039c2e8867716e6321a006c4910086040400180c9016a108c05c8073001a00740848213156e209427880ed02060b544c58a2514a60bec0bf81dc80d301a405a40b9821a010e2488043003a042408080030172103c5338c71019203b4411832506ea2fca05cc4910202000c32e8adb167204543bb8118803f0acc08c401d8202000c00f8353039e007200fc01f0202000c05c804306a60db420681a106aa048c41240b98922010c1a98101022a02e410e82b30ace31a2091c1f3098e078200fc01f16462ca405a83690191007e32486a90c8a19c40808003003e0da405a8ab705e2209410b81f30eee15a426381e31045007e08080030e7a03240808003180a208c32286710c9a18140f984c7003e209415981d702b615a40cc81ac820312443b08491040e12443f7812302120d5c0648369016a040408687aa82470d942488ab7116213c43f7810d0f560e0c064809306ce02d46438b550cfa2ccc59c88ae822f0da405a41098922203c001889a8087124402140c989220322083c573037502e620c82e0816b02e400180b51899031653e81de816b124405c8003016a04343c48107018a1fec56b819b03ed02d624880b9016a2b5c0fb40c5821a124405c80030f122be464181f6817312440838ad7092207dc55b80b902da1f9459c80c5021a1e8a062c4911102221c2098888817312440b680b9042221fa05cc491018a221c55b88890fca024c10a84f1166619ec2e980b8818b05b429681d9078a21f40898343054102d605a83bb0956107a05ac4910246220a059c491040101e611c825c80eb09a402acb39092201d40018ab70fae0acc02a80b30faa1dcc0f74075892201e402ac0b500a9013e063804e80ab124408b80e300e601d40018743021208c402a40b586ce0da424880c500ea000c41b84ef016a1d0c2cf8231042a13f443889d4822f124403a8003021a1e5a062c49100ea000c6234075892201d43e587c7082a2adc1b287d706d21f3439680c50f9213bc08b83590f0901d662a849103ce07fc1b387c90e5a0cbc3e3816f044e080c3e9800b0f9e071c16a8074840712443e487530f8d07fe39687cd03ce101c2b981fb8376131c61641f384261a420f3cab703cd07be56b87d283cf07bc24881e70f961f1c062872d0fae1f34086878518ee172c62d83690f9107be0f383650f95079e24887c7018a1f5c3ea84cb0b1e12443ea87c70323183c338403393760642017c02f006607220b6c49102d906d60db855e830712443f38029031d05f606780fc817b29c405e82e0826b079c0be8183026905f60be81b483cf05340be8a2c830b157c2b2853b036d029e0d381850a0206ba046c0a70119078e05388308147029c05140bf814e02fa0b8c0a702e107860538c0e83bb029c0f741d5814e2a1a0e4c0a703cd071e0538c1a837f029c0f141bd814e2cc20ddc0a70b3106e60538a1e835f029c52341a5814e0692043c0a7010d06b605382908347029c1474191814e26ca0c2c0a71485060e0dc81a682fb06f40d6416d910600a43f24167814e078c1a580868003029c0004165862e2ecc5d683c9094d055e05389c2829b029c5104135814e27e2012cc53004900c6018873a8247000c3fb411f814e0642089c0a70b29035e05380d681ff0134079825c817b12fc05e409984fe0262072c2d902c1035e072816c81a3035c06840ed902e000c45140e581ca06fc0dd81a681cb277c0de80a713b502d605a8742819322440018804816720ec00187d081370f54145812e809f024c2008373157e0b54027408d811a076c0a0405196722adc3b2873100a20af40fd876301362b5c3b0409b821a104c01a405183f6043401a83c5080a0dd456b814f024a1d8404081350a5e18045f7874305be014204cc53d079a159204bc275028d00c639f80310e8101e6105883a80e327ec4f78157134d01260c68096803f007c15a40458db2000c37d403589221c7c001871c80632b5c0018b510e790096030801a804702cc011817d024d008e01280b301ca029c01181a3030606145ae80c90131008e05383e9008a04ac059824301ca01241ba80250c660cbc01882230b0600d448c8953120a252c011807101fe252403c809b0b6a2f6201ac0b30486039411180490062160c01283750c6600d41a1890e81cb0904059c02507d204ac05380b300e20a4a059c025014e01242bf83750c6611b41d483a3069a0c541b480ed049a158c07280b3000103b62488a81022503961bc83750a62267a064c02506ea0bb40f940b38b062662024c0a7009102a610982150ec5012601283130092090c1ba802508da0de41d483a30152159429840a986ea0094319834307d220c2024c025069a009402483750c660fa40ee8315004a12441ba863306d202a41208113192204544c9848d035e1f52054c02506ea18cc1a1817d132626642838958813302a40648030809325bc1ba80250c660fa40ee84910092075418a83690002240448982bb01661d8a024c3e901ca2562012c3e903c2029c012824d0922047c07680490132254458b81230662011448241239126000c403409985fa0784053802504820934095811f01da01240e384c707c6072404c816702ca05340ff820d08f6048c5e988fe8133072407680490256) (q (ReplayFast.packedGroup 6 0x3d42658ab7019202742788c2e807f002c01082d302fe0bc4022864b0c8e192434186a9007e015c08680ec807f0c141cc8ab70fb20322010c00b044e01ec010807d019a00fc0ab80570122003c004835d035e074408681ee812310c4219846508be15dc053403f884610845d68153031211a40b8803e80fb0154247805902ae2eb40aa407b86ca2adc27e815b035d018e06480f5066605fa01fc55f001900ce1c5855e8047008c319803302560242019c0230c6606f406240238256049c082811d007e314c011807b0272006c095846d01b6002c02a8225068a01f40cf80630066061c0e6800d03022dba031c055044a0474078806302ca2db209cc09f033a0cfc0d4410582720414005807b025600cc0a8c117094500ce02a8225007e11b40b08059091e26d41a18149136e05442948033008904e60958126820b04ac5a1813e80f70414092846d023a05ac2b9857d02560d0c08180b5022e04fc000818500f60154022800d091a1a7203dc3e5023a04e403d4185823a090c0c2843a820b0414095846d007e058408e816b03e211dc0a483c90a52090455e41f182560154247812b00aa271c02c800a820b04ac236803f02c204740b58023168601bc1e585470d4501f61a181a880ef01f403b40298052041205bc029016d07be0148246835b00a40d6417f805205fa0f4c0291015079e014881483c700a436641e18052206a085c029021503b601480ec819300a406441df805220820eeca3b1472140451e4119824e072206dc19707960582033c0db02320532031c06700c6006a0ecc343001d075e0c68126820300a4080405f8052017a07ac02901e906ee03e80a4812b089c0dd848d0129070e0e183ac838f2ac431c839a837718fc57e85f08337121c05584171761064e1e580d114d1061e07383ac83070ec40c3417987e6086a0bacb3902e905be59c81e880df0bf4037416d85fa0dba0b1c2fd05c9058617e82ea82930bf425340b5862602d209fc3150169049616e80b482470c3405a4119893202d208ac49d0169044618780b482130c6c05a4103862202d2031c0630169019e03380b481cf0be405a40db85ee02d2001c16d00061e32069c19b00062022063c1f9020501e60dd80030d9501c614d80d2804f01c40a48163004d00ae533834e805301e40018029005606ec0868ad7029e068c59c857b02da00340de8239033e011412e826503fa099c13985470d4201540b0816f060e0afc05a402b805200ac06381290a5a2fbc62880db027e0d9c37140c7805600a41e2840506ca17a409281c7026607c2015cad700520d94014810d16722adc0058031001a000c245802a80532ce4005800300f200a408a8ad7156e007c006804509e22e1c3548677042a2ccc611818301130d8c05a40798112128c1a9827500f2053a055c49f0169026657c80448113002c1ab800b01120da405a856d09760034243848f01320152044c08916720112044c08915ae0032044c00301122adc0cd8413021a013a044c54901120d4c09282bf06d502a62a183ac81270d0c62b408b82f2064a022cad7156e02ac02280030152002c0458123001a031c08883650232024c01884f1184619ec08685d3190e0422063c0030c2e15b408b8118811700a4022c00b018e043402280b5103e2ec43318677011614f40638281156e02ac5e0848714f1022e0738ab701560034022875301690116063810d103e2adc05580e7008a314c04581a103a60442063c79101ce2adc0558ad7018d065e1e980b481cb06dc0e680e482d3065c0b48054839f122c006406587a202d2012c0650049061e1f88b6281a702cc069415b8532000c077414d863e02d208ac15b00062032069c00b04120532062c24301a501d6144818680a3072460981be806b0bd405a400b80160142018c3670169002e59c8031156e043401a800b057a000c3a0873f0ad6167c00181cf0492031415980750b4103161db83fb0eee03143524031956e2ce4018400b956e002c08a81d680172adc00581150169002e086803500061d0415982490d5a169c006800b0e7e1ddc354864900060d94591873683af02d400187410d5a075c00587530019075e0018735078a10143a0873f0bd20ccc39b835f03e2071e0d18125029e15f409380ad0a5e180208ac0030e821ab417e83690e6a0454005873f066630ea08ac003021a00d43a080c799060032036c2870019013e3c58003022900ae015800d038e013c03685170a6a031a027c0e70232013c08441c78192040c02781c6818f19e41ee82d5022a031c07a40a9892202a2028c49100a101162488044815712440554037892200da0c7c491031d0446248811081df124407741cf89220ac20bac49102e9071e2488ab88377124437841ad89221b0a0cdc4911129064e248888a82ff12443f4416f8922225a0b6c4910f4d056e24888988247124445541198922224a08ac4910f49042624887ac820712443d7410189221fb207ac4910fcd03b6248878681cf12443f840c989221fca05cc23503260152039c0f701e203d2025c5350a2e0fec2b58bf1173900c62488051000600c2011c3750046176a021c2890019007e24887f3005222b200ec28703090036021801d0212007c1b2800c803f0404001801e801b0074084804306ce040400180b90f1e1cf405a8057138a040400180430172) (ReplayFast.packedGroup 6 0x28bc52c805703ae272a00bc02100360d94004834b067a003c00583cd156e08540ad84fd145e072c0428a65050e005c0a38527025e06dc0b584c48043043400dc4a30252008400480df0692028404f800f01d2033c142817b01fe006a010c00f14ca037c0618287004200dc00b80750cde078a010c0090142027c06f800f0042006c06e806107aa008c0e9816c804702ac073814c8043033c251401f818e04dc001400f801e001200ac00b00120044112804506960002009c00b0012004425183d5044a01141a589bd00b204440098001800228b42c18a308027155c4ac83ac8023002c08b8059044a26f2004c00903ca10c40098143025a069419c8011022e0224538802080230024008845d001e0794009812d034a10c419c8005002a01f404e8af4802b0024008845d001e0794009812d034a10c419c8005011a0114005836514e2029c0e480150312077400f82b700d9005601181a48023002400781e5002604b40d281c908620ce4002800b08de075c08a8a7100220d940114011802205b2009c00903ca04cc08c40098016085400a80090946009c0128055002602240ad879e8027256402c848f137a28a407c8012804b003c05184a3028604ac0b38021033a00940114027801e001404680450016085400a8009024e050c00f812b004e00842638347067607b4044802d001a0efc2458bd70ea6077a016c127042a128c04d828b005a121c6318037038900b65e081310399007e2518101003e00fc4d8800d03361942013c00f000a049c0a1808d002a0024251812b034a008401180f101ee0382011c12109460014629804103a500860078005065e056c0b684fd14a600b44ff401d824e00bc0374015826202f2004c00f000a002c08b836500122adc008c21502b613f457a89cb14a6121c02b82ff0b7e04340014009822e00240868b42801300540f684c700a60d9408b800b042a04340048011001a0efc24589d30a1e05fc001867b04da071a00ac00f000a05040d14011956e0f340e6815b09fa01245174009802200243da4013960606c2007c0b3001e004c01c8177002600e406580d6802704d41a581c0801f003c065807701ad003e0bb834b023d001e0278003018e0acc5e64005801e004c011813f016a009c00e8005000e049c0a18031022e108400a81d5020e056c053804514ba272c4ff8a590996132405b8bab0b02013c07a808b042e320c2fb82f3092500560ea84fc800f001400780130062048c0818007166a02a427e4007803a2ef40358465000a003c009800b024e050c0188117016a048c08180230842131c0038079038612d2003cc2d09e627fc4f08a1514b2113402f40058026003c1ba8031022e001c02e8015000a2a7a003c15b09fa2672002c005000d00760078013001608540188117016a04fc08180230172008401e803307520dd404385df1596007201ec46500a20bb420285e88067004c011800f027e02d40058215006215fc019814502b613f44dc8a27037227cc11b85f30c2a07d2019c00f002600840f584070062045c011859100fe020c0df4027821a004e00780b5024604fc081802305a6009c04880550946024c04b8013001a0a2c32c81950186060c06c8033011201cc2ef81e90342078429c805a8027025c04980b5024604fc0818c4f0cba2b6c1698775174a0694090808114d2030c01e80f303060654026801301a20dec50281e0812f024c05a813f020629a413e8195027602bc058838b012d02c6006808900e6177c0cc8a7103be14d40ac40af807a02d4091810316ee14f41c583ad00e60dec0094093820206b405a813f02060b4c534827d018606540c1813b0216064c09280ad06d902460488093001e009c08180550596128a048c00f027e02d404880af024e008c1a1835b0162065414284a28163049c232802302e602c41c38389029502c61ba8a06815f003c1ba80b5024604fc08180230172096c0b4409186860db2043c08705da06fa036ca4b149e14045264027801e02d409f802300da009a039c343068a0692036c023001e040c09f8123016a046c12d89930356240200ec15b12a9003e007801d00da058421b816d0946314c0e9406d804602bc05f820506820d0c01e801d00e6003c25182d3024e1964006806d0a2a03ec0838090815f003c1d0401d801e007417183a0803b003c1d0801d001e008c1a281a50242128c04080c10076006a039c023001e01cc2514091801a122c1c68661077e01140008b890b0a2b3c0f3406d801a122c089804500021a740a4818b029500ee057816c8043008c05f803a803b11940ec400f8046008405f803b003a008c01080bf08ca003c0b1803d18a1008600e82d3040a0084263846503b6003c0b1803d15ee2aa4006851501f500fe27880c88043086400ec03f024e0084022803f00da0d0c1a2836500460694048858302420814058800d003a117c24b819f01c900761e68121033e0072058c2d309162ebc33a850d09da0276538815a81232adc0ad84a880fb020402380b080f7192c0bf406d807e049c036803d01bd01b6007846908ca2b7c01f8021086e10cc218804500da1a740da81ce80db011434e848b00da049a01fc023017e01ec232803b8392021c01d81ba804301140118021007e02fc07a84cb034e119403dc00f0076014201fc021008a0b4c102803f06ca)))) (q (q (ReplayFast.packedGroup 4 0xeec5eb850d0aa6153c26384ed0a6614d428a85af0226005a00dc003000a128c0138197004a00d4034814d003a006c033815d090e089c003800d015a0eec5eb84c718a60b2c01181a50242074a00ec027004a00d400180050946065c034814d090e089c003801b001a02b41dd8bd7098e04ac16580230391001e56b8006803702ac0348003004a001401a8064800f003400d8b3902f2011400e8ab703be14d460482b30b3a152c08740018002001a016c00100c5009e00083a0804b00041b6402380020292010c00101a5007e000816e803b00040d9401b8002063a00bc001016d005600081748027000460e40118002013a007c00101e9002606180de80072ce403880448003002c004800300aa006c107801706960d2400780110252011400e816d002a0424009800101d2106a00ac0110006015400d8129003a005c0b68197001e007c0a683ab074e196c11a84ff0486005200fc01d18f2002200ec0890012000c02a800b00b2004400d820f014226f401d806e802300240018055003600441a58117008e007200dc003024d005e0018127000605445a180550022128a001c017001a008400d811706ca002c10a801f09da308c338867b0c8a2ac431c807b011e15b4001401f8016006c1b281170042005c5388215001a122c00f815b09fa) (ReplayFast.packedGroup 3 0x32000cab70012001c001848b00620002008c009156e031c008822703de0644599400995ae2ce4006800919062adc00b4009800e0034246805504da089c1398a3b143a004c0a74007844e001c59c804515ae0034136801b012a143c02a8675001203aa00dc00d0996320c55b8020800f2ce40088227008a132c287867115b62adc3bb80c68007089c003801b00aa000c011800d091a0072011c5490946010c113801b0006049c50e40038946006c02a826b001a001c00182270046014c0028a77005619a45aa80ba8047128c00d805504d600341ea80e30052099c07e817d01aa074c012401d989e198c33b86610c7e)) (q (ReplayFast.packedGroup 2 0x3421085350646002c1cf80070ad207ea004c007000a05fc005864101310016007859f007e001c2108423001600c410a800900ae28bc00289cb024e06345298a5905aa122c08586970019003e2cf8c848013007c00a8209016628aa003c00f0002002a001cab701910006001810d00220114001800115f2) (q (ReplayFast.packedGroup 1 0x3b408680450202002c00384f1042a04f400c815f0ce1001607184a3000e167c00280ef001200340078045099600b4025810a801f001c002817f0012) (ReplayFast.packedGroup 0 0x1600040018b39000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18357 : (runProg 6 (evenMask 217) (s18357,get4 s18357 0) p18357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h56 h64 h78 h79 h87 h90 h91 h93 h104 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u95 := (R u93 (R u91 (R u79 Z1610 79) 91) 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u91 (R u79 Z557 79) 91) 107)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u80 := (R (R (R u79 (R (R Z773 u75 75) u77 77) 79) u95 95) u111 111)
  have u71 := (R (R (R u79 (R (R Z776 u75 75) u77 77) 79) u95 95) u111 111)
  have u7 := (R u71 Z300 71)
  have u72 := (R u104 (R u80 (R u71 Z388 71) 80) 104)
  have good : Claims4 f s18357 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5166 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u23 (R Z1169 u7 7) 23),(R (R Z7488 u64 64) u128 128),(R u23 (R Z1169 u7 7) 23),(R u23 (R Z1169 u7 7) 23)⟩,(R u45 Z2338 45),Z3536⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5755,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u91 Z1449 91),(R u113 Z2616 113),Z3849⟩,⟨⟨(R Z692 u16 16),(R (R Z6026 u64 64) u128 128),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1853,(R u56 Z2841 56),Z4626⟩,⟨⟨Z1028,(R Z6618 u95 95),Z1028,Z1028⟩,Z2176,Z3167,(R Z4902 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5186 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1218,(R (R Z7659 u64 64) u128 128),Z1218,Z1218⟩,(R u104 (R u80 Z2476 80) 104),Z3618⟩,⟨⟨Z292,Z5774,Z292,Z292⟩,(R (R Z1540 u26 26) u29 29),(R Z2675 u120 120),Z3880⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6218,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1890,(R u90 Z2982 90),(R Z4742 u72 72)⟩,⟨⟨(R Z1091 u87 87),Z6779,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u43 Z2224 43),(R Z3232 u64 64),Z4965⟩⟩,⟨⟨⟨Z87,Z5381,Z87,Z87⟩,⟨(R u90 Z1347 90),(R (R Z7781 u64 64) u128 128),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u113 Z2516 113),Z3675⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z5825,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2725 113),(R Z4126 u78 78)⟩,⟨⟨(R Z985 u87 87),Z6366,(R Z985 u87 87),(R Z985 u87 87)⟩,(R u104 Z1980 104),(R u107 (R u91 Z3041 91) 107),(R (R Z4767 u72 72) u78 78)⟩,⟨⟨Z1112,(R (R Z6847 u64 64) u128 128),Z1112,Z1112⟩,(R u43 Z2251 43),Z3357,Z5055⟩⟩,⟨⟨⟨Z175,Z5474,Z175,Z175⟩,(R u91 (R (R Z1410 u75 75) u89 89) 91),(R u113 Z2552 113),Z3760⟩,⟨⟨(R u43 Z521 43),Z5862,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1774,(R Z2781 u120 120),Z4274⟩,⟨⟨Z1004,(R (R (R Z6530 u64 64) u89 89) u128 128),Z1004,Z1004⟩,(R u71 Z2038 71),(R Z3101 u128 128),(R Z4865 u72 72)⟩,⟨⟨Z1138,(R (R Z7035 u64 64) u128 128),Z1138,Z1138⟩,(R u45 Z2311 45),Z3436,(R Z5100 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5171 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1204 23),(R (R Z7538 u64 64) u128 128),(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u109 Z2360 109),Z3557⟩,⟨⟨Z249,Z5760,Z249,Z249⟩,(R u90 Z1455 90),(R u56 Z2640 56),Z3860⟩,⟨⟨(R Z697 u16 16),Z6066,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1862 u40 40),(R (R u56 (R Z2861 u40 40) 56) u64 64),Z4684⟩,⟨⟨Z1032,Z6646,Z1032,Z1032⟩,Z2199,(R Z3180 u64 64),(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5317,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1238,(R (R Z7681 u64 64) u128 128),Z1238,Z1238⟩,(R u49 Z2496 49),Z3635⟩,⟨⟨(R Z298 u78 78),Z5780,(R Z298 u78 78),(R Z298 u78 78)⟩,(R u93 Z1547 93),(R Z2680 u120 120),Z3884⟩,⟨⟨(R Z908 u26 26),Z6294,(R Z908 u26 26),(R Z908 u26 26)⟩,(R u109 Z1925 109),(R u90 Z2988 90),(R Z4749 u72 72)⟩,⟨⟨Z1099,Z6794,Z1099,Z1099⟩,(R u107 Z2233 107),(R (R Z3258 u111 111) u128 128),Z5015⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5405,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1351 90),(R (R Z7796 u64 64) u128 128),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u49 Z2524 49),Z3684⟩,⟨⟨(R Z480 u26 26),Z5831,(R Z480 u26 26),(R Z480 u26 26)⟩,(R (R Z1673 u95 95) u128 128),(R u56 Z2745 56),(R Z4160 u78 78)⟩,⟨⟨Z992,(R (R Z6446 u64 64) u128 128),Z992,Z992⟩,(R u104 Z1984 104),Z3052,(R Z4798 u72 72)⟩,⟨⟨Z1122,(R (R Z6880 u64 64) u128 128),Z1122,Z1122⟩,(R u107 Z2271 107),Z3378,(R Z5079 u78 78)⟩⟩,⟨⟨⟨Z187,Z5483,Z187,Z187⟩,Z1430,(R u113 Z2556 113),Z3764⟩,⟨⟨(R Z587 u16 16),Z5872,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1780,Z2785,Z4368⟩,⟨⟨Z1008,Z6554,Z1008,Z1008⟩,(R u104 Z2086 104),Z3105,(R Z4869 u72 72)⟩,⟨⟨Z1146,(R (R Z7289 u64 64) u128 128),Z1146,Z1146⟩,(R u109 Z2323 109),Z3455,(R Z5150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5176 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1209 23),(R (R Z7604 u64 64) u128 128),(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3598⟩,⟨⟨Z261,Z5765,Z261,Z261⟩,(R (R u93 (R Z1516 u77 77) 93) u95 95),Z2648,Z3866⟩,⟨⟨(R u80 Z822 80),Z6094,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u104 Z1874 104),(R u49 Z2902 49),Z4706⟩,⟨⟨Z1037,Z6682,Z1037,Z1037⟩,Z2204,Z3189,(R Z4919 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5326,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R Z7687 u64 64) u128 128),(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,(R u113 Z2506 113),Z3652⟩,⟨⟨(R (R (R u71 Z349 71) u72 72) u87 87),Z5787,(R (R (R u71 Z349 71) u72 72) u87 87),(R (R (R u71 Z349 71) u72 72) u87 87)⟩,(R u90 Z1556 90),(R u49 Z2694 49),(R Z4010 u72 72)⟩,⟨⟨(R u90 Z926 90),(R Z6318 u95 95),(R u90 Z926 90),(R u90 Z926 90)⟩,Z1962,Z2993,(R (R Z4758 u72 72) u78 78)⟩,⟨⟨Z1104,Z6819,Z1104,Z1104⟩,(R u43 Z2243 43),(R (R Z3263 u95 95) u111 111),Z5027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 (R Z1355 u89 89) 90),(R (R Z7829 u64 64) u128 128),(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,(R u49 Z2528 49),Z3708⟩,⟨⟨Z489,Z5838,Z489,Z489⟩,(R u113 (R u65 Z1723 65) 113),Z2754,(R Z4170 u78 78)⟩,⟨⟨Z996,Z6466,Z996,Z996⟩,Z1994,(R Z3075 u64 64),(R Z4810 u72 72)⟩,⟨⟨Z1127,(R (R Z6970 u64 64) u128 128),Z1127,Z1127⟩,(R u107 Z2276 107),Z3395,(R Z5083 u78 78)⟩⟩,⟨⟨⟨Z191,Z5497,Z191,Z191⟩,(R u91 (R u90 Z1440 90) 91),Z2575,Z3826⟩,⟨⟨(R u80 Z602 80),Z5990,(R u80 Z602 80),(R u80 Z602 80)⟩,(R u43 Z1789 43),(R u56 (R u23 Z2796 23) 56),Z4562⟩,⟨⟨Z1019,(R Z6570 u95 95),Z1019,Z1019⟩,(R (R u104 (R Z2101 u72 72) 104) u120 120),(R u109 Z3139 109),(R Z4887 u72 72)⟩,⟨⟨(R u23 Z1152 23),Z7429,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u45 Z2330 45),Z3491,(R Z5155 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5181 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1214 56),(R (R (R Z7642 u64 64) u89 89) u128 128),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R (R Z2457 u16 16) u40 40),Z3614⟩,⟨⟨Z268,Z5769,Z268,Z268⟩,Z1533,Z2664,Z3876⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6186,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u104 Z1880 104),Z2960,Z4728⟩,⟨⟨Z1042,(R (R Z6698 u64 64) u128 128),Z1042,Z1042⟩,(R u43 Z2213 43),(R Z3208 u128 128),Z4946⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5376,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z7762 u64 64) u128 128),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u113 Z2511 113),Z3658⟩,⟨⟨(R (R (R Z377 u7 7) u16 16) u40 40),Z5806,(R (R (R Z377 u7 7) u16 16) u40 40),(R (R (R Z377 u7 7) u16 16) u40 40)⟩,Z1627,(R u113 Z2714 113),(R Z4044 u72 72)⟩,⟨⟨(R Z960 u27 27),Z6338,(R Z960 u27 27),(R Z960 u27 27)⟩,(R Z1969 u40 40),(R u107 Z3031 107),(R (R Z4762 u72 72) u78 78)⟩,⟨⟨Z1108,Z6826,Z1108,Z1108⟩,(R u43 Z2247 43),Z3326,Z5044⟩⟩,⟨⟨⟨Z160,Z5468,Z160,Z160⟩,⟨(R u90 Z1359 90),(R (R Z7847 u64 64) u128 128),(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u49 Z2532 49),Z3715⟩,⟨⟨(R u90 Z501 90),Z5854,(R u90 Z501 90),(R u90 Z501 90)⟩,Z1755,Z2777,(R Z4182 u78 78)⟩,⟨⟨Z1000,(R (R Z6490 u64 64) u128 128),Z1000,Z1000⟩,(R (R Z2021 u7 7) u40 40),Z3087,(R Z4860 u72 72)⟩,⟨⟨Z1133,(R (R Z7000 u64 64) u128 128),Z1133,Z1133⟩,(R u45 Z2300 45),Z3417,(R Z5092 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5506,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u91 Z1444 91),(R u113 Z2604 113),Z3830⟩,⟨⟨(R u80 Z609 80),Z6010,(R u80 Z609 80),(R u80 Z609 80)⟩,(R u107 Z1819 107),(R (R Z2835 u87 87) u120 120),Z4580⟩,⟨⟨Z1024,Z6590,Z1024,Z1024⟩,(R u109 (R u107 Z2140 107) 109),(R u109 (R u93 Z3147 93) 109),(R Z4893 u72 72)⟩,⟨⟨(R u23 Z1159 23),(R (R Z7460 u64 64) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u45 Z2334 45),Z3498,(R Z5162 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5167 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 (R Z1172 u7 7) 23),Z7502,(R u23 (R Z1172 u7 7) 23),(R u23 (R Z1172 u7 7) 23)⟩,(R u45 Z2339 45),Z3540⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5756,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u90 Z1450 90),(R u113 Z2617 113),Z3854⟩,⟨⟨(R Z693 u16 16),Z6034,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1858 u40 40),(R u56 Z2844 56),Z4628⟩,⟨⟨Z1029,Z6634,Z1029,Z1029⟩,Z2177,Z3176,(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5190 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 Z1219 56),(R (R (R Z7666 u64 64) u95 95) u128 128),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u104 (R u80 Z2479 80) 104),Z3619⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5776,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R (R Z1541 u26 26) u29 29),(R Z2676 u120 120),Z3881⟩,⟨⟨Z883,Z6222,Z883,Z883⟩,(R u45 Z1892 45),Z2984,(R Z4743 u72 72)⟩,⟨⟨Z1095,Z6781,Z1095,Z1095⟩,(R u107 Z2226 107),(R Z3234 u64 64),Z5012⟩⟩,⟨⟨⟨Z88,Z5395,Z88,Z88⟩,⟨(R u90 Z1348 90),(R (R Z7790 u64 64) u128 128),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u113 Z2518 113),Z3677⟩,⟨⟨Z459,Z5826,Z459,Z459⟩,(R (R Z1651 u16 16) u64 64),(R u113 Z2726 113),(R Z4150 u78 78)⟩,⟨⟨Z989,Z6386,Z989,Z989⟩,(R u104 Z1981 104),(R u107 Z3042 107),(R Z4789 u72 72)⟩,⟨⟨Z1113,(R (R Z6855 u64 64) u128 128),Z1113,Z1113⟩,(R u43 Z2252 43),Z3359,Z5056⟩⟩,⟨⟨⟨Z176,Z5479,Z176,Z176⟩,(R (R u91 (R Z1411 u75 75) 91) u95 95),(R u113 Z2553 113),Z3761⟩,⟨⟨Z565,Z5866,Z565,Z565⟩,Z1775,(R Z2782 u120 120),Z4330⟩,⟨⟨Z1005,Z6534,Z1005,Z1005⟩,(R u104 Z2076 104),Z3102,(R Z4866 u72 72)⟩,⟨⟨Z1142,(R (R Z7036 u64 64) u128 128),Z1142,Z1142⟩,(R u109 Z2314 109),Z3437,(R Z5101 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5172 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z7560 u64 64) u128 128),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,(R u109 Z2361 109),Z3559⟩,⟨⟨Z251,Z5761,Z251,Z251⟩,Z1459,(R u56 Z2645 56),Z3861⟩,⟨⟨(R u80 (R u79 Z809 79) 80),Z6074,(R u80 (R u79 Z809 79) 80),(R u80 (R u79 Z809 79) 80)⟩,(R Z1863 u40 40),(R (R u56 (R Z2864 u40 40) 56) u64 64),Z4688⟩,⟨⟨Z1033,(R (R Z6650 u64 64) u128 128),Z1033,Z1033⟩,Z2201,(R Z3181 u64 64),(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1248 u72 72) u87 87),Z7682,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,(R u49 Z2499 49),Z3637⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5781,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,(R u93 (R u90 Z1550 90) 93),Z2681,Z3886⟩,⟨⟨(R u90 Z920 90),(R Z6306 u89 89),(R u90 Z920 90),(R u90 Z920 90)⟩,(R u109 Z1930 109),Z2989,(R Z4750 u72 72)⟩,⟨⟨Z1101,Z6796,Z1101,Z1101⟩,(R u107 Z2238 107),(R (R (R Z3260 u95 95) u111 111) u128 128),Z5018⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5411,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1352 90),(R (R (R Z7811 u64 64) u95 95) u128 128),(R u90 Z1352 90),(R u90 Z1352 90)⟩,(R u49 Z2525 49),Z3686⟩,⟨⟨(R Z483 u26 26),Z5835,(R Z483 u26 26),(R Z483 u26 26)⟩,(R u49 (R u1 Z1688 1) 49),(R u56 Z2748 56),(R Z4162 u78 78)⟩,⟨⟨Z993,(R Z6450 u89 89),Z993,Z993⟩,(R u104 Z1985 104),Z3067,(R Z4803 u72 72)⟩,⟨⟨Z1124,(R (R Z6882 u64 64) u128 128),Z1124,Z1124⟩,(R u107 Z2272 107),Z3392,(R Z5080 u78 78)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5486,(R Z188 u72 72),(R Z188 u72 72)⟩,Z1431,(R u113 Z2557 113),Z3773⟩,⟨⟨(R Z588 u16 16),Z5954,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1781,(R Z2786 u120 120),Z4556⟩,⟨⟨Z1009,Z6558,Z1009,Z1009⟩,(R (R u104 (R Z2098 u72 72) 104) u120 120),(R u45 Z3108 45),(R Z4874 u72 72)⟩,⟨⟨Z1147,Z7399,Z1147,Z1147⟩,(R u109 Z2325 109),Z3456,(R Z5151 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5177 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z7629 u64 64) u128 128),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,(R u45 (R u43 Z2394 43) 45),Z3601⟩,⟨⟨Z262,Z5766,Z262,Z262⟩,(R u93 (R (R Z1517 u77 77) u89 89) 93),Z2652,Z3873⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),(R (R Z6098 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,(R u104 Z1875 104),(R Z2942 u89 89),Z4708⟩,⟨⟨Z1038,(R (R Z6686 u64 64) u128 128),Z1038,Z1038⟩,Z2205,(R Z3205 u128 128),(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5373,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z7704 u64 64) u89 89) u128 128),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u113 Z2507 113),Z3653⟩,⟨⟨Z365,Z5788,Z365,Z365⟩,(R u23 Z1581 23),(R u113 Z2708 113),(R Z4012 u72 72)⟩,⟨⟨(R u90 Z927 90),Z6322,(R u90 Z927 90),(R u90 Z927 90)⟩,(R Z1964 u40 40),Z2999,(R (R Z4759 u72 72) u78 78)⟩,⟨⟨Z1105,Z6820,Z1105,Z1105⟩,(R u43 Z2244 43),Z3317,Z5028⟩⟩,⟨⟨⟨Z141,Z5465,Z141,Z141⟩,⟨(R u90 (R Z1356 u89 89) 90),(R (R Z7831 u64 64) u128 128),(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,(R u49 Z2529 49),Z3710⟩,⟨⟨(R u90 Z495 90),Z5850,(R u90 Z495 90),(R u90 Z495 90)⟩,Z1731,Z2768,(R Z4172 u78 78)⟩,⟨⟨Z997,Z6478,Z997,Z997⟩,Z1996,(R Z3077 u64 64),(R Z4811 u72 72)⟩,⟨⟨Z1128,Z6977,Z1128,Z1128⟩,(R u107 Z2277 107),Z3397,(R Z5085 u78 78)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5498,(R Z192 u72 72),(R Z192 u72 72)⟩,(R u91 (R u90 Z1441 90) 91),(R u49 Z2588 49),Z3827⟩,⟨⟨(R u80 Z603 80),Z5994,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u43 Z1801 43),(R u56 (R u23 Z2797 23) 56),Z4568⟩,⟨⟨Z1020,Z6574,Z1020,Z1020⟩,(R u45 (R u43 Z2103 43) 45),(R u109 (R u93 Z3141 93) 109),(R Z4889 u72 72)⟩,⟨⟨(R u23 Z1153 23),Z7431,(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u45 Z2331 45),Z3493,(R Z5156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5182 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1215,Z7647,Z1215,Z1215⟩,(R (R Z2458 u16 16) u64 64),Z3615⟩,⟨⟨Z272,Z5771,Z272,Z272⟩,Z1534,Z2669,Z3877⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6194,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u104 Z1882 104),(R Z2970 u26 26),Z4729⟩,⟨⟨(R Z1067 u29 29),Z6702,(R Z1067 u29 29),(R Z1067 u29 29)⟩,(R u43 Z2214 43),Z3209,Z4956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5377,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1344 90),(R (R Z7765 u64 64) u128 128),(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u113 Z2512 113),Z3660⟩,⟨⟨(R (R (R Z378 u7 7) u16 16) u40 40),Z5815,(R (R (R Z378 u7 7) u16 16) u40 40),(R (R (R Z378 u7 7) u16 16) u40 40)⟩,Z1636,(R u113 Z2718 113),(R Z4050 u78 78)⟩,⟨⟨(R u91 Z970 91),Z6342,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u104 Z1972 104),(R u107 Z3033 107),(R (R Z4763 u72 72) u78 78)⟩,⟨⟨Z1109,Z6827,Z1109,Z1109⟩,(R u43 Z2248 43),Z3327,Z5045⟩⟩,⟨⟨⟨Z161,Z5470,Z161,Z161⟩,⟨(R u91 Z1395 91),(R (R Z7848 u64 64) u128 128),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u113 Z2549 113),Z3756⟩,⟨⟨(R u90 Z505 90),Z5856,(R u90 Z505 90),(R u90 Z505 90)⟩,Z1756,Z2778,(R Z4184 u78 78)⟩,⟨⟨Z1001,(R Z6498 u89 89),Z1001,Z1001⟩,(R u104 (R u71 Z2026 71) 104),Z3098,(R Z4861 u72 72)⟩,⟨⟨Z1134,(R (R Z7008 u64 64) u128 128),Z1134,Z1134⟩,(R u45 Z2301 45),Z3418,(R Z5094 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5507,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u91 Z1446 91),(R u113 Z2605 113),Z3831⟩,⟨⟨(R u80 Z610 80),Z6014,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u107 Z1827 107),(R (R Z2836 u87 87) u120 120),Z4582⟩,⟨⟨Z1025,Z6594,Z1025,Z1025⟩,(R u109 (R u107 Z2141 107) 109),(R u109 (R u93 Z3150 93) 109),(R Z4895 u72 72)⟩,⟨⟨(R u23 Z1161 23),(R (R Z7482 u64 64) u128 128),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 Z2335 45),Z3517,(R Z5163 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5169 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,Z7507,Z1201,Z1201⟩,(R u109 Z2356 109),Z3543⟩,⟨⟨(R u65 Z239 65),Z5758,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u90 Z1453 90),Z2626,Z3858⟩,⟨⟨(R Z694 u16 16),Z6054,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1859 u40 40),(R u56 Z2847 56),Z4640⟩,⟨⟨Z1030,Z6638,Z1030,Z1030⟩,Z2178,Z3178,(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5191 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 Z1220 56),(R (R Z7672 u64 64) u128 128),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u49 Z2491 49),Z3620⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5777,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R (R Z1544 u26 26) u29 29),(R Z2677 u120 120),Z3882⟩,⟨⟨(R Z904 u26 26),Z6226,(R Z904 u26 26),(R Z904 u26 26)⟩,(R u109 Z1918 109),(R u90 Z2985 90),(R Z4744 u72 72)⟩,⟨⟨Z1097,Z6788,Z1097,Z1097⟩,(R u107 Z2229 107),(R Z3235 u64 64),Z5013⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5396,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1349 90),(R (R Z7793 u64 64) u128 128),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u113 Z2519 113),Z3680⟩,⟨⟨Z470,Z5827,Z470,Z470⟩,(R u80 Z1665 80),Z2731,(R Z4152 u78 78)⟩,⟨⟨Z990,Z6394,Z990,Z990⟩,(R u104 Z1982 104),(R u107 (R u91 Z3044 91) 107),(R Z4791 u72 72)⟩,⟨⟨Z1114,(R (R (R Z6862 u64 64) u95 95) u128 128),Z1114,Z1114⟩,(R u107 Z2269 107),Z3372,(R Z5073 u78 78)⟩⟩,⟨⟨⟨Z181,Z5480,Z181,Z181⟩,(R (R u91 (R (R Z1412 u75 75) u89 89) 91) u95 95),(R u113 Z2554 113),Z3762⟩,⟨⟨Z579,Z5867,Z579,Z579⟩,Z1778,(R Z2783 u120 120),Z4332⟩,⟨⟨Z1006,Z6542,Z1006,Z1006⟩,(R u104 Z2077 104),(R Z3103 u128 128),(R Z4867 u72 72)⟩,⟨⟨Z1143,(R (R Z7237 u64 64) u128 128),Z1143,Z1143⟩,(R u109 Z2316 109),Z3452,(R Z5148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5173 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1206 23),(R (R Z7577 u64 64) u128 128),(R u23 Z1206 23),(R u23 Z1206 23)⟩,(R u109 Z2363 109),Z3560⟩,⟨⟨Z258,Z5762,Z258,Z258⟩,(R (R u93 (R (R Z1513 u77 77) u89 89) 93) u95 95),(R u56 Z2646 56),Z3862⟩,⟨⟨(R u80 (R u79 Z810 79) 80),Z6082,(R u80 (R u79 Z810 79) 80),(R u80 (R u79 Z810 79) 80)⟩,(R u104 Z1864 104),(R (R u56 (R Z2865 u40 40) 56) u64 64),Z4689⟩,⟨⟨Z1034,Z6674,Z1034,Z1034⟩,Z2202,(R Z3182 u64 64),(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R Z7684 u64 64) u128 128),(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,(R u49 Z2500 49),Z3639⟩,⟨⟨(R u79 (R u71 Z341 71) 79),Z5782,(R u79 (R u71 Z341 71) 79),(R u79 (R u71 Z341 71) 79)⟩,(R u93 (R u90 Z1552 90) 93),(R u49 Z2682 49),(R (R Z3978 u72 72) u78 78)⟩,⟨⟨Z922,Z6310,Z922,Z922⟩,Z1939,(R u90 Z2991 90),(R (R Z4752 u72 72) u78 78)⟩,⟨⟨Z1102,Z6801,Z1102,Z1102⟩,(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R (R Z3261 u95 95) u111 111) u128 128),Z5019⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5416,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z1353 90),(R (R (R Z7814 u64 64) u95 95) u128 128),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u49 Z2526 49),Z3688⟩,⟨⟨(R Z485 u26 26),Z5836,(R Z485 u26 26),(R Z485 u26 26)⟩,(R u113 (R u65 Z1714 65) 113),(R u56 Z2749 56),(R Z4166 u78 78)⟩,⟨⟨Z994,Z6454,Z994,Z994⟩,Z1986,(R Z3073 u64 64),(R Z4805 u72 72)⟩,⟨⟨Z1125,(R (R Z6883 u64 64) u128 128),Z1125,Z1125⟩,(R u107 Z2274 107),Z3393,(R Z5081 u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5487,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1432,(R u113 Z2558 113),Z3800⟩,⟨⟨(R Z590 u16 16),Z5962,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1782,Z2787,Z4558⟩,⟨⟨Z1016,Z6562,Z1016,Z1016⟩,(R (R u104 (R Z2099 u72 72) 104) u120 120),(R u109 Z3134 109),(R Z4875 u72 72)⟩,⟨⟨(R u23 Z1149 23),Z7406,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3458,(R Z5152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5178 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R (R Z7631 u64 64) u128 128),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,Z2435,Z3602⟩,⟨⟨Z263,Z5767,Z263,Z263⟩,(R (R u93 (R (R Z1518 u77 77) u89 89) 93) u95 95),Z2662,Z3874⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6174,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u104 Z1876 104),Z2946,Z4722⟩,⟨⟨Z1039,Z6690,Z1039,Z1039⟩,Z2206,(R Z3206 u128 128),Z4937⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5374,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z7740 u64 64) u128 128),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,(R u113 Z2509 113),Z3654⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z5802,(R (R Z374 u7 7) u16 16),(R (R Z374 u7 7) u16 16)⟩,Z1625,(R u113 Z2712 113),(R Z4030 u72 72)⟩,⟨⟨Z932,Z6330,Z932,Z932⟩,(R Z1965 u40 40),(R u43 Z3005 43),(R (R Z4760 u72 72) u78 78)⟩,⟨⟨Z1106,Z6824,Z1106,Z1106⟩,(R u43 Z2245 43),Z3324,Z5035⟩⟩,⟨⟨⟨Z158,Z5466,Z158,Z158⟩,⟨(R u90 (R Z1357 u89 89) 90),(R (R Z7832 u64 64) u128 128),(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,(R u49 Z2530 49),Z3712⟩,⟨⟨(R u90 Z499 90),Z5851,(R u90 Z499 90),(R u90 Z499 90)⟩,Z1742,Z2769,(R Z4178 u78 78)⟩,⟨⟨Z998,Z6482,Z998,Z998⟩,(R Z2017 u40 40),(R Z3078 u64 64),(R Z4812 u72 72)⟩,⟨⟨Z1131,Z6979,Z1131,Z1131⟩,(R u107 Z2278 107),Z3399,(R Z5086 u78 78)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5501,(R Z193 u72 72),(R Z193 u72 72)⟩,(R u91 (R u90 Z1442 90) 91),(R u113 Z2602 113),Z3828⟩,⟨⟨(R u80 Z604 80),(R Z5998 u95 95),(R u80 Z604 80),(R u80 Z604 80)⟩,(R u107 Z1815 107),(R u23 Z2807 23),Z4570⟩,⟨⟨Z1021,Z6582,Z1021,Z1021⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3143 109),(R Z4891 u72 72)⟩,⟨⟨(R u23 Z1155 23),(R (R Z7433 u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u45 Z2332 45),Z3495,(R Z5157 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5184 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1216 56),(R (R Z7651 u64 64) u128 128),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3616⟩,⟨⟨Z273,Z5772,Z273,Z273⟩,Z1535,Z2670,Z3878⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6198,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1883,(R u90 Z2976 90),(R (R Z4733 u72 72) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R (R Z6706 u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u43 Z2222 43),(R Z3210 u128 128),Z4957⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5379,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1345 90),(R (R Z7767 u64 64) u128 128),(R u90 Z1345 90),(R u90 Z1345 90)⟩,(R u113 Z2513 113),Z3671⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5816,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,(R (R Z1648 u16 16) u64 64),(R u113 Z2719 113),(R Z4052 u78 78)⟩,⟨⟨(R u91 Z971 91),(R (R Z6346 u64 64) u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u104 Z1973 104),(R u107 (R u91 Z3035 91) 107),(R (R Z4765 u72 72) u78 78)⟩,⟨⟨Z1110,(R (R Z6828 u64 64) u128 128),Z1110,Z1110⟩,(R u43 Z2249 43),Z3328,Z5046⟩⟩,⟨⟨⟨Z164,Z5471,Z164,Z164⟩,⟨(R (R u91 (R (R Z1407 u75 75) u89 89) 91) u95 95),(R (R Z7850 u64 64) u128 128),(R (R u91 (R (R Z1407 u75 75) u89 89) 91) u95 95),(R (R u91 (R (R Z1407 u75 75) u89 89) 91) u95 95)⟩,(R u113 Z2550 113),Z3758⟩,⟨⟨(R Z507 u78 78),Z5860,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1768,Z2779,(R Z4188 u78 78)⟩,⟨⟨Z1002,(R Z6514 u89 89),Z1002,Z1002⟩,(R u104 (R u71 Z2032 71) 104),(R Z3099 u128 128),(R Z4862 u72 72)⟩,⟨⟨Z1135,(R (R Z7030 u64 64) u128 128),Z1135,Z1135⟩,(R u45 Z2309 45),Z3433,(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5508,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u91 Z1447 91),(R u113 Z2612 113),Z3832⟩,⟨⟨(R Z615 u75 75),Z6018,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1837,(R (R Z2837 u87 87) u120 120),Z4584⟩,⟨⟨Z1026,(R (R Z6598 u64 64) u128 128),Z1026,Z1026⟩,Z2155,(R u109 (R u93 Z3151 93) 109),(R Z4897 u72 72)⟩,⟨⟨(R u23 Z1163 23),(R (R Z7485 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u45 Z2336 45),Z3521,(R Z5164 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5170 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1203 23),Z7526,(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u109 Z2358 109),Z3553⟩,⟨⟨Z247,Z5759,Z247,Z247⟩,(R u90 Z1454 90),Z2628,Z3859⟩,⟨⟨(R Z695 u16 16),Z6062,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1861,(R u56 Z2853 56),Z4648⟩,⟨⟨Z1031,Z6642,Z1031,Z1031⟩,Z2198,(R Z3179 u64 64),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5192 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1221 56),Z7679,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u49 Z2492 49),Z3632⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5778,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R u93 (R u90 Z1546 90) 93),(R Z2679 u120 120),Z3883⟩,⟨⟨Z906,(R (R Z6230 u64 64) u128 128),Z906,Z906⟩,(R u109 Z1924 109),(R u90 Z2987 90),(R Z4745 u72 72)⟩,⟨⟨Z1098,(R (R Z6792 u64 64) u128 128),Z1098,Z1098⟩,(R u107 Z2232 107),(R Z3236 u64 64),Z5014⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5403,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z1350 90),(R (R Z7795 u64 64) u128 128),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u113 Z2521 113),Z3683⟩,⟨⟨Z472,Z5830,Z472,Z472⟩,(R u80 Z1668 80),Z2734,(R Z4156 u78 78)⟩,⟨⟨Z991,(R (R Z6398 u64 64) u128 128),Z991,Z991⟩,(R u104 Z1983 104),(R u107 (R u91 Z3045 91) 107),(R Z4797 u72 72)⟩,⟨⟨Z1115,(R (R Z6877 u64 64) u128 128),Z1115,Z1115⟩,(R u107 Z2270 107),Z3375,(R Z5078 u78 78)⟩⟩,⟨⟨⟨Z182,Z5482,Z182,Z182⟩,Z1413,(R u113 Z2555 113),Z3763⟩,⟨⟨(R Z586 u16 16),Z5868,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1779,(R Z2784 u120 120),Z4340⟩,⟨⟨Z1007,Z6550,Z1007,Z1007⟩,(R u104 Z2080 104),(R Z3104 u128 128),(R Z4868 u72 72)⟩,⟨⟨Z1145,(R (R Z7264 u64 64) u128 128),Z1145,Z1145⟩,(R u109 Z2322 109),Z3454,(R Z5149 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5175 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1207 23),(R (R Z7596 u64 64) u128 128),(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3561⟩,⟨⟨Z260,Z5763,Z260,Z260⟩,(R (R u93 (R (R Z1515 u77 77) u89 89) 93) u95 95),(R u56 Z2647 56),Z3863⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z6086,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,(R u104 Z1869 104),(R (R u56 (R Z2866 u40 40) 56) u64 64),Z4691⟩,⟨⟨Z1036,Z6678,Z1036,Z1036⟩,Z2203,(R Z3184 u64 64),(R Z4918 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5325,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R Z7686 u64 64) u128 128),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,(R u49 Z2505 49),Z3641⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z5786,(R u79 (R u71 Z344 71) 79),(R u79 (R u71 Z344 71) 79)⟩,(R u93 Z1554 93),(R u49 Z2688 49),(R (R Z3980 u72 72) u78 78)⟩,⟨⟨(R u90 Z924 90),Z6314,(R u90 Z924 90),(R u90 Z924 90)⟩,Z1943,(R u90 Z2992 90),(R (R Z4753 u72 72) u78 78)⟩,⟨⟨Z1103,(R (R Z6805 u64 64) u128 128),Z1103,Z1103⟩,Z2242,(R (R (R Z3262 u95 95) u111 111) u128 128),Z5020⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 (R Z1354 u89 89) 90),(R (R (R Z7816 u64 64) u95 95) u128 128),(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,(R u49 Z2527 49),Z3707⟩,⟨⟨(R u90 Z488 90),Z5837,(R u90 Z488 90),(R u90 Z488 90)⟩,(R u113 (R u65 Z1720 65) 113),(R u56 Z2750 56),(R Z4168 u78 78)⟩,⟨⟨Z995,Z6458,Z995,Z995⟩,Z1988,(R Z3074 u64 64),(R Z4808 u72 72)⟩,⟨⟨Z1126,(R (R Z6945 u64 64) u128 128),Z1126,Z1126⟩,(R u107 Z2275 107),Z3394,(R Z5082 u78 78)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5492,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1433,Z2574,Z3823⟩,⟨⟨(R Z591 u16 16),Z5970,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1784,(R u56 Z2795 56),Z4560⟩,⟨⟨Z1018,(R (R Z6566 u64 64) u128 128),Z1018,Z1018⟩,(R (R u104 (R Z2100 u72 72) 104) u120 120),(R u109 Z3137 109),(R Z4882 u72 72)⟩,⟨⟨(R u23 Z1150 23),(R (R Z7410 u64 64) u128 128),(R u23 Z1150 23),(R u23 Z1150 23)⟩,Z2329,Z3488,(R Z5154 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5180 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1212,(R (R Z7632 u64 64) u128 128),Z1212,Z1212⟩,(R (R Z2456 u40 40) u64 64),Z3613⟩,⟨⟨Z267,Z5768,Z267,Z267⟩,Z1519,Z2663,Z3875⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6178,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1879,Z2958,Z4724⟩,⟨⟨Z1041,Z6694,Z1041,Z1041⟩,(R u43 Z2212 43),(R Z3207 u128 128),Z4942⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5375,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z7747 u64 64) u95 95) u128 128),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,(R u113 Z2510 113),Z3656⟩,⟨⟨(R (R (R Z375 u7 7) u16 16) u40 40),Z5804,(R (R (R Z375 u7 7) u16 16) u40 40),(R (R (R Z375 u7 7) u16 16) u40 40)⟩,Z1626,(R u113 Z2713 113),(R Z4032 u72 72)⟩,⟨⟨Z936,Z6334,Z936,Z936⟩,(R Z1967 u40 40),(R u107 Z3028 107),(R (R Z4761 u72 72) u78 78)⟩,⟨⟨Z1107,Z6825,Z1107,Z1107⟩,(R u43 Z2246 43),Z3325,Z5042⟩⟩,⟨⟨⟨Z159,Z5467,Z159,Z159⟩,⟨(R u90 (R Z1358 u89 89) 90),(R (R Z7845 u64 64) u128 128),(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,(R u49 Z2531 49),Z3713⟩,⟨⟨Z500,Z5852,Z500,Z500⟩,Z1754,Z2770,(R Z4180 u78 78)⟩,⟨⟨Z999,Z6486,Z999,Z999⟩,(R (R Z2020 u7 7) u40 40),Z3080,(R Z4859 u72 72)⟩,⟨⟨Z1132,(R (R Z6981 u64 64) u128 128),Z1132,Z1132⟩,(R u45 Z2299 45),Z3412,(R Z5087 u78 78)⟩⟩,⟨⟨⟨Z194,Z5502,Z194,Z194⟩,(R u91 (R u90 Z1443 90) 91),(R u113 Z2603 113),Z3829⟩,⟨⟨(R u80 Z608 80),Z6002,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u107 Z1818 107),(R Z2834 u120 120),Z4572⟩,⟨⟨Z1022,Z6586,Z1022,Z1022⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3145 109),(R Z4892 u72 72)⟩,⟨⟨(R u23 Z1157 23),(R (R Z7452 u64 64) u128 128),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u45 Z2333 45),Z3496,(R Z5160 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5185 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1217 56),Z7657,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3617⟩,⟨⟨Z283,Z5773,Z283,Z283⟩,Z1539,Z2674,Z3879⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6214,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1887,Z2978,(R Z4741 u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z6710 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u43 Z2223 43),Z3211,Z4964⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1346 90),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u113 Z2515 113),Z3672⟩,⟨⟨(R u1 Z414 1),Z5823,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1649 u16 16) u64 64),(R u113 Z2720 113),Z4084⟩,⟨⟨(R u91 Z982 91),Z6362,(R u91 Z982 91),(R u91 Z982 91)⟩,Z1975,(R u107 Z3037 107),(R (R Z4766 u72 72) u78 78)⟩,⟨⟨Z1111,Z6843,Z1111,Z1111⟩,(R u43 Z2250 43),Z3337,Z5054⟩⟩,⟨⟨⟨Z165,Z5472,Z165,Z165⟩,⟨(R (R u91 (R (R Z1409 u75 75) u89 89) 91) u95 95),(R (R Z7851 u64 64) u128 128),(R (R u91 (R (R Z1409 u75 75) u89 89) 91) u95 95),(R (R u91 (R (R Z1409 u75 75) u89 89) 91) u95 95)⟩,(R u113 Z2551 113),Z3759⟩,⟨⟨(R u43 Z516 43),Z5861,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1771,Z2780,Z4254⟩,⟨⟨Z1003,(R Z6518 u89 89),Z1003,Z1003⟩,(R u71 Z2035 71),(R Z3100 u128 128),(R Z4863 u72 72)⟩,⟨⟨Z1137,(R (R Z7033 u64 64) u128 128),Z1137,Z1137⟩,(R u45 Z2310 45),Z3434,(R Z5097 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5753,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u91 Z1448 91),(R u113 Z2614 113),Z3847⟩,⟨⟨Z688,Z6022,Z688,Z688⟩,Z1841,(R (R Z2838 u87 87) u120 120),Z4586⟩,⟨⟨Z1027,(R Z6610 u95 95),Z1027,Z1027⟩,Z2175,Z3158,(R Z4901 u72 72)⟩,⟨⟨(R u23 Z1166 23),(R (R Z7487 u64 64) u128 128),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u45 Z2337 45),Z3522,(R Z5165 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18357 ok18357)
