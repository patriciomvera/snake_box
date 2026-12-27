import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s29548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 1153024870511509552) (lf 57349)) (node (lf 6715398561535624495238) (lf 9371702673355143708688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8389140541) (lf 918829993038299180) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 8560117987306438590472) (lf 2056395) (lf 2056395))) (node (node (lf 92919001325703) (lf 3482023) (lf 140753864458300) (lf 92919001325703)) (node (lf 26941055131661) (lf 918821195602968600) (lf 26941055131661) (lf 26941055131661)) (node (lf 1153027620231151792) (lf 7379562420672666271798) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369543845) (lf 855780690384781324) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973581) (lf 878301993499017246) (lf 1140973581) (lf 1140973581)) (node (lf 105015105872015) (lf 8265096191712208519192) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893214411) (lf 1008922878454530132) (lf 13893214411) (lf 13893214411)) (node (lf 140203773452495) (lf 1098968478964285460) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119307280490633) (lf 112163609403464) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680295) (lf 1144026466142371870) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 134155989573736) (lf 1990867) (lf 1990867)) (node (lf 1711436586065559612) (lf 8781587017975575740452) (lf 1711436586065559612) (lf 1711436586065559612)))) (node (node (node (lf 1335435) (lf 3359031) (lf 1153051258790969392) (lf 1335435)) (node (lf 31339370061861) (lf 8264925050528321617936) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216672799) (lf 7600923344060025405484) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 8781587002582412951560) (lf 1843423) (lf 1843423))) (node (node (lf 1138699) (lf 3473789) (lf 1099005866386718800) (lf 1138699)) (node (lf 59926403915789) (lf 9371702677753190219800) (lf 59926403915789) (lf 59926403915789)) (node (lf 125907571875973) (lf 112162400862262) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121032777) (lf 936852081955274764) (lf 8121032777) (lf 8121032777))) (node (node (lf 5435957257) (lf 112163273637928) (lf 5435957257) (lf 5435957257)) (node (lf 3288719377) (lf 7822176178857304195102) (lf 3288719377) (lf 3288719377)) (node (lf 1062970472097464516) (lf 123153624793184) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315726417) (lf 140753864130580) (lf 7315726417) (lf 7315726417))) (node (node (lf 4228112399) (lf 1144027565989544014) (lf 4228112399) (lf 4228112399)) (node (lf 7010591510958326464662) (lf 7379472340983537303592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 6051171642093026263048) (lf 974871) (lf 974871)) (node (lf 9445881521099197104318) (lf 1153018272770555942) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 8707709980683172020280) (lf 13221568645)) (node (lf 101716168335497) (lf 7822284257551779889168) (lf 101716168335497) (lf 101716168335497)) (node (lf 17114325175) (lf 1144026467081895980) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 1062927584632881164) (lf 1892581) (lf 1892581))) (node (node (lf 43432789811215) (lf 819734301515366416) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433647) (lf 7084369463003828371480) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 954875284074168384) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 134156257165324) (lf 7449960491) (lf 7449960491))) (node (node (lf 46730922074131) (lf 94568939749420) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318390276241) (lf 7084333437505344225310) (lf 97318390276241) (lf 97318390276241)) (node (lf 8781650092566125265038) (lf 950367283447365652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443654372) (lf 6789194542823244169252) (lf 16443654372) (lf 16443654372))) (node (node (lf 303139) (lf 6715299469142098378768) (lf 303139) (lf 303139)) (node (lf 4362543129) (lf 7379517376979811090472) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 8781388844198808289288) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 8781713119864653971494) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 1153051259327840312) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 7822347307946563190800) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4362575929) (lf 864786794020339758) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 792724797103849484) (lf 1876069) (lf 1876069))) (node (node (lf 113810124972175) (lf 878307490654584856) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123585039) (lf 7600959361861928157208) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595147913) (lf 927853686846767176) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233612) (lf 1098975075631497230) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10268893319) (lf 1008906383028650038) (lf 10268893319) (lf 10268893319)) (node (lf 3825623077) (lf 7822284265248361283614) (lf 3825623077) (lf 3825623077)) (node (lf 123709085573321) (lf 950367285460631602) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264484952) (lf 1153022670682914852) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1026915284316102818) (lf 918821195066097680) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105565532782744) (lf 1008918477992099880) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564270233) (lf 6789194527430081380360) (lf 14564270233) (lf 14564270233)) (node (lf 3408153) (lf 1153052357899960362) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548875) (lf 3326251) (lf 8560172052492199690288) (lf 548875)) (node (lf 8486322024707295297670) (lf 7379472327789397770256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581245) (lf 783720901215895596) (lf 1581245) (lf 1581245)) (node (lf 8389402717) (lf 1153022668803866632) (lf 8389402717) (lf 8389402717))) (node (node (lf 92918464454789) (lf 3408249) (lf 8781713133058793504830) (lf 92918464454789)) (node (lf 59926403964965) (lf 711652312061558808) (lf 59926403964965) (lf 59926403964965)) (node (lf 1614019) (lf 8265006136212335362102) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1071953475719790604) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 927848736225869854) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010555477762724118670) (lf 1008889887468552216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8634004080183119200394) (lf 123158993502304) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144045712696983758) (lf 1153018271562596372) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 972878684850667668) (lf 116561924350036) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015777091763) (lf 954849990474891294) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544200349672429731860) (lf 140753327874156) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14093884496544902529118) (lf 1153049058962374692) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 1098979476093993010) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 7084369458605781860368) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575607) (lf 864785694777147436) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1099005861554880520) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3408255) (lf 1153051262549065832) (lf 11476787339)) (node (lf 130304007577771) (lf 7379472332187444281368) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412634141899923931268) (lf 1008906380142968886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 140750105313292) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114910844559503) (lf 878297596391964716) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288702993) (lf 9371702681051725103134) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 950357387037261832) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1657385143260479568) (lf 7010510435711887654948) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 999903581552427150) (lf 123156242038880) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9076653869361651826838) (lf 8264916056523206393896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777863) (lf 7674485120582419595272) (lf 1777863) (lf 1777863)) (node (lf 17249059008) (lf 8560118003799113007142) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 882795696851320965) (lf 3457359) (lf 1098982775031578680) (lf 882795696851320965)) (node (lf 128104984289445) (lf 9371810759746200797200) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015642808479) (lf 954857687324721196) (lf 105015642808479) (lf 105015642808479)) (node (lf 1876131) (lf 140747420631052) (lf 1876131) (lf 1876131))) (node (node (lf 81605370651179753903570950) (lf 112163273441296) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 61026184060971) (lf 819738703118647320) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874309) (lf 1144026468424073280) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 17181868044) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408787) (lf 819750800632234030) (lf 14295408787) (lf 14295408787)) (node (lf 864788446912544936) (lf 783713204902936606) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436465225) (lf 1062965521542905892) (lf 5436465225) (lf 5436465225)) (node (lf 16443539668) (lf 8560081973902582349860) (lf 16443539668) (lf 16443539668))) (node (node (lf 1351843) (lf 7600743184681767469072) (lf 1351843) (lf 1351843)) (node (lf 8120639513) (lf 819747499211669544) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 6789149491433807593480) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 6936768498711723900970) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 1153025970828460092) (lf 22541666230281)) (node (lf 10994736874783114616866) (lf 954842293893496848) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 106115691421881) (lf 8265042160611307880494) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315693637) (lf 1062940778772611084) (lf 7315693637) (lf 7315693637))) (node (node (lf 113811198697611) (lf 89620399194136) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403519221931) (lf 900803496679899160) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906181) (lf 112163608821832) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 1153022669206519822) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282224791) (lf 112163072270400) (lf 12282224791) (lf 12282224791)) (node (lf 3422855189) (lf 918844285750149150) (lf 3422855189) (lf 3422855189)) (node (lf 114912724066449) (lf 950367285863284792) (lf 114912724066449) (lf 114912724066449)) (node (lf 13872496543862660726840) (lf 8560136017098110894116) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 30239724216359) (lf 711647914015047696) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685041835) (lf 927833890268758056) (lf 12685041835) (lf 12685041835)) (node (lf 1007709) (lf 7674638242969750470664) (lf 1007709) (lf 1007709)) (node (lf 3211553) (lf 6936804530807277813808) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 8707800048277673082928) (lf 1204357)) (node (lf 22542605918217) (lf 8264916043329066860560) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356211759) (lf 918834391084875820) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 1153024867827154952) (lf 1843421) (lf 1843421))) (node (node (lf 110512261177481) (lf 3506553) (lf 1098992671441682500) (lf 110512261177481)) (node (lf 33538393350181) (lf 6420223625954293252120) (lf 33538393350181) (lf 33538393350181)) (node (lf 55531042054213) (lf 918844287360761910) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257863) (lf 140749434142732) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398543) (lf 107212987891742) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959233624260750) (lf 1143997876692516888) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 139651667968120) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712428351662) (lf 1153022669609173012) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14832607381) (lf 13691805816) (lf 14832607381) (lf 14832607381)) (node (lf 105015777091751) (lf 1008893186271871006) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 738665108095467528) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358985975) (lf 1099009161968861220) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 1098992670233722930) (lf 4630585349)) (node (lf 57727649128457) (lf 7822239221555506102288) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372719) (lf 900814491527741484) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976714764496) (lf 1153051256106614792) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 1153052362329145452) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 8264916047727113371672) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302198343) (lf 918844288031850560) (lf 5302198343) (lf 5302198343)) (node (lf 128108541542568) (lf 134153572483084) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 936845489248256136) (lf 112161730093100) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 91880723694654925561987088) (lf 7379472335485979164702) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405666967751) (lf 116009482878988) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 8707610890496253411364) (lf 1990771) (lf 1990771))) (node (node (lf 4362330129) (lf 1144037461594194016) (lf 4362330129) (lf 4362330129)) (node (lf 3825655849) (lf 6715398561528040243240) (lf 3825655849) (lf 3825655849)) (node (lf 2023635) (lf 7674512142180183867400) (lf 2023635) (lf 2023635)) (node (lf 17248813248) (lf 8560136018197622521894) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 8560226100085774745656) (lf 2617368583)) (node (lf 101716705222793) (lf 900799098364952592) (lf 101716705222793) (lf 101716705222793)) (node (lf 9371810785588483047582) (lf 94566322470956) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892515) (lf 828752495148040204) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723245044522893318) (lf 89619862355984) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 918839887300919320) (lf 34637904994319) (lf 34637904994319)) (node (lf 99135754527527676485877828) (lf 9371873836529263165504) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846250155) (lf 6936714440123032567822) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295408773) (lf 112163273687086) (lf 14295408773) (lf 14295408773)) (node (lf 864788446778294416) (lf 7600878300367170224158) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436465169) (lf 134154579951658) (lf 5436465169) (lf 5436465169)) (node (lf 7986896951) (lf 1098976176619536420) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351717) (lf 684626316519211024) (lf 1351717) (lf 1351717)) (node (lf 106115288719529) (lf 7822284270745919422504) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901705) (lf 8707610875103090622472) (lf 8120901705) (lf 8120901705)) (node (lf 3195149) (lf 8707691958588081111082) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 1153035866433257532) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 1008885489690476560) (lf 11745468587) (lf 11745468587)) (node (lf 141300197744825) (lf 8265069182209072152622) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 846770192460890124) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 1144003925751349272) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 1008918476918358040) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035209) (lf 1008916275747618888) (lf 128107132035209) (lf 128107132035209)) (node (lf 8523735119) (lf 8707745986390446866446) (lf 8523735119) (lf 8523735119))) (node (node (lf 1677910025) (lf 1008911880586788928) (lf 1677910025) (lf 1677910025)) (node (lf 4093943829) (lf 900806794946347038) (lf 4093943829) (lf 4093943829)) (node (lf 941365585509941392) (lf 134154580066360) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389615731) (lf 7674701308757696561188) (lf 8389615731) (lf 8389615731))) (node (node (lf 88859811084653856798556166) (lf 6420223621556246741008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16845889707) (lf 1008898683561574440) (lf 16845889707) (lf 16845889707)) (node (lf 1827037) (lf 1153018270757289992) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 8707691961886615994416) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1099005864239235120) (lf 1204359)) (node (lf 57727649128487) (lf 6715398548333900709904) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956079) (lf 819749698503360556) (lf 69823350956079) (lf 69823350956079)) (node (lf 794719) (lf 7674728314962298044424) (lf 794719) (lf 794719))) (node (node (lf 7379454313395251101828) (lf 3375485) (lf 1099008064604700740) (lf 7379454313395251101828)) (node (lf 59927477755949) (lf 918826693161189400) (lf 59927477755949) (lf 59927477755949)) (node (lf 97926681115941660810297348) (lf 927853685638807606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 134152767078412) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473613) (lf 1144021518340046878) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622121) (lf 6715371534432717832222) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132676) (lf 1008922872817385556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976881) (lf 1153049057888632852) (lf 7449976881) (lf 7449976881))) (node (node (lf 1802428) (lf 954876383787122766) (lf 1802428) (lf 1802428)) (node (lf 105015642841255) (lf 1144001175227432990) (lf 105015642841255) (lf 105015642841255)) (node (lf 778329) (lf 882780298318807048) (lf 778329) (lf 778329)) (node (lf 141304358953151) (lf 6789194543922755797030) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 1153052358436831282) (lf 2483200005)) (node (lf 128104447402149) (lf 9371765723749927010320) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200686117039) (lf 954875282731991084) (lf 140200686117039) (lf 140200686117039)) (node (lf 843877) (lf 792711602964119564) (lf 843877) (lf 843877))) (node (node (lf 1206988890263601156) (lf 878288798419763216) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1062946280693907620) (lf 7084333434206809341976) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893165191) (lf 900825486644019264) (lf 13893165191) (lf 13893165191)) (node (lf 128108407095464) (lf 140751447654412) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10134659219) (lf 954870334929666092) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 8264916051025648255006) (lf 106114751783081) (lf 106114751783081)) (node (lf 131405532684431) (lf 17181597708) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 6936741473815424745508) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509764625) (lf 5829855753602429288464) (lf 6509764625) (lf 6509764625)) (node (lf 31339772715033) (lf 783718702192640040) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826967) (lf 6936714436824497684488) (lf 1826967) (lf 1826967)) (node (lf 3252619) (lf 1153025969352065062) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 1099005864776106040) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 1008918476381487120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356228145) (lf 8264961095818015064110) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 1044925280483049484) (lf 1990851) (lf 1990851))) (node (node (lf 87420906365063) (lf 774708756306296856) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123585067) (lf 864774699392434200) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595147973) (lf 1008911877701107776) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389501029) (lf 8781388847497343172622) (lf 8389501029) (lf 8389501029))) (node (node (lf 3691192343) (lf 107214061666350) (lf 3691192343) (lf 3691192343)) (node (lf 16308953267) (lf 9371765731446508404766) (lf 16308953267) (lf 16308953267)) (node (lf 6510223377) (lf 134154580000816) (lf 6510223377) (lf 6510223377)) (node (lf 17114783975) (lf 8560118002699601379364) (lf 17114783975) (lf 17114783975))) (node (node (lf 95119098552453) (lf 6420178585559972954128) (lf 95119098552453) (lf 95119098552453)) (node (lf 105565532897448) (lf 9371810772940340330536) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368585) (lf 7010528434717234380808) (lf 14564368585) (lf 14564368585)) (node (lf 3162383) (lf 1098982774092054570) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014209030) (lf 3375473) (lf 8781713131959281877052) (lf 79791760605869320014209030)) (node (lf 8633859947400709554314) (lf 6198817661073102192664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 141300197728433) (lf 1008901982364893230) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676933) (lf 140748897206284) (lf 15906676933) (lf 15906676933))) (node (node (lf 7600842271574581174406) (lf 878296495940796446) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 7822347312344609701912) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 1008919579919646798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110621361574202983892762670) (lf 8781713106670514438158) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 84628054252196339615170568) (lf 105564056027200) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1499191) (lf 954875281792466974) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 140752455172156) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 8707745998485074772004) (lf 2056435) (lf 2056435))) (node (node (lf 96218610196615) (lf 918826692624318480) (lf 96218610196615) (lf 96218610196615)) (node (lf 137451705696426) (lf 1144006672785539112) (lf 137451705696426) (lf 137451705696426)) (node (lf 1827019) (lf 6936804508817045258248) (lf 1827019) (lf 1827019)) (node (lf 3211559) (lf 7231970450385677025328) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 1098982774494707760) (lf 90117)) (node (lf 8486322024707362447522) (lf 6420241635954756255760) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 68723839311917) (lf 7600842279266732589100) (lf 68723839311917) (lf 68723839311917)) (node (lf 1126021967398977738) (lf 8707691939896383438856) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 110511187370119) (lf 3506545) (lf 8560226103384309628990) (lf 110511187370119)) (node (lf 59926672416811) (lf 7600770210677578252312) (lf 59926672416811) (lf 59926672416811)) (node (lf 1153027620231119024) (lf 918839889314185270) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9003074085041038983332) (lf 882802288551657484) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26939175854093) (lf 864780749256523806) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458746023) (lf 954846691940007960) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 116561923735636) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 1153011674492731412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 119309428007061) (lf 1008916280780783688) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855638) (lf 927828392710619166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 140753058463827) (lf 1728659) (lf 1728659)) (node (lf 14020088513050138345532) (lf 1098992669294198820) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597579) (lf 3408183) (lf 1099009162774167600) (lf 1597579)) (node (lf 26940786647049) (lf 783705508053106704) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216607263) (lf 7822284272944942678060) (lf 69823216607263) (lf 69823216607263)) (node (lf 1827023) (lf 1098992667415150600) (lf 1827023) (lf 1827023))) (node (node (lf 1006739467) (lf 3506557) (lf 1153049061915164752) (lf 1006739467)) (node (lf 59927477723149) (lf 6420241640352802766872) (lf 59927477723149) (lf 59927477723149)) (node (lf 117111747289221) (lf 1144026467752984630) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032745) (lf 1044938474622779404) (lf 8121032745) (lf 8121032745))) (node (node (lf 44533509398537) (lf 92369916461096) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605737) (lf 8264898036627138740254) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062970472298815684) (lf 1144037459111116896) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7315726385) (lf 6494001601647080685604) (lf 7315726385) (lf 7315726385))) (node (node (lf 122056462221454) (lf 1144027568137027662) (lf 122056462221454) (lf 122056462221454)) (node (lf 9076653869361651925158) (lf 918828893258219560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038938879508502) (lf 6493893499862860808200) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9408965512754617893054) (lf 8707664934791293583398) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 1098981675519934520) (lf 11074183301)) (node (lf 128105521160359) (lf 8265006115321614434320) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819226783) (lf 927836089560449068) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 134149948162060) (lf 1925349) (lf 1925349))) (node (node (lf 43433863553039) (lf 864780748316999696) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189349415) (lf 918834389742698520) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259987013) (lf 1008918479602712640) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 140753326931980) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704425491) (lf 107213927448620) (lf 5704425491) (lf 5704425491)) (node (lf 106114751766673) (lf 918829992098775070) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092016033906830) (lf 1044951121959649300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443654356) (lf 6936768495413189017636) (lf 16443654356) (lf 16443654356))) (node (node (lf 319523) (lf 7084234350616960499728) (lf 319523) (lf 319523)) (node (lf 8120705081) (lf 918834390816440360) (lf 8120705081) (lf 8120705081)) (node (lf 6510288981) (lf 1153011673687425032) (lf 6510288981) (lf 6510288981)) (node (lf 3547567) (lf 1153051258119880742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 1153052358839484472) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 927820696129224720) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4362575921) (lf 864786794288775214) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 846767993437601804) (lf 7315726437) (lf 7315726437))) (node (node (lf 113811198713999) (lf 112163273506840) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510375) (lf 7822320290746845429784) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013061) (lf 954875284611039304) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307833233580) (lf 1153018271159943182) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12282175639) (lf 1008913531129298998) (lf 12282175639) (lf 12282175639)) (node (lf 3825623061) (lf 8265006123018195828766) (lf 3825623061) (lf 3825623061)) (node (lf 114912858284177) (lf 1044951123972915250) (lf 114912858284177) (lf 114912858284177)) (node (lf 1693419988264484920) (lf 7010609514903689986084) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 8412490009117514285188) (lf 7600770206279531741200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819341491) (lf 112161461305384) (lf 12819341491) (lf 12819341491)) (node (lf 778333) (lf 6936768480020026228744) (lf 778333) (lf 778333)) (node (lf 3473689) (lf 140753864310826) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 8707746005082144538672) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 918828891647606800) (lf 1384489) (lf 1384489)) (node (lf 1548461) (lf 783720901484331052) (lf 1548461) (lf 1548461)) (node (lf 8389369941) (lf 7231970428395444469768) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261111941) (lf 3424633) (lf 1153051259730493502) (lf 110512261111941)) (node (lf 33538124898317) (lf 711652312329994264) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630403) (lf 864791192066850870) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 134152230141964) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 954870333990141982) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715651750) (lf 1008889887736987672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 123158993535072) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983726) (lf 1098976175545794580) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7969822186296669536392) (lf 123158994116704) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107957927) (lf 954849990743326750) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544182333624451366932) (lf 17181868243) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 14093884496544902398014) (lf 8781713118765142343716) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1153022671622438962) (lf 1089541)) (node (lf 57727112224777) (lf 7379517363785671557136) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575599) (lf 9371810775139363586092) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 1153049057083326472) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3441023) (lf 1153052362060709992) (lf 13624270987)) (node (lf 103915460059301) (lf 918828892184477720) (lf 103915460059301) (lf 103915460059301)) (node (lf 8412670170696942895236) (lf 1008906380411404342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608430249) (lf 134153169780748) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114910844559497) (lf 819749701120606252) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477609) (lf 6420241643651337650206) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 950360685572194312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657385143260282928) (lf 7231871364596804927524) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2080579601) (lf 123158389522528) (lf 2080579601) (lf 2080579601)) (node (lf 9076653868811560468630) (lf 774711502937882664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 8559928836122088685576) (lf 2023641) (lf 2023641)) (node (lf 141304291655872) (lf 8707691956389057855526) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1105927) (lf 3490127) (lf 1153025970560024632) (lf 1105927)) (node (lf 101716168319113) (lf 918844284810625040) (lf 101716168319113) (lf 101716168319113)) (node (lf 140200551833775) (lf 1008900882584829996) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925351) (lf 747687700647411724) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 927848735286345744) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 819738703387082776) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535120437257) (lf 7822347334334842257472) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 8707529813608332689422) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876933) (lf 878301994572759086) (lf 10268876933) (lf 10268876933)) (node (lf 797232803100295312) (lf 7084369466302363254814) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523123217) (lf 140751649669156) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023543) (lf 8707655926492527198244) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 7822104113566684741648) (lf 1368227) (lf 1368227)) (node (lf 35737953443865) (lf 819747499480105000) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 7010510420318724866056) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 8707655929791062081578) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 1153029269363392572) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 954842294161932304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691421873) (lf 900815591307804718) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693605) (lf 140748628738060) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955783) (lf 107212585238552) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015240155303) (lf 9371846792941266337816) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502109321) (lf 1144026468960944200) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307430383788) (lf 1098981672701362190) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12282159239) (lf 112163273834560) (lf 12282159239) (lf 12282159239)) (node (lf 4094107685) (lf 7600959365160463040542) (lf 4094107685) (lf 4094107685)) (node (lf 123709085556881) (lf 1044951124375568440) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419987324829752) (lf 8707709969688055742500) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 30239724199943) (lf 711647914283483152) (lf 30239724199943) (lf 30239724199943)) (node (lf 16845873331) (lf 8265096200508301541416) (lf 16845873331) (lf 16845873331)) (node (lf 680011) (lf 8560081958509419560968) (lf 680011) (lf 680011)) (node (lf 3244321) (lf 7010591507102250238000) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 8781587024572645507120) (lf 1335429)) (node (lf 57727112241189) (lf 774698308798349328) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356211743) (lf 7600878308063751618604) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832804045) (lf 7674701293364533772296) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261243017) (lf 3539321) (lf 1153035866970128452) (lf 110512261243017)) (node (lf 26941055082509) (lf 6715371531134182948888) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734143692805) (lf 7822320307239519846454) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257831) (lf 846777889042399244) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140957193) (lf 89620801880094) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 1143997876692549656) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 139651667968124) (lf 130306155323589) (lf 130306155323589)) (node (lf 9372022478413690945710) (lf 1098981673104015380) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1540244) (lf 13691805820) (lf 1540244) (lf 1540244)) (node (lf 135802505339063) (lf 9371954882630858309662) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406084) (lf 792708304429219848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304358985967) (lf 1153052357497307172) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 8781713126461723738162) (lf 1409392645)) (node (lf 57728185999369) (lf 8264961079325340647440) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691372703) (lf 900814491796176940) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564942040) (lf 1153052355618258952) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1206973497100812292) (lf 734170311808974864) (lf 140753864851564) (lf 1206973497100812292)) (node (lf 130304812916909) (lf 774702706844860440) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893181639) (lf 7600959383852160712768) (lf 13893181639) (lf 13893181639)) (node (lf 1049465172316979368) (lf 140750642249740) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114361021636750) (lf 112163273670700) (lf 114361021636750) (lf 114361021636750)) (node (lf 97318524526761) (lf 918828892587130910) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858267791) (lf 116010825220108) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 1153012775078117412) (lf 16577896691) (lf 16577896691))) (node (node (lf 6509813777) (lf 1144037463741677664) (lf 6509813777) (lf 6509813777)) (node (lf 3825655833) (lf 7084333443002902364200) (lf 3825655833) (lf 3825655833)) (node (lf 1728663) (lf 6125057697579801018376) (lf 1728663) (lf 1728663)) (node (lf 3162371) (lf 8707709970787567370278) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3473749) (lf 8707800052675719594040) (lf 9597689991)) (node (lf 128105521225897) (lf 900799098633388048) (lf 128105521225897) (lf 128105521225897)) (node (lf 1581121) (lf 1144008871808794668) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 846766893925957644) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 1144003925214478352) (lf 87420906365067) (lf 87420906365067)) (node (lf 34637770743847) (lf 7600923333064909127704) (lf 34637770743847) (lf 34637770743847)) (node (lf 99135754527527676485877768) (lf 8265096213702441074752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 7010501416418004992014) (lf 15772246187) (lf 15772246187))) (node (node (lf 954846693886673028) (lf 927848737299611694) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 140752455024682) (lf 6510223433) (lf 6510223433)) (node (lf 8523800631) (lf 1153019372147982372) (lf 8523800631) (lf 8523800631))) (node (node (lf 3020234789) (lf 9371630615761105649680) (lf 3020234789) (lf 3020234789)) (node (lf 106115288719513) (lf 8265006128515753967656) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 1153012773199069192) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 1153022671085568042) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 8707908141265799938108) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 9371954874934276915216) (lf 11611234443) (lf 11611234443)) (node (lf 141300197744817) (lf 927837189072076846) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 1044928579017981964) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600770206283894702214) (lf 1144021517937393688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458762415) (lf 112160387563544) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262142083443769540) (lf 1008916276016054344) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735087) (lf 8560226076996030562318) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677893641) (lf 1008913531800387648) (lf 1677893641) (lf 1677893641)) (node (lf 1387141674337452068) (lf 900806795214782494) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1008921229322190992) (lf 134152767397944) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114816755) (lf 8707718976887310499876) (lf 17114816755) (lf 17114816755))) (node (node (lf 88859811120682653817520134) (lf 6715371526736136437776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16845791403) (lf 1008898683830009896) (lf 16845791403) (lf 16845791403)) (node (lf 1810643) (lf 6789203534629336137736) (lf 1810643) (lf 1810643)) (node (lf 3309861) (lf 1098979475959775280) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1153049059767681072) (lf 1335431)) (node (lf 31338833174537) (lf 7084333429808762830864) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956063) (lf 9371765739143089799212) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 8707745983091911983112) (lf 778319) (lf 778319))) (node (node (lf 7379454317793297612932) (lf 3391869) (lf 1153051260133146692) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 7822176175558769311768) (lf 59926672416781) (lf 59926672416781)) (node (lf 11953940565910645915652) (lf 954875283403079734) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 140749836845068) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957261) (lf 774711505823563816) (lf 5435957261) (lf 5435957261)) (node (lf 26941189333009) (lf 7084306415907579953182) (lf 26941189333009) (lf 26941189333009)) (node (lf 990906280989769924) (lf 1008922873085821012) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449944145) (lf 8781713109969049321492) (lf 7449944145) (lf 7449944145))) (node (node (lf 14765490324) (lf 1008919579315667022) (lf 14765490324) (lf 14765490324)) (node (lf 135801968418983) (lf 6420241649148895789096) (lf 135801968418983) (lf 135801968418983)) (node (lf 974937) (lf 936823494652559368) (lf 974937) (lf 974937)) (node (lf 141304358887615) (lf 7010555472807673069606) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 140753864376370) (lf 4630814725)) (node (lf 101716705222823) (lf 7379562399781945344016) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200686117023) (lf 1008918478260535340) (lf 140200686117023) (lf 140200686117023)) (node (lf 876645) (lf 828740400519954444) (lf 876645) (lf 876645))) (node (node (lf 1206988890464952324) (lf 783715955024183312) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1062952877965025450) (lf 7379481339386699038744) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15503777927) (lf 900825486912454720) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 1062977062656868364) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 1008900885470511148) (lf 12013707411) (lf 12013707411)) (node (lf 97318524493969) (lf 774706005379743774) (lf 97318524493969) (lf 97318524493969)) (node (lf 8781650092566125297862) (lf 17181696012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 8560054952304818077732) (lf 16846315699) (lf 16846315699))) (node (node (lf 6510092313) (lf 6198790635077291409424) (lf 6510092313) (lf 6510092313)) (node (lf 66524279136297) (lf 783718702461075496) (lf 66524279136297) (lf 66524279136297)) (node (lf 1630359) (lf 7231862342004387381256) (lf 1630359) (lf 1630359)) (node (lf 3285391) (lf 8707745999584586399782) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 1153049060304551992) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 112159850692624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362592313) (lf 918839888777314350) (lf 4362592313) (lf 4362592313)) (node (lf 1990819) (lf 1062939679260966924) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387271) (lf 878296495538143256) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810447) (lf 864774699660869656) (lf 61026049810447) (lf 61026049810447)) (node (lf 110514274869385) (lf 1008911877969543232) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389500973) (lf 1153011674090078222) (lf 8389500973) (lf 8389500973))) (node (node (lf 3691241495) (lf 1144009973803499566) (lf 3691241495) (lf 3691241495)) (node (lf 16308920467) (lf 7379562407478526738462) (lf 16308920467) (lf 16308920467)) (node (lf 114912858317001) (lf 134152230527024) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783927) (lf 8707691955289546227748) (lf 17114783927) (lf 17114783927))) (node (node (lf 125905692598437) (lf 6715326490739862650896) (lf 125905692598437) (lf 125905692598437)) (node (lf 105565532897432) (lf 918844286421237800) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564368537) (lf 7674611221371986198536) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 1153029268155433002) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014209028) (lf 3408241) (lf 1099008064067829820) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 141300197695665) (lf 9371954891426951331886) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 801737494051029004) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600842271574514024582) (lf 783715955963707422) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384971431) (lf 927825094175735832) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769480) (lf 113263388852302) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773485263) (lf 1099008060980822030) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84122774184073) (lf 107215269625920) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638441930803) (lf 1008918477321011230) (lf 34638441930803) (lf 34638441930803)) (node (lf 696403) (lf 134154580115518) (lf 696403) (lf 696403)) (node (lf 2056427) (lf 8781532974780047196196) (lf 2056427) (lf 2056427))) (node (node (lf 100616656707719) (lf 8264898028930557345808) (lf 100616656707719) (lf 100616656707719)) (node (lf 137451571396778) (lf 6715398563727063498796) (lf 137451571396778) (lf 137451571396778)) (node (lf 2056415) (lf 7010591485112017682440) (lf 2056415) (lf 2056415)) (node (lf 3227943) (lf 8560136023695180660784) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 1153025970023153712) (lf 90119)) (node (lf 8486285992611741450374) (lf 6715389541134645952528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8389107757) (lf 7822203208151649861676) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 8781478916191355863048) (lf 1810525) (lf 1810525))) (node (node (lf 110512261111943) (lf 3252619) (lf 1099005865178759230) (lf 110512261111943)) (node (lf 33538124898341) (lf 7822131139562495524888) (lf 33538124898341) (lf 33538124898341)) (node (lf 1153027620096901296) (lf 7600923349557583544374) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892455) (lf 936845484885409804) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384938639) (lf 954846692208443416) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 116561923768404) (lf 13758980235) (lf 13758980235)) (node (lf 131407143362735) (lf 1153014973027663892) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 828746454143238280) (lf 113263389466702) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104703966975552176150) (lf 927828392979054622) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1744981) (lf 134156258009196) (lf 1744981) (lf 1744981)) (node (lf 1711436585126035516) (lf 1153035864822644772) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1153052358302613552) (lf 1335443)) (node (lf 57727649128485) (lf 783705508321542160) (lf 57727649128485) (lf 57727649128485)) (node (lf 11732696719620923899950) (lf 8265006130714777223212) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 2089183) (lf 1153035862943596552) (lf 2089183) (lf 2089183))) (node (node (lf 2885787659) (lf 3359103) (lf 1099008065410007120) (lf 2885787659)) (node (lf 97318390292645) (lf 6715389545532692463640) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172896167502018) (lf 8265096208204882935862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047028777) (lf 1062952873400696844) (lf 7047028777) (lf 7047028777))) (node (node (lf 97316511015049) (lf 107213658980392) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288703017) (lf 756691606870229022) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 1144037459111149664) (lf 1695823) (lf 1695823)) (node (lf 7315529777) (lf 6789149506826970382372) (lf 7315529777) (lf 7315529777))) (node (node (lf 122058542669974) (lf 1008922877850550356) (lf 122058542669974) (lf 122058542669974)) (node (lf 9076653869361651925142) (lf 7600833269868454576168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 6789041405042750504968) (lf 1777875) (lf 1777875)) (node (lf 141304358772929) (lf 6936804525309719674918) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1153024871048380472) (lf 13221666949)) (node (lf 101716705222821) (lf 864770301345923088) (lf 101716705222821) (lf 101716705222821)) (node (lf 17114325167) (lf 8265096202707324796972) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 140747017928716) (lf 1990885) (lf 1990885))) (node (node (lf 43432789794827) (lf 878307490117713936) (lf 43432789794827) (lf 43432789794827)) (node (lf 34637904994347) (lf 7822239225953552613400) (lf 34637904994347) (lf 34637904994347)) (node (lf 40136939708425) (lf 112163071918144) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 134156391399436) (lf 16846266603) (lf 16846266603))) (node (node (lf 5704458261) (lf 1144008874291871788) (lf 5704458261) (lf 5704458261)) (node (lf 106114751733905) (lf 8264925058224903012382) (lf 106114751733905) (lf 106114751733905)) (node (lf 1712209) (lf 1062965520469164052) (lf 1712209) (lf 1712209)) (node (lf 134706416615636) (lf 7231916400593078714404) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 352291) (lf 7379382255796850196496) (lf 352291) (lf 352291)) (node (lf 3825541145) (lf 7822239234749645635624) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 6272640657369000624136) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 140753864278054) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 140753864425528) (lf 7305658333200028598407)) (node (lf 1400875) (lf 927820696397660176) (lf 1400875) (lf 1400875)) (node (lf 4362543153) (lf 9371810776238875213870) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 855775192826560524) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 927848735823216664) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155307) (lf 8265042148516679974936) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107132035269) (lf 1008918480139583560) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 1098976175143141390) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 100066497888310) (lf 10671546515) (lf 10671546515)) (node (lf 4094058533) (lf 864777997927317534) (lf 4094058533) (lf 4094058533)) (node (lf 123709085573265) (lf 1062965522482430002) (lf 123709085573265) (lf 123709085573265)) (node (lf 1693419988264353848) (lf 7231970443788607258660) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1026913085091496068) (lf 7822131135164449013776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12819341483) (lf 112161461338152) (lf 12819341483) (lf 12819341483)) (node (lf 761939) (lf 7010555456314998652936) (lf 761939) (lf 761939)) (node (lf 3490073) (lf 7231925414389403238448) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1098986073029640240) (lf 1106053)) (node (lf 26940786663461) (lf 7600833256674315042832) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559213) (lf 9371729710346070769708) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 7674692286165279014920) (lf 15101305045) (lf 15101305045))) (node (node (lf 92919001391241) (lf 3449251) (lf 1153052359242137662) (lf 92919001391241)) (node (lf 59927477723179) (lf 9371657641756916432920) (lf 59927477723179) (lf 59927477723179)) (node (lf 1663171) (lf 864791192335286326) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 140749299908620) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473615) (lf 1008895937332641822) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 9371954879332323426328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 1144037464345657440) (lf 130306155323595) (lf 130306155323595)) (node (lf 1076488969238724782) (lf 1153019371074240532) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 972878684850667656) (lf 13691191331) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107957911) (lf 9371900839435329765406) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771093) (lf 17181868255) (lf 134704738771093) (lf 134704738771093)) (node (lf 14093884496544365527102) (lf 1099008062457217060) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1098981675117281330) (lf 872488965)) (node (lf 31339370061833) (lf 918834389205827600) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575583) (lf 918844286689673260) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441489) (lf 8781713103371979554824) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624500363) (lf 3473791) (lf 140753864818792) (lf 13624500363)) (node (lf 130303739125925) (lf 7600833261072361553944) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670172895966150788) (lf 9371954895824997842998) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474212521) (lf 140750239547404) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96766755192968) (lf 864785697394393132) (lf 96766755192968) (lf 96766755192968)) (node (lf 3288670225) (lf 6715389548831227346974) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 950373879711924232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657385142991847472) (lf 7674593222366639472676) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 4362330137) (lf 123156242071648) (lf 4362330137) (lf 4362330137)) (node (lf 1515577) (lf 774711503206318120) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 1098956383530893320) (lf 1777815) (lf 1777815)) (node (lf 141304291655872) (lf 1098979475288686630) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1098986073566511160) (lf 1006706695)) (node (lf 128105521160357) (lf 7822320286348798918672) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200551833759) (lf 1008900882853265452) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990887) (lf 765702099425329164) (lf 1990887) (lf 1990887))) (node (node (lf 81605370723245044590043146) (lf 1008913528579162128) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 26941189316623) (lf 9371765728147973521432) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 8265069192104676802624) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1098959682468478990) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295441557) (lf 878307492130979886) (lf 14295441557) (lf 14295441557)) (node (lf 864788446912544912) (lf 7379517371482252951582) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223439) (lf 140752454975524) (lf 6510223439) (lf 6510223439)) (node (lf 8523817079) (lf 1098975077107892260) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400995) (lf 8264825971336519286800) (lf 1400995) (lf 1400995)) (node (lf 66524816023577) (lf 9371765736944066543656) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 7674593206973476683784) (lf 8120967257) (lf 8120967257)) (node (lf 3326217) (lf 1153018273038991402) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 8707800054874742849596) (lf 40134926016521)) (node (lf 10994736873683535806474) (lf 9371900831738748370960) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 141300197744829) (lf 954875282866208814) (lf 141300197744829) (lf 141300197744829)) (node (lf 6778560549) (lf 792726996127137804) (lf 6778560549) (lf 6778560549))) (node (node (lf 113811198697607) (lf 89620399226904) (lf 113811198697607) (lf 113811198697607)) (node (lf 97318524477583) (lf 927853683625541656) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 8265096218100487585864) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1153024868229808142) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 927848738507571264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094107669) (lf 7822320294045380313118) (lf 4094107669) (lf 4094107669)) (node (lf 123709085524113) (lf 1062965522885083192) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056315) (lf 1098981674177757220) (lf 2056315) (lf 2056315))) (node (node (lf 88858040197222780681601030) (lf 9371657637358869921808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16845873323) (lf 954855488033030184) (lf 16845873323) (lf 16845873323)) (node (lf 1007699) (lf 8707655911099364409352) (lf 1007699) (lf 1007699)) (node (lf 3178789) (lf 7674674293757002055728) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 1098992670099505200) (lf 1597573)) (node (lf 31339370061863) (lf 774698309066784784) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823350956087) (lf 8264961094718503436332) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 1098982771810353160) (lf 1810645) (lf 1810645))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 1099005865581412420) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 7084306412609045069848) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953868501719538221060) (lf 8265042165009354391606) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911047) (lf 1044936275599491084) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175837705) (lf 107212987924510) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622125) (lf 6346436652957855711262) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960662733) (lf 9371954909019137376334) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976937) (lf 1153024868632461332) (lf 7449976937) (lf 7449976937))) (node (node (lf 1802388) (lf 139651668271230) (lf 1802388) (lf 1802388)) (node (lf 101717107859607) (lf 86869741076510) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 828737101985054728) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304358985919) (lf 140753864261668) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 1099008063396741170) (lf 2483134469)) (node (lf 97318121824421) (lf 819734305072136208) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117047) (lf 9371846803936382615596) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564942032) (lf 140753864032264) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887652990688889487364) (lf 878285499884830736) (lf 140753864867950) (lf 9887652990688889487364)) (node (lf 130304812884133) (lf 774702707113295896) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512007) (lf 7822320312737077985344) (lf 13490512007) (lf 13490512007)) (node (lf 1049465172316979368) (lf 1062963868517138444) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114361021636744) (lf 927848737165393964) (lf 114361021636744) (lf 114361021636744)) (node (lf 106114751783085) (lf 7600833264370896437278) (lf 106114751783085) (lf 106114751783085)) (node (lf 131405666967695) (lf 129756532932620) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 6494019616045590200356) (lf 16846332147) (lf 16846332147))) (node (node (lf 6510092319) (lf 13087244408) (lf 6510092319) (lf 6510092319)) (node (lf 8120639543) (lf 7822203205952626606120) (lf 8120639543) (lf 8120639543)) (node (lf 1827015) (lf 6493992579054663139336) (lf 1827015) (lf 1827015)) (node (lf 3187075) (lf 1153024869840420902) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 1098992670636376120) (lf 10134560903)) (node (lf 128104984289417) (lf 927853683088670736) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738356260913) (lf 1144008871808827436) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925315) (lf 882795691481792524) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387275) (lf 734173610880778264) (lf 96216999387275) (lf 96216999387275)) (node (lf 25841409253391) (lf 7822284261949826400280) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135754527527676485861384) (lf 954868682172563520) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 7231862345302922264590) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 1008913530592428078) (lf 1237015) (lf 1237015)) (node (lf 11289920813158002606098) (lf 819742001653530654) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750363153) (lf 950360688256548912) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783987) (lf 6936804524210208047140) (lf 17114783987) (lf 17114783987))) (node (node (lf 6778331173) (lf 6198817656675055681552) (lf 6778331173) (lf 6778331173)) (node (lf 101717107875993) (lf 864783495485456424) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901657) (lf 6494019600652427411464) (lf 8120901657) (lf 8120901657)) (node (lf 3293453) (lf 8707709972986590625834) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 1099005865044541500) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 79173159682064) (lf 15772000427) (lf 15772000427)) (node (lf 106115557171377) (lf 954858786567913518) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241445) (lf 1062942977795899404) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600842263877932630150) (lf 756694358199435294) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 112160387596312) (lf 131403519221903) (lf 131403519221903)) (node (lf 7969930299079227113608) (lf 9371954905720602493000) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449731119) (lf 1098992667817803790) (lf 7449731119) (lf 7449731119))) (node (node (lf 31337759285257) (lf 105564055994432) (lf 31337759285257) (lf 31337759285257)) (node (lf 1387141674337452052) (lf 9371846796239801221150) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1008921229322158224) (lf 1062965523153518652) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114816747) (lf 1153025969217847332) (lf 17114816747) (lf 17114816747))) (node (node (lf 88859811120685952352403462) (lf 7084306408210998558736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 104466222563498) (lf 9371954888128416448552) (lf 104466222563498) (lf 104466222563498)) (node (lf 1810635) (lf 7674647250169005228040) (lf 1810635) (lf 1810635)) (node (lf 3326245) (lf 1153022671488221232) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 8781713125362212110384) (lf 1597575)) (node (lf 57728185999399) (lf 918829991159250960) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638307647519) (lf 7379562415175108132908) (lf 34638307647519) (lf 34638307647519)) (node (lf 1040479) (lf 8560226073697495678984) (lf 1040479) (lf 1040479))) (node (node (lf 7379454317793767399558) (lf 3416479) (lf 140753864523844) (lf 7379454317793767399558)) (node (lf 33538124849165) (lf 8264898033328603856920) (lf 33538124849165) (lf 33538124849165)) (node (lf 117111747322053) (lf 1008918478931623990) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 855787287454646284) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 878296496611885096) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719401) (lf 7379454321087469649950) (lf 3288719401) (lf 3288719401)) (node (lf 1062963875027697860) (lf 9371954912317672259668) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449944113) (lf 1099008061383475220) (lf 7449944113) (lf 7449944113))) (node (node (lf 14765490324) (lf 113262784872526) (lf 14765490324) (lf 14765490324)) (node (lf 105015642742935) (lf 6715389554328785485864) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 1062924286097981448) (lf 974919) (lf 974919)) (node (lf 9445881521099734106334) (lf 8560081975002093977638) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 7010609525898806263864) (lf 10000343173)) (node (lf 97318121824393) (lf 918839886764048400) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819292335) (lf 112161729740844) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 855761998686830604) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 878297594512916496) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674276) (lf 918829991696121880) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8486430125394151096454) (lf 9371846814931498893376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 140753058463756) (lf 7449976939) (lf 7449976939))) (node (node (lf 945853788350218387) (lf 1008913530458210348) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106114751783057) (lf 774706005648179230) (lf 106114751783057) (lf 106114751783057)) (node (lf 8191291231262545068174) (lf 950350790772703252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 8707628904894762926116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6510092305) (lf 6346364587667236257808) (lf 6510092305) (lf 6510092305)) (node (lf 66524279136281) (lf 9371729708147047514152) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023575) (lf 7674584199774221926408) (lf 2023575) (lf 2023575)) (node (lf 3293443) (lf 8560226090190170095654) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 8781713129760258621496) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 112159850725392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4362592305) (lf 7600923345159537033262) (lf 4362592305) (lf 4362592305)) (node (lf 1597603) (lf 1071946878649925644) (lf 1597603) (lf 1597603))) (node (node (lf 113809185431687) (lf 878297595049787416) (lf 113809185431687) (lf 113809185431687)) (node (lf 34637770711055) (lf 9371810764144247308312) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 9371954901322555981888) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788191944845590572) (lf 7674638246268285353998) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893331) (lf 112163273752630) (lf 10268893331) (lf 10268893331)) (node (lf 1089971177395601554) (lf 918839887703572510) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 140749300195376) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 8781478931584518651940) (lf 16577781943) (lf 16577781943))) (node (node (lf 125905424130181) (lf 7084261372214724771856) (lf 125905424130181) (lf 125905424130181)) (node (lf 101717040758936) (lf 900812292504485928) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101272265) (lf 1153014972222357512) (lf 15101272265) (lf 15101272265)) (node (lf 3293455) (lf 1153049059365027882) (lf 3293455) (lf 3293455)))) (node (node (node (lf 84122371432583) (lf 3441009) (lf 1153051259596275772) (lf 84122371432583)) (node (lf 26941055131685) (lf 7084261376612771282968) (lf 26941055131685) (lf 26941055131685)) (node (lf 869299194305118384) (lf 95665834098734) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 828759092217905164) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 878297595452440606) (lf 1187857) (lf 1187857)) (node (lf 131404458746027) (lf 927825094444171288) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560262142083443753096) (lf 113263388885070) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203773485231) (lf 1099009160492466190) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715094462613) (lf 1144019869408149568) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772796967) (lf 112160790216734) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 134154580164676) (lf 1745107) (lf 1745107)) (node (lf 1711436586065690716) (lf 8560226089090658467876) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 127005875364007) (lf 756683910288834576) (lf 127005875364007) (lf 127005875364007)) (node (lf 137451705614506) (lf 7084333445201925619756) (lf 137451705614506) (lf 137451705614506)) (node (lf 1728715) (lf 7231952413996934955016) (lf 1728715) (lf 1728715)) (node (lf 3260711) (lf 8707709976285125509168) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 7674728336952530599984) (lf 155655)) (node (lf 8486322021408760414342) (lf 7084324422609508073488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559213) (lf 8264925065921484406828) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 1098979473275420680) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432581) (lf 3375481) (lf 1153049060707205182) (lf 84122371432581)) (node (lf 24741897609229) (lf 8264852997332330070040) (lf 24741897609229) (lf 24741897609229)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1062946276330831884) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973577) (lf 112163273555998) (lf 1140973577) (lf 1140973577)) (node (lf 131404458745999) (lf 9371900836136794882072) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893197963) (lf 1144030867275890772) (lf 13893197963) (lf 13893197963)) (node (lf 140203773255855) (lf 1098975076034150420) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972861642219094152) (lf 116561924087892) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 93696104730989123407757334) (lf 8265096195010743402526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544200349672429731908) (lf 140753326932051) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2089087) (lf 8707908128071660404772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3162431) (lf 140753864359984) (lf 1597587)) (node (lf 31338833158153) (lf 9371729694952907980816) (lf 31338833158153) (lf 31338833158153)) (node (lf 11732696719070564040734) (lf 864785694508711980) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1826975) (lf 8781695088973470040072) (lf 1826975) (lf 1826975))) (node (node (lf 2885804043) (lf 3383707) (lf 140753864622160) (lf 2885804043)) (node (lf 103915728511147) (lf 7084324427007554584600) (lf 103915728511147) (lf 103915728511147)) (node (lf 7822338331541218279556) (lf 9371900852629469298742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500509225) (lf 1071960072789655564) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697059465) (lf 783720904101576748) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477613) (lf 756691607138664478) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465414) (lf 950340894362599432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7047094321) (lf 6936723459416915230756) (lf 7047094321) (lf 7047094321))) (node (node (lf 122058542669966) (lf 116561319755860) (lf 122058542669966) (lf 122058542669966)) (node (lf 9076626847213796245654) (lf 7822194198753371848744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827033) (lf 7010402333927667777544) (lf 1827033) (lf 1827033)) (node (lf 17249059040) (lf 7010591501604692099110) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 8560145035292481929272) (lf 13221798021)) (node (lf 97318121808009) (lf 864770301614358544) (lf 97318121808009) (lf 97318121808009)) (node (lf 17114325151) (lf 954857687056285740) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 134150350864396) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 900827137522073616) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189349391) (lf 8264961083723387158552) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259986953) (lf 112163071950912) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 140753461166092) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268876947) (lf 1144021519279570988) (lf 10268876947) (lf 10268876947)) (node (lf 7084346957107568115856) (lf 783713204634501150) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53331750412361) (lf 140752454844436) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706416615636) (lf 7674638258362913259556) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 417827) (lf 918817896531165200) (lf 417827) (lf 417827)) (node (lf 8120639529) (lf 8264961092519480180776) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 6494001586253917896712) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 6789194546121779052586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1098982775300014140) (lf 1122313)) (node (lf 10994466657705893576714) (lf 8265096187314162008080) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 11806208975238779568176) (lf 918844286823890990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 1044926379994693644) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955787) (lf 1008913529116033048) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510351) (lf 900803496411463704) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 112163608789064) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833036972) (lf 1098979473678073870) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10671546503) (lf 900827140743299136) (lf 10671546503) (lf 10671546503)) (node (lf 4094058517) (lf 864777998195752990) (lf 4094058517) (lf 4094058517)) (node (lf 123709085556937) (lf 140752455090226) (lf 123709085556937) (lf 123709085556937)) (node (lf 13872496543862660726840) (lf 7674692301558441803812) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1026915284114751620) (lf 8264852992934283558928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16845889725) (lf 1144026466813460520) (lf 16845889725) (lf 16845889725)) (node (lf 761931) (lf 7231916385199915925512) (lf 761931) (lf 761931)) (node (lf 3522841) (lf 1098976177424842800) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 8560226095687728234544) (lf 1138821)) (node (lf 31338833174565) (lf 7822194185559232315408) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 8560136001704948105224) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 3473785) (lf 140753864474686) (lf 110511187435657)) (node (lf 59926403964941) (lf 6346436649659320827928) (lf 59926403964941) (lf 59926403964941)) (node (lf 1613893) (lf 9371810780636921724982) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 134152364376076) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957263) (lf 1008913529518686238) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 83571206193176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 13691224184) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696787118) (lf 1098979474080727060) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 972878684850651272) (lf 13691191363) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802102669491) (lf 1008893186003435550) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206549) (lf 639585914816921608) (lf 134705007206549) (lf 134705007206549)) (node (lf 14093884494345342271550) (lf 1153051257985663012) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 1153024870645727282) (lf 2483101701)) (node (lf 57728186064937) (lf 7600878292670588829712) (lf 57728186064937) (lf 57728186064937)) (node (lf 17114341567) (lf 7822320301741961707564) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005191888) (lf 1099008060578168840) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 111062084075659) (lf 3506559) (lf 1099009166800699500) (lf 111062084075659)) (node (lf 103915728511141) (lf 7822194189957278826520) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 1144014369366966326) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 1062957271447273484) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114358941237384) (lf 878307491996762156) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362477585) (lf 7084324430306089467934) (lf 4362477585) (lf 4362477585)) (node (lf 114912858300559) (lf 1004417075240370184) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657384043480219696) (lf 8560036937906308562980) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 6509813785) (lf 123158389555296) (lf 6509813785) (lf 6509813785)) (node (lf 4362543159) (lf 9371720700947792756776) (lf 4362543159) (lf 4362543159)) (node (lf 1728711) (lf 6493920521460625080328) (lf 1728711) (lf 1728711)) (node (lf 141304291655872) (lf 1153022670817132582) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 1153029269094957112) (lf 2617319431)) (node (lf 128104447385737) (lf 8265042144118633463824) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551768223) (lf 9371954890327439704108) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892547) (lf 792723697592205324) (lf 1892547) (lf 1892547))) (node (node (lf 81605370723245044590043142) (lf 89619862323216) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 61026184060967) (lf 7379562404179991855128) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 927847084676726848) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 6125057700878335901710) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 900827139535339566) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912512144) (lf 918834390145351710) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 53331750412305) (lf 1062965521677123622) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 1153018272636338212) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466531) (lf 684626316250775568) (lf 1466531) (lf 1466531)) (node (lf 66524279021593) (lf 918839888374661160) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288921) (lf 8560036922513145774088) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 6936804527508742930474) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 1098992670904811580) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 1008885489422041104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 106115691389105) (lf 1008918478394753070) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906709733) (lf 828755793682972684) (lf 15906709733) (lf 15906709733))) (node (node (lf 113811198828687) (lf 107212585271320) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221927) (lf 954875281389813784) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668971721) (lf 9371900862525073948744) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927759) (lf 1098982772213006350) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 954868685058244672) (lf 1253401) (lf 1253401)) (node (lf 3825508373) (lf 8265042151815214858270) (lf 3825508373) (lf 3825508373)) (node (lf 1008921229322191048) (lf 134152767299640) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523849851) (lf 1153024869706203172) (lf 8523849851) (lf 8523849851))) (node (node (lf 88859811120685952419553314) (lf 6346436645261274316816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819259563) (lf 954855488301465640) (lf 12819259563) (lf 12819259563)) (node (lf 1007691) (lf 1098975075228844040) (lf 1007691) (lf 1007691)) (node (lf 3195173) (lf 8560118009296671146032) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 8707908134668730171440) (lf 1138823)) (node (lf 26940786663433) (lf 9371720687753653223440) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356146207) (lf 819749698234925100) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810637) (lf 1153025967338799112) (lf 1810637) (lf 1810637))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 8781713136357328388164) (lf 7379382255801213173892)) (node (lf 33538393350157) (lf 7379454317788934766616) (lf 33538393350157) (lf 33538393350157)) (node (lf 11953940559313576148996) (lf 9371846809433940754486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 1062950674377408524) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361882121) (lf 1144003926154002462) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719405) (lf 6420223629252828135454) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 1144027563506499662) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976913) (lf 1098992668220456980) (lf 7449976913) (lf 7449976913))) (node (node (lf 14765490324) (lf 139651668533374) (lf 14765490324) (lf 14765490324)) (node (lf 135802102669479) (lf 1144001175227400222) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 855758700151930888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304358953199) (lf 1153014974235623462) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 1153051258925187122) (lf 4630618117)) (node (lf 101716168335525) (lf 819734305340571664) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691307167) (lf 927853684967718956) (lf 106115691307167) (lf 106115691307167)) (node (lf 1153045214564909264) (lf 738668406630367244) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1206988890464952330) (lf 734173610343907344) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 846773498580123812) (lf 9371720692151699734552) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15503843527) (lf 8265042170506912530496) (lf 15503843527) (lf 15503843527)) (node (lf 128108541313192) (lf 134154377887756) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3422724115) (lf 954857689941966892) (lf 3422724115) (lf 3422724115)) (node (lf 97318524526737) (lf 7822194193255813709854) (lf 97318524526737) (lf 97318524526737)) (node (lf 131405532717199) (lf 16376291340) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 6789167521225479897124) (lf 16443662515) (lf 16443662515))) (node (node (lf 4362280977) (lf 139648916504700) (lf 4362280977) (lf 4362280977)) (node (lf 66524816023607) (lf 8264925063722461151272) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023647) (lf 6789140484234552836104) (lf 2023647) (lf 2023647)) (node (lf 3219847) (lf 1098982773823619110) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 8707908139066776682552) (lf 11208302727)) (node (lf 128105521160329) (lf 954875280852942864) (lf 128105521160329) (lf 128105521160329)) (node (lf 4362592317) (lf 7084369475098456277038) (lf 4362592317) (lf 4362592317)) (node (lf 1925283) (lf 936838887815544844) (lf 1925283) (lf 1925283))) (node (node (lf 113809185431691) (lf 878288798956634136) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026049810471) (lf 8265006119719660945432) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614661) (lf 954868682440998976) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389501035) (lf 7674584203072756809742) (lf 8389501035) (lf 8389501035))) (node (node (lf 2080579607) (lf 95668451377198) (lf 2080579607) (lf 2080579607)) (node (lf 12282388627) (lf 819742001921966110) (lf 12282388627) (lf 12282388627)) (node (lf 5436416017) (lf 134152230428720) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 7674674287159932289060) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274378863047984037892) (lf 6346391609265000529936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288604825) (lf 864783495753891880) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272277) (lf 6789167505832317108232) (lf 15101272277) (lf 15101272277)) (node (lf 3326221) (lf 1153024870108856362) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869319544422404) (lf 3342703) (lf 1153049060572987452) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 1143993478646005776) (lf 11745452171) (lf 11745452171)) (node (lf 141300197728441) (lf 1008901982096457774) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 134151827439628) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600842271574581174410) (lf 774708756708950046) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015105904807) (lf 1144026465739718680) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560226109437932765320) (lf 954876384391102542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438094895) (lf 1099005861957533710) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3825410057) (lf 107215269593152) (lf 3825410057) (lf 3825410057)) (node (lf 1387141674337337364) (lf 927853684028194846) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 1008921229187940496) (lf 140751649865788) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089211) (lf 7674728330355460833316) (lf 2089211) (lf 2089211))) (node (node (lf 100617059377319) (lf 7379454313390888255504) (lf 100617059377319) (lf 100617059377319)) (node (lf 137451705696434) (lf 92367299215400) (lf 137451705696434) (lf 137451705696434)) (node (lf 2056413) (lf 8707664918298619166728) (lf 2056413) (lf 2056413)) (node (lf 3162407) (lf 7010609521500759752752) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3506485) (lf 1099008063262523440) (lf 1204363)) (node (lf 57727112241161) (lf 7822203192758487072784) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672815) (lf 918839888643096620) (lf 69823216672815) (lf 69823216672815)) (node (lf 778271) (lf 8707800026287440527368) (lf 778271) (lf 778271))) (node (node (lf 7379454317793767399556) (lf 3441021) (lf 8781695128555888640080) (lf 7379454317793767399556)) (node (lf 59927477723173) (lf 756688308335345688) (lf 59927477723173) (lf 59927477723173)) (node (lf 125907840344261) (lf 112162400829494) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032807) (lf 882808885621522444) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473609) (lf 900827139132686376) (lf 3288473609) (lf 3288473609)) (node (lf 4362477615) (lf 918826693563842590) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472298815690) (lf 116556555026516) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449747505) (lf 1153051256911921172) (lf 7449747505) (lf 7449747505))) (node (node (lf 1302559) (lf 113262784905294) (lf 1302559) (lf 1302559)) (node (lf 135802505322663) (lf 7084324435803647606824) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 140746615259144) (lf 581655) (lf 581655)) (node (lf 9445881521099733975230) (lf 1098975077242109990) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 8560136028093227171896) (lf 11074084997)) (node (lf 128104984289447) (lf 7600923328666862616592) (lf 128104984289447) (lf 128104984289447)) (node (lf 12819292319) (lf 112161729773612) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 936826793187459084) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603766799) (lf 819734300642795536) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877965025444) (lf 8264925054926368129048) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1646665) (lf 927853686309896256) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1071986461069115404) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 107213927415852) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 9371720695450234617886) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297806) (lf 950360686377500692) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 134706416615636) (lf 1153014974101405732) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1297089471254298640) (lf 6420151563962208682000) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 4362543145) (lf 7084369471799921393704) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002143725928598) (lf 8560027915313891016712) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3482023) (lf 1153049059096592422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 1099008063799394360) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 1144026465202847760) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738222010417) (lf 8265006131814288850990) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 140748494503948) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938927759) (lf 864780748853870616) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585063) (lf 918844285347495960) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455614601) (lf 105561438748736) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 8707655914397899292686) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671562903) (lf 927848737836482614) (lf 10671562903) (lf 10671562903)) (node (lf 4094107699) (lf 7600923336363444011038) (lf 4094107699) (lf 4094107699)) (node (lf 114912858316945) (lf 140751649767472) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144050111280365750) (lf 1098979475154468900) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 774711505958748292) (lf 7379409277394614468624) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 864792845495894168) (lf 954875282463555624) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272217) (lf 6567833598545164107784) (lf 15101272217) (lf 15101272217)) (node (lf 3375385) (lf 1153051258388316202) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92918464454791) (lf 3457393) (lf 1153052359107919932) (lf 92918464454791)) (node (lf 33538393350187) (lf 7379409281792660979736) (lf 33538393350187) (lf 33538393350187)) (node (lf 1153027620231151800) (lf 1144009971320455214) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 846773490995822604) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 819744752982736926) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971407) (lf 9371873814539030609944) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 1144027568741007438) (lf 1663051) (lf 1663051)) (node (lf 131407411798191) (lf 140753864081422) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 101715094446217) (lf 1144021520621748288) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638441930791) (lf 112160790249502) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728707) (lf 1071984262045827155) (lf 1728707) (lf 1728707)) (node (lf 1711436586065690684) (lf 8707800041680603316260) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 127005875298439) (lf 756683910557270032) (lf 127005875298439) (lf 127005875298439)) (node (lf 1548349) (lf 7379481350381815316524) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 7674674271766769500168) (lf 2056403) (lf 2056403)) (node (lf 3309863) (lf 1098981674983063600) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p29548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44646f4824d1c3a04dc0f382ad2229079e11b8dcd049a3874344820b22ca376c8ac88030f6e1fe40f88005000220043da87cf0f76077605c8d9a826f1eec1268e1d046e37348b2911f1bea082c0f3802b008e07740218d9b1b620d9c7068e23026e44846ed4137826e386433284870d120f94709838103de1fdc3fc87b50f6e20dc409849b06aa1614398874483cf1eec12681e71c391ff63dc87fa83cf07240f386810cf644646f4851d222d1eee88c8de90f7644e46ed47bb84f60724894824d1c3a08dc6e6868922ca447c6fa820b223237a40ee80431b3636c414b81371c1a388c1f28e1307021d040f787310ffa1eec1aa516783920d8c895d12b1b61459688f8df5223237a40e4916521fe08dc11c8dff1c3a0d7c1b18e0d1b62388c021867f03ce0ad488a5165858244646f481c922be37fc11b824d1b9a0b3c1668e211b521b3c0548279055a387488a8de8a2bf07241af83631c1a36c471182ab008619fc0f345398916017c29c86950979447e88c8de90392447c6d8804322be079c33a867b222a3872896d12d1bb5458e35f8268a2bf447c6d881c922be45868aa90b8a2bf076c1ac87411c454576370915b8d8a1b1c3015159a23244bc6f451578322180a8aac7371c4512ee3fb8895101507fe0e490b91c2604ec0218d2d1a5e12ec0ff848d0c06163c3a341ff8cbe00a40ff865f00521d740b583a88977072485c813b008644646f48d2d1a5e08dc1e8838d071e0f546e68153059616344a685bf0cbe12ec014511fa23e376c893d127027e0fa47119153a22618540cd51398502366a88fd11f06f244e471181c90cfe1cdc0f3801106b9447e88f913983b644de71191358e6e1d0288fd1351bfe0db4706911f1c4544d6132820b223237a411b824d1b9a43fc70e868903de1fe43db8803225f366c892c0a50502099a88fd1191bd2072433f81e70056366c1f180a50502384c162911ea233072489b91351bfe44e46d88363224a0db48978df51bb63834711820b046a092439b81c50cfe373470e81e70d1200441ae8d9b07c60de4709881703de44648a8c7f9112e200a8a0c23503920b8c8a881e30c82190c8a05151801a003c102864b04f144be89b912ea233029413786bb0d7e1b8c70f481785a644646ed47bb8f76205a88cc2c105be0b7488c514f8392079a8a6d1430f9d452e24480470d0212a23d7c79b0f5d451e24480470d0212aa8a2c1c90cea07828a1c89510014506102801704f144e60219137039244a2291c5ad0751147629185f50a3944de0e482b1055e0a9470f8e0d1b36376c89c91371c32122434081e5048a09246ff91411b62451c8a484ab228645128a4c5911c45451624491450959451e09d835f1be9451601486170a0a147a8a1c019096a054c2f084faa28337fc1b68e0ca27f21843ea513d8c2a165a89dc7d31077221441d51379b3600dc15882a51bb6029413d91370f6a446a89bce1f1b36029435f81c5226d44e605286bf038a09ec01580b90f9e1ed489bc80104d944d6122912f839244ba0efc1c903bd44ce0e480470d02078a898c8850fe144968958db1224a37fc122912fa24e0782896c3e91c1944961b68363224944ae021912983ce449e33f8e22a24b38341f48df4a22f24c488b81e6a2471c747105121814a447e88d911d8f6a2004133511b8f9e02e288ccda91c4202a43678278a22f19ec88ac7231c3d1bae30685d70c611b9e37386430dd503e60e2805105aa07c207bc0f7002e03e2889c7370e8944466de8e0d06e236c26f2d1110aae3792888cde50aa233826eacdd52159379652a854914953766027868903e1375685987152169372e0e78029027606526e2cdcb1b8a37541658dd89b9737946e582c51b8d379616982c31bc9443e13082590cea1aba886c6af049219bc15e510b815a180a884c7370ce21cfa883c5a70b4a44160558602963b222c44688308f832a8c3dfc14518091ae635c8b1d0d462dc22cfc88f11221efc3e088430fca134c2cf8178a207223c880c881108543fe6e68de90586376a87ec6210bba15b431850fb94fe1a8454450f981b2068a35cc6a50d422c9235bc6b90c821ada87bc6210afa175c2df50f5843208346df50f382a60652878c6210aba140429e50d58c464352274c2fb21dd136627484d90b7d43be367870ca1db1b4413c50eba1d61c9c3929056a1d73fbc3908ff0a1d30fec3bdc77b0ef2197a27ec68903e513de27e85a909ed439e24485910cfa12b2872c1c90d02079a365c6cd0d96180a871c5e1031543862f0818ca1bf219486ec89d109d436e2838542a1b307240e5825e8f2318942df87910c05212e3e0884aa1af188c25985010ab614f286ac4b30a811e863bb87a0a1a718842b3860f0c5d43461eb8b248e23371c6f0821d1bd51c3e388864b0e1d063e13c86d10da6180a0c2c18f0b5a0612867c165035143361828208a19719c435750c9812613e2863c5d5077a1d92862c187031202341ec4cd999b243045c781b114dd43060da81bd13d133665b28cd9036629122f1c5e316ca33640d78ad88bc743045c781ad161116662bd85990bc61622861d0c307820ecc64550c395b20ebc56450c1837606d454450bf9c42387c38c8de8a17b195c32190bb8086079a16cc1c505b209a285cc13b06b942de0e081d69cab395401a802f1b31395672a802d1b75) (ReplayFast.packedGroup 6 0xa7c3ea87ed0fe2225444287f7100221d43e984ad1bb6209c40b81dd0a3a300460f82e90802388435e86dc83bb205c0038dbd1b3600d47068e1f053e0de42448045229207740a9827701520f540978346904f387c0038dbd038200e41bc80b51c1a0a7c3ea87ed112a20041c58dcd0712384c3fb84ad1bb609c40048d9b0fe222143e980071b7a00d40e080b90176001407e882703e6082c1a748278d123874129834e83bb001c6de81c1008a00a402581dd03ea19cc3448e1c8fab001c6de8827016a38340038dbd053e19ac01c8359038234b469781d709fa082c70e8e230ce244843a2c7450d621adc2c6869109e9126e243849a8ebb1bac3a140b580720e2c6e683891c2600240e783e91bb60b4c89680b51c3e366c0038dbd0382384c6e682d322c6200444a875c816b11d40038dbd03820acc6cd803522ce099c40388610faa02d4891512da25a366a8b6c1cf0e6e0d728b5c1cf0e760d72896c0071b7a0a1c14e912ca2cf028405280a31bb636a415486c922730b9c13c40398072073c89c51558cde1b82895c1db0fd9136626c8d9a89fb001c6de8667038213f2891c0071b7a07041a8834d0416094c1608e1d04ce199c402913103ad44762fa81988e63073c322835c89fb075c88c911c8073001c6de80390e6238341f48ddb050e366a01cc007027644440038dbd027636c401c835b003200240e781c122560fa41f184751bb6384c27e8e230f72387c8b18805110a1fc40eb820b07b144761098dcc8f7319dc3a044fd85820b4c6e6823b0401136605280b083bb001c6de81c11a5a34bc25584d91c3a084c27e800503b91cc60038dbd053a366a256c2d304d2099c31e800503e9109625a8028801337a40038dbd001208346e6820b0716073c1128e1d0d26081c0308063003234b4697835d0c8a1ce42df83dd0bc21ad2004cde9039e001c6de81c1084a0e2c89182c1095a376c13e915522ce081c121912b1c3a447439891690fda2254400886f0f7200240538e21060a36a28b4c0071b7a07048b2511d800e36f413e82c1039e070485c91691b62388401c830503ae36a43f680a72239459e0038dbd0c9a1a5c3498e211c3a199c8b45155a2aa459a256cde9084a448c17d8e21217e1c7470e866f048612b2891c38b039e45548b382010412090c34b91231c3945a60e780071b7a070413e82c90d8209a440288850fe2075c01c90b91b61459e1c5915f839e00641ae50ff814e1ee2004c6c10d0e002216cc6c105b110966f48dcd084a43fc16583ef1c2510966f480071b7a070421288950fda457c8959165904e075a89ac0071b7a209e01a8d9a884b37346f4842522691ede05181030161109641388010fee001c6de81c106f21edc1c481ed0d0a18f43458e13000a01447108da922be09ac6ed86cf05fe0fa47068455084a1e1c385515f800e36f48acc2931b3544d60e79135227345541ae513790021fdc13482670c7a00140f85135900237a409d9137000e36f489a829104fa44b289ac0071b7a07041349134a26f001c6de813b10021fdc6e68de9038218f40f880050f7244d66ed83e922211ee60e0827d04cd1ede0038dbd03820de41c58dcd041a07ba24cc0a5000e36f40e082670932373440187b70ff21fb413280071b7a00d470987b91c3e0ae415e866b216e083c6ff875d88ea1d7471151218ce60f641f0838d071e060c26c85bf0d221ad23aecdcd000e36f43f680350cd642dc1098e1d041e37fc105867107b20f840b191211bea0eac1b4875d0eae36c489c87450b223862890c67122691ee60038dbd0382388c33b9121216e18e40f783810f71448633b80071b7a34b4697820b041a083c1098de91bfe38741598e0d22221ac435b83650c9a1944348868f1bea42e43a2838d0bb216fa24cd1211c3a1a4c24c8df5225644dc70c9139890e001c6de87ed006a42dc1058837092e388c25f86710d6544de7118673226944ae33091368933448470e8693106e001c6de836106d237fc6d88e23048619c435a84bf093244a670c91278b221d2224cc0071b7a00d4243866d093216143a451218fda1f3c05280071b7a00d433390b7041608941148de91bfe446415984751c3e1c5471082ef069e02d607e80b4a23f011487351198396001c6de8e0d22220d946fa8e2307161cdc85c400984d6002431f51178232366a3e8c8970fa14456453888681f320143fe80f8a1771b0471048158ca61c2a3d9c7b30015204e081833083ff1a340ff480b8fee225440583308fcf19ec3714517839242ea287c5170a1e180a3e1c7c30fcd07960e4867503c91eee33d87b583920792256c6930d61117e24484ac83ff1e6c38541e780ba08120f0c67f038f07240f04007838e001a0edc8950fed071e88c8de9038607140e38dcd1bb637d40f382371bfe1ed40ed82ab1c1a0db422f8db11c461cdc139827504e20fbc1f981fe8f6b071c6fa81c51bb60724893912a83cf07146ed81c903ce19ec15681e0800f001c0e487b50cf607840f282b5008638346d883671c461ee689a8df48f6b001c0f3c1e71c450d560e480470d0207920f3d1190cfe387c6f48723217e387409bc68d0d61001e88f8df522ca04dc6ff835f22be459c7068e231bb6076c15a91591c3e200c40287b70f721fe440a820b223237a43918e1d04721d046e6873106fa0d5400381ec826f)) (q (ReplayFast.packedGroup 6 0x13f6346879c89b321ac43688908977229c41643a582c61d6c1d244698ede1e021f3c15f03490e5e31086ea83af00ec0eb43818c2612742ca434780ea0b7e3fb88950f890b1634d86990b7d09de367870a84df1ddc3ad879e83df072c1ec83970b7e1a6c16f40f9800e36f40f78de922b203e20fec89103ab21b43f240f981f207bc88b8de881f307bc6f480f91c2611740f78de901f2384c16080091bea001c6de81c103fa36a40ea8dcd060a0be47108ddb0d8209a44018897101a0cc4105822507cd07561c0820d0662203c44281d5068d07f60f78de901f2384c16080091bea001c6de81c103fa37341c0820d00a20cc425d81ec83fb09bc13b8dff03de37a40048df5000e36f40e08469110a1fc41b48db11c4612b470c866d0076075c105822507b238740fe82c4895b19f489342c584860b12234c1ef1bd20b040038dbd100a203c87f83311bb6082c11282fb07cf387485f869305ef19bc3584277801237d400383611b7909be0048df5000e36f41b283611c1a37fc23b8e2483df09bc71141d58c7207043fd81d503dd09be13780f91c260b040048df5000e36f40e086bb0c7a09dc6e6838107ce388417482f505ee376c6d48e1f00a2029c33b81f50ff2225c4018267084f09ec37143e78d761b0435e8ddb1c3e0aa41bdc6770dc509de17182ef2176376a137c0f91c2600246fa82770d0a09bc1c0837b1b9a37fc177823b1c421a1c1628e1c84df1a1416080071b7a07041f38e2105d20bbc17a8ddb1b9a36a43448051014e38741378671100a22143fd81ed04161ac21f3c6850d161a1c6e68e1d047e0b1633886b084ef0b1470f82f704ee388217bc0f91c260b040048df5000e36f40e082e905de0bd46ed8dcd1b520f9c1c08051100a1ff40fa4277858a387c07c8e13058200246fa80071b7a070413b889710060f9c6ed82e705c636a46e68051070207d43fd8885105238940048df501f2384c1718dcd07020b9c6d482c1000e36f469783651c1a0bdc3c381a1084d0f9e0e0828922c509de3fc80f91c26001c6de83e71c3a19c42348dff04ee21d46e644698ce2094c35883eb8c9a1d021f3c2c50e2a387a17bc4790f560bdc322875c85ef1bac3a442c585ee0b1470642f78cee0acc37182a78ca61d0207cc2c1000e36f40e080f904160a9c6ed82f704fa0a146f48e0d05d60bc4179846b1b9a36a4710820f00a2029c360868b1bfe09bc40288850ff60f9c0fa42f781f2001c6de81c105ee221440284d91bd208346e683030602209a17bc0f904160b040038dbd03821fec17b82eb05e20bcc6e68da91c42083c028868b1bfe07d423783e786f20f6217bc0f90416001c6de8de9044208346ff8dcd0722446423483d881f300246fa80071b7a070407c8dcd05d60bdc18183011bd2376c7108da904fa1f5440288850fe20da46d88e2322d219843369128868f07043f887fb03ae00040f640f9854e376c16080071b7a07041a3827d1bd20bc41798da91c42029c360868b01f209ba1a3c2c51c1a0f9c1538ddb058200246fa80071b7a070489b8369112a36c471187ed0dba4592162c0091bea001c1b28dbc854f00246fa80071b7a0d941f28e0c801300246ff80071b7a0a9c1a38dda84ef0dfc3458276854f12b427e8e13054e37a416283eb054e37a40038dbd04fa00246ff822103820dbc6d88e23226a1b740eb87ed112a200489746dd800e36f46968d2f21cd0a9e0048dff000e36f4153836b0db9136617990bb000e36f40e082c105e209ac0538da8854f44b40048dff000e36f4153836b08123832153c4d91c260a9c0048dff08b62e7c1e38c2689b3384c15380091bfe073c0038dbd038234b4697820b2242376c26c8dcd102e44dc44a87ed06de0dac6d88e231c1a44d41f581d721cf19b43358e191c3e011428790e689b3082c0048dff039e001c6de823f09b207dc1b791611b6113660038dbd1c3a199c8908ddb054e070489a81d70fe222143e9834d01fa1362890c0091bfe001c6de834787d20d1a888c6530dc5366e33788758d2608fc35848279c4236a43eac6c105b6029c135474585da1a4c11f81e689fb13f436ec3e31c1913f60048dff000e0dac6de44ad801237fc00383471b79126602d85be854f00246ff80071b7a0a9c70f82b3068d0a9e00382a70daa102c15e43f38c1a165a153c0091bfe001c6de82a7068f0dac70642df80c6081213bc1c1041e0b7c0f741dd82a600e630a81988013002401c847b1c4902d60549138807302d401c8007222100e601c838b1b9a0e2470983790012001c6de81c103ba09dc13d82a91bb6366c16984ad112a126213bc1dd016a38340038dbd1a5a34bc13b8e19068e376c1428d2f1a5a002405a81dd04ee38641a38ddb00720e2c6e683891c260de40038dbd038212b444a87ed226a13f470e825322410d1e33c83f30d92143c374427783ba02d47068039071637341c48e1306b20de40038dbd0382123c336803b04ee376c14283470fda2254256c7f7100212b21a3c0071b7a07040eb84fd04163874711866f0e8909de0e78039071637341c480b506f200248968e13102e383413b8bfd0802302a13bc0071b7a00ec33681c105d20b9c7108da90d1601440fa87f7112a1fb40eb820b025e0d420eec0b51c1a00e41c58dcd0712384c1ab838f071a0de400481cf000e36f40e08e1f0cd6) (ReplayFast.packedGroup 6 0x112c8c08c2b0a8245e484f51bb8c4242fc60f51b9827e06528dbc169089206a631381a8a36b103c89751b3827e46c630b8194a30b15348c287bca35f00640a951ad835e2cba8d5cd2d005127be06f8443034f189c0d3458987c21622427cb9b0ec9069631281a48b1315e45538c27079e30948d58c290f5618243128589184615f430a81af03722cbc5038d2f007246941ff89ef109e44524f7c625125a24bc3b68603224e111c0b281a7015600a22c4c625079e15ec4f78588a35715e461383cf0b9e186461486090d46416c832876b0ce2222c358888d0c961a3443386e320c618ac38b9060a353193435851a78c121dbc3a6911493df185c60f4589835e2cbc30485cf0b1230ac4f7889d11121d94427c74f181e06960b4844d03491626304876f0e9a44543b283ff1112065c44e813f109e162227ec75909f9469630a81510329468e31184b30b7d34b63138d2ca3431b5428e51998c4246628cfc8551145467633a86b28fc307a47da45a1909e168444e87e102f1466e8b0876681b3034c06c8028a333183c2b38630a22b173488a519787761d3c3b248a787461e02452c6210f5218ca44dc74d0ede18742bd85c70ec2221c44488a7113a2294427889b0f12161c3be86f1091e1b546108c1f0a02465630791938aba146288ad0f90f012c7658e8466897712ec2334845a22a2112420c88d108146460af808f030d463e3b48887231b229c30e88a50f15462e3ad86250dda1bd43d1844b17f9386631384b30ac638628c4c3bb230f1d3c3b4518581c230828c1c6210c6546061798348a2ff12c4269517d984243c460f517b9116223443e51798de230823dec5530a9a307c60e90d71841002e00588610f7909be312826ea2ef08cc6e151758e961d3c2df8163181d45ce0c2818702c60f628b8c4f50b76061a3f1d1010fc52206440888e90ab21b442a516f8c42177c31951658af202748b28df0a2d3229c42251678d1a1c228b2c06900da2aa2413c1cd104d458e20f8386870315f41c048818e5a21fe440887e87cf111c31283e6a293189c1f3512f8c4e0692388cf9d04661c421c3c1e9070d43e63b283a38746226a6d4c75d105d2ebe8b08764975b189c0b481a8975714043014ba98c162e825d3c1fd0ec90e8e44e888887430e842de83a297431dbc3a6857b0b8e45925cfd0f90ec12c560a681630bb60622547c5f707ed24762bd858884df1104137483f811e43822bccbab22922c542bc8a8f035e17545d4891d0bae2e9c2bd8bad0c1620fc44e89ef909e05142c4483f9756452458a8579151e06bc5d48da9035627bc87e8ba1035a2e7c35086210baa222441f87610ed616743a68177175e134c3d285450c6924768a48b150af22a3c0d78ba91b5206ac4f78621123a18c22bccda922922c5430f85791756058c8978ba90c42177c3199163173e0f4c3d28189175a2ebc09f814d0e9a1dbc5d3857b0b8e182c8b2c589109e215444e886d111222a445187610f121c543be5163a25e2ea43108da90bbe18c48a48b15036224744f75161a1ba2222897d149162a06d48978b9ea2b310240cc51498af21a6e313869aa27b189c0d18d2f01a6049c3f28186a2731d3434251378ede1fda89ac57b0b8e182c2c44383973a0e0a410c8a7104115e62bc912f881236a40cc512d8c22189c0af85df034a18cc23681988ff318543fc4ba58eca2e7688a88209737200c4434859914e21642d1491b8eaa1d6432f486b8c4a388421d85bd0f3d20d62be913c906720d4419484387fe04fc0cb4579973a2eac5cf83b70e9e21ac58a861f02b606b40d881b5151e27bc5d485df0c42184431890fd0a8a15945d08ba50ba21a842588769110e223c453888110b2210c2d184d10af615e42478ba7029a1652435cb9f10d62ea448d8b9b13de06dc547815f2253449c3d44ba3915a21264408848973718443138bab173a1d3c87e8ba10ba224741cb8631174e16b42ef857b03462a3c0708159174a186c25885a310b2229c44390c6923b15ac5d1491b90d62ea43088627173a2eac5cf83b70c6618d42d685df03462a3c1ef81b713de037c0948b9b063e3fd2435c627173a2eac5cf83b70e9e246c48e86190b9a06ec0de8a8f13de057c69781a301a603845d291290bb617845d38ba10c0e151c315886b10da22443b251298fca0f640c451278c4e111c0d251238ba21a843b446878c3a108c34351218852102423e51198b96154c31551178b02180a87fc6930d6503960728028a1f3167426950e78c4e439a2dbc5b70b7a439e21681a487e715f41f950bf8c1e15ac31850bb824e0632711c383104b223441244bb89762292710c6250876069270fc6250eee111c3d14e1981c214f22cbc57d0b2d384e30b855f0a02146a6edc66f0dc5164e2be85929b9b21b4435409f896a16fa04ec09d001a027a6d8c68d0cde1aca381c6fd0e06197a343c6f30f1910ce31384330d0d36a630b8ba29a5f059c87c4d2d81a6068a428c611032d20a620084688c7318e442748278d9209e240bc8631007229c45248018c3a1d4c20a878a8ff7189c0d283f702ca05a41ae47f9829a065a3fbc61d0ea610843c547f18ea6105434247e58296051c014475d913a226a375c8510f02223444f46dd909e227441f46bd911a214234dc43f0d0f05a40d246858c3a1dbc234878b0c7b226c31cc89d1151))) (q (q (ReplayFast.packedGroup 6 0x47ee2f98196a3f316f40c647bd984630943de8a070ab2181c2e1862b10ca437455391e9a362307a89ec1611be1420e40191690ede1bc43c4859d0a591ef60b985e1011e1ef48418c26925f057c89e492d8d861b923dec173125a24bc2a687bd1842307c06e80d722eb1f948d850838c0e170c0b9862b2382219c09f8861030e06142d985b90b760eb48ba8764954f04fc48e489b87921d92441cbaf123905ce8f48aa702e6174c8418c1c82e705cc5038aa703723094308889b1846175c8c19083183a01ac61387a90d42220c447910109aa123c2ca813f0792167a8fac159076605e2841c173140e2a9c0dc9083184947ce39d90b891372a9c0b98a0703723094614860b23ea307461386a1113647cc61551f78c3a05643a9885f115e1e228facaa702e6281c0dc8c250c2230a42ee9183184e1ea48f9c883111243748f24883954e05cc50381ab165e220c863912f089a303a8f4c54502e6281c2ac8557184a47a460e51f18a4e2e8c3c451ef8c2206628f6c8a921ba24728f5c5bd225d47a630885dd0c61479e0228194a3cb182c0a2891ca3c7014c04b51e18ede475e3a691d6a3bf111c8eec7770f3d027e02d809ea3b71bcc3c651d98ede1e228ebc6f10f1147562f787888c5f175c31751d38ede47463a687888fef1fdc5cd90c690b715ec27d84f7095e123c42d90dd0b0d471e01e8096a35b1ddc30145378d9614dc2845187877a461a8d5c4b30a79220e0b48882a30b01042534b9f8d422e7a0b9c173183d43c630890fc82e743c40b990bf0a8a183c31a85a90b4a45e460e86210a923084280853b0f521e4c30150f1954e30940b99185235905ce0b990f1235518fe31f87cea3572a9c61281af165e471c6138c290b9e24b44978609238218ac6118867234a46f443081492356220e8638c0e9097212c44151cf8c2206528e6c1650051472e3a691c98ede1e2a8d5cd2f02d246aa892c5ad0345217633e84a882e72a9c0b983c9184d05ce5538173184e44940b98aa7072e21728e2d1610b0d44968928c28a37f140429d5125872e308c2e4860b123a4374444861121fa449460e47498dea14b23a1c7490c8a1d0a2c4c6110c6105ce2c48aa7125a24bc6128c2702e6471c8df8b2f1a5e472461191bd234a47140a48dff005202440698c1d026609543509050a393173c8e051c7954e04fc8de885d828a308a0b9cc2500ce05cc61191bf165e24bc496885d183d47166978151029200a41ed81691a59470e33390b682e7309455385cf02e64706303862b21be24720b9c173154d46fe0d78aa6a37b18540ca413d82ca04f28ddc697041121768d28d2f236204bc0a480d30051002e005885ca3331d6c3cf51918ce612a28c0c1f70751458e8b18760a1cb011c87251638b3a1342892c6a10ed51e0e2f78782a22b0114254510d8a0214f287ac6f3083e1e3a866c1f70741376628686028d0f1dbc343489d8fe644fc05d4897807a01042ca489582d601642df462f8c1a18ba446d10d0d6d222e30491148b3f174c2cf418f839a063a442c75322c5075e33681d6893719a424d4877842e43d2438c21f1bb121be0e2912483db070c0f6486d839643320f8c1c303e107d60e181f484d707141354267838a099a136c1c504d909a60e28268892f121c24b4495890e12522c5c57b0b1514a630d85288b0f15ec2c3462b8c3218aa3c5c61d0f151e3630e878c8f1318743c4452d8c3614b2293c61b0a4d14ae30d852a90bf21b442f47c9910a1f2241cc89710711fbe44b87ee8b4722342d14861911a222a40ec88d1039206e44e881a905720ac43b483d905620f23eec8610fb91f2e43087ca8c7f225431f47b3912a1eca3ecc8950fb118fe437863e90bb21c431f45a390ba168a42fc85f0b45216e42d85a283e7070c0f951198c3244623c7c61d0f1d431e3a790c689fb189427e50bf8c4242fa8bec5e123211f560e287d4816b073405a41e78396079a697c6271a5d13a634b84e8a1db073487647a18c4a1e8286dc62321b5129624484a489571224255473d8b021cf209ec5830279078e0e481e2840f072c10342098396082231ac6210c6918c631086308c5f1884317420583960812101c1cb040508060e582008b2b15f42ca4509891a1422253c489094d12a624484a88a7b188c29e46378c4218da25ec48b097909e60e682788a7f188c29f453b8c4614ea2a0c6230a81150e31185428f4718943d1479d8c4a1e726dec0071b7937d60048df486bb073c1ae50b9839e42e20d1c62703451e7e312879ea2f317748cc5165887e2eb23a2c1cb0e8945061529140a1a7177486950cf8c4e433a6f8c0290fca05740c345899be21622779c6110c6718842ee86329be3309c3088621154e15e43518ef322f2281c1a88069065a45946f8901b0bba13c431751798c22188431a90f18ad6307a779cc270af21a8c5538ef3140e0d44034832d2106027435b8deaa10717748cc8c1e9de7309c2bc86a3154e0f3c30890fd183a1adc03791bb0b5216b42eb862d21063bcc1ef8fef20a238042a4812522f9420e30890fd183a15e4189831d17fa420c2a48c1f1842038c8785083954e15e460e806f1c3a307c0998053013600f48d84ef38c2243f460e8621125e3bcc2a48c1f184243c4709850101c6147c1a486791bd601042554ef39c3a403c1a481251de6068c59781a12106) (ReplayFast.packedGroup 6 0x371a95dd2bb1b694b167a7829d1d19026e01e809aa5834b149608e710512394a960c28f25814b167528f6b050e3f524d5c9ab05160a7479e49ab9cea0a1472d498393561a844c152c385f6080a960c2a11e714afe3fb83dca57b3d3c72f829b1f1d4aee10f8f22a573091c0ef52b7a0523d441b78f0aa56b19ec0e3486d8d2e21b2959c60d0bae460a958c6490cb61d0221dc43b01b14abe07580e700514ab60e581c904b94aae02180470b294aa6321870ca54f022409a52a58c2a164a951c54502694a8630a926aa53f17bc293529d8e6e1ee2072d285237a44bc0d3815102ce039294dc7410cfa165294cc5f707f14a5e3b792958eca2e6c3c443818bb20e020cec61502a2067206cd28501b147ce1fc91f307e94a4e337825c81b303640d3529181aa036c014528f8ad204d2946c40909014a2e2168480a51316b42dd84f8a257199c85b912b03e14a1e3a69246a50b059489747f58fea125a3fbc7f7250710240c95281885a069a93fc16521cd49f63b283a30f0947ae3bb91eaa4f714d42b951cd82ce473293cc0df034d49c63079270a4ef159431a4ae38b8e1744571486b8f4a21ac8c185ad1c4149d62ee856d09f521ae2fb886aa3d747ac21d879ea4e717742b68636a337171c8cd891ca4e315ac31a526f81de069a5d7cbaf0b0d49b62848602a4d710240cb5269837227aa933c74f245d49962fb8198903f247440f8374a4c70a4c7ca5261a2621f4a657c74f0e9a32ba8d7d1af24c649847e4829d1cd9498e13e8293052239c2930c285050e39fa8d7d1af1e86393c1458f34a35f46bc72682971e71497e13e829505223f5292ec28505123ff28d7c28104fe394a73bc27d052639da0b6c13902d92c0600691ae902f010c3efc67f229d1d9e5868b93035629ca277c00f003e054a263c5cd09dd130e2bd84c3109a215c86e88590f8622240bc84c70ecd1666022845e898715ec2cc858b102e05e43ef87c310b2224c2614817898a133442f4691902e18aa277c5c70baa2c0226ec4ef09ba16fa347c6910d1e16fa92dc607123949662e185c90b8a2b9292bd1611239495659d9253835e2aca928c55b0a35493e14282911f9948de7ca9237210146368c6862aa4932b1c5a981ab1465491e3038882a483491c92052438276054a8f6d027021a3bfa653d19f08d12e5e0d58a5c960f182c68147f7a4860f5c204813f07a20eb40cc85f70c0a18443fb8a8f07f242e409d865302a6003c583833f067209e2583c3ad07a20f5c09f92430812066430286110fee494424047f7881e10b43fb8b07172e34845848ca91a462e3c2e48ca6972f170c5cb8b0f16222b245448ca7a3da44da5cbc5c3035e2e5c5aa8b950ede1d4c8f286390f152c1e5818d19035e2e223fbd249194e1fdc2e68b068fef2c0468e8d1b194a2e1c3b787f6960f2c1c58281af17152c1e92781af109e2c1a927cb8d109f1dbc427878a994f1d343a78ca6a493171c92788830e9a1d3c92481af16b1493e2e3924ea4a310240cc861124861e9a927d245110549363b2924b89b218aa924c74d0e9e2b32922c74d0e9e32b2921c3d7081204fc1e883ad085e1ddc61183f9217204ec39c86450ca6054c3cf87a3001e00f4021847b0f4a066430286170dc20afc13c82ff025a069c9219245248f491c54481b31611491e0dc81ab171d491692285d5037206ac5a98b870e9e220a922caf10b9a06cc54285592381490e52c89c7035e2782920c9cf13d206bc537523f8e7242e291ec737217143b61fb90ed07e948ee05382c704cd48e658781af172948de1b2903aa46b09c41fc52338c2e0662918c2750cbd48be2e3922d8c16220a40fc855103d388e3a98e23115548ae2fb8194a453024c1ea816321c1489e8a1826aa31b4634431521f801e025a90ac6f30f1d47a619086f30e59462e0548028a1071b3c17d82788fcf1b243f34c2b8aaa30b2614c48d0c05130e2618766984f123c28d46ad8e9a1d92355c6ab0d5a197a611c77707ed3086182870c8efb1dbc3a6877d0ec21c543c44c1fa276125a60ec6170c051fd641e87f48e03177c5fe46fb8e021bec32f47498cf212a20b9c1730e9205348f44c0f897a16fa5fec61123051d263a48c1e965f161c503d1610ec11ef643088410b461da42698155075a48523a4c7bd22f2307461185c51852182c90f813f140e2cbc48e884d22d205cc0af87bd22f230742ef860f0c62157461084b10a8a45240d18443017a1d245fe4a07a43e308c61487bd02e6177c30786310aba308485f8a070182182c8bc8c1d0962186c2e285450af62a9c42686bd22d2420c44f852d0a5230ac2f7877d184e1c5491387772316303a913c3b5244b056c911c74f10bf1dac42f8890a443056c89b87530b4622aa90fc7bd0c1e0652865c67107d6432a90ec5050a411ef63de8173243705348de5219876a1d9290bc7770f454856033818ca42712cc29d521182c60632907c6a3078e1daa906c2ff21dd48260478184984b16ac2de81868f7b1ef4612920923d1482e06e8028a41304fc60e8c230c0e170c0b9891d21ba219431585450aaa151c5038c21183e052c28fc6171c26140425586790a3d21b602e886ca40f1a9c8c452058c2e066a901c08d030934b60af8d2d1a5e1f9239ec08d03190d661ac873ca4031d4c8e44b9f908221845cf51ff8d02117a8fec15f0345)) (q (ReplayFast.packedGroup 6 0x210a440c5c706561a8c440920ea38b47143b5408797424e64043885ca303058c04683d503192406225875b02c60f548c048ff91fe240401453a192262454014539f82c2020c0c3539d829a06529cdcb6d036229329ccc14d10694e5e221912ea72b158c8d553938eb61d541ae48438b8e49f4421922ea7232a2c0d889d0a20716a431844d1a686123c3b5910309a111260b48449225d4e3e4de81b114f544962b291250c611c2632881cb039a195c384830a952f1a8c3508a96a71b4e340d881b513994e3654381bd137143ae19d80db00fe04b27f6d0eb1fd94a5e3a69296a50f173494345378bea14da9a4c6c926910b0e14082c2a5b3153496c52f784524bda87ac75321e94e2e0b281a2a3d7111c8f5525d84fa49728c3c5d5230d49de3089276a68b181c9a253898ede2002964c68d05ed4b0e34b92c2873b01841ce52b98d9e4b228f2c03f25712b8e2ea8ae283af17248f241c18382075a24dc03709354e1e39c86530c9a1c3439d87a2a70b18745d4538382be439a9a1c5d726854b761e9816325b94e06378929f0f191e2e3a6878aa6ff44642a9886926f721fc39753758a8e4dce2588526a6e3180c29bc0ab0a6d43e63a690f908d14db602c84db09794da624486590c8e18549b853658686103415d52f9826604b4048856e92430d0c15f46e98dd2248432c8655004e008c97c833d04f210249b2835d24ca0fea9b2c6e908124d5e214847ea5f31ba42048484a5bf16ac1d34921881a4d5a374c6e9081a0d0c23e842f033218443d346e98c8e0054327801d229e1ba4046834504b244842048209085611f2374d19509122e848cf89910c8e00548a791950caa1ba432c8747124211e49638efd13254b1e82f8f8d06d641ea490c9210c8e00548a783c725f1467e32786470d61465632a86470dc6379284fd19f12391bae375891c9dfb1b6c4994de58c2e4da26bfc409085e308a5d0c615258d05c632c86470e8205c2316c75d08d105c6308802302e2067c00e862d01e619543278ba122f218cc4c288c90f4a03044cb87090de23bf25d0c61102e218b49b68489091a1484011819f003a03cc2b88de5130a23240608ef48c5b4db432786470c5a1abc84f8993174235fa84fc489091a46525d0c48926fa00540138023003a187c308909f25be260430586a1215a1e944cb8ba1232704fc935509f891212348c94d7f891212348ca89908c5b17742b0858882e34db49b987a50c9e19549b2870926f6191c9ba86af0c3e264c4c88981132e2614350874d0ba2152437884b123c235fc84f88ab0c5a21043de85a322fe05c4471537d8bae18342c95365891a1954245864f0aca4d9429e537b89121234307856b0a314de624493778cb2191c2eb860d26e14dd6244848b0c9e191c2ee856d09e613d404886b0a6e719643278647256649c4939873f0d5e26444c086a121594dc63a08592a6df467c3bf536d8c8e195437186e126d71034919536989121234290536781264d6a9b2c0e30e1614ea9b1c36720854d8695b8f0f06c23c029afc70b0a854d7612381e2a69b4d3446681ab11cd4d360d781b3116921de6e3934d10ee3cbc1118dcea6b7122424585e109f14d6694490e0a6af0d0c242535583a24b0414f89aaa6a726142a38980a58f176c96353518912122c04785e109e94d3e73e8e97050639ba9a6cdc71bd63d241088f9c91d706bc475534b836623129a4c2a90dc94d1e2158480a68b170c31553438c1a16529a0c44523b91e16194933e8eff1dfc2f48784a67f1b6c395533d8b9a4702975c0a90d9e4baa99dc1af036626f299cc1b913ad0e162ea874f02b2461c1de888710420e124acc1b31385255e4ab89590cbd4cde66d8b67035e2b6a99ac1af152921c60e781cd07f5070e0e18870a66706ec53c5331837629ea6a9cd53050e34ea997c1ad036a2ac2996c39126571a4c1014d8985423622994c675049e00fc0f1532780ea4c963e587f2a647192c37245fb8bf648d2990c43108f94c7e02b820698e71bc4639531d8d2e080a913c6c105ae489a98dc05d04014c6601e8098a62f015c102531580ae0802989c69304094c4607f804d00e14c3e9878b29083a2f32987c423083e2c62986c4bf0add498693080b0a61744fc0585303809e4c0a984c69704094c1e02781f2a60b1b0413553038d1607c2980c68903e126ee4dd8b2314f206e44ea49bba60206bc0d989baa6032a740d589faa5ff1a5c0f352fd80ba03ea97dc36d06de3db297ccf5f20b208947f952f7844a08ac6f052f581520be413c52f3806e125c89d80b2a5e300bc85b52ef8d920aa405a4c218d861a5c29a8c20a5db00d485b52eb85fe09e2974c83d0f990b0e05282c304d54b9e21b9278a5cb177c85f52e38dea153429552e1835e06d456a52df9312261c01452dd8bbe062296dc33d08f90e762de879d0f3e1a5c181839d04114b662a48ce499c315342a98ce0a5af1b0c37052d5824e15da969c5cb0a8e18aa0a7c6090c55021e2ed8087029e061a829ce7f1e860a847fe44ed808219cc27684a89fdb414c7f6872320a14b46364867b055a1b92967c3b107662a7a966c1e9083e3e9a965c3c7076a0f2454952958e9a4a52964c2e904f14b1e0a68594a5774aec7ac8f2f043636fa95dd2bb041e089c6e752bb9c0208447d44dc79b8e089410c82311b65371e95d822b0426) (ReplayFast.packedGroup 6 0x6b42208aed209235ec37e8abd18ce0f5435086b721091bf6220875b0eee1e8c31286fd0e0e49b4a5b83d527724f02936d4990c2249b2576c1b1035a11043ad87770f46114c22e8aed0bbe52dc50e8c672302527435086b706924062a5bc9010d6e524c5edc6a30d422f6aa49cef705ea4062576c6ed157a2b7c38386a129ae2bb28dfc401078606b40d89493296e20c48df8417063e119aa5bc861292a529456f94b717b546fe3bb875b08821e8c2eb83970afa46fc29894cca9270e5c2b6921b138d46fe1cb85450bae0de41e185712926058c04351038c1e157488191bea9b7157431854d98ada0e5aa6bc7630a9212c44438889111e45a43ae887f0a4e1cb42f785e708aa1e02a6ac5ef0bce4f12a69c609249b173492654c18ba2187c5358a3714ca15ec3a7815b2981212e396884b0a5953462a284410eb614c490b85710dda4604396832b17c92b86a6885510aae2b82a68c9c50a922722a67c1f706760eac09a803d1b9551a64e289bd0d421b6ca3454938eee2b0c56f8abd293a5254a498aab10fa1bb499fc327267d14c6312875b02c6485c29885bea99b15743838abca99721fc45054958d421744a4a54a5878e5292a64c14d239d283e197831f064e287c9dc8a0ea98f2e8442e814d00820612a62c34f27720d42a61c3b514515306258885ea97f0ed464654a3a946180aa5ec1732977102c0cd54b98eb6110490b54b78c2a176c0a6885d112e52d2252c6790949458e2e89162a96b058c1ea818aa9671d3c93e54b188ba3fcaa57c40b032552b62598563275152ae1ff8466a9530f5490153cd82c64f32597c5c7165d529e3fe87d2a2c7161c42990dd220222248b154a58d461d8aa51c77727aa0fe4284c6d30a11528620d91caa93f10043bf51878d42461aa4ec6112791526e1c685be87e7175c1f9442589161092a4cc4ef239d525e3e887c6a92b21843b554938eb6112c3d154918d421cbaa47c4b109a152362b28396906b1ee42c98835291701143a45489828a1baaa43c27d1edd52163d492b2a217442c0c754838e9e0edc3b254818cde1abaa3fc41b082632b20e1c1c3009e0d1aa3ec31f064e301aa3dc41b082e31eaa3cc1f904b951de3ac87a2a8eb0c9c6d45473882e104c62c5471a79205caa37c7b104dd51b63ad9340a8d7158c86a54698ec645ec39443eb8c820faaa33c1ad1619519682183711ebd518e10484b70d2e150aa0bc641282d1d7e32786590ebe4ed2a30c6490ca21abaa2fc6470c9e1aba283c48d0a0e1f929afc64f09161954246935ea8bb192432881cb03921abc12d545b8b8e220aa2cc1630751515e15486e6a8ab014c0785453829a4a826b3cd4d1a8e0da46b3541d8fee5072a28c4e709ca098c8ffc04723fd513e253804503250e160f48384a89b190c32586b0a897010c3da544989e21adaa23c043280151161498ea4a8871024a1844b9897216fa5d3c5d5174e50e2030c201040601841625441a322432c9be543f88f2064aa1ec4e7112e12a2a1dc887100643d2a1cc5d502ae05e277bd08503423bdaa1bc1c9039a0ada9f2c7a5085e4f948c154358f4a4fb2a19d37b114150c6242847d085e1e9aa17c48508fa10d43d3519189ca4642a16c61122b150ae19c847ca853171c48e54278cde505c17b54258eee0fe2550ca0103562a82a11c52f0c05507e33c941f0dc21b143015421a0920684773541f8cf21b1c370541d867e1212a0dc6c90dc1506633786af282f192c37054158086054a990c33526410a9e32182a6a8271844a08c40d0331503e06085288f73501c3dc540d80a602528ccc7a5086a4662a05c74f0e9a2f32a04c2b10dcd169e2d38602a80f191432986e0a78f1a849e3522ba4561e8aa02c5c70ba233b2a01c4090071500633d914ea417035c90553ff84e60fe29fec67f0f69213e3a6884ea7f719dc39f53f99fae3f341488f3ea7ef1854301430d84e20c329fac1ab14e14fce30a929ba53620d29f8c42f0f414fbe20681929243103449045238b56148a9f6c42f08fd4fae21791dca2fb34b48be53e981c2068a9f3c0e1034d4f962d591dca4331d3c2e69218a7c719e42cc53e1a7a648ba9efc74f24314f7602b8098a7b718549e453d98a7e150c2598576a7af074c7b553d58c4a1ddc88583f8a7a704fc0c953d18a8a4ea29ccc5db27314f3e1e8834522414f360a6885d112e061a9e5c32b065e27fa9e4c40b03314f1e1d1876293ef1a8435189f6a78b10043c04da988ce36a43bf53c3801a003c07853c186560c9c2bc53bf8292054401453bd83562d6a9ddcf4b24ba3f2a9dcc4450eee48d29dbcb6715b606ac5235235881648d25afcad303562d7a9dac48b0afe16fa9d9c01f0b0649b29d8c6490ca21abc95651c58b8e47129d7c2f70cde4c8a9d6cb8b036a346a5c6cd1d036a2e3242ecba10bb621749cc513d8b5a44f2024c24d09ca0122862c5ab0b7a1d6c86253ab82c2019296fc6b125113fde0b192df031911967fb846108ca40027fbcff508c641127f5cfeb08c2116c2328ff69fd74eac7f5846320794eae22e84571fd14d6e25a8064a33f023c8cf935aa75313ec27a93a78ce6117a9a0c7b126814e969d281b5037a276a9d2ca3303622d4a9d1c1b5037a27aa03dc07b036206f45c3407b93ca06d453340798b8e1d92000c079000201ea3b1c7630b361daa421c74f076e)))) (q (q (q (ReplayFast.packedGroup 6 0x17962f284010926002c0cf81b5035a4e3458694a106a222a42e8875d15ca1dfc24e85692341179624981b5035a2bc2249c00b08a6179430786dd0ee2124c0cf81ad27211dc6249800b08a6179430786dd08a652148bc8ae306a206c40d689d28bcb124c00584530c22179436ec5df114917960d881ad138d124e1e1800b08a6521424985e522f24b9457181ad16262c143a6841b0bcf01e444388030f1617a48d988828bcb124c229800b035a14a457a449388a6002c24987a924e10d461e183508927114c00584930a531ea4380449388a6002ca4283c321e22b8c0d68af706a3106c42740c78e9e0edc42f40c58c1612c42e880c50ec60eb40c4818d027e019ca1486dd09a5031630585d11112223c86e9101285245fc09f8067030d002e0d681b50786002c0628d0b1616185c90d87431a36171c0638cab0826520c4448893103620cc9e49233236231341ff813f08ce0ddc1498e7707ca3aaa063c351018b002c1e181ad0362114c06287430c22031c52e8a6b13a245e42e385df14a618c42a2855d14ca1a8425887632982221c444888f02c645a486e910122fe019c0c6818707aa04fc9e586b7123a40642f3834f0a52112c0d09084818f06c40d6800b0c220f0c062874308a643f4063856b25ca49c457486a10ec6223c43f849307b62b2c82a84130a92412457e879b2205124e85f85ab0b4a06b430890fd25ca2ba497286110c4a1ddc220949d0c06485c55a85010dda0c9c57e85490e59031e0d881ad0c2243f41e180c50c3e2bd46828ce90bbe15ec2e386a10c62159467e84b1018e489465040c7878606b430890fd19d21a843b1888f10fe2bd42ef863123021adc6c094d0818b0e5c2a280c714ba27448bc855d029a294c0628a64818f0e5c2a2860d0bae42fc87e856515ea33a467e814d018b1744350948e8017002c0638401078606d40d88453033e1ec406287432102124c9d2807b0e9e171c305927d0db6102c5084493836a0f0c20080c70016031424884530f621d0c83283d907b642046c581b50c4a1ddc30b840b0c0646c48ca8505027e124c3a78413245e311436d94748927258460a87e50db60c9c87594731b51124664e8d010e9e171c305888324fa04fca5781338db630ea062c1b5035a002c062861308a61ec4063921b0265050e24e84f6826710041e181ad036a114c1ed8ac7208a104c8258e9b088a0f949e4947d1fa61b3499740c5a4362bc2005c0c7026617942ef8401078606c430f819f106a45e430792e50c6215142ae800b0e9e104c0ad80c50ba21a84891888911261d74419877f08ce1b6c507857b0c16220c42f813f096221442058a0c818b1d3c9cd85c70c16220c421813f0db621442058a08801710041e18a31145e230445f8a2b0b8e182c35084b1238a1d8c2498491110e2224447916921ba1d74880942929aa1dfc9e2917f028614a429386d70ee2013406286ef001520d62ef83c303621844318883514ae28b42e3860b0e9e210c44186db027e282c2058850906b15143088401078652748788565106a1d3c20988812246221c444889322d21d7441994d50efe119c36d871926e630da440cce3185a182c36d8842906b324460886a10db61bf63b1869f87461dfa2f2d4c90267031c20083c30bca1d0c22983db208606b40d8819f0d3e45e457181331382272c3a7860b081649f436d938e826706b434f860f0eee114c1ed8d710c4a067c85f856b0b564154a4e91b10c0613bc58085010dfa03ec0998ee7025e0c4c1a48255034236a439090588dfb111490b904928420bd4a58469f95862bbc3a785c70c16527493e86db1555179622983db078606b40d8869f072e0f0c0d681b10c3e45e42b5855d138227144e4874f02b6174435084b1292a217c44f85ed0bca4f1234fc60d0bae0e5c55e883527922b7c55591a50d421b6ca2090568a73023c27b40c7818e0d46229946e85bf535429440c7818e1d0c1a8860f22f20f0c3128453033e110416f85df25ca058c31885450aba14e4160841701ee41246bd8eef07aa07bc1a78fb7059a400a29cc4410eb61ddc3d186ed078606c40cf8539143e03dc440942107aa27c229cc1b112021adc4fb908508ba524a16fc4410e860de40d681b108a614e420b904907c2082c18f900304a6094411d90851c2a3edc350869f00020b7c98346cd851e36a229cc4410eb61ddc3d186ed22f206b40d886cd0a7226fc3838ae08d9b114c0d691790e861d6c22086cd0eee1e8c3078625033e42fc2b585a50b5a52748d886cb0c0646542778b010a02533c55d870d01f61a843468ef68d9b0f8454b84bd8d6e4162063c35122f20f0c0d681b1072e15ac2ae83970a8a1d6c3bb84410f461bb425e89c5139214e4a4a80c70962211c29644bd88821d6c3bb87a30bae15f4312816321ee1a5425e8895029a061a29cc9bf246a51a21a8c401078646fc3a1875b035a06c4312877708821e8c1a882c1082e41246bd90670a72177455e81630b7e468c34a870d0d9a184430145399af60b0422986fd0bbe058c1ea81ef0b7e0eac7db853907d23bbc16a8fd88dfb114c56f83e1063e1a84801825321090d4622087770e8606b40d884530dfa2af49148a1d15da48d487893c106a2400a576c1b1035a2af4229845d15d928768788a1c95db48a491a90f10dce0d4450586db203d2af687889c68dfb) (ReplayFast.packedGroup 6 0x4a3c129885a8ed7031400581d515b61dac41ad2e5198d1dae0ea800b018a2b6c3068cd719b6181c3d8876b19761a842a98743267a42b409f94a90d6d1dae0b18cd70b8e023c2f09229107e061c5eb83ad027e1a8c92b87628c1b075400580c524362b6a268c8870ec1035e2e3857b0ec22cbc443889110b23734260862a818b002c26885c70c16031441a80d689a3031426892e501ad134606281d500162b542f380d6818b0754005861f01ae13445688cc10bbe15ec2e390f119621a840628c8302b61d3c3b0888710b212c465f85650b11031635085df02c616242ef85450aca031465f458b811e15b42e3857b0bbe187c0ad874f10b6183434e858a8d3f1d6c2209217075613a41fe460d811e1d943b083ad0d3a20fc2dd927489a3035c0ea800b072e15142b6856515a232c465f86a10ba212c43068c83076a0534268460d872e15b430685d72799162e5978887091e216425784f4870f056c20e8386889719e433b859283ab002c0cf8157035e112c66d869f079245e465d86a1217e175c66b856b0baa05bc3a19499028a1dac444889121ba07542c58179091e019c03784cb1c2604d40978bd71e2e0cec58080fa911f1bd442547e382f21f8c8bf469f8016331c225c44b01ae1754005869f0c1620d6a4e8173236248cc36d813f07fe4dbc48e469f81ae112c85f85d722f217540058cb50d420f24a4e81730d3e1daa2f2c6790dc5112e00580d721e232c4350844b1982175425e888907921daa25ed0dd03ad112e06b83970ada002c65883c9292a227ca4e844b23dd12762ea83bd244512462af910c828706bc56840d7893a220c24e80d7028612f490d8491241220fc09f8163106a0ed464e4491a4360eb41e98835027e064c1ff8490897b127406b814319ca1794a6387430d4210245179431193a0d141da84bc8bcb174424e80d70286187c1d683d307ae32745f0874f02b61b74353888f10fe486c68088350af6182c5d7813f10be4fbc2608c3b0db60c94397449d8016035c0a18cc32436334c30b91b1027e44d435e889f279248cc225c44b02e50d4632586e281af035c44180d70286486c1a885e1011e12744e2808f0bc210241d683d3114a1d3c0c9813f02964cf4a56854d193112760a18351011e178490d80d7081218240c9814b295a33dc24e883f0b76058c9d48c9b0a8a1d3c1da924c893b18241d683d319361d3c2a6924c86a3050c90d874301ae102430485cd093a28ac517835119222874315933d10ce04fc43092030bca2f0a1a8c74f076a0d449179043027e10149f78c2c945f10249e7912106861adc5ed907520b210141e385789457102430485cd07a60f5c5158c911786287492585e494570eb450fc74f27c128762a98c90893b050c90d80d70812513c3a186090b9a187c6718a1d143e326c3a783b502b64f7c9268d6f093a413250fcce30c124f3c890831306862f6c9bf86db1871287630483ad07a6326c3a7855324992716904883f027e052c2dd93d1267922962f086090b9a48bc5d7924d027e123c2a2917086a315ec30485cd0c3e229206bc1430016271430b8a1d027e4f24919817307fe035c89a86bd113e0d4206bc6172792465490d874312de287c0478569025e1ec4853854d1996035c06e87e4943f48cc1ff8617279205cc90d86090b9a287c31588650eba0d4250fc553196928768d889c4941f373442a862b0b0e151461349c58286002c4e2813f029a052c660933d141e178404794ad0a9a32fa507c553196117961e385e4938b050c00594af02e6486c3a187b10dce1b6c85948a58e9e0ed40ad93df249a2ebc24ec887098221620a1c00b093a050c56b8af1110710249194143893a050c20492330792220c680814503ae20d486e93cf111252945f04883a806050e2ea800b093a330c91991b107920ffc09f814319a6182c44190f90e9e3374a378c888287002c24e8cc30c2e4f240b991b1027e48cc1ff83c902860d4224ec61f0b9a06bc24e84092466271409f8a0f15de44d45d490dd15ee2224217920f114a11f43fb8a98941f500c24e4639a39618e489a49c5835e1274204923327de4a843a186e71556101436d907a893b06bc30485cd0016271409f8ad10c2e48cc9e483ff02e61b6c3bf88a31b9a21543159119226a1534567849d25c127168d88ad09183182c375469f880a1b6c34f48bf9b9a4b4a452c345241e2a6244ac6d5269e0a3c14d8fc68dfb1a8437e4893880a0d4224ecad30a021272440c60b2911050e451889f03aa2184a1c876300ce1a743508cb70ad2050a24ec569093a146a24cc05f0931210e3d3847e906b32749338d008ee350cc3bf46dd8ba2481a366c271056d179e2b58396898f1bb4a5c4493827e48ba225c3ff06a31b6c3bf41f783ee1d6c22583a88017002c0cf83c30926131c1a881b51a4a342c90d874d08364eb42e385e68bcb1a9c3b14351898e124c1e1819f080206c40da85e5083652841a888b10b8e1744419846706261b3403d8a59149e12745d046cd8b8e486ca028d01011e4a3a2f2c1b503621004263800b08a6124c3d583c3033e343453989b11366486c3a18b8d20ca179436683d5248a46cc91746cd9d92185c5fa908f21024f241f28c4f1fc60c8c36645e5836a0684a3d8eff01b603548ba44c78926131c0da81ad1615131e00584930bca131c1a881b528cd)) (q (ReplayFast.packedGroup 6 0x248c54f81bb17aa10244918a9f03762f540d78b2508660f745e492cf17ee06e44fe85cf00722fb43a1814503ae215c86e90430f86219420291f5268a15e40338545068604d2491c92517e2248c59281b517f32f545f4c88317c52f769a288650326437409f8756924724945f8892313fa06f45ee4923924a2fc44918bdda7062f52553c80322d21bc42ce81a10f1d24962ef8bf70c2245bc31889250a8a2c9485889fd03622f5490d87a517da2fe42bd860b17c645e42ae8bdd17d212c42e280c10de2167471f884d17922a9c96e50b1a5ca2f8a815c13f239d24960af912f22de249423887a9034a0f62492c15f0346177c318818d03122494029931922f22f8a492c15f031a049c0d14923924a248c0dd8a9f1a5a46c45f14f118aca4402786c7e503293b9e9cc8ba10cfa053430a85db030a50f41cb436f9dce0dbc1b4902a9dcf3c441b08f0c92b305cc0db81bb142124869c68a7d12b22b5a366c6cd12423c0c1b38f5292430dc41b28f0c8d9b3dbc78a8369205d15b670884cd20d5109638e87232161057604785e106864a3c90d926d0ada0f5c9c1840702ba1204215812d12421b34006805f02c21094a13885b09f12486007892082bb0574203856d08e22a3c9e4415d880e15b41eb83d32436023c1a1928f0bc24a84773818702ba0d74322864d24b60d5422f860d001e49d2950c08f0686486c936856d07ae467c1e9928f0bc242e4322864d0d62166427c84b525412f9e5f28be317be4e145f35171885645c22b6c08f068604d42b69246a5430d0c09693ef081a052c4908df0a507052c9f75275811e4e0c3664921815235ea212c08f0bc2061c1a1892126ca051c096924b01521092936c3430392073420682b6a4b7023c96f5257a64a0702926c74f29a5492e1aa87b50cea13e2923c4072861489602b820880031994266800124434ba424b504b8f760aec0ef4e179c2e11d48344f9b863a3e6a802c5cd20953dd60af8e209c2f40147dc8219042e08348438e171eea484e01f81e4a4131e8c3d35053809a00b407f80749adf414c6b752078eee387c97583f88f7f21ac6069029180a1efc9c28c0aa0534acc3c3942d0f510d7e1af8f51205a0dac814435f86be3db41b0904286bf0d7c1b28f5e96b32d640d98a38a40706342d985b90c0547e63138ba8a3e3052c0c9459da2d2200c2ce51c587a62c528dfc69706860d1495c91a3802e08128d0c22525d907c602882cd03e13d067a08f5904323c928c7c3c5078e2aca829d18f20a60a44a225053a31e3a1c14e9052a31f0a7c15082951cfd35be8c78d6f1c9e0a8c8294d6f853235ba8c7cf4b1cb60a5c7b54c0f858a303a8bac4530786430a8b8c335080e11f28b0c57d0b021d1a892c4192429446e22980c4a22f1d3c1dd8386a21b1d6c3d1459d8a5a14ac2ce91d483b30d5c1c5802903b20972880c0e1224a17d429e90fd8b76068a86cc3d3107d1e763bb879ca10b00b43319075899a125a133c0a704cd0e661cc886ca0cf0ab4a00504d80b6017c2df818307b53f6607e8b2f0aae32da342c1b702e5166e375859b0d091b4e36982789f7b3ef40d78aa29f7b3f647de8bfb0e9e10243fc8c05209a04fc82bc3b51ced41369418fd9836a05ca7dec16f1f7a30343a683d3162a30142e3861d180e181c7ec8bff20974464350886710c21d827ecc163107e06cc5014fc7827e4a0a7decaa307a61d6c21a877723321e8c6038fbd22922cac58a874308120fe483392eb03423baa7dec3ff086a0f4c8a4819316562c5409f8c05145606cc2bc93cf14052e6e5cd93888c3b3024605876f0c3a177c3a68fbd180a0e5c2a28c0122f215745ff8c030d421bc48f084b111561ef68f885eb0f793ef660593850b8e04fc96e8bfb1f7a4e0c5954fbd8e9a44dc455886118021d848bc86a117fd1f060b78c050f824e127bec01b004203c2777d2bf07b51d5e2e1925a86b31d5c1ac4ee78bc24e7a3dec5d10f79130e2e984c2973f17145cf4edd806e446a73bc5c7248d38fe30e92208ff707543fd45e58bca146a70ec40b240938561e083b31919360622292169af70aec3dd82b69adf0a6c729462d8c5a219267ec027002a054a66dc13b2829334e33a851699970f8c1d44c9984e20cdc15d4c679c7e045476e4c5f8b0616041ae478f8f1e16749c04c298b9a496a5e1c0931785309e1e483b515812f0e2f0928903152eae21191ca975315fc6144b8d85163f32597c5530ab228ea589c6950e191ca63508728960b148428e85010ae92bb679f8f8f051e397a574c60908d12af61e187648b2b188c5d544a38946165255dc6db06521cba07cc06b01f12a5e280855b2425299632f877b222d294e8b08762949f38747be82111f7928be19d92910259281e503891c945717343039257294928762d591f8938b108c62f48a5a8c2436242dc67908bd07ee1e483c7152901960fd8064861b10f418648358e9a463a3b5c04303bd147e2af851e8d9b04b409a856301f5183619b86cc8b17085c98141d5839e07341fa40d780864ff2062c00b03aa031456d8835001603142c58cbb0d421dac646874f02b6183466b861f19b6181c06b458b801603143b58c8d0c1a335c0ea8adb10b643f4302858a90b7075400580c515b61784047876b191a1d3c0ad860d19ae171c30f8cdb0f62181c3a194bf249a4194663854507b2) (ReplayFast.packedGroup 6 0x116e3a18def1d1600b48c080fd19ce331464f898f131a343c6818cfb0b8a0ebc20084b116fa355c6ad841302b6400c2338da90f3620b436b86db0db2408c42c80bb0dde1d4431f430fa3ce129a185c0990e86082c0b7830f0f821ae47458def014600b4026830b00e10c3e25a87010002027c2c485710a6a14bc299830f0e861e9422d8a3d0bbe1d0c308870107863fcc26e856102fa1e422b0cc252455137638086110c4a1e5430144b580021d0c22d8a5a89573a1c0898dec813f02ac04c820b0b1212fc8788561096a1f0404f801d004603ca04fc099041602ac25f90f10b12158425a87c1061e0004308809f02c2189407984ab004206543ba877302fa1aaca289358813f177c04c90f10b12158425f80ab0002082c3808611096a1f043bb809e896b1d0c35c8e8b1bde028c016905306171f1c3e880b2813f0c3c31280f70956005c04f84b503f21e643cb830b0a121e42255d10501e502ae00080990e021e942ef86110b1218948a4815f034606540d2844f0f321e540c693b5095643c42b0830f209a180c05580f48957057c0d193b1125e0c3ca118570800316242b380010956432c9cc44ab8b12159c000945f01324ec42ef86110c4a1d0c7458def08b606540a584ab031a44f42828777240512ae0168d59041605bc0be8243049a1a3c7cf8f4d2902013c80f8071264a2982000c0990b12159c105816f239e052c0a680010e86116e74581131bdd00063a18e8b203237bc0168001201a144c255901f0d023d34150889d14c1026604c87010f4a116c2ef83d9031a057c8b9814d0e86052c0b78e8b1fe637bc08984dd06aa1eec8068b41203d13767458def022613747a690f122f2089c4fc4b41805a19a45a092f3092e001441e87cd00e52d0625f84cd0d6e4062528d13b01711ae608381011b25116e2ef87010f4a02648b9814b08b652740ef44df899a4bca22dc5df0e021e9404c9173029a1d0c22d81a509bb1adc74590191e9a37bc35c81130456173c06289f688b745e4878875b02c6177c38087a5013245cc0a687430b12189418784dd1d1640647a68def0456044c4fc430f8e86356204cc61123720262170c6a514a10266a64874305c230043e085890e0251243d285df0c4a356480c8f07029605ec0bf81a31fe61ae40d090030f3216fc02c8099018a15942e78c0f043a3e7a170c5df0b12139c5d084df18021f0438087a50c2206543a1817b02fe0f9c3128d591fe61e442df86010f321d6c3cb9003061e408c0d0845b05c22d02600c5890e02177c3088053024e300426f84e70ac22e843a1819502f60f9c07980ab1ab21e42600c0532632065234cc28f1e690d463208350861f1e8c1878699263d2c4ea6487428d97368c0898e388a6318940b1875b088252e429885bf0d962c4a3e0c611032a05343a18ee08f7f051c0a5817f01260204a2e80290a0e14142b8461d8016275a25ecc070c3a2a8c60084bd24e2280c3df8c08897b3024600861d1546302c3e087a502e612f460285e718b112f630e8aa3079a30048bc8bff0d421d8c25e88888f83302c30e8aa3181a40a43e04c5994061efe0db81ab02e61efc595461d981218442ef91830c3a05cc3d4800b07ce2caa30ec61d0f4a303255fcabf24be49747e44abf9e863dac1418f38908b211463b4a6da08a3dbc1078fb4908b21142178c7a908b1d344228abf0baa42c42078765110e200c8e58c78908b211423587f90e852116235846f14da21147fb8c5918d351947874c599fee29b44228c7708d611cc23783b507924bec1e38c59157e2edc914818518d209543508f189fef29b44228c7708de3fdc1e483c7157e2edc12381849fef11bc239906494db31dc239846f14da3fdc55f910b879241927fbd065076a0f1c62c8bb7046a091c7fb4a6d88d611bc1af4845908a29b2880c249228921168858c0722022112885cc770c9a1914239846f067e2edc35886a3078e416a880c40518f1211663b8845216310a41da8c58908b0c4c239846b081e2112536c429217129a69ff802894cf0fb488541c7848a071a1cac2af23c907be030839503dd298633582a125d9295e37693f09483183ca6d46338c6629048ac861714ad29361e99120946310b423f49e5847e4c4a4e5c76f23b52116822900108de41a2319c84514da18cc533807b0d3642c2422c84513ca18cc53383e7139518ce31989e5108b002c534463394d21a6c518874f076e18cc5269123108a2982319c6110c4245e431984530f52449c223877714d716cc2de81a726e21e8a530ca690c221a6c518874f076e18848918887100629ac5368a57224e111c3bb85ad0b6616f40d387a30b2a180c31880bd0dda298427f85450a5529ae20a920114d5018e03182048b13177c2c450b18c5229ac5338a31082a4804455886114d21734a41459d8b3a218a816c43f22913db60b4912e9ea3058404190e0939706ec4e54f0b8996125a372c27b0dc9071e15781c69c7f1afc1364bed855a4ca25f4c17f03250d9e1b38be917da0d9478543679e023db41b38f5097db3c4c5f4c37106d240b24d5d2c113560a8c1468e4c97c700c492b8074924b029c3ea80cb0fba201a491c43724dd173e4918a9f0b9e27f40db8bf88b9f2f8c2e78bf112462a7c5f48bd5035a2c948788d2f0ad642fc8d885ad0136068c09a80df0692173ca4e8bf08b9f))) (q (q (ReplayFast.packedGroup 6 0x1f0e3e18178913b06e4509488f8c2218d2429c2ef2611212e50e94588b27176c2c941f3809e1a2410f81f2847f08fc87f4819907a1f3403b47eba44201da3f4c03f26b91f0632986770e8e18548ad47bf805a142a3ccc6db1b510b7e68982df1a1a473c09f83c30f7d0b7e3e087991a0e002c5c0815f034602f43058997132a06f452f917d01c233ac67f92d30962151c431886522d21d7416f47c195ee0f340dd8d0d0c2246e43dfc7991a0e002c5c0860b28b61d3c34d8ca28f33114c3cc94851a191e660dd921b15ed1e5e42e84a68f23471c0ca477581be46da3b9d1cd0b7d1d461e9875b0751152e258854b0a5916762ce93448e77068c313801d00461d7c22480f48ddf4b4c37b886322d2200c375d1d526e91b5e30585c50dd51afe85f92710b5a44a235ed2b30d1f1d0c83246838e0200043d4463f9f9211cc7eb461da27a06322dac6171a5a06522b0c5350e1d14ce30b93c88a634a640cc452f93e22edc0d981b9162e4524548450b8cca41d2281c777088e0fe2270c113016113762da85a90b7616bc347825509c21aca0e8c1d11e5a087c52741d183a208ac52744c58062395222dc203263a51da1bad07f1fae0b5c7da430b8c1644e20fbcc5f21721cec30140c780ba0be410040878792516a000c0c70002021c1f38b7c810f000426e80c70c2216242b38b1327320f9c9e4819516e22e2459d813f0b8a182c84f8892800302640638087000206c452d40018c2218943bb8ba900021c043d28087298a026426e8401018e16242a285df0ace157458993c9032a0d3409f814b088a24040fb84b508b6131427f85030a16143428287e5061602040c683ad048a1a0c48d92170b7e1bb417484af07fa0d4c1ba881922d2149c0d88a6289bb031c043809909ba0f9c5ca44dd836229d222dc6250eee131430141f789ba1ada063c5df0e02162430887a50002026404380c703ee159c2ae845a89bb51841298255031a480c282913c898f1afc05280b9229a09aa22dd3c9298a0d34480921b0e86065426283c308b5131622287770b62317c90b82e907f9116e3bb8445096a04fc3128ba927920f9c2a2860309fe140c285850d0a0a06641ff830b08b6094c12286831236485c2df86ed05d212bc1fe835306ea206440d91691112149c3b186a116d512d60e781cd07f9116e0a3814b20be063404087e527421b6c47b430b829605f40bd88a5227907de06380870132000438087a50bbe18442c4830b07ce53145bf8401273a0f9c5bf874316f2171c30581f7169e1d3c917927d027e1b6ca5d8b3283ef058c1ea81f71ae214c2185c3c3013103ae86e9134818f002c04c409fa9560662043c0990002162438087a50bbe1844094812b25ca43c42b291fd010e05540b1921b013e03145b48b7716f22d3c2e886a10962186c2bd80c6813f486c30892e521e240ac0754087810e061c0c6813f075a027c075cce71a1e340c58385c5123a1af444f93c9112630f204fc0c516fe2da45bc86a114a644d204cc0010b121c043d2809902524b948fe82b88133026438087a522f2473c09f814d013e33146638cc10d46171c89a8bcf21ba48a444493df1905027e662814d027e33042e38cc70c1644d450390dd0e9e2224641920f24522f3a04cc5df0e021e9400083130b12151430880990ae225a40758cc519621a8404f85d1027e05346608cc70c1644d450388530e9e21fc64184c70e59027e2ef86110e021e942c48545198a32c4350800129921d0c660857b0b8e331c5ae860b0c3e458c04f830b00ce2e7c44f889329790c2e7148185030e45cca5a84c5075a05549118c82813f1adc12982550309026638087a50c22026466f8cb92992335430585c5032a04fc48e86bd113e027a04cc7010f4a16242ae80010c22116c2a2809906164f241a6430b92025312055c0572631026618980ab191a291c65d8ccf0d4212c418b80c316ce026463140ab86260c2c5148c81190a1a8425880c318ae12d422284dd0e9602ac3b044dd862612c4350884b0dda485a25ac0bd018247f45a540c38186223a22dc5c70ba2532465a430ba7be02ae444875d013f224ca384001813e0c2c05580010e021e948bc845a813f0c2c05580010e021e94308809e862f186c3a7815b27be221c8b488590bd6503a04fc4b509ba51c418b809f0652240450d44dda79205cc1948a471476530c9e38892896b2914194832102e64ee4630445b947a0ca419081732772316a075c6252292057c0d180e70f3203ac9da8f0c861702ac38087a50bbe18442c492e512d2116c97282b9998a03560628b5c81570c2c05586490392073432b80d525ca1b8415c893081ab02ac000832f063e233c45d800b013222da055c3e7000202ac197830b01aa187450940d5865e0c7c06a93b90016276206ac31f065e4ee451140ab8c52177c308870100020c2c2c4845b096a527405593c1011a43ac09680d5037e37c225ad3c9063e12f222dc625229224bc3ca8ba886170c9c00041bf82960652055c93f001623e204fc325065227d204cc44f2291000638085df0c2200048e7817b0132122c2bf848d0f21026604c8001239e53243a1808d0c22162431287bf1ab246b2000c611273a000404c85890e021e942ef86290156027c185856501fa1d0c105816f1d1637bc016845b018a06fc3f587e90f921f4403880050165) (ReplayFast.packedGroup 6 0x1a444c6871311ce26bc3b6843321ce258c2d6874f077a4da44d284930d221db4204842d0cb249ac2fb87fa8edb1c4c21b8691135e263437b88e70baa25cc1e6876d12c61d3c45a89a5028a48b245ac9af0c2a47e43bb9483173626ca3b6c69b0d211c4e37b9379002a009c30890f28def1a44313815f0dee1db42ef87128edb1bdc348938302be10dc313898d12e626cc34d914912c61d7c20783b70b82213c4d746f787ce1a422ecc8471156134221bc691086e4e0c87385ad26d217622a7c54f119117662ec898511c51bbe9e9933c8bb322d44c684090866181c2e693d3123a437444490c7130a257221bc691131a100c48c86f7086e25fc3a6897b0c124da42d685d912ce1bbc9cb894c8e271a6c3af44378dee12245d08437088649e44a944378dee4da42ec85ad123218542448ba111e647e43b6898d0b9a100c3a688ef0c121c4c21b91b523191c4e37789812792465237bc9190c521eac389899b0dee26144c946f78cb2191c39f86f6916b26144c446f78c121bdc0de81bb0d3622d44cf894a916b110c93c8a531169266e38986590c8e1cfc31489190f561bdc4a6844324f245244704713923225fc4c6898505bd1bde20186550c9e0b0437b8713216924663148915a24e16f43d891de920b241470f490ba3be24162de91269053266c4824691880620a4487854d131a17344858919122a182434891e0942b1cfc85949ab9f8e4cf2485c57f120d20a648a9379131a26ac482890b0c1611a43bb89190e9a0f0c03c88890eba20a24d5c98d26f21844485926b27ca245409f93851231268e305899f88021fc24cec42b08124b6a4cdc1bb11ad1bae3a986f10dd52666244848d0ad6183c28d498d9322261632a86471bca14cc371457f8eee1894246857f1839247e35086a3123d25b60dc890e92a706ec4a9495fa68a26224a9c1bd1169151e2a388e6893b056424e49359f1e3b0c1438fde91df06ec47748f3837623ca484c40f2291238647088c491cb4d0c40b937c889b11345d648e183722382218c33d0861232e9aa89aa8e7706f43194547836e2332201c40313461cec3bb84698c4218445d44403933e151c472895312da24244cc8403113e2184465899c8807254c4b6873b08d2100ca4e893488d324244cc860b08d1242624493770e77151c47289530e7625b2465c3cd0e9a01e239dc1bb1335151e4a9896d0a8e24244ce80c50362232a2a3c98d130a266c2ef862102be4ed450a895f1eda068c39d83930a8d28564c2899b0c42177c0af898d06f21d7a4c6c9850002266a4c2c99f133a12245d089990b86254c4b6800b1212452420789851346213c230830a930b254c4b6800b088e24224a9c409246626124a7d2b726c20d8c1b48f5e9287093c90949418a8a4d449a9492999a21bd46324927855e0782452c67f22251be636086f8906706e431948018b8e4f7a2e2c5c50d421d822dbc0370171151e2ef90bb0b1111de0af93e8886f253c2a38952877310b421b83b913de24a406c800f250a0de42048477090743b413c865306b911de2048530886f4e0c2bc8379058207a421688a5076210dc1ee8fa6886f15e4216837907720b0445283b1250a07a420f843708ee251c06c800f081243b48b68fac88ef4a141bc81a701c216dc70f877725d60ff49c3835c886f4e0c1bc83dc877310b421b89270af24e0c46c83b9039a072c0e783fd090607543bb8477259a251221bc1cd0396037c21b833d0611120e2bc938311b20ee401081cb039e27bc8f5842d0b6e249c8768945259a11d40e5857913de477c216928b124e251424183ff083e385a2cec54d0de216722f6c6a11069134625885490de24a7c8e8409f841e3fba04cc09f1832026434d8b3c813302642688ab4813f026455a809f167a13460d68b06813f13446268c510e9e027c2e88099156a05644a1894115ee05cc0db8a151e22310c30d84b11066221c40188590af617b46248801234a315422380d89067026455a918718a1134604c8ab503762c1a04cc98d167a20cc2688a15013206f4626498d813231344c684d189a22c1e0b98af7910630fa553c74f20ad22c61e9921090674e0c0b944d1928625042688b3d0b6a30fa268c099036a313204cc6830bbe22c44198a15013e155c62886a10ba2114c04c912d18aa2cf43a68c3f0aba310c55384d0916318c43078c3e90674b9461f478f8c2e464a35fc80322d21bc42a8878e8d0b0bd41a6409f8d7e45e43428001188245e457b8173160e027c34d8832813f05cc197883314a6027c608483383622cca04fc75302e610543088629097a44944588833075e027a583d17921e2282a57bd179000218449359453027e30fc6208c3d270a30e2529c15f272d1afe61886850002184461a86bf02e630cca648c2f23264e1235fc4530d061a163428aa9285a05cc5298685285a30b461880c50d7e2cc2531c44f24f1294e0db8a088d0b1a145294a618b8e52ca529d17915551a16a168684949f0bd417981a68d0b43c48bc86851415286e0058a7a8e7b220c616439d8e7a0e748874a07a5561f7a4eccb3b0d422cc24cbcc2b141524c63058930886310c42414995814613824c7d33b267229ea4c6c1b31429142e018850a92d33ea41128f98927f04d4096853501f524c62e2891c92030c0c98e48cf807a054a45dc18302fa16fa452d31b034d)) (q (ReplayFast.packedGroup 6 0x2ebe72782891cd90dbe1b78baf1e05318672f8f4f05023cfa62bc29b1aa92f9e11c9144977b00fc0ef4bb9850239225d8c05521ed2ca618981230212319a58fc313257a0a541498ec2953714bc23e4759885e1ac409b8759242d29e6349931714f11d4621a87509523157431a4a7982c6438435b49f18bfe4432397c5590e5d15c6779857090a32ca45939385164114be1a1833f152214bc29989f9163e06cc5f0452f90a210bc2148a9108e6103c297833506860cfc2e792b313e229e459081ab0e022a6a53cc5cf28162ec453c91c9242a2eea53cd2b3179a1d0c53c4bb18b8e22ac43093df0e022ec24f8c9f113e62804319943b10012a6607390da952310b442848158c9a2052428cbb9152211e42978343067e14cc4fc8b1f035606cc54c8be11dce2144a1a813f17cd2ee6548847906860cfc8a4819926d618444fc8be103722a625dac3f522d60fe2169ca8f033107b6169826722a207b2550c55913f12a46297840d08fd29e683283b50b9d14be23d852f256629e423a83ad066a0d0c19f87011dde315c5488bb50d362a825dac42317722ed434d8b20976b173c2e38bb497731a6c5934bb58de64a5a548ca9117722ef45dd8bb5028a4e1262bd265233114be53c846f08f60cd41a1833f0a5e315c1d685cf07ba452458993eb0e96318c63089d5083a27ca631cb23083a2f1a630c1b318c131662ac94d298af0f4c34d89ba94f30d0c19f8a7907a6315c21989ba98af11ec23792b30e86423a550caa1165129e6237833f14f245241ee4a79875a0d0c19f8c571632275462a8a7921a21d3c62c8b2318c31564a698b2698b3315c19f8c5514f211ec3804c57867e0f7423d870118ae06cc2998be098af0cfc1a1853313f131560b783dc976327cc54981ab16312c4e9878b13176131463d48634989b469406c4c49828a2a9a2f4c5e92529310e3bb83fc987f257c7a58fcb050e3a1a453c60b0ede0f343a688a700f130be1b08f94924324846178c3f037206ac5b14c3f924206dc6174c35a7aa09e218cc3bf0632119a619d37d222a0fca617c921185e06ec0d689e6985f290c0d789dc9847111c6114c2b85fe014c29a8127183130763348037092d306605480f4981f199c11590b6981b190499148fd814a084414388fc981730b436d8ce8980f1894311870e838700b40e146b38cea09243594c058cea09243584c019d72044c7124bcf84720c1215ac67b056a145a5dbc2f902592ebe7b083631ea52eb63d2916e974717342e18d1e973f156451b4b9b82c643625b5c5d725352d062ed929a967b19ec94945e58bca1b9a58bc4bb24012c4e5de8421162d07c610c81f0960f0864a5381f095ef0b34405425b84b6027c2bc44e1a27e138255ac2c92616201a164c2c9260928c641e87d70175283e12681e4939706340a941f18d1207c24d9c04110b526be03a858b800a02c2167c2cf0b1526962be87431aa1266e361870c931b17cc0ca4981809a042403a497f8be606620f6c05105ba07b22d3c5a50b4d1ffe3ff87dd019525ee13f8ea492d325a44bd8e6d051a39fa4bdc2a3051e3f224b4ce871f960a2c7fe4895912a4d3c1408fd092c722547f8495f92be0a4c14d82811e79257e4af8e5b04fa39d24afc283052a3932492c9251991257633b916092ab1904321870a92a315f49fb494d9f8a42b410f8e349297007401180f09283292c2ac8ce4924b0b7c6884919815203c216bcc6905ae4bec78946c18032007c07842d798d24bec1b58f0084d31b0416b826880e301dc2ab807091fb1b0416b930322a209aa1f8c3f10c05128e016811700e908f611e84a291bb0cbc18f8a20917b030447e891912a2157430786350c621e942ef8999129a23740db88bc9233030447e848b091a1954327870b0a7615744a848fd91fa03042448e1312a123f64aa88bd123206e40d988dd270623f248cc955117a06f44a642db85b62492479c447240d23be7de84bc8e27182c38946138076184a473c02d26212316216928c8ea3058c3a848b5881228c244dc6691e15214e19e91be8feb0a4c8d047e7855a1f9a262c0670989090e121932c8fc74d7c06045378bfa14da284c0ad0a111b4e05686d28f130be40f3864b25e91db62e18a0e8d3f174c3f142578eee1a7a024c25700911c4e2e38bae8e23175444d41fb878607ea2a5c7891746152a37bc3d308f90d663bc835888bf185c30a845e8c2719b43fa81c08947015c4294305860a4bfa1b4cf59043e3c92117c3691f29088630984a2842b08541108711045e08b46e74221842a37247cc82311f51085610a8221042e08647004221842a378410f8fee842b085410e821b1bd5027e110809f1e82085410e8f4884431bdc4b4822104523e7237bcf251e4608bc797409f841a084c04f46ef8c4e180c2d9912e8dd302a40d346919f1e3c7c1b490368a9f19ac97844938fb21f3a234c645235110de21693e6880710644e541718812308a060c0c102e2102400a802703ba064a0b8c1711106262ca29898d08061ba43fb919f075a220c4a0895f10ce218448f87628807220ca298171081210dc4c6840308d22334319854f0ddd11a60d9898a818310dc0cf898d080619640118647003a124c348897308d24de43bb873f018a03cc46280c10f523bfa348c43700162632249c98d086e03140da934a82e305c421bc6f7086e) (ReplayFast.packedGroup 6 0x5242396c3b7163a520a061c5510d42030a28cc6a10aae458c24785190daa1dc2268c6f10e5a21e48b4880309a121ee91883f890d7114c54f485f825249ea424c5c7109d0ff63bb83fc908f00bc60747f58062226a2fcc6670fe914de2fc853683b34ab40ec48358416385a3b6c6070ed920c63058a60903b102c53341d180ce07422e4c5c91101021e0a280868f7b002c4dc478d8e6e2d023c1c50514c91dd687288e48ed3122c246830c8aab0d0409640f98aaa03e23acc81d10611cae2be844b22b91ca66378c9d03d22f82381c53d01811bee8ad86e28d3f0f04544463781824a4231ac41908362d1230fc95b117a00a22f6ccad17ea07a463d42c588320c7c87a83af0975018e2df82c500c517ae653891c8ba701345f144d58d4a135222cd06908b241122d1c125034d15c663190008353477c22385bd03510ff622383fc8ac30ebc563454b8e0e0304381452d8df603da195c32f065627ea248c0e1092114ae1ed889489fb449c2d690be88931cac43c887b22d21d743c1852a818712c406143cd8bc2023ca56439d83d23eda1c2d3d90ae50db63518384864b1bc42a540c38642030a18ec36d0d590c362a180c082e31fdca1540dd861a340418e80dd061a05c45bc869b270610b42048eef108505c61868d0102e206cc319417182e2340c06e8d07064a10a49e783d317362f7c4ce86b7078e31b42118bdb208d0c961868d011a06173406e8d07193610841da884f1a0905c618681711a010c76660873b0ba62de406e8d0713de31b42968d0481bb0c34680839d16f203740b8c1af15dd037606e839d16f2174c6608d03085e0c3468081b30c6610243a1817108fa410c1a283c717bd05c61ce8b790ba6330420490810fee11ec5ef8fff063a0c9463693b9187103761ce8b790ba63304682842f0eee0c346808989130e0ffc0d9863302e20fe42028c39246a0d0ca578273286229340bf90b90fca04b406e9386873b0e741f38aee873b111c1868d011312261c0b78d03073a3884219840902e234142d685bb0b7a05940d38c9b0a06182447980a90e9e0ef48e68eef06ba064ca6994310c8a01148028545067e1d642798ce2873b0c3468081bb19810c361ce830d0a522de21cec39d285a33021cec4530f5234143808aef073a330468185d5079a13f4683876f0892326c77984150bda338a27ec30d12162de21cec30d16f20e7431b85ad21cd0e761868b79073a31b421681a701be03bc2b8439d861a2de4940830d16f221ac68386f30582158434d842d1936107c846430d861a2bbc38084fd0ba6330468187a51a0e0e74319830d15de1d0c2d185eb149a326c21083b5200611c47f945eb9a0e11cc297847b066a0f1c63684232091168e196832117be31b43fb917089fb174c660839d0c66341461c86e70db60ca46828743080a407c23c907a873b174c660830d15de177c30f8d051a0618d46838bad0f4a17dc31b9273233215142b28ce3193633dc0ad839d108e21f427e8c390db6295c39444fd99c612c4681874f0d4217441a184fd076a217a27ec5eb1b06357429394190e32361a1cecce30962340c3a786a10ba2218442085a32312448c8bf8d8317be0eb403384fd068a0e7231acd03061a2bbc2ef861f1a0a1dbc3a690f10b12338c2a285650d421ef467b430d9a061dd45ef81ab0c660c349398ce300de1a9c30886b70d3e18d40958e2a8d3f174c66081ab0c660c349398ce30eea2f7c35383cf00de055c35b901b064a30e49f7861124ee04fc31a8cf70a8a1a7a186c77517be174c66081ab0c6634143d28d071a061dbc3a685d5079e1a8c41a876908461084443888918da326c401875d067a474c8f086ed19ee224c071830d18711dd62e98cc1035618cc68287f7068a43c46818ce30d4217543ba87a51a0e1dbc204847d081e20d41de842919351dd66818743221514a622387770c4e1844535912e889311242948c6c88931dd431981b108922de23bac7750f1914a6294878d96f2174e0058d028a53174c577878708a614b431981bd0a5234022e9c1b7035a18cc5bc852d8de614b44578d008a5b26244c3852d15de177c49785888a5b3c4467b90f119c612c43c688ad10921dbc2e9852d0a8a344a3c6c76f27121e3464d840f1ed922be3b78989130e18240dd8aef02be24248be93e90f1a338c67b88bf115d14b6293852d0bd602f48fb81a302d2326a689c7870c22114c6284cff8db62f9267dccfb19fe3da41518e5899ff0a7c1508ea299f73aec7c3829d20e531fe1098dc88f7b176437884b10f7931ce6398d170dea31fa639c6f318e5142628486028f73175c3dc844b186533ae307859486cf073c0e4836699a338447b7822b20ed328e754907d051e3f5a642c40527ad320601e812e98f3381c10f8fac953f07ec1e083bf153d31a60fd90c2975303043118ba8985f40ec617906498cb4c6c98a812c98c7318c7eb82971cf1318e140827f1d512afe9fc8abf290e400255fd24f04fe3d3a4bdc48b091a14ec0604969957e25a44bd827f05323cf24bdcf4b051a3cd24b4cabf24be0a7c9dd495f92be4b1414882971cbd257e7548f6f05264002141c9690506257c140897a92bf0a0c7ea82971ce90a0e14c829b050639c234cc95f0d31258e2e6862a912b22544b14c3f84fa0a4c73c4baf9e9e3f341438e8c8d3330fc5d782a10d31))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64ca04803d1ede1d24835866d25e6132483b82550cde36c426e8540838b04ac2bb410980e63aa411d80330ab207b40928eed014613b483586690aa64bca074c66525e502ce33184de80e7384475480330c5203a40399077016641c42bb812901fa064c776804d0212522c8354109a81238442668e111ede04245f1819d84f61b9a059cea901d2020c03990771c22045c01680b30e361f4c83f913110761efc835914b0cf23dbc496827b108d020e05280a301063f5a039ce11005a00cc314866f269208fc7eb8fb5014a013c03990710aee15bc09480fd0a4a3bb416a80cb0fb61f444ca827b050e30343598f6e80e7384408b866f047e3ed402793491fae02940e2802d01661f4c3e7883b0f9201cc8358141894a06743a440739c22121c26584950f6601d4039814102123c5484082b1102d03a67088ea9006618a40fa80fd01d241c42b781290a4a3bb4133907701463844026802d006602cc3e987cf10761f243ec850b019241ac0d7914b19a2239a133c0331c2207d40948eed0c5215bc29280a31c22013407e802d006602cc3e987cf0f921f6406481af11ce082c35b40e9a0fa03a411dc72120ed03a683e803301d2154c60540e9a0fa00cc0fa80fd005a09ec07480bb054a1f4c7b79131107619ac97687f5042241ac7da8673047d07d6314857720e2045c0f6c553149507ae83f88fd1f6904267088f6f19a20844337823f1f6903a67eb907d04f6029415e8e3f2296201c835913f0b6d03463bb94a280ef0f0c34f4033a3de00ca038c3a3278900ce019869b14ca09ec019819f00e203f4697890b279227bc75488af0bea185429280e11c32513c776946320d6028c7da8c6f193a00dc0f5849280e329945268071088603bc13890cf176901c60848a6504f603440f688dd200203a40b78071208a0ebc1e18ca880e3082c128824504a608ec7088f6f20ee3ed4027802f108e1fcc3e5807700e212fc52b40e981d22ad20f6c109198503461a780d1200104265328433116a231419f938307b903a61e08560814f1dac0c94083a5de3bb2019cd7914ca09ec04180fd1d52029c80080e9058209c464c860d1fae19ec052886f100e44fc058802b006600b401b8f151c2241ac88a93e309d6117c39540e9814e020c80080e910fa330a076c535241903a65328481033210a430a941d18ca1ca2053c08314ca0cdc1a18635014e031468440a7881e0cdc1a0834306262d145b18b23014e09bc5c986f320fe255440a80e9150e0f2c233882d1006100c5c840e9a4361d1c84040a796462d146bb8d7908a22d4c0f48fb5120201842d5879c8107299426993b901064004053892101a203a4076906905b60f5422c8cc281db40040688a6504e23f5c13d80ed1dda0c1c180907f1f6a09a440287fd059e1c7c2f640eda002034452c8111021217b2074c9e7065e2d8a068c0d1065e0cb45e940d18656290a053c083268e134a041ca6509a609c47eb82c1149a149413d83351242020c83481d52532029c07480ed05ea0bb483f8fb50d160b64404882b0df2034420d8cc281a3243c3f2819a814f299404192350c0209c41fa9069066a0ccc7eb93b905822934292827b1dda4f64053826705de1c1440288071f6a1ff43ee805101a20b6c1bc81ed03ea1a2483b86b702c635dc6bc84b30bc216fc358838f0cea29b216dd47f19ba1084644408394ca09c47eb8a4d0a4a09ec17882f305d63bb483f93d91f6a1804028887105b617d45268197020e141c7088083140d18d683486c10ece09bc31a89c519b91d9ea398cc28d832d145b18635082209bc5a944d389a6299c5bd45eda0e23844049857689a7299426985ed2002298453545ed867e14bc2f690690d823bb49e1940d1c2229844f38069150d1b060d08bdf13cd17b62178429108a1d9c92486f303d241fc4808fb489a72994a29941d09a6400452c832d17c1134e5329453283a2fd43f08eed163a1b04a29941d08fe0f4c98d8bb51f6a09cc2f694551d52134c0898e10963b10a498d87298e523ed23f0cb1d0fc2281a58ed06908fe06841e98b4516a6107c5c947e1885221142378f5106961f84100852f163a3ed40f48b5297eb4fac1378d7f0eaa42e40c949fb87860efc5f847e1946627ec10087e097bf04047544bada5b233e2249c0b109260322457c70f20fe2eb437988ae975b345437a8c7a96f306ac5224b1d834241a408680bf108a4002577c9df0d4227a255ac3db20892a7e1438ea894d72d1419089e694cf29640d88cc294cb1b9c099907c94c329640d58af094af15dc8384a4d94b215cc67c855120e1281e52c857719ca155c83849b993c206dc540499d835a06c44c4c7bd139d261e568895b835628f2099c1331a1524be373827b25a219ec7eb92d7014a2ad483f491d8e4641da484c645222123ce66f80c516cd23960628a7c917f3a4c7aa82a12081112e22586fa917b1dbc2e448af8de231c231ecbbd03be010c0c245db8c7a48022c9c5db21ca281c2c94885883e480243dc6db15e91e3636d8cc68b2f176c3c68596906b1bcc3788c5c904b1dec43d45d99156209444244d3868614bc23d8a331442107c41a43258d4217442ab874d064a176425884d110820424269489b88e211cc7f448818542408231ad47b0c6a2e4a43ec31f18dd1f8e06080e10fc5134635084d08bd7171c2f547718a92) (ReplayFast.packedGroup 6 0x21ac1e28ad885b308741098f5481ef3ec479382291f4903c636980a901e2016c02f853b21ce03da16ad06d1ece0a8475040f1983203c429d85bb21cd02ce05180ff01650b3e3138772858f47340d142c397a606cc58d40bb802e09e205bc7d1000702dc00180ba84ab093412a429596020252135c02d00e90956a258192849f0a548394243848636e41188f68848708941118e0e84770e2c8b6423989160c32116c4bf095107d607e80f083db12fc35a4033a46600ca0f5c2a11d51079e0179261108d032e33492f2810713948a540738ab207b2019c08320d601cc0198039136501ce041906b0066079c02381eb2002419c6318ea900e600cc041906b03ce011c8338fd7014a38440f59001022a00b425f81f520e2139483b80b101961f4a0fac03303ce020c835804703d6400411681f50e4e41da116c20b0f7507d67088ea903d6400408a808320d6079c023802d006601cc25f80bb0fa61f24251804f0f7608e47da41eb810641ac0f38033056243920f3c08320d600cc33c9081223e454c36641c5932a525c4c04033810641ac039907d0066139c276823b20e103261238354806741f4041906b00e600cc80080c920e2139448e40c99c223aa4039808320d641f4064803320020a6c0f38eed022a1a04023845f23fe07240168489097e02ec3e987c90f6a439410582bb094602a402593bf033500ce039808320d63aa40648033026f09ec8724033810641ac7548073019238440198629038a41c42729077026e079e041906b0d02011c754802d00e612fc4ca87d30f92414c10587b4838b020c8358ea900e6032434080471c2200b425f811701761f4c3e487b5041608d4251804f1f690326708802d097e3dbc15080c920020454111854f0fe644fc3e589ae81933dbc1508e11005a00cc31480c920e2139483b88470fe644fc4ca81379dda217c0fa40c99ede0a843358e11005a045c38b80bb20fe1f4c89890b7041633443398136810701cc75480c9010600fc12a9001038a41f40a08073019212fc04182551d5240040e2907d03ce13c483b80330c524b447eb824f006e1edc3e791432475079e8008ea920e207ac08e8037048602ec31d86650f9e41dc8a18bed03ce3f5a0e2c4bf0cd20a6c0e28243047e040c83880a51dda08b47eb42558106032412a907d04cf19ec15887e884ab020c0648073097e3aa412a907109e241dc133826984f64792133c669006618a411f8715014641fc42f8eec84ab095413d828f0fd24ca47eb864320ee02d477680e9814603a212ac669047e1c5c05280a320fe3f5c77682a525d5020e0648ea9006e01cc25f80330c523dbc33680832002257c121907109e241dc2fc87f3227e1edc127c71d1dda41fc093927a848700dc08e80b9983e02ea041cea900e6032405c907d1ede020c14394571fad03a608280e881073aa403980c9017241f40418f6f0cda12fc11fc03714a2125a05ccf6f006e12fc60e82a1107a1f5c05d80b9014a028c7eb8eed045a046c838422d89e230ac83b81f58e2a41fa0f5d2d10ae1032e11887c90e3a01d44c0907f009e3bb46108fb481933aa403980c9200212fc70880cb022a071483e8037125d079e05282c304d63ed416082c70d2608e40f38eec838b00dc14d8a311839032e7549001022a00dc7b7895f044607045f187f3000a4c2a064c0c9281203247088ea9006e01cc25f907d183a20f43eb87cd019609ec1478fd722823ed40e29077043e414c776871525d641fa0e2c6750492078c0c7c0430325032e08980ba81933844754803700e612fc7b7866d019241f404180cb20e20674041818f20ee211c27087f2831f020c01986290cde4d247eb818f01621f4c89892f10422366c7da418f81fa03fc2b98eed0a6a1d140f540cb822e4bca064cf6f1c2200dc60e82a10c2620f466882110fae3ed44ca87451dd901ce754807320020324065906b2296461402084ed1ede257c42e9077006a17e43f9913f0f6e063c7769071024e478a0a0c27b2801042605181f100a21ffa065c1091d5200dc0648073200200cc314814125a23f5c63180cb20e215dc07e892e8197029401b811d031e03a43e790772286032c164907e82833aa401b9001006618a47b7895f02821fcc89f87b71dda063c96a9070831f047405d4141838217e4105820d20ee3ed433790fe821304248388ea920fa19a40399001053600dc06480330c5215dc07e812701763bb40c987d3014604fc41d92f30936172c8e040cb8d1a032a084d07d00e61c9480040cb849e4672064c0c920d60504708807320020324835914b1ede088c4af848902123aa401681151aee35e483e82bf0a9e1fcc89f87b701623bb405080a51fae064ca2781cd008a18540a49291031d03267548073200238440e280c920fa41c40168115006618a42b7852503ea4b447eb8c63014a02c43e791430fb20b2483f85351dda013416380ca83eb123c7548e11005a400408a8f6f12be088c33690b70fe644fc3e580b1000a029403a8fd70ada1b248aa9076819341c40168115006618a414d80bb0fa61f3c41d87c90fb2142c38c907720fe15bc29285351dda013405180c901960b0416682d11f6a41a41219045045a06bc47341c5821201cc95141099d5238440fa803281d31324074407380e63aa40198629038a41c467081090ab241f40f68083024a)) (q (ReplayFast.packedGroup 6 0x490c0a9809b0272102c37384b520be0f6c120875b08820eaa2a4c509035a1d0c0b7807708121ea424a90f101e6019c85f856b236216b409f803d2486147c12b83db0b46415427e8b710a922e0a2d1c3db16a22d342d0c54920a91506697809b28ba00f406084ef02a60b1c2c193b3024e190c325915b0d5e3fb227ec1590baa13f2286c1ad02de1254079850900ee2dfc5ca90f116e61a8403385e7236204fc01e87630a3e167c2a48b848a13125407983eb0812111c3d444fd82f207f60fe93de892b1a4c000849509fa26243498001092a1504345866c89fb1a4c00084950cda12543498001036e19cc0db84950d2600049c844958d26000430880f3003a45e429b4087828a075c2d0808680b318842be87750a121a6202ac05500b243da0b2c19502ca233a00ec495003a1e4224ac791092a003400d8053058d12be2ea874d0bd2021a255c17312ea2d944bb844709fa241406c85a3034e1b9c975803f0d310fce8d9913487d7069c093854e85eb0f242554221a2f2183c2eb822107e64d0c5b58a41012e0fac9b68733176103ee66488bd01b903ce07d84af081203cc17a86830f52112c0d282b881f712bc204861101e60bd42b592e50a1a3144097869f01f50e361c689c28d3f069422546959c2a2b6a2d3cadd0a4f0ecc64744af88160bd42048173095e03cc1ff868307920ca227fca4703562d9a194c9c315b60ca436d86b8895f102407982f5148a1a0c3d4844b15b206940d5830e89570ed4565444b984e430a1c6c3c914890c3e1e48b6481e703cc3498611061e13f429b430f85ea102407982b901e61a4c00084090d29096e4728ad881e703cc34980010812096a079c2f50812102c0b9869300020ffc9db86db01e6291451e91790dfa28ea079c2f50812102c0b9869300024edc36d87770c221884079857d0bae0e5c22589510a8a12ac18784ff069a0f6c222875b29721bb438382e90f0a310c5af8879071a45a42df84af0a4d03ce308819505ea1024205817306521a4c00093b70db60ffc35c84ef16021dfc450887f0d3e03cc2d386c08d3f1a7c36583db29721bb408787848d971d0c6d681131c851b060d58b5c8d732b6456891790efe2b3c45085570d424dea08fc11f0d721b2a08fc11f021a04646c744ab865212aa35ac83512511ace05482f925f9172652485c9148d041e0838d970202369a083c113020e38f234fc6b30d3d18063008119023e36522e4c76f0b911ace08981071c751ac64c38b5c8d3f36540808da4889715f422545c98c6617244e1469388121ea2294c905088e0ff428cd2eb034d030e0618ab88a1b15ac09a45058c16146225ac6db1666002c61e40fb8bce03ec85f42f588a60bd425a87a909fa14a225ac2f508a61ea434181a522ea096a187ce0302263a5a12dc1a507b6184420587770a6e24148938447175212d437791790a1a059c0b281a70a0a21b43428029032a010c12c86b704b50bd6229868305ea114c34987a9061e1a5685f856b0bce04bc09a80fb8b5618443bb85a7032a441c58080fa861f0c3c193c45315020314579430fa1e2184420586e7035a2ccc36d8327072e1d0c1878e2f1126429484c88a3099621540eb8b6c864f43c42b283270db62df45b48b770ee2532c449450987da1422349c66d05ea1a4c339c98922f2114c20585a70ce62b844ce8077151243ec3b1917b15751a4e33682f50d170f048bc84530816169c0db81ad13ae27a457789df13c60c9c36d876322f61dc2339ca1b156519b64ce89b88b4f1844280855d1482440c62887930b4d19ae305859a8c77111462142f585ea114c34145b7835a2df217ac66b0c22114c17a840b01320f0431d850d0a6d0bd633582f50b6d19ae17a8b0e8ac31a6c1ed42f588a61ea430882f50ac214de3bb8447120a1bbc29b81a68ac3114c2b08663818a2dfa2a0c1b70a810bd631d84530786102c04c850d0cc60bd2286c7770c1e13f422381a50a9e069c377890507b61434975868511290bd63bb860f0ac242fc2b5812f236216942d59107026a2c0467580fb81f60bd46c046638bae42fc2b0463b88a61ea231ac421076a213a313c53b0bc9166e3b7859a80e31dbc3a680711579183618580dc8c0337840898e7c8ac315842a045f9822204746c74117822e38e22f6c423109d14ee3a6853b2395179656e8adb06162b522e5c43f22e916de0d68b948adb103c396843f159915860db93908a9f184489785ad0c6115064f581ad13a114ee45588610e21141e28381b703622a22283c9cf035a27a2278c1ad09db27b445389ea89c3133484844df8c16171c87c44dd805e08ac2679327108d02ee36482a905c602ec371432b8d2e0bec19544d38c2e1792254c67b0dc112966708bac894700fc3da448b89161234381449b801e419a24bc61724d5125600b921e831716cc0c54493802600940a94295807a0a52243c69705f609da121c2431e86378c1158ffa86570cac13b42058d2e468c84140bb8c82190c05d820488b3153c0279326879712fc2bb43c58d1a14d487743a3807e4ff2135c04f04d50bbe369870f04ee4bac1774355866a0ce4053432b84de4b0a11cc659091a152c11c430d9f66083c820430189962502178cfcf20820a247aa42ef8d2a14f216cc557128103de07b82d9207e083c7b442d985b203da176cf691b7208cc7aa42db83f6) (ReplayFast.packedGroup 6 0x2d0a27ec41f109d13b631988490842107c5a144b1895e0eb41ee94530a6612c430485cf0b9a2a84315886710c24f7c58c81b313e512c629984b116b213640d98b8089b327b453b8a270c66445c5ce8800896314cc3048407085e1ddc22d84b1145a156426c81b316a913662e686a30c5613643b144b1896213b426a84f183662d1a276c74f18b113563a181e906363e7a258c633143e288c25889e889a3056c2108e23226d130e0ad85d9226d12d62e685ec864f10740f48327096310740f48f9a895f4f6c3fb43838e9e4f7c20e838280c7058c312875b00c61d42255c1d514d1127615b82bf04ea1b8211cc0c101c608e224ac74f0b8901e61dd80788473191c11c44918d3a2f0a187c30f2089120e03684d488db156451e42e193ee0b82225c71520250fae6cf8e9b04663af21e2c27317690e5e2418bb48653111c192432788f63ee2192c9050a32140a043c3c9010d0b6e10582da8213040c0844317a2ea112a16cc0fd05b105ae17f83c480cb05ac032430f88da226a15cc01d0f61081617d820484b700843c1425794f24caa110c95d0f81070e10f81c282cb0d0c1a283b882b306b45bd415781c243f424840fb836a4cc2079cb1f257a220474640d5975e30fc63040c39cf20a8479f409b8366230a04bc1cf039a0ff203bcbbb0dba31aa02cc1bb1515015674d8ff50536418200ec409003a0164662801d00aa1c0404d8097064e025c02c801d0b6d016604b809b003a035402a80770e861c0402c83c320ca09bc1ed409b812e0154380801d0d620154380801d0cd9025e3088059003a14da035c2131ba5016602a83ff003a01649598409124a025c03580dc812f1c04579406b917a343a02cc40900aa4acc00e892500d601543808059003a0ffc04d90f101aa2b8c331809700e1026e4e3863309e21722035c01d124a01545fe85ad225e103c2eb8701003a0ffc0358627198d01ae02a8bfd0b5a01ac897840f0bae00741ff860d00aa223c5fe85ad034604a48978701003a0f0c205869b07ca0264373852a80d701545fe85ad225e103c00e85d700b20ffc3198a5d0616249202cc40900aa1c0402c801d15a2015402c92b3003a0ffc07d8cc680b303f402a81b7256601642838b1116061a6c58789a31591016602a92b3003a3bcc5718af5012e01c416f401d80aa183c8b7805524e2102402c801d148e291402a90d31476270c1ff80770e860e34319860b028a17ac524826f14520f6c0ac874f1ae6130a02cc01d00d6273c02c87bc80d701ac00e805900aa4acc1ff8633035a13b44f4405980aa2ff42d6912f0d36172c1ed86bc803b007402c809b018629f40798ad300aa434c567855700aa434c56784b115b2174413783171581030e04d805521a6007402c8acf15b2223c5fe855d0b5a44bc569844f0185026e02c801d15b22b7402a90d3159e2b6c3b7832501e62b4a02cc05900d7015413780770e86026a02cc32f003a015486983ff00b2055c03581b10c1e2a245458a830aba140431785051509055e197805521a6154403581b1151a1344544406b836229fa02cc01d0c1e01541ff888f17fa15742d685c10bae44bc207805915f62bf457f830b15f101661ff840f065e01642338195078604fc5878b110cd62c0a02cc40f065e20b435f856d162100760db801d00b201ac2ab807703562d945b0830f0d4205142cf876280b3015486993bc803b01545fe85d7003a016403587431c69016602a8bfd0bae223c2ae81b721a632e46598cb500b2242c65e40f38c1e0154548409b87b645d4832407780aa4aca02cc3c90de212ba02ac05900aa01dc204869300022b4202cc05500ee102407983ff00b24b9485f85e70b5a2b6412d83eb081e449c2f2405980aa102403b869300020ffc205832902e5015603b840900aa055c02c819f057101660ab805521e21844079809b291a0e5c3dc812b00b1026e20480770d26055c02a90f102de1844079862116ba0fac78881a50f2a112c1ed8195013604942a041578d260154878816502de01dc20480f300ce42fc2f385ad0b8246c409f803d2486147c11080c502ae32e466a893104ae215c22587c2844301542f3840900ee1a4c87880f3236200f428f816f248604fc85f85ad00ce102c893825709560c3c27e8b4a80b301dc3088409081601640b9405580ee102402a895b00aa01dc204869316ba184402a8536812f182c06e405582de01dc308840901e6019c3d48221092a175c44b9179012e01543a5875b0eaa112c9f98b79027e2e9a24ac16502de01dc20480f300ce12545228633071a021a24ac1ab044303cc0b7801d02ca01dc204806716ca2774187808716c245e45ad85570d421d8c2cf813f0441021e2ea860b010d05960b280770812331a0b2c077081203cc0b290f10bce15ac8d8803d0a3e43c43088c511976335c66f88f3199e12c4350857b034a186c24e8c8c82cb03cc0b7801d00ee102427f401d8c2245e400e407782ca125403b84090d061424193416588121a0c03b84950a121ea407990f10c2242fc2b589990bce46c42d6874309de00f45808dcb0a3e095c1ed917502ca2b9c2d08afa82cb43c40628a7f0b422a0a04dc165034501de308849500ee179c07990f1072e04ac3dc948d0a1206b42058059166501de0b78509035a01dc204850d0f52125487880f30e8615248e7803d1602))) (q (q (ReplayFast.packedGroup 6 0x2bc44e381b3150107560e492b1129d0026a0980088303018454d40eb80c214bc24240879f5e374c1138f328013002430a941080ef0184421400980ee1034030800901d60cd43d3847f116a021a075c009081a01843d38484810f103c29980871a1a06049204087810e48e417a80eb03662a045ab8c49171503ae13a81af13d5021e07580868013103403093ed078a11cc19f833500ee10340c98b0104020a5467e84ef0a5e01842998d7f0eee0754a128353217204ec01482a508d21ce49c380450f4607a40d391270a6a4a24004807305b20db20f4c74324824b2c63c905883a310e43d341818302342a03bc40d00c201dc19f94308303472c4558861193a200406e40eb83662e045be85cd239622ac43086ad076a2d3a043c6330e86021c4ed89e913da0ed427640878b86021c52d86351459021e2e18a3914ee289c0ad8aa7076a4d8c1c1407780c245c49c194530a6610341e2852f01d61e9c23f840f00ee06040d980871a1506063a19065078e0ec45aa407794b201dc18d40eb8a5e01848b893830a664a0c20686251afe1ddc21781cf18be140c1fc93ef054a051c85c93930c8a193432c8469242e03ac20e8f51030215dc0048073083e07a408d81211b2900260e88008863727fc53a8a7113d628dc51283bb0b9a13c203bc63300ee170c1ad88ab10c227e452d91971459021e5f0841f0636021c637441f878e0ec4654435ba402472c51a407780ee2802075c0eb0ef600a41fb835b104910761fc83f703aa2094877835b0956058425c436d86da28ca0f4c9e703d229ba203c20f1b850f767c4905b044e38aa1e8c061080e4d5a1e2c061248d0db65378a2106da2732031c7511ea2178498489f100c507a65198a21077607a420e8fa6873b16a42dd818c870f0e1c1ce84fc870f274426a8b0a86af0d5c1e883d7158d0d5e54e83d3178d09de29e853f096e09da193c74d245d0186a09806084eb274420f89ce8307144c15f415d92364772075c01f078901de26c8a3880c30d5c2578407084201dc257840700c20d0c91993ef279203ac21483d3151e4a6409d838b04ea07745f0803d00860afc8aa887681d712bc03b8061080e48cc0758be12792185430285f30be24fbc09f8343286e0eb41ee91f102ba051c0be817f030635ec096875f04e600a402f85bf0e9648fc547840f063631bc0438d211a3633cc353919a81d74fbc2039233068612bc6bf90b907ba19148f887b509390186030846f085210bca08861700ee12bc20380eb03250c6e5c78b93172221245c340879a1a130c1934061895e01841e989bb00c20f4ca0886170c2a01dc578850700d32e3c4f38b91170e01a40434061a822185c03b84af17c212bc03b9411080e2a3c1a9831b070e018424043878c2a0eb423d8387168a279c2588b92870f185c30a8c6f1a1a108c68584d1064f32a44248ca48637504430b85f700ee12bc22d8b7b193a0c9c63740eb97c231540758a87168a279c5c98b5328a60c6a075c13f075a31bc075813f075a0f74a298d0b18de130c25a8ca881d734945868cad1a46514c3a783871a3a03ac411450780ee14cc282c1ab14b1140e10182010c9a457a27ed3f5172112d6922922f01b912c618d8b5280ef101c2578077084309c419a842b25321084a5d4471a40a10866bd8043056d01de1ab8076883f27044e989bf0c66107c424435788664e0c210407788e2101c03b8429096a0d5c27e853309fd0d5e25a847100ee0f4c21484070eee35fc13794b927fe0d5c23d8533096213fe0dc89e0896b06bc238c07707a611c42998af488e301dc23883d30a662a02238c40700ee10a41e983ad08e206cc25a84fd86861e9c24044b593a6273c25a89be88e314cc203807708520f4c3bb8d7f04de52e49ff835708f611c4258d3ef03ba003401e893e88e306cc4e3407780ee05bc210c4af07b90e760d7926880ef108403b8533194101de21083ad073a11c49f793c9027e185403b8b9917164a1c5ca4077a79218549f7813f095e01dc5fb8aa717dd01de25783dd279218545d186050be617c41a18407286e4fbc25783ad23e205740be817f030635ec09a812d0ebe09cc2a287e50c56017c43188670b7e2084430874b070e01dc63e447188420e74238853316fd11c625784b1075a0f74a298ba308e206cc278ca75195e2e9488b439d895e101c6bf839d068648cc9f790b90c8a512c24e44d583662a2a1cec42f0eee12bc22d839d13d62d245458b2703d2514c26a874308f63f121cec4af073a12c60d989fe873b10bc3bb845b07ba514c1ce8471836628921cec743083a0e72210c421095e01861ee852f08f611bc257840728a61d0c9f7817f0306051c6c681990be62a3c030835d08d22532210c4af08e20f749e486150be617c49f78407286e48cc25783ad23e205740be817f0306051c6bd8135025a09cc2a284b10ebe1f9402f85bf0e961084a698c9e88431084a6985ce884349346888b7d0ede182421084c3231a170c63a44b19afe4e4c2b793b5241511c62588787095e0eb41ee94530a6611c458984fd09e22f2227ed2011156218490c8b25036627f2238c3ad08e213c45aa81b3146913c62e686ad110e200c8e584f103662d3a278ca190846276a238c3ad09fa13fc278831b8e86107c18d900308e2409a27fca23098627a227ec5cd09fa1ab44438803226e) (ReplayFast.packedGroup 6 0x1ec03380f9154a06bc596816588120ca207cc0f911060c2a07cc06701f24d142a2816505ea3f1c55341658772059495340f990ca219c86e886103ae03e2185c93308760a8217ad25500cd0a860338aab035e2cca0aac433183502761e4888a80f302740b980790541027603c807b00ce06ec0da82f5013a055217ac2f50d3629ea17ac079243601ea0aad21b1549027603380990c12267a03cc06700f205cc0aa809d0d3606ec17a8aa4813b055404e807902e64cc403341558132055404e8b3b00f205cc03382958b86181c03841718616118442441558132055434d807902e6019c4d181bd14090556529869b00f205cc04c89a30f0e1f8c49585b5182103660b98067037606f44de409d80f205cc0da806680f3036414a809d00ce01e40d98a0880f3027406c8079027e46c4616407981b20274618807900ce28ac9e7857881b30a5403c806701b20f4c0b192290bc22e6c0c48579027e06cc509874d078e39da06cc29500ce06bc0aa829500f2019c2c284090852026416c8bab01b205c42bc918f064e04fc24b8aaa85b31dbc2e18607115222ac86e875d10c230a418e878082ab055414ac079086606ae4418b3280f306ac3a9829510c6200c16c8079013244dc44291d90dda0c6c3788b3525ce300a18dc43728d6038c5954079852a218c40181ab06360c8414a886710c2218c40181ab0ea610242c28099240222142078b2b02e215e403c8b3a864302649c1829510c6200c0d58753110a47641908aa312461bc4556432183560a544338861218e227403342d9813a019c16c8a0903662cc49c181b915510b6614a8863100606ac04e82d916620c6e89b809885b34b9c04c888517fd0a564418067052a06e45058067052a06bc9a2854d166610dc61b429580ce4d1404e829505b20c0603393450a9a1cf420485851106282c61b91f107990b664418aaa852b156403341fd90ce2184432875d10c6200c3be41ab9106304207cc8011565027616c81ab00ce181c88c8863100645a425f85850c52102404c830103fa0c6c0b88579064244dc37582952706248c04e8575155a03e4506432180ce0b640d58a05064206cc596432180ce181c88c8863100606ac16c809903fa0c6c18081a7124602f42ce8c1283fb019c87a81fd140a4e0c0dc8aa48637019c5fd8a03226e2cac9c181b915450c06207842d085648040fe8bfa85b30b6403386072232219486e81ab0602282c3c78756860306cc03342d980ce181c88c8433035621a443f8553097e16144eb82950af21fdc8908339165627648f4429593ae019c303911910d221fc43388410aa612fc2e18629065a1a94241872f091e1b545998617160907f634390f5165906ae04c81ab00ce181c88c8863100607f460b90f5226e30249738b3a83fb019c31487870f4e02640d586072232218c40184331676055434383d3086230220d5c0670c0e446443388610e9a17120bcc98f00cd0556929806681b323bc60440d388024112033c2750602312c0338b39265e0b640b9406786360c0455883c90642034c033813f0baa05540b4817903fa3052069c31b052a05a460a830115620f24190813f01a601ec933809881a70ffc0b48c15127624f40d58a1106022ac41908d2f0baa46949df80d901a6103c096831308d61cb40b94321a36230ea18dc099225e103c1808ab10a76449c62743018356284449d893d060216d461d4301967206ac5088c4b05b2031217ac9a3013106ae16c81aa85c31d443d342d988120a569198c3a835705cc14a81ab1562294c25e832107ce313c8a4840f205a30540b983af0132100458b41ab81fa256420482d9189e10bc0d5832516710b6607e895918961d3404c8c4b0e22222486e81d70543500c03d429583622ce203dc07b188a09d6308801d033101ee03d8173052a09d403dc07b166e4e0c557883300f62cdc21681a7081249fc21989ef01a60e5a14ac1bb155d09d60b9873b00f62cdc49c89370b6a037203dcc4700f6220c06e407b833e18a40b980c500f5089e71582111f7d086610c87210e36407210cc44b2021085e6cf8e5f04563af2106cd531a9907a66c48d3a8303393473782291ce503ae1519020817f0a3c7e640ab85d20b9c3b440779f2a42cc1508ec880df3eb47f9820d042e08647af8e0712864162004c40d001101b6071863680c3122470980c0801300241a18061293a50c2034cdf306ca36da031cf7d129614b2004c40d23de018c034800908662e3c4f48559248210cc5c7840d238a2f745c4406381d606ac075806f00d20024206806116124c8463b80bf00ee00242068061264201a43ad84350ea2064c37b8181067e1ddc03180ab04ae1e8c678830500da1a946d540eb80de01a4537406f81d601ba03bc42900ed03ae0d780690366103400484350eb601844e791c50ea21bdc99081810e861ddc19f87a300c6095c18282e11ded01be3d383d1001101a6299840d00c201a42bb806f0f4e1214075833f0d461adc851807385b201cc52c406f8a6601a42bb8009081a018421a847d03020cfc35186b7044e02740f483cf20a238040378940844f1adc004857725061e5c8e287510e864f748509095060238a2034c00900d21e9c1e840698a6600242068061264210cc21a847d03020cfc03181e90072089c0dc850500d1089e52c81af09fd07a600485330866)) (q (ReplayFast.packedGroup 6 0x25bc4bc8071012e25f2038c2d9239500960608013120603e4062809a804318242e68070803714cc033401381f206d40aa807b0802073401280130042073c00d815b07fa05cc62188fb0816103c220831f00ce23fc36d83af1b51056e07c81bd037603040aa807b080218243148657039a009400980210396194400d87ad0e16056c48b88f111a6187c8fe8477063e0dd405e89a10816153437a80670db611220adc0f902aa01ec200860902b6059447d869b0fe225220b2c31f083212ec201407b81f201ec0d581bd11a606d44f7891680f7030407c862903561eb40aa81b502ca100430480250026008400d81bd116e01ec21e87f111fd01ee0d58657039a072432481cf07ea102c03d80670dc60cec36d88f503a63e3a0b2c443229249e40dd816482b7196c0e48649039e0eb41e083c3185e0dbc3a38591174223a20aac0f9018205540ad41ab839a073c31d41558c52196c32b81cd0392194432481cf07fa05543d681ab12ae1c2c20c86f320723e4c8468365087e0b144b241ab8886452493c88ed037223420bcc163075505960de88b282b706d44894155839a073c1fe89b681f307340e780f902ca05540ad83fd1219056e00589a882ab03e400e800102ca03040e481cf2562056c1af83db000205e40d6815482f3000432481a511aa06dc45b94d90bce30ca0b9c77710e10596060827512e1056e32d86490e8e124c1b34155801623a207cc275018225c44d8815b1362055418980c112e203e44d684010ede119c41688030f1626a20adc41b082a243434d896082ab036401180c102aa07340e487ab01a9055e1178f2082ab007406c40f9878626a206cc1cd039250dc8d7806680f707340e5807a818310240e681cf07ea030406c40e3a35e0262060c0e30012026432d81c90c92073c239846f01820d7c2028747135a514c45a88ed035e244a071c65b039219240e780d908de0d7c3a384732565036600480990cae07340e486490dc625a2060c009013207340e481cf1ede40bc7eb8abf06c209f4237830e80f71c24071830880c719049544061802a07348c54027a56a01e2011c40b00cd00560138023002a12245d0937900c2151c4b94061802a12245d0802712a600542448ba1004e008c4704027930a008c00a80c109122e849b493790b5a4fa40ad4023a806005613a80150046009c4b54023804e008c030800b018206f40dd8907119211dc47140619322009e32a86471bca1b8c36a8023002a0304244848d1c26185c0aa8027134e26d44bb876d1146527a013c6590c8e1cfc32786af002a1ec48568ec9123e082c244909d0cca09ec3508967118e08fc309832f014a3e5481382a51fc5008e4c58de5002a008c4668973065e1964323873f0f62409c4c586550c9e1b8c15482b302aa22344c190ac804701844c540158012059400a91951df9005601380090caa191c37180150cba008c0b987a7047209e406c834508f2055a013c0090caa191c3718165004e1e9c8ca8efd02e5009e2bf80090caa191c37181650cb2197477e8173004e122c4bd854b00c64bac3cd80d908f20c92013c0090046195432386e30cb20304013807b01b209e43838d7f29720d7203dc5770012195432386e3002a059477e81730912193c239847900f6078c60287e925124d9c89780f882e719643238a1482cb002432a86470dc637944c9415b9316056c062882882b723ac48840ab815615c20abc1e300f505560608489091a185c92840fb885a4a6207cd34d117225b446b40d98012026400a8647229e1a62055cc63171a3a3203dc0670caa008c0368d6f015609e203cc2830576019a036c2bd1196019e033809902e606f4036807b00f2285c1f380d8813301ec036807900ce026450b81b927062ada04cc16500f701b4033817901f206d40d981731426514c03d809901f6056c50240fb80da01e403380f90366285c0da8173085e10243bb83f902f2514c03d8a130ea252e40c98205027e48cc9148997267903e659d80f9165a1d3c1da806700da275c62c809881f3019c03689d7037a05cc59d8179238a01ec2ac89aa80db01b490d806701f2055407d817282ab500c03640f980da185407c915902e503e6036807900ce06ec55b88db11b2111c626406d80ce0264304807b01f205cc0dd81b5080205540368a7b034a2a940ab813f23622aaa0abc3af00ce06d40dd8a7b0b86207c1a9852880db055c03d809900ce03e40b981b50802170c04781ab11f223dc0df91b10ad204fc0a3814b025e1d5c46080bd00da482c42685ef16562cd48b492e2837f019c0d581b5166506ae03381bb036a0f9c0aa415780ce03e40b981bb036a05540ab8b3107ce2aa20abc07b0132019c07c8173037606d40aa8401035629ec55591b1027e1d5c36b890502ae21342f786ed155a45a49ba41ab813201ec03380f902e606ec0da81550c1206ac30b83e7236206fc09f851f0eae2cd486e886525a506ae1f38b3282ab01e44a38945156e2cfc2da8c4081f303e403c8883188103e607c81550ea210d4204942529724f3c102415581f2026403d815501fa220c61e8c1102b7056c03385c30af618641da92190e9e221c44894d30e2621646e684c1060105567ba81aa81f301ec03c806701f22adc62981af028a2cfc553815481f302640eb8eef01f2073c24981d483af10cc44182a081f3) (ReplayFast.packedGroup 6 0x4314824814702960f640bf81b2869302340d94345803a06c4538911b1a410d0e09b8520840b058c1d283ab07aa081207fcb2918ce03fc7424341a92e09aa19fc30f0329009618b8024865303bc04d427b84f60ca2033c47100cd060e0c18066842f085c033433784f618f2004c00900cd0cd613d839685df09ec177420584f60812078c27b01e104ce13d8132866709ec484432f84f6164a196c55500cd0c9e13d86fa864b09ec413432184f62ef218fc27b19a50c7613d8be6863709ec61a431384f6376a187c27b0ed50c2e13d9144861309ec342430184f644020f0c27b03c106fe0df806685ef09ec36942f584f61f7a176c27b06f50b6670e806685af52ec03342d584f6511a167c5fb00cd0b1e13d92b8857f09ec97542bd84f6205a15dc27b0a2d02d613d80b4856f09ec89942b38dbe019a158c27b21790abe1588066855b09ec8a742ab855e019a154c2ad00cd0a96155806685430a9403342998552019a0f1c27b03c50a4613d8348851309ec1a5428384f60d3213ec33700cd09e613d827884ef0afc0334273856e019a138c34100cd096e199806684af09c4033424f84e6019a117c60b0836166a10dce111bba0a2c6cf4015802a4aba10bc0150955080e00a82ce83bf005416341d9802a18720e5c015239906fe00a81d88367005451740e5802a03920c4c0150d55060600a8d2c81a300543f240c3802a246a05dc0150ef5027e00a90e8813b005432f4029802a00a204cc93515da0a2406140278e9a1dbc202809c800300041eb80ba8003000401385ce8003009c0b780090132486c04f80bb075a0f4c5e28bcb0b8e1014449860b09be228c44f8bcd1b9a215443080010b0e1d8c1ab848f0d3a1a849a28bc10a8a14e204fc027243603440048099013e2fac1da8bf3080a1b6c418409f8012026400e85df21e24b945fe91f101761adc373847b03be2f6c04f40d180120264068802711062f92068c5cd076a1d3c20286db0c1249f205dc40928a6220c13a94430e8600241a2863d0dce009c04c8cff258d009e20480270176034423d803281a302ec0c48409004e0cf41058009013218f40d980d103a60bb205dc203030206242048027001202640e580bb08f611cc50e81d3243614c4441819904ea1b9c3d387430bee1e8c963885302f60a8c0df41cb8416029e00480a68177082c10b81cb03560a746e18f3f043e02ec79942038812009c105800901324404a2680d11bb606aa068c20b0d6e2e6c878944d08d2009c00491010312102419e809908f611cc0c2883f217216cc2dc8203119602d4369812f272a2a3c2b480d10f4d080e0048dda8303062420480270416002404c820308f618f467d818105160a7479d8dbf1eb202ec10d8f2e8407002404c8ebd05460a7485492b51f1106262048be90012062444186e6837f0874725418184163a8c72c8e95050a083c0c080bb1ccd0626013812b0b121024919800901321024013812b040605cc19e88cb0da606fc2398125011e082c25282770a7e14f442987930b5216ec17086b7031233ec1fb923d0e424b1a0b9c17305a9080e013800923c906fe0138409001202640df91e5035506fe013812b081211fc004826703ee080c26986c9037d080e204911c83ef0024373417382e60a7c1518e568367082c043825701c70f74071822904563822071d1771ec1009e204820b0012009c35b808f01c64a3c9d740e38416009c00491450365009e105800903ee009a04fc09f1ed2093c7fd409f813e0a4414f9016813f3e1c14c8f48804f009c04f820b00122fa443b87890259009e1058009004e038a04fc20b001218f404f41d18f36255204fc409001202646b78409041600241a886e725ca0744117809f285e080a117c35105ed074600486e725ca102423e81d1090907de8f881de836735bc04c416d87620f1c645415d85ae0d7c2dc911d03ee18441af82d701f201b41f7800d2172194c0ae81b302da08bc00487ad04730c5c832422f80da019c6b780b5034d06ce16b814b01f1057600a82d701f201b4007835f21721de42de83ef0f4606cc00480130ca619143d8815c8367019c03692b91add05ee14f82a31ca10586837836b1f0503e616b835f0276077416b835f217204ec07c80150026058401486530c9a19142dc9407002a185c12d40f9a732005400982d706be42e43bc813b02c200a411792c702f6057c09f86110c2e01b4139806100ce04cc0b281b301f204bc2a2807b01b903e603380f902660b5c09f8633154e1b6c53a422f8b7216cc30180ad00d907ee0fd886b17a908465978fd9148507ae3d68c2e83af26946af82811a7107567ca82871d9100be017821108b1021e04381d50436101a0eace0904223d820dfc47308d6002404c81bf0397072c1428a9e83973dbc1458e5e835706ac7b78e5f05463e3a0d5c1ab03d641f20d5c29f035506fe239846b0626002404c8e791e7e0a7431f41ab853a3b0a0b9cf7f053a3ad20b2c6db16fd056e26681c282ab417c78e8363206903e636d8ca0818346f43a1409b813615342a88a588137295404bc55919f100967e99061051e3a6a009c0c1002600944ba407ba68a437c3ab40718bb62ba2012c0c10026009446f83c901f218a40e481cf12f24ac40d78903012e1eac4be923707fe469a012c0c1002603e432d8649004a1d048a4840f2732)))) (q (q (q (ReplayFast.packedGroup 6 0x24c0c585b10b660e9c2be8049228e0c040508d691a5634fc6b584cd028a2b7a050c0a10766029c1b1837d1a79029e2be8049228e35846948d63099a2b7a050c0a10afa01248a38d411a86349c2668c9081430514561409392fe091415585f3067d01ce09b82aa80cf34dc1518d848093012403381370045019e024857d246647fa024c0a7009200fc04982f5028236140508d36809316942d784f90cea13d403980a700ce16c42d985f30336024c156830b063a0124871840901ee0de41a6831681ef102496882b903ad028614d8d58812717cc16b80738bfe17f42be85830b5e17cc2d2804302a601cc27c8a0f240501ce2c1857d0086054c25f81c9012605fc18783a30f6a01cc33080a11afa08fc69b40a78be6029c1ca8198814f029c02185af0b4a13e4124924a814f16bc2d280a709f20c04078c2ab23f5029e2f9809b872a066a033c0670136159c2fe85af0be61694290814105aa00fc27c830123f610243f387b103ad019e0e485fd0be6148401182a905660abc9028043240a16042be85830b5e169403381530312432204dc5fd0be6146a045cd4b1a9a180a00fd2631d910006000847308f611e41784001803e09d405380f708f2099c3bb800904f60bdc3128001110606744a8808b0e860f1a045c16510f606bc099401f88f248cc00f40739ea2034200fc1f7001203dc14480a708e611ec23c806d05ee01cc00f82752466064c2b98577070a12cc05a819905a6190c368861502f6166404584f922121e9c13d809b078a0f1a045c0a9039a022c0f19454813715dc1c28f511231007e23c8009014e01b407b81990c2a01cc13a92330aee064c163801f001e11ec0ee8009001e0a2404990e124521d0c07c4073801203dc23c80a700da0bdc0b980f1057e0bbc3d2923300e646ac04d40f1814e11e407b800902e601b413a923301e203fa15dc4cd0a1600c440c40a7a87e029c11a824708e611ec00482bd00860aec1d08523027622c409b92a502a50aee15d847308f200241d583f4857711cc23c82bb00020b8215dd14101ee11cc23d847900120a241238193061a0b840a382bb0e620b4a170c19305c20b4a186c3a10a4622c4170c04302760772107c2f7064a0d0a0f1d12f0dd2072a0bdc5ab241103fe2a2809b21aa01ca07bc0ff08e60f4407b833d08f2069c919832881ff03dc1e8854508e6153a07bc27507a20ce419e847901ee48cc5508be081ef0f4c07b83d106aa0cf4239847b08f200240f182e102f61c5c36d820f03a60ec407f82e91eb905ee0bd8f5b1ee63cc4189837f041f2e7c655417b861a0a74107817a862710147b541e3870e1b6c64240f783c603dc239847900120c4c36483d681ef0cf41aa847b08f200241e680f687a311e41e783d087af1b141fc43338d92109a133c47908e614c20f1c00908f60ce40f184790326053413a835506660b849fd90b906bd078e13381e303090f461e883d38672029e23c80a687a311e4919827507a211e417382e9067a00240b9911d07090f4623c806c86ab0f4423c82e306aa01b20f1c67b0086078a1e8c479079f0024919819c879b10141c3417b82f622fa107ce5b041e39a21e4cebf20f20a747c543c79f1a3b0414e907a878b059436d8b9710f50f066ba8d35053a35221ddc2f707e10ee6364867b0dc905ee0bd8e97053a3d6a146c28d1d850eae15d864521710c9624d832481d740040758e8c866b002416a819281f749fc219800922b210b407d86e9066908be204822e874b09140534397a09609ca084c2cd02110bb6176802284e746bc1394321871e48fa0e7c1cf0e6e0272078c0f100110bc613a884284ef35bc13b41178bee0fea082c01323fa13bc0ef40ff85e203fc79b829f1fa103fe142828d1eb5014e0298060800f03fc0038321020a368a07fc0ff022d0c861908b29000d0e0e6b283631a890a9e15e80c084f30a9c13c437b87fe0dec00e8397075e1a542d38ad507062b5a1cbc01d07fe2b145668ac715960e0e303862d26890dee1d983c11c2a149c45e8c8686f334cc62b8d6c831716940c54377a4361d0a190cb290bf10b6e125832083f70b6c0fd4375871a0f0c4e741239ef613346e041118b1a1d0a085c1150161041608881051b2503fe08580fe822f319c091811686df0dbc4ea4373a4c242da1b7c19f13e90db628a8dd886cf450c76e435b833e4cd20abc15720750d5e108835706a22a5c236435799862a5c1a84353803a2c8c0cf8bd286a30d44666855114850d462ac854d147d0d1600e8b7b033e330a191c01d13ce067c521431985ce0b940d341438286330a117c78d033e0592102ca35037a32a20cfc01d036a08bc4fd8345036a08bc011819f08a600741ff800b17e2074c1918d23088251b41028c7706a6105c18c875906e50c8e01181b5003a08bc0058bf10646074c1ff841b08ce20bc40d8d0923660dda102d4b90eb60814621422f868a067c229801d07aa51bc0da819f068a114c00e83ff0f562c543a1868f078634846918d19083608bc847836307c640ea1a6cccb074d067e0cf801d036a002c654434b829a2d021a2c01d036a06b40058b088367456c33c86e4833f008c0da8453068a002c0cf801d0366348c4d185e3243634620d9c453068a002c1d7841306f2067c00e85e319b206cc63b831507fe1e620d9c01324361d0c00e9341088a) (ReplayFast.packedGroup 6 0x20604082f5001e09e2040c3ed05ee05e43a1861512a207a410e407780aa0a9c0bc822f01e50156204801f802605e400f82a5026e01dc056831f061e0ad430b820f243a01540b780d1009602040fc814480ab007c15280ad00ee05e415a8617041e0f94158830f063e0fa405090cd016a0c5c02a40a182f2091405040ada36201de00f82a507d20ee403b80c5015a0cdc0c2824702a902b600f83e900ee0f940bc80ad22820e8411c40c580ee007c15283b9063e0ac406280ad016b0a9409b83e907ca05e41ca9141016a0e8418b80b3a0b6413c8308ee91d3602cc70440c58026007c15282b100ee0fb40bc80ad00920e548a080b5073a4eac0688d8d040902b600f82a5077205e40504077803e0a941dc817900ee06c4050c189204d01de00f82a5077205e4764801f054a0b6c1f483e502f205ec8139141048a028200fc02302f2007c13783e902ae04fc617869b00ee0f540bf921b1c6a3b247ca811303a60dbc2e780c510a101de00f83e902f2055c34d81911b1a30bc00e83e112423b247ca8d8b0526207419d9026803f0f941f48179185e0f6c0ab914902fa05fc1ec801f0046362c6c683ed002606448ab814b028e2074056834900523b248568e3500ee51e40fc811325de054c9ad8aee803f05e401183d904a6007c8134267884a408438a8723204908be33b833281d70624075422185f64c220cdc17903363e3a10ec02302f235346a5881d013108460bc822f0d2108160569156819f067c3d540cd819a0014067419f82f2067c0008277040a00241878179032508160bc820500721fda102c179000209d4a1841fd8d9e07fa0f7c79b0e1d067e0bc83ce80b3007499b819f00b22e420f1c6170339075600e81d483af17c42f981ee81ff151428e80fe8127199404941d582860d140cf81bb150106e60dc81bd1529026e95d8229013506ce28781b28363091418741af85c62eda0d2c04f068e07ca0cdc1d306a60d6c9998b1a831b0634390871b1f1506367bf87151f01062e22691ba82f3102415c416d86423092085c02d021505560aa816d053605e47f9416d82da391a0c4cb1f02f60a9c764417b85360a9c85941799e0e0d8c7f3416d9d1e0d8c74c416584420bb2049c4cd0d12024c3544153833e009a0a1c14316b905460028be2829307547f1402784ea29140a987430f62290c52386090c2a05240a6802714521d3c8028a3b070228f20a4c6150f62290c523801b02920544514802784de009c0cb41518c121d3c1de900529a628ec1c0846c829305440a489211216009c0ee415382ca18cc9cc815282cb1ec46c68d8b1486291c30485cd02ca04fc0bc862b147a185c0b6417990ca219c0fe90dd10c229242c3826f091e28a43a790c7232e12543b28761003627d451d83ad092105b66c58a4306a208441ab846d21ae0b642ca82bf06121ddc7f19027004e09fc840416594864cf49c2835108da292428086172359054e3d8838d20ca1584490414f829a1d0a0a2c94d1c6a427415d90ac826736541458dd681f741841518e9a81f306f40dd807081ef08ac1098dd081e306c40de8b2281cb03941df83c3075e2f22072c16d17aa0ed45df40a79f123ccc10f8dc2814302842d5917307c1009e0138a4881430f640bc83e0813708741198db2812721cc41c850a8037026c4e189d1139e006c4e980a1116626240d2844f1382039489783b70e9e18cc2de860b28b604fc8e793408037006c4e1800913a2101400d89c30012274436d80a701e2272444c880313a2273c8e986ed0126273488189c68127028400d89c308562744013809281e3029c44c880301e1024e8d383ad012503c64e8876f23ae273a053c77f13a1006e00d89c10d36262200dc9d1271222b443f89c700e2273430884530f0e029c4e486f118a2006c2a2933e814f1844229855d18a102864e380a113a6009c91940a18142029c4e1840901f5029e05089bf088e273c4e8845308020dd40d289c107b6104481e801d0046273418a85cd0e5902864c489c30137102491989c6812711fc000847c80e301c401089ce80e301c481681b5004227a2038c0270ff218cc314802113460812033c3b71091009e204806700e2024c4e18023148e009c522409380ce01c40dd809280e30ffc04d8071014227ac816815f146e4e5c1628a24814301c404d80670042028481689e88143019c1ff80710c121fc40108a3480e3026c204806707fe2774523902d229228a420780708137102403383ff033e291c57488a31b9a226440180670812067c523801d148a17348e9814f0dda0d5a049c9d100ce273c01089c280cf019c319801d14e21024521832313461a6c5194067803a29c490d89cd0812290c191869b1466105429d8a6e8093024c033857d0bfa17cc02491470a420372049c0931319019e4c6806701270b5415740678afa160c04d91fb0142019c04985810b0616c42d982ab07d20f8c1ae89a507520a3c11a81e11a6d0286033857d114a361204dc04302a625fc04985b30b4a0e540c640678126026c6b6806705560e0c15e8d8480cf026c2f98d75014226940cd82a1057a019a050c5ff04ca0fea04dc5ff013608d48a089a507f60aac493828f1a6d026e050809b0086024c2be85830b6616944e540a18136091c18783950bfe0a841fd409b8be6026c2fe85f30afa01248a3852101e2)) (q (ReplayFast.packedGroup 6 0xaae0008a44854f000451442a58002331a14fc00117a10a6e0008bd6852b00045ec429380022b42146c00107c10a2e00085e28513000462d428780022eca13fc00116c909ee00083de84f30004228427780023372139c001191109ae00083da84d30e2c98e41459d920a8c85940af8052093c057408f811e0082055c4f70041022e00087b1015605143f3808a82e301e4254809280cf298c3bb8447041e4f9c9c381e0806700043d68032804309d4033802102e1019e00080991961008603381b50132008467441718132339a033c001196e019c0b88b6e80cf09440334267800251ba033c0670d363252033c00119ea32dc20a8cf319ea019c1348cf080cf00046788cb719e6099c5b7902d2436452464a83e719da103c0334267800232dc0b8c00b19e1008613a802116de17340b88b6d04ce2d34a41888921ba0fcc5b442678002008413a8b6f04ce51bc5ba4171804209d40b88b6e84cf0a545b681718376486c53f402184ea099c0b8802119ea09a420784151eda3252134c53b15c90086133827502e200840dd8aea82e340b48a4840f243605c464a8ced00cf019c67a4171a292103c90d817104d200846774269876e45242079267109204fc8d882de82e3325c0b88c9284cf09d4128425580021ec40194251800224520cfc19f1f29081e1c5915f040d08369d18a7083ef084403b809283cb01dc0f2419f86e23c820c2c00118d1053e00083d881d72f2c0758275178d03ae0008bbf07b2100407580e524361d0c0c240eb80022efc0dd8a92806317dc0c74009924200060cf80010012030404c81f6800303ac000800904d200cc1808137029e08341328030841b034c106800908520eac01f40d3822e063a00ec01d01a5090e00e83c8847300745f44117803a045a119c01d05a505ce00e817282bb00740ae4161803a058206cc01d01b108be00e911c830700740c14217803a085a10ec01d048502ae00e80aa8437007418d4211803a0e5a107c01d1845083600e8530840b007443841fd803a3faa0fcc01d059d07ce00e91f283d3007494c41e3803a48da0f0c01d0ff5077600e81dc813f007404f41d5803a398a0e9c01d1e4d071e00e906e8367007474e41b1803a3a7a0d5c01d1c15066e00e8ff8833300747534197803a3dba0cac01d1ca5064e00e8f64832300747b1406d803a01b20c7c01d0331062600e8ffa830b0074821417f803a3a820bec01d1ecd05ee00e8e0c82f3007473f4177803a378a0bac01d1dd5059600e8ed082af00746fc4155803a3aa20a9c01d210103ae00e800901d6053e00e833481d7067c0754073803a01cc65140fb803a0fe2049c01d04e500ce00e8032811700744af4031812600240189141011500c600e83a5006102d671890a9043e3f0a018c00901f600c41f582a3016a38c2018c009029e00c415181e12165024e004820b049208d4122809301f6053c01882a31c62426c8548fc3009e0aea018ceb31d863af46cf8e6b0cd21334018804f0fd5053e004814f054605dc6cf414f9c6242cc0ba82bd1e3d024e004867b0666007410d8fdb1fa63e5c0a7850b009e024c41b82bb03b60ef40f9414f9fba0a2c75e4149803a064c0cc85f31175051600e80ea8283067c3d440d584ea035203cc01d00f1044e00e867504a9042e00e827681ff0bf40fe40f38ce2073a06ac0bf003a41f2066c03923fd02de05b87c6818b068406640c1803a06aa05fc19f0f6102ce00e84648073007401c40ad803a0f0414f82a31a61028600e835e813700740cb4099803a48ca039c07301173f7c1518e7880ef00740c7407385160a3201fc01d0325009604d92bb004a31fc6db402584560da2011c0a50215007600e8179004600fc04c80250cee02b2012c025004605e400e803f084e0262012c03f02f200740118025041a02640c886c50d8e456c04589a5050e34e2012c03f004a008c00e81791e0a3c0c1438e48807f00fc0128023003a05e40398f051c92351c024828f1e3e19ec0f1832680e700fc0118179057a0ad418790b300ee0284089807280ef05e4764403f804602cc01f82b500ed00fe0128023003a05e47828bb91e110096012813f0046078c0ca4025827e00fc204802523620752012c023027e00fc204801d02f21a6c1ed8024807f008c00e8179007e1d0c2be861517420d2c19785970e6a359c0d98098807f00740bc8fe3004600fc0c280ad1d920a041479027216619ec0e340b5846642a2039c073003a05e4155828f1fb60c047ee9085107a1f34266820b046a09ac7cb40a1807e00740bc8ddd051e38c201fc03f014202d40bc8e9b003a397c1b08ec91d224a7404c8022816b028405a817901823b22059c01d02f202ca05ac01d02f205fc05a83e1001211d416d80d4816b00740bc8251049602ce06a80228143028401140ad803a05e40a440a182f200fc00e8099041a059405082871f29028600e81791fc500fe1ca803f0046050403b40818496128a03bc01d02f2062481080bf1d19007600e802280b3028c00f405584ce42ac85487192035007e01a8372803b102400e86c905da007a00ec055014201dc0408409003a0c64056814f00b2248436d833b033502b603b8081063202841f491b1042102860bc83e500ee020417487a105ce10241f4801d026e249c15e824706020cec12290cd01fe46f40c2837b0165) (ReplayFast.packedGroup 6 0x4e48a481dc812b44bc0b381690272452401981a70152018407280f5008605b4173800d04d6096201ec03d012a091c12d819d02e5025e2a8809680b7016c0fa41eb854e00a207ec6b3023d021e71687211c4d01de03b855701fa021a0f2c2f303a1076630882ab0c61075e3228641040d06ee0db8032830f01040af414f81f2023c0c3402180424e9c0a741af84a214f207ec0fd0795025607e8094835703f42b940f581fa03d20d2c0fd058904be07e8282801304bc0044135826a0022098c131001102460488008811f023c00441a384fa00220c4c55f001106162b28008825304a40044127824e0022095c12b001102260448008830309c4004407f80fe0022092c125001100ce019800881d703ac0d5406f8c4a01ba034c06902ad05c610f81a482670a3c26340c78266031a0b6c2e3035d008e140802282bf12fc253402189f600820acc4f30041053e27a80208293156c010414789ca00820a2c4e7004104d62b480208263158c010412d89b60082082c4d700410246048802081e3127c01040e18942008206fc4e30041036e2758020814f004c0ec4087810e3892035c0a7044e08ac03540d9802a068a046c08d0011034e88f809a800f001c060c131001102ce1c7949a815f13dc01080af0166036c6f440b38992133c6f340af89ee00848078deb09964022056c51310b5021e85184cd212501ce71884cd2135012602480ac80cf396471b81f11c9500ce03389ef04ea01cc0c7861501c200cc3a1870f019e0b5c85a4073831e185401f80d3006208140d3840f034605a48fe938b04ea033c019803f027e063c30a8605045e34bc04c80fd018202bc0a3803d008a151408f832d029e080413d84bf010e0a7c096829a8067063c30a8275045e026401993e901c24f9c2dd816902be150c067807312aa205496b80b301b20304036827107de1d1c13d81ea81b300cc070818f0c2a00fc069c043020902ce04c800d023e02cc12582de80e70bf437f8a4f02e100ce019927901be09d404c80cf01a609f4172819d00e5034e13a809925f20032019c03301b204d434d8275019e03c4059403384ea00fc04c80cf0066502406982a1057a051412a40d3807e063c30a81c90302336c0694033813209d406780c104e21c3c01f80310d3608140c0803304f60614831840118e5051e9c58c81015d03660c7861504ea00fc018822f1a5e026407e81470042033c06c812b0252068c9c5916523fa08140a480c1015e09c4022814f84f6008494489e5010e06147748e091ec2174c82740c1833a03020a4c04323fe02bc94482490521036601f8147004200340488149008609d406780b301b2283c0c0818f0c2a336c38780d30fce01520a4c00d1a5e026408582df282e2cf434d8208828f09d404c930c825b008492c8931109a437440188650c5609dc90082728223067c0a940f98bc20082078c14f011a09aa075cd990546386a072c03f007a077203ec62500f9036e80384cd201d031e13a82548117144c9f1803e80ef13e4010401b80ee03c400d407d8eee0db2038c17700e20622037c3bb043500360fb803f001a00f413a80d9045e02fc045806f028e0534029874323da002403e80ae80df01bc0fd80390d1d0286085867705bd01de07c8af080df003402fc23905190036006806f023e00fc0a3814b03ee018402f818f0be205240b68159046501be146800d83ee00340c783ef0c2a1d0c03781e5014101be0c786170c2a00340fb83ef023e09d401f813f01b201bc03b820f0882031c10a8be101d6173c0da8aa7164101de06780b280df1d0c054813f00de085402e80c701a211040fd80cf20c901be207829b059e0a7c5fc8aa70c7203ac2208294801b003408f806f00ba039442581fa80df047c0fb80a9001a036401f80d103f5003600681fd023e036401f803900ee01bc06880a9042101de3008009026a151413a803f027e01dc3a18e071fe63d7c11182cf053e4cf45fc406f807e077409d8232801b00fc006801903ba1804004811f01b6017400b800d03fa036401f81d902223eb47f9806f20920b2c143411f825a047a0cbc19708c63d3a0d7c1af05f2047e08f800883731a24109912a82b30e4c0a7414383720b3c0db8a9c81f3056415640f18c5206ec0a14071899a066a013c0f10585006e54081b50525002600d816f01f209d4004401b804e03e417081d700e20b6c00d407180e206d44f641d783ae083401342df8216506c04942db83ae03e416c89e70016009a042c085004103e607c8026854f160c10140f985be0b8415380f90132297a153c2a705c20b6c20a82ed2436006c29d81d685db268c31942db84ea29ca153c2e10d360a9c16d81bb01f2006c1f38a3885b71a6c16d42e18132297216fc20d03ad09462598020841b083400d81bb04ea002c12889e6841b486c16c83e70e86083420080bf02a50b6e13a8a328557177401041d784ea075c53782ab218206ec1f3801a83af29bc1558a7701f229d20bdcdbd02f60d946fa40018002075a0dcc0010371039600080e48587000416142d980021a0a0a1c0010285009e000802683f700040fd41eb800207aa16bc0010d690b5600087ae85a7000449242cf80022f4a148c00105210b16000834e8507000414142bb8002332215cc001197d0ad60008b5c8567000466242b18002320a156c0011985))) (q (q (ReplayFast.packedGroup 6 0x123c2a284c9015602e4017871b0e420494048829105d23be40748ebe817300bc2a284c90cca1c8405c8ec303b202fa017c4c90cca1c9c38d80e3053202e40178e888173046c01b80b8805f038c3f386c905321a742478545099202ac39380d301ba095c4aa899b04a200bc13380bf244a3e847a782130c2502ce33c80d2814f029c16c80b28133026411640ef8132057a073c099030d028604c80a08037026400d40e5813212a2071c0990339038604c82d281bf02648aa40dd8132505a06cc099280d035e04c92d681a7026437040d181320aea067c09915e1033604c8d088197026415c40c781323432061c09901b9030604c8b7a8177026457940b381322b0a058c099056502b604c82b0814f026464e409d81320ab204dc0990549025e04c82928117026457a408381322a0203ec099051101ae04c8b7e80cb101406a40218132094407c814f011e052c010405b8132342a022c1eb03e9010e0b08f56807309d405f402f85560562012c0251dc604047464025823204347224019899a367a00bc0b304d5000613a8000802b072c02d40018072020c00a800102920092000c001035614440c740158c8a063c0418001002e00d400c810b034a03840368105028a17cc2fb803f002a00bc119813b042e019485c402f806a0064036874307de00ba00ac08301e200040d586230e86005400b8147028a037c01a80a903ea017424c825f064200be01a8096804f0e2485c40158002005404c81aa802b020c0a480250106192407080150b66160c06c4015817e020c070867d028a006400b8001028e041406f8035002a009c0d48954804f00d404180df028a04140a38001002e006405f867d01c200543248a9903bd005632486450a6a005407380550406069401381112172078a013c02f04be0e7c1cd8026805f0e3c1c98027807a04f2012c599007d006601c808a802f095c01a8017005e024c1798035003200040218083028a041a00bc035002e0004022825b00d60094013406b8106041401a8019000201140d585430bea005c12d809b00d6034c03e409b81360c440418001008a005c12d81470cf219f46ea80cf089e009a04dc083008a00bc0a382eb013619e405f9087211a1c54845409b8106041401a8019000201140d58543002e096c035921b028501ae2fa85990135011601a8092805f103c07d85ff03d207e401a8019283e01b200bc017007d009617380ef003206aa00bc0170416020c0a38145006a02fc14680e28033144c0364017808a053405680170416000401a8019030601b417181a48033053400b820b0106051c0a28035223e166405f80e303ae078a00bc083028e051401a80bf00d500060418131026a051406f8035006600fc022911f004a00040c080fd0125000600681a30002005c90881fb017e419200bc03f0402005c00c80a703b90006000818e804b020c01f8147020a051401a8095030204a405f809d00da02ec05881fb20c200947b0802f1f5d02ee0e693ab049e0342058c083028e00d40a2809503020a3204ec03f008a19e422f818e812b09740064083807e01140c785110c2a057a03ed399028501a601a810a808714d40d5403581320332015c0c302810096012802b1bc1009601a80251bae055c150806907de37ec0218dff0252069c6d281a108ae01de04c82b4808700946eb80350532380c15087170e42381403b8e0080571c643918e050056380201acd95004a375c0ab829d054636dc3f38e02804b0994063803504ca00940218093039234ac03c86c30cf600cc0418697013a027c05d80fb06b20c0c1cc8279000e01f496b4083804a010c0158261001900d61328025008600ac04981c90cfe00d4130869700f21b0c0e7809e806b0034012c02503020994036803f01ae381a012c18100861b0c1578d951b6e029401a80b10fa644c47038677259238048e180250d2e0392021ce05008637fc04a87170e36380c70082af010502560218dff1c0a1c7c6f040439c0a010c6f08d95014a0254164404384ca04a40218d95012b201c89f80028107020c0ab8db7050a099404a8d9500da029433780b110ea1f3c9138dc8812b099404940839b6e00d46ca40778d1a1b3c03480f31c0d00ae6f08d9500ee380c03c810b00561c946ff402b8cea055c14b868d01da369408180a31c1203fc6fd845505a202540158083227e37f440880cb1026082c0f64095820604d400181ed227e082c408881280ef37840ab8d95052e1a34361807701ea369429a816b01821c346eb80930a260c1c0528dfd06ce025207ac0770d8619bc6f081571b2a0a5c3468103000644fc40880c1026a06240f6870d22ce082c1608e0910261e6c22a8dfa818319bc96b402b82ae0a5c03087b71bfa00ac8c840779bc2055c6ca82971bfe04740018de11b2a37fc08e80c11c121b0c03b866f0d1a1f3c8a1809501cb381c0e78068812b37840ab8297179e0aa46eb8dc510dd01de18381fe80c300dc3db40439b4a375c3ea8e04807b069c04a8275007a44bc0b3816902724524019806101de0264018823301ca011402181e1247a02fc32285bb0b5a01dca0382df034a094c0ae4097817e078a04ad12f02d207ca01ed12f02ce04e48a48033007a069c07a800f03b900f6019809904ea06ac04b8095225e059c8a4803d04ea00cc05f8c00812b02540498043225e) (ReplayFast.packedGroup 6 0x7a40138116801300fc3a1858f031d001e05e800501c60a64012400581c6001c002871d0012199c112800f00b2095c00b801f1d723b1c0008eb303821fb43f781db101a07c400a8e6b1d5a13a42438697088204c49128018803f003c004800501c61f9c14c80a1005200ac000801e8057001c07182990fce0014004800f0142199c11280591d6d00a60718667044a016438e8ec4803f038c14c87e70142005c12b80090cce0014112800f00b21b2400f8eb103821fb43f781db101a07c400a802d1cc9007e07182990fce028400b80090cce0014112800f00b2121c3cd8eb10cce089402c81c10fde203400a8eaa802f038c0048667000a089400780590e3a001c0cc817f02aa00040d881c10fda076c3ec81f103aa13a424385250f3606cc16880c4802b11541688330801f00540718299001e0024006808900fe049c3f381cd049e00a400b80a102e9005e050837106ca3b3409d8ee4802b038c14c811f01c60a6434e800d01c61f9c14c825d02da017413180a901ba08241c881bf0465003e364869d002a003c07182990fce001c00b80a109c205ea00bc6c90165005607187e70532001c00b8089002a014c00480e30fce0a64003801f0142071a00fc0e30fce0a641b88365014240c409d8f16802b028477a400980120054048801781c60a6400640158d92002405980050e3a038c3f38007002a3e0472b8f77002e3cb4015801f1dad00ae00387e7002a001400486a51f0a1c747c080171e5a1b240598f7701c6395c01b817d05fe118c01582cb1ee200b60e880d2802f1f9c07182990142015c110824100850056002871d01c61f9c14c801501423e4200ac009024e1a9436480b3000a1f9c0718015002e064c7958ed508c60b3440581f0802f1a9400a80170012049c3508005005a103c22e81a1034e09fa016c017000a038c3f38299005a118c0cb8191032a074c17e81ef0a4a0422016c0170012049c00280e30fce1a740168e4b15ee019a016c017000a1f9c07180610fa644fc3fe881103e2204c7998f29058200b40f740178fce038c0048127000a3b6c0b28e371d9e118c01b802b0596005c769802d830a0b52015c331101e20343fe87d10b164c0200ac00901c60a64006807f011a049c35084e9090e0bec0c2818b05150026002871d01c61f9c14c869d001200540008123023e308404a401580121f9c36480071b7a13340598f7680131b2434e8009001f02cc0554009800a038c3f382990d3a0004098800f001213a46e380151b4236ec6c88db3003f00dc58387b6802b1a7426280151db638dc767801702b63b5200bc2c1059607bc769401593021f143e381db0fa21edc03340098e3a3dec6e08ed91cba00dc11881c4800b038c3f38299000e1a740028f4700023d140048db5099a04c408f800f81c61f9c14c802a8013038c14c800d011a00cc13a801a800b038c0028299000e3a140048d93024e38e40008e83007605e4006800f0482398402881b905ba3a041f783651cf5003e0bc836b1cf900260718299000a001c74280011d061334115813117c6013c0268e61002e38e2002c0e30d920a6434e800f000a02cc0574005801e199c3f380e305321a740008015000a199c34e81e7003e21dc97b837106ca36bc6ef8def027608ea002c0e30532003c00080a3005a0014004402d8fce038c14c869d041608ac35288771b4604c417c931b0d361aca002c0a3000a1a7407182990fce003c01684cd014237ba016c0e30fce0a640988be31b4600ae006825d002f00cc3594015843a05dc038819b02a2007a007c0e30fce0a64050866701c60a6400780a3003e082c3528229011e0a347f9400f800e038c14c8ee101c60a640939014800f1c9c017800701c60a6436487e701663d14004c19b06ca403494e8fe4800f1c9c0178721000e01a48054007800e00bc39081cd0542002417486cf001e155c08d81a50242043c7578ec31b3a39040208085025a036c05481f5002a011489781e50055003e017800705420024390800f1d5e3de43338017024a08f47788fbb0146084c00f40178e42151434e80b91c35003e0038181005e0a840048721001e396c00b8d9d09ba012c02782211cd1005e00382a1005e00241748545008204940c7822f0c2a117c07781af00c5003e0038181005e0a8400482e9180e1c8406a800f014600b433381e7003e1a94109822906ca011c11e812d01b6023c6a78fab002e3e8a023c22901ee380c1348df6805b00fc00382a10e4212b47c6400f800e0a84390800f00723e3a007c007030200bc15080090e4203543338371001e049418280f7003e00fc00284ad09ba38ba007cecb095a3bea004c71b0e42151484b818d01aa0dc478d84ad215d001e003871b0e4203cc390871b005e001c0078009057e090c09b9096801f003c1638243008e425a004c007005e1c6c390869d0012090c77c90971d7e032434082b7046a091404380991f8241740e1802d05ba05c4844837d07de40ca004c0070e420354024802f0a8a1a7417486cf05220bbc03780091d5e0a747bc824701d602e626780aa80130a442a28009012218540734007805e1c9c39085450432402c15f810b1d0e1a0402382b7000e046c04c8090805f1c9c3908545005e02e40788219057e3b7c0748e8681e302e4017871b0e4203c4079c12f02360ba475f40f18d3a)) (q (ReplayFast.packedGroup 4 0x54a001c03f0006001404b4003827e000c05682d9243602740618aa70161000e0018005012e0b6490d8163013a030c01f813f00f615142a9854d0042032a002c275000600cc0b7801a800709d404e85590c1202c405f85cd12c6218c432886710061d7443092190efa02b413780e0800300e4000800301c60192001c0010012000c85980d9053200fc007818e8007000400490b3000600440048093000e00148564007801200448138007001a1c9c853400d9d7a046c851400780120044813800702323af2003c0030126002481380dd0e3a0034763800701da3912006c0090232409a001c011001242b400480110002004c001867b0fce039406b80810d76409c38e8ec71fc238cc05280230f9e450c1364003802600d4001807304960032001cec9006a426c01b8013204e0054105824b046e38d47e181150682000a00acec900f20154813832b00be02d47e18e35009e045405b807480270abc85940018022002436d86d9215a1c8439190a7204e0004009824505423b2484e80371fc604cc05282c1047e0694266812b1c690046089801100271b54004806d007e00c40f1832107de00f43cf81530db61004847825700ee01f421180d080230024859815301ba036406f866f0d921b14009809f01f60e2485c835d033e004412687b4801f) (q (ReplayFast.packedGroup 2 0x6b402d800105b2022a001c001036a01aa000c00102de09d400d800303760006000800504ea033a002c00100060b6490d80c3019a002c0608005205a029a002d149081e0b6400183b710920f9c0634001800606f431480bf000600cc004800106ee001400340098006020c00580ba800f0074001400588c2) (ReplayFast.packedGroup 1 0x1013600040028003037a016a001c03300050016001800100660b640db808a8007000403580030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29548 : (runProg 6 (evenMask 217) (s29548,get4 s29548 0) p29548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 57] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h38 h56 h58 h64 h70 h78 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R Z7659 u64 64),(R u1 Z3 1)⟩,⟨Z983,Z4798,Z983,Z983⟩,⟨(R u26 Z1532 26),(R Z5423 u38 38),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2325 109),Z6843,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z175,Z3830,(R (R Z7796 u58 58) u64 64),Z175⟩,⟨Z1098,(R Z4929 u38 38),Z1098,Z1098⟩,⟨(R Z1675 u80 80),Z5663,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2558 113),(R Z6974 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4208,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1191,Z5042,Z1191,Z1191⟩,⟨(R u109 Z1918 109),(R Z5823 u38 38),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2830,(R Z7200 u58 58),Z2830,Z2830⟩⟩,⟨⟨Z606,(R Z4592 u38 38),Z606,Z606⟩,⟨Z1371,(R Z5291 u38 38),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6682 u58 58),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3181 u58 58) u64 64),Z7476,(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R Z7684 u64 64),(R u65 Z29 65)⟩,⟨Z1000,Z4821,Z1000,Z1000⟩,⟨Z1591,Z5466,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6871,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z194,Z3877,(R Z7835 u58 58),Z194⟩,⟨Z1114,Z4951,Z1114,Z1114⟩,⟨Z1773,(R (R Z5685 u38 38) u126 126),Z1773,Z1773⟩,⟨(R u56 Z2645 56),(R Z7003 u70 70),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4284 u38 38),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1211 56),Z5202,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z1994 u70 70),(R (R Z5866 u124 124) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2852 56),(R (R Z7292 u58 58) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z732 16),Z4670,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1407,Z5318,Z1407,Z1407⟩,⟨(R u43 Z2224 43),Z6733,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3261,(R Z7511 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,Z7737,(R u65 Z65 65)⟩,⟨Z1023,Z4862,Z1023,Z1023⟩,⟨(R u93 Z1611 93),(R Z5487 u38 38),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2506 113),(R Z6897 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z309,Z4003,Z309,Z309⟩,⟨Z1148,Z4992,Z1148,Z1148⟩,⟨Z1838,(R Z5762 u38 38),Z1838,Z1838⟩,⟨(R u49 Z2694 49),(R (R Z7032 u58 58) u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z463,(R Z4362 u126 126),Z463,Z463⟩,⟨Z1239,Z5225,Z1239,Z1239⟩,⟨Z2047,Z6206,Z2047,Z2047⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7424,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4739,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1425 26),Z5354,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2242,Z6790,Z2242,Z2242⟩,⟨Z3337,Z7561,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R Z7765 u64 64),(R u65 Z128 65)⟩,⟨Z1040,Z4883,Z1040,Z1040⟩,⟨(R u16 Z1637 16),(R Z5548 u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2522,(R Z6947 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z335,Z4084,Z335,Z335⟩,⟨Z1168,Z5022,Z1168,Z1168⟩,⟨Z1873,(R Z5789 u38 38),Z1873,Z1873⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7116 u58 58),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4494,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1309 26),Z5271,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2080,Z6506,Z2080,Z2080⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7452 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4776 u38 38),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5392 u38 38),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),Z6819,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3433,(R Z7631 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3525,Z7668,(R u1 Z14 1)⟩,⟨Z988,Z4804,Z988,Z988⟩,⟨(R u93 (R u78 Z1548 78) 93),(R Z5428 u124 124),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u45 Z2332 45),(R Z6847 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z179,Z3859,Z7812,Z179⟩,⟨Z1102,(R Z4934 u124 124),Z1102,Z1102⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5667,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6979 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z4228,Z359,Z359⟩,⟨Z1195,(R Z5048 u124 124),Z1195,Z1195⟩,⟨Z1939,(R (R Z5829 u38 38) u124 124),Z1939,Z1939⟩,⟨(R Z2834 u120 120),(R Z7237 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4628 u38 38),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1387,(R Z5300 u124 124),Z1387,Z1387⟩,⟨(R Z2178 u58 58),(R Z6700 u64 64),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R Z3232 u64 64),(R Z7482 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,(R Z7695 u58 58),(R u65 Z34 65)⟩,⟨Z1004,Z4839,Z1004,Z1004⟩,⟨(R u93 Z1599 93),(R Z5471 u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨Z2435,(R Z6876 u58 58),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R Z7845 u64 64),(R u65 Z232 65)⟩,⟨Z1125,Z4957,Z1125,Z1125⟩,⟨Z1780,(R Z5699 u124 124),Z1780,Z1780⟩,⟨Z2652,(R (R Z7008 u64 64) u70 70),Z2652,Z2652⟩⟩,⟨⟨Z389,Z4316,Z389,Z389⟩,⟨(R u56 Z1217 56),Z5207,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2018,Z5986,Z2018,Z2018⟩,⟨(R (R u56 Z2861 56) u64 64),Z7403,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4698 u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1411,Z5322,Z1411,Z1411⟩,⟨(R u107 Z2228 107),Z6742,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),Z7526,(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3684,(R Z7746 u58 58),(R Z87 u70 70)⟩,⟨Z1028,Z4867,Z1028,Z1028⟩,⟨Z1615,(R Z5497 u126 126),Z1615,Z1615⟩,⟨(R u113 Z2510 113),(R (R Z6916 u64 64) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z322,(R Z4020 u38 38),Z322,Z322⟩,⟨Z1152,(R Z4999 u124 124),Z1152,Z1152⟩,⟨Z1849,(R Z5767 u38 38),Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R (R (R Z7036 u58 58) u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4374,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1249 u120 120),(R Z5233 u126 126),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u56 Z2055 56),Z6334,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7429,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4744,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1429 26),(R Z5360 u124 124),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2246 43),Z6796,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3353,Z7569,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z158,Z3761,(R Z7775 u64 64),Z158⟩,⟨(R Z1064 u29 29),(R Z4891 u124 124),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1652,Z5554,Z1652,Z1652⟩,⟨(R u49 Z2528 49),(R Z6955 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z342,(R Z4110 u124 124),Z342,Z342⟩,⟨Z1178,(R Z5027 u126 126),Z1178,Z1178⟩,⟨Z1877,(R (R Z5794 u38 38) u126 126),Z1877,Z1877⟩,⟨(R Z2785 u126 126),(R Z7136 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4558 u38 38),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1315 26),(R Z5277 u38 38),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2088,Z6542,Z2088,Z2088⟩,⟨(R Z3077 u64 64),Z7456,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z941,(R Z4781 u124 124),Z941,Z941⟩,⟨(R u93 Z1497 93),(R Z5400 u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),Z6823,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3470,Z7643,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,Z7674,(R u65 Z21 65)⟩,⟨Z992,Z4808,Z992,Z992⟩,⟨Z1577,(R Z5446 u38 38),Z1577,Z1577⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6855 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z186,Z3863,(R Z7821 u58 58),Z186⟩,⟨Z1106,Z4938,Z1106,Z1106⟩,⟨Z1745,(R Z5672 u38 38),Z1745,Z1745⟩,⟨(R u113 Z2604 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z363,(R Z4244 u124 124),Z363,Z363⟩,⟨Z1200,(R Z5055 u124 124),Z1200,Z1200⟩,⟨Z1980,(R (R Z5836 u38 38) u124 124),Z1980,Z1980⟩,⟨(R Z2838 u120 120),(R Z7256 u64 64),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4640 u38 38) u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1391,(R Z5305 u126 126),Z1391,Z1391⟩,⟨Z2201,(R Z6716 u70 70),Z2201,Z2201⟩,⟨Z3238,(R Z7486 u58 58),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7721 u58 58),(R u1 Z39 1)⟩,⟨Z1008,Z4843,Z1008,Z1008⟩,⟨Z1603,(R Z5478 u124 124),Z1603,Z1603⟩,⟨(R Z2483 u80 80),(R Z6880 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z268 u14 14),Z3886,(R Z7850 u64 64),(R Z268 u14 14)⟩,⟨Z1134,Z4961,Z1134,Z1134⟩,⟨(R u43 Z1789 43),(R Z5753 u38 38),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7020 u58 58) u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4338 u38 38),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1222,Z5213,Z1222,Z1222⟩,⟨Z2028,(R Z6042 u70 70),Z2028,Z2028⟩,⟨Z2893,Z7407,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z785 16),Z4706,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u26 Z1415 26),Z5328,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2233 107),Z6758,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7534,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,Z7754,(R u1 Z100 1)⟩,⟨Z1032,(R Z4873 u124 124),Z1032,Z1032⟩,⟨Z1623,(R (R Z5506 u124 124) u126 126),Z1623,Z1623⟩,⟨(R u113 Z2514 113),(R Z6936 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z326,(R Z4042 u126 126),Z326,Z326⟩,⟨Z1156,(R Z5013 u38 38),Z1156,Z1156⟩,⟨Z1858,Z5773,Z1858,Z1858⟩,⟨(R u113 Z2725 113),Z7073,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4392 u38 38),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1253 u120 120),Z5251,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2059 56),(R Z6442 u58 58),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u43 Z3015 43),(R Z7442 u58 58),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z883,(R Z4749 u126 126),Z883,Z883⟩,⟨Z1444,Z5376,Z1444,Z1444⟩,⟨(R u43 Z2250 43),Z6802,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3373,Z7593,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z162,Z3773,(R Z7786 u64 64),Z162⟩,⟨(R u93 Z1070 93),(R Z4896 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1658,Z5567,Z1658,Z1658⟩,⟨(R u113 Z2550 113),(R Z6962 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z4118,Z347,Z347⟩,⟨Z1182,(R Z5031 u38 38),Z1182,Z1182⟩,⟨Z1882,(R Z5808 u124 124),Z1882,Z1882⟩,⟨(R u56 Z2795 56),Z7154,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 Z570 16),Z4570,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u26 Z1324 26),(R Z5282 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2098 u120 120),(R Z6562 u58 58),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u45 Z3111 45),Z7462,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z959,Z4785,Z959,Z959⟩,⟨(R u93 Z1507 93),(R Z5409 u124 124),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2313 109),(R Z6828 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3491,Z7648,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7680 u58 58),(R u65 Z25 65)⟩,⟨Z996,Z4814,Z996,Z996⟩,⟨Z1581,(R Z5452 u126 126),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6863,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z190,Z3873,(R Z7828 u58 58),Z190⟩,⟨Z1110,(R Z4944 u38 38),Z1110,Z1110⟩,⟨Z1755,(R Z5680 u38 38),Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R (R Z6999 u58 58) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4252,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1206,Z5196,Z1206,Z1206⟩,⟨Z1990,(R Z5854 u124 124),Z1990,Z1990⟩,⟨(R u56 Z2844 56),(R Z7286 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),Z4652,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨Z1397,(R Z5312 u126 126),Z1397,Z1397⟩,⟨(R u43 Z2211 43),(R Z6724 u70 70),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3244,Z7502,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z7731 u64 64),(R u1 Z43 1)⟩,⟨Z1019,Z4848,Z1019,Z1019⟩,⟨Z1607,(R Z5482 u38 38),Z1607,Z1607⟩,⟨(R u49 Z2490 49),(R Z6889 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3984,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1144 u70 70),Z4969,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u107 Z1828 107),(R Z5758 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7026 u64 64) u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1232,Z5217,Z1232,Z1232⟩,⟨Z2041,(R (R Z6098 u64 64) u70 70),Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z7414,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z795 16),Z4734,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1421,(R Z5337 u124 124),Z1421,Z1421⟩,⟨(R u107 Z2237 107),Z6784,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3322,(R Z7545 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R Z7761 u58 58),(R u65 Z118 65)⟩,⟨Z1036,(R Z4878 u38 38),Z1036,Z1036⟩,⟨Z1630,Z5527,Z1630,Z1630⟩,⟨(R u113 Z2518 113),(R Z6941 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z331,Z4062,Z331,Z331⟩,⟨Z1163,(R Z5018 u124 124),Z1163,Z1163⟩,⟨Z1866,(R Z5780 u124 124),Z1866,Z1866⟩,⟨(R u56 Z2745 56),Z7079,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4416 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1293 93),Z5257,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2069 56),(R Z6486 u58 58),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u107 Z3042 107),Z7448,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z921,Z4770,Z921,Z921⟩,⟨(R (R Z1461 u90 90) u124 124),Z5381,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),Z6810,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3382,(R Z7610 u58 58),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z166,Z3826,Z7791,Z166⟩,⟨Z1091,Z4921,Z1091,Z1091⟩,⟨Z1666,(R Z5579 u126 126),Z1666,Z1666⟩,⟨(R u113 Z2554 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z351,Z4196,Z351,Z351⟩,⟨Z1186,Z5036,Z1186,Z1186⟩,⟨Z1887,(R Z5818 u38 38),Z1887,Z1887⟩,⟨Z2813,Z7167,Z2813,Z2813⟩⟩,⟨⟨Z589,(R Z4582 u126 126),Z589,Z589⟩,⟨Z1360,(R Z5286 u38 38),Z1360,Z1360⟩,⟨Z2102,(R Z6600 u64 64),Z2102,Z2102⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7470,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z968,(R Z4791 u38 38),Z968,Z968⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5416 u124 124),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u109 Z2319 109),Z6839,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3500,Z7653,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R Z7665 u58 58),(R u1 Z4 1)⟩,⟨Z984,Z4799,Z984,Z984⟩,⟨Z1534,Z5424,Z1534,Z1534⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6844,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨Z176,Z3831,Z7803,Z176⟩,⟨Z1099,Z4930,Z1099,Z1099⟩,⟨(R Z1676 u80 80),(R Z5664 u38 38),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2574,(R Z6975 u70 70),Z2574,Z2574⟩⟩,⟨⟨Z356,Z4214,Z356,Z356⟩,⟨Z1192,(R Z5044 u124 124),Z1192,Z1192⟩,⟨(R u109 Z1924 109),(R (R Z5825 u38 38) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2831,(R Z7201 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z607,Z4604,Z607,Z607⟩,⟨Z1383,(R Z5295 u124 124),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6685 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3182 u64 64),(R Z7477 u58 58),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R Z7685 u58 58),(R u65 Z30 65)⟩,⟨Z1001,(R Z4823 u124 124),Z1001,Z1001⟩,⟨Z1592,Z5467,Z1592,Z1592⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6872 u58 58),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R Z7836 u64 64),(R u1 Z195 1)⟩,⟨Z1115,Z4952,Z1115,Z1115⟩,⟨Z1775,(R Z5686 u38 38),Z1775,Z1775⟩,⟨(R u56 Z2646 56),(R Z7004 u70 70),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z372,(R Z4302 u124 124),Z372,Z372⟩,⟨Z1212,Z5203,Z1212,Z1212⟩,⟨(R Z1995 u70 70),(R Z5867 u124 124),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2853 56),Z7399,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4672,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1408,(R Z5319 u38 38),Z1408,Z1408⟩,⟨(R u43 Z2225 43),Z6736,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3263,Z7518,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R Z7739 u58 58),(R u65 Z69 65)⟩,⟨Z1024,Z4863,Z1024,Z1024⟩,⟨(R u93 Z1612 93),(R Z5492 u126 126),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2507 113),(R (R Z6899 u58 58) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z310,Z4010,Z310,Z310⟩,⟨Z1149,(R Z4994 u38 38),Z1149,Z1149⟩,⟨Z1840,(R Z5763 u38 38),Z1840,Z1840⟩,⟨(R u113 Z2708 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4364 u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1241,(R Z5227 u38 38),Z1241,Z1241⟩,⟨Z2048,Z6214,Z2048,Z2048⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7425,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4741,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1426 26),(R Z5355 u38 38),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2243 43),(R Z6792 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3339,(R Z7563 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7767 u64 64),(R u65 Z130 65)⟩,⟨Z1041,(R Z4886 u124 124),Z1041,Z1041⟩,⟨(R u16 Z1639 16),(R Z5549 u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2523 49),(R Z6950 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z336,(R Z4092 u38 38),Z336,Z336⟩,⟨Z1175,Z5023,Z1175,Z1175⟩,⟨Z1874,(R Z5790 u38 38),Z1874,Z1874⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7117 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4496,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1310 26),Z5272,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2082,Z6514,Z2082,Z2082⟩,⟨(R (R Z3074 u58 58) u64 64),Z7453,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z932,Z4777,Z932,Z932⟩,⟨(R u93 Z1493 93),(R (R Z5394 u38 38) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z6820,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3436,(R (R Z7632 u58 58) u64 64),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z7669,(R u1 Z18 1)⟩,⟨Z989,(R Z4805 u38 38),Z989,Z989⟩,⟨(R u93 (R u78 Z1553 78) 93),(R Z5429 u126 126),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u45 Z2335 45),Z6849,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z183,Z3860,(R Z7814 u64 64),Z183⟩,⟨Z1103,(R Z4935 u126 126),Z1103,Z1103⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5669 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6980 u58 58) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z4232,Z360,Z360⟩,⟨Z1196,(R Z5049 u126 126),Z1196,Z1196⟩,⟨Z1970,(R (R Z5830 u38 38) u126 126),Z1970,Z1970⟩,⟨(R Z2835 u120 120),(R Z7246 u58 58),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z615,(R Z4632 u38 38),Z615,Z615⟩,⟨Z1388,(R Z5301 u126 126),Z1388,Z1388⟩,⟨(R Z2179 u58 58),(R (R Z6710 u58 58) u64 64),(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨(R Z3234 u64 64),Z7483,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7696 u64 64),Z35⟩,⟨Z1005,Z4840,Z1005,Z1005⟩,⟨(R u93 Z1600 93),Z5472,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R Z2456 u64 64),(R Z6877 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R Z7847 u64 64),(R u65 Z233 65)⟩,⟨Z1126,(R Z4958 u38 38),Z1126,Z1126⟩,⟨Z1781,(R Z5700 u126 126),Z1781,Z1781⟩,⟨Z2664,(R (R Z7014 u58 58) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z398,Z4322,Z398,Z398⟩,⟨(R u56 Z1219 56),Z5208,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2020,Z5990,Z2020,Z2020⟩,⟨(R (R u56 Z2864 56) u64 64),Z7404,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4700 u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1412,(R Z5324 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z6743,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7527,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R Z7747 u64 64),Z88⟩,⟨Z1029,(R Z4868 u38 38),Z1029,Z1029⟩,⟨Z1616,(R Z5500 u124 124),Z1616,Z1616⟩,⟨(R u113 Z2511 113),(R Z6932 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z4024,Z323,Z323⟩,⟨Z1153,(R Z5000 u126 126),Z1153,Z1153⟩,⟨Z1850,Z5768,Z1850,Z1850⟩,⟨(R u113 Z2718 113),Z7049,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4376,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1250 u120 120),Z5248,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2056,(R Z6346 u64 64),Z2056,Z2056⟩,⟨Z2999,Z7430,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4745,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1430,(R Z5361 u126 126),Z1430,Z1430⟩,⟨(R u43 Z2247 43),Z6798,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3357,Z7574,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3762,(R Z7781 u64 64),Z159⟩,⟨Z1065,(R Z4892 u126 126),Z1065,Z1065⟩,⟨Z1653,(R Z5557 u126 126),Z1653,Z1653⟩,⟨(R u49 Z2529 49),(R (R Z6958 u64 64) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z344,(R Z4112 u124 124),Z344,Z344⟩,⟨Z1179,Z5028,Z1179,Z1179⟩,⟨Z1878,(R Z5795 u38 38),Z1878,Z1878⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7143 u58 58),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4560 u38 38),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1318 26),Z5278,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2090,Z6550,Z2090,Z2090⟩,⟨(R (R Z3078 u58 58) u64 64),Z7457,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z953,(R Z4782 u126 126),Z953,Z953⟩,⟨(R u93 Z1499 93),Z5403,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),Z6824,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3471,Z7644,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,Z7675,(R u65 Z22 65)⟩,⟨Z993,(R Z4810 u124 124),Z993,Z993⟩,⟨Z1578,Z5447,Z1578,Z1578⟩,⟨(R u109 Z2360 109),Z6857,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z187,Z3864,(R Z7822 u64 64),Z187⟩,⟨Z1107,Z4940,Z1107,Z1107⟩,⟨Z1746,Z5674,Z1746,Z1746⟩,⟨(R u113 Z2605 113),(R Z6992 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4246 u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1201,(R Z5056 u126 126),Z1201,Z1201⟩,⟨Z1981,(R (R Z5837 u38 38) u126 126),Z1981,Z1981⟩,⟨Z2839,(R Z7263 u58 58),Z2839,Z2839⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R Z4644 u38 38) u126 126),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1393,Z5306,Z1393,Z1393⟩,⟨Z2202,(R Z6719 u70 70),Z2202,Z2202⟩,⟨Z3239,(R Z7487 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,Z7727,(R u1 Z40 1)⟩,⟨Z1009,Z4844,Z1009,Z1009⟩,⟨Z1604,(R Z5479 u126 126),Z1604,Z1604⟩,⟨(R Z2484 u80 80),(R Z6882 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3974,(R (R Z7851 u58 58) u64 64),(R (R Z269 u14 14) u38 38)⟩,⟨Z1136,(R Z4963 u124 124),Z1136,Z1136⟩,⟨(R u107 Z1815 107),Z5754,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2677 u120 120),(R (R Z7021 u64 64) u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4340 u38 38),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1228,(R Z5214 u38 38),Z1228,Z1228⟩,⟨Z2029,(R Z6062 u70 70),Z2029,Z2029⟩,⟨(R u113 Z2921 113),(R Z7410 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z786 16),Z4708,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u26 Z1416 26),Z5330,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2234 107),Z6779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3317,Z7535,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,Z7755,(R u65 Z115 65)⟩,⟨Z1033,(R Z4874 u126 126),Z1033,Z1033⟩,⟨Z1625,(R Z5507 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R Z6937 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z4046,Z328,Z328⟩,⟨Z1159,Z5014,Z1159,Z1159⟩,⟨Z1862,Z5774,Z1862,Z1862⟩,⟨(R u113 Z2726 113),Z7074,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4396,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨(R u56 Z2066 56),(R Z6448 u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u43 Z3018 43),(R Z7443 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u26 Z894 26),Z4750,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1445,Z5377,Z1445,Z1445⟩,⟨(R u43 Z2251 43),(R Z6805 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3375,(R Z7596 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z163,Z3794,Z7787,Z163⟩,⟨(R u93 Z1076 93),Z4897,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1660,(R Z5570 u126 126),Z1660,Z1660⟩,⟨(R u113 Z2551 113),(R Z6966 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z348,Z4120,Z348,Z348⟩,⟨Z1183,(R (R Z5033 u38 38) u124 124),Z1183,Z1183⟩,⟨Z1884,(R Z5809 u126 126),Z1884,Z1884⟩,⟨(R u56 Z2796 56),Z7158,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4572,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R u26 Z1329 26) u58 58),(R Z5283 u126 126),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R Z2099 u120 120),(R Z6563 u58 58),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u109 Z3143 109),Z7464,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z960,Z4787,Z960,Z960⟩,⟨(R u93 Z1510 93),(R Z5410 u126 126),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2314 109),Z6829,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3495,(R Z7650 u58 58),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R Z7681 u64 64),(R u65 Z26 65)⟩,⟨Z997,Z4816,Z997,Z997⟩,⟨Z1582,Z5453,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6865,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z191,Z3874,(R Z7829 u64 64),Z191⟩,⟨Z1111,Z4946,Z1111,Z1111⟩,⟨(R Z1756 u38 38),(R Z5681 u38 38),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2617 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z368 16),Z4254,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1207,Z5198,Z1207,Z1207⟩,⟨(R Z1991 u70 70),(R Z5855 u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2846 56),Z7287,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4656,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1401,Z5313,Z1401,Z1401⟩,⟨(R u43 Z2213 43),(R Z6725 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3246,Z7504,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R (R Z7732 u58 58) u64 64),(R u1 Z45 1)⟩,⟨Z1020,Z4859,Z1020,Z1020⟩,⟨Z1608,(R Z5483 u38 38),Z1608,Z1608⟩,⟨(R u49 Z2491 49),(R Z6891 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3994,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨(R Z1145 u70 70),Z4970,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u107 Z1830 107),(R Z5759 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2681,(R Z7027 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1233,(R Z5219 u124 124),Z1233,Z1233⟩,⟨Z2043,(R (R Z6100 u64 64) u70 70),Z2043,Z2043⟩,⟨(R u113 Z2937 113),Z7418,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4735,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1422,(R Z5338 u126 126),Z1422,Z1422⟩,⟨(R u107 Z2239 107),Z6786,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3324,Z7548,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R Z7762 u64 64),(R u65 Z125 65)⟩,⟨Z1037,(R (R Z4880 u38 38) u124 124),Z1037,Z1037⟩,⟨(R u16 Z1631 16),(R Z5543 u38 38),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2519 113),(R Z6942 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z332,Z4064,Z332,Z332⟩,⟨Z1164,(R Z5019 u126 126),Z1164,Z1164⟩,⟨Z1867,(R Z5781 u126 126),Z1867,Z1867⟩,⟨(R u56 Z2749 56),(R Z7081 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4418,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1299 93),Z5268,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2076,(R Z6487 u58 58),Z2076,Z2076⟩,⟨(R u107 Z3044 107),Z7449,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z922,Z4772,Z922,Z922⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5382 u38 38),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),Z6812,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3384,(R Z7617 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z167,Z3827,(R Z7792 u58 58),Z167⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨Z1669,Z5580,Z1669,Z1669⟩,⟨(R u113 Z2555 113),(R Z6971 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z352,Z4198,Z352,Z352⟩,⟨Z1187,(R Z5039 u124 124),Z1187,Z1187⟩,⟨Z1888,(R (R Z5820 u38 38) u124 124),Z1888,Z1888⟩,⟨Z2827,(R Z7168 u58 58),Z2827,Z2827⟩⟩,⟨⟨Z593,(R Z4584 u126 126),Z593,Z593⟩,⟨Z1361,(R Z5287 u38 38),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6622 u58 58),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7471,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z970,Z4794,Z970,Z970⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5419,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u109 Z2320 109),Z6840,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3501,Z7655,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R Z7666 u64 64),(R u1 Z8 1)⟩,⟨Z985,Z4801,Z985,Z985⟩,⟨(R u26 Z1537 26),Z5425,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨Z2329,Z6845,Z2329,Z2329⟩⟩,⟨⟨Z177,Z3854,(R Z7810 u58 58),Z177⟩,⟨Z1100,Z4931,Z1100,Z1100⟩,⟨(R Z1677 u80 80),Z5665,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2575,(R Z6976 u70 70),Z2575,Z2575⟩⟩,⟨⟨Z357,Z4216,Z357,Z357⟩,⟨Z1193,(R Z5045 u126 126),Z1193,Z1193⟩,⟨(R u109 Z1925 109),(R (R Z5826 u38 38) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2832,(R Z7226 u64 64),Z2832,Z2832⟩⟩,⟨⟨(R Z612 u80 80),(R Z4624 u38 38),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1384,(R Z5296 u126 126),Z1384,Z1384⟩,⟨Z2155,(R Z6694 u58 58),Z2155,Z2155⟩,⟨(R (R Z3184 u58 58) u64 64),(R Z7478 u64 64),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7686 u64 64),(R u65 Z31 65)⟩,⟨Z1002,(R Z4824 u126 126),Z1002,Z1002⟩,⟨(R Z1594 u29 29),Z5468,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6873 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R Z7838 u58 58),(R u1 Z200 1)⟩,⟨Z1122,Z4954,Z1122,Z1122⟩,⟨Z1778,Z5693,Z1778,Z1778⟩,⟨(R u56 Z2647 56),(R Z7005 u70 70),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z385,(R Z4304 u124 124),Z385,Z385⟩,⟨(R u56 Z1214 56),(R Z5205 u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1996,(R Z5868 u126 126),Z1996,Z1996⟩,⟨(R u56 Z2856 56),Z7401,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4676,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1409,Z5320,Z1409,Z1409⟩,⟨(R u107 Z2226 107),Z6738,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3300,Z7522,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z7740 u64 64),(R u65 Z70 65)⟩,⟨Z1026,(R Z4865 u124 124),Z1026,Z1026⟩,⟨(R u93 Z1613 93),Z5494,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2508 113),(R (R Z6900 u64 64) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z315,Z4012,Z315,Z315⟩,⟨Z1150,Z4996,Z1150,Z1150⟩,⟨Z1841,(R (R Z5765 u38 38) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2712 113),(R (R Z7034 u58 58) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4366,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1244,Z5230,Z1244,Z1244⟩,⟨Z2049,Z6218,Z2049,Z2049⟩,⟨(R (R Z2996 u90 90) u124 124),Z7427,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4742,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1427 26),Z5357,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2244 43),Z6793,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3351,(R (R Z7566 u58 58) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R (R Z7768 u58 58) u64 64),Z139⟩,⟨Z1042,(R Z4887 u126 126),Z1042,Z1042⟩,⟨(R u16 Z1642 16),Z5550,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2525 49),(R Z6951 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z4096,Z340,Z340⟩,⟨Z1176,Z5024,Z1176,Z1176⟩,⟨Z1875,(R Z5791 u38 38),Z1875,Z1875⟩,⟨(R Z2783 u120 120),(R Z7126 u58 58),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4506 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1312 26),(R Z5274 u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2084,Z6518,Z2084,Z2084⟩,⟨(R (R Z3075 u58 58) u64 64),Z7454,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4778,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u93 Z1494 93),(R (R Z5395 u38 38) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z6821,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3437,Z7636,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R Z7671 u58 58),(R u65 Z19 65)⟩,⟨Z990,Z4806,Z990,Z990⟩,⟨(R u78 Z1559 78),Z5430,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2356 109),Z6850,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z184,Z3861,(R Z7816 u64 64),Z184⟩,⟨Z1104,Z4936,Z1104,Z1104⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5670 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6981 u64 64) u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z361 16),Z4234,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1198,Z5050,Z1198,Z1198⟩,⟨Z1972,(R Z5831 u38 38),Z1972,Z1972⟩,⟨(R Z2836 u120 120),(R Z7247 u64 64),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4637 u38 38) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1389,Z5302,Z1389,Z1389⟩,⟨Z2197,(R (R Z6712 u58 58) u64 64),Z2197,Z2197⟩,⟨(R Z3235 u64 64),(R Z7484 u58 58),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7703 u58 58),(R u1 Z36 1)⟩,⟨Z1006,(R Z4841 u38 38),Z1006,Z1006⟩,⟨(R u93 Z1601 93),(R Z5473 u38 38),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2478,Z6878,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R (R Z7848 u58 58) u64 64),(R u65 Z239 65)⟩,⟨Z1128,Z4959,Z1128,Z1128⟩,⟨Z1782,Z5701,Z1782,Z1782⟩,⟨Z2670,(R (R Z7015 u64 64) u70 70),Z2670,Z2670⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4330,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u56 Z1220 56),Z5210,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2021,Z6006,Z2021,Z2021⟩,⟨(R (R u56 Z2865 56) u64 64),Z7405,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4702 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1413,(R Z5325 u126 126),Z1413,Z1413⟩,⟨(R u107 Z2230 107),(R Z6746 u58 58),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7529 u58 58),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R Z7752 u58 58),(R u1 Z89 1)⟩,⟨Z1030,Z4870,Z1030,Z1030⟩,⟨Z1617,(R Z5501 u126 126),Z1617,Z1617⟩,⟨(R u113 Z2512 113),(R Z6933 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z324,Z4032,Z324,Z324⟩,⟨Z1154,Z5001,Z1154,Z1154⟩,⟨Z1853,Z5769,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z7051 u58 58),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z498 78),Z4384,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1251 u120 120),Z5249,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2057 56),(R Z6348 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u43 Z3005 43),(R Z7432 u58 58),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4746,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1432,Z5362,Z1432,Z1432⟩,⟨(R u43 Z2248 43),Z6800,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3359,(R Z7577 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3763,Z7783,Z160⟩,⟨(R Z1067 u29 29),Z4893,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1655,(R Z5560 u38 38),Z1655,Z1655⟩,⟨(R u49 Z2532 49),(R Z6959 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z345,(R Z4114 u126 126),Z345,Z345⟩,⟨Z1180,(R Z5029 u38 38),Z1180,Z1180⟩,⟨Z1879,Z5802,Z1879,Z1879⟩,⟨Z2787,(R Z7144 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z559,Z4564,Z559,Z559⟩,⟨(R u26 Z1319 26),Z5279,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2093,Z6554,Z2093,Z2093⟩,⟨Z3105,(R Z7459 u58 58),Z3105,Z3105⟩⟩,⟨⟨Z957,Z4783,Z957,Z957⟩,⟨(R u93 Z1501 93),(R Z5405 u124 124),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2307 45),Z6825,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3488,Z7646,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R Z7676 u58 58),(R u65 Z23 65)⟩,⟨Z994,(R Z4811 u126 126),Z994,Z994⟩,⟨Z1579,Z5449,Z1579,Z1579⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6861 u58 58),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z188,Z3866,(R Z7825 u58 58),Z188⟩,⟨Z1108,Z4942,Z1108,Z1108⟩,⟨(R Z1753 u38 38),Z5675,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u113 Z2613 113),(R Z6996 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z365,(R Z4248 u126 126),Z365,Z365⟩,⟨Z1203,Z5193,Z1203,Z1203⟩,⟨Z1983,Z5846,Z1983,Z1983⟩,⟨(R u56 Z2841 56),(R Z7264 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R Z4646 u38 38),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1394,(R (R Z5310 u124 124) u126 126),Z1394,Z1394⟩,⟨Z2203,(R Z6721 u70 70),Z2203,Z2203⟩,⟨Z3241,(R (R Z7488 u58 58) u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R Z7728 u58 58),(R u1 Z41 1)⟩,⟨Z1016,(R Z4846 u124 124),Z1016,Z1016⟩,⟨Z1605,Z5480,Z1605,Z1605⟩,⟨(R Z2485 u80 80),(R (R Z6883 u58 58) u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z270 u38 38),Z3976,(R (R Z7852 u58 58) u64 64),(R Z270 u38 38)⟩,⟨Z1139,(R Z4964 u126 126),Z1139,Z1139⟩,⟨(R u107 Z1819 107),Z5755,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2678 u124 124),(R Z7023 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4344,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1229,Z5215,Z1229,Z1229⟩,⟨Z2032,(R Z6086 u70 70),Z2032,Z2032⟩,⟨(R u113 Z2924 113),Z7411,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4724 u124 124) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u26 Z1417 26),Z5334,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2235 107),Z6781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3318,(R Z7538 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R Z7757 u58 58),(R u65 Z116 65)⟩,⟨Z1034,(R Z4876 u38 38),Z1034,Z1034⟩,⟨Z1627,(R Z5508 u126 126),Z1627,Z1627⟩,⟨(R u113 Z2516 113),(R Z6939 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z329,Z4054,Z329,Z329⟩,⟨Z1160,Z5015,Z1160,Z1160⟩,⟨Z1863,(R Z5776 u124 124),Z1863,Z1863⟩,⟨Z2734,Z7075,Z2734,Z2734⟩⟩,⟨⟨Z512,Z4404,Z512,Z512⟩,⟨(R Z1280 u29 29),(R Z5255 u124 124),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2067,Z6454,Z2067,Z2067⟩,⟨(R u107 Z3037 107),Z7444,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u26 Z898 26),Z4768,(R u26 Z898 26),(R u26 Z898 26)⟩,⟨Z1447,(R Z5379 u124 124),Z1447,Z1447⟩,⟨(R u43 Z2252 43),Z6806,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3378,Z7601,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z164,Z3813,(R Z7789 u58 58),Z164⟩,⟨(R u93 Z1077 93),(R (R Z4901 u124 124) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1662,(R Z5574 u124 124),Z1662,Z1662⟩,⟨(R u113 Z2552 113),(R Z6967 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z349,Z4190,Z349,Z349⟩,⟨Z1184,(R (R Z5034 u38 38) u126 126),Z1184,Z1184⟩,⟨Z1885,Z5810,Z1885,Z1885⟩,⟨(R u56 Z2797 56),(R Z7161 u58 58),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z579,(R Z4578 u124 124),Z579,Z579⟩,⟨(R (R u26 Z1330 26) u58 58),Z5284,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨(R Z2100 u120 120),Z6586,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u109 Z3145 109),(R Z7467 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z962,Z4789,Z962,Z962⟩,⟨(R u93 (R Z1513 u77 77) 93),Z5411,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3496,(R Z7651 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,Z7682,(R u65 Z27 65)⟩,⟨Z998,(R Z4818 u38 38),Z998,Z998⟩,⟨Z1589,Z5464,Z1589,Z1589⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6869,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z192,Z3875,(R (R Z7832 u58 58) u64 64),Z192⟩,⟨Z1112,Z4947,Z1112,Z1112⟩,⟨Z1768,(R Z5682 u38 38),Z1768,Z1768⟩,⟨Z2628,(R Z7001 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z369,Z4256,Z369,Z369⟩,⟨(R u56 Z1208 56),Z5199,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1992 u70 70),Z5856,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u56 Z2847 56),(R Z7288 u58 58),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4664 u124 124),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1403,Z5315,Z1403,Z1403⟩,⟨(R u43 Z2222 43),(R Z6727 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3258,Z7507,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7733,(R u65 Z63 65)⟩,⟨Z1021,(R Z4860 u38 38),Z1021,Z1021⟩,⟨(R u93 Z1609 93),(R (R Z5485 u38 38) u124 124),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u49 Z2495 49),(R Z6893 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,⟨(R Z1146 u70 70),(R Z4971 u38 38),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1833,Z5760,Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z455 u77 77),Z4352,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1235,(R Z5220 u126 126),Z1235,Z1235⟩,⟨Z2044,Z6178,Z2044,Z2044⟩,⟨Z2942,Z7419,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z797 16),Z4736,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1423,Z5339,Z1423,Z1423⟩,⟨(R u107 Z2240 107),Z6787,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3325,Z7552,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z7763,(R u65 Z126 65)⟩,⟨Z1038,(R (R Z4881 u38 38) u126 126),Z1038,Z1038⟩,⟨(R u16 Z1633 16),Z5544,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2520 113),(R Z6943 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z333,Z4068,Z333,Z333⟩,⟨Z1165,Z5020,Z1165,Z1165⟩,⟨Z1869,Z5782,Z1869,Z1869⟩,⟨(R Z2759 u38 38),Z7112,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4484 u38 38),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1304 u90 90),(R Z5269 u38 38),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,(R Z6489 u64 64),Z2077,Z2077⟩,⟨(R u107 Z3045 107),Z7450,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z925,Z4774,Z925,Z925⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5387 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R Z6817 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3388,(R Z7626 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z172,Z3828,(R Z7793 u64 64),Z172⟩,⟨Z1096,Z4927,Z1096,Z1096⟩,⟨(R Z1672 u80 80),(R (R Z5584 u124 124) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2556 113),(R Z6972 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z4200,Z353,Z353⟩,⟨Z1189,(R Z5040 u126 126),Z1189,Z1189⟩,⟨Z1889,(R (R Z5821 u38 38) u126 126),Z1889,Z1889⟩,⟨Z2828,(R Z7170 u58 58),Z2828,Z2828⟩⟩,⟨⟨Z594,Z4586,Z594,Z594⟩,⟨Z1362,(R (R Z5289 u38 38) u124 124),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6646 u58 58),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3179 u58 58) u64 64),Z7474,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z980,(R Z4796 u124 124),Z980,Z980⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5421,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u109 Z2322 109),Z6841,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3503,Z7656,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z7667,(R u1 Z9 1)⟩,⟨Z986,Z4803,Z986,Z986⟩,⟨(R u93 Z1547 93),Z5426,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2330 45),(R Z6846 u58 58),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z178,Z3858,(R Z7811 u64 64),Z178⟩,⟨Z1101,Z4932,Z1101,Z1101⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5666,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6978 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4224 u38 38),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1194,Z5046,Z1194,Z1194⟩,⟨(R u109 Z1931 109),(R Z5827 u38 38),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2833,(R Z7236 u58 58),Z2833,Z2833⟩⟩,⟨⟨(R Z613 u80 80),(R Z4626 u38 38),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1385,Z5298,Z1385,Z1385⟩,⟨(R Z2176 u58 58),(R Z6697 u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3211,Z7479,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,(R (R Z7687 u58 58) u64 64),(R u65 Z32 65)⟩,⟨Z1003,Z4825,Z1003,Z1003⟩,⟨(R Z1598 u29 29),(R Z5470 u124 124),(R Z1598 u29 29),(R Z1598 u29 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6875,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3881,(R (R Z7842 u58 58) u64 64),(R u1 Z206 1)⟩,⟨Z1123,Z4956,Z1123,Z1123⟩,⟨Z1779,Z5697,Z1779,Z1779⟩,⟨Z2648,(R Z7006 u70 70),Z2648,Z2648⟩⟩,⟨⟨Z386,Z4314,Z386,Z386⟩,⟨(R u56 Z1216 56),(R Z5206 u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2017,Z5962,Z2017,Z2017⟩,⟨(R u56 Z2859 56),Z7402,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4684 u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1410,Z5321,Z1410,Z1410⟩,⟨(R u107 Z2227 107),Z6740,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7523,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,Z7743,(R u65 Z71 65)⟩,⟨Z1027,(R Z4866 u126 126),Z1027,Z1027⟩,⟨(R u93 Z1614 93),(R Z5496 u124 124),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2509 113),(R (R Z6915 u58 58) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z4016,Z320,Z320⟩,⟨Z1151,Z4997,Z1151,Z1151⟩,⟨Z1847,(R (R Z5766 u38 38) u126 126),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4368,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1248,(R Z5232 u124 124),Z1248,Z1248⟩,⟨Z2054,(R Z6232 u64 64),Z2054,Z2054⟩,⟨(R (R Z2997 u90 90) u126 126),Z7428,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4743 u38 38),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u26 Z1428 26),Z5358,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2245 43),Z6794,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3352,Z7568,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7774 u58 58),Z141⟩,⟨(R Z1063 u29 29),Z4889,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R Z1647 u64 64),(R Z5551 u38 38),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2526 49),(R Z6954 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z341,Z4104,Z341,Z341⟩,⟨Z1177,(R Z5026 u124 124),Z1177,Z1177⟩,⟨Z1876,(R (R Z5793 u38 38) u124 124),Z1876,Z1876⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7135 u58 58),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4556,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1313 26),(R Z5275 u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2086,(R Z6532 u64 64),Z2086,Z2086⟩,⟨(R Z3076 u58 58),Z7455,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R Z934 u90 90),Z4779,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u93 Z1496 93),(R Z5396 u38 38),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6822,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3439,(R Z7641 u58 58),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7673,(R u65 Z20 65)⟩,⟨Z991,Z4807,Z991,Z991⟩,⟨Z1572,Z5444,Z1572,Z1572⟩,⟨(R u109 Z2357 109),Z6851,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z185,Z3862,(R (R Z7817 u58 58) u64 64),Z185⟩,⟨Z1105,Z4937,Z1105,Z1105⟩,⟨Z1731,Z5671,Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R (R Z6990 u58 58) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4236,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1199,(R (R Z5054 u124 124) u126 126),Z1199,Z1199⟩,⟨Z1975,(R (R (R Z5835 u38 38) u124 124) u126 126),Z1975,Z1975⟩,⟨(R Z2837 u120 120),(R Z7255 u58 58),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4639 u38 38) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1390,(R Z5304 u124 124),Z1390,Z1390⟩,⟨Z2200,(R Z6713 u70 70),Z2200,Z2200⟩,⟨(R Z3236 u64 64),(R Z7485 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7704 u64 64),(R u1 Z38 1)⟩,⟨Z1007,Z4842,Z1007,Z1007⟩,⟨(R u93 Z1602 93),Z5475,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2482,(R Z6879 u58 58),Z2482,Z2482⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3885,(R Z7849 u58 58),(R (R Z244 u70 70) u77 77)⟩,⟨Z1132,Z4960,Z1132,Z1132⟩,⟨Z1784,(R Z5707 u126 126),Z1784,Z1784⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7018 u70 70),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4332,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u56 Z1221 56),Z5212,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2026,Z6008,Z2026,Z2026⟩,⟨(R (R u56 Z2866 56) u64 64),Z7406,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4704 u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u26 Z1414 26),Z5326,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2232 107),Z6752,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7530 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7753 u64 64),(R u1 Z91 1)⟩,⟨Z1031,Z4871,Z1031,Z1031⟩,⟨Z1618,Z5502,Z1618,Z1618⟩,⟨(R u113 Z2513 113),(R Z6934 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z325,(R Z4038 u124 124),Z325,Z325⟩,⟨Z1155,Z5012,Z1155,Z1155⟩,⟨Z1856,(R Z5772 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z7068,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z4388,Z500,Z500⟩,⟨(R Z1252 u120 120),(R Z5250 u38 38),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2058,Z6386,Z2058,Z2058⟩,⟨(R u43 Z3009 43),(R Z7433 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4748 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1433,(R Z5374 u38 38),Z1433,Z1433⟩,⟨(R u43 Z2249 43),Z6801,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3372,Z7588,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,Z3765,(R Z7785 u58 58),Z161⟩,⟨(R Z1068 u29 29),(R Z4895 u124 124),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1656,(R Z5561 u38 38),Z1656,Z1656⟩,⟨(R u113 Z2549 113),(R Z6961 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z346,(R Z4116 u126 126),Z346,Z346⟩,⟨Z1181,(R Z5030 u38 38),Z1181,Z1181⟩,⟨Z1880,Z5806,Z1880,Z1880⟩,⟨(R u56 Z2793 56),(R Z7150 u58 58),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z565,Z4566,Z565,Z565⟩,⟨(R u26 Z1321 26),Z5280,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2096 u120 120),(R Z6561 u58 58),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u45 Z3108 45),(R Z7460 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z958,Z4784,Z958,Z958⟩,⟨(R u93 Z1503 93),(R Z5406 u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2309 45),(R Z6827 u58 58),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3489,Z7647,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,Z7678,(R u65 Z24 65)⟩,⟨Z995,Z4812,Z995,Z995⟩,⟨Z1580,(R Z5451 u124 124),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6862 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z189,Z3868,Z7827,Z189⟩,⟨Z1109,Z4943,Z1109,Z1109⟩,⟨(R Z1754 u38 38),Z5679,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2614 113),(R Z6997 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z366,Z4250,Z366,Z366⟩,⟨(R u56 Z1205 56),Z5194,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1986,(R Z5852 u126 126),Z1986,Z1986⟩,⟨(R u56 Z2843 56),(R Z7281 u58 58),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4648 u38 38),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1395,(R Z5311 u124 124),Z1395,Z1395⟩,⟨Z2204,(R Z6723 u70 70),Z2204,Z2204⟩,⟨Z3242,(R Z7500 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R Z7729 u64 64),(R u1 Z42 1)⟩,⟨Z1017,(R Z4847 u126 126),Z1017,Z1017⟩,⟨Z1606,(R Z5481 u38 38),Z1606,Z1606⟩,⟨(R Z2486 u80 80),(R Z6886 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3982,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R Z1142 u70 70),Z4965,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u107 Z1827 107),Z5756,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7025 u58 58) u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4346,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1230,Z5216,Z1230,Z1230⟩,⟨Z2038,(R (R Z6094 u58 58) u70 70),Z2038,Z2038⟩,⟨(R u113 Z2928 113),Z7413,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4730 u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1420,Z5335,Z1420,Z1420⟩,⟨(R u107 Z2236 107),Z6783,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3320,(R Z7544 u58 58),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,Z7759,(R u65 Z117 65)⟩,⟨Z1035,(R Z4877 u38 38),Z1035,Z1035⟩,⟨(R u16 Z1628 16),Z5522,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2517 113),(R Z6940 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z330,Z4056,Z330,Z330⟩,⟨Z1161,Z5016,Z1161,Z1161⟩,⟨Z1864,(R Z5777 u126 126),Z1864,Z1864⟩,⟨(R u56 Z2736 56),Z7076,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4414 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1292 93),(R Z5256 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2068 56),(R Z6485 u58 58),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u107 Z3041 107),Z7447,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z906,Z4769,Z906,Z906⟩,⟨Z1456,(R Z5380 u126 126),Z1456,Z1456⟩,⟨(R u107 Z2269 107),Z6808,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3380,(R Z7604 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z165,Z3825,(R Z7790 u64 64),Z165⟩,⟨(R u93 Z1082 93),(R Z4902 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1664,(R Z5578 u124 124),Z1664,Z1664⟩,⟨(R u113 Z2553 113),(R (R Z6969 u58 58) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z350,Z4194,Z350,Z350⟩,⟨Z1185,(R Z5035 u38 38),Z1185,Z1185⟩,⟨Z1886,(R Z5817 u38 38),Z1886,Z1886⟩,⟨Z2807,(R Z7165 u58 58),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z582 16),(R Z4580 u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R u26 Z1333 26) u58 58),(R Z5285 u38 38),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R Z2101 u120 120),(R Z6598 u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7468,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z967,Z4790,Z967,Z967⟩,⟨(R u93 (R Z1515 u77 77) 93),(R (R Z5415 u124 124) u126 126),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u109 Z2316 109),Z6835,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3498,Z7652,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3569,(R Z7683 u58 58),(R u65 Z28 65)⟩,⟨Z999,Z4820,Z999,Z999⟩,⟨Z1590,(R Z5465 u38 38),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6870,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z193,Z3876,Z7834,Z193⟩,⟨Z1113,(R Z4949 u124 124),Z1113,Z1113⟩,⟨Z1769,(R (R Z5684 u38 38) u124 124),Z1769,Z1769⟩,⟨(R u56 Z2633 56),(R Z7002 u70 70),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u16 Z370 16),Z4280,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1210 56),(R Z5200 u38 38),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1993 u70 70),(R (R Z5860 u124 124) u126 126),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u56 Z2850 56),(R Z7289 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z724,(R Z4668 u126 126),Z724,Z724⟩,⟨Z1404,Z5317,Z1404,Z1404⟩,⟨(R u43 Z2223 43),(R (R Z6730 u64 64) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3260,(R Z7510 u58 58),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,Z7736,(R u65 Z64 65)⟩,⟨Z1022,Z4861,Z1022,Z1022⟩,⟨(R u93 Z1610 93),(R (R Z5486 u38 38) u126 126),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2505 49),(R Z6895 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z308,Z4001,Z308,Z308⟩,⟨(R Z1147 u70 70),Z4974,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1837,(R Z5761 u38 38),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z7031 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,(R Z4360 u124 124),Z459,Z459⟩,⟨Z1238,Z5221,Z1238,Z1238⟩,⟨Z2046,Z6194,Z2046,Z2046⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7422 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4737,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u26 Z1424 26),Z5353,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2241 107),Z6788,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3335,(R Z7560 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R Z7764 u58 58),(R u65 Z127 65)⟩,⟨Z1039,(R Z4882 u38 38),Z1039,Z1039⟩,⟨Z1636,Z5546,Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,⟨Z1166,(R Z5021 u38 38),Z1166,Z1166⟩,⟨Z1870,(R (R Z5786 u124 124) u126 126),Z1870,Z1870⟩,⟨Z2770,Z7114,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z545 107),Z4488,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1308 26),Z5270,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2079,(R Z6490 u64 64),Z2079,Z2079⟩,⟨(R Z3047 u124 124),(R Z7451 u58 58),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4775,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1464 u124 124),(R Z5391 u38 38),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2275 107),Z6818,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3432,(R Z7629 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z173,Z3829,(R Z7795 u64 64),Z173⟩,⟨Z1097,Z4928,Z1097,Z1097⟩,⟨(R Z1674 u80 80),(R Z5586 u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2557 113),(R Z6973 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z4206,Z354,Z354⟩,⟨Z1190,Z5041,Z1190,Z1190⟩,⟨Z1890,(R Z5822 u38 38),Z1890,Z1890⟩,⟨Z2829,(R (R Z7172 u58 58) u64 64),Z2829,Z2829⟩⟩,⟨⟨Z605,Z4588,Z605,Z605⟩,⟨Z1365,(R (R Z5290 u38 38) u126 126),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6677,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3180 u58 58) u64 64),Z7475,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z982,(R Z4797 u126 126),Z982,Z982⟩,⟨Z1519,Z5422,Z1519,Z1519⟩,⟨(R u109 Z2323 109),Z6842,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3505,(R Z7658 u58 58),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29548 ok29548)
