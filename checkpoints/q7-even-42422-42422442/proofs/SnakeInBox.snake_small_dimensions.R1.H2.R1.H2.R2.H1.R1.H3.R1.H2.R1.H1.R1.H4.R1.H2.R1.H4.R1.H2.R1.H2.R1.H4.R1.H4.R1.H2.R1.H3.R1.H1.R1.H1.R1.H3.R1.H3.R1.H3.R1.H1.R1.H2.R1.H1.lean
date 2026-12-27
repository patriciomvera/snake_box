import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s12548 : Store4 := (node (node (node (node (node (lf 155655) (lf 12953567416) (lf 7584211023) (lf 138549069316126)) (node (lf 10134659219) (lf 16175079631) (lf 13872496543862660726840) (lf 1071979318270083114)) (node (lf 105563922088088) (lf 104576584825608356753915930) (lf 3211569) (lf 11006246948)) (node (lf 7583834161) (lf 1892455) (lf 92369177608216) (lf 7583834161))) (node (node (lf 13221568645) (lf 1026937276964839556) (lf 62129722695729) (lf 139652204838996)) (node (lf 2080563219) (lf 102762974726248130400632900) (lf 2089211) (lf 15973736558)) (node (lf 126455112851590) (lf 761941) (lf 3375437) (lf 104465953177656)) (node (lf 134152768077988) (lf 132506789404873) (lf 1376296) (lf 134152768077988))) (node (node (lf 22541666164741) (lf 5302231115) (lf 13724936103172250681444) (lf 14966390792)) (node (lf 7969822190145161576596) (lf 1777875) (lf 2089087) (lf 87970460073998)) (node (lf 57728185999397) (lf 1827023) (lf 3440993) (lf 57728185999397)) (node (lf 16845889715) (lf 7449976939) (lf 136353133035596) (lf 16845889715))) (node (node (lf 11476770955) (lf 130305886871693) (lf 8121147507) (lf 122606687879206)) (node (lf 1279072875734843404) (lf 8120901657) (lf 3375385) (lf 104464342564912)) (node (lf 15839035532) (lf 7315726437) (lf 3424633) (lf 15839035532)) (node (lf 12953575583) (lf 139104396091627) (lf 8264898033328603856920) (lf 12953575583)))) (node (node (node (lf 1138823) (lf 46734412161093) (lf 140203907735787) (lf 105564391079976)) (node (lf 5704425491) (lf 1080987069697327304) (lf 1121531563521802424) (lf 1826864)) (node (lf 1008911880453079192) (lf 1810587) (lf 3277117) (lf 1044926379994775590)) (node (lf 1466515) (lf 15638257831) (lf 113259898847256) (lf 1466515))) (node (node (lf 13221798021) (lf 13490512007) (lf 1657386792662138928) (lf 138554572243056)) (node (lf 10671546515) (lf 9003002018649834406084) (lf 68727329366077) (lf 738665108900970504)) (node (lf 31338833174565) (lf 15101305045) (lf 3440975) (lf 15838576700)) (node (lf 35737953443865) (lf 132506789388489) (lf 1572928) (lf 35737953443865))) (node (node (lf 110512261111943) (lf 13758980235) (lf 16980549875) (lf 122606285078542)) (node (lf 1269787) (lf 2023635) (lf 14093884494345342271550) (lf 10738630676)) (node (lf 57727649128457) (lf 1585320401457348696) (lf 3539297) (lf 57727649128457)) (node (lf 137451705614506) (lf 16846266603) (lf 138552693194836) (lf 137451705614506))) (node (node (lf 1155085) (lf 130306960629957) (lf 8523800679) (lf 130856850292846)) (node (lf 10551960982613777399830) (lf 14564368537) (lf 3391773) (lf 855785095008075832)) (node (lf 4228259879) (lf 7315693605) (lf 3219847) (lf 4228259879)) (node (lf 139650863194270) (lf 139104396091621) (lf 136349643374616) (lf 139650863194270)))) (node (node (node (lf 2483101701) (lf 125908377215173) (lf 140203773452495) (lf 9371873823335123632168)) (node (lf 14295408787) (lf 131956429390024) (lf 2056315) (lf 1071979319612260414)) (node (lf 1315106069458231300) (lf 2056395) (lf 3440961) (lf 11140562982)) (node (lf 16443187379) (lf 15503777959) (lf 138548666662936) (lf 16443187379))) (node (node (lf 10134560903) (lf 12101532535098123534404) (lf 111830139851395719213236274) (lf 9372081019704308629600)) (node (lf 10330428896601853558792) (lf 9003002017000365523092) (lf 14020088513050138345532) (lf 8560036922513145774088)) (node (lf 26940786663433) (lf 16980353237) (lf 3424597) (lf 26940786663433)) (node (lf 12953526441) (lf 136905372803273) (lf 1736788) (lf 12953526441))) (node (node (lf 756688309476966532) (lf 59928551710733) (lf 136905641205973) (lf 122605076348942)) (node (lf 1302683) (lf 9076798002143725928598) (lf 1148553160883421374) (lf 855774099891798052)) (node (lf 1044936279962468516) (lf 1013431976714764448) (lf 3178861) (lf 1044936279962468516)) (node (lf 1126004372394033306) (lf 16040943819) (lf 138554572243056) (lf 1126004372394033306))) (node (node (lf 2080497671) (lf 12322920488879339913230) (lf 17114783987) (lf 1044957720103157796)) (node (lf 8191075032088930599054) (lf 16711885001) (lf 3473695) (lf 13154648132)) (node (lf 7449600049) (lf 15906709733) (lf 3441021) (lf 7449600049)) (node (lf 35738356228145) (lf 16175177933) (lf 9298167903037351002136) (lf 35738356228145)))) (node (node (node (lf 2483200005) (lf 125908377182341) (lf 1144045712696983758) (lf 116561923440716)) (node (lf 954846693886673028) (lf 1990867) (lf 17114833147) (lf 15571083368)) (node (lf 1876133) (lf 8389402717) (lf 3547567) (lf 12348489776)) (node (lf 16443187365) (lf 66528037642281) (lf 131951999451166) (lf 16443187365))) (node (node (lf 13355835527) (lf 128106595131529) (lf 68727329415253) (lf 1004393985495842824)) (node (lf 10330573028832560971784) (lf 778263) (lf 139105000128732) (lf 101164197019656)) (node (lf 31339370061861) (lf 778319) (lf 3391835) (lf 31339370061861)) (node (lf 16711622825) (lf 9150666052579048063144) (lf 2064508) (lf 16711622825))) (node (node (lf 900812294652502148) (lf 13758980293) (lf 16980549845) (lf 14966439950)) (node (lf 4093812749) (lf 5973385241) (lf 3293449) (lf 1071947981517602854)) (node (lf 15906201765) (lf 1925351) (lf 3391859) (lf 15906201765)) (node (lf 4362592287) (lf 68727060930667) (lf 92369177608216) (lf 4362592287))) (node (node (lf 113259295359110) (lf 131405532684431) (lf 66528306077753) (lf 122606686961702)) (node (lf 106113677910169) (lf 761883) (lf 3195173) (lf 8560036937906308562980)) (node (lf 7449403407) (lf 15906676933) (lf 3408255) (lf 7449403407)) (node (lf 1441187619047669808) (lf 9298240007368016167116) (lf 112160789856286) (lf 1441187619047669808))))) (node (node (node (node (lf 1161938600137375748) (lf 12953567392) (lf 8523735147) (lf 139648580960286)) (node (lf 12013707411) (lf 15101173961) (lf 13872496542763149099064) (lf 14965768240)) (node (lf 123156108132504) (lf 1810643) (lf 3260721) (lf 8560118002699601379364)) (node (lf 62126769446953) (lf 7449944167) (lf 1245208) (lf 62126769446953))) (node (node (lf 10000375941) (lf 5302198343) (lf 1657386792662171752) (lf 136354475212896)) (node (lf 2080563207) (lf 102762089264516544363790356) (lf 2056435) (lf 16376389748)) (node (lf 15436406918) (lf 8389369933) (lf 3391821) (lf 12751192124)) (node (lf 134152365310100) (lf 136904835915977) (lf 123156577386536) (lf 134152365310100))) (node (node (lf 40134926082057) (lf 12175328513094859710474) (lf 13724918087124272316500) (lf 1004380791624548364)) (node (lf 7969822186296669536392) (lf 1777863) (lf 14093884496544902529118) (lf 87970460172302)) (node (lf 57727112224777) (lf 2089183) (lf 3473761) (lf 57727112224777)) (node (lf 12819194011) (lf 7315742795) (lf 138552156323916) (lf 12819194011))) (node (node (lf 11476787339) (lf 15906480325) (lf 8523817079) (lf 14966587440)) (node (lf 1279072875734794252) (lf 15101272277) (lf 3408153) (lf 130852622024752)) (node (lf 3288686631) (lf 7047258181) (lf 3449251) (lf 3288686631)) (node (lf 17114341567) (lf 16175177963) (lf 113259898847256) (lf 17114341567)))) (node (node (node (lf 1204359) (lf 55531042086981) (lf 140203907735783) (lf 123156577386536)) (node (lf 5704458261) (lf 123159128408264) (lf 9187586568371679461560) (lf 14161477688)) (node (lf 123158188531864) (lf 2056415) (lf 3350935) (lf 11140464678)) (node (lf 1990835) (lf 16040911047) (lf 123155503644696) (lf 1990835))) (node (node (lf 1006706695) (lf 1035941177416278150) (lf 132507192107241) (lf 138555109113976)) (node (lf 10671546503) (lf 8117540287063797563540) (lf 14020088513050675347548) (lf 8560027915313891016712)) (node (lf 22542605918217) (lf 15101305037) (lf 3457359) (lf 15972810812)) (node (lf 66524816023593) (lf 132506789388457) (lf 1638472) (lf 66524816023593))) (node (node (lf 92919001325701) (lf 1053955576194228362) (lf 16443662549) (lf 1004392886386851854)) (node (lf 253979) (lf 1728663) (lf 1148555360443678942) (lf 9932505108)) (node (lf 57728185999369) (lf 193520556818524) (lf 3162467) (lf 57728185999369)) (node (lf 137451705614490) (lf 15906726091) (lf 131956428636256) (lf 137451705614490))) (node (node (lf 1207006482449645572) (lf 130306960629901) (lf 16712130803) (lf 1826976)) (node (lf 10551960982613777399822) (lf 15101272265) (lf 3440925) (lf 104464342564924)) (node (lf 3288653839) (lf 7852564549) (lf 3375485) (lf 3288653839)) (node (lf 1581121) (lf 16175177957) (lf 138548666662936) (lf 1581121)))) (node (node (node (lf 4630585349) (lf 117111478853765) (lf 1080995317913796814) (lf 8855446054063609479208)) (node (lf 10268876933) (lf 696403) (lf 8523849851) (lf 1062972120760156228)) (node (lf 1384613) (lf 2056347) (lf 3473729) (lf 101166478721066)) (node (lf 12013838485) (lf 9076870068535266164902) (lf 139648178307096) (lf 12013838485))) (node (node (lf 11208302727) (lf 15638012103) (lf 16443662515) (lf 1004379691844468744)) (node (lf 10330573011789929414664) (lf 974937) (lf 14020088509751603462204) (lf 91268592222216)) (node (lf 57727649128487) (lf 16980353229) (lf 3473749) (lf 57727649128487)) (node (lf 12953526425) (lf 136905372803241) (lf 1835104) (lf 12953526425))) (node (node (lf 900803497552822404) (lf 59928551661581) (lf 16712114405) (lf 1004400582968360974)) (node (lf 1269907) (lf 6510288981) (lf 9408965512754617893054) (lf 11007164452)) (node (lf 1044936279962452104) (lf 1594336947366314084) (lf 3285391) (lf 1044936279962452104)) (node (lf 8389140541) (lf 16040943787) (lf 139654083887216) (lf 8389140541))) (node (node (lf 43432789794823) (lf 16040714439) (lf 17114783975) (lf 1071979317867429924)) (node (lf 8191210140627843104918) (lf 14564270233) (lf 3490079) (lf 16375873652)) (node (lf 7449485327) (lf 16443580645) (lf 3506557) (lf 7449485327)) (node (lf 35738222010417) (lf 139104127590605) (lf 9372080980121890029592) (lf 35738222010417)))) (node (node (node (lf 4630814725) (lf 1026937276964864197) (lf 1974385) (lf 139651667968076)) (node (lf 1237015) (lf 1728659) (lf 2072827) (lf 1071986468652433516)) (node (lf 1324114368224616454) (lf 794717) (lf 3293509) (lf 13153894448)) (node (lf 16443187349) (lf 66527500509225) (lf 136350046027806) (lf 16443187349))) (node (node (lf 11208417415) (lf 15638143177) (lf 68727597867093) (lf 122604673695752)) (node (lf 84122774184073) (lf 974919) (lf 139105000063196) (lf 107761266884616)) (node (lf 26940786647049) (lf 1040479) (lf 3318163) (lf 26940786647049)) (node (lf 16711622809) (lf 8855486620552901755048) (lf 2080894) (lf 16711622809))) (node (node (lf 1006739467) (lf 15906480331) (lf 16443547861) (lf 122605479002132)) (node (lf 1279055281267048460) (lf 8120967257) (lf 3326217) (lf 11141382182)) (node (lf 15906201741) (lf 1990887) (lf 3178869) (lf 15906201741)) (node (lf 8523358271) (lf 68727060930661) (lf 7379454317788934766616) (lf 8523358271))) (node (node (lf 113260302033034) (lf 8781650092016033906830) (lf 13872496543863466164312) (lf 1004407181648838694)) (node (lf 123705863954585) (lf 1007691) (lf 3227941) (lf 91270471270436)) (node (lf 7449600015) (lf 16443547845) (lf 3441023) (lf 7449600015)) (node (lf 1441187618913452080) (lf 1957999) (lf 116558836432926) (lf 1441187618913452080))))) (node (node (node (node (lf 1106053) (lf 12953518240) (lf 8523735143) (lf 9298113863140357341214)) (node (lf 7748434236364146507923) (lf 16175079629) (lf 1121531563521933528) (lf 122608297689136)) (node (lf 1008911880453079192) (lf 1810635) (lf 3162419) (lf 101166076067876)) (node (lf 1369155863667154984) (lf 16040927463) (lf 109961363914776) (lf 1369155863667154984))) (node (node (lf 13221601413) (lf 13893181639) (lf 13577312605488510992432) (lf 138553498501216)) (node (lf 10268893331) (lf 102762974726248130400632852) (lf 2056427) (lf 10738532360)) (node (lf 1384489) (lf 761933) (lf 3457357) (lf 13153894460)) (node (lf 134152767963284) (lf 136904835915945) (lf 138549740404776) (lf 134152767963284))) (node (node (lf 9740205152082650513412) (lf 13893214411) (lf 139104933028083) (lf 1004393985764278284)) (node (lf 7969822190145161576584) (lf 2023641) (lf 14093884496544902398014) (lf 1071944681774759950)) (node (lf 31339370061833) (lf 1826975) (lf 3490145) (lf 31339370061833)) (node (lf 16845889707) (lf 7449960523) (lf 136353267253326) (lf 16845889707))) (node (node (lf 13624270987) (lf 13758931085) (lf 8121147495) (lf 14966587452)) (node (lf 1302559) (lf 14564368585) (lf 3424537) (lf 1310768)) (node (lf 3288686607) (lf 7047258149) (lf 3506553) (lf 3288686607)) (node (lf 140200686117023) (lf 139104127639757) (lf 116558433779736) (lf 140200686117023)))) (node (node (node (lf 1204363) (lf 11953940561512800755716) (lf 140203907735759) (lf 136350717116456)) (node (lf 5704425477) (lf 131956429406412) (lf 1121531562716496056) (lf 14966784056)) (node (lf 160531382312964) (lf 1826971) (lf 3375425) (lf 8560118003799113007142)) (node (lf 12416606373) (lf 16040911015) (lf 131951596797976) (lf 12416606373))) (node (node (lf 2617319431) (lf 1646665) (lf 16175177961) (lf 139654620758136)) (node (lf 711652314142883974) (lf 9003002018649834406036) (lf 14020088513050675347516) (lf 90169080578056)) (node (lf 57727112241189) (lf 16980386013) (lf 3539279) (lf 57727112241189)) (node (lf 66524816023577) (lf 136904835899561) (lf 1671244) (lf 66524816023577))) (node (node (lf 110512261111941) (lf 1679437) (lf 139104933028053) (lf 1004393985898496014)) (node (lf 10671579283) (lf 2023623) (lf 1148555360443547838) (lf 104463537258516)) (node (lf 128104447402121) (lf 193520556818520) (lf 3309923) (lf 128104447402121)) (node (lf 137451705548954) (lf 15906726059) (lf 138553498501216) (lf 137451705548954))) (node (node (lf 112159649513604) (lf 12322920488879339946054) (lf 17114800375) (lf 1004393987374891044)) (node (lf 10551960982613777367054) (lf 16711950553) (lf 3359007) (lf 1310780)) (node (lf 7449485351) (lf 7852564517) (lf 3391869) (lf 7449485351)) (node (lf 35738356260921) (lf 139104396091597) (lf 139648178307096) (lf 35738356260921)))) (node (node (node (lf 2483134469) (lf 125908377247941) (lf 1144046262788374734) (lf 9150593959243499175976)) (node (lf 14295441557) (lf 942163) (lf 8523833459) (lf 1062977070374420584)) (node (lf 15369314469) (lf 9224371956932425629850) (lf 3506497) (lf 11408998442)) (node (lf 16443138197) (lf 1908841) (lf 92369580261406) (lf 16443138197))) (node (node (lf 13355786375) (lf 13490512009) (lf 9224480056519836713138) (lf 1004380791356112904)) (node (lf 10330573028832560988180) (lf 729111) (lf 1139548161054703836) (lf 1044909887320358920)) (node (lf 57728185999399) (lf 1135030266232471756) (lf 3490133) (lf 57728185999399)) (node (lf 16711688377) (lf 136904835670185) (lf 1966192) (lf 16711688377))) (node (node (lf 900812293645844612) (lf 12249124504285601153092) (lf 16712114389) (lf 1004407180038225934)) (node (lf 1269899) (lf 5973385289) (lf 3227907) (lf 91270202916902)) (node (lf 1400971) (lf 1892581) (lf 3457393) (lf 1400971)) (node (lf 173731159212093) (lf 15772246187) (lf 139654889193596) (lf 173731159212093))) (node (node (lf 5301854223) (lf 16040714383) (lf 1144050661371822310) (lf 14966620196)) (node (lf 8191210140627843104910) (lf 16711884953) (lf 3522847) (lf 747687701318516772)) (node (lf 7449436199) (lf 15638241477) (lf 3359103) (lf 7449436199)) (node (lf 1441187619047702584) (lf 16980484325) (lf 92369580261406) (lf 1441187619047702584)))) (node (node (node (lf 9463472261) (lf 1026932878649892996) (lf 62129856946281) (lf 123159530176596)) (node (lf 2080579607) (lf 1744981) (lf 17114816755) (lf 1099008066416705644)) (node (lf 11275657350) (lf 6241820749) (lf 3424585) (lf 16375513136)) (node (lf 16443023509) (lf 108807456308923179341512744) (lf 138549069316126) (lf 16443023509))) (node (node (lf 7305658333200028598407) (lf 15638012041) (lf 66528306045013) (lf 1062972116733624328)) (node (lf 88520954912905) (lf 581655) (lf 1139548161054703836) (lf 104463000387596)) (node (lf 57727649128485) (lf 778271) (lf 3375457) (lf 57727649128485)) (node (lf 12819259563) (lf 9150666052579047833768) (lf 112163608428616) (lf 12819259563))) (node (node (lf 5033271307) (lf 13758980237) (lf 9298276040563618513108) (lf 1062972117538930708)) (node (lf 1279072873453092876) (lf 6510288921) (lf 3244301) (lf 101165807632432)) (node (lf 11409850508) (lf 1990891) (lf 3252619) (lf 11409850508)) (node (lf 69823350956063) (lf 68727060930637) (lf 7527028270378879615000) (lf 69823350956063))) (node (node (lf 113260302033030) (lf 15101190349) (lf 13872496543863466033208) (lf 1044957720237375526)) (node (lf 123708011454623) (lf 614427) (lf 3309861) (lf 828752495148138532)) (node (lf 4362477609) (lf 15369543845) (lf 3473791) (lf 4362477609)) (node (lf 106115691389089) (lf 69826572574799) (lf 123155906297886) (lf 106115691389089))))) (node (node (node (node (lf 1138821) (lf 1613893) (lf 8523735119) (lf 9372080983420424912926)) (node (lf 1220629) (lf 16175079625) (lf 1121531563521933496) (lf 127558314950704)) (node (lf 123158188531870) (lf 2056413) (lf 3244349) (lf 828753594659766310)) (node (lf 20535730194) (lf 16577798375) (lf 112160387203096) (lf 20535730194))) (node (node (lf 13221666949) (lf 15503794375) (lf 1657386792662171696) (lf 139653010145376)) (node (lf 10671562903) (lf 134704470204565) (lf 2072701) (lf 6125057697579801018376)) (node (lf 26940786663461) (lf 1024093) (lf 3359055) (lf 15570108476)) (node (lf 1515577) (lf 136905372803301) (lf 139649252048936) (lf 1515577))) (node (node (lf 92919001325703) (lf 15772262603) (lf 16712114419) (lf 1071979316256817164)) (node (lf 7969822190145161560200) (lf 1777815) (lf 14093884496544365527102) (lf 9529950222)) (node (lf 57728186064937) (lf 1843297) (lf 3514795) (lf 57728186064937)) (node (lf 104465551409306) (lf 16040960235) (lf 138552290541646) (lf 104465551409306))) (node (node (lf 13624500363) (lf 15906480269) (lf 8523800691) (lf 122608298491966)) (node (lf 10551960965571011592206) (lf 16711885013) (lf 3375389) (lf 101165807665208)) (node (lf 7449485355) (lf 7852630117) (lf 3187075) (lf 7449485355)) (node (lf 17114325151) (lf 16980484331) (lf 123155503644696) (lf 17114325151)))) (node (node (node (lf 80273610948740) (lf 117111747322053) (lf 140203773485263) (lf 139649252048936)) (node (lf 10268876947) (lf 131956429406408) (lf 1121530463204868280) (lf 1826876)) (node (lf 160535408869413) (lf 1728667) (lf 3408193) (lf 101166210285606)) (node (lf 12416606357) (lf 16577781927) (lf 136349643374616) (lf 12416606357))) (node (node (lf 9597689991) (lf 57729259970569) (lf 132507124990184) (lf 139654889193596)) (node (lf 1253401) (lf 9002984002601856041108) (lf 14020088513050675216444) (lf 747672308155727880)) (node (lf 31339370061863) (lf 14832804045) (lf 3391829) (lf 31339370061863)) (node (lf 66524279021593) (lf 128108474212521) (lf 1687630) (lf 66524279021593))) (node (node (lf 110512261243017) (lf 59928551710789) (lf 16980582645) (lf 1004396184921784334)) (node (lf 10671579275) (lf 2023575) (lf 1148555359906676926) (lf 90170691289124)) (node (lf 828755251310133384) (lf 15101272225) (lf 3342697) (lf 828755251310133384)) (node (lf 137450900242586) (lf 16846282987) (lf 136355548954736) (lf 137450900242586))) (node (node (lf 2080497675) (lf 12322920488879339945998) (lf 16712130791) (lf 122606552743972)) (node (lf 86441664369572064459407374) (lf 15101272217) (lf 3408159) (lf 1098982773421408318)) (node (lf 4228259855) (lf 6778560549) (lf 3416479) (lf 4228259855)) (node (lf 35738356260913) (lf 16980517101) (lf 8265042148516679974936) (lf 35738356260913)))) (node (node (node (lf 4630618117) (lf 117111747289221) (lf 1144046262788341966) (lf 9371954888128416448552)) (node (lf 14295408773) (lf 1745107) (lf 8523833451) (lf 1071984269629177960)) (node (lf 1351813) (lf 6510321749) (lf 3522881) (lf 1044936275599491120)) (node (lf 12416491669) (lf 66528037642313) (lf 1294366) (lf 12416491669))) (node (node (lf 11208351879) (lf 15638012101) (lf 2007157) (lf 1004392885984198664)) (node (lf 10330573028832560988168) (lf 974931) (lf 139105000128748) (lf 9127198728)) (node (lf 57727112241161) (lf 794719) (lf 3359067) (lf 57727112241161)) (node (lf 12416524441) (lf 9150666052579048063176) (lf 2031736) (lf 12416524441))) (node (node (lf 900812294652502150) (lf 12249052438445024641036) (lf 16980549861) (lf 1071979316391034894)) (node (lf 4093861909) (lf 8120901717) (lf 3293443) (lf 91270203015206)) (node (lf 1925291) (lf 1990885) (lf 3482023) (lf 1925291)) (node (lf 1564735) (lf 1941613) (lf 86871619387416) (lf 1564735))) (node (node (lf 113810124955783) (lf 131405532717199) (lf 2039929) (lf 1004396186532397094)) (node (lf 8191210140077751713934) (lf 1007709) (lf 3178789) (lf 6789149506826970382372)) (node (lf 7449600039) (lf 16443613413) (lf 3383707) (lf 7449600039)) (node (lf 1441187619047702576) (lf 16980484301) (lf 8264898036627138740254) (lf 1441187619047702576)))) (node (node (node (lf 10000343173) (lf 1026937276696404100) (lf 62129856913457) (lf 138552693194836)) (node (lf 1677910023) (lf 64327135043605) (lf 17114816747) (lf 15839518828)) (node (lf 15436415143) (lf 8389369941) (lf 3162443) (lf 12348522552)) (node (lf 101167016476820) (lf 136905372803303) (lf 139648580960286) (lf 101167016476820))) (node (node (lf 1122313) (lf 1663051) (lf 68727329300565) (lf 1071979315988381704)) (node (lf 6789122479188201341064) (lf 974871) (lf 139104597410012) (lf 747685508603494414)) (node (lf 31338833158153) (lf 1843423) (lf 3408225) (lf 31338833158153)) (node (lf 12819259547) (lf 9150666052578913616040) (lf 138551887888456) (lf 12819259547))) (node (node (lf 10403029131) (lf 130305886871749) (lf 2023543) (lf 14966489108)) (node (lf 1279072875734843412) (lf 8120901705) (lf 3293453) (lf 10737909808)) (node (lf 15839084708) (lf 133056612319460) (lf 3408249) (lf 15839084708)) (node (lf 8523341855) (lf 13429734148749317144652) (lf 7822176175558769311768) (lf 8523341855))) (node (node (lf 927828394254614662) (lf 15101190345) (lf 113643491687329514818043960) (lf 14966636582)) (node (lf 123708011454617) (lf 1007643) (lf 3162407) (lf 1044925280483147812)) (node (lf 7583703081) (lf 9003074085041038983332) (lf 3506559) (lf 7583703081)) (node (lf 106115624272032) (lf 8523751535) (lf 136350046027806) (lf 106115624272032))))))
set_option maxRecDepth 524288 in
private def p12548 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1352291c56f0a450c062bb83008a17142c2a744d98a7613621a9c56706a5090e2b382428863156421843538a960d4a28fc54d06a50c0629b830089ab14e418042438a3e090a001c4d5000503a619e80e8841f0b94197820e89930cec264443586861d6a20bc343082d0a6e14c8434810b0a6c0424351867e0d42158c29705610aae14b82aa855f0a5c157427b868209ea269c34309a5132e1a184ca899f0d0c26740f1868a03c2079c34501e503d61a280f4899b0d0c26644d1868613423a8c4990ea11ba623886e8819b0d1406640f7868a03da1d8c3b109090f861f087868f77122424684470ebd151619b854488ff0b8421d839b0f7611fa1cdc2e1064e1f1205bc2e1035e010c1cd80b68fef029c3d54349866e0d223fac1df03911fce19e809d01d11fc61fd8428846b08d402b47ef810e0aa23f6c50d03ed14762b1851c8f431e8405840b78fd602da2b2c33f0eb512062b284808f1b1e3415a82b303910ab617482ac85470a4c1514755867a1d523f5c2bf09011de6173877889d70c8427547e988da122226bc0030a76135a3f3c31b01961e9619e87a4855b1164156437186e20d7a05ac09d01691f9604380de8a8f0a4c04382a48a6b151c29a45278aee149a05cc32d0936113c25c40b181720ad405847e3865a1efe19f80fb0f7d1f8617f82f701bd1de614b8778841f0a5c1074391852e0e423efc5490a2e07ea3acc4290aab155c2aa42c7858e1d623eec46f073e12123ecc3370fb11f6e0dd844f096e1f6c2444779889a1de23d7c2d90f5d0ab614b833105591f6e1f483e10f1d1f5e0d587d68fb314643d647d782fa07e23eac08b01bd1d5e19e87568fa70a5c15647d188c6124c2b6c1db0eed157e23e855f0ad91f3e3b8850e83930cec0e447cd8f7611f23bbc33b0eed1f16149808b0f891f2e19884bc848b091418a47c983b61e0619b831909261e02297c31f0a5d157e2b7855e8a5f124c231829305ae10ec29741c9839203a23d9c3430f651f1e183830903951f1621d82a48eab03a43aa81f88f870cfc3df47c184ea01ea3dfc2ef06a11ef62ba81f68a5f0a9429785350ade151c2af85790ae611ec261841d09551eee39c855e8edb118c3b647b98abe11f23c3c47108e60d7a28cc78703f1145e28c85168f6f15f4295c5570a551ed6045843b0ed51ece24c84cc8f63116419884b88f5f022c05a47ad85b60c6c1a44781898a1e041a447ab868a079c07942ad812a0ab23d4c2df072e12023bac33b03be1dd23d3c29906291d96163879a8223037c08887648f370d140f080f28ef30cc4156454586361de2276c50d0a2a15dc2a384ed0a8a1e6c074448f852e123a3d2c779013a152407484f58a3213d23d1c31b05ba1de405a87a18a8213962b184e48f1f11bc235835e8eaf1d5c0744785893612e23a9c50d0a2a15dc2a384ed0a8a03a417c83488aeb1d4c2ba449f8f1e13b224ec49f093a0d7a374c299093a10d2279c4f30f0a07da370c297065e0ab2154c2970559083e10782a883e71ba40f986e08f3f0a5c15444e38a8e1512189c4e909c508a618980b480b302ac11482d080af015c00280588f3b0cb425c475f874e1d7a3cdc2b50691114e223845306bd1e660c081f88f2f022c275c29309d51e560e986ec8f271024205835e8f230bd4060478d86761e323c7c5770a791d9619d87648f1b0d2429e85770ecb13b42ba87648ee70cec3b94767864e1d9a3b5c2d905261daa3c5c72f0f1307d43c3c5450f0b151c28a4783810e067a3c0c53d0eff15dc2ba43ed89360ccc1f684ba8efb074c3a7477b8a7a1cba3b3c1dd0ecd1de616e83488eef13142ba85770a1a07d23bac3ff098d1dce18c874f0eda15b4159856f0a7e0d223b8c56f0ad914c62b185308edf0a4c16982a50e761cba3b6c33b09261d3c262856d0ade15e23b5c2a5016a1da6297856f09c51d9e19d84930e9e15b42b784ef0af21d9607482bf09891d8e250846d0ec30d0c0f184cc89d70a94298856309d6037a39ac7350ad91d7e2368343073e0d7c24f840909951d762a384f289d315bc274475b865a0d423acc2cf091115962a285470ac91d5e0fa875589da1d4e2bb850c8ea30d0c23684cc8e9f124c25741118aee139a00dc01b02210e46197820f05550e3e1c8838f05a1154e1b983b88a370e2428245098aa61422247c329055909ae29d851a84c30984135831486db0db40874487890e0b14247474d81aa034c0074505806e048a134c0d30395097e134825f062912fe2b38504896f12dc18384be8e970e141dc44ff8ace13fa3a4c55107bd09e601c8279071608aa1e5c3f907930f241e583148e8f00a41be821c8e8b00a41be821e89bf14ec26f44fb8aba13ea03ec57709d901ee03d800900f91d0e0d581ad0bb11d06219837308b90efe1c683c708310ef61df835507791cfe19f829705c60b42355c133024e1aaa252c33f05da0d42251c3d308250f4625284a306bd033e06680f7019e003a1e7c3d1079e0c52179c2f301851cf617980c48e7714fc39cc56f0a5d1cde27487358ade14fa12bc24104ad0ae615f82b90989105e25084ce882b105c1ac8414862713b42bb84e083931314063c4f30a8e15fa05fc0c7058e02fa0e3c1c90626071a066c0a9019a03da399c3e507e60d7a398c3e707ea0d7a079c0d101e51cbe19b82d3062e0d22396c02300d9) (ReplayFast.packedGroup 6 0xc2c254810d0d3d000600080d90cbd04360ac81ce80570d041a2807b005500660c2841b082a1a841a08343003102f6336816d0ce500ae000806902ba005400881eb06820d0c01580bd0d42105441e841b109a20dc27c8501030a1a2205ec02b02e61a22015c1eb0c96194441b84f90a020d041a181850836105432b80198802043200ac011000201a408981610362057408d81650cb200540b986a0802b016c33a883709fa136426f801506820cfc341801902a618ec015804500d608b4126816280330364331865b017a00620b2c6af00c6087c0a74163885a0a22087c60f03be17d203fc1fd0cd5006619f83450205004600c807f000201a40ae810f0cc606f4333801102d205bc334866101c6192208dc42b107a0542008c01102e205ea008c0110d0904361ff861080ff0c34185807f054e073203fc07f003206f4086810f867e0d14083410d8cca198c0f7866680330c341858343068a006203fc1130c1100b6249878c803307a40e5401182e605b432a86af0cf50006344810f0002213c008810d09ee13fc424801906820d0c03f83d3107a10641c0867f005a046a03fc10f0d41000608786891092000400cc15f00320d041a1807f077e059432781630c9905960b2867680ff1a040b2865680330d041a2807a8003043c344800102b6191c319834106860d141df864502d6190c031807e8003043c344884f10920d0419f816100c2006427b84f909fe12fc28080010c7e1a6c10f865702de1a441b281850836108434b823d051d0d961a1834503d607a2000c06106820d1441e80010c7205ac03d863480030f4c1a0834308320e0441e821f0cfe05ac0b48655037a194c08d8001030d087e1a0834500ff00bc03f410f883e1a2200cc01b021a043c1b6801906ca0da410f441f86820d140b9807b0cb10e7620f83830739087e10f8694854f0d0c1a281e882f705dc33c86af02f6194210fc63d0cba1a7434982a7043d10ae1a0834308561052427c8490ce920f61a0834310792136336816b0cdd20f61e9883c870b0d041a183d3070a1062425c0cb06360372424c1130b4120f61c684188cef05ac33b4837802a0432357c341068a018c01b807e817702ec040423985ce0cc4226879e843f08e41ba8021043d1aa601b883e843b00841ba823904391a9e0d9820086f70b6c1a6883d0a85050e1bc837b096d04de09b813d026605243534137826e050c09686ae881b20dc3d9847108e6115c39884b6826f04dc354428b881a0a2a41bc7b30932133c3c383c707a620dc25d4847800e003404c4845800a002c04c48438f8e12ea282c1b10401120607f8564826f04dc37a42f985b60e64240834881c70e3428240db81b60be4071484180c201b241fc12308e60e34269483d8aaa109a41dc319069109b617d826c907303440814837860e0c240e6439185ca0e4236cc16b0db1008e011802505551d862508760906b078406881ca81eb034407a483383c2080a3b3c3170ecd20c604e854e905f0074036426f848209ba054c0ab015102b61f781608103020405647f387de057a114c09d04521fca11dc2f7069108ce11d823305a117be16982d905aa17ba416c4630b7520ae10482a29053118c31342578412095a1a8c2eb06a10f8626684cf08e20f843c9882788ae12da412c1e10401208e045854e90431d7c243481f8712048a3a9c1df0ea5207627480de9037018c0074819889e121a28fc3d909ad039e03a80e688fb0b3c07b426b88c611f2106c51f04d6083238dc4a103951b2e0d78399090514b609d871888231c6c14f86ca881f1044207835e89eb0de410e4271899613341fd81d709ea09c2292c0cb01d1095e18e82570a4a0a8227ac52d09ea03aa39bc7370691205e271834887c30fa41f04815859e03023a4c3530e911eee23687ba893f127c1a4481388da132a1bec37d04411d060cf87410349031605380c48abb0b8c2ae481180660542407c207086e1e7a3e6c7cd05491ede13687b7067120361d981b9090d202e1da83ad0439202624d84b49003124c2318800900f079c295480588aa06e4244452b89421332278c52b09e1151e21b854690070afc23e480187fa0ce2058c7690161131617f84c48fff124c3fec46306711fee00f805286b70d6c22e47ef88c613121e7c4370fdd09de1e7827704951fe623187808fd7091c18a47c583be1f9a3dcc0d101ed1cee18b843b0e5e1cec150453386360d24065853d00fa039a292c5250a6502a6054800e8f5b118c3d1c49309891e5e1bd821c8efb0b6421d831f054a1dac39c82bf0f711dbe18b843b0ecf0d2439d82a48eb70f3c20944d789ae147a3a9c7f30eba15fc355c3ff099115de1ba821c8adf139429b82e10fd61eba2b4c4990995159e120826c8ac71e7c154809704391586035800309b9157619483508ab308543cf4557810e0aba2a7c3370f45153619b87528a970c843cb44ed866e13b2067c345019d14ee18b876e86df074c3b3401b86de006a29cc3270ef9131e19b87ac80b30d1402c433d82621aaa075c33d01d50d3619b834c854b0a4c15242a185260a821a5c3370695131619d84c481df0cf407740e7867a039a076c33d01d9130e19d84c686730cec2614271867209c2136c33904d909be19c826e8007157400144f98ad213e2292c5570a4914de2b18560886315bc21844d58ade)) (q (ReplayFast.packedGroup 6 0xb0c0dd848c8867047c090843282eb1cac38a81750e210c7e18f843b0ed919960ef8775018e1492027c04f0e79006e0d4808b0086006a1a4c7a10691198e3c4854480bf017c0364661857e1d5a0a8c1e3081900ce0b58151006620fa1f1c74d07c50fa61f488268a4f0ccc1fb880884f30bd423680a7068a03ec3e18303060e0c24168881304f203c2259c5270efe12ca32fc155001d197617a87da8cb70fbc116465988c6193a27ec2db0ff1023e04781f68887076c249831905ba05e41a487810a7a14fc23484670efe1dc426184b1095e100c1b384fd088513ce0ec80cb03a613ca32bc0fb0fed15de3f5835e803306b400c44ed88da201a262c46d09950e060dd87908477143411d84ed0efe0acc26241f187fe15320bcc463035a1dda0b6c32d07de04ee24d84ba825707742a687ec816315dc0f781f10dcd01e603c86e30db21b1203cc07902e605e436a40798d8205b435f40518012001c028401180260044022401b81620e02006c12b02761c2a005c00b001a01e2008c011003511f6032847c8cab20fc35480ab01ed194e17487d28b93021c2e444b389660ce2244c2f5091104ce37e870302661bda328c4990f39193e0ed86aa899712842654229811608a2076c1dd0efe01f4076455988a20b9c2ac42a185a60a821c0c2d507010a2618c82888c9b077c1ff864c8573077431040ed81d603b417f82b88c9b14f42a6c07d0efe130c26482ff043d08ee0ee850d0a2a15343bf84e304760ae2325c1a709151926237848c8c8f124c258444189fa1102322c2e70dc10ea60da820085e706dc17943a187520e8226cc1d90fad0e861d0835e897b027426c437d86fa14f21a0c3f709790c5e39a84b085430c5c15042f3809e0bca122c3410489085e10b82aa8c87077c355464180ae0ef409b463f83ae141231ec1af05f118ee21d847a8c730d7c1e887a68c6f0c6c39b884a8a0306dc28042a581160a92158c2a905620b943a3424d849a1332110c379044118d636981270db518ce0ec84f28c5313b40fb461385561e5c154408f902e1452042c08f010918463f282a88b9310dc24745c3811a135a0f8c1ed03e21b7a2bbc1ef0dd515d622c87ca8acf07643cc4479813a11e22adc3070999152e0ef80ea8a5f132c153879286ef0de41bb879e87230e440cd820e8a370c643d24509805e003a281c09d0bd5034e2e485bf0412170a042c0d3010914060258093017d13fe0c0862889fb0d4c2ad44ad8f2a16e215ac4ad0bd507d615a81f4895b07643f34023804601b212ac255095a12aa279c4f301d113e60ec8075030209da27bc1810b19137e16d883a842b08540bd44d983b206043aa42b5856a1d5a269c1d901d50bee19184b105f60952241c6e50d4a04ec36942b58a220ad426942bb872e0b7c29b848305761ea223cc0cb03b203a21eac18303f50c760d582f884630b7c18e8209054211e4118424b87aa092a269c5371005123e171848e89670aec2b344838a6e1474241880f046112b6103843702f512a60ee8626893b05f40c086128903044c056445d834a0ddc0f9443388e6134a218c397085109be03a826e81df01d407784f104dd0d661aa8358885f053c28d815288570b5c3e6437d8efe1322014c02906f9108610480430d75050e0a1821a847b08f41de438f82260692024c2910092054a01dc11d023e00ec1c7441f837a057a20cc11302c1100611b857687f305741e9c3cd07f10d661ac83f885970544165815286bb0f4c1abc35706ba0fe21f1c15503990f4e1bb845c85230a440a943c187c60d7a1c6c16b02260a46408805285170dd4145842e84f7078c100424f8ee21ce419182d708760a84127838c844b09ec1128290849f093c25542cb8066048a00cc18108c60ffc0ed801884df100413742c18f9e07da052c3dd024902160c480a50109030616082cb01810efe1628814871b0a4c18e84d4870b16e43d685ba87030c74415436f85c21b2a0b5c1b102d50da6169873a86cb0b9c4024295852a10c219ec0cb06dd02ee01880ba861b0bb43f4430b867614ba07cc0a701f10536171814c85df0bbc24042f789361ec2153c18b0dd10a3e19387b48513124c0ee878c84ef13cc07540f981f21e6a126c47308e212743c984ce80cb0c54032827683e706940cf843308b907be0f981ed03de1b72116c44f096d05ee17183290f3d04de09b817b067a1be409d86b0843f0afc074419383860c520c2c3ef096d05ee09b86b50dfe04ac384416b8226054a0b2c44f05ea06ec3f44163822606820a6c3290555052616c854a824b12b417b84b2817b0b6c3b7407f819600b2015c29b06bd00660fc8575099100560a680148023136427e4001800200ac0c68343068a0044186830b0395004603f81e880031a2400080110032049409380bc824b0004344867f0033049408f811d071200cc00c8671029218da00cc125027a04ec00c4121871a047a01bc0370239046e1e083de80ab007c02a410d80660472015c001024a1a243468145028e04bc3208699002a19fa00cc641006604841c48698802b00cc1c48120802300540af8385107a004200ac341068610ac1df801180220054336813d0cf9005609981270ce100463378687025a19e2000c011002a07ac1a083430d1e0004284850300321a22000c011005607ac0008193033a1a8c0ea802b061a) (ReplayFast.packedGroup 6 0x4d617885ef08da14ac12082a703ae20840d3822904ea074c28181350be109d63c585e6845701cc2368807048208ac119c1d30c0108ae23688070a56075c11581a704650906236844f07d204f2119c78b0bf908ae262840b081208ac2298486845711b4262840b08120e9c229813c80e716d4039822b046611b426582f5037612341ca830d088e09d40b28241019616e40e9840f04f313e42d7427387ae1432120c46d09960fec33f81d70b3a074c0c081f70eb2144a119c2f508da0d0c05382790f7e0c0c1688233058508ae2da85b300e613b40b2859708fa16e20f6c3950851073e1ca846d030207dc0eb87f109a102060e9862480e701cc040858d01020bb40f584ed020210d42ad84a503ae0c1c195881307f613dc2c881d303ee09042c3408183d613b408084a506120c1c181808b053a1b2440982ed08da0d0c422808105a20e2c139822b094608cc0e7818f091901ce2c1807309da07b42cb4073863213b40f5807280cb0cd403241ed813a032c3f381ed0a8903be03a80ee88530604214424187ba143c28987710aaa02941208424853306041ee829889630764274850f096101de03b800e8557042c155417983b6124c0e9817881eb079c07a425581a2126c196833f03ce1ecc12a8417059211cc13e875a89e30274137c18109e5039e13784f101cd14b61d9811305951486420815e8a3f0a3434344b9831a057a146c0050ced0896112828c862313f40b887fe860b0c1418884b88a2b032c3a9450d82261a22159c1db0565012e023804b0cbd132631082890c3d12d623e85b4896706ec17a87ba89630f3c0fb449f820e1bb20bbc4930f460ce40bb81710e1511f60ec81810c5101fe18d807e87a70f6c28f43cd84ca05820f8c1df03e10aae15587aa8693128412a432383c6141212ac0d1068a079c40383cd082d090621b8395049504ae1ff81810255082610485da833b05840ae837707a505160a38098827f1d1c0ce410987fa124c19183dd048212cc290856b04a901ce08486e4802b0054039413985ba0d22094c49b02521e12097c49b039d04a618481ce802b04bc09c801502521c64093870e825304a4348412f8e0a1c040a2812f0d5a005437d4139827e1ae409c86b6827f04fc2964269831209a2222c1b5103109c6065809d04e219d220ec6350dc90d6e1aa835a87731d8c0f183b90e9611cc268437b87f60dea1a0c33306810fde2fb81df0c2d08262ee82090bbd0d9e0d981b100ad0ade1b38748843f07743d1846708d20adc249833b064e032c19e821f05be13bc3b884d508220f0c1b382510e91087e065821e879f06042da424d894209320e8c4a103a10ace0fb850d0a2a1dfc27182b28107020c0d0437386e61d0c0d485e8879b0b2423e43b1836e19c2178c2f108da0ec21c0c0fb014e0e021bac1e7093d046e20e811a86e718243a1860c8537111414d402187ee0082015c1bd00550dc61978244869b116c15442c186ea0dcc3cf4299858212c213ac46d05da0c341b9848c81c7038c3884221864e124418384e90ee2037c1e784ae843f077410f87a2838b0a641e68370832709d425140218042088205bc53709ca02da04cc1c50325020e0418098863306042e54317869a0c6418b449f81a21c6a11dc1dd0475110616984c888230c9c34a439f85b212d2152c0fd073d092e236863a842f0b64152414780ce092a0a0c32f0ab104f6250852e8093001402441358636127a099c32f042d04b6208871c80e704b40398133025e04d437f412d825a04f409c81410e1104b637b86f5028e1be2039c127025a110202dc05b00e615822bdc113036e053a00bc637002e0a8a269c07509a514a60898740880f027433240c78d0a031c203417b829a066c0bd42ab859e201a136c5290af609b20cec79f033a0aaa264c08b0ecd101e20381db099103d634180f4824b074c21d81248abf118c2af8538863f076c18f40eb819603aa342c0750a9507b629f84e9104607b4342469583a6191a073c09d0196039a342c31b0fa90be60d782f8893f127c29243d583520f52174c45505d21a1203fc1df00fd1a4e24d884287830fac1e0463b85da121217cc31b05f20afc2a742d585aa0e5c31d42b390760acc3d1469182721c2a343c14f103e054a200c1810801097e24d825e897b06b406584bc84db088c1fe826d0ff91106094871686d70dac2204685812a0aba33dc6850ef5159604a867a88031ef426143bb835a1a1a1cfc7650ac908de247817b06ea009c2008237050a0eea189c46f073e1232138c3130f5d03be07782bd04e104f6386813d0e0d08a606582d904511a3e080855c8d1b0a7c378468980d20582343c08b0ef918a606581d3063618a2342c1dd0a991a0e0858107014e1ee225ac08b0545097e19882970ef2113411c84b5004e097c27a468183ba1f9a1bec37d0a8919fe236852a8cd70ca4171845502f619ac2b141c9813a032c0ee81c887f30fe40b042a586420a9233ec1d303f519ee22a86448cf300740298677801201b233ac32101160372144c0cb0511030e17a81bb018519ce22f848889cf0ccc1fb813a85bf032c0ee81d301c2139c03e877f0a4a0afc3d1425785be10ec12b46718096030a337c4550ca519b626381ab0fbd00ce08980328cd70dd4242455b88da156c252466981a212840f381cc8ccf118c26442c3859a))) (q (q (ReplayFast.packedGroup 6 0x9940bd40a58e3e05840cb8199091d003e052826c80170ca40f581010692079c06884a106520a5c00782450015029619482e3057500e61948297067e0c540a381cc801f0cfc194829701a2128418a82470492079c17180810152003c3dc80390e7e1e1c22d8214812f0b041db4081812e04ca039c1d3064e032c0ee833d092610dc24780870221016e0c08327053207dc17f850f09d21dc406f85c9014901562db802780aa016c01383290cdd009e02a805b004e07ac347405b803616c202ac0550cb60154013801b00b601cc04080ad018a1de404382ad019a16d40ee80cb06361e34248868104761de404b82ad05ce08e4198844f068215d427a837707ce17640c587310f1e060c1d1864b03f1033630785ed035220c2062c2ad063216d42eb85f50a8a060c0d48518815b06e43bc809705ce08e4198844f10120a8c1f3837710160daa040c05b00e617ec2da82b906360d2c29e807d0efe149431082bf0c8501ce24c87b102ca1d440eb805b0bf61f9c2f2405b80b618742fe84a9055a01cc05685e70196027424e875480e717f403981b903d60ab408281e903dd01ce095862680b712643d8861c80ab009c0f581070036016c07b807303a6031411980550101031603981d301da16c406685f3018a18c2076c607019a1812039c0ed0b2e16c403984c1028103b62d885bb019b115423681490279016e01381eb020e006c07684c100b603c4066405b80b604bc0e980730c4904be0f5849e80b716c402d85fc81db009c0f58107003603b407bc5b101e306ec17a8455012a159417480bf077e03da076c0ed01e2074c15a862481e303c4065850309fe18ca078c4b501e103b6013801b0b6203b4097859e82930b9c22883a70909030e0dd8455018505060a0814908be0d9405641498952032c3308140815b02b42f341418c4a189c2f38493039103ae3a6800f02aa0742062c6810c5d016e30085d70b6a0c6c0e9845505ce151429f84e900b6152428b87710a460b7400080c507aa17d41b2846f08d603ac2fc412f8c02115409781a70bae15142a48517079e19f2097c2e708da122c2eb85b503a615142a185550a92145c0e740f18c4a16d427885e681870b1c06140ed804e17f2066c61d099217ea013c0270172006c01385b90b6203c407681d3092604ba005c00b019904be143828505da1154406866b0fba117c11b8487034e15b2076c0ed01e1009e00d812f004e16c2097c01b0b6204bc05380c2825f16e4078801b0b66074c22185828187115404a82e903761594061821d090d03de10e848a81e313b42dd40eb852e050419783d10aed037614b82fd047e088418a409184260aba02dc30901921842013c44d00b6083c0134067852e0ddc1e54027868a0cc4068829709360c543bc8239004e1134173818b1012024427a83c906ee1e3c1af80590746003c2458067031e04ba06dc1d3014903160e983dd062e0bec3f082070aad02b60d4860a811f0844157405d87ba109a02dc34501a2097a017c3ef014e02140688113005e057c05680f702aa10bc00e8508805f044c06e401b8b6e006c19a802f02e6016c2cb865d04560a14143865d0b72077406581bb06420a7419e8437090e12241d3845f04361e8c3928579053e207202dc33502e600bc00d865d045603140ee841b0642016c047865d0c49016e0ee80cb06760c84149833d092610fc16f821f0af215fc274877109aa1d7406f864700ba0f0c075808d011209441ef805b04861542062c65d0466076c32e8601037617f416987730f0210dc33940b1820e02c2039c28900ab1a042f5402f82e6006c32e801b02e601cc05380fb0f7e0c24078828705ea06ec1c08313018a00bc296805480e7006c0b980730b7616cc169872f0a7e1dc42dc81d30a7210dc06d85a102fa0aca06dc1bb05ea0ecc245845f0f91006e06d80b90b0601cc00d8437042e14c42b885bb0a7216e200dc17301b60a141438173101a16b42d5801b0b41036e06d865b02e5036e0b980730b7216ec0e981490b0610e424981d308360c8404582d90b6620ec29e853f0efe13a439c877101b60e7c208825303b61e04261846908060ada0b9c1ed017205ca0f6c1ed0b690a6e0ec860283db16cc39785430aaa14f43bf829b037605cc22782f5066a0ffc327845f03da122a151c18b089e0ccc40483f30e660f943c783a509150a6e03985bb0b0605cc25383210116076c1ff85b30e5e0df429e846908ce1dfc26184970545062e24d846b03160a6a1c5c11302c6151c0cf436b8f1e122a19ac0730b750a8e397853f0e720b4c151417380e605cc2dc42a38a760dac15141738b6a074c18685ba825704ac2da40ed83a6124c19a85b4811f0b4c33d872f011e14f40b980ec8633076c301430d87fe076c249840082930c8418681490ae60bfc18c41498642052418685eb0bda15cc3a7433587fe076c2004319895e189422085ea861b138c29a872f042e179a077c4cd03ae03ba06ec16102be01a40de878301b90a9e22482a684eb0d541d582ca8127024c1d8407380e616da120c80704ea0902183c4a107c10bc608587aa85870c843d78769073d09d623984a2849715a41f387868483079c20b4135900e079c16787b880e704d425980728457074c2dc413580e604d426284090816114c12582a70ebd04d6039822b026a1314204840b08a5) (ReplayFast.packedGroup 6 0x22c17c860e800b16d42dc8005008205fc01f85a68083124c02085450a7a1dfc0bf83ff098618fc2d0404182fe00fc2c04005800a16d201fc1e10a0900162dc85830a8a14f43bf80050b760ffc3ff85b6800b16ec2a2853d0efe124c1ff8339057e119c23485450a86155402e854109ca14fc39c805305ba06d42d680050166153c01f80550b420104021814b0b56109410783db07b216c4106805a80ab07840898687085e0152030c037023a015605587b880a710dc22a84410b61013e08f8014808b193439740399036033a01ac2e5012100c6172808e805f1b2434686f28057014c01880350e7d009e171813e803b102c204878700560932009c153003a0a42008c1310df50016043808b0c8a16c2001c02f002601ac01385b50302015400281ad0072152428b81f903ae011429f87390a820c6c057800303d6013c2d88823011615bc02d809b013e04e417c839705e204142fa811300221b3a027c5b5093215d41eb83f507ce1e1c1bd84d0808b001425e8054804f126400281850f6210dc01385b0802700bc03580390a7a1dfc02a80130b6a19642dd40138936001401c853f0e72150418d8055035a02bc00181eb07de15d42d888230116009c21e856f00b6026c15f809f027208bc009804503ae076c14d810b01e5011601c85490a2e001402a81ad00e61f5c02284db0a160e741be85ba8097044c0304047822a09d2017c02f000a02bc00181eb00d600e429e807d008e074c23c82ab0c01011e03580390a92145c0028055035a07ec33181d7005e02bc00181eb02de05a42508047020a1b0c35486d6808f1284068865502161b5a017c22b000a01540d6802f0072198c2a4851703f605c40b781690e56038c363402f8006001402a81ad0c4e1f44312400580ea160c01782ad0b6201ac025805501960c6c01c853d00fa16d42a485170ace018c0db81d901d20af404d84d30a82147429f873905b6001400181eb071606dc08385af0a02013c02385ab046216b203ac063009600bc2c181b700d600e429f84e9000a000c0f5811309021fcc034884b010e067c0de80b080c701ac01c85490a2e012c02a84d90b41012e0028596808f149c02581950e9a011c05f404b89360ccc2938245032a0302017c005000607ac08384ac800b160c002806b03b6015402581ab034e00e429f84e90a7a1dfc18d84fd0fde0bfc02a84630c9e16e42da802f0b41012e03180550072150429b82db04d610dc23185490a2e14fc274853d0efe0c6c0ed864f0fae0c4433387ef02ce0bfc03a85a1036e012a03ac5a5036e058c39081bd0e25018e0ed8072809700bc2da400580d6160c2dd800503d6000c07a80550636201c22f85b5063a19a403185a0800b079c183822b0942079c0688655010a00142d0857b009619a2031c06302ae12840f38085014e133c40382c508e6024c03b841280d7000c2d9400582fa0252001c00300aa001403584630196193c0c083ff018e15f42aa85af086209fc2d5401986420c9430c400380d6000c24d800501960cb42dd86510976115c153849b09ce0f9c2d6824b0f0e103c07785ae800b00142cb80030fc6015403580190b0501ae2da816d00050186041838e804f0c840668054801f1cc409d4005800a03742dd4005800605b400180c50642015400780050116032421b86510b75003e0d680058bda09542eb40038b72000c0e9800500aa0c7c2d840038b72037c0628003001e0154065843b03a607640fa81ab05ae13ac04385b50b42060413781f701360afc28882f30a6e0b542d5400f81ca074c140807b0b5e01d4363400381be03140e9805505ae032c21d84eb0112023419081d9001e12c42da80e104de060405181f704ee143c03787710006036c26e806a801f009c06580550876074c0ec81f5014a018419082810bc6134c27784e90ee20384139800e81bf16ec06280610b06037632b8596819b022c0d680c98ed60afc21540c58b62001617b8004815b0d8408d40a583d60dca04ac66d00a901ce3ec805480c30eec02a405b86420e7a01cc4c700a9009e23b8026806706c4019401b83620e32007c12500350016002855c80170ca4171816102be018401140058b72002c07d800500b5002e2dc8583001605e402a400b8b7600162dc800b001e0ca4329845b08960b8c1428287012a184c3c9803903a60a5c0028281050a0cfc0a284cb08e6048c0ba400f80160a0414281eb001e1a3a01cc2e306520d34126400b8b6a16e401c800b01f6016e2cb80730b7500e62dc800b03a603ec052803900b616b2052c00b0942074c07d8329067e0a5c13e8095029a096418a80c904f2165a01cc1d90b2d003e06884a103ce00e2005c0550016003c2c885d100321752007c1eb0016040402a81d3014a02b413f81d3067e0b8c19480d1001e019c062830d0b2503160e9832905c601540d682e1018a157c21b856305821ca439383dd072e16f2052c1d30016015405681eb00aa002c080800f067e0b8c19480d100ce029400c80c583a6186c1ee8728814b161c2c481090b25003e02a828304fa02942c885d10b8e17542df81ad001d029602a81d3014a02b62c685d3035a1f42052c05505060b8c13e81d301a20ca419f80a50b12164c2c283fd08c6124c40082230f6e03742bc40a583a601540d680a504c605ec38f40a580aa06b40e980a50e3e)) (q (ReplayFast.packedGroup 6 0x5b41528151065a1e1421b813b09ce126c0e381cb001e056c187800d021e1c8c36680d90d79003610185b1001a0d3c01d400d8c82003413f8227082a08f41c9845f00320074008858e803b10ac0458582800b06cc004849b02a206c40d3801d000a11640c888350061001600e81b30012126c0a881b1034e00140f087b100610016004849b068200740d981510362008400285a2804306cc25381a703d6040c08786ef0dd600c40ea83310a0e13ec1b686d1032e0ac200ec1b1003a066401081fd083a04342414021803a064400481b30936072c41c8202803b002424d81b106820614182801d024200dc112401d8012008425b81fd003a063420e40218012126c3d88009093600d406881cb031a063c0d88061036616c40c284b70042001401f40118b9e166c2e280e70b8100360218025001a0042010c025004204b2018c5b1002e17dc2f083f704510076094815908390026004801d01fa20ca004c1b5001100be11480310b7500260d885a10012007401780ff036207f419f803d0b620a5c171805b00760a14143800b00ae10b409b403d807a00740048285034e0102021c0250d5a049c35940418b2e0a1c14e809d0586034c14785b6807b007401780ff0b05009635b800d0e010026017801d01fe00942d88009034e00f42c1402583fa007419f82e3065205ec02d8041004a002c06a80668083098c1e6403d81160b6401e80b509c21dfc01985b6807b01042cc4009803a00bc07f81b103fa069c250852b099e10cc004847308e200f41408285049a10241e0811902c2002c034882f0b62010c2ec82710be9010e09b83a1008609c42cb40438b12161c2c8858f04ae161201ec02f03fa007407f81b10b4214ac25084cf08e6010c16682cf04d210cc3e0827f00ae0ef401e8137031a045c07540438946104c0e383c7097100be0da801d0362080c2ae85b10086065c0cc804b050e00ba025c55d0b62012c017c745005d012e0f1833f04fe0d44175807b082a0c0c01d8078808706cc00e82030362069c021855d0b62075c241858104521652021c1b3003a15740f1833f03620d9c028828705060d44175882f060605740b08235037a0d5c1ac835d034611d405d82d08083167c2ce830b0b3500fe0bf85ca806716ec1c2803183be165a00ec5b300a600740d98033036a00c2019c1b3003a00fc31786010f8a00ca01fc02d0b2d00c62fe86270066027431280cb0926188c41487f4803b06c40f184a10ec60074004804301a20dd402c86550322063c0c6803f008200c4025405b832e06640c687c7055100fe00e8763007d01660298614807f005c31140098012001c1f1401d83c612841a181a7007e16c402180f901a20dd43348191031a133c29581350592117c0328059003a0fc40b0805b072a005c2c5847f0b99016e132837e80b3010c0f1852b0942133c09a8473032619a201ac1b3006900fe0f1804306ea06440c7818d0a560b1415780410cd2055425080d1048200fc012404b826e0d9c1728391004a0aba021c1b3009500c63b181e300620ef2019c5e7006617aa011c023033900960218219004a0fe2021c06d00860de41fc405580be019a016c033036609ec065805503ae00b202ac6a70065011603f862c805b0c6c01685ba8067011402983470066012e0f18034808b032c02983470a36075c01ac103040500c617281b503620ee41aa82c10062063c3e340318772154c018403380fe17b200bc0590b6201140d9827b0b6200cc02e80730b761cbc2a085370a7e1ce429e807d01960b4c18d80350b720fb42d6805503be152c3c6854d0a4a01c40378497092a1014050804b002e135a022c05d0e5e14fc39c804502a2018c2db40458b761f142c14033808a16ec0f180450b62016402e872f0b76054425080730a8615542a0853700d606cc16985b50b7210ec05e8087011a022402d85a10a5200ca02dc39900b611ea039c0590b6d01ae397853f0e7216dc2dd815100c7160c1cd85b8808b16d42d8804500b9016e22f82bf08ca1184268853307f605fc038806f07a6109202cc05b0ec616ec02e81df00fe016432e85b880b71d8c2d8805d0e5e14f402d85ba80bb014c2cb405b83e216d201ac4630ee21dfc169829306360cdc21d80bd0ffe0da4249874f08f602241c18363060200d41e28551097e0d4c0c3829480b31f9c2c14055841610f41504053800600e42d4404b8112170a021c52102c100e607c8038807f0a5c1b84039800a000c2d44005800a00e41f7818503c21a4c0c88200807316e40f085050b0600141a3803909be14fc39c839b0b6200fc2dd804183c212841ba866904f61d8420b8191031e0b1400e86e1055e0fac018828a807f00e40f0806109be14f43bf846302ed00e60f083a90b6d00d626f85410a6e14fc3b882db06360cdc21d80bd095611ec06b824f0159001600285b4804f1fec3434005800a009c0f28504804f00142c181e5081a009c2db866906ea05540c485450a8214dc29f8739063616842dc863d05f202dc1b7839b08be021c2d584370b620b9401a829700b202a401c402783ca19fa00fc329004d00162da80050b0600fc02082f7003d01062a2853d0efe118c355863f008100fe2dd85450a8615542db83ff088a08b41ca83d70845007e2d88441007e10dc0d8804b071e007c02a40418636118c31e85a0807f) (q (ReplayFast.packedGroup 4 0x7ca003c00f02260014005801305c60ca4003801b012e0e1c1c4802b029d004e0078113000a00740b5804900261fec22e8418803b044c2948019908a009a005c00f02260bac00c800705060ca419f800b00aa067200cc00f022600141418019022614a41d788470e5a0fe200cc16b009a0b2c1aa835b010607ca00ac6790a3d0026002800101fe0812000c5b3002a003c002801700a60a5c0008113018611540818163101a06940ff81bd037e0704004815d04c20a341ac868705960ed43fd4015802a007400f85b303ae00b400c84fd0b3d007e282800e803b0c8c0074015800a2092007c00f0b4100460028200801f003400880fd01fe001400a876305da160c0078285050e0c4c02b804f003e00a42d885ad084216aa00ac00d0022001407e80ff04f6160c00e833f0b2e0084345802f0b620b8c142803b050e007c00a4021835e16da00ec0ff01fa003e0078582802300742d9800d0022040c06180168023004400ec0390b6500462d980110032131c29e877f006500662ff80450c550046002827a801f16e42dd84930b6a101c2cb400d800a0812004c41f0341001e08b800705c60ca40408022800b06d40d980010012126c0d881a7000a0cb427387850f6211240cd8191033216c400681fd06a20d9c0a184830de21b240458208801b) (ReplayFast.packedGroup 3 0xc2d48001000e02e400240078012001400680fd0b2d001600280530b6500160028006801300142db800102a200240b685b50b0616ec416851480130394003c10300190016002800105de16ca002c001055a005a000c5b90002003c0028007040a0bb407f82010226004429682ed00220b2c1da8009002a002a004c2ed001200461d2864880170b2c1d683f880130cac19f82cb075a00240b0815d038a096c04c400986560cfc133825d02be055c0e18638800f0014000800f067e002408980070022011c143800b052e0ca41428281002a05140ae400b8032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12548 : (runProg 6 (evenMask 217) (s12548,get4 s12548 0) p12548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h27 h64 h72 h78 h87 h88 h90 h91 h93 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4001 u8 8) u27 27) u72 72) u91 91)
  have u81 := (R (R (R (R Z4002 u8 8) u27 27) u72 72) u91 91)
  have u33 := (R (R (R (R Z4003 u8 8) u27 27) u72 72) u91 91)
  have u97 := (R (R (R (R Z4004 u8 8) u27 27) u72 72) u91 91)
  have u14 := (R (R (R (R (R Z4756 u8 8) u27 27) u72 72) u78 78) u91 91)
  have u86 := (R (R (R (R (R Z4801 u8 8) u22 22) u27 27) u72 72) u91 91)
  have u94 := (R u93 (R u90 (R u86 Z1550 86) 90) 93)
  have good : Claims4 f s12548 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1673 u88 88) u94 94) u128 128),(R u23 Z2797 23),(R (R Z5256 u27 27) u91 91)⟩,⟨(R u65 Z434 65),(R u104 Z2083 104),(R Z3077 u64 64),Z6440⟩,⟨(R (R Z824 u72 72) u78 78),(R u45 Z2312 45),Z3546,(R (R (R Z7433 u64 64) u88 88) u128 128)⟩,⟨(R u23 Z1210 23),Z2575,(R (R Z4735 u8 8) u72 72),(R u23 Z1210 23)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1782 u97 97),Z2853,(R (R Z5697 u27 27) u91 91)⟩,⟨(R u43 Z525 43),Z2176,(R u109 (R u93 Z3147 93) 109),(R (R Z6708 u64 64) u128 128)⟩,⟨(R (R Z985 u81 81) u87 87),(R u45 (R u14 Z2336 14) 45),Z3671,(R (R Z7747 u64 64) u128 128)⟩,⟨(R (R u90 Z1355 90) u94 94),Z2660,(R (R (R (R Z4787 u8 8) u27 27) u72 72) u91 91),(R (R u90 Z1355 90) u94 94)⟩⟩,⟨⟨Z155,(R u45 Z1892 45),(R Z2968 u26 26),(R (R Z6028 u64 64) u128 128)⟩,⟨Z614,(R u107 Z2226 107),Z3211,(R (R Z7056 u16 16) u88 88)⟩,⟨Z1004,(R u109 (R u107 Z2419 107) 109),Z3760,Z1004⟩,⟨(R u93 Z1505 93),(R u49 Z2682 49),(R (R Z4880 u8 8) u72 72),(R u93 Z1505 93)⟩⟩,⟨⟨(R u65 Z226 65),Z1979,(R u43 Z3002 43),(R Z6240 u16 16)⟩,⟨(R (R u14 Z695 14) u16 16),(R u43 Z2252 43),Z3432,(R (R Z7335 u16 16) u88 88)⟩,⟨(R (R (R u86 Z1147 86) u88 88) u94 94),(R u49 Z2523 49),Z3860,(R (R (R u86 Z1147 86) u88 88) u94 94)⟩,⟨(R u93 Z1601 93),Z2762,Z4947,(R u93 Z1601 93)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1742,Z2815,(R (R Z5353 u27 27) u91 91)⟩,⟨(R u14 Z466 14),(R u104 Z2096 104),(R Z3101 u128 128),(R (R (R Z6492 u64 64) u88 88) u128 128)⟩,⟨(R Z828 u72 72),(R u109 Z2317 109),Z3602,(R Z7507 u88 88)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R u113 Z2605 113),(R (R Z4744 u8 8) u72 72),(R u93 (R u90 Z1286 90) 93)⟩⟩,⟨⟨(R u65 Z71 65),(R u107 Z1819 107),(R (R Z2865 u40 40) u64 64),(R (R Z5703 u27 27) u91 91)⟩,⟨(R u107 Z551 107),Z2202,Z3176,(R Z6781 u88 88)⟩,⟨Z991,(R u109 Z2356 109),Z3683,(R (R (R Z7793 u64 64) u94 94) u128 128)⟩,⟨Z1430,Z2666,(R (R (R (R Z4839 u8 8) u27 27) u72 72) u91 91),Z1430⟩⟩,⟨⟨Z177,(R u109 Z1925 109),(R u90 Z2979 90),(R Z6108 u16 16)⟩,⟨Z618,(R u107 Z2233 107),(R Z3236 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨Z1008,(R (R Z2458 u16 16) u64 64),Z3764,Z1008⟩,⟨(R (R u93 Z1514 93) u94 94),(R u113 Z2712 113),(R (R Z4892 u8 8) u72 72),(R (R u93 Z1514 93) u94 94)⟩⟩,⟨⟨Z247,Z1986,(R u43 Z3016 43),(R Z6284 u16 16)⟩,⟨(R Z747 u16 16),(R u107 Z2272 107),Z3452,(R Z7354 u16 16)⟩,⟨(R u23 Z1153 23),(R u49 Z2529 49),Z3868,(R u23 Z1153 23)⟩,⟨(R (R Z1623 u87 87) u91 91),Z2771,(R (R Z4999 u27 27) u91 91),(R (R Z1623 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1771,Z2830,Z5402⟩,⟨(R u90 Z495 90),(R u104 (R Z2101 u72 72) 104),Z3105,Z6620⟩,⟨(R (R Z906 u17 17) u22 22),(R u109 Z2325 109),Z3616,(R (R (R Z7538 u64 64) u94 94) u128 128)⟩,⟨(R u90 Z1337 90),(R u113 Z2617 113),(R (R Z4749 u8 8) u72 72),(R u90 Z1337 90)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1858 u40 40),Z2916,Z5868⟩,⟨(R Z586 u16 16),Z2206,(R Z3182 u64 64),Z6801⟩,⟨Z995,(R u109 Z2361 109),Z3710,Z995⟩,⟨(R u90 Z1450 90),Z2671,(R (R (R (R Z4843 u8 8) u27 27) u72 72) u91 91),(R u90 Z1450 90)⟩⟩,⟨⟨(R Z188 u72 72),Z1953,Z2986,(R Z6124 u88 88)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u107 Z2241 107),(R Z3262 u128 128),(R Z7299 u16 16)⟩,⟨(R Z1037 u88 88),(R Z2484 u128 128),Z3810,(R Z1037 u88 88)⟩,⟨(R u93 Z1518 93),(R u113 Z2719 113),(R (R Z4899 u8 8) u72 72),(R u93 Z1518 93)⟩⟩,⟨⟨(R u23 Z317 23),(R Z2021 u40 40),(R u107 Z3037 107),Z6332⟩,⟨Z772,(R u107 Z2276 107),Z3464,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1157 23),(R u113 Z2549 113),Z3876,(R u23 Z1157 23)⟩,⟨Z1630,(R u86 Z2776 86),Z5049,Z1630⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1777,(R Z2839 u87 87),(R (R Z5681 u27 27) u91 91)⟩,⟨(R Z507 u78 78),(R u109 (R u107 Z2140 107) 109),(R u109 Z3134 109),(R (R Z6688 u64 64) u128 128)⟩,⟨(R u90 (R u86 Z927 86) 90),(R u45 Z2332 45),Z3620,(R (R (R Z7651 u64 64) u88 88) u128 128)⟩,⟨(R u90 Z1348 90),Z2646,(R (R Z4780 u8 8) u72 72),(R u90 Z1348 90)⟩⟩,⟨⟨(R u65 Z127 65),Z1879,Z2952,Z5976⟩,⟨(R Z591 u16 16),(R u43 Z2221 43),(R (R Z3207 u94 94) u128 128),(R (R Z6847 u64 64) u128 128)⟩,⟨Z1000,(R u45 (R u43 Z2393 43) 45),Z3735,Z1000⟩,⟨(R u90 Z1454 90),Z2676,(R (R (R (R Z4847 u8 8) u27 27) u72 72) u91 91),(R u90 Z1454 90)⟩⟩,⟨⟨(R Z193 u72 72),(R u104 Z1970 104),(R u90 Z2991 90),(R (R Z6168 u64 64) u128 128)⟩,⟨(R u14 Z688 14),(R u43 Z2246 43),Z3357,(R Z7317 u16 16)⟩,⟨(R u86 Z1128 86),(R u113 Z2511 113),Z3835,(R u86 Z1128 86)⟩,⟨(R u23 Z1580 23),Z2736,(R (R Z4940 u27 27) u91 91),(R u23 Z1580 23)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z2041,Z3067,(R Z6356 u88 88)⟩,⟨Z809,(R u45 Z2301 45),Z3489,Z7406⟩,⟨(R u23 Z1167 23),(R u113 Z2554 113),Z3882,(R u23 Z1167 23)⟩,⟨(R (R Z1650 u16 16) u64 64),Z2781,(R (R Z5250 u27 27) u91 91),(R (R Z1650 u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R Z1675 u88 88) u94 94) u128 128),(R u23 Z2802 23),(R (R Z5257 u27 27) u91 91)⟩,⟨(R u65 Z440 65),(R u104 Z2086 104),(R Z3078 u64 64),(R (R Z6460 u88 88) u94 94)⟩,⟨(R (R Z825 u72 72) u78 78),(R u109 Z2314 109),Z3548,Z7448⟩,⟨Z1219,(R u49 Z2576 49),(R (R (R (R Z4739 u8 8) u27 27) u72 72) u91 91),Z1219⟩⟩,⟨⟨(R u65 Z66 65),(R u43 Z1789 43),(R (R Z2861 u40 40) u64 64),(R (R Z5699 u27 27) u91 91)⟩,⟨(R u43 Z530 43),Z2177,(R u109 (R u93 Z3150 93) 109),(R (R Z6712 u64 64) u128 128)⟩,⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R u45 Z2337 45),Z3672,(R (R (R Z7775 u64 64) u94 94) u128 128)⟩,⟨(R (R u90 Z1358 90) u94 94),Z2662,(R (R Z4794 u8 8) u72 72),(R (R u90 Z1358 90) u94 94)⟩⟩,⟨⟨Z161,(R Z1913 u33 33),(R Z2970 u26 26),Z6032⟩,⟨Z615,(R u107 Z2228 107),(R Z3232 u64 64),(R (R Z7059 u16 16) u94 94)⟩,⟨Z1005,(R u109 (R u107 Z2420 107) 109),Z3761,Z1005⟩,⟨(R u93 Z1506 93),(R u49 Z2687 49),(R (R Z4881 u8 8) u72 72),(R u93 Z1506 93)⟩⟩,⟨⟨(R u65 Z232 65),(R u104 Z1981 104),(R u43 Z3005 43),(R (R Z6248 u16 16) u88 88)⟩,⟨(R (R u14 Z697 14) u16 16),(R u107 Z2269 107),Z3433,(R (R Z7340 u16 16) u88 88)⟩,⟨(R u23 Z1149 23),(R u49 Z2525 49),Z3861,(R u23 Z1149 23)⟩,⟨(R u93 Z1602 93),(R u86 Z2764 86),(R (R Z4995 u27 27) u91 91),(R u93 Z1602 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1748,Z2818,(R (R Z5358 u27 27) u91 91)⟩,⟨(R u14 Z472 14),(R u104 (R Z2097 u72 72) 104),Z3102,(R (R Z6566 u64 64) u128 128)⟩,⟨(R (R Z829 u72 72) u78 78),(R u109 Z2320 109),Z3613,(R (R (R Z7511 u64 64) u88 88) u128 128)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R u113 Z2613 113),(R (R Z4746 u8 8) u72 72),(R u93 (R u90 Z1287 90) 93)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1833 u97 97),Z2867,(R (R Z5705 u27 27) u91 91)⟩,⟨(R u107 Z556 107),Z2203,(R Z3179 u64 64),Z6788⟩,⟨Z992,(R u109 Z2357 109),Z3684,(R (R (R Z7795 u64 64) u94 94) u128 128)⟩,⟨Z1431,Z2667,(R (R (R (R Z4840 u8 8) u27 27) u72 72) u91 91),Z1431⟩⟩,⟨⟨Z181,(R Z1939 u97 97),(R u90 Z2982 90),Z6112⟩,⟨(R u45 (R u14 Z622 14) 45),(R u107 Z2234 107),(R Z3258 u128 128),(R (R (R Z7237 u64 64) u88 88) u128 128)⟩,⟨Z1009,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3765,Z1009⟩,⟨(R (R u93 Z1515 93) u94 94),(R u113 Z2713 113),(R (R Z4894 u8 8) u72 72),(R (R u93 Z1515 93) u94 94)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z1989,(R u107 Z3028 107),(R (R (R Z6292 u16 16) u64 64) u128 128)⟩,⟨(R Z748 u16 16),(R u107 Z2273 107),Z3454,(R (R Z7362 u16 16) u94 94)⟩,⟨(R u23 Z1154 23),(R u49 Z2530 49),Z3873,(R u23 Z1154 23)⟩,⟨Z1625,(R u86 Z2773 86),(R (R Z5000 u27 27) u91 91),Z1625⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1772,(R Z2836 u87 87),Z5408⟩,⟨(R u90 Z499 90),(R u45 (R u43 Z2103 43) 45),(R u45 Z3108 45),Z6640⟩,⟨(R u90 (R u86 Z920 86) 90),(R u109 Z2327 109),Z3617,(R (R Z7596 u64 64) u128 128)⟩,⟨(R u90 Z1341 90),Z2626,(R (R Z4750 u8 8) u72 72),(R u90 Z1341 90)⟩⟩,⟨⟨(R u65 Z117 65),(R u104 Z1869 104),(R u113 Z2928 113),Z5956⟩,⟨(R Z587 u16 16),(R u43 Z2213 43),(R Z3184 u64 64),(R (R Z6805 u64 64) u128 128)⟩,⟨Z996,(R u109 Z2363 109),Z3712,Z996⟩,⟨(R u90 Z1451 90),Z2672,(R (R (R (R Z4844 u8 8) u27 27) u72 72) u91 91),(R u90 Z1451 90)⟩⟩,⟨⟨(R Z189 u72 72),Z1962,(R u90 Z2987 90),Z6128⟩,⟨(R u109 (R u93 Z663 93) 109),(R u43 Z2243 43),Z3263,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R Z1041 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3823,(R Z1041 u88 88)⟩,⟨(R u14 Z1535 14),(R u113 Z2720 113),(R (R Z4900 u8 8) u72 72),(R u14 Z1535 14)⟩⟩,⟨⟨Z318,(R u104 Z2028 104),(R u107 Z3042 107),Z6340⟩,⟨Z773,(R u107 Z2277 107),Z3465,(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1158 23),(R u113 Z2550 113),Z3878,(R u23 Z1158 23)⟩,⟨Z1636,Z2777,Z5056,Z1636⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1778 u97 97),Z2840,(R (R Z5686 u27 27) u91 91)⟩,⟨Z512,(R u109 (R u107 Z2141 107) 109),(R u109 (R u93 Z3141 93) 109),Z6692⟩,⟨(R (R Z960 u17 17) u27 27),(R u45 (R u14 Z2333 14) 45),Z3639,(R (R (R Z7672 u64 64) u88 88) u128 128)⟩,⟨(R u90 Z1349 90),Z2648,(R (R Z4781 u8 8) u72 72),(R u90 Z1349 90)⟩⟩,⟨⟨(R u65 Z128 65),(R u104 Z1880 104),Z2958,(R Z5984 u88 88)⟩,⟨Z593,(R u43 Z2222 43),(R (R Z3208 u94 94) u128 128),(R (R Z6868 u64 64) u128 128)⟩,⟨Z1001,(R u45 (R u43 Z2394 43) 45),Z3756,Z1001⟩,⟨(R u90 Z1455 90),Z2677,(R (R (R (R Z4848 u8 8) u27 27) u72 72) u91 91),(R u90 Z1455 90)⟩⟩,⟨⟨(R u1 Z195 1),(R u104 Z1972 104),(R u90 Z2992 90),(R Z6188 u88 88)⟩,⟨(R (R u14 Z692 14) u16 16),(R u43 Z2248 43),Z3359,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨(R u86 Z1131 86),(R u113 Z2512 113),Z3842,(R u86 Z1131 86)⟩,⟨(R u23 Z1581 23),Z2745,Z4943,(R u23 Z1581 23)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z2048,(R Z3073 u64 64),Z6372⟩,⟨Z810,(R u45 Z2309 45),Z3491,(R (R Z7410 u64 64) u128 128)⟩,⟨(R u23 Z1168 23),(R u113 Z2556 113),Z3883,(R u23 Z1168 23)⟩,⟨(R (R Z1651 u16 16) u64 64),Z2787,(R (R Z5252 u27 27) u91 91),(R (R Z1651 u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1677 u88 88) u94 94) u128 128),(R u23 Z2805 23),Z5301⟩,⟨Z455,(R u104 Z2089 104),(R Z3099 u128 128),(R Z6464 u88 88)⟩,⟨(R Z826 u78 78),(R u109 Z2315 109),Z3553,(R (R Z7452 u64 64) u128 128)⟩,⟨(R (R Z1227 u8 8) u22 22),(R u113 Z2602 113),(R (R Z4742 u8 8) u72 72),(R (R Z1227 u8 8) u22 22)⟩⟩,⟨⟨(R u65 Z68 65),(R u107 Z1815 107),(R Z2862 u64 64),(R (R Z5700 u27 27) u91 91)⟩,⟨(R u107 Z542 107),Z2178,(R u109 (R u93 Z3151 93) 109),(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨Z989,(R u45 (R u14 Z2338 14) 45),Z3675,(R (R (R Z7781 u64 64) u94 94) u128 128)⟩,⟨(R (R u90 Z1359 90) u94 94),Z2663,(R (R Z4797 u8 8) u72 72),(R (R u90 Z1359 90) u94 94)⟩⟩,⟨⟨(R Z164 u8 8),(R u109 Z1918 109),Z2973,Z6048⟩,⟨Z616,(R u107 Z2229 107),(R Z3234 u64 64),(R Z7065 u16 16)⟩,⟨Z1006,(R u109 (R u107 Z2421 107) 109),Z3762,Z1006⟩,⟨(R u93 Z1507 93),(R u49 Z2693 49),(R (R Z4886 u8 8) u72 72),(R u93 Z1507 93)⟩⟩,⟨⟨(R u65 Z233 65),(R u104 Z1982 104),(R u43 Z3007 43),(R (R Z6260 u16 16) u94 94)⟩,⟨Z724,(R u107 Z2270 107),Z3434,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128)⟩,⟨(R u23 Z1151 23),(R u49 Z2526 49),Z3863,(R u23 Z1151 23)⟩,⟨Z1608,Z2768,(R (R Z4996 u27 27) u91 91),Z1608⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1754 u33 33),Z2821,(R (R Z5360 u27 27) u91 91)⟩,⟨(R u14 Z477 14),(R u104 (R Z2099 u72 72) 104),(R Z3103 u128 128),(R (R Z6568 u64 64) u128 128)⟩,⟨(R (R (R Z904 u17 17) u22 22) u26 26),(R u109 Z2321 109),Z3614,Z7526⟩,⟨(R u90 Z1335 90),(R u113 Z2614 113),(R (R Z4747 u8 8) u72 72),(R u90 Z1335 90)⟩⟩,⟨⟨(R u1 Z91 1),Z1837,(R u104 Z2878 104),(R (R Z5706 u27 27) u91 91)⟩,⟨(R Z559 u91 91),Z2204,(R Z3180 u64 64),(R (R Z6792 u64 64) u128 128)⟩,⟨Z993,(R u109 Z2358 109),Z3688,Z993⟩,⟨Z1432,Z2669,(R (R (R (R Z4841 u8 8) u27 27) u72 72) u91 91),Z1432⟩⟩,⟨⟨Z183,Z1943,Z2984,Z6116⟩,⟨(R u109 Z657 109),(R u107 Z2238 107),(R Z3260 u128 128),(R (R Z7271 u64 64) u128 128)⟩,⟨Z1025,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3773,Z1025⟩,⟨(R (R u93 Z1516 93) u94 94),(R u113 Z2714 113),(R (R Z4896 u8 8) u72 72),(R (R u93 Z1516 93) u94 94)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z2017 u40 40),(R u107 Z3031 107),Z6296⟩,⟨(R Z749 u16 16),(R u107 Z2274 107),Z3460,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128)⟩,⟨(R u23 Z1155 23),(R u49 Z2531 49),Z3874,(R u23 Z1155 23)⟩,⟨Z1626,Z2774,(R (R Z5001 u27 27) u91 91),Z1626⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1774,(R Z2837 u87 87),Z5409⟩,⟨(R u90 Z501 90),(R u45 (R u43 Z2114 43) 45),(R u45 Z3117 45),Z6676⟩,⟨(R u86 Z922 86),(R u109 Z2328 109),Z3618,(R (R (R Z7604 u64 64) u94 94) u128 128)⟩,⟨(R u90 Z1343 90),Z2628,(R (R Z4768 u8 8) u72 72),(R u90 Z1343 90)⟩⟩,⟨⟨(R u65 Z118 65),(R u104 Z1870 104),Z2942,Z5960⟩,⟨(R Z588 u16 16),(R u43 Z2214 43),(R Z3205 u128 128),(R Z6824 u88 88)⟩,⟨Z998,(R Z2381 u78 78),Z3713,Z998⟩,⟨(R u90 Z1452 90),Z2674,(R (R (R (R Z4845 u8 8) u27 27) u72 72) u91 91),(R u90 Z1452 90)⟩⟩,⟨⟨(R Z190 u72 72),(R Z1964 u40 40),(R u90 Z2988 90),Z6140⟩,⟨(R u109 (R u93 Z664 93) 109),(R u43 Z2244 43),Z3321,(R (R Z7308 u16 16) u88 88)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R u113 Z2506 113),Z3829,(R u93 (R u86 Z1076 86) 93)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R u113 Z2726 113),(R (R Z4903 u8 8) u72 72),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩⟩,⟨⟨(R u23 Z320 23),(R u104 Z2032 104),(R Z3047 u91 91),(R (R Z6348 u64 64) u128 128)⟩,⟨Z774,(R u107 Z2278 107),Z3467,(R Z7399 u88 88)⟩,⟨(R u23 Z1161 23),(R u113 Z2551 113),Z3880,(R u23 Z1161 23)⟩,⟨(R (R Z1648 u16 16) u64 64),(R u86 Z2778 86),(R (R Z5196 u27 27) u91 91),(R (R Z1648 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1780 u97 97),Z2841,(R (R Z5693 u27 27) u91 91)⟩,⟨(R u43 Z519 43),Z2155,(R u109 Z3143 109),Z6696⟩,⟨(R (R (R Z983 u81 81) u87 87) u91 91),(R u45 Z2334 45),Z3654,(R (R (R Z7687 u64 64) u88 88) u128 128)⟩,⟨(R u90 Z1353 90),Z2651,(R (R Z4782 u8 8) u72 72),(R u90 Z1353 90)⟩⟩,⟨⟨Z139,(R u104 Z1882 104),Z2960,Z6016⟩,⟨Z602,(R u43 Z2223 43),(R Z3209 u94 94),(R (R Z7015 u64 64) u128 128)⟩,⟨Z1002,(R u45 (R u43 Z2395 43) 45),Z3758,Z1002⟩,⟨(R u93 Z1503 93),Z2679,(R (R Z4868 u8 8) u72 72),(R u93 Z1503 93)⟩⟩,⟨⟨(R u1 Z201 1),(R u104 Z1973 104),Z2993,Z6220⟩,⟨(R (R u14 Z693 14) u16 16),(R u43 Z2249 43),Z3375,(R (R Z7333 u16 16) u88 88)⟩,⟨(R (R (R u86 Z1142 86) u88 88) u94 94),(R u113 Z2515 113),Z3854,(R (R (R u86 Z1142 86) u88 88) u94 94)⟩,⟨Z1582,Z2748,Z4944,Z1582⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R u104 Z2077 104),(R Z3075 u64 64),Z6384⟩,⟨Z813,(R u45 Z2310 45),Z3495,(R Z7424 u88 88)⟩,⟨(R u23 Z1206 23),(R u113 Z2558 113),Z3884,(R u23 Z1206 23)⟩,⟨Z1657,Z2795,(R (R Z5253 u27 27) u91 91),Z1657⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1731,(R u23 Z2807 23),Z5312⟩,⟨Z459,(R u104 Z2092 104),(R Z3100 u128 128),(R Z6476 u88 88)⟩,⟨(R (R Z827 u72 72) u78 78),(R u109 Z2316 109),Z3601,(R Z7502 u88 88)⟩,⟨(R (R (R (R Z1275 u17 17) u26 26) u27 27) u29 29),(R u113 Z2603 113),(R (R Z4743 u8 8) u72 72),(R (R (R (R Z1275 u17 17) u26 26) u27 27) u29 29)⟩⟩,⟨⟨(R u65 Z70 65),(R u107 Z1818 107),(R (R Z2864 u40 40) u64 64),(R (R Z5701 u27 27) u91 91)⟩,⟨(R u107 Z545 107),Z2201,Z3158,Z6779⟩,⟨Z990,(R u45 (R u14 Z2339 14) 45),Z3680,(R (R (R Z7790 u64 64) u94 94) u128 128)⟩,⟨Z1413,Z2665,(R (R Z4798 u8 8) u72 72),Z1413⟩⟩,⟨⟨Z175,(R u109 Z1924 109),(R u90 Z2976 90),Z6092⟩,⟨Z617,(R u107 Z2230 107),(R Z3235 u64 64),(R (R (R Z7144 u64 64) u94 94) u128 128)⟩,⟨Z1007,Z2435,Z3763,Z1007⟩,⟨(R (R u93 Z1513 93) u94 94),(R u113 Z2708 113),(R (R Z4887 u8 8) u72 72),(R (R u93 Z1513 93) u94 94)⟩⟩,⟨⟨(R u65 Z239 65),(R u104 Z1985 104),(R u43 Z3011 43),(R Z6264 u16 16)⟩,⟨(R Z746 u16 16),(R u107 Z2271 107),Z3451,(R (R Z7353 u16 16) u94 94)⟩,⟨(R u23 Z1152 23),(R u49 Z2527 49),Z3866,(R u23 Z1152 23)⟩,⟨(R u93 Z1614 93),(R u86 Z2769 86),(R (R Z4997 u27 27) u91 91),(R u93 Z1614 93)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1768,Z2827,(R (R Z5362 u27 27) u91 91)⟩,⟨(R u90 Z488 90),(R u104 (R Z2100 u72 72) 104),(R Z3104 u128 128),(R (R (R Z6600 u64 64) u94 94) u128 128)⟩,⟨(R (R (R Z905 u17 17) u22 22) u26 26),(R u109 Z2324 109),Z3615,(R (R Z7530 u64 64) u128 128)⟩,⟨(R u90 Z1336 90),(R u113 Z2616 113),(R (R Z4748 u8 8) u72 72),(R u90 Z1336 90)⟩⟩,⟨⟨(R u65 Z115 65),Z1853,(R (R Z2888 u88 88) u128 128),(R (R Z5707 u27 27) u91 91)⟩,⟨Z565,Z2205,(R Z3181 u64 64),(R Z6794 u88 88)⟩,⟨Z994,(R u109 Z2360 109),Z3708,Z994⟩,⟨Z1433,Z2670,(R (R (R (R Z4842 u8 8) u27 27) u72 72) u91 91),Z1433⟩⟩,⟨⟨Z187,Z1949,(R u90 Z2985 90),Z6120⟩,⟨(R u109 Z659 109),(R u107 Z2240 107),(R Z3261 u128 128),(R (R Z7295 u16 16) u88 88)⟩,⟨(R Z1036 u88 88),(R u104 Z2479 104),Z3800,(R Z1036 u88 88)⟩,⟨(R (R u93 Z1517 93) u94 94),(R u113 Z2718 113),(R (R Z4898 u8 8) u72 72),(R (R u93 Z1517 93) u94 94)⟩⟩,⟨⟨(R u23 Z314 23),(R Z2020 u40 40),(R u107 Z3033 107),(R Z6304 u88 88)⟩,⟨Z750,(R u107 Z2275 107),Z3462,(R Z7375 u16 16)⟩,⟨(R u23 Z1156 23),(R u49 Z2532 49),Z3875,(R u23 Z1156 23)⟩,⟨Z1627,(R u86 Z2775 86),Z5024,Z1627⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1775,(R Z2838 u87 87),Z5411⟩,⟨(R u90 Z505 90),(R u109 (R u107 Z2129 107) 109),(R u45 Z3119 45),Z6680⟩,⟨(R u90 (R u86 Z926 86) 90),(R u45 Z2330 45),Z3619,(R Z7647 u88 88)⟩,⟨(R u90 Z1347 90),Z2645,(R (R (R (R Z4772 u8 8) u27 27) u72 72) u91 91),(R u90 Z1347 90)⟩⟩,⟨⟨(R u65 Z126 65),(R u104 Z1875 104),Z2946,Z5972⟩,⟨(R Z590 u16 16),(R u43 Z2217 43),(R (R Z3206 u94 94) u128 128),(R (R (R Z6828 u64 64) u88 88) u128 128)⟩,⟨Z999,(R u45 (R u43 Z2383 43) 45),Z3733,Z999⟩,⟨(R u90 Z1453 90),Z2675,(R (R (R (R Z4846 u8 8) u27 27) u72 72) u91 91),(R u90 Z1453 90)⟩⟩,⟨⟨(R Z192 u72 72),(R Z1965 u40 40),(R u90 Z2990 90),Z6160⟩,⟨(R u14 Z677 14),(R u43 Z2245 43),Z3325,(R (R Z7311 u16 16) u94 94)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R u113 Z2508 113),Z3830,(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1572,Z2734,(R (R Z4925 u27 27) u91 91),Z1572⟩⟩,⟨⟨Z344,Z2038,Z3052,Z6352⟩,⟨Z776,(R u45 Z2300 45),Z3488,Z7401⟩,⟨(R u23 Z1166 23),(R u113 Z2553 113),Z3881,(R u23 Z1166 23)⟩,⟨(R (R Z1649 u16 16) u64 64),(R u86 Z2780 86),Z5203,(R (R Z1649 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1781 u97 97),Z2847,(R (R Z5696 u27 27) u91 91)⟩,⟨(R u43 Z521 43),Z2175,(R u109 Z3145 109),(R (R Z6700 u64 64) u128 128)⟩,⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R u45 Z2335 45),Z3661,(R (R (R Z7740 u64 64) u94 94) u128 128)⟩,⟨(R (R u90 Z1354 90) u94 94),Z2659,(R (R Z4783 u8 8) u72 72),(R (R u90 Z1354 90) u94 94)⟩⟩,⟨⟨Z141,Z1890,Z2963,Z6020⟩,⟨Z612,(R u43 Z2224 43),(R (R Z3210 u94 94) u128 128),(R Z7054 u16 16)⟩,⟨Z1003,(R u109 (R u107 Z2409 107) 109),Z3759,Z1003⟩,⟨(R u93 Z1504 93),Z2680,(R (R Z4874 u8 8) u72 72),(R u93 Z1504 93)⟩⟩,⟨⟨(R u65 Z225 65),Z1975,Z2999,(R (R Z6232 u64 64) u128 128)⟩,⟨(R (R u14 Z694 14) u16 16),(R u43 Z2250 43),Z3378,(R (R (R Z7334 u16 16) u88 88) u94 94)⟩,⟨(R (R (R u86 Z1143 86) u88 88) u94 94),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3859,(R (R (R u86 Z1143 86) u88 88) u94 94)⟩,⟨(R u23 Z1592 23),(R Z2757 u22 22),Z4946,(R u23 Z1592 23)⟩⟩,⟨⟨(R Z352 u87 87),(R u104 Z2080 104),Z3076,(R (R Z6400 u64 64) u128 128)⟩,⟨Z822,(R u45 Z2311 45),Z3498,(R Z7429 u88 88)⟩,⟨(R u23 Z1208 23),Z2574,Z3885,(R u23 Z1208 23)⟩,⟨(R (R Z1672 u88 88) u94 94),(R u23 Z2796 23),(R (R Z5255 u27 27) u91 91),(R (R Z1672 u88 88) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12548 ok12548)
