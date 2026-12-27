import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s37255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089087) (lf 129753513033766) (lf 57349)) (node (lf 8191210140627843072142) (lf 139649520787582) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035271) (lf 15033171996) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 1004407181514620964) (lf 1990851) (lf 1990851))) (node (node (lf 9740205152083657170950) (lf 3162407) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15637881001) (lf 1135019269370642508) (lf 15637881001) (lf 15637881001)) (node (lf 114912858267791) (lf 139648580960286) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835670185) (lf 8707601867903835865096) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87420906365067) (lf 3260771) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416491669) (lf 16107307120) (lf 12416491669) (lf 12416491669)) (node (lf 8117540287063797563540) (lf 1117024660526923888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 110621361578709332567834702) (lf 10738581518) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893331) (lf 139651064135806) (lf 10268893331) (lf 10268893331)) (node (lf 1441187619047702584) (lf 136349643374616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 9298167925027583557696) (lf 1827019) (lf 1827019)) (node (lf 16443547861) (lf 12751994942) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 3227907) (lf 127555295051826) (lf 1335443)) (node (lf 8265006124671624741008) (lf 15033720928) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8560262142083443753096) (lf 954873077803057180) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 1004406083345154104) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460010125) (lf 10201727000) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 9372026940224896368670) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846282987) (lf 103363220307976) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956873) (lf 3457393) (lf 9731956873) (lf 9731956873)) (node (lf 66524279021593) (lf 1117002668415320136) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777863) (lf 138551887888456) (lf 1777863) (lf 1777863)) (node (lf 62129856913489) (lf 134149948997646) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929289) (lf 1144021517937393688) (lf 88520954929289) (lf 88520954929289)) (node (lf 1613893) (lf 7822338305145354944536) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 1004380791356112904) (lf 8389369941) (lf 8389369941)) (node (lf 66528440393785) (lf 1099008062188847212) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11074084997) (lf 3326221) (lf 114361826410556) (lf 11074084997)) (node (lf 15369314469) (lf 17046986878) (lf 15369314469) (lf 15369314469)) (node (lf 59928820162573) (lf 1144027563506122780) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 1062965523690389572) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403045515) (lf 3440973) (lf 10403045515) (lf 10403045515)) (node (lf 16174653609) (lf 113259361976348) (lf 16174653609) (lf 16174653609)) (node (lf 123709085556937) (lf 7379562412976084877352) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091627) (lf 936836692819181580) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1812127763) (lf 3195259) (lf 1812127763) (lf 1812127763)) (node (lf 16845791403) (lf 900803493189877784) (lf 16845791403) (lf 16845791403)) (node (lf 5973385241) (lf 136353669906516) (lf 5973385241) (lf 5973385241)) (node (lf 16175145169) (lf 130851816718356) (lf 16175145169) (lf 16175145169))) (node (node (lf 1946378259) (lf 131952334995484) (lf 1946378259) (lf 1946378259)) (node (lf 117111747289221) (lf 9372062965723380514840) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827023) (lf 1062965519932293132) (lf 1827023) (lf 1827023)) (node (lf 1121530463204868280) (lf 8781478931584518651940) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 11208302727) (lf 3440925) (lf 129755526299716) (lf 11208302727)) (node (lf 57727112241161) (lf 1116998271643877440) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 11544018974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807456308923179341512744) (lf 8707493781512778776584) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95117487743109) (lf 3359063) (lf 95117487743109) (lf 95117487743109)) (node (lf 1378164161560985618) (lf 1080956279210246184) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 696403) (lf 13825835086) (lf 696403) (lf 696403)) (node (lf 9298240007368016167084) (lf 8707745985290935238668) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182981046450943836164) (lf 10939924508) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123837) (lf 9371657641756916432920) (lf 16980123837) (lf 16980123837)) (node (lf 16711884953) (lf 9298059838636526469184) (lf 16711884953) (lf 16711884953)) (node (lf 13724936103172250566740) (lf 1062947379332612146) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10478164998020038606860) (lf 918823944785068062) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503777927) (lf 954855485616750620) (lf 15503777927) (lf 15503777927)) (node (lf 843877) (lf 14161182740) (lf 843877) (lf 843877)) (node (lf 2056427) (lf 130852890460196) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544365527102) (lf 7674728333653995716650) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 13087801408) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455598217) (lf 17046683676) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852597349) (lf 1004396186532397094) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499207) (lf 3359023) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342130965958639626) (lf 1135023667417153620) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125297862) (lf 7822284265248361283614) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150634525732254580904) (lf 6789149491433807593480) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124972175) (lf 3228009) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443220117) (lf 900825488254632000) (lf 16443220117) (lf 16443220117)) (node (lf 729159) (lf 116561118134336) (lf 729159) (lf 729159)) (node (lf 140203907735759) (lf 8560054940210190172174) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 10201096216) (lf 10671546503) (lf 10671546503)) (node (lf 175926223011896) (lf 7527136356769936703512) (lf 175926223011896) (lf 175926223011896)) (node (lf 2056403) (lf 8265096218100487585864) (lf 2056403) (lf 2056403)) (node (lf 8523817079) (lf 1098986071956291652) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 872488965) (lf 3350935) (lf 8560172056890246201400) (lf 872488965)) (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 99740291179273090748661770) (lf 1144024264971190300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 1071979319209607224) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 2886000655) (lf 954846693550620696) (lf 2886000655) (lf 2886000655)) (node (lf 12396716465226540220488) (lf 11544100904) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 15772246187) (lf 114358336749576) (lf 15772246187) (lf 15772246187))) (node (node (lf 14026940559) (lf 3277173) (lf 14026940559) (lf 14026940559)) (node (lf 12416524441) (lf 1080976070419546188) (lf 12416524441) (lf 12416524441)) (node (lf 2023635) (lf 131955086458956) (lf 2023635) (lf 2023635)) (node (lf 1657386792662171728) (lf 1062937482922655764) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 101715094446217) (lf 1335324) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734143692805) (lf 9150512885654113337368) (lf 46734143692805) (lf 46734143692805)) (node (lf 8389369885) (lf 1004407179635572744) (lf 8389369885) (lf 8389369885)) (node (lf 13872496543863466033208) (lf 16375873652) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 130854501072956) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 900825489529700416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114897932) (lf 1135023662652096540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 1062965524495695952) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3440975) (lf 13624500363) (lf 13624500363)) (node (lf 12953395345) (lf 139647641436188) (lf 12953395345) (lf 12953395345)) (node (lf 123709085556881) (lf 8265006128515753967656) (lf 123709085556881) (lf 123709085556881)) (node (lf 130307900154029) (lf 8560027917512914272268) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 1126004373065121946) (lf 1008889885857382424) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8120901705) (lf 136354475212896) (lf 8120901705) (lf 8120901705)) (node (lf 16846315699) (lf 1044925284241702948) (lf 16846315699) (lf 16846315699))) (node (node (lf 10404098780955983101962) (lf 138551552344092) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8412634141899923931268) (lf 900806791724777500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 1004392886386851854) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389615723) (lf 8707718976887310499876) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 127557308317776) (lf 13355835527)) (node (lf 57728185999369) (lf 1144021520621748288) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898083468) (lf 1080958479173025822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803303) (lf 747685508200841224) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 774698310208405636) (lf 3440987) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12685090995) (lf 112161729937484) (lf 12685090995) (lf 12685090995)) (node (lf 1990867) (lf 16644407416) (lf 1990867) (lf 1990867)) (node (lf 9298240007367613317292) (lf 114358605185036) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14295408787) (lf 1179683) (lf 14295408787) (lf 14295408787)) (node (lf 4362592287) (lf 900814493675225112) (lf 4362592287) (lf 4362592287)) (node (lf 761883) (lf 8855355995265201438784) (lf 761883) (lf 761883)) (node (lf 139104664576213) (lf 1044936279357980728) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777399830) (lf 13087604776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259986953) (lf 1409052) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 122607895838776) (lf 1892581) (lf 1892581)) (node (lf 68726792364093) (lf 8560118003799113007142) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1597573) (lf 140204578824383) (lf 8707800044979138199594) (lf 1597573)) (node (lf 106113677861009) (lf 13691543628) (lf 106113677861009) (lf 106113677861009)) (node (lf 128107668971721) (lf 954868679756480540) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 14161330214) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 3195197) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234469) (lf 1144037463741677664) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092016033906830) (lf 9371810767442782191646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315742795) (lf 8781397851398063046664) (lf 7315742795) (lf 7315742795))) (node (node (lf 927820697673220230) (lf 3244397) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098981675520901268) (lf 1080969473349779520) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 974931) (lf 138551351017536) (lf 974931) (lf 974931)) (node (lf 1144046262788374758) (lf 104463134605326) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10330428896601853558792) (lf 900827138058944536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526433) (lf 9150449835259330035736) (lf 12953526433) (lf 12953526433)) (node (lf 2056347) (lf 9371954912317672259668) (lf 2056347) (lf 2056347)) (node (lf 13798732086666477846630) (lf 1071971071261786192) (lf 13798732086666477846630) (lf 13798732086666477846630)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 114361557975096) (lf 1409392645)) (node (lf 1400995) (lf 16644333688) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 1080976068271767580) (lf 15772278987) (lf 15772278987)) (node (lf 7449944167) (lf 1098994320172548156) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3408201) (lf 1006739467) (lf 1006739467)) (node (lf 7449436175) (lf 1143997877900525592) (lf 7449436175) (lf 7449436175)) (node (lf 132505178595533) (lf 112161460944936) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722712141) (lf 8781713103371979554824) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 114909770817677) (lf 3375481) (lf 114909770817677) (lf 114909770817677)) (node (lf 136902151184553) (lf 1117024658647875696) (lf 136902151184553) (lf 136902151184553)) (node (lf 2023623) (lf 116562057658446) (lf 2023623) (lf 2023623)) (node (lf 132507192107217) (lf 7010609506107596963860) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6789122479188201341064) (lf 109964249595932) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681115943859833552900) (lf 8855392002071987912728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 14161084424) (lf 14832804045) (lf 14832804045)) (node (lf 136905641238713) (lf 7674593222366639472676) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7231862348606289805445) (lf 3408153) (lf 127556100358206) (lf 7231862348606289805445)) (node (lf 1035920284480454790) (lf 918841539252813888) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323589) (lf 1144037459110920220) (lf 130306155323589) (lf 130306155323589)) (node (lf 57731273269289) (lf 15570985064) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 9887797112474035109892) (lf 3211601) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105564660367504) (lf 864777999537930270) (lf 105564660367504) (lf 105564660367504)) (node (lf 132505178546321) (lf 7600959370658021179432) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104396091597) (lf 7674611223571009454092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723839311901) (lf 1143997876691763224) (lf 68723839311901) (lf 68723839311901)) (node (lf 14564368585) (lf 138554572243056) (lf 14564368585) (lf 14564368585)) (node (lf 66528306159701) (lf 828753601639153702) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269907) (lf 107213927727134) (lf 1269907) (lf 1269907)) (node (lf 5302198343) (lf 1008893184392282140) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457315920) (lf 1004407180038225934) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114833147) (lf 8707800041680603316260) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1122313) (lf 3490079) (lf 130855843250256) (lf 1122313)) (node (lf 11342766217) (lf 954873085252239432) (lf 11342766217) (lf 11342766217)) (node (lf 61028197523471) (lf 109961766567966) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905372803301) (lf 1062937482117349384) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918828891447050372) (lf 3408225) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685041813) (lf 138550009004156) (lf 12685041813) (lf 12685041813)) (node (lf 102762974726248130400632900) (lf 1117002670294368328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523751535) (lf 8781713105571002810380) (lf 8523751535) (lf 8523751535))) (node (node (lf 14295408773) (lf 105564056191040) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 1144008873553674264) (lf 12953575583) (lf 12953575583)) (node (lf 614427) (lf 8265069192104676802624) (lf 614427) (lf 614427)) (node (lf 139104933028053) (lf 936852087324147772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88521357615247) (lf 1597612) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874249) (lf 123156845821980) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876131) (lf 116011631378500) (lf 1876131) (lf 1876131)) (node (lf 14020088513050138345532) (lf 8781496947082539794470) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597575) (lf 1148555359906676926) (lf 130853293113386) (lf 1597575)) (node (lf 864779649745617040) (lf 14228414548) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7969930299079227113608) (lf 1135012667535654940) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 1044957720505810986) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111941) (lf 3408193) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125901) (lf 1144052856904466556) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434573) (lf 9298113863140357341214) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040960235) (lf 8560117987306438590472) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 3285391) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 918844284810657864) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 116561655005256) (lf 581655) (lf 581655)) (node (lf 1144045712696983758) (lf 8707908115977032499214) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573028832560988168) (lf 927831143637172248) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 614467) (lf 8265042148516679974936) (lf 614467) (lf 614467)) (node (lf 6510321741) (lf 9372081019704308629600) (lf 6510321741) (lf 6510321741)) (node (lf 17114783987) (lf 1071984265401319528) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 9002866895261339729980) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 16912769148) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710789) (lf 954876376337989660) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 14966816828) (lf 16040927463) (lf 16040927463))) (node (node (lf 1812062219) (lf 3539273) (lf 1812062219) (lf 1812062219)) (node (lf 7449600015) (lf 1179676) (lf 7449600015) (lf 7449600015)) (node (lf 114912858284177) (lf 131952670539816) (lf 114912858284177) (lf 114912858284177)) (node (lf 110016824881924623630630988) (lf 8559928838321111941132) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14026940553) (lf 3473785) (lf 14026940553) (lf 14026940553)) (node (lf 12819259563) (lf 1144052853481914492) (lf 12819259563) (lf 12819259563)) (node (lf 1777753) (lf 138552290541646) (lf 1777753) (lf 1777753)) (node (lf 16175194321) (lf 8707800032884510294036) (lf 16175194321) (lf 16175194321))) (node (node (lf 7969822190145161576584) (lf 116559171977244) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125908377215173) (lf 9298167903037351002136) (lf 125908377215173) (lf 125908377215173)) (node (lf 778319) (lf 1004403881369075724) (lf 778319) (lf 778319)) (node (lf 1121531563521933496) (lf 91270471270436) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1543626759) (lf 3522841) (lf 8707800059272789360708) (lf 1543626759)) (node (lf 22542605918217) (lf 1008911880586788928) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 1144052852273938460) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129453998121) (lf 15973736558) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1207006483456303108) (lf 3424597) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 131954281611408) (lf 864783497096069160) (lf 131954281611408) (lf 131954281611408)) (node (lf 8855378520966094717072) (lf 9298167911833444024360) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104127590573) (lf 8707691942095406694412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46730922074117) (lf 3473791) (lf 46730922074117) (lf 46730922074117)) (node (lf 16980123837) (lf 8264852997332330070040) (lf 16980123837) (lf 16980123837)) (node (lf 16711950553) (lf 139654889193596) (lf 16711950553) (lf 16711950553)) (node (lf 66528306045013) (lf 11141382182) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 33537050976269) (lf 13087522846) (lf 33537050976269) (lf 33537050976269)) (node (lf 15503794375) (lf 864783491727163420) (lf 15503794375) (lf 15503794375)) (node (lf 8302034753247350751392) (lf 116009215361044) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17114816755) (lf 8781695104366632828964) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 134155988795496) (lf 40134926082057)) (node (lf 11342749833) (lf 927853686511222860) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929432590) (lf 123155906297886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 128108474212521) (lf 6272631650169745866760) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080497671) (lf 3514795) (lf 2080497671) (lf 2080497671)) (node (lf 16443138197) (lf 13691387980) (lf 16443138197) (lf 16443138197)) (node (lf 119311307415701) (lf 1080980470345105492) (lf 119311307415701) (lf 119311307415701)) (node (lf 7449960527) (lf 882793497424855054) (lf 7449960527) (lf 7449960527))) (node (node (lf 2080579607) (lf 123158389719136) (lf 2080579607) (lf 2080579607)) (node (lf 139650863194270) (lf 113259898847256) (lf 139650863194270) (lf 139650863194270)) (node (lf 1810643) (lf 8855392024062220468288) (lf 1810643) (lf 1810643)) (node (lf 16712114389) (lf 12617777212) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014031999119) (lf 123156846370912) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135754527523827993837576) (lf 13422362652) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892515) (lf 1826976) (lf 1892515) (lf 1892515)) (node (lf 1139548161054572732) (lf 8781587019075087368230) (lf 1139548161054572732) (lf 1139548161054572732)))))) (node (node (node (node (node (lf 90117) (lf 69827243729007) (lf 130853024677926) (lf 90117)) (node (lf 8191210140077751713934) (lf 12885426211) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147913) (lf 16107044892) (lf 128106595147913) (lf 128106595147913)) (node (lf 8929278100447367282850) (lf 1071979317867429924) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152083657170948) (lf 3162411) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15637749897) (lf 1144026468625399884) (lf 15637749897) (lf 15637749897)) (node (lf 131405666967695) (lf 7379562407478526738462) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150666052579048063176) (lf 8781388844198808289288) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113809185431691) (lf 3309923) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443187365) (lf 16644178040) (lf 16443187365) (lf 16443187365)) (node (lf 9003002018649834406036) (lf 109964048269376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735787) (lf 8560027918612425900046) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671562903) (lf 734173610880778264) (lf 10671562903) (lf 10671562903)) (node (lf 1441187619047702584) (lf 138548666662936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056415) (lf 9371954901322555981888) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 936856485370658884) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1597587) (lf 3260675) (lf 103366441533496) (lf 1597587)) (node (lf 1008911880453030032) (lf 15033172035) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663051) (lf 1008916274136809500) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1004407182856798264) (lf 16443613413) (lf 16443613413))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739076749) (lf 900803498022076440) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 9298275992726942973982) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943819) (lf 8707718961494147710984) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 3482023) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526441) (lf 1135017066924834888) (lf 12953526441) (lf 12953526441)) (node (lf 2023641) (lf 139651399532616) (lf 2023641) (lf 2023641)) (node (lf 62129722695761) (lf 882793497827508244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715631349911) (lf 89620801110044) (lf 101715631349911) (lf 101715631349911)) (node (lf 46734412161093) (lf 8265060162915189489688) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 1004392885984198664) (lf 6241820701) (lf 6241820701)) (node (lf 66528306077753) (lf 15839002732) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 8781695117560772362300) (lf 13221568645)) (node (lf 11611185285) (lf 17046683715) (lf 11611185285) (lf 11611185285)) (node (lf 59928551661581) (lf 1008922871206674460) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 1098994320709419076) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3457357) (lf 11476787339) (lf 11476787339)) (node (lf 12953428113) (lf 123154966773788) (lf 12953428113) (lf 12953428113)) (node (lf 132505178579145) (lf 7527136365566029725736) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057873069) (lf 1044923083876270092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855787295240175770) (lf 918817891967795224) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510288969) (lf 138552693194836) (lf 6510288969) (lf 6510288969)) (node (lf 7852679219) (lf 747687708834709540) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946378251) (lf 131954482479132) (lf 1946378251) (lf 1946378251)) (node (lf 125908377182341) (lf 9372080980121890029592) (lf 125908377182341) (lf 125908377182341)) (node (lf 2089183) (lf 1098994316951322636) (lf 2089183) (lf 2089183)) (node (lf 2056315) (lf 101166076067876) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3473693) (lf 130855037943876) (lf 13355786375)) (node (lf 31338833158153) (lf 1135012670153392192) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707800064226900869260) (lf 864785697058848798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751456828358694338600) (lf 720654014831771656) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112709673787525) (lf 3424599) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466515) (lf 1134999474738790440) (lf 1466515) (lf 1466515)) (node (lf 679955) (lf 14228488276) (lf 679955) (lf 679955)) (node (lf 8855504637150434525356) (lf 107761535320076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981046451145187332) (lf 9664225308) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 139101174472877) (lf 92369177608216) (lf 139101174472877) (lf 139101174472877)) (node (lf 9150593986187708924056) (lf 7600977398250670227520) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 139104933028083) (lf 11946688562) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478164998020038557708) (lf 918841536971112478) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8486430125394151096454) (lf 1080956277062172700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876645) (lf 122606553661476) (lf 876645) (lf 876645)) (node (lf 2072701) (lf 134151425392676) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1106053) (lf 14093884494345342271550) (lf 8560172049193664806954) (lf 1106053)) (node (lf 106113677910161) (lf 13423108168) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107668906181) (lf 900825483422728220) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 1004406082137194534) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325703) (lf 3457327) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234443) (lf 1144030866671910996) (lf 11611234443) (lf 11611234443)) (node (lf 8191291231262545068174) (lf 8265006123018195828766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579047833768) (lf 6936723444023752441864) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124955783) (lf 3309929) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443023509) (lf 918839886764146752) (lf 16443023509) (lf 16443023509)) (node (lf 974937) (lf 123158187999296) (lf 974937) (lf 974937)) (node (lf 140203773485263) (lf 8781415869095107444750) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 711652314142883974) (lf 13087473688) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953575609) (lf 7600923333064909127704) (lf 12953575609) (lf 12953575609)) (node (lf 1728667) (lf 9298167931624653324364) (lf 1728667) (lf 1728667)) (node (lf 8121147495) (lf 13154648132) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 8707746009480191049784) (lf 1409359877)) (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (node (lf 13893214411) (lf 927853678659469340) (lf 13893214411) (lf 13893214411)) (node (lf 16443547813) (lf 14966784056) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399558) (lf 3260741) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7449436199) (lf 1080947483117223960) (lf 7449436199) (lf 7449436199)) (node (lf 12396716473473078755400) (lf 1116987276863143976) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9224444023324234301610) (lf 8707908112678497615880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940489) (lf 3211639) (lf 9731940489) (lf 9731940489)) (node (lf 16711622825) (lf 1080977169931173966) (lf 16711622825) (lf 16711622825)) (node (lf 1728663) (lf 136353133035596) (lf 1728663) (lf 1728663)) (node (lf 1657386792662138960) (lf 1098966279941685268) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 101715631349897) (lf 548892) (lf 101715631349897) (lf 101715631349897)) (node (lf 46734412128261) (lf 9298086838244058185752) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305045) (lf 1004417075240370184) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543862660726840) (lf 6272640672762163413028) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 11074183301) (lf 3227925) (lf 134153036005436) (lf 11074183301)) (node (lf 92370185240710) (lf 900825483422752832) (lf 92370185240710) (lf 92370185240710)) (node (lf 114912724082885) (lf 1144030862041055260) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 14966980688) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817449) (lf 756691608480841758) (lf 16174817449) (lf 16174817449)) (node (lf 132505178579089) (lf 8855301938875533361192) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104396091621) (lf 8707601870102859120652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126003272882405530) (lf 1080947480969052184) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 5973286937) (lf 138553498501216) (lf 5973286937) (lf 5973286937)) (node (lf 9224480056519836713138) (lf 1062939682751217700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579283) (lf 139648916504604) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 918821190502694940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 1004393985898496014) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833459) (lf 104464611000356) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 8781713142954398154832) (lf 11208417415)) (node (lf 11342766245) (lf 918844280247222307) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 1116987276192055326) (lf 1695823) (lf 1695823)) (node (lf 136904835915977) (lf 828750301493657608) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918813498284261508) (lf 3490139) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416606373) (lf 113261241565262) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 16912842876) (lf 1728659) (lf 1728659)) (node (lf 1957999) (lf 8707908114877520871436) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 1335440) (lf 10268876933) (lf 10268876933)) (node (lf 8523358271) (lf 954857689203769368) (lf 8523358271) (lf 8523358271)) (node (lf 1007699) (lf 9298077853035035983936) (lf 1007699) (lf 1007699)) (node (lf 16980549875) (lf 1071957877122252856) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399822) (lf 900827139132686376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874309) (lf 112161729380380) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925349) (lf 116011094507580) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675347548) (lf 8781478932684030279718) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 140204310388927) (lf 8781587021274110623786) (lf 1138823)) (node (lf 123705863905425) (lf 13691805772) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107132035209) (lf 1008911876090232860) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693605) (lf 14966636582) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454789) (lf 3244349) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234445) (lf 1135039060579942512) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 7822320294045380313118) (lf 1712209) (lf 1712209)) (node (lf 7315742763) (lf 91268592222216) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394321764490) (lf 3309933) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1098979476094877844) (lf 1116998270368809024) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 679959) (lf 139650862661696) (lf 679959) (lf 679959)) (node (lf 1080995317913796814) (lf 8560226076996030562318) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330573011789929414664) (lf 918817891967852568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 869299194305118368) (lf 9298023787849274884120) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9224371956932425629850) (lf 9372026969911710318676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130803) (lf 1098992669026058320) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 127555697705016) (lf 2483134469)) (node (lf 1466531) (lf 16643981379) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 1117004865827602460) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 12617146428) (lf 7047274535) (lf 7047274535))) (node (node (lf 1812045835) (lf 3424585) (lf 1812045835) (lf 1812045835)) (node (lf 4228177935) (lf 86871082516508) (lf 4228177935) (lf 4228177935)) (node (lf 114912858316945) (lf 113260972589096) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727060930661) (lf 129751499767816) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184537) (lf 1135039057157390448) (lf 136902151184537) (lf 136902151184537)) (node (lf 1630359) (lf 123159127523406) (lf 1630359) (lf 1630359)) (node (lf 16175194349) (lf 103364025614356) (lf 16175194349) (lf 16175194349))) (node (node (lf 7969714099905612644488) (lf 112161125400604) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747322053) (lf 9150539907251877609496) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 14966390792) (lf 16980353237) (lf 16980353237)) (node (lf 136905641107641) (lf 8560036937906308562980) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1105927) (lf 3424537) (lf 129755123646526) (lf 1105927)) (node (lf 126455045701766) (lf 927847087293972544) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724033677) (lf 1135039055815114780) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 15571083368) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1207006482449645572) (lf 3244369) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131954281644200) (lf 918821195066474526) (lf 131954281644200) (lf 131954281644200)) (node (lf 132506252353681) (lf 8855337967672552390696) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104396091565) (lf 8560054939110678544396) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (node (lf 173731159212093) (lf 774706007527112728) (lf 173731159212093) (lf 173731159212093)) (node (lf 16711885013) (lf 139654083887216) (lf 16711885013) (lf 16711885013)) (node (lf 68727329415253) (lf 846768000148668454) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269899) (lf 10603487262) (lf 1269899) (lf 1269899)) (node (lf 6912860231) (lf 1134993975837704220) (lf 6912860231) (lf 6912860231)) (node (lf 123709890896033) (lf 1044957718626762766) (lf 123709890896033) (lf 123709890896033)) (node (lf 16980599027) (lf 8781587017975575740452) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 22541666164743) (lf 3522847) (lf 134154378182736) (lf 22541666164743)) (node (lf 15637749927) (lf 1080973874818842696) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465414) (lf 112160789856286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506789388489) (lf 1098966279136378888) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891648401540) (lf 3440993) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443220147) (lf 139649520631934) (lf 16443220147) (lf 16443220147)) (node (lf 102762089264516544363790356) (lf 1008918478260535372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211023) (lf 129751768203276) (lf 7584211023) (lf 7584211023))) (node (node (lf 954846693886673028) (lf 107215269789760) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114341567) (lf 105563317338136) (lf 17114341567) (lf 17114341567)) (node (lf 1007643) (lf 8855365002464456196160) (lf 1007643) (lf 1007643)) (node (lf 16980582645) (lf 1044938478381236284) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282391) (lf 109962706837576) (lf 105014166282391) (lf 105014166282391)) (node (lf 99135754527527676485877828) (lf 131952938975260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 129756533358700) (lf 1925351) (lf 1925351)) (node (lf 14020088509751603462204) (lf 103365233573926) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1204363) (lf 1148553160883421374) (lf 134151828045866) (lf 1204363)) (node (lf 1008894837821472912) (lf 14227767363) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560226109437932765320) (lf 1144019866924613660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 1071979318270083114) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001391241) (lf 3440961) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611185293) (lf 83572547616792) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412361) (lf 9371900839435329765406) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846266603) (lf 8781478916191355863048) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992845) (lf 3375473) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737953443865) (lf 927851484065415240) (lf 35737953443865) (lf 35737953443865)) (node (lf 974871) (lf 123158724870216) (lf 974871) (lf 974871)) (node (lf 1974385) (lf 8781713106670514438158) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560971784) (lf 1080971123154092056) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1614019) (lf 8855337958876459368472) (lf 1614019) (lf 1614019)) (node (lf 8389402717) (lf 9298276037806919712880) (lf 8389402717) (lf 8389402717)) (node (lf 17114783975) (lf 1099005863165591656) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 104466221613116) (lf 4630814725)) (node (lf 1315106069256880132) (lf 16912449603) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928551710733) (lf 1008919572671741980) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577798375) (lf 1044957721847988286) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3162443) (lf 2885804043) (lf 2885804043)) (node (lf 1360147564766511142) (lf 105562780467228) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 132506252353743) (lf 136350717116456) (lf 132506252353743) (lf 132506252353743)) (node (lf 13429788193594314408036) (lf 8707529812508821061644) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14027071633) (lf 3506553) (lf 14027071633) (lf 14027071633)) (node (lf 12819194011) (lf 711652306021744664) (lf 12819194011) (lf 12819194011)) (node (lf 6510288981) (lf 139651802185806) (lf 6510288981) (lf 6510288981)) (node (lf 132507057856721) (lf 9003056024455457079316) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161560200) (lf 116561319460892) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117111478853765) (lf 9371954879332323426328) (lf 117111478853765) (lf 117111478853765)) (node (lf 1040479) (lf 950362884863918092) (lf 1040479) (lf 1040479)) (node (lf 1121531563521802424) (lf 8560054952304818077732) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2617368583) (lf 3293467) (lf 8781587035567761784900) (lf 2617368583)) (node (lf 57727112241189) (lf 1008913531800387648) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 92369580261406) (lf 130306960629957) (lf 130306960629957)) (node (lf 66527500509225) (lf 16376291444) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95117487743115) (lf 3473749) (lf 95117487743115) (lf 95117487743115)) (node (lf 1080969475229286544) (lf 900812294115098664) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 8855446076609906966672) (lf 12886310976) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 130307497500845) (lf 103363488743436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190509573) (lf 3506559) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548461) (lf 8855148807692109463576) (lf 1548461) (lf 1548461)) (node (lf 15101272217) (lf 7527172407557188288576) (lf 15101272217) (lf 15101272217)) (node (lf 68727329300565) (lf 846770199171924010) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10478020865789331144716) (lf 864780749256523806) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490512007) (lf 900812289282998300) (lf 13490512007) (lf 13490512007)) (node (lf 1013431976714764448) (lf 950362885400789012) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17114816747) (lf 127554355527716) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740061028098481635332) (lf 3260709) (lf 130857722298476) (lf 9740061028098481635332)) (node (lf 15637749925) (lf 954875284275494988) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 131951999451166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803273) (lf 6789140484234552836104) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43432789794823) (lf 3539297) (lf 43432789794823) (lf 43432789794823)) (node (lf 12685090981) (lf 13825605710) (lf 12685090981) (lf 12685090981)) (node (lf 121510330671253) (lf 1117009267364134996) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523735143) (lf 1044923084010487822) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910023) (lf 131954482741360) (lf 1677910023) (lf 1677910023)) (node (lf 1581121) (lf 116558433779736) (lf 1581121) (lf 1581121)) (node (lf 1810635) (lf 9298113881832055013440) (lf 1810635) (lf 1810635)) (node (lf 139104664461525) (lf 936853186835775550) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191075032088930599054) (lf 123158389948512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 13690830876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 1004393987374891044) (lf 1990891) (lf 1990891)) (node (lf 1139548160517701820) (lf 114360350015526) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902529118) (lf 134151559610406) (lf 90119)) (node (lf 88521357598865) (lf 12886237248) (lf 88521357598865) (lf 88521357598865)) (node (lf 119311039013061) (lf 16643981340) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876069) (lf 14161313828) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3244331) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 1008922877850550356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 131405532717199) (lf 7527136360068471586846) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150666052579048063144) (lf 90169080578056) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443187349) (lf 16912613500) (lf 16443187349) (lf 16443187349)) (node (lf 9002984002601856041108) (lf 112163071557696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735783) (lf 8707601871202370748430) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 10200834072) (lf 10268893319) (lf 10268893319)) (node (lf 175926223028284) (lf 139648178307096) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826971) (lf 9298239982621621616704) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 1044942876427747396) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 104465953177656) (lf 7158066364012550996100)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 1080973869248479260) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 1004417078461595704) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 918817896531591192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 9372062969021915398174) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943787) (lf 7674728314962298044424) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805715087) (lf 3506545) (lf 10805715087) (lf 10805715087)) (node (lf 12953526425) (lf 1144024266179592264) (lf 12953526425) (lf 12953526425)) (node (lf 1777815) (lf 116561923440716) (lf 1777815) (lf 1777815)) (node (lf 13577312605488510992464) (lf 936836693356052500) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 101715094462601) (lf 13087637532) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530505183301) (lf 8855355973274968883224) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389369933) (lf 1004393985495842824) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466164312) (lf 1099009161700474990) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000375941) (lf 3424531) (lf 127555966140476) (lf 10000375941)) (node (lf 15369347237) (lf 17047249022) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947140) (lf 1080980466318344220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 14161576004) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 16174817453) (lf 131951059927068) (lf 16174817453) (lf 16174817453)) (node (lf 114912724066449) (lf 7600923341861002149928) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104127639757) (lf 1071944681640542220) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065187498) (lf 927825091356753944) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8120967257) (lf 139652204838996) (lf 8120967257) (lf 8120967257)) (node (lf 16443662515) (lf 828752502127525924) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595987) (lf 136350381572124) (lf 2080595987) (lf 2080595987)) (node (lf 8412670172896167502018) (lf 10603446300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 14966423564) (lf 1826975) (lf 1826975)) (node (lf 8523849851) (lf 8560136017098110894116) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 8707908152260916215888) (lf 10134610055)) (node (lf 57728185999397) (lf 1135014321366990912) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132620) (lf 900814494077878302) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751488355205487591464) (lf 8707502788712033533960) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 112711552868493) (lf 3359067) (lf 112711552868493) (lf 112711552868493)) (node (lf 1990835) (lf 1144006673993547816) (lf 1990835) (lf 1990835)) (node (lf 1745107) (lf 15033794656) (lf 1745107) (lf 1745107)) (node (lf 9298240007368015970476) (lf 8560226075896518934540) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268876947) (lf 13087408156) (lf 10268876947) (lf 10268876947)) (node (lf 16980091053) (lf 7084306412609045069848) (lf 16980091053) (lf 16980091053)) (node (lf 761931) (lf 7822338327135587500096) (lf 761931) (lf 761931)) (node (lf 136905641320661) (lf 846777895753318456) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1302559) (lf 927831144039825438) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 1134999473395925020) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 122606687879206) (lf 942187) (lf 942187)) (node (lf 68727732084797) (lf 8560054953404329705510) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 1138821) (lf 115457101795695841518534718) (lf 8707746001783609655338) (lf 1138821)) (node (lf 123705863954577) (lf 13423370312) (lf 123705863954577) (lf 123705863954577)) (node (lf 119310502109321) (lf 918839882200645660) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 1004407181648838694) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370119) (lf 3162419) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772000427) (lf 1080987068958376032) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297806) (lf 8855301933377975222302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150666052578913616040) (lf 8560036922513145774088) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 711647915559436422) (lf 3342697) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 846777896962130068) (lf 927847086018904128) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 729111) (lf 131954281152576) (lf 729111) (lf 729111)) (node (lf 140203773452495) (lf 101164599672846) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1253401) (lf 878307490654584856) (lf 1253401) (lf 1253401)) (node (lf 12953575585) (lf 7822284261949826400280) (lf 12953575585) (lf 12953575585)) (node (lf 2056395) (lf 9298167932724164952142) (lf 2056395) (lf 2056395)) (node (lf 8523800691) (lf 1044949473497514064) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 8560226100085774745656) (lf 2483101701)) (node (lf 1351843) (lf 16107724912) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 954875276826345500) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 950367286131720252) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399556) (lf 3293509) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228210703) (lf 1116976280136253464) (lf 4228210703) (lf 4228210703)) (node (lf 114912858317001) (lf 105564391079976) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941613) (lf 8781695088973470040072) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 1135020365459718222) (lf 16711622809) (lf 16711622809)) (node (lf 1827015) (lf 138552156323916) (lf 1827015) (lf 1827015)) (node (lf 1657386792527921232) (lf 10738630676) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 119309428072601) (lf 1597468) (lf 119309428072601) (lf 119309428072601)) (node (lf 97926681079912863791333380) (lf 9371873814539030609944) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 1062972116733624328) (lf 15101305037) (lf 15101305037)) (node (lf 13872496542763149099064) (lf 6789149506826970382372) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 8707800055974254477374) (lf 13221666949)) (node (lf 126455112851618) (lf 900827140743299136) (lf 126455112851618) (lf 126455112851618)) (node (lf 130305886871749) (lf 1080987063388209180) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642343) (lf 1062977070374420584) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3490127) (lf 1155085) (lf 1155085)) (node (lf 16174620817) (lf 94568604368926) (lf 16174620817) (lf 16174620817)) (node (lf 132506252353737) (lf 9371810772940340330536) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823949) (lf 8560036924712169029644) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 1126004372394033306) (lf 1116976278524887064) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8120901657) (lf 139653010145376) (lf 8120901657) (lf 8120901657)) (node (lf 2007157) (lf 1071946882005975076) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 139651063988252) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172895966150788) (lf 927828389891653660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348696) (lf 1004396184921784334) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523833451) (lf 8560172045895129923620) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13356032135) (lf 3440927) (lf 9003074071839315427408) (lf 13356032135)) (node (lf 101716168335525) (lf 918844288233209928) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028331806735) (lf 1135001674701570078) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835915945) (lf 846764700003172360) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416606357) (lf 131952939237488) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 17047060606) (lf 1744981) (lf 1744981)) (node (lf 7584211051) (lf 8781695091172493295628) (lf 7584211051) (lf 7584211051))) (node (node (lf 117108257235077) (lf 1179715) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956063) (lf 1008900884732313624) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 9371864829330008408128) (lf 679963) (lf 679963)) (node (lf 16443662549) (lf 12349341752) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777367054) (lf 1080971124227833896) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 113261241024540) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 116011228725310) (lf 1990885) (lf 1990885)) (node (lf 14020088513050675347516) (lf 101166210285606) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204359) (lf 1148555360443678942) (lf 8781695107665167712298) (lf 1204359)) (node (lf 123708011454617) (lf 13826023502) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107668906121) (lf 1080969471201902620) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564549) (lf 1004403883382341674) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499205) (lf 3350935) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906218155) (lf 1144046259834699888) (lf 15906218155) (lf 15906218155)) (node (lf 44535523156041) (lf 9298059819944828796958) (lf 44535523156041) (lf 44535523156041)) (node (lf 8255299691) (lf 8560054936911655288840) (lf 8255299691) (lf 8255299691))) (node (node (lf 927828394321764486) (lf 3342701) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098981675118133396) (lf 1135012668878323776) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 778263) (lf 112163608428616) (lf 778263) (lf 778263)) (node (lf 1144046262788374734) (lf 8781587005880947834894) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10330573028832560988180) (lf 918823944382414872) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 565315) (lf 9371810764144247308312) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 9372062998708729348180) (lf 1810525) (lf 1810525)) (node (lf 17114800375) (lf 13959954512) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 129754720993336) (lf 4630618117)) (node (lf 1351717) (lf 16644595832) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 1135019264605519900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986864231) (lf 14161510460) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885787659) (lf 3457353) (lf 2885787659) (lf 2885787659)) (node (lf 7449600039) (lf 92368640737308) (lf 7449600039) (lf 7449600039)) (node (lf 123709085573321) (lf 116559507521576) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722662989) (lf 130851011411976) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10805715081) (lf 3424633) (lf 10805715081) (lf 10805715081)) (node (lf 136901614182553) (lf 1144046256412147824) (lf 136901614182553) (lf 136901614182553)) (node (lf 2023575) (lf 131955220676686) (lf 2023575) (lf 2023575)) (node (lf 132507192074449) (lf 8707745989688981749780) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969822190145161576596) (lf 112163272884252) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125907840344261) (lf 8855446045267516456984) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353229) (lf 950340894631034892) (lf 16980353229) (lf 16980353229)) (node (lf 136904835801273) (lf 8707610890496253411364) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1006706695) (lf 3473689) (lf 130854635290686) (lf 1006706695)) (node (lf 1384489) (lf 954868685058244672) (lf 1384489) (lf 1384489)) (node (lf 130306960662733) (lf 1144046255204073500) (lf 130306960662733) (lf 130306960662733)) (node (lf 66528037642313) (lf 15839420524) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1207006483456303114) (lf 3375445) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 131952939434128) (lf 1134993977180651550) (lf 131952939434128) (lf 131952939434128)) (node (lf 8855446076609906966728) (lf 9371846801737359360040) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057627309) (lf 7231952416195958210572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15944596496389) (lf 3408255) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581245) (lf 86871619387416) (lf 1581245) (lf 1581245)) (node (lf 14564368537) (lf 138555109113976) (lf 14564368537) (lf 14564368537)) (node (lf 68727597867109) (lf 1044926383753330726) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 33537051025429) (lf 10940039198) (lf 33537051025429) (lf 33537051025429)) (node (lf 5302181895) (lf 1144001175226662940) (lf 5302181895) (lf 5302181895)) (node (lf 123709622460577) (lf 1071979316391034894) (lf 123709622460577) (lf 123709622460577)) (node (lf 16980599019) (lf 114360215797796) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 22541666164741) (lf 3178789) (lf 129757942218856) (lf 22541666164741)) (node (lf 128105521160359) (lf 1135017070347386952) (lf 128105521160359) (lf 128105521160359)) (node (lf 100948774286038799349235726) (lf 113260301500446) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136904835899593) (lf 10738532360) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3473761) (lf 1171471) (lf 1171471)) (node (lf 12013838485) (lf 12886081600) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632852) (lf 1080977171810222158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438324303) (lf 130851279847436) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 109964250185800) (lf 1237015) (lf 1237015)) (node (lf 140200686117023) (lf 109961363914776) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 9298086860234290741312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641205973) (lf 1062952876890751036) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 105014166282383) (lf 113261241720910) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135164195684672269221896) (lf 139649520484380) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990887) (lf 130856850292846) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703836) (lf 8707718977986822127654) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 103366038880306) (lf 1335435)) (node (lf 1008911880453079192) (lf 14228676692) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560262138234951729288) (lf 918844280247222300) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 14161362986) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187435657) (lf 3473729) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906218149) (lf 711652313672171544) (lf 15906218149) (lf 15906218149)) (node (lf 62127843434569) (lf 9371954882630858309662) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956877) (lf 3408241) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023593) (lf 1008916277358231624) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511432038938879508502) (lf 131954818023496) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129856946281) (lf 129751902421006) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954929301) (lf 1134996726496591896) (lf 88520954929301) (lf 88520954929301)) (node (lf 1630403) (lf 9298059816646293913624) (lf 1630403) (lf 1630403)) (node (lf 6510321693) (lf 9372081032898448162936) (lf 6510321693) (lf 6510321693)) (node (lf 1144050661371822310) (lf 15570567272) (lf 1144050661371822310) (lf 1144050661371822310)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 7674728343549600366652) (lf 9463472261)) (node (lf 11611218085) (lf 16913031292) (lf 11611218085) (lf 11611218085)) (node (lf 59928820162629) (lf 1080977167783411740) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 14966833214) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3375437) (lf 9597722763) (lf 9597722763)) (node (lf 12953428137) (lf 109960827043868) (lf 12953428137) (lf 12953428137)) (node (lf 123709085573265) (lf 138549740404776) (lf 123709085573265) (lf 123709085573265)) (node (lf 13429734148749317144652) (lf 846764700271607820) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845889707) (lf 10200776728) (lf 16845889707) (lf 16845889707)) (node (lf 5973385289) (lf 123159530176596) (lf 5973385289) (lf 5973385289)) (node (lf 16175177961) (lf 127553281785876) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269787) (lf 123156241842204) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 9372026936926361485336) (lf 125907571875973) (lf 125907571875973)) (node (lf 778271) (lf 950367282910494732) (lf 778271) (lf 778271)) (node (lf 9187586568371679461560) (lf 6936804524210208047140) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 114362363281476) (lf 9597689991)) (node (lf 31338833174537) (lf 1080969474624847936) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886822541) (lf 7084306415907579953182) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487820872) (lf 16376389748) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112709673787531) (lf 3490133) (lf 112709673787531) (lf 112709673787531)) (node (lf 168228701880338) (lf 918826692624613416) (lf 168228701880338) (lf 168228701880338)) (node (lf 8855446076609906933904) (lf 13423181896) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 139104127393965) (lf 104463000387596) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2072765) (lf 9150296712871999160344) (lf 2072765) (lf 2072765)) (node (lf 16711885001) (lf 7822320312737077985344) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250681444) (lf 11409817642) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10478164980977407000588) (lf 900809546275553310) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503843527) (lf 918826688060915740) (lf 15503843527) (lf 15503843527)) (node (lf 1013431976714698912) (lf 1062965520469164052) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2089211) (lf 8781713118765142343716) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9740205152082650513412) (lf 3309861) (lf 134156257230956) (lf 9740205152082650513412)) (node (lf 128104447385737) (lf 1008918479804039244) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300559) (lf 136350046027806) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803241) (lf 6936714436824497684488) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301854223) (lf 3162467) (lf 5301854223) (lf 5301854223)) (node (lf 12685090965) (lf 14228258900) (lf 12685090965) (lf 12685090965)) (node (lf 134704470204565) (lf 1144030865128407124) (lf 134704470204565) (lf 134704470204565)) (node (lf 7449927759) (lf 1062937482520002574) (lf 7449927759) (lf 7449927759))) (node (node (lf 2080563219) (lf 138549405024380) (lf 2080563219) (lf 2080563219)) (node (lf 35738356260921) (lf 123155503644696) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056413) (lf 9371900858127027437632) (lf 2056413) (lf 2056413)) (node (lf 16980549861) (lf 1062953976402378814) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140627843104918) (lf 131954482970736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485861384) (lf 13825064988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 1004403882979688484) (lf 1925315) (lf 1925315)) (node (lf 9335178535360133824700) (lf 8781695105466144456742) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 155659) (lf 14093884496544902398014) (lf 103365502009386) (lf 155659)) (node (lf 106113677910169) (lf 12885450816) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035269) (lf 16912449564) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315726437) (lf 14966620196) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454791) (lf 3309867) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 1080980471888609364) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 7600923336363444011038) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855486620552901755048) (lf 6272640657369000624136) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113809185431687) (lf 3211625) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443220133) (lf 17046831230) (lf 16443220133) (lf 16443220133)) (node (lf 9003002017000365523092) (lf 113262583201856) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192058063) (lf 7674611224670521081870) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546515) (lf 10939990040) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 7379562404179991855128) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728715) (lf 8855355999663247949896) (lf 1728715) (lf 1728715)) (node (lf 8121147507) (lf 1071964474192019524) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1089541) (lf 3326211) (lf 7674728341350577111096) (lf 1089541)) (node (lf 319523) (lf 16107044899) (lf 319523) (lf 319523)) (node (lf 7181279307) (lf 1135017065582231580) (lf 7181279307) (lf 7181279307)) (node (lf 15906676901) (lf 1062972119954849848) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228210727) (lf 927825095786348568) (lf 4228210727) (lf 4228210727)) (node (lf 62128917192777) (lf 9372080983420424912926) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846250155) (lf 8560226073697495678984) (lf 16846250155) (lf 16846250155))) (node (node (lf 114909770817679) (lf 3178869) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711688377) (lf 927853683088670796) (lf 16711688377) (lf 16711688377)) (node (lf 1728711) (lf 123158993305676) (lf 1728711) (lf 1728711)) (node (lf 1657386792662171752) (lf 1044923084413141012) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 88520954912905) (lf 286748) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042054213) (lf 8855364980474223640600) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241755165) (lf 1004396184519131144) (lf 6241755165) (lf 6241755165)) (node (lf 13872496543863466164280) (lf 15973220462) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11074117765) (lf 3178773) (lf 129754989428796) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 900825483422728227) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947084) (lf 1117009263874179100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 1044957723055947856) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3408207) (lf 11476885643) (lf 11476885643)) (node (lf 16174653585) (lf 138548129792028) (lf 16174653585) (lf 16174653585)) (node (lf 132506252353741) (lf 7822284270745919422504) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127639725) (lf 10738565132) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065187482) (lf 954846689523630104) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510288921) (lf 131956428636256) (lf 6510288921) (lf 6510288921)) (node (lf 16577880243) (lf 846766900637040676) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080595979) (lf 138549404860444) (lf 2080595979) (lf 2080595979)) (node (lf 7822338331541218279556) (lf 864777994168942620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 122606285078542) (lf 1843297) (lf 1843297)) (node (lf 8389615731) (lf 103365099356196) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 8781695128555888640080) (lf 11208351879)) (node (lf 57727112224777) (lf 1144019869408149568) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854107422429315212) (lf 954857689606422558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751488355205353373736) (lf 738678308946083848) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112711552835717) (lf 3391835) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 1409168) (lf 16308920467) (lf 16308920467)) (node (lf 1728707) (lf 16107536496) (lf 1728707) (lf 1728707)) (node (lf 9298226494919463764140) (lf 8781587004781436207116) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235091) (lf 107213659177000) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 11543969816) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 8265060184905422045248) (lf 1007709) (lf 1007709)) (node (lf 16712114419) (lf 936849888300892216) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960965571011592206) (lf 1144021518340046878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 1144006672784883740) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 122606956314666) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 6936804525309719674918) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1335429) (lf 140204578889919) (lf 8560226092389193351210) (lf 1335429)) (node (lf 123708011454623) (lf 13690830883) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595131529) (lf 927847081589604380) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852630117) (lf 1071979318001647654) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111943) (lf 3309875) (lf 110512261111943) (lf 110512261111943)) (node (lf 1053936882281627786) (lf 1135030264486920288) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125265038) (lf 9298023791147809767454) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976939) (lf 8707610875103090622472) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600770206283894702214) (lf 3178861) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098981675520901284) (lf 1008911879311720512) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 680007) (lf 136352327729216) (lf 680007) (lf 680007)) (node (lf 9372026984762366017742) (lf 103363622961166) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 31337759285257) (lf 900809545872900120) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559201) (lf 8265006119719660945432) (lf 12953559201) (lf 12953559201)) (node (lf 1663131) (lf 9150593983432754987092) (lf 1663131) (lf 1663131)) (node (lf 8523800679) (lf 1062963872007028816) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 8707800052675719594040) (lf 4630585349)) (node (lf 1368227) (lf 16643981347) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 1008918473160097820) (lf 13758980235) (lf 13758980235)) (node (lf 9003074085041038983332) (lf 1062965523153518652) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 7449600043) (lf 1134990678645768216) (lf 7449600043) (lf 7449600043)) (node (lf 123709085573325) (lf 109962437656616) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727060930667) (lf 127552476479496) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10805715085) (lf 3277175) (lf 10805715085) (lf 10805715085)) (node (lf 106115288604825) (lf 1135030261064368224) (lf 106115288604825) (lf 106115288604825)) (node (lf 2023647) (lf 139651667968076) (lf 2023647) (lf 2023647)) (node (lf 132507192107241) (lf 8707628896098669903892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007049) (lf 107215269134364) (lf 119309428007049) (lf 119309428007049)) (node (lf 97926681115941660810297348) (lf 8265096191712208519192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980386013) (lf 1071979315988381704) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 6936723459416915230756) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 8781587032269226901566) (lf 13221798021)) (node (lf 1035920284480454790) (lf 918839888039215168) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 1135030259721961500) (lf 121510062301381) (lf 121510062301381)) (node (lf 66527500755017) (lf 1071984269629177960) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1206980094170578948) (lf 3539279) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16174817425) (lf 10604380190) (lf 16174817425) (lf 16174817425)) (node (lf 123709085524113) (lf 7527172394363048755240) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057823917) (lf 8707610877302113878028) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944596496403) (lf 3539325) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548349) (lf 1134990677302804504) (lf 1548349) (lf 1548349)) (node (lf 15101272277) (lf 136355548954736) (lf 15101272277) (lf 15101272277)) (node (lf 68727597867123) (lf 11007164452) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1302683) (lf 756694358199435294) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 954849988058529820) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 1004403881503293454) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 13946306041455445950570) (lf 8560226089090658467876) (lf 13946306041455445950570) (lf 13946306041455445950570)))) (node (node (node (lf 7305658333200028598407) (lf 3473695) (lf 129756331606096) (lf 7305658333200028598407)) (node (lf 12416524455) (lf 927851487487967304) (lf 12416524455) (lf 12416524455)) (node (lf 61028197556239) (lf 105563719991326) (lf 61028197556239) (lf 61028197556239)) (node (lf 128108608430249) (lf 1044923083607834632) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828891648401546) (lf 3375457) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443187379) (lf 136350985748600) (lf 16443187379) (lf 16443187379)) (node (lf 64327135043605) (lf 1080973873275338824) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574799) (lf 127552744914956) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295441557) (lf 1597584) (lf 14295441557) (lf 14295441557)) (node (lf 8523341855) (lf 1116987275789402136) (lf 8523341855) (lf 8523341855)) (node (lf 1007691) (lf 7822347334334842257472) (lf 1007691) (lf 1007691)) (node (lf 139104933028069) (lf 882808891795603516) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86441664369572064459407374) (lf 1409187) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259970569) (lf 116559775957020) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 122608298491966) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675216444) (lf 8560136018197622521894) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335431) (lf 1148555360443547838) (lf 127554758180906) (lf 1335431)) (node (lf 123708011454609) (lf 14227767331) (lf 123708011454609) (lf 123708011454609)) (node (lf 8560262142083443769540) (lf 1116998268757737500) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 1004407181917274154) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325701) (lf 3375425) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119232770189) (lf 1135043456478969976) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 7822347315643144585246) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449960491) (lf 6936804508817045258248) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 3162479) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675520786580) (lf 1144019868133081152) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 974919) (lf 113263120072776) (lf 974919) (lf 974919)) (node (lf 1144046262788341966) (lf 114358739402766) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 84628054252196339615170568) (lf 918841536568459288) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 581699) (lf 7822320290746845429784) (lf 581699) (lf 581699)) (node (lf 6510321749) (lf 9372081013107238862932) (lf 6510321749) (lf 6510321749)) (node (lf 16712130791) (lf 1062977066146562152) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 7231979464182001549372) (lf 2483200005)) (node (lf 1315073083908046852) (lf 16912449571) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1679437) (lf 1144026463994478620) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 12617244732) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033271307) (lf 3490121) (lf 5033271307) (lf 5033271307)) (node (lf 7449403407) (lf 11543904284) (lf 7449403407) (lf 7449403407)) (node (lf 132505178595529) (lf 123156577386536) (lf 132505178595529) (lf 132505178595529)) (node (lf 68727060930637) (lf 134149546344456) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114909770817673) (lf 3449251) (lf 114909770817673) (lf 114909770817673)) (node (lf 1116998273120665752) (lf 1135043455203901560) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 9076798002143725928598) (lf 136353267253326) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16175194345) (lf 9002893894868871446548) (lf 16175194345) (lf 16175194345))) (node (node (lf 7969822186296669536392) (lf 113260637044764) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 112713432342661) (lf 9150593950447406153752) (lf 112713432342661) (lf 112713432342661)) (node (lf 794719) (lf 116009215295500) (lf 794719) (lf 794719)) (node (lf 1121531563521933528) (lf 8781397866791225835556) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 8560226106682844512324) (lf 2617319431)) (node (lf 31338833174565) (lf 954870336271843392) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301325) (lf 1135043453861691420) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642281) (lf 15839518828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797112474035109892) (lf 3391829) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131954281644176) (lf 11275468840) (lf 131954281644176) (lf 131954281644176)) (node (lf 8265082710607389065360) (lf 8855355982071061905448) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104127590605) (lf 7674674273965792755724) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559213) (lf 7084261376612771282968) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 139654620758136) (lf 15101272265) (lf 15101272265)) (node (lf 68727597867093) (lf 1071947981517602854) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537051025421) (lf 10603749406) (lf 33537051025421) (lf 33537051025421)) (node (lf 13893181639) (lf 11274616860) (lf 13893181639) (lf 13893181639)) (node (lf 1013431976714764496) (lf 14966439950) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2072827) (lf 8707908128071660404772) (lf 2072827) (lf 2072827)))) (node (node (node (lf 40134925950981) (lf 3195173) (lf 130857453863016) (lf 40134925950981)) (node (lf 12416524453) (lf 1144024269602144328) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465358) (lf 116558836432926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835899561) (lf 6125057697579801018376) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2080497675) (lf 3490145) (lf 2080497675) (lf 2080497675)) (node (lf 16443138213) (lf 13422952520) (lf 16443138213) (lf 16443138213)) (node (lf 134704738771141) (lf 1008922876307046484) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523735147) (lf 81373390077966) (lf 8523735147) (lf 8523735147))) (node (node (lf 1677910035) (lf 112163273441356) (lf 1677910035) (lf 1677910035)) (node (lf 17114325151) (lf 112160387203096) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 9371873836529263165504) (lf 1827037) (lf 1827037)) (node (lf 16712114405) (lf 1098981673909780540) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 116561320181844) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754491495030974873608) (lf 12885426204) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1892547) (lf 1728672) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703804) (lf 8560226090190170095654) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597579) (lf 3162371) (lf 8707746006181656166450) (lf 1597579)) (node (lf 1008911880453079184) (lf 15033172003) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262142083443769480) (lf 927851479636181020) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 14966669354) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218125) (lf 94568201715736) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192783) (lf 9298239963929923944478) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726059) (lf 8560136001704948105224) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417992841) (lf 3441009) (lf 88520417992841) (lf 88520417992841)) (node (lf 66524816023577) (lf 1080973871396290632) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777875) (lf 136352864600136) (lf 1777875) (lf 1777875)) (node (lf 62129856946257) (lf 130851414065166) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84122774184073) (lf 1135014318682636312) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 9371846792941266337816) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 1004379691844468744) (lf 6241820749) (lf 6241820749)) (node (lf 2039929) (lf 1071986464424575084) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 107764756545596) (lf 10000343173)) (node (lf 125905692598437) (lf 17046683683) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388872717) (lf 1135020364117164060) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 950373883738456132) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3391821) (lf 11476770955) (lf 11476770955)) (node (lf 11611218065) (lf 112159850332188) (lf 11611218065) (lf 11611218065)) (node (lf 132505178595473) (lf 139649252048936) (lf 132505178595473) (lf 132505178595473)) (node (lf 13429788191944845590604) (lf 855771899526365196) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 12013887643) (lf 864774695634042904) (lf 12013887643) (lf 12013887643)) (node (lf 8120901717) (lf 131955623329876) (lf 8120901717) (lf 8120901717)) (node (lf 16175177937) (lf 129752305074196) (lf 16175177937) (lf 16175177937))) (node (node (lf 2080612379) (lf 123158389325852) (lf 2080612379) (lf 2080612379)) (node (lf 125908377247941) (lf 9298275989428408090648) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 1044957718492545036) (lf 1843423) (lf 1843423)) (node (lf 1121531562716496056) (lf 8560118002699601379364) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 8781713136357328388164) (lf 10134560903)) (node (lf 57728185999399) (lf 1080971125838446656) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 8855193846986918133790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205487820840) (lf 8559919828922833928200) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112711552835723) (lf 3539285) (lf 112711552835723) (lf 112711552835723)) (node (lf 168232929878050) (lf 927833891879370792) (lf 168232929878050) (lf 168232929878050)) (node (lf 8855446076609772716176) (lf 13691617356) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9298240007368016167116) (lf 8560172032700990390284) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10182981044251920580612) (lf 107212585435160) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091053) (lf 9297870665461944008728) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 8855337980866691924032) (lf 14564270233) (lf 14564270233)) (node (lf 13724918087124272316500) (lf 846774597218435122) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10478164998020038606868) (lf 900827138461597726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13893165191) (lf 927833887449874460) (lf 13893165191) (lf 13893165191)) (node (lf 1013431976446263456) (lf 1098994317488193556) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2056435) (lf 129753378816036) (lf 2056435) (lf 2056435)))) (node (node (node (lf 79791760605869319544422404) (lf 3326245) (lf 134156391448686) (lf 79791760605869319544422404)) (node (lf 12416524425) (lf 1080976073842098252) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967751) (lf 138549069316126) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789159081) (lf 8560027915313891016712) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593097067773902854) (lf 3195235) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16443220153) (lf 15033565280) (lf 16443220153) (lf 16443220153)) (node (lf 9003002018649834406084) (lf 1080987067414872160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735119) (lf 1071944681774759950) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080563207) (lf 138551552508028) (lf 2080563207) (lf 2080563207)) (node (lf 1441187619047702584) (lf 131951596797976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810587) (lf 8855446067257749012544) (lf 1810587) (lf 1810587)) (node (lf 16980549845) (lf 1071961175657136190) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104910) (lf 136352529481848) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 14227767324) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 1004406082002976804) (lf 1925283) (lf 1925283)) (node (lf 1139544861982818492) (lf 127554489745446) (lf 1139544861982818492) (lf 1139544861982818492)))))))
set_option maxRecDepth 524288 in
private def p37255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23dc8e081e8a253139489451f7a32a05e447d81e910e7228c43951f58b5a13242ec51f38b3a151c8ca819523e323cc429c93710a547be35b907ca3db1e5c3c98602a3d7254c8bc5161a2c207a28f4c35d0ff1479e2d791e58fae1fe28f1c897113e254c47c886911ee07a42b485cca2bb45744a851e18b860dd40fe8591102d46ce8d98868a3bf120c38947d98fb61f6430151a589d21f643a550ed89ca43b2438c871234a0e128eec5c30fba0ddc40e51db8212122a8ecc4e50b62140a8ebc4e50a0547561d984fea3a712cc2158460a3a3225c1c251cf8c361b828e6c4e509fd472e47c88f6a39316d489bc6990e5e44da8e3c85f10a1455e0df817922ae07a28e2d091032902b60c483db0a6d02ae055800b0159470e2d787f8a2d719c48b550b18c72186c85851c18a1a17328dfc9070cc546f63b387770c0546ee0ab917189c245c28dcc3511ef146de38187050c0546d62b081b4a36316ec8d851b392a623ba8bcc5bb22f146c62e688ef12a645e6434895122f1462e2dd918aa35f23e446e84f4a2f716a48bd51938b7e464a8d6c1cd020207ea8bfc54109c245fa8d5d08323530e0c8d3c8f7234b23e444f51a38aba19ec3df51a191de467e4a98950a33b1f5c8cdc5b50da21fea8ccc35122b1465e4779082a2f70db48bd51958a8e17328c9c5530b56176a8c8c807231f25444a98897070546363788808a317166c8ac9181128e142c4a488f10b9945ce2df9172a3130f5c20f51879292251a8b7c3fd1163235c4a488b086671584199916e91b324dc46c51858b46460e270853b09ea199c84151818b761f148ac8807128e25244aa517f89ea06548bec8d7129221428bdc5bb0f8a45644a3894910d625548bcc1e90a36201a8bbc7dd0f2a45d62e18373102d45ce2ac9166a2e313d446c893710c2077a8b7c207030606d28b6c6391029428e8518946a2d71e542e186690c061f6c38188148edf1d8c3b78602a2d323e4438485f9292217a8b3c5af0bb5459629a87baa2c723dc47c893aa2c30e0c8afc86922bb254c44b515b8b861e5440b51598f8a1fba8abc1df10d245564a9885ca2a7060c84246e98b7e1ba28a8c795229f1de48a6c5530f7508e601d8238a29716c41d98500a2930c7c2a68198a28f02fc86c46498c92191c29b51458d4a1c42128c22f0c9209428a1c5ff0be601841275141927644fe47c8856a27b223443a513b8c361a1289cc61d0d0944de30d86e2a26b047407440f38c461fe2077c0ef001a03ca234c6450d4a11a412951338e7a186c31f82730d0944c634c82a4a25f18fc1398914a193148429190c8a25b18e4388512b84660932894c5ab0a05449e2ae86810f794496061828e915b23b44565123910221d2890c38b05b1446638e9118a23f0f6c012511d816a035a88dc39509de0eba88cc68f0d75445e05880cea22b13bc0af51138e361b7a888c71b0d09443e30e8686a1631cbc343425180da09423e0c04d21611ee63dc85230f8124264968908a21b074c0e880249077250c41d481f903e0022885c1d1068d44260fc810c87630e5430a84ef0761441e22d844d0b254416423888d927e223242cc199105b20b442c47ff8b1a11923fbc7f70afa1ffa1e6c39b0799440e31c8686925318e434248ab915624644944883910624fc452491580ce093a414c8291229220649f8880a203243c35e50ff873a01a4243864307c543f636f90fb8d361a742c950f98d321c42873c26b045a43e412385e90bd6439a87cc00b001a093c2f9828ea1ef1a7c14750f5827e0b72879d0eb107143c61cd804f0c5a0f22877c39b009e18b41e550ed8aa61412875c93f110543a634f86e2a1cf093c234c013051d118e234857b08c5439606b90e3922620fe476883ea1c320f4454c92d1151437e116804f0c5a091a86ec91110f324b443c50db8c2600dc11d50d98d4a0a3a374c5ab0a9e1762372c6e50bd61ba286bc95310d1045631287f48227044c0098114964f435c59384a3092a2caa86bcb27163e126458d50d5863a0c7c5b14cf186422dca593cb271652127458c4cab9956196467850d38d0609ec30d82a4a1a303242c950cf8e8a18743c150cd8f121eac865c387126a24dc44d50c98b7e175440a858d0911431e49188b4a18b16fc2ab84cf0bb11a3600c800b0c520f2a345c68d0bd21a2a861c5bf09ca153c29b50c18b7e15642ed50bf81d616b410f50998b82426285ec0bf052603a285dc40b07fe14da85cc6a50e251a9e353828ea16f0d2c85ac7e10fbe180a859d08d040610860e6802488371084290841aa1630e6c27e8629079942be35186a10b2542b62af81b6a157157c0dc466791e219964a488d68bc3199c2f08664a153073406550a783ba236449b8860a14b217c851c94911e123362e18537101e164a415c82b119942862ab85bf096a425c2bd85d6a137155c25a83d7212e426c20f84310c7219fc388509f82de06da28ac51b0a2a201a84ec5c107ae10ac256848aa13716fc25a909987ae123a84bc3d70b7e12d424550958fba2062849c5bf098216b42eb47178fae1ff238ac7170be61c52848c86912a6213a847c56103710d1640381bb90e223e44ad41b1837614940d84343868a16441a1508d830e072c101508b8c3a1a0a844c6c50dae180a843c6c70db2180a842c1cf03f9420e2db853b0b2e1732840c2250471) (ReplayFast.packedGroup 6 0x46362dd918ca36346c4286850b0689476e3b9832d0f7133ee2df820d241d2dc62e283d70972476a5b7c55524e52146071802489e7138427945038a0616bc0cd885105a52da609d821890a332a466d92a716de214428185af0b7e07943eb92b10a46153c5b4835d0ff21fec3a68b710e6620525b8cb71249233f25b4c50310a207942d792a72562153c29c92211952336c5b787d716d24a6467d4b6986da4334926865b16d14ac62df85db0bae4abe269821896df0c7418d8b6e99f72dbc9248cfaa48316f492048698b7a0e1c44b889b12a624dc434893503d24ab628d87aaa557217c44c52a98d32488a953c5030ab616fc2d785db04262b9a677c6570cb633ba951c3d107f547e639691c9926a45c649b891ea123084c86245038a063392635c55323f1140e2818c6b212214ec2a38b6b0b66066a848c85119b6140c8b881bf18d632a43b987d719da456c1b391c90aba16f466e8b6700f20c6c0bc9091033147263eb87950b8620543db835d033647243fb517186da4a345b345038a06339247bc5a322e1140e63588f70a761dcc2b0850319c523de635885119b623dc654529d8ee61eea941c7bf0c7a14da47bc5610ee61f5c1ae832d0a06338c47b8ced24ff1e543dd48f78b3a16f44f789f124fe339c2e688f3126e22cc47b88f9124a23bc4a9895110d206fc1b681e903d605d428c851b01ea202c37586ef19c21704941929d0a62123c248857b0ffa1ab43968ae70cb212e466e529d93de27c493f8ce70f7a192c94e52838926129c941529d8b821cb435687fd0af216d429b8cdf07ae3374936c3a307e531ae6358ce4a49b0db43c4831d0b7a05e4936924c904b0024476882498d731ac674528d8b3a06fc8fbc5bd23ed49ce3bf8502a1b308c486c51af82f20652635c85119b632a418e8c6986d249c2633c72f0fed31960a681de98c713840a684f496a714cc0d94851a4e616bc0cd8850959b431c42a48dd8f561bbc946893890a349cc94e8acd24e64a7463585af25462d4c2a68c6319520c743eb885118d2195c1ae87f90e9a1dfc3d68c67127613842d18157235d235e47c88dc90a315342d785bf0fae48842698c650bae01e42a78c6709c2168c0ab819110a2252446b929909e94a963458f9ca54716fc2ad85db04262b32950cead1d06096c74848c592a6231294fc36b19d94a7694e820d05a14a762d785bf05a6177426982d0a52b16ec3c49294a1ef08c487b529b8b5e066e3eb877323d106460cd850d03214a663a691e8a52f16bc91cc5bf041248e294ac6f10e56202c8cf891aa4e70d7493952938ae6159c0ef5291832a214c44d51f989ca47e28eac4e523a9452e272914aa51f23ec4508388a51b1cac490c923124145962929164a51716d436887f4a5131e5c33487b6a4eb14dc3db867b07c549ce939927518c149c62db9270a4eb336c3eb8377039e0d1c1a492750fae456c6745275a4ea1f5c1bb915b066e32a418e81cf1eda088c2e188170a6a049410152758466170c0e783770306080c061828f0d4a4252939cced24e6336c93a8c60a50f23dc47c889f250b0dac1c35281865a1dcc93fc7f724fe1eea8fcc77123f149d69408ce50b8a32a4942831b24ea2d9a942d2870b762d9c1b59284a50f17148a9820505a14a069408ce4a42f150490b5281839e32a49408319063633a44f789f116ce158493d82d08a0713942d98502a4f7060c2e2820503f606e40da810124f54a061b385bb25022d9c942d1a723294a061b3928105a14a0e84c8cdca503060c2ce85c5040a07ec08485bb19c21bfc1c38897113e254c47c895111ee202c28585cca4ff1b2c36091eca4fb16d43fd527b82ca48b2939cced24e6336a93cc31d070d49ce1b59272a4ef01c420f526d92a649b293ad153040a2b9a939c5bb19520c741c3889f11f223dc9098ce4a4e3469c909526f863a49b644b83869117248c445526b8b6a1ff2143c2870695424684881e8a4d3055c0ef526782f249961b491618b7a4582931c4e50a0549863c487c524970dac8c849478f52492c4a3525fa30e22621a2c5bb068949762a685a909c2055c3ab84f524b748bc3d451918b76464292cc74d0ff1490e27081572485495e0b88169004949562d987fca4a710ac2c952518b1e119a927c16b004948462db859b0f8a4842926c86912a207a42b98806a497252449952498b46055c0bc917e868b0d140f4521b8b86486a923c57d0afe0d1a922c4e124871d5c27a524183d2457c1c3523f8b7e48e291ec6550d6e3e5a91dc483022548e62ad85daa46f45741c2523586d20e0a919c09d215548c62df920ea45f1994499522d81220214012522b8f124602914c4e1074613c2913c9330f5148968cf893091c3254c470851ca4471e643cd8602a34f469c1c352218b7e13342ab85d69143228c450521f92b2232e49188caa43b055c3ab917ea4371f4440b52198efe16cc3fc521782ae065290ac3250361484e2a2859d0b99484640391a10b99483e26985dca41b17141bb90848a0705bc281520b8a9219543d552098b760dbc8c645c98a86129c2e4520789d2164a902c63f0d0d37d638a8df4a40712fc24752018b5a131c2eb51e586b247928bcc519032545560ef915522f147ee2e291faa3ff072c01251fd8a5e14d48fdc371210947e62d98502a32b16748ca51c1912e227c4a988f910d2)) (q (ReplayFast.packedGroup 6 0x55c8539242a6b70dbc946535982f206fc0f35357839e080a9aac5970eae420c333c66709e14d4e2ce85cd037e4d4647790d703cd47ce2d891f2a69f199447885cca69b0e8c27984451186236a9a5c4f30cca23c42e548b58b3e0e8c45a84f2a6931bcc9a3c4730e4a20ae4158924a68b061c01253438f124d063e28806a67f073c0fd533da5261fba99dc5470ba14ce62ae8681266f4be420e533592961fba999c629079148be91784f0a66310ac244532f8b5e1772996c6f308f1489e2a087570b4213d48bf86650a36489a995c5590bbd4ca62128474a64f183484053258b96199c27a5323830e052a990d0af0e254c7e3bf91cca63b141c8788316a6371f4440c4825904a238a98cd2c5262f45a44ad93158de2202a989c5570bad4c4630f83c8a61f1c7423952ad90a623ac2a692ad242d4c362a68157248645f40c95305a60a1e92985c5ab0a9e175a984c6b70e494c0e32a83fca60323ac980930307421d342835307903e211a982c51707e54c0e32a87aca6034adc475865507e6145c3d552ff8e124bf63e88814a5f7109423952eb8b3a4baa97cc5310f794bde4628472a5df154c3dc91cd23ae19dc97752f5a39a475c0b883c8a5e715bc3f852f18a621efa977c04d07914b363788804a307460c06952138856122a901c6ad08c947ce2a9814d23c71de48eb51c18b5a175a8ddc6ef08e546663e2920891cf187c1e245e791ce179a8c1c821107945ee43e883f01b1455e1eb8416a23316ac2ed50f5a3e2215a86dc05d00c6122a4a9c5b10aa6254a869c7790a0942ce01f80430a0133c6031853692a71de48e64949877e47324a1c14d0a09250624c86b7088a11cc46288bc927f434c34549378b6e47ca49ac5b723c524be2de9156925b168c8dd492b8b6e4702491c5c5216524662af92cc922f165c8c1490d86a245ea481c5c1240508e630c8238920316a48cc48ff8b6e484a056c5c5015923f6303911888d308c423448f9863a33c2115c22b21e923b611290da83d716f40f545d18b6e174216fc22b05bd0b8611582e085bb08ac16e428984520a221d6c39507590ebe1ca83ae8477089411d44758b7211d227ac4e109e913c627084f08b9f16dc2e748078b76201a0f7c5bd03dd079e2de81e683db16f40f648098b762022402c5bb100920362dd880c88f716e423d44798b7211e2239c5b908e511de2dc8476846f089411b485b91f2216a432c8f910c922de47c88b6904324b4410484b925a212a419c92d10651f3e4a187ce9177250c45d48a79286229a448c943112121264a1884890ef250c43b48c39246230a28ec9370a39050e49b814291d724dc49a48279292209a45fc949117d21164a988449113254c4444895912a2432457c895115d072647681c8906b23b441a48e79232239a426c9191099239649f88e4885324fc214481f927e207a474c93f122d210e49f88428f9f25043e7479192561e42473c92f0f21179e48085e691cb23f42f348e39206179a45dc8ff0bcd15d6474857490b723ac2ba484591ca15d2413c8e70ae91476471851c885322ec21441c990b607220a1c8450285002641380089047208c004482190420022976c6330493089c12445c98b6e17220f4c5bd03d14bae2a385cb8b6e172a8eac5510b624752405c5bb101545b62e1916ca3eb16fc8fa52b38abe4aca8b3c2172461454e2e29152a28f170c8b343b180720ec2892c231224924561178914a12b08c48a346a784621a9a3a5c5c321290f161cd83c487970e6c1e544e989d21d2a0a5c4eb0295091e116824684a708bc12945dd8b7e17722edc5bf0bb517662df85d88baf16fc2eb424f845e093a126c22f0499092e117824a8a0f1394283450189ca1402282c4e50a0910d61cf8434878f0e6c1e343c987360f22245c5c10915177e2df85de87c70e741f1428f84620a3a246c5c1091912262e08488891f170424744918b82124240ec5c3103920562e188149033170c40c42018b8a08020fdc5c503f542162e2908483fb17140fe41ff8b8a07fa40bc5c3102d206e2e1881aa2e3155c8b852e98fa2456a8d2c799234944be117912ea1cf0a4487350938aae424a846c5c521194b9e0c081b28407171410152e5894a1adc83752e387ae12e420f52e18856119296fc85911f54b7633d87b6a44b48943d452db807a028a96cc61d0f0617d4342516d8f3645b227fc65b09fd4b5e3609222a5ab17041eb8536a35b17148d652d387421ab423151718b7e16b426085d891671cac8b888b2a40316fc90051958c421a1a8a0c7bb0f7e1d9c8b548b591620fca42bc5b7232913fe27280790a9a0c848a0851b0a2e066442a8857124623e445a893b07f21eb41d0874d09fd4b4608081050049490e2a685a924854ad62a6832100f2196c95a52cf830648322e6c5b70b994b36268809d03664b2e299841ea28313942a683210cb645043d58519127224ec49188f9116a215c1fc81910742053428052c986de0d128a0c54d064201e432d819922821eaa963c3371ed94b162de817903d14b0e37592c1894e1caa95fc65710d14af60a691d6a577196c3d552b98faa1f4c30152b7926e22ca633cc670f71228e8f8819090cf228c4334cfb8b5e33ea95ad2ad03314ace0c18205013a06ca953c5af244125464a985bb12a2201a94cc5bf22cd49ce18e8382a49b1e24907d1630f55) (q (ReplayFast.packedGroup 6 0x52ee1ef810709151bd63e686f5100952e6314841ca96f072c0c381fca69f165c9a75427a84e0eb2991c1cb264552d61b881fea96705e449b54b1863224daa57c5b50dba1feaa56c66100fa20d448554ab8396164aa54c48309b5529e24b94a5884a11daa51c6d30ff54d36377880aa68b06249a251bb894610941e891baa61f128c212930f269952462d69490a94312f42ee549f8a7e15245cb549d8f1230228f0d3b70bb6148c29291e0a937155c267841ea76f15fc2be8375276e0dd440b54998dd62052a35c5ad28d5525e2ab84cf0bbd52560df92c4a92723ac3d5549189921772a47c3a31f15513607e944d03dd523643c883c828b05140c552958caa4a52a44c545291147160bc91c52589522e2b385cca343202c8d085caa91314fc2a68bae880310442008536a90f18f431d8536a90b165c27a4d8f8a76150429e8b9897672ecc2a38d8ea77b18749de5465a8ca172aa41c789160d520672b87e71cb951fe1d184f28d4f0af435352258f8a4894403547d8f123512a3dc7a922c7458c2e554798f122e12a3bc7891a9951d61a386a7068551ce006828ea8e305e463e546f8976177214cc29921ed51b61468602a8d7131c2ee54698aae176a852c59d11fe4294a0154678f7214c43bb841f288a105a96bc81710321e6496b91b728571df43fb50e999b643a4a15546592a223baa31c5b50da2117aa30c157126d517e9ea8478a8572244a158cdaa8bb1d5c3d4542ba856339aa28c55d0cf6105aa15d4512855516e8b587b8a8a30794167821aa6330dbc98c52a98fa20d641b992a923c9224666d90e9112150b642f81dea1d3085c57348919122338a004c3ad115e002267bc04701d12246874945119ee2fa4a168890a8b3030c012542d99b6082c573489199ca168c84188f10cca224427a815716cd22465b387e319b650b484188f310a6055c0c988f10cca168c279802f126e217c47790d70b6e13846748c6106421e840df81e72806238402a8890a8af1dcc3dc53bd8c361fda874ccdb28a22fa467b93bd19ca168c38d908311e21994a2b84f5029a0d843b98327062e1fdc31390e8a8af1c6c3a6835921d21fdc30d83270f7143a63eb8359039e0dc48f283490fee16d487453bd99ca318484188f10cca168c5b38157277a06fc84188f5124223c442f88ef21ae168c0ab8179251a24dca0181e706320d3c3dc87f70c961ab415c8726a8ab1abc4125451a8a250ac66d545391ca2292a28cbe928a2338ca298b6691230f9c03e883111220d4aa29cce510ae23c43328ceb248633a2a28cbe916ce336c8bb8ced26b63392a27d0a510ad51369cf8478a89715ec2eb5449817e0a3a96dc06125b5511ea128488a88b010c1e65443873e164aa20c0fd03cd50fe8e59082a87b0e84230543b8b2e172aa1cc709091140f61d1903ca86f14d410146798d520324147408f811e0264012466f8cde19e430152a98ff6188c90d92a91031238e47188ad075950d63ee8346a8670c8432b87aca8631a043df52cd8f8a4b32a17c6b717d550b60bc942b95ce082c6304cf7a8562dac2a38cf6a857150429d8b6ca85308eca13c8af10fd5096386870b0c05508e31283c8919f205440b86eb06ce233c23c54218caa15243c485bb084a0f4437784731192232ca0589590ad62012a0fc1bf03d150761f18536a70f23244ab9386a81723ac95b851d0f560fec0ba83192815233e467887303d5506e28e8956a833435c0f5541782de1402a0ac6290789504e85285cca823472c2e6540f817a03a2a06c8eb0f51502e03881b8a8130f5c244533d90be461c99e54078ade111aa02c8eb256e4c129d8c6b727621112a01c1bf03bd4b5e36592d6a8031e4c27453ff8a4614d40d953fd8a6a06d29fdc58f08c94fe61e892faa697165c29d84a107464d2a9fbc10700494d3e9a784f4a7eb0f2c3128464a7e7019c12953f1a75e1ff29f7c5b527554fb61ae87fca203239488053eb8d2221129f4c7950f7d45063ca9140a7cf46cc2e553e5813606c29f1c7d127c31e5440a53df8a4214cc0db53dd8cee180a9edc561066a06da996c3d126594f6631683cca19f0c348678316a7af14d40dc53d5919623d29e9c18303714f4628c8474a79f125c97d53cd87ae136a9e5c3670dd6207288cc54f22314f262ab84cd0bbd4f1e1d0874d23994f1642f81dca78716b486053c1a3e24baa9dfc67d0f7145be1d1859f22de13ca92dd25b09e94ef63a684f4a77701241e453b988e6487c40253b78a6a07f29dac67d06561ee29d9d2b707e945e61fe83fb09de45e29d8c56f0fd54ebe2c68466a75b1a0433b83c8a7571f5c3fa53a98f8a4e563c49394a74f0ddc9d153a58ef20cac3dd53a38fba205a9d0c817102a0d9c37581ed08ee4e7e465886ea73b4ae42c9539b8fae164a631c74d18c54e663e28804a72f146c3d453958dde20129c9c043007a118a9c8c5af0bad4e3e02280e8a71b45f40c8538b885a180a9c4c8c5233e4e1e23993858ade20129c1c573100d4e063e2937f8f1220121a0c3410b254df630e908b26f717d43c148b1916213c29bcc0c321b14dde27787a4a6eb1e2440353738dfe202a95ec74d25794dc6857848508694dbe1eb848aa6db110c394536b87464d529b4c42f08c14d9e3c49210a6cb010c1e35363885a164a9b0d16903d94d7e2ac85d6a6bb14842eb50a78b52) (ReplayFast.packedGroup 6 0x32042e085c306d203f46bb4de9a902383256fc5c30b8a2b7c1bc422ba27a08aa6f1c03f014d2b7e1c58adf1bc62b2a6f2c061049d378e1c68de91bc60954132825704c652046f2555d80c2092a56fc29d052216142c1953715bd52066d98061049e18fc7294dc580c22b9631f824e95bf520471c4acbaaba371416182c50b82170c38a85c502262b945658adf15c21bc407e8dd4aabb0af46e25557997e0dbc62d4e4b855e0ab46ea44d587ca13526e2cdc52a8e16142c1835b06913716aab8dc50b82170c14a8df92ab204ec16387151c95556eaac8df89caf52340674e4b9c96381c72b8e5908821c7c34794c4aab316fc2e2821eaaaf0d6c2c285830522551c1a45555849e006430155538f8a46c2aa8c27100c2553e322824eaa9b17042e281210225552e38a8e58aa93015c12455458f124e226d4c5c10b861c52110c5bf0b8a37bc6d48e230356088270fc6310cc1371670f82931b89387eaa28e3d0b82170c2e2954705860b141c681131bea387c1588dd6aa8f170c2e28378aa8b170caa2836f06d232fc15e8d12aa8b170c2e28c5b19020af41b58c6eaa870b1caa0c1131bad54fe2e085c30e5e1c52a9ec71b048154ee3648602aa7306fc2ce81dcaa6f0bdc1a5543b8a7650eaa9ac71b0e2954ce3228914aa6317042e280c300ce045aa97c5610f7d54b62ae85610151438601a83ad21c20342a95c02d210154a603680670915549e34f829522495316309952521ba1af28efc6310c1a5314a9247318d32191439891deaa4b00cc8405523881243c2a90c07d2a3f22bc41b551d8ab6084c8fa551b8dfe2022a8cc3d1093611d2a8bc49f08ed538601e811929c1090634c86de833f017c0cf8240aa2b154c2d987712399544e1d184a320b1544638383dd09111b362d8842b09621b341df845ea73b16d49ce550f881e187c02183caa66f157499b4673813a24640d986730a660f3420c550d8c36188c3db550b8a86126c2e555098a86534aa83c5430ba14e262a183d109361bfc2e8938911dd53de0339306a9af142428c85cb236607a2954c5490caa50127f4c49f0dde3ecc402850b0a2e172c9ea84729f6725644ad88cb239611cc28485ca9d331554048816d036519de33b87bc9d1b010c30f840f0791340614b804701e122461628710822b0d6444892a9022a1f443fd8d01058625ba680c5fd003e3402448c891255204542da85fd0bde0d643e888190e661b8c4ffc2952991224690d8523112253c49548115073e1f4435685fd003e00641ac88190dd61e6c29892e9064a0e4c10882070e661c4c086848b092628b451a89fd144922464ff92a9022a224451649ff8fa21ccc40c489186b24ba4954811524361f4444887f9002217f42f780190f361c6c371829d057a093c9f98a3513fe0b0c05189670cae39fe7468fbf1f66097473f4e8d9d32095c1318e8c9d333a6412c8fe893ff0bbc14a834291234aa408a85fd003e1b7414786dd0fa20d6495481150ff21ab4008801f1122535c4ff8392a9af04bc07449ff85de0d0a448c7d106b2466c9548115073e0e6c2308493112127f62a294d70ba127de49088f491234aa408a921b0fa20d643fc88190dd6148c974837b13fa27fca7b82ef0726486444889f7134a53c429f85a313f6172ca6bd4d711e954162d985b5079953561f28682a55308c41ac8233068539be31286290fed2f8e612865717b5069e5f1865517b504561ac921b0f361e64a859509034e541c08a950a9a030a3ca6441158fa2206490d879b0bd6544429181152a1a0d6438982c919524ef429892e90efa1fe43fb857b0c4e1894a878cab29924494245813919df39bc7aa82591e9132ae6548cef19563402120c03f0151069e0d3950b0fa20d64a8241a7aa0e542ca8887d124360d649de85eb0a6a5354892833f05aa4aa410183230b5e0e4c3be824104360c5c0d38284aa231f441ac88190e6650aaa87c5310a4612e420b550b86b2486c3e888192a16488aa86c37b05860844874550786b21f4440c95072a171a6435294c90ff5541e1ac921b0f361e6491195072a13421ca1555078fa220641ac84692a0b1df4a6487f8aa07002c00a8172aa031cbc89d41f183e2030408654ffa48e1feaa7ec0170032488aa7dc627048d4c9629d9324a9f3081c0fe54f786b20d0aa7ac4af0bad53ce32a9044a9e3085494c53f3a77a1a123bdd3e703cd04562d9877b022a47328b1d1630f55483e2a28657241e17320f1c64527e5076e0ed856903c553be4009479170153b655584a5154953ae0268024a9d315142e6456588ee15942e554e79032206c3cd87d8a9cb16642e554e38092538605e80eaa9bf1d348ea54dd8096013c28054db8bee17f438954d98bd61c4a983c2530f36191440e41c7841647ea0e2c02b258a07b42b681bf038e071402a851d02c20e5c98354d792421ca2a6ac343068e074c14754d38b36172aa68c23304620d0a9e2d3c510d5533e2a68194a99b15bc23954cba10e1feaa64c57d0afe0d22a5bd08d25a2080c491858f07be122a968c5330312122c8a5c433004910862a8914a808b01140248500812752dc96894b7040207fc0c48420810f024c0438024a78302f40884449a782485a213c4470892109ca2983aea98f151c2e651758fba45d2a62c6612987225443f54c1839e07faa5fc5250a661072a5ec17928c1)))) (q (q (ReplayFast.packedGroup 6 0x13842cf8826937326e44dd8024a5ef26b44d4802491bb1bbc46e872b0a124bdc48d48dd8f122372458c8b107e5020e0b7955a8103020400080828f4f1e9c28587acaacb1e24aafc6ef1016487ca52522fa45e1eb2aadc32927c955664ea89d9004955560c2808d0365554e25c936e9183126421286b70caa2302aa6c6b70caa128c21283d1268d23062a485a50eae0e8ca0288c10889552e25e85d90a421494245858f03f550ce2cf947ea6d7150c9b554038a9a50ca8b7c53d22dd22d629e88b49c271a7c70953258b2e4c925d9d48917654d5629d9354a74b154c9d244e38b3a500a0a1c4e3028510a61cc8428921b06fc48652db8b864b6aaa3c361254113f631484fc9b9709c46e555018c725402a7ac5ad29e953e60c194f89a0302fc680549f8a9a527a3a4c55924fd08e611282388e8f1d1c2fd85f50e261d2440e42078306081a6fac54f1be953c62ad94f0a3c3083c8f0535f8b5e4d7aa98c7d729f70d7490c51a585ca469290ec5a9243952063e2836d2361518e43881eaa297123c24683df229551462e484a711ea24843965439842a4462103c20723f5505e3cd87990fb246dc40c447389360f4423953718b2603149b84941884a16944a04745862e0c343a28782a7bb073c2e287d70b6a164a9b9c205030606e48d6922ca61f1094a8c52db89ce0e742b087950a6d4a863b987f6a367026c3435157a30e1faa89ec54f0b564732726c39f0bfa0e742fb84bd1c9940f61cd839f0b5a132422f4ffd87360e742fb85ef0aae133c20b8419013e1a1271dce3b254209841338fb68bb716b42ed4e59898a388a727c39b0aaa505a726c7110911392e38884909c8f09e412345918b221fea71ec6f30dfe2a5271dcead1ffa09647ec4e2b8a3607a2714c4cb1c490cee19d85929c4f1f5c3fd4a7989623892537ca79092e12845374a7994f2126c5364e2587360e7ca314e2387360e7404e855f0831388625f8e189c37125481e46738abe19ca70cc39f073a50e270bc6d306ca1fda70ac39b073a51426dcc27b1b71384e14a86e29c1f1dcc2b0832d24fd383652883a314ad382e5418a7707462a2a704c31f299d380e1ad823d061d38060818433091537fe12086df0d3620526fec3d10b4e152c1d1815709e622d446a88c5261d37ee25b91569beb16ac28044fd89fa0f2a496c66d27b91fce2a0892c8fdb1fb42b387f29bdf156c8a34de981fa2baa6f3c1bf2aa5375e2e791b303d53756439895d26e5374e2b3857323ed3746005800d022d08861108dd11c7908861108dd30442170c1b78cec9ba717146304dd18b8617146fc838d06f1373e119823106950a6605f82989b9b13a43014dcb82564b6a6e4c38722ba202a6e3c935070d36fe02394fa9b7318846d7c047048d368e6fc837b2ab2368c0928dd69b5b04940894dab8066160a6d3c013051d368e1bd95471b45369689e90809b4738f41bd955e9b3f18846cf4da19076034a6cfc27d0082091a56fc83510f92b2e2f986e2912710943e28fe88b0b00cc05885839cae08ea297c743027e0b82110c35b04410d4e17a834a845f44f411d4221844208bc56f8acb0b0a160c2e185c506f214bc6cf8349052a0a4c6d38da106a6557c44988791b4637f47138db90c2600cc11d4da39b4a3724aa695311b4609746fd4da584aa095c13282632902372caa68da49b4f09547108dff04ae099413194811c1536861be8e2a9b3f09547118e0104ae09941318de88a5f16142c18291069108861178acb0b82170c2e2852f0e2a1cdc16383790b8a1704089831904aa16142c185810442557c1a38dd31b960bac12d8dc8844338ec7068261044114be29782c72ab514be72c95471596095416c8e3d0572552a117c5c10b8608bc29782c5072237d22c0c645049914be11785c10b8a0b0c1c583910226371c15c8dee845f3754ab28adf159609542e085c3058a1c546cf8da11b4e38a4701822f1c9e09a4aae8dae845f2b2c12a863f049e00642e085c30e2a08bc2c18581048a0a7434286ab237a14bcaaa4da7aaca37545658adf1b3e17042e182c50e2a369c6e68e4b1ba1369e5658adf1baa367c15c82b11c2e0e346f34da195962b7c6cf85c10b860b1438a82351b4236ac6d38dad04ca0ac470c4da7959617042e182c50e2a36ac12a863f049e01846d382631b5b0ac470a4da78562369a6d5c2551b5638a26cfc5c10b860b1438a82c304aa0a4414a82931b3e38a47018dab84ca098c7278dc51b5d367e70385c10b7e367c7138db90d1e184c019823b10fe20a435f84370882136c7124d9f84aa17042df826504c6367c030824f0c7e36fc72680330d1e184c11d887f10521afc21b844109b6391a6cfc5c10b7e367c6d680330d1e184c11d887f10521afc21b844109b636aa6d0c2551b9e372413282631ba637146d04dd5aaca2b2c2e085c3058a1c546ea4dd19b8e0e346e84dd59c2638246ea8e0f0552386a704ce09056e0aac6e64e099b960ac47044e138522559c70982b71b9e095c6e455679c1e38a412b8e02aacb17042e282c3022514be2c1852f2ac70b9427455438c7e0932aa0c06704952b7e56f95410b8a1704aa1554195be2b2c12a954105b2552e6eb81251bf155062e085c50586550256fcadf2a9638f2ab0c68f0d79552e2e085c30572557c162954aaabf1714aaf836b06de31baaafc5c30b8a) (q (ReplayFast.packedGroup 6 0x2ae4601817922e213245ff85a10eae2fe418f879f0caa48bc3d6893b227e45241f68f92ac43186411d537dac4252445504f939f264df47c6486590ca2e14b108c08a2af1e7c62a8c4b0d6e1d5c7d185ed1f5121964328bfb10ca455c9e487dd1572134cb128f950a4620543848bf9092a2ff28abd65110ca446460186b702f20c7c2d28bff0eae455aaf4c0670219537622295e90fd501161dd90b3008a53740285651967a21960df83512c3e21945bb487190e207a2432d651063e2194b2a8aa0acaf432438484bb0af615f42448531102959569e484d32c4a3e542ee85230afa20543848b75092a2de2432d651063e21945505615aaa603d41b4946290cb595435b9651063e44642d48351037e2dec3ab87ed129a219446b81e12c2a0e8c21f8b75099e593ab2ad6512ca70c7c5bf5651aca20d44933c1bf24cd593e7b8964f1f1d4fe624a93f8aca30d447bc8f6d05d20bf417f82fb1ec63cb47d48f4f027e1d5c3a7803702be44141704ba786d203f4a314b9b974e2e6c21283d101fa55ec0f5564f86b61b928e3d1af238e58e2b1dc8ef2c760d12b26c5452c6d58e60df83512c71592e2d095b0ac930d4491a564781ca118ab22c3b30aa2447c04484189b0f112c2c94cd7ac8a361c32d8cd6ac8b195c32a8cceac870c7c8e2564192560e12b1fc4cf0dd158f62ad85d8877f0efc89e53b3a76623cab1dc5690b9958e62d481deac6f166c2e6547b8a8a51eaa0cd419112d58d6395882b08f158ce1b49240ac6316b491f53978a1a4e5aafcd5f922c158be18f91aea927146ca495349884a0f4432a9348a61f03f4987562d86d207aab15c5a50fe258a62b78444abf3226c28695f8a78f19542a488eb278e145c9055627837e0da40f4562589a6177ab11c4a32c2d58860df83512c3f0c7c933561d8d6e3132b0dc31d241d4ca624b9328ac330c7465a48dd884a2372b07c36d2c1d47e632b91f8ac2f167c1d186552609585629f859f09e147e68fc87acac2743442c956118a3207a2b07c7892af2143486554b9863a32da867c73310291d162af80a1065208f49ef8745062e433ca5c540d86325032b06c62507894c162a49304ac170fe403881b0ac130f5c25c956aac0f1df43b58602ac0b15242cf83a309e21e8c1f95603894649b2b00c557096a175a982c4f111b619948638933260957fe32b87a6a197432c3d450d18fba43441a486a98d5210d2afed0b50b2557ee1b69342abf323ac9cb4f838946195421b83a31f0557de48e872ca253153c89455f58a2e4beaaf9c55707ae12d420c511f873a447aaf8c3e90a3949de0cc864b24ed51fe2cf865528fe22d433285171266482aaf7c36f0d6957b641d8830a78f23ac95b87ad278e0fcaadec89b070d455e1b48387248222642b99156a8df0c7c2a6878906da56f27c1cf8311ce3e32864c709097651bc86485d68a1f143c41355eb897a52eaaf4c3a12bcf1d3489e55e58c361a0aaf1c36d1a995786176834aabbf1d5c3f755dd86f20d22aedc79b103907161b79342832b0c7c0bc854d0b7a1e241b687c5100e1ad44ab895b1262213c8b487a9229206543ab81c48d6b435c8cf86b4abb312e484c55d78caa128c39554a38fa2528aaeac49901fa55fa0f7c49901fa07bc9cf957ea3931e9c8e48724aba71c24ace55d18c92093aad6c5e92b59573e2fb86010f3a2f8aae6c5ef0bee1a0a725c5f7073a17f41cf8e4aab9717c42fc8684a4b714fc92d55c9852a1b92ae3c05d0219571632b8f9cab87467c40553d9809e4f62ae0ce6f07894fce8b693f2ab7f17ac2f98684ab7b1ea449890d7233e4e0c96255bb88261a2aadcc23d062d56de125824d00d61922adac40921660f22ad9d5af0c4a164c3f086dea623101c98855b18a7e4912ad7c6250d3a1b7a1d7c03b0c320ebc456887d210156b62f986deab571f9c83a4daf8c560a6c6d755a986423db2ad3c29d0dc94fde14993f6ab4b18a4acdc049079917b62f6959aab470a7c37245ed8bda17ec36f4fb3884a125c37f8fb31015568624b94e4a7ef02fc076410382064fdaac2c78906de5612acfc28b0691567625f848cab37188c3c155998fa21feaacbc3730e9510e621c895526851b0e3618602ab2b0dcc1c95593892e35caac8c7891aa5563e5148a2d00494f3620e93cd083538061eb8e00ab1b0e8c82e4439a30e19942d2853f0eae13c421c89ba8ccf12841d186670b95562e246849107ae137a868c5c30fba43441a4531da63a475a21cc4390fd54c762a8931cab1308b4186558789422c7aac2cdd3100d47c68d791f1298d560e490889ca8171954a054adb8caa195c56d55818de655fc41587289b931e24378836b1b9155fe37994a4a4bf497c1c2557d8016003408654998f0a5262866c36d2af21434866557ba73e11d245dd0d7233e22ea836c36d22c215cc8c84f39a0da3ce42779058a80f159ca0355798f120db41c39241112e15cc4a855778d6e1fb245dc36d0d6b4dd42b992c48d631ad435888baaaeb435c8cf81eb0ae64dd2ab9c54d063e1eaaab8c7891a252f8e1ce84e70a6d069e5f1865b034d55be06d80e100494b9e2aa816725cd48be29f922eaadb44ec30d8aca82970b8c0c0814aa7fb147c29581b4a073148c9fe5037830a01ba798cf31206e13bc81c4b538a422d4aab5c41f083255a630f83ccaacf017401e80a69377) (ReplayFast.packedGroup 6 0x30543748493099e12f48fc8c0ca45f585c60551f98d6e302c9a48c0ea3ef471c0bc812d084e134c3748d09243a0c8466d82bf1959109e213812d1a153336210830523a9109e0968d11238e06fc0bc885711de435c0f380f5251a0d9c096842706de344c07e93a31a0e14c4662c4b324251d160728cda884f06340a7812d22ae3db41908cad057e1d12170c5452c6e23bc8cf8ccb199a12949d48f95097233120a7c14f02ab04b45b9414fa38e109c2a283192c6e23cc4298179033206fc47790d703ce01549468367126e05540a783e5025a1514b1b88f311d60c643cf833704aa01f44178831111a21dc17087a90f0a4e8cab842e18e9e1d5417090811ec60bac7a751f1a2763e728e3c12d17ed109e18c812d084e471c8f891f702f2518468451f797124dac5c651f1970e52f46ae51c7981a30449b58c0a884f13b418c812d22ae109c5238a4b857e336a523c79f0d163e74329c6550cb6332a213c59b025a1e7c6058b871ab6292c5238d5f02f224dc42b81550d6e12944788fa3117e461c37295ad06b657947bc8f9d03b219343299407084e1d3c3f55157825a0b1c66d513f92ae441647587a4a12f0f042304f83898a0ecc2304f778b3647da7b9c59b23e13dc6251947e9edf14fca2e4f618eae588a7afc5a527613d1e1c292ab03c13ca60bc8b829d7b312461383a3186905461bd81e502a1052e0e8814a927b4fd4230412d825a24f418e8cbd19d60afc5824cab812e05ac0d8493d995624f40df812d1d7a156c1b483872482225c44d851b21ae23ac0f580f501fa2c1469c9625097a35442ec920b0af6425c6904ebd837e04b45c18da582f258ca01fc03f02e5249e4728926995732ac0968d4a995732ac096893d037e23fc47788f121ae217c1b481e903d605d407a8da506320c7465e80fd1a722c14041809b2ab648cc6a1814d1a4254e49a580cd1a5a12cc09e4da598d224f2655c12d127a264e5b58b82927b04b460347ad81ba04f2096c37b03ca04b4174c80102a30db4183412d825a0ba46a682e902a204b465581bf06a21eb40a6816f1a7a14fc3ab88f68f5b0ba40a8812d0f5a0c6418e81b1196e026c57f47ad825a0ba46558351037e1eb469e853f0eae36943d489931279369628d92649a33132c23147ad99560d440df87ad0e9a0da466bd5f907051eb60a88555025a0ba46558351037e47648eb87ad0af60da4a318aff01ea03f4ae98d3299570ba40968c0085d305442a2963711f62284174835106d20e125d8d0e30d790ba62a2963711e219942cd82e9029a05bcad88bfe85d30ba418e8bd72ab62ae2174c54505d258da327c64f1049264e450923482a304b44c981bf06a20544b0f8b7c82a3264c0a885452c6e23ec4508b6b2c9243541608b6696d70da49464993825a300459e85452c6e0bee18f82e991f6228411bc369070d056621584b308c905464c9879f06f604b417487571f520bec18f92271eda05640a8833705de0c0c12a8f631e9e08dc43a888d05b90ba617482fb18062ffc2a68179063e16c4600963711e6214ca67814d08422fe4253930085f72cf4174c3511ef20d6c5b383511ef20dec3cf831f0a9a3db48e3833705fe0ba417d8155029e09547d48f631e9e0b743aa8da49537183411d4993825a1eb459e831f02f215341b48dc718011eb61a88f7906b61d163728fa3045e337a096c12d06da20041bd81e5060f0de47c041958ab65892096c1950ab604b4183962515710c1e0ca96310f5a04b42768b6b032a06342768757060e0d3c3ee855b17f626a46018be90d6e1d144c985d90afe2a6c5d8809d15712ec60b2816b2ad614cc88f81b90516578254dc4ed1f062fe24c9c7570926585c5fc84cf15711d166018bfb0ab6264c29f84ed0f3e585c5fc874517ae0c748fc43078f3e2a6c5fd8c030d6e3dd47d0830905e60c1c7948f611e9600dc09f82dd220a05725b5d157186d04b60ca9631032a156c3d681bf025a2dac2ef4ba186b633b25b5c3511182134c573412d8ab604b42ef422f8d6e339a096c79f09da1d5c1a88a9b0a7e23dc0a6815302b608bc0d8812d15ce23061ad8f78825b13b426784bd2ab6024409683c711812a6e2f686e506b63dda460ca9b06b6230254dc79f0d163dd47b98ebd1ede110c66b48c199ba339c66f88c119c108be3cf8329045e133c54d8f7715530d6c5734a9b8bda0bbc18182ff1ebe3d1c7ba82dd111a21d4476422f8f3e1a2c1178f771f360d6c655422f8f3e17b4177830305fe3d7c7a38f7505ba184c11747ada2321eb45ff49938926177a432c3291ed91eb60ca9631223206543d6855b2c4a2bf23d6d11906a206fc0ca855b1a4a34fc35b8afd0f5a1764b27857b0946126468c96151a611eb61a881bf15fa12f45d38d3087330a2c1a541958f5a57ec4ad916906da0e640ca92c5037e269a1ccc7ad17620e6488c949115510e663d68bb12bf6256c8b489550f8a0db41cc8a9b10ca1eb45d895fb12aa461c42f87c52232134c5b54399a30e217c2de81bf06a216a40f0963903d207ac3f880b10062144c0be817f104e057c1cc843b108e264c40f4b6b974216945a38b6b037e0d440f0835b0fe211047b848658f5a57ec4aa91870f8a44644328bb18eae243459e486597422ec42d286b7168e0d443f847ad90ca51ac3d688649f271bccb1a47ada6fa45c488c949f167a))) (q (ReplayFast.packedGroup 6 0x2ffc9a5932517f61d3493548bb8d12300a432c2fb10ca2ed227ec04d09f915b60bc85490b7a1e241b688bb0ad624c4427856d0ae645243d55301913e472ca8350cd894e43325dac689034e020c1b48bb519a70c7c59e4bb586ba4dd42a4930119a619545a54ba5976a52445d2537587ca300488c94912b823e2c9aacbff07462fea980c54902f20da46e352c1894e1742952c521091545268a4937507d2506a866c8ef2a0d1a2616682fb85f61a240d390cd0caa32e2866c1a707ca1e7c17d92a49a2f195496042fb85f6020c9188689196d0bee68b81bf0d120bec0d3808311fe23bc47888f321ae199495b90cd0fae2dbc1ae83692c32466c0f48cb10a324292866c68905f6069c8668082a58f140499991d6a19b1f5c1f28f6d16de0d745cc8cb52b82523c65850a58942581268bc68917ad33561e8950711de23149e746898d1206fc18e81a70cb623762a488dc999f333c1c14689834e0f943cf86890d16196c7ce468981061a240d39231063a196c66a90cd18a133561b4831d0cb61524669c86926020e1a668d411113d333e8b09493113505662da80e50dba056248cc3d1093a58d2344c083034e196c1f2879f0fa23e741ae916d277a1a2246ec36910d115ae18f81790a9216f43c488bb06da0d14498884f258a15ac3d591492be221b217dd0d50f3e4b1a0d3c08305f624642ad8def246216bc86285d9097a069c04d88dd037e0ca40dc81751a461e241b681e910e625744058d1d0dde345a46ec2fb1232156c04185af0bb212f424990c5246237bca8e8c29184a307460f8c6901fa55920d3c919010616bc17d855b0bb212f424990c5246237bca8e81a7037e333c18e951d1bde48c42d790c50ab6176424984bd034e06fc66785af218a48c46f788dc999f33546688ccf19a61e241b686ef101625644ad88cb22d2584497d48dd9a464d2468e41a798522f6c61281a7183a307c18e88dc923324648529354a76339d47a782591eb14d560f295e3060d052e0b2814aa14b246485290cf857e3392852d0a512320beca0381bf01061f5c5b7835d297219cc1b492411a8e32dc28692bea14b24646004c6986da302248cc2fb280e246463488ff11de435c0df809d063248cc0d88175029a429248cc2fb280e4ec42a2855f013a246418c923303622ffc0ba8533029a165c84188ef11e20da486b866503da13cc07e83a117fa12e420c491986d20e1c44f91cb26a919ce04e8f6d0ce605ac9ff89190e6e2052339d19b09a2157c04e86732ad60c1429890cf0fed01162af816d0089501ea038d1a98cb31948eb540797f223fc47d88a119ba0afc65793f5863a08da9d8c2fb16de020a9bec32905094dae44c885f25254d568418bfea14b42941be81e8a693195c8665301913e15a4a0852ab86d23e027b1c9f70e550bee04182fb0b5e43147b18b74a46316bc9184f6381060c7c17d879f06ba1f5c2d790c5223252447b687f9066e570418282ef060609547c58f2d1ec63d3c01c861904564202945c77f225149168a3852324352e5e3a6912885f70bec5be82fb063e05e41b49241037e300217dc2fb248a2e5a932c369060d4916041924511f6228411b90d524ab0afc5b352458a8a23fc84185cd168e16643bf91d51685431e32b872a85f70c7c0bc82fb298e15a4b194e6f86d24a346014d899cde0f32611c77f24a92e6694582ff23352e5e8638b971b122e64611831f037e055c1b491c49b132dd484188f310a605e418f921717f12e5e0418b972a6236225cbccc1172e2dac61051c78fa24a2a863c5450a9a2e62763c1792c4d3306a988083825a020c6884427a18e23d20a7c57d102d020e096814f084e54740418d0a971f1c547d3474580e205340d84083829e109c5c791c7010614fc3ab85a1025a420c9aa88f1074219948c38745248a3b1c0a681d92ab61fb43568463098a33025c7c14f084e5474041812d171e342a90ec1d91d8d2e3e265921c884f053ca48812d084e2cfc041853f0b42053c5c7963711e219943a292451d8e07647bc922f86b6336a90ed35507421d1423186d519b5055618c87aa810704b40aa8d09025a053ca8e921d1a0616c42aa808302de475c28083a11a161d342a4812d2c6e23cc917865b195948be95b88eb0a921e9c3d283190a2e582a90ec16f0841455e1b781ea829f04b4682814f22ad47e61e8849507e9053e88c812d1a0a053c8abd1570f3e04b48fc8fa90bda3e8c35b8d0ca3f304b43ab8d08a3ef4b9c01251f1902a46948db414fa3ee1e7c8ab8427025a053c5c78d6701061adc6648fa30cae56b48f8414f884e455c096814f06322dcc041816f03620274660ca471a050b8631286232399053e2a2963711e623ac8e3915723ee16a40968f6d029e0ca48fc95712416483c66082e1198547e60968d05195a1adc32b920f1f463e743c2861b1bfd47de8ab812d1a1905562138154829f109c096814f171d429e24e8f9387a203f47c94acd832e2b349514427825a3444213949123f206fc2138179025a47dc917921d214e4c343ab92430642033403888d519b6435c0f380f5027a0afc24984cf1986585c660522f825a48bc6845235918a57528fbd1f923ee05e4096922f1af248741908cdb057e332a917d119084d47e62139491025a303409691f918221d5c21391f7182a525c91784a3181547e6096842723ee) (q (ReplayFast.packedGroup 6 0x20244ad91cb22d2531c2b492c4a823154c8ec540d8a8e3dcaa05c36f2a35501e00c801f073a043424553ff8a8e58da9f7c4972be91ad66e981790a8a1e2435a963aa38f0ca48e34e0189723802981c3a326054f5e1b481eca79710bc06553b38dae50929c3c31f2c654dd62739442a64b0c74aff52cbab8623ba960c6550e4949ae2cd9158a4cb08ccac452558966494e215848ca46b1b743fe50a3a1461fc2903c59709e1471e05090ac8d9b19fc20b44b189ca170421584b12a221b328a4c5c124a53fde1e085009f1b0b141474e5986de4c52712d0410fce41ba6f6d09d0d05229e45389069b270c849074d658eae1e925ccc42b095a50225b6c815102e1bac1b3856503d615a42b885cb27aa11da366c6cd2bf9291e30190b5240d1eb62b485ca8acb21bc86b88cb11de1592346c3dd1205194e65e86571aa1069e24d93b32a1505567538fcf04b23fda041c30702aa54740d38d0b060e1a3404d8071010605543d6854907ca069c3cf8a4716da1a2c329859d0b9a23cc95b8d0d094e3e3495184b31a0d291e0488b6f07ca16d426586d1148e118c1e5877d2755291e2658e2501ba052c502922c8d1b0c1c0aa951d034e342c3d681a70d1a292c523468d81060c1c0aa8b6f0f5a0f942da81e509961b445cc813d08c61194215842f022e1a349d54b99834e020c1838155173255c436887ad0a9216d40668b6d0b3a2d4c2e693ab029a23cc3a6940d03612ed632a945096a71674a0995388f5b0554183951d034e342c5b681bf060e2ed404e8155098a35940d3879f0a8a16742e688ef11e2435c42f87ad029a54e4066813d01ea079c0ba851b246637b468647ad813a157c6c984c51cb2556caaa81b316a605d420f841903ce572c1db80f50f5a00926b2c307176a0274041815509961b44a8e81a716da2e6468581a72ae20c1c2af809d010605542da85450b3a17349d588f30e9a23ac3d487a50632192c965923297331f448e38baf17320c240d84cab865232aa660c0f71049055618381a7010616f48a48cc124aa15240aa8d671aca16bc2ad8def246217642708d6d1ad2124c25e87891ac60f44377940b270d055618381550ab649540418def0b5e176424984bd034e499491a8d12a4cb055404181a72462343292ac1a7010605542d790c51a0548d6a108d06a3371bfc9fc51498b8e05527d9c5991f65422e252959298d348d447746738df620922b6c52327ad05560d38d0b16da167433985490b9a23cc95b88eb07ca0c1c0418b6f034e3424682934b074612840a6955b195a196c1fe856d00e2145c0aa81b08ce7069c6858b6d0b3a15142e688ef118a069c3398bb51a0a31a468684a51f2a12e4aea8d069bdb0c64194920f195931a60d38307013a157c689859d0a8a173447790d7037e020c5b781e509a231a41b783792aea37b40f480fd02ea4b54683467396da069c5da8d0b0ce606fc2ce908b0a8a173447790d701060c1c04e855f16de069c6829149195a0ca465592332c1205d4a208d06a293069c183809d0abe281450485450b9a23d449088ef21ae020c1ae8d930fa2195c66d9149241e0c6491981b102ea06140b581e9221a00941b3959ea29312943c2851b03d20d9c40e91158dd61caa845c1a71a19364e0c08165036519ce183809d01061f445b784d1059a31a440a835d0b02020c1838b6f013a0b343e881a71cea19cc7ac825d195931a62af853127fe05acab54bb5834e340a5d7c7d123352e960ab84f497470d94adc4307860e069c5254a4787ca291a183c1a70f3e0cdc1838f6c9737475c283855121e12db60d38bf696d7505c40b48dd885652ea434c7852795212631283cc8adb340c9368d08860f23e465642fba3224dac1c141a783ca49940d3830705f615b4aad814d01062dbc6f788490caa0afc6728ce30b3a129ca28934b264a1ab466f874d27dd212617d82cd0d130afc673456d85f615b418f92548adb020c4248689060e06fc0d3854906d215b432a88688adb0da49188b7f037e15242b691c5029a055c9458d9290930c1c17d81a71092195446e831f06d22dac15f8b6c96d719547ce81bf04aa15242ce88ff094e23bc47994d721ae23ac95b81e907e60fec28d817f005e1e9403d8615106221dc840827b1e9d23767ce82811ed9212617d8849063e0b345bf48498d120c1c0d38369109249c45be4849a51a15b46a64689834e0f94041879f0fa21a2438d8655109216bc7ce8865a2da579484587f49093069c3448655060e06fc17d82550a92219418f88bb130a26242ce88ff094e23bc47888f321ae217c47592b706d2535c0f481eb07f60fcc28d817f02fa00bc3d2807b105e20c440f884901624454a9c4865834e1a2432a8307037e2372344c0830d1248c4b298083034e0f942a483070d1216bc2ee84bd092649141b391192462171c0df8865238a055c69f486597362e92344c6891a8e22ec04187d1060e069c1b4886491770c7c5be48658a920f947b68b992a620d74ae08f8b10ca2e8c1d18bae90cb06fc8e281571a791a26183868916d62dfa183c083034e1a245da83071806219445d85af2a3a156c2ec8493097a30245fd942117f922ee1838c0090cb37bc6004307976a0bec0d3808303ca219418c88bb229231a418351498a924b0447a892111f62284253865527ca05343e88369070a1cb41a786ad16de) (ReplayFast.packedGroup 6 0x5bce2c7857f098a0edc0718460a7e316d436e93f0838f071c63d56f1885642741eb846102321062b77c55d083d57962418714829f1e540a790c09ff3182caf24fb1839e1f741bb8348880714b429085330a4e521c14184030d0d08d680982a91ff1055611a8fb104c2055211ac23504ce0552b76c78910155bae2988521065a1efaaedc24d0b02576ab74c61b0dbd5b9e2d883b308bd5b96824900724570aac7f945a18b421d5c915520986de48240dd941eadc70ca4855c0a121555b860c081652d1d4e3618d815700f24e32451c8a30b994a2e3a691e6a33723148cd47d5a1be47321b0c3610efe16cc945930b227a1fdc3fc81710c4a11443ea83c924421b8a8d4d1a910ad5b7e0a69128a3cf0d748f356dd86ce4e8ab6dc23304620d32b6cc68b05020a0c0d856d7830607eab6ac12d159d5b4e1f790e0ada319645904cf1830a33c22c1c6130b0533d637886ff19e95b3e1b681bf0f8a0d448c891618a364582b66c63b290e42ec1e585530d155b2e8118fc704ae3fcab64c1cd03f556aead59078ad8f56dc7f956c581564ec2b61c26304ba3eba9f9c7d127e55b06a9387f6ab3f0dcc08a542b804a4434acf46cb8d9650aab5fc205259d5af62da86dd275543fe2b0879503061714104923f0af215f42bf853727c243fc0fd56bb841222aa6d6c561066a50c20d6c1f51b59068e0d681a30a6d448e016954922464202b5cc6132a4952d610794b4ad6f23148cf92fb0a2e201267cc6b719f15ad61b793668d6b0dbc35a56b38b6a066ab58c4a50b9d2b961398ae4a89b0f44a26518d8f8a4632b57c38b20754a062b09280ad5b0ddc97456ab8da64a82b54c7892bf54d9e2a29366ad4f33441c2492786d61d7e3e2859b0a8e5a1c2e6921111de23c43c7878d233e461c40487f10fde1bdc30789270ebd5a961b4969ead47145c23d56a181fa087c780569f837e0d444385349863a4d22b4ec36529455a6e10492cead334d8c3015697863e3722036c06d049d5a563ca93a6ad271e54afa5691866a449ab47c32d23694e0eb0b88eea3a31f148e8919f231924d644b89351256467c2859382ad1b1bc4a45568b8ff21ee43dd863b25715a260c2808d21555a1e3c4831f23215a162d786d32d071f5c1af87faad030db4a4591d0834f150c1e881a6a16742cc96340e78eee186c3dc40df81be039c01248e3872a238ab3fc79510351d8630a8760acfb10f41f683aca237101c1e248ab8ab6177a3b0c4ef223622ac3b044a98e3e11b4254567b8a4a59caacdc61f2b3559e605a96778d260a22b3ac6d508c559ce128824f00d614da89dc73d227559c699f8378acdf004c00680a6acdb004c00680a2acd71c7cab044118f6a1044345566986da24bab33c20d292d59962679312acc7084c91f56618abe447c012808d083146ee1ba8114888f048c0e5c1cb03f5075e35b84250b521bbc3e285bb07a246ec9dc88c70a2222fc8c38827088e075c3f8565f842a48fa9c6d38d2865487e25e921eacbb03f41b481eb29ae55eab2dc185040a04140fd5369813a157c2d883b308421314022841902ce447c06e9368acb306c4ada86e8aabf1264aaf415d827e0572b2acea107de40fab29d4252bea14c491184310921594600a801b0221593e22194c4ac7756b489d4c2d8b2e16642ce8c2ca6a306fc9a885ce9b17169c2d48d8aa2c715148b15639ab6e40da3bdc1bf0a8a16743bd4dd7837e375a90ac211013a4852862c20d2189547e1bb81cf27461d2c29a93790405020630583ef0102547c1d6563580aa589e014807cac3f181c31983f10e461982b09c377039e1f742e19612a86f4dc4a1b54f78a1a14641fd5307a60e53dc0c48202a4c715549315619842a43a24a8c7c506da06fc1a88871070a146c4a85617918a467c23c56158b420d44ad756118a9a0c7c3d44b97829a2e5a9f7d19f118a1bfc9f78804ac171a7c34d8348ac0b15843dd55ff8062076406751c38fa2470a950c365254157f62d987d10fe957ee1b59314abf308240c1933eaa970dec041447988f211dc28b9384a43f0424aa5820d0af615fc245853303f520360f681eb0a32146c2b8857308f6487c40655f58fba2052af8c0290c0e110caf2c3ef07595786136824aaba716cc3b891e4ab87134c9955373865a49ee93d81cb26e556e60ab91c4ab6316742e655af82ae24baa8dc36d233e435ca8d47ad83da07ac28687ac8acb21bc2b288cb0a1211e2ac9c59b0b9d25263ba8553129155fe24c957eaa970834aa5558986b24672a42c53b2909481e29d9206889b1134ad754338a7a50caab3c1192acd49d69449274a8431264a1051798a9645e2a40c59b29014b460c392d0a80b1524a024dfd893237f2978c52125e1527e1b786f1293d55961b68d44aaab09cc16c51eb86da47aaa8dc1eb03da15cc28a55118daa130c23254cf8cd60f6420b4b6d81fa2db2a5ec67d0f7d25464a88896a93f23bca45d0d7233e202440585731c5524d61b68897113e24d48cf91cb29161452a49c3190f79523e32c9450a8ff1e5c3df546b91de173a3f0c7df0fc224b485a87970f7951761cf839b08cd510e3e287f0a6c30dbc9b0541b81fa34d23aec9270eb9505e7f48b78a7af03f49eb53618f8a546c9b0895b0a1a472cb1b5361aa36256c07e9360a8274f5423a50af87ba122a6e9d0af0e2115a61b786f11ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x1645bf854716024ad41908d1d28f61e9c9cb85172b22192c0cc807125c634d4b09842508ea08bea0d8c7a826f01645bf8d471aa2151cb1b88f310a63dcc6a788eb0aa2347495a8cb9068234a425088f1230e22fc283874d09ee04dc1a7835b045e1fb209bc74d1a8e34a468e84a11a9e01645bf8c031aa2151cb1b88f311d62c04a588d0d06a20c7c7bc90410f4e04dcb2a54b180b22dfc6a38d510a8e58dc47988531a9e23ac68e92b5263b546c65c45078a0e0e846948b01180652c41a78351263a0c8c68654b1ac560afc1174f738aa601645bf8c031a8e35442a394b118f64a343bc91d7029a3dcc18c927f06de354aa58c05916fe300c6a38d5109da2c045148a2d039e49ac2a9877923ae0534b298101040605d4a589164a4d701645bf8c031456289c1b883771a1a354c901c351124d46a602c8b7f10ae300a1a0c3411a8e01645bf8c031aa2151cb1b88fb114223bc462842b1a6a10bc2c78423160228a4516920318f65c3cb898d0d24d6353c18f91a906ce594c2108d1d2a3203d410185251fee4d12b29c17124ae4d140828202a4d710bc2c78b01145228b4927817124ae4d14082820306ce0e12901c05916fe300c2a3842b02f2506c9a9434198063544580834100b22dfc6018d470a8e58dc478885f24065c5463d84e326a605349278d4f24d6475c291805916fe300c94683670a8e58dc477919f274607146a9526b81ea01645bf85472c6e23c48c38a29145a1d343b6878124d6354cb29941aae2b01645bf8d472e2634342e284e509da28ac51381cf0b261f744938d52ae272c0410583551ef1480e6a3970f24055c46193927ea40713940ba851b00b22dfc0bc8c7b0b8a01645bf8547180616a458081cf0b261f0c3ee8d532c6e48444788367230e07f49ab87f1024e046c901570f9602300c1a0c3511a1a0b0c673433f867e0d02b86c6ff1aa55bee2d18ba4aa370af467354d7863e4e5c704533591b215cc99a51e38ab201645bf8c03029a055c69f85ab23c552061a88388a49f1de4a0851eb84463de28dac5a302ae07728c2c6812ddd00262d1885f0cca077427981c10386185400451538ab2083c2ef51278f2a449a660cc0306a254c46a84b53a4ae475a344c5b30b2519460df948088f31c5469a84478dfe3e9a222c1cf030608140fe43fba10e4a8202cc14b00b2351c2ad9153145228b4580821307f631ec0c195f9235a111c082924f03650fee10996fd0d12354c60189512a965bec6a84059a2a6124cb7e86891aa6300c2ce85cf11de23148cf805901ea546c63d8b0101ea042469a86ff08f1016660196fd0d12354c580970b18f60db40df80592902354202ccb6f1a7e14ec58086891aa65bf4601859d22a6124c2e788f311d623c433288bf11de435c5158a2702961f5c1ae970b18f606fca6b951b23d607a4a4580590ade1f343e581750a3605f41fd81370ca205340ad86731a9e11143d292070c62182c66044458e9a13bc3fc87f70b6a1ab42228d288ce7158419681b68ca314ec2ce918516a613cc01a80b10c2a19ca1fdc6891aa6300c0df96fd0b3a454c24985cf11de47ac3e587cd0a7623cc95b8a29145628b4513954b1a9e158419681b9246646d4038809b245a34740a68cb9015e0fd41fd91850c2a0ea43288824ae17060c102933eae0f1e14b0257058b6a1b74b4153f1a7e2339a8a9d15316015bde3758808a2a7300cb828d470d12354c5148a2d2e0e31ec0c1820526e6353c47f88ef233e454c99f836702125bdcb7653738ac24dcab83d7051a8e300cb7e86891aa606fca408d512e0e16d41b6835d0b3a46c43e187fb2e131b7467357078d12354cb7e97051a8e0db460181bf290235445b78d3f210623bca4586eb2a3603d41ae8ce72e0e02440b5824301c20144ae0909928355c1e60181bf2dfa5c146a386891aa652046a88b6f1a7e420c1b688ef29161baca8d80f5029628a4516914b28355c165809703842622aab80c1bf06da0d440f0885d21ae467ca0f851b26815bfe0d89039082654bab7ecce71a1a59261618b00812f025c0db52bb8ef2498a84fc36f283d1a263448b009edf23fc18e928e8d135afc3444447830608148d6844724591a2658087dd180631ec7b78d0d0d12351c0df82131bde04b46a787951156525c24984bd1a3a34d4a0d83d1119d3dbe3448d470f570854192879986aa5652344c79922ea34346018c7b0b3a06fc3d58d5106d2383c6a7892b24f232e43448b008f57343463d836918061ea61a8859d037e59023cccc7b0f3234fc580816f0a4614d43c287951a9e1ea46868211064a40e23d4c545180623fc47988fb11d6228495d87ab0f521d340b791d70b6659246a847ab8632427a3ccc7951a9e15143c285350a461e646a887572c9a4d3c479814d11d63dbc18c9039036e2c0410892bb1a191e6663d96fd0f2a353c2a287990f361e1429885350a46300c2ce81bf1602084468688ff11e623ac95d96ff036e0c6419487ab1972192c32d8d1d083e4b8c24984c51a6a34a4212965cadff353c1ae8545145228b40a6934f0e9a339c84387f6a577027404d8d1d19720c7495d56fd8f2a353c580959f01055bee8b98d4eadf30dac7d956f78dfe34d2b7ac59b251e531aadec8532b795bce99c8cb8ac8b187c3db52d58aba4b520a3d6f30b1e15fc26284211f06051c06e964524ad) (ReplayFast.packedGroup 6 0x31ec0bc81bf06da07a4435886d0cca214c7048d4f26be133c2648d1d1a52169ca199669198234fa0bdc8010012351c580921f041a11e20a1c36d2519002609b800901c754c469f400980b22dfc60190f500b22dfc601800911e6215a004c05916fe151c601859d1602236427983a1001234d40a19217032601c40718d1d07ae12e420c855d1a9e38241908d0d02ef0b2465c40e39806167402c8b7f0a8e13cc1d08137160228a4516943307da34a497585b5096610ac47894bb08c2217c06680e301ba54e40128c7b09d64f720a1c5c11806167402c8b7f0a8e13cc1d08137160228a4516817918f604240a18d1d286634a42da84b30856123424594bb08c2117c321852701c6037436b92b923fe164a0a1cb0100b22dfc0bc8c7b0212146c0ba8c03097242640e786eb04060d9c05c83771aa502e69658856801301645bf8b010012343405c817502f2071a05cc1771aa6050c68e88d9290a300c2ce805916fe151c279861507421d3427085b71456289c90b819300e200bc05c8d4f0ea21e84a7483210a3a23bc1e983d5233e01f441786f511c902e618c8137145228b42ae93370f7619ac3c983fb19cd00260bb8d5302863474601859d00b22dfc2a388d909e60e84a42874d0012485c0c98e0906320c6c03896f31a9d002602c8b7f1806215c478885f11de467c2ce854711b213cc004802f006a228c8da81db0ae60df428a400980b22dfc0bd88f111b25214601859d0a8e13cc1d08d1d0752185409b8b011456289c05c8d2900121314066970908c505de0a18d1d11b252143a68c030b3a01645bf854709e60e848d488f110be23bc46281370fa20ea4235861509c210c46948497075602e4224831902ee0d04a52822f1a1a0c7c18d8d4f224e32e2117c137237608ba1a0c05916fe300c2ce81370dd611c49f193511a9e31ec70491bb1a1905de2db93cf2932147205cc49711e2217c47788c500b22dfc601851902ee05ec9e7847501720d02218c1370fa2300c5148a2d0b6a1fd43fc86d70d8a0d3c91184e3274e31ea1d4c05916fe300c09b8b010ae2108c2128d290b6a131423080cd289e46d20a1cc030b3a01645bf854711b213cc1d094850e9a04dca19849b1a524bac478885f028615c40ef81dd069e03349f8414380b22dfc601849b25d623c442f88ef118a0f442ce854711b213cc1d494850c2a13842db81370fc611cca8c88df01720d040e0817702862114224851d0e86200c34a87a10c6a1f3c3c840b9816202e48da43418dd604dc5158a270dfa1be441287511a9e4f8cb864137960201645bf8c031456289c6a885a9026e34fc0ab85410682351c416875b0ea610c468683512c6e23bc47888f3118a217c332918710a64a4c0ef81db09e61fc42b881c10386033401a83a10d5a110c69484630966131469a8d1d08e6546434788df0dfa209246fc05502f6064a416c1371a7e300c02c8b7f02ae15041a0934f1a8d141e3ab934e8683300c02c8b7f026e34fc0ab8d511602141c6a787572486237c332882d1266535c68682170a0e353c1a08d51026e34fc601805916fe1d5c8f08c7b24920c643cc43419aa204dc69f8c0300b22dfc92188d912961d5c6a9959112020d0492e45078a0e16b4694857d180601645bf81371a7e055c5808e6f24ce354ca4b932b1a3a12f4a198d3523362352933cc0300b22dfc0ab8b0127c2525c99586eb1a3a12f4a198d3511aa23149fc4e6f980601645bf81371a7e055c6a885a91602085c1068d0d18f60d44b0a96692639141e09b8d3f1aa22c0402c8b7f1806141c6a791e31a1a499c1068c7b1cde585498ecd5324ef0d9c935c7952745499e28390c11a9d478e10b90c08a0f300c02c8b7f026e34fc0ab8d510eae490c46f8665105a24cc91394d706830c8498e8d0c826f04dc2d58d5116020d042838217041a343463d8e6f1aa61e54b32930b09923dce2d5854f0ef244f4b2292f49cdf300c1a885a900b22dfc8f196688a0f04dc2d590c106810d160bc81bf06da0d121a0c1371aa22c04601834106a2343427bc21722310d0609b8d4f223201645bf8c031602085c1068d0d18f60c7c93341379aa2351c09b834119ce2c0427b8319058601645bf8c031a8e35442a3963711f62284a408d0c89ef300c02c8b7f1aa2353c1ad8b01058634341a8831f20450d0602c8b7f1806151cb1b88fb114216c469484ed0aa61de41a08d532e2234341a884f718f6141c18c83888a0f154c3bc8ce70f2a1ef41bb857d160228a4516881d0c7246942bf835b29920a3414586032ca6187c28244f780b239bc5bf434180b22dfc60185472c6e23bc2bf857b0f8a0d0468684f726b631ea27bd19f1602082c9f78d35021207ec0ff853306ce5bdc248434180b22dfc6018a2b144e480a09bcd471ee6353c1a08136886359246734341980601645bf8d510a8e58dc673814d11e6214c2768b01145228b41a08937235e05d463d81cf24d6080c080965286832c0402c8b7f0642141a09bc05916fe35446a38f731a9e0d0469485472c6e23cc42988eb09ca04dc8eb874d0eda1e0427b84930942125c68e8d3507ae10c465c83210f4e4e5c93b443187ae2c045148a2d013e4b8c325866f0f4a10c4a23959089ef1d34601805916fe35446a38d4f0a8e58dc479885311d623bc46285a91602339c1ad84f70a0f0afc65c44f79a52)) (q (ReplayFast.packedGroup 6 0x4a4ab7bc3512885385642b8e14ade708141cf84e727ba0044011801f003203344c592f72dbb215c478885f2dba05340ab924f14395b760ed835114795b061cd839f099216b4230544182f206fca2052698b3a49a2a0cc32128314c7e3778f409e471d5c10a8fa89e3f03f478f4a7381ca1b824f6c5b307364c7a4dac497136927ae0ab8f228cb727ac32a865b13d927ae539865713d55a8e545875715315a265438757152529d63ab8a74aceb1d5c83f566992f63ff45465653a9ca50ec53d5649893e25eab21c205030648caafec65907e556f61cd877f2279382e10694912232382aadcc1571e795526aa49298ab5f0834a48559189960394b3a55498a46536c97e55398b8e0872366c39b073a155c26686cc898f0e6c008839f003e16b49009093098e153c49e845f0daa03a2a8dc1110405199e29d8666a1a70e6c0a6815721a62a2aa8cc5fd0bee0b3c38954ff893625d21a0c49b06814f9e9f3941e8b2f165c4df85a90b462a122cbc59b0b2d5296528821712ed216e289885a9c2b542c2e789910926127c70a899a8b2f16742cb94a4a5b7060c96d54eb8022008c00f801925ed53362668e14a97b16bc2ac92b0a963156490054ab89a23852547c39b1516545454c4a8587362a3ca8a8a84a94b0e6c0088023003e00644dc9515139152863a683190e91526618d8388a90b0e6ca2754678fae4c02a27c7792279512e10e812ca1a7154c8695375a74e2f8a86ec77921b94c062e281cf26e9141e2a285069c9f16ac72750dd8aaa4c02660c20b1981379e1b78de69c47124c7118a6e8d771a3c30986bb21ba54aa2c8c57f0b21511e3eb94fe8d9f1bcc6bb46c38d9e1b0aa1fc5590f6d25061e883a3128150662ce920f0a3624da9e7c2910d29359629e86551ac946a601a80d6832f14f40cb943299eb58dc285934099cf1bbc7d34cc1839e1f5c1b8835903fe0e4c1a38cc10691300e0948f9096ff127c3778340945750fc4ad40e38fae038a2b5c36119d615ac66d8a2b041a2b9a515d17319d22bc41f28ae719f6487c6738ce10caa1274a0c935119d915ae1b081e519d647846018ced15ce478467d921f0e2a33d47d3436199d62dfc2b594f1042e0d822b5c56b16fe2b9c1098b668ad733ac5bf8c61031a08642b58cdb0b5e2fa4281944519d24d7cb3284c9097a337466f8ce10a9637f467195150ee231ac8d4814d009a0c6451594232bfa4f3aa22c31f270915ae0c68ceb18c2336c2d7800917d24a9c9588a29037e337429185390ab2338c6748157063e15ac51596dd19d90666ade8198980733aca788c02a8370d748ce4b7f99d62b9c5bf8c60a83345cc2d788651f392dfe5bf917319d12dfe9188af10b5e020ca788b7f223252440048b6719c2338c66f8dfd17d14fc68cf95faa79f0db46765397863e45ba432c7d110c94e160df8da4a6ff107c20d83b7223d43a61e8849d0dde53349bf436184320d848745383adf604dc3aec6150eb94d461b59294a66f1c547c8531d89a61ba2980c16f0a09465e1ea919690570f4424a86f32bae20ac97d52ef82de493a975c55929794b2e3bc9128a55f0d44675526789321adc3e294430dde5adc4a2450f8f8a1e2424c842527521bbc9dc850f12a92bc65788cdca48b126407a9580a40b48dc4044af1a8d248142d79245292e2bc2922c71b22e216bc37294971f462ba635b8ae8a44f0c7c218522586da3432902d3c9292e2bb28ffc6f1270131b635b907a9807083c6018c6ca3770834ae151a98ee254543dc840725dd43a610c837b21d1468e2ac9221099a19ec8d185ab28cd466e1b49614a2df0da468651358b5a597a87ac4bd2e05432618f8d0c9ff318a4a2248b18a7a0e8c24a83d1116139be3dc81712621391e0df87f29c374c2c894913d0c3e01349888407098e1a1a704c4eb2955354e7aa82651e85354604e92332d1206c40c094ea9a9f07bc24c8519119d351e0178ff89a7f1c0c3554be38032008c0c58be29a6b5b0c7454d29898a119268ec2132b8534360df85412b7112c62d884b099830bbcb604cb9849a1604323881a896f12dca044c7b80f2055c8b74c0386f654c4874437fa8320dfa5bfc2172941065e8be81969603168cad74a2b837e4712514d119255e4c2a513c4cd2615237e86487090afa4f8245ac3e52c1a386a416c61b0e5e1b82401c6990e661b8a3d1c61f2775178639187a307e209a42f0402b831e00ac03f47cf845202ec02a881e8f4304ac07741a580be0694051479184e6481237ec0bd22691be644095488deb13bc7c546958082391a28ac043284511e629887b688eb10fc58c44718426020a224c3692c8510c60ab922687f7437c28243d586da522a1e9c557096a512ca0443ab8446087c0c1935687534d1429b4341a70650ea183c56f2d45071e980838682f71d5c3c4922482ef542c37f88ef118a467c9c28472826f055c27940e38b66139463587712a2a1fd402691072845016610e8306801301645bf8c03001204dc0ab80e2801304dc58080091a8e16bc0bd8d0d042e478cb3291190bba52446a78d1d1a7e124c25e8d291a6a0f4445a865b02ed05ee09b80091a8e2c040bd8d53038e31ec106822f86ee49120e3c369180606fc02c8b7f0012351c09b85af160205ec6a996651a3a152c8e296430632353c3b9874882f7300c02c8b7f0012351c09b8b0102f6) (q (ReplayFast.packedGroup 6 0x27264dc8a57088e285453b88ef2c9a23fc4e44a77a33e231c51e4a578b66519a509c36b26cd26e64a384470f3e285400885fd0c02008c00f85f70bde0064509878314ee295c63489c9151626e2634c78911fe23bc8cf8b6d8dfe0dac4054a57942a111c4a38a1314ee18043cf85ef0f0617f42fb8a5714ca2a2e3ab87190dfe41fa509ca09073e139c9ee8947148a284c22387892df2285253bc6010f3e17bc3c196a314ea3ea4102898094eb29a45458a99139a489c4d04a738f124e04405836b14c926ee53a8a7087570eaca604947935a26ec3ee93010b2a111c2a285cd128e282418f8a3d13cf23ec45094809377262c4b3c377039e007c00c81832d7e546a3f6c3510eae1fb24a3c7dd260216541bb81cf088e151450a93a7103214d4375820301ea173447788c5294e0e7c27393dd1425231e37f93808d9b1e244a389008b430dac2d045978bfa17dc3899596898f16b48b384c68147155c1cd8011073a00649e486cd099a106410b82150145111e2cb84471c2915d681e8a732d81111e51a8b6d0ab216fc4f384470aea29a43ca8a7726ea34744b94575888e28d48bb8a44888f279c5b68597146a28542fe801f0bee00644008c690b5a15d44638447021e31b42e989670e1e1bfc07e8f1492cf28d4634857518da26ec223801100322db410a80a50ba616b450a89e7118e0b2c754896712be01e44ba4cd58bfa007c7c6834898db007c22380190b2e043c4008a150dfe285463680fd1dfd31b62fe85f70e31111e5b68a350aea200450a85fd0bee085cae1870f088d26ee5b685751376085ca4b49bb96da31a42d785ef0bfa16b451a94cd0dbe20042fb870f0aea2854008801f01d626ec63686ef12f531b61cd8f9f1f0e3b142218976937715641cd8011073a006410a85d31375231e2ac839b00220e7400c84932656085c10a88c71377105cb2e8418918f529424a89748aeb2db463485ad13ce28d450a8a510aea126424a8a5f299a29322bac9e716da31a42d58a5709c216544d781bf142a16e42d78a650f8a16b452884250aea23644dd8955118e28d46368a5f299a33545268d1d1c1a14f409b898c98db1bbc97d8517273131a663489e7146a2db42ac8a150bae31b452b8e0b2cc6134c26784c9131a297c4d78a4d1bfa2942705cc6919ab279c4b94c6d946a52145b64c69946a2db48f1948515fa28d45b691e312ca2db451a80190b2e007c8f1810f142a478cb2f895f02ae0044011948502e603f477b4ba58a82168c435886d0cca214c5d294a1242d2a562df839f09ce16bc9cd49e7946a2db42ac8597142a00442fe8023003e17dc00c89e72b1e29dc522870f06da16fc54a898b17c605e43c2934d12b645a4a0f89ac952b1bbc7d3821312dd29de51a85fd0bee1e5438995f493cf52c450994cd141a12544b794cd141a52c450984d307365214ac68a1c936306fc0f5459792de165c51a89b1144a156410691f513ce29dcaac820d22e617bc2fe855923ea46ec36f8a15073617dc8f0870f152a2a64a4b8e0b0de61adc82f4a779506478452849e78ab208348fa91bb142a17f42fb88010e1e284c8dd8a770dfe279a53bc4930932454c52f49e7841a45cc2f785fd0ab247d48dd86df13ce133c8a9906b14be1adc53249e7945a28f44d681d7141926c62cb8a35142a26c44f38a7716da45cc8dd8a2d147a26b42d2835124cd2db62cb8a2494ef165c53b49e793ce29de1068a2493cf28942ac91f5142526c62cb8a351362279c5488a8314db16b410690c0936326c44f3d695146926c621b8597146a28542fe85f70bde2a448dd820d152a1c3c8b98a990dbe1bcc6364597946a26c42cb96951489165e2cb896f1362284c50a84970b321bfc4ef96f91f660d9c4f380f52c2e51aa4f3d4c1041628224efc4970b32142c28b85cb27aa4bea4d8c597142626c44ef800893c7027485649df942a125c2cc8e1518d2173a4d8c96f0b2e28d450a94ab14de26c44ef89e32d261bfc4f349e3942a28d42cb896f295629bc4d896932956278c2a18a6d2b4223bc462930e94db4c7c54149df93be29b42a18cd5263e2db2536d4ab2d26278e98f8a7693bf52ac4ef49b1a95629bc50a86eb1362277e4f18cd513bd26c6a5589b114da150c5378a150bfa17dc5b688010e312db654187950fba2db24d8d4ab14de28542fe85f7136245dc38c49b18dd633542cc8425295626c49518a4c936333544d8565d8d02028aaacd69514d151762ae841ca63f03f437f836f0aca2032951c1bf2cb9224e2cc88928b2f28d42cb896e8fcb1f9494950d381fa455a780d4411341269632c92a28b2f165cb598a3c8b2f165c4d28a1526c229122cbc5971c2b0044011801f003255624e8c8f110be27424a9c39b12a52746a30837d24d126963ee8597142a0e6c2fe801f0bee00649f08713022e56443998d19025e274407e8f008b2f28542fe85f70b2e5a5438c84471489165e2fe85f7134a165c3ca871323b9165e4d2820b142a17f42fb870f14120e7c27393dd147a0044011801f00324bdc52287c5040a171c2cb8e1506a223c48c387f10d5a262c522839f09ce4f7486980cd2db9434e1028011004651742d88173143a00240ab931e934b0e6cac8820b19b65a541cd9591040a171c2cb839f09ce4f7450a96f31a321ab44d28e1511e2217c8c38a3d06a25bdc3f889a121a6) (ReplayFast.packedGroup 6 0x18042f780110f0613dc300810f0bde111c3cf80110f06393c2d5854f0e9a0294a758a150046165c05185d6822f05e490440a38b8e111c50a80a3098225d44bd89810a92195427387892209028ea7580a5037e043c2238a1509b21e7c2dc966912fe25dc4c085a90a1d008e26380a32616124c4af8977084a25d41e880fd2af65102008c10f147a111c087801100461e7c0518ffd0bde1d5c08b9597212609044bd91ef12ed045e2238a15014a043c00880230eae07943cf80a31ffa155c2df85fd0c0217dc2f7879d0e1e2f8c10a91711f4a045c36f8fa10d6e25ea011c39b227a2872008c39b227a28740878a3d088e029408794eb142a3c8c1cd913d0022008c0b98361132226ec53881571e56085c4ba4361873644f41b0838f0ac6131c53945638022008c0b9879f2d12573432a856314f62bf42bac5fd0bde15d22b1c757133e055c793821712fd0e3e008839b227a008c0b9837b0f3e158c2ea84c72b9a0e3c4cf8a9302ae195479d45d580220e6c89e802302e6265c0ab94a51e550e3e008839b227a008c0b9879f2b9a0e3c4cd817902ae4c3479b83ef1e75158e1cd913d0f3e29ec2638a872b9a0e3e32a907886c30e6c89e8361143a00441cd913d004605cc1d18f891e6e085c0ab895e86c30044011817307360d843ab83a312fe267c10b89ea86c3125421b879f0bfa17bc5448afd042e0d8436f96892b9a48f21b0c21709a63e5208bca7f0dde2a0a087c0a5142a043c08b8361071e26bc4df95892b3e27344da931e871f0d8408b810f014a111c50a838f059e38a452d8a510a8a109424b95a111de231407e93d10ef50e3e08b8973014a043c50a838f2b1227a4acf931f13010e3e4bc8361821e1f8c05281e506c1045e08787e3014a079408b8361ad0a0d820bdd0d303762db208bc01f014a079400c810f022e0dec2238a15071e020c714821d144a029450a80110046007c00c8e2302f64bda1c7c37b03ca5a82087c0090baa567c50485d52b3e158c052810f088e020c0528a1512f20e3c4b245d5821e17f42fb85d48ac7043c2fe85f70ac617563878a2d142a339c5224563821e5522280c52325f9043e0528447021e1404512896f135a28b43cf801100463ff423895cd141a56f44c581730caa56e450e45018012043c0528a15093e28240bd89ac821f02942238a15021e158c2ea8501138517562a281bf2b6223bc86b90d28ac7111c052810f0a8a567c50a89cd2b6223bc86b856304223c022b1c10f014a567c2b18a14821f17f42fb959f0e1e17540878a91042e26022eaca8d042e25ea087ca150022008c377810f29e2085cade81731e82257c4b2815715f9043e50a86ef0736418c05281e5003e006478f810f0236049c77a9071087e29f4b8289fa8ac72604b24931e8a03127c98f438f893e05ee2ce80fd06d2375a052c38f1c2a073c00f8019014a17542b18a08814b251c2b18a15088e385428080a502f614d429281cf152a1e7c8fa8ffd29b6477471e865b14ca294452f954d1499196e3cf95cd0592196c7cc4947888e385428080a502f61494b128e15039e158c00f801912e6175608894b48ac7111c70a85010baa073c54a85628d4f37d4182913c8bab385405281f38a6a4e9a0bdc535039e2a540f9817b2746158e4c58a3d148a0c7c2a6839b0022008c00f801925ee489c36695e71439029670a801f003202941bb920d26ae08340884539863e262a052ce15014a05ec8fd8a0882f7083c50440a5888e1e7c70a85c52b9e153c2ab817b041a17542808011003202941bd8e15039e2a542238a750c021e7c2f78783142a0e6c2fe85f70e321bfc75a907f20e2418c1f689ba82f7111c3cf8e150b8a573c2a78539039e2a54280908506ce28f450e898b148a0c7c0bd45019c2a1714223879f030614041c7855b2b9d0e3e1c78a248a03259c70a44e79192255c874438f9c2a251c1038a69088e171c2e2879f142a007c00c83711392082c1c7856302224d5c2808a0d0a6a1d341aa954509ce111c9ba96a289cf17dc2fe801f003204449ab8535274e1c6450a94ff039e171c1cf84e727ba1f5c26b834920e20a3c70b8e3c8a0326e41c7c9c904160dc40e78a690736007c00c838f02224d5c2928535274e26843538500934317dc2fe87190b8e29bc50a46a793920e3c1058371039e29a42e385c5088e28541cd85fd003e17dc00c811126ae14d49d3871913421a9c8e68a6f8afa16c466a8a6f09ae38f483849a1932251e49c489a093930dc400f8019298204445348371298203d44e48cc123fa0e6c1cf85fd003e17bc1aa93a7023a0b0c167828f0dc22a04a6484669503111c2a28a1514de2914b2988ef14ef1bfcb0b49c9839e47ec2928371073617f400f8355139129a6223896f06e2082ca6091fb0a4a29a43cf85f70bde0b24167868494e729ec3ab8a8094d30e6c1ce8417024610724f4c49712ed27264f48a6913921402534c35505f20b0ca3a49e986aa0e6c2fe801f239a2726a6482c3051d1a9e1aa879f029a0be41a183470fba573c0ba89ad003e24dc19086a713d126e6223898b0a8a28744d6898d82ae4d3a4a3ce15088e17143cf8a15128e26e44e48a6914ee263452b89af10ae23bc8cf86ff14e527264a384471372295c4e48a99139a23fc47d88a115162684634c31f29012a2e22385c50f3e29de0c185552b9d)))) (q (q (ReplayFast.packedGroup 6 0x4c2204fc32b013e4ce23e4c20d22e51e0e3e493eb0fe11d1696987f083871d143c141c18ab253d2039c1db03be064401481c3038201cc8c1489f870a225c44f919f239633d2726cd4921063502147c28f0cf2074c2c94e4b8a6a148c09d8139037139265eb831d180939066e690d506362e0271fc529286d38f69b88202812f0ca404b4e2b8aba1e5496e4e2986e20d541c94e238b524cf2710c20903065a3a70cc561065a4a724dac3771369385602e84830246375a706c71d2ac1382e30880350759375e06181109b9b32b486a8cba9b7f189c14e869508a20a7487790df04f6107a6dcc60d04ce42026c5c8332c4d34fe5a586f31689339e02b825900f9335600583cc959717a45654c6d8902200a274c76309d12ede2da8464902704749e041f986561efa060c23106723732032c6390d321c4440988112a7e187c5db81f900ca55f40608593220e54141204bb78c3e42ec29b86830aa60f2cb06957d03ee441a5d9c5b125c12ec6310827b0d0d0196032910895db188413d868495d3157420c4acd8f02475a54ccbb3291214ec2a08bb694bf297c3454a7d94fa3a2a54ac6b71afd2a4e1ce801112ce00643848490950f149454391649523187c30e91cc951b497c3f84a8b856e3fca544c7950ab21d24543c61d0f7d29f653e8fee950716a43e1857d10be461c0ef92bd0fdd2a06b328218908701e432c884294ff0aa41588ff094fb099c7d746ab86da38ac9a0423f847e1aac72441f583ea049c10f4677865619da53dc61f223529e6204936494eb2ec406c426d84da1602447c83f111d29ce27285270a3e2124b068043083d08fe21f823e94e320f443c8a9a94df162c2c4835294d3010c4244a658c1a096c319866094bf187c20c4a5b8276175a528c733149b1a643894a2d80aa01f250ac2711b8928362c384e50af224f41e344a9887a12a2407c35123011aae2218e3e890317a42f58710847f110472041ad944620920d0c2450549006600c801f021906761559004818b06840fa838d141a0de40fa838d035a17042408125043e174c29482190ab611f429a833b09760b6416b923b018a067440781f1002e0064033808b26fa0a7411f86ab244528360fa8125034248ec1c695f506f127ae29e9228939b469cac941a1871a04940fa821903ea0e341bc80c503ea04940d685c1071a087c4e696570ab60b5c16c85d70af615f44f58815090e068c29b81e3034208f414249fb9632129458e49eb8a62204c24449e986a206fca3149bf937e3b8c82e844120c111d61f684749393161c24449bf937e41bc21f8ef2937f10f42218ee8927f23ac42992b491a70e1c8ae8808818b0e340d6812503ea031410f965706f1233676b88cd1db10316092838d05ae0d6c06248cd887a3b52257c711228a44c20cec8cd08fa175a062c38d024a0b6413d828105060b5c0d681f50432087c2ad819d036e14ac03281f1021a02f406180c5054a186c4df89c8833b0e3409281f50432087c2ad82d904f60b5c0d6819d017a030c06080c5054a186c4df89c90b122734aee419d871a04940fa8219033a05bc25789cd06f112be0fa8125021a01a41c68219043e156c16c828305ae55f40d685c10a6e521c46984af0af6174c2d690bf091255ac4099145127d12be46982d72afa175c2e0847d095e12d419d80eb127d27362c485290af20e3409281f50432087c2ad88152476175a4e4c219043e156ca7a821f0b8227242be85d30b5e12242988dff2bb927262c987d721f9270e31b9122937f186c91d89bb0bad178e2f18288937716b42d7824091a71e541bc433b867a0cea254c99707da22a446984a8829305240b949b987d6176a2e8c5d10b36428a4dac1cf286926be1e294152c8926b62b58ae915d924d639c94a88ec30db449a403980721d824d0c5352cf5160e0198582810300bc040478389461e0a2edc03b0bb5263629d898c933f16a4b7b499b83ca54e2458c59f11611f6e3ed8d3e826f150409b49978c2259f2333c5990ccd26463ca943e905b1a64416498b8a825bea13ac2752a8526062ce8d8a8e1f0e7c387412d8fc604b24bfce4b002125ee726801092f30a6c6dc4977854636fa354c0c90d5125262d8894892eb386400849679c4200424b2ca790021257e0089274928f1f748f848438a962b323cec57b21a11e0e29f93028ef714fc7b8471f89325602387d40700211b7e2d88f828cb71cac4fb943a8c0316749f345ef807a503a2edc619284e08e22ead0751fbe099c75945b98c2642022cbc597291a5ae22cbc0330882034a2b1cfbf04c23eb229cc5b11fed137626c85db09b9143e74e82591f85131e2e285930a5607f2224c6132a55111e4218838871f3e9c7ca871f1f450d862ce8dd6832b483429a91dc821f0da463b40fb86d64632052c0b101f6460a011c2130329004622394eb142a0294008802311fe23bc86b81bf1412028e07e962c8047111c052810f29d600440df802301460d84532899f063e0e3c8b78a88871f267c2a6839b1bea053422443618022282422394eb00460d8429c898b086228721b0c447014a53ac1a885a9021e004401180a3037e0e6c6fa913d029a1d340ef886111d6214ca6b898a81470794a258a5a8047289422380a5002211c44b74011802228940878a3d0046291405293611429008e4b795192b2d004608784470f3e) (q (ReplayFast.packedGroup 6 0x55c63f83510fca47bc21e87f0a3df0d443f281db088617428f1cec7220b379c5c14f9f89da10dc29d8c2d11e2461c42f8b5f16b60d4435b95771f3e33e68c388bf0d6e33e4abb4f9f8fca174267cc4ef2c55042e0858024821f35040878b7a8fb7488c14687da821f33e45d7810f043a3e7c63b410fa36633e464991e32cae043c896831f220a40f41c15105a20a225a8f1d12d063e47bc6a14cf99a822dec8f18377192646cc67c8baf03e64e9c111853523e304949ab51e3992646cc67c8d45063e0dac9388d3c99f333e48f181f299f344b46a28d4319370dac3e283512d0d325e1ae92d6992700246a08cf9175e46cc8f88afd23fa156c109921b1926487c25e91fb0b5e1762649d1fd2436324cafc81292d75324ea8e8d250426156c8fd8c97193616bca108c92a4375afc63b51fd88e22bf28fdcc9b2a3a34942d38c992e060d4493384bd192d324e8488c92a3e346cc69e84c715fa23fc477919f2d52351425287dd10d232d415f8ce2a147041403743ab86ee0eaa67cccf900112a0654094689c7f073c3eb85af0b7e0ddc90d8e3f0e96148c294879b29ea4c8267cccf916f534c624e935099f335048d98cf91a62428c8f896971a8947c611791e3841a2bf2851d1b3063e428a698c00916f635046988afca1474e1463b4d31a36634f485184a519f21f5c67196971a8a21a415f8cb499f335045bd80091a8646cc8f18afd06a20c7c69891ef041a3de4a48835b19f147be6a296cf18ed34c618f9481112e435c4628ec718ee083490f920d06ee5304698852501ea47d4abf8d24a3c746cc1a8831f1a7a4a3c42b51b3975e342223bc72912362474462918725e611da8ced19f01f546360f282190259460e0bc96a4a30306fc9c35167abaa4e7ca2048b98fce1c9a42cc859117145762af9153813a5822898c64b1d153a760b58e9ca25b1f8c891d6850ad5441686b9104a23712d42ef510b899e12647c841d78932075a6ffc7952a1a37fa67ccd250dca33e47d15109ab16136a882cc77288234c2880c57b0b1a1fe286ac2b90e5143460df9318a17f18e43df50a3898e34f2835ca5f083d418624e92c0a0bf0e3481d4ffd821200427f8c57d0b1a11827e1c5ff0049365e04e91b2988f1e246c944c7898e2ffa509c0fd2659131e2638d251fe2311c6cb8d091f86284cb828ce29f8731dcb5f8afc942735146a18a131a81365e50e8afc99fb0dac67e4a1d943a28649b98c7699fb0d4444f4c479fe2131c6928cfd1a1206fc2ce83691256350493c8cb5188e338a67eccfd1c1e34246becde71a8533f66be835d06b63ff4675865119f935f682f8d7d19c641847e18de71b2d41863b98ee2a0bf06fc2ce919d1ffa55944958385207b0d446a14d7d837e35e46be836f0de2522c47795b10a1a142c98b81e89ffb35f46348d7a9fef12440084ff19a4a131c7f88ff71a8a0dcc1aa8afd064a08441c94ff7840e31dc7e1880106f65624b7e8d4128fa23fc477919f1cb13fc68bb8d45040e31dcb598fc38b3a06fc1b791b10f8a350a6f3c3690f5131a62ce8de6898f131c5bd8baf1a862ffc42b88fb114223bc86b8d0906a2285c50d8ec718ee249c6a2969518d23502428c0dd10a12ebe67182c315f92a663599454898f34942638bff16f616d442b88f311d60d7454c8d45175e00240cd8d4119c65af43a69403196a311e15f8afc95330d743eb8d0910ae23cc47585b5153235043c492592c212a661ae87731dc6338a263d59f1f8635143eb8d250b6a171c0cd8a992b122dec263820b15f9131e1b881cf03fe131c07a842308563fdc6228c4718721bbc24f8ff12c2e232c47789590b96159c9ca4ff781ea215c47788c5001234c47f8c6ef2a2d3f0eacf8d4516f62ffc9ad8c769f7f547c7d84fb386de5a32668c56719a107ce0f9920c9f5f1f7471fc1cf0b8a0ddc9d38e3f0e953eb63a6864b13213e9637896809d1702747454fa186ba4a027cfc08315f93a2612d8e88928b1aa419d48bd8dde1f142d286b7084a5adc45e894529b926962a5807913493e366048d231a7634bc6a28dfd001125f62ad8209030606ca4b0c5ad22911c1e4be896106a225c2346c7070d193e2625095069f0f3a847e3826720893e0e084970a985b30b42e64f7188822332451c54711450cbe108832f27c93da602b863329593cee3eb834a9e2b0e7c78a40cb8af615fc0654f378afe0d2a795c39d073e12240084f2785c6442a23cc52108f13c8e19394568fa751cc12347698ed2180a2cfc59f13d51da62d987d30ed21fe278ac39d1e2a00421acc3591c4d0146ae080509e3f003c010817324c91a2627286889e2b12fc2454f018212567277fc5450b951cbe34c872f22593bde2f4937a8d0b45dc1b9868512521e6c40d4e6986e63e026a9ce691aa63d42734ce691ed2095c7a44e6984b6097c7a24e679cce096c73445018a024a62774c371072527f637589fc95c701740898111039a53e4b364add95c22b7435b8ae29dc71f5c76cc5b524693b5e57084a515b93b5615e82c315ad3b16192832301553a76108809103611aae2d885532399183e30791008a230db49a0878d0f1e14443e285bb0b5206fc48686ab2e0221ac8c38827133e1a44307843b22011aae0df86aa96d71f745b54e8b8abe4b8a727c4b90e2521a647f88f51242167418e961b218e21a49384cf5894a) (ReplayFast.packedGroup 6 0x25e0b58096a20b05146cb96bf1605233e07e83d1093a233a6cbc1451b2e2e02509c49d142543fe1ad903a9b2f43fc6cb814518fa0da491a8ec72c2a0d3c4358d550cca470c3a6898aa1ff365c0a281f3041a2c0a6cbc14517022b540a28d96992f1f7464b4f1f86d231f26cbcd4913a231f26c7c5a3242e2ee68be8136975704d409094c0974b04243cd90b8973b01746eb4ad586f626760f982231333049446f47678ece47724cad2fd0d8e488a4c7c35b1f61260e1bb874a91bf4e9c3b3c3770a6a4d5a2c8c03d2cde03aa1d3c5911b9d0c4e7c38ca8828b0c4c1d381448c030d44582418183563de200ac015030250721d3c795065a0e9ca974313828a180418946bf98b631c49c68c728c03237c00885590f2a0dec30081e5256215e42be857f27c2205c381870506ce1afc3b3898e8d7f05e45d294948c030dec30088df002215643ca9693274e1c0c38292b1130646f42bc86be931f237c00894b10ab2468c3a493e922821d343258999132a22c44c7460191be00442ac879506f65a4c3ee93a70e061c1495885790afe18043b3c6bf05fe373c8de46bf8f2a4e9c46f80110ab2170c4c891a522d6005c010818b12bd180646f8011296215643ca91a325d645044ee89cf271a2782189c1450d7e0c4c3b9874d03ca1e54276969327461c0c3828a8906ce46f43008f1f0632492456a8351133918061ad89ee862738ac6c781e50f2a13b4b4993a30ece46943848a8906ce0c4c18c8d0d15aa0d447948bb9173a2eac24d860095ab46ac5be43138626516a35fc6bf02892a261cf8a928eef1c2400843138466003c010822d02e60c4a35fc795274e1d9c35f86ed86a231fa35fc795274e4e8c1b386bf06321bb23b3d6930e1200443ee879506ba1dcc0cd86cb0afe373c4a346eda35631e235fd6930e1200443ca93a70e0a1c0c1d387b913aa46f21d3c7372d25051600481450d7e0e9a2fac5f522091afe35f87952bea1bb42b0832d0f7e192c3a487671512383c3bb81bf160a25bc4b58351284a2b4e5d38afa8eef1e54afa86eb24d60d9c56a8351070a22747d6892115a61cac24991c08ddb1e542b0832d0f7e2a243a482132e06598c25e857d0afe20548b68d970362478c17c90b906951afe2b087950b86060c87f96bb247215e429b84012dd51a063ec93e0874f1a041d381452d2a383c5678de716091a061d38afe88e7192448a43a780120514239853b0b46173447d88a10f2a4e8c1b395f50dd61f74b5f88f5124223c433288ef21ae15841968e19074e1efc3a687770ece192c8b68917240e365c0a683a1036e4f7c0ba941f224e1cac1a88493094e106464a43a7865a5afc29d85a30b9a23d449088fb114223cc95b88ef21ae15843ca87bd234a192c340912706a232f463f8a37147606fc05183691a7226c40f480f501ee03e428c817d2336576469084a728a253dc1f9872b00ee0e9c1d186ed1042244435f519b947a28e432586eb284a1cac33a84a71a41449e3258795224e0e1433a836706d2206c4ec89d50dd65094395849f18e91a063ca8561065a1ef432596bf0d02449c1a89147857e33aa893c38506ce0da440d92c318e124b62c581fa88ff15fc0fd4473828a15843ca832d0f761ddc3df84730fba45b46cb879527460d9c70c847f0e1f0d446a5447f9c32352c1c288990ac20cb43dd874d1c4605340db81752d3e31e2239c32d0ac24b6c1f1ca2124f50516239870f028a2aac0a2855906f65a5410c9147029e43041b3857d0b5a4f843758aaf06a20e147d68aa4828b0decb4a8219218215fc2be85792656055c2768f2d27c215643ca85c32a0605148f185370c8611fc1f190b908020d2c17687be8e1f11cc55084730e1e5a544e88ace8e1f1e54afa87dd2d2a0dec8cd82d905ae066c1ae97050ee646941959127254215fc6e784df0f721a64387892ca46b0da4580519ba33631e2914d6151a95486ea6c8686a3c70c2417e8748a20b17ec3894f6982124952239d69508e533160848cc4985b196439549a5893a26925acc3f11ed111ce5ac8473185a5acc6394c2da5d20d9c61696b316ed11ce5ac8473220a15648fe8b76a20b2d642398b55220a2df2239d1e308e6156463991fd89924702239d1e30012055c2d18c7910ae263447788f1118a217c3329187026e0e8463f8c7306a21f940ef81db0fe215c406686ad08c613142598c7118ea1bcc23951e382f227448cd8ba51d8d466e8cd8d4a93a305e40df928d13a2215a6a7c0fd1a9d2d668f18b588feb16bc9f187d10ee61d244c887f5065642c28f7c4a50e55478e8f1929b27c61bac5be853b2b62002447a84a512422d9c39486ad2541478e974836727c630b494d86eb0ee60d743fb86ad18f2215c47a8921001233e62528728985b06fc9628d0d02f24a345d2831b19ca0afc65b4b59985a33e463f879506a2478c5ad8b5924d657d41b386eb070a3eb635b8899113a461c49095771f5a1c9a8f1c3510b46055c935836723de4a4c0048a8d8d6e2a3267ccc2d23c62e0c0df85a306a22df48fd81df00120d441b481bf174e518c1c28b7901ea22648508cf909462dd28fdc36923df217c44c8384a3c730b4763817923c62e946a551e3a4ee58527cfc6b70e4d30b621b84ed0a7630b447790d723c647bc5ad84a51f3d47be27684370a7630b447891870cca217c2d1898b026e))) (q (ReplayFast.packedGroup 6 0x179c37895fb0f0a1ef432591ef15ce5af457c45e7813e046c3eb835d039e373c48b84f3ae163ff49b941dd8236027c0a285e71a9a0cb43b9837b09e60b6416b96bd174605340ee44f386f60de46a686f106d60d74196877309da13cc0a6831719ca5af47bf93d91e62075463c83d512361b14afd895b22d2427c0ba8673026a5a3a362cd270ac21e1428d87bd03de192c699872b0946454c68d44f38ee63394b5e81dd8de2168c6938c79037e1fbc1ea885d11aa246c0ee84f3087e4db22f3c09f02361f5c1ae81cf1b9e28949b98afe817313a43b985b527561b5c84486c523da19b43de409f813e051405c8b850bce1bc48cb8b548bcf2df405cc09f028a34b41b586f11112380c2f382bf13a202e462d851b063651822f3c09f028a34b42f38888813f046c0a2809f1f222a84444c11b0fc6168c0ab836b0de2222457f4f91828a046c1ae809f0ee63e445be836b0de2420c47788fb11ea2d9c8cf88a112423b8c15f95fb070e2ddc5b18785063247bc32586590f7a15745ba4f91828a046c04f87e30b46055c1b586f10bce222684180b911de23c43c7878d1112467c3328809026e1f341ca875d044e0aee11482ba8bcf1bc41b5811b0a821f8c2d18ce51446287c15f8cb70636179c1c3409f9a9a2e1458385a3210623c43328137074223ec45088ef118a055c1ae877319da3b8c697934b1a46027c65f831b126e0e1c0ba836726ae03d4084957f1a7534b66968b849eff05ac7bf44e98fae1e4c17284e89eff0d9412183169efb16d48e94f5d95422b3c4e88afe9d7f19649364e0398c227446724d2d9a9a27446404c638cce118c23283b527150a1e2c4858b050d300e11e8e031487318c186406d8a6e192403647f38b461fca51bd1ed0f79245e0a28b068fe71fcc99a898a8ebb420c47886650a761d7208dc145023628dc582475d922e1d742794a3f97423de251dc35b18c128de00483511b2e2c1a4a7c6f1232d2386264964690cf055c0fe48638f76443c3df47ef86da143428581e9037657ea2f3c8d3112e22643e687cb233e19949c1878f262907f61b581fd26d60e121f3c61b0f21046e1f3814502360dec6ac85e72a3a084c0048d2d06d61bc43f7837918fe3dfc7d2871509020d3c1d384bd048217747bd8f7d299211041498ebe8fdf547469680090426487cafc87151a72126460145e7828a046c1f38d590ab2168c0048a3714762e0c2a0836b0de2179c63f81bf1e524c64a4592090f1e1e3446a8f5c8bcf002490f820d0e2a34e48fa8d2d1bfa12642f38d2087cf046c1f3863586a21f140fe800887cf05141bd863503ca0de41f3821325550f9e0a2800907ce2e1231ac5590c6a54740048c811a5e487cafc86b7248a34ea31ac4ed1902487c106871523ea00245c28d3b1a5e3e34379910a8bcf133c7c843e7837e16f41a881450b4613840ab85411c8e05e40ef874d0ea61d6c5218a3f10ba2184431886710a62364490894f235e064c09b878306320c6c03883a1197e4ce469183e707da0fbc470872b0c6a179a08dc14502360d446ac8d4b0a76420c47788f1233e19947f487ef18fe465c37880089fd3168c0048a3714762e0c1b586f1262a20243c7878d1ebb1f349c1411b82363fa47ae51058a765a9a7f4c37b06f23fa41b6903b06b644143288ceaa20b25446a54fe99a9a379c6ac4f758ca22e0a7aec11b0b4631e4640853b1eb537be1b58c809a9f0aac7ae4a8986d61f14902411b82361fbe2b081832e16081419681210371046e004811b1bde353c2d181570a824a4c3f7908311de23c48cf9187151235647adc36b2d4d2a263f886b701f634ba3f7cd4b1a4e35341b58a8c8e8b168c5448745129a15cc3f74f5386b633aa08dc11b0b46353c0ef81571bdf2e0c5c28d9786d647426a7c85d10be467c47890831a96325e07d8d4c8e8b168c3f98a8917062e144a6915883fb1bc41b59204823700242b981cf0b46325c6f785730ae2168c0fe811b1a9634e47f48d5883fb15cc2b88b85282e2df208dc7150ae6168c2a08f5302360d9cb538d331b2e353208dc5410b46080c0fe81270236353cb1b88f10cca461c3a281369a9f34cc6a686ff1a9d3d4e0ba9165063251846998d4d0dfe39361b588d29bdf0424662842b09664274290853107ba12343db87bb09020cac3434d978dde48126a7c36b20a9325e3a68a89129a1fbe3f78d4b131a2e0a544d1cb11ae420c4c58b7c946b12949b6492b8abe02744f1816b2c111b2e40b83671a9d07ae1b294ae828b07ac0a28d971bde084c8b54145828a1b2c3edc3511aa91b2e8a08d9703d605145818d550ab6170c011951d04260afc0048d2b0d6e0d6cb4d8deb1eea31f4adb95c9037e0da4a318f5305523d6a333c6db2a750e9e1a8856a848b1dac1b287d11512528c36986cb0af60e9c8db87db2be907ae64b8351069e45040a291051b2e168c276814b1a92393463e8d550a7623bc47888f311ea06fc1b4892b0ed6435c42f8665256e248405181eb283e34dc07a8b0302ea14640ac82bf1a5632ec1c38319048a0b1c0048667094a14ec2d181dd09e64d2c2218d1f22621cb2122ca351462091412194252bb2452c68f8493097e0e8cafe80088ccf053418b89e30e9a199c68f476b8ed6469264bd105028a168c6a48c7d0a760da4b534777992e1ddc98d516b828a2c0a8a0c14519d1) (q (ReplayFast.packedGroup 6 0x4a641098d9b21ea179e3788b8e87c70f8c2f3807306f62e04720916e8bcf046c268c2bf074d0f8e08d835100e60f8c109855b2532052c6518a972e160416082819a87c7046c1d38351023601cc1f196851aa90f8e052811b00e6051415f837b18fa002419b8e41041a487c37887151ed5075603981d507c62c0c052811b00e6084c268923112a23552268c0a506da06fc43883850a36225c8cf84a1abf600221f1c1d500e62c0c0398c7d0296046c039970b020a28c40cdc213030646b490f80110335076e194809b27a507560ea80a506da2c040398b8083ab076c0ea807318fa029408d8073243e33ec69b8d550dfe2a220eac0a500e60754556886716610756052811b00e607545ae836b243e2ea4a7783e283ab055c0fe8008833748b4012816b12f9046e08d80a500e6179c0cd81d500e600244a78c7c8337179c039819b03ab0b1c581419b83aa02940cd811b0bce0dac25087d7210623bc8cf807303d6002469586f1262a277c69b8f83160507562f3807306f61a440ea82c1066d0756052819b0236179c25086910da60dac84188f10cca217c1a8834f00e6168c1bd8a33145e2e040ea8157131a46d409b874d1dc634ac5819433087e110c68f84d1059a39048174691814a066c08d85e706d612843eb908311ea2484478866510be0d4403985a303d628cc5178b81001234ac0ea91b5026e1bc451a45e780e633a2250c35100e63552214ca43061d076e0398b028337046c052853b0b463d6a08dc0731a91029603981451aad027e04e84d12ddd01ce03981db0236027c05284291a3a066c30094b1065a468c68e819b160a0db40df832d0b4613b4486874d0f725814338878515ce0f149a0835b207e2554277942c88533474567434182d6090c18640a583b6027c08d8073033602941a88b05013e01cc0cd811b03b61b5c052c34106da1c6c2d180a5220a02de0cd8d4a814b0db40df85bb0b461384328890d0f8a1d6cb808a1f144614444aa895b10be461c413916903be510c05b86911362056c0a9843b0d7a0294214890e8683066c376836b033631fc1968c790a76462c908874d2e0d0c26250926c83b701cc08d809f028a076c0cdc7d70ee60cb470c91db06ba066c3388c670fee15fc360873b1b9e3cac8f641db83b6347458341db9ab232046a686c50f5101ce2f381db023605140398b8516aa0c64b678b8280e7076c18c811b028a0c24912809f00e652c40ed811b06821d343a9832b0d7d0d0663f83510fe501ce0ed811b18f20cac0394309863245bc64041db813e150404f811b028a0d04184875d00e7420c479885311e2461c332885f0b46203c63f8b5513a6275c62d83512886055c09b831b03b6110c039475d828a027c08d834106121d74a5891a30d7e0db442e895117052176b0a8d0d0fdf0c6c65e46bf8d7e2d52184c7ef19020c24a5891a3170a32fc697938d1a45203e328814317050d061a08145013e046c3f785c71eba203c7ba8b54901f050c1638c60900f0d6c60147ef8b8e34b21a0c145013e046c1a0809f0236168c3ae94b123464efc975874d0f0a0b041d3836b101e1fbc7238c7e8fdf0b3442e475d8eba31e49148b7c8ebb0db463c43419a9a0dec1a0932b059a0862184d5e306110d062698b06861332746cc96151775046e04f811b0612476c19687730fae073c1ae8c670fee373c39d8f2b25010c2608d809f0682060c10492390afe07ec9e491bb0ac20cb471093d300ba378c9df83091ef20b041d341d5a10623bc8cf85a30ae6075440488070dee1bec3c6875c86830d040a28b0715fe33f458243e3a46e2db21a0c11b06823e0c3f78011040a060c2b0832d24f65a3c1f19643029a4d2c50547ef802215841968a1124f50f8e0088561065a0f8a1a0c09f02363e0cb858145002203d42b084ed065a49ecb2185f1001e0f2cac889f513e628044fc86ff0681046e08d929b0fde027c08d91bb15412176a5893b50e9a2ddc55785a312022dd44a688d713d51fbe04f811b237605143f7874d131623644a58b0712022c123f7c09f023646eca588753013e4ed457c8af7271a2b5a3a9c157296215642d191a3099a19ec18c87b70a625bbc20b807107422ee40c8474586364a12307c67b0aba37ea08dc11b0bcf027c2a0c37b0ee65aac9da850283bb0dac37f81dd16d9046e04f81450236183c582811b0c1e0d443a28aa10ea61f141a8871b0b46055c2a08aff2c6e23bc478919f10be19948c381db026e267c1ca844306d6484440489690bcd183e3078b8319fa2df2307c5a30a82183c6a5836b2d4e1b5e16392ae8c1f15040ab871b0b460d443e287f30ea60c1cb1b88ef11e2467c42f8665230e076c09b899f019a110c1ca83a10d5a3464507836b242220242f3c78f0dee183a183c2c719c9046e2d18d591a9a2e141a8853b2c6e055c478885f0cca461c94981db026e1fc4066844307421ab46978d19160d027e04f929b0235027e04f800883bb0c1c404409f8bce077484188f5124223bc8cf809f065a046c3b98561028a1b5c37895fb232e1e1463087bd2d7a192c8f78c728daf33b4583832d0ee63dfcb5e86c5210623cc95b88ef21ae14ec2b084ed190234bc0df80a3283e129415f8d3b0a3232fc8a98ebf1a451b161b48c808bcf077484188f5124223bc8cf809f065a046c3b985610fae0d740e78dcf09e6) (ReplayFast.packedGroup 6 0x4eac05c86c705c24eb451b43459bde32040048c6b065654541d0817116de154c4f685b30b3a1dcc4ea8b550172151c42b93ab275a31cc47886ad0f7a129445f87852c5251920fec09f031631dc00495650b3a131c25285cf11de435c8cf941f1a8a146c72c418b8f2a1f440c58c6b229e0bf490c418b9c1e4ba41b3809f18ee4a345bd409f813e34f463c95e316de062c2588b7d037e05e4920418ba19e2bfa04fc7d11a7a31ac90c82fd22a1005e0a2837b013e087c03981fd0ca2005c1a8818b0dda1c3c0a18aae8317005c1a8837b043e062c57e8345178617446cc43458ef2154c6d1837b0f2a2f8c2858707128d062e65386771931005e00b8acf15fa203c4008344802f19ec57e86910b3a2c1c3bc855309ca368c3ca8be30a16251c00b80210316257c38493e12cfe15f41b391d7029a24bc4c346919a9a1de42a98da30f2a2f8c2858a21128d19ee1bd821f18ee320433bc7790aa613946d187951c562f8c28593a5251202acb3986c1128d194657e85a7865a15843bc816f25de43740d890390b4d142e2a987750ce21eda05bc5430b99027e2858779028a07f43b8869102de0cb497790dd016e027c878831714763d4c3288ba0813f027433d93df013d02de3b892ef016e31e2288c32d0ef219da05bc9810e3602dcaf181bf0b7a353450f8a231a4e1f14288970112aa256c8c39169133e507c21d885a8d23142c0a281fd0ee201cc3c9875f0d2219443ad475f8dda31fc3b887e119022d544eb89d30ebd1f863b88dee8f27051428581fd0ee231e43878345868a1e4c3c293a509611e4eaf181bf22c20d12258c4b116f90d166a58d4d16fa1f141a2477192ce1e542e1855309ca1de48a887b7065a19c44a380170042062c4af87092d251b0611693b1139d05b60b6853889c70da4b2041fd8a161de43b886c10a1605143f081fd09c61a465c185d182863562271c651170a19441a8859d0aa6215c478869110be34bc8f984e283fb31fc5aa80090b3a0d443bc855310ae23c442f81fd11f622848c388bf0a8e368c2e8949918b64e943cb879313b227542798c728fc30514360850b0fc2379c4c947e198fe1de48d287e106322d544f388568fc3154c3ca87bd16aa00241a8885711ea248447d88a1224d1b0628587790d821dc46a5918316f91dc61968677a2ca19da360c14518f118d61eb8ae88a1701cc0a2850a8ae30d44711450b98ee35f469e41458ae24a6c03981450ae22c1457e850b0c6a0d443e286c08ea7594484646c18b564884a5885590ef24ed47b992890f0a386c3dc8319249518d631a850a8cfb0d6c8114571828a01cc2b880e315f915c60a2807315fa15c40c186768ae3051458281450ae201cc57f835112d225b44938aa08cef1de40b790dd065a4bbc3398e8d0f71169e74687bc8ae30514285d695160d13ce27289490b620eee85a9698860f1e5c8f690b526c50686272857108462a0c2c94169877614120a2c073028a05a43e491bb10020dec18385c5237615643e485ab039e29b43ae820d0dd258fc272921f12f61de497a9129227a17c454883c3012604cc09489452ce214d433b87bd05fa068416943078c6a350a0b4c14500e613cc0b480e30d820c1c250c35117050c1e18386c106d6227c5c143078d822df20fec57f037a31920b4c073028a13cc0fe8169069e128452b830689430d44957885711de467c28582c1274a1e14250450b8fde4a1c42b40e394ae038a0b4c5470b3a3d6a071c77101c647540b441fd80e6051427981fd069e0d445428d4b060f1de40e784e50b8a1f5c0b485b32a2a441c38b41fd89e6073c2e28a2506d607f469381690b4e352c3e28a8d060e00220feca21144a1de42a991d9029a07f4004941b0cfa352c25887c523220e0c28d850b252113ce3a987d7039e0d746e784f31a7a2dec42b88fb1142338c15f874519691d4e0f28a17143a350c69e8a1b24062dea0a2c1450ea61ea610691188ebb139417090fc8ea701ccb4a8d44828b051403996950ea61f8c54781691a8910d60c18205235a17140e787d71f06596c2c98fc3086905a63eb81cf06ba373c2e285b3039e13943eb859318d6545402687710aa60d7427493ab02d2508c87d82e123da180c056866b004a1ef406482ed1e751d4eb4a80730ea635143608d4d0eb72e146ac885711f622841a88ced0582526465f475380e65a540a289811a8a154c36087531a5e1a465c28d590012215c1a884a511e2217c45f91870d211d4eb4a8d4c8e770aa480346d785523fca360c183040a05bcb474691aaee1d3435b86910fe11afe1a895768ba30d442e846ab891600422e8c4a50d6e1744348d62b25260e844a144b1863632da0eac3b90a09069e35b8cf8828b29b40a240e38b8a073c071414580e6075421b9695028a4bbc4a981cf0b8a1de435591d5074235342ce8a41096219f45c28d231a7632fc03c81a68cfb1de42d889490aa6139433e832b0fc21ef42c9842d23d9075603981d50b6a10dc2e296ad039e1f5c0a284e50ee2545488393aa87c71314a6741d5886e01ccb4a814519da073c27285b103aa0f8c23fc3511ab10f8e38a8d3b00121bcc1ad904883ab171408484b3198a494c3218dd282030394080842f051642a20a2c4c71b21046e29281fa814b11fc2ec407380e60754581811b074e0d440528073028a0f8c16382130ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168c09b450b805e265a274c0672bc1138e5d78c1082db15540b644b191fe027a00bc79f002d10be094923a877f10dc45a439b8bd25b321a6c39b1aa10bfe2c3879c80e71fb4039415580e20552104c4b92de101a6034911883430c7c5aa406985fe068403485411609068617f820900d215040d0834c85ff0efc04f842f063e12c417f8c7f041a0efc58244b1877e06846ac442f97060efe034837b145206841df842f1936027a217c20d03422c1a1dfc3bf170a13a45aa43bf841a2a8217fc09f0a9a06fca37836d0e9a5b7c8e242fd86d61b120e9c1d3085e291a0d0c0692616134c5828069034216ac93187812cae00443b6854f2402289c0b792c7001e46dc85982fd06a213940059657240216fc4a295f50a6a1e6c0db825305fe5b920d0c0692cae153c900837b034228a217ed6570022289c2a792010b562b34963800f16d501a6004806904262c1417e80690412084c1a6cacf09d22c1a17ec06904260bf458243458caa15241fc42fd80d20d441048213069a0bf41a28af8869b01a43ee83510412084c2d5854f0b7e139498594f502de37d42258593037a2b4c56742fd86d22b3a179cdc9013d0bc6a1291dc8343073c3ee837705e101a604f8069069a06845578b332d2e2ce20d0c37b00d20d3410c809f06a20bcc1df930b096a0d442df854f0b56073c0d0875d05fa365c55842fd86a216ac2a7809f063e153425886cd0e9a44a497a8a9105fa411c82286b70caa2c6217ec35b05fa26b481a42f386a201a41a6809f077e0dec04f806926160d3410c81a10b7e153c2d581cf0eba124c179969709630d4469786b7208e0d6c57942f3954a2a9c45e8ab08343027c2a7909329ea06845578b33165a2ce4591831f05e5068604f835103420efe5558b35063e49820d0c09f2126153ca7a8351039e4c2c24985ab0b7e0efc5538ab115461bbc3c487c527520f449dc81a112a90efe2a7809f29ea424c9858493063e52042d5854f112e226c8cf93c7164a4ea458d42f385e6139a1a6c13b261501a62d5837b069a08647d78377039e1f742d584e500d245243a9434d841a027c1a683bf001208341a884e316aa12c45bb44e38012460c04f831f06a216a463986b72902226442f91872aee1fc43a696df0fc90d3604f80090fba15d41a683bf98fe3ca48c08b82869b0d441a68b55130e06fc0e88ba716f10d3604f831f270a027c18f89d503a231d4a40889911360bcc638842123aa05343a6857085e716ac2a7849d278d027e04f84e285e316ac27285bf0b261aa41a6834905e20bcc89440698b7e16ac27281cf0fba164c216842f06ee5b6c980854f0a724d14012935700d2430ca7e8781077d1346b5e83a6813f134400b8b030f52027a268c09f0b561344b31850a89a3005c581801718fa005c1b481bf06f6027c5c094712c6621c42688e408a83084c98e453982e214e2274c3510b5206fc1b6890d0f8a1d34894814d22a9074626485ab09ca10ac4b095eb03a2214484b910c89630da41a2c5a9151a0e142b9889910be461c0ef8b972aed0b8636884c32dce10bc21083b30986059cb30418b8206123a04fc09f0962138c5b7818b002e0d120c5c4b10316138c00b88011b462c0c2aa81cf0306052c10291ad2cb63a64ae78a310049062e258801700e613a41a8818b05c236520c5c351039e12c40c580170fba0ddcb5f96db0eee2cda274c01709d2355c1bb90ff09625afc00b8aee89d312c41b384450a15138e00b80731a8112c600b8b810962062c0398017021e16cc3bf93ab0da6005c67444b18962027c00b8d55002e01cc1a88d57146628bc49344b1813e005c56a8f1f002e2e0400b928d18f9062e0c5800885c32dbc6ce418b85c2062c258809e85c30b840c584e309d2142e00b8b0289d33e0c10285e689c7005c6ab44c7873a0e7c7fb42e18316027c17084b180e6005c6498b6f068b1f6c2ce8345037e138a1a2c01718f90b860048073002e324c5b787db002e5afc0398c9302de0dec16b93a70f36237cb5f89830306263c1ad90b909060b6482091c7094e2c820c5c0171702027c0c5885711de435c00b8ec718f9062e1bd818b0446005c16b8073192654c41ad87db1ef1062e0398017192654c40a1809f0316005c5e08cfd177d062e00b885711de467c6ab800901f635520a2c365210e308a0a1c99903e5027e6a4801780e6051400b809f028614440a18d1d15f9050e0c5837b145252f463b81430e9a24346a141438286350a0c5c37b145235140c5837b0ab24ac42be857b14522a4c9f087030e0a28648de418b86f628a46a2855906f64ac42bd8a29152628643ca87b70ce2251a0a1d6cf16f64ed418d8cb4813f005c04f818b028507f688684f2831716ac95d4143802e027c0a2837b017344645b4930a813f005c94d8017028a01cc04f8c770172350c4a88d44817340f493b87950fba20543758d4300120e147d68afd2a3a349204fc073013e350c8c18b7a813f05140398c76802f005c2a08017028a01cc04f818b03fa02e41a28c6b029a2dbc258836d037e16748d887c302861d84635817116de154c4f695150b661dcc1bd850306ca3b64611942305c21b1c4c384e9210e47b43359493070d12c665f8b85063652ca1a2cb6f1bde2d5462d88570636469a05cc34506d24a341958c6b02e22dbc2a989ed2a2a16cc3b9898716ce) (ReplayFast.packedGroup 6 0x14215dc47f160e081451f41a180d20444b5f819b80463532085c0c3051a1f741bb814b030620649d385230f36025c08587128223008c57f406996ce027c03487890222066c25893f111dd066e01180690222027c45d8dc882232a84082c2c7001101a60348b85020a066c04f802306f6044410e954b1541066e5aa811186be3ec43ee81cf06ee1c6c04f801706f64c1c0cd84b111e623d447589210342044415f8bab05220aec354833716c639ac7a882591e890aee15f812516c61d9c32b93250dd647bc3a696bd16ed04461af8fb1051626d41bb802306f6088c1d58195241a14ac0c48111090612149ee94ed1ef60df41498f671d820bb40ec8f2483432a8433d82bf16c5066e0118b7c820b008c1bd80690e3604145c2835b033608748dc8b5e833707cc46f93a71306263c5d2822280d301a4011837b03ca087404f80831541041604f802306f6079410e812d01062aba034c069020a2d841228b5a820b00241af87d7039e373c1c08b8480d312840348b85058e2d6c46f93a71306263c084879b051a1c4a034c02306f6088c4604023813e005c1bd8069020a0aec238810f272e04140348017013e0dec01182bb08e2043c0cd81a1074e0bca0d0c5af0fae0dec23881e506be5c140d087f885e7066c0828fa505e501ee03d834485e70dec011809f020a16bc15d847103360bcc1d3871b002e0d74268966516ea2194a7944d186f6027c08282bb08e22e12179c09f033601a400b837b020a008c2d782bb08e2043c0f2970523ce06863a681a085770bcc04f810503364d24011806915fa0db42a08789100206fcafd86f102f63e944aa895712b2256c1d3866511d6222c49091691362507c07a80f901ee05f415d8aa115f22b5c57d95d709a22bda15dc5a30a7e10dcb5e874d09ea13c43d2815b072a182c3268655075a2294440881f04920aea268c0a121350efe18e92be85e7066c38d80230fae04140df85af06f60d7458391c30ff61df416b896b12de1dac3eb97050d8e2be44ca9223284a1b2c57d41a195021dd2082c2f3004616bc0d0855b042617642499091013e066c08283bf06d64a5463842f3820a0efc56741a1813e04141df81a103360bcc08243bf80464a5c04f819b2d2e0efc01185af154243145ba419b83360022117c49d045d0efe04f83bf033619ba1dfc3bf243e066c04f80091a622de21dfcaa1033619bc04f422f8caa1c1a0cdd12d0045041601185af020a598c1df819b0046005c0348c9316aa4a2c35f419b820a0834011822f0046041490f85af218a01a41df809f033634bc7c685a10da22e7a0cdc09f004604141df819b041a487c2d790c500d2005c649837b23ea149499f80f50df61afc37b874d09a11bee2d08b9f175a195437989188def08341ae87e31eca0cdc15f856a877f01a400b8105004648c4109810f09a64e442918cfb0b5e1bdc3e8965712ce4bf438287032d3a0e9c95385af2836479c1ae96070ff627844f283bf13b91bde082802319f61c6c3a946bf8b461dc404f45a196b638fc5de438186ee1dda082c1050f262c1a0edc7e30ad5041601187e32246008c082835d0b46027c0cd81db02ae1d843a691c3160d076e5588e3f1539066e18f8b851c7e2d52082c06915f9009e1b695792c1e0e1c0be817f0ea21d6444b948b2aea1bac37d86f701ea03dc41280270d99008e082802306da254404f8069002e0dec0ed84710335076e082802312a22c120cdc10f0a822e0a011c5a10702084c0ed8105013e008cb319703292e066c2498c9526a2327a011c5a100460e020cdc57f2cb6052c51c819a8cdf5a5c00445a18702076c5c1809f063e04141b58789070e225c63f919f243e2db469c4381960a076e08286bf0cde0d4404f80690b420dac9a1895d114231dc2ad836b07020c740ed8cb48d7f04141a88069013e168457e466f86a2027c03480170b42043a1a2c53f0caa4ddc1a24541a192027a082c09f0cde15041bd8471020a2c12337c541037e04143ad83691e5207a443688531706027c29f81572c5d15060828d59160a19bc63f4105820a1d6c3af8541013e0dec23886bf013e06fc3ab835106d2335c18e853f11ee05340048ad72d4a0e140ba851b1136471c4758d6515ed1afe0f283512cae044c57d80fd15523c3a2a0c1050eb60d4404f853f037e1d5c47b815302b615042d18989130a0da43ce91fb00120784b52817f070a518c44c80f7230e208435f883d01a51e7600b81bf013e1d5c1a8836919ae1aa41bd82cd23191d7e3af809f06f611c4583477596ea588c5bb4105820a1d6c2a087752d361e74a8e82130046027c3ab8c7300121afc4a6894b11ae23acb259325029a556c62d479d8a821dd43c9d69b159d1dd65508b550cdf08340f941058eb615045c28b0719022904b85814b0209023e33784c1011e4dfa3b8c157063e1d868bf851b24b51d7e2a08b848eb701a400b8c93021e008c57e47538fc6448c650470fabf60dac8c747078dde1cac48d88c5233e43a2034d53100d11bb6a3683488da320ac5d642ff8b1e0bfa366cf2b2295076e10281da8d83181c70646a986f63902254c02f0951165e05885968d2304a449a467b9ede027a33bc52b13411946130961e8bdf49c404f45e7864a3a722e8c02d1b71173e2218e0a8aeb1f7cab14119823217ba2b8c535150d1506913809e826f)) (q (ReplayFast.packedGroup 6 0xd94013809f063e06340118017144a288400480a318f20ddc4c789b505160b8c045810f02ae1afc3a696bd1a4e1dec68d810b0af604445b88d33010e05d48f8920c810f12643798023013e009c0ab831f0ef6346c0518c791442289490b8d8f109e21541d088c5124255fc39590c701ea192c65b9357010e52fa085c98f052a4eaa045c76b0fa20d94272877f0b66308c0a296bd0db21e6c04540a3804e025ea22809e81170bc4b09407b8fa20d94013818d002e385c90c874d0d7e043a039c06900e612c4478866511de467c479859d004e027c18f818d0046005c3eb807b001207aca9896a9021e34b469785ef28c2055c956813726960d9c0ba88a30c960e845838d23210a4d5c038808a80f71f5c1b28027096223c433288f30b3a027c18f818d0046005c1bd86d31846043ca308157255a04dc0ba88a30c960e841f7807100f60d9c1b586c5210a4d5c69182230117049c20d407b804e027c18f85ee80e701a41b28027013e0c7c0c68023002e51dc6a6836b1b921f5c00486d31846043c0ab86bf0e9a5af40ee8d270af64a1444b8899233e19945b696ed286634cc37584b71a3501a60348027031a008c1bd8073096223bc86b807b06a23b1c4ce8c7e80f701cc25888fb1142009c04f831f071101ce013809f063e063401180171a960d6c1a8807306f60afc8f5407386f60cdc8114069804e027c18f806900e60d446ac8dc905820022039c027013e0c7c039928f096101ce0118027013e0c7c6a692611a9501a60118027013e0c7c034835100e612c447d88a1250a3562039c2bb1b3101a61bd8027031a005c04f831f066e19f2028d0f32ced009e0af801700d2042c5b78c9300e6027c01384b111f6228447790d7001208dc8cf96a902f60da44d880f5037e07a428c8175014623cc95b88f10cca0dec0288ce115ce33b4041876b013627c44f78b6f065204ec097807b19be429466e855f07ae025cab5407b8b6a4274215807b1efa24f402693de80a3057c00b806902162dbc649802700e6027c0df859d096223bc86b88fb114208dc0bd832906d207a428c8175014623cc95b88f10cca1514028802306f6201c15f82330652087c4b78afb195642ac0458af7214a2be2085c02700e6027c6f3817b00a2008c8a3810a82f7057c0398027096223ec4508369013e4fd465481bf11de435c0f4851902ea028c47992b711e21994034801715ae32cc11b8de7063232f45b78159192632c4852892b195d057e0af82c1059a2b9a0afc027096223ec4508073013e4fd41a28ca880e7057c039805118c20afc0288ace81175af40bd82f9221a022c0d8417b8fae16d4b5e914905f24ff2039c027096223ec45088ef233e027c028807306d65bb4378927918bd01ce028837b190201cc1a88c7f0a0600243ee8027096223cc4758051013e316c99288690e9a1294b5e8c7282bf057c02882c118c1057e0af8027096223ec450809f00a20dac93c8c5a82bf0144640807300a20dec1a88c7f048a140a085c37b043e5b52039c051004e19ec62d4027804e01cc15f802319c901ce028802306f6087c03982e90215009e04f8023297201cc085811100d2052c0be817f16de0d3c02881bf013e1e24400802306f60de40af94d1143e288c69e817b1a6612fc013417f80e6066c085417d813e05f401194b882fb01cc085809f06da06fc3c4802323220e0c83682fb19ae159c3e687cb112e2264286817d02fe0f54aba885f199e07843048631006202c40d6419b92a2066a0d6ca1f035901ce0118aff219e01ca0cdc0231a9501ce0cd810b00e60d44028806900460dec6a5850316de09140afc023013e0da40df8017192614fc65b83bf001101ee2da84b325c24ecc998407380e6042c0cd8069022201445b7815f065209540118369037e027c50f8a231a7a168c179800923f621c41c2946303be05d428c851b02fa05fc44d80f7029a056c47592b713c6207c68d882f00f50bce011824519c9057e01181bf013e52e41b48cb71a7a14fc1bf83bf01ea03f40048d3325fe1c24298890280e7008c04f810b0b7a06fc1b48a1f1446352c2d489e92d3e3d1c1c280f701f21434289851b02fa225c44c889b10be19948c388eb03be1e0c0188823103e2134452815f0eae577c03987a509e21f1c303864f0b9d042e0118c7900a301a40858051013e0bcc18e84b111de467c04f878916da57ec004835f15ce3e0c670435f85820d161638ad685e70dac2f741dd86be1b4c38b40518216014403441058022042478a897e80a3052c0e781830046027c0888205235a3e0cb2d8011020a52e402841059956009415f89f880a30444b8580f500460dac04f837b00a2140c65481dd255e225c939405182223e0c00881cf2cb608140c191ad02960dac1ad810505e62dbc3eb8dcf004a48b40b592b300a10bce1a8970b01ea027c01181dd24de3362082c09f0f121c3c082811083bb23148cf81dd268636347c18b2e85770daca5c8387112e467c9a18d4a83433a648fb410b834201a415d82f306f65afc01183ab013e16749d38785039e1f741bb96db2d7e25bc0048ae72c36263c0858ad685e7073c3ee83772db61ddcb5f86012d7e19ec56b82c115cd0aee0e7806903060dec0a582bb0fae0d745b78dcf160e08147c1965b235a0044012922d02d632ac959850300a30d74b82956f0486) (q (ReplayFast.packedGroup 6 0x26604c8ac283b711042219041081240fa050c2af2075026601382c10e3638d471c809901420f942ab9221099a16ac0ed87330e7a0a7c14e8a692092411420b8edb1f8e477c12d847e83b7009c05084cd20820264160904706b20a4c27a8eda8143026401382c10b223b6c1c180a10e7e0a740ed43838132009c16080ab0522076c25d837b173a57e20edc5911db602ac2ad966f2616410445596bb0bae0bec0d595c706f615ec5ee81eb0919026601382c1013248849e484cd2082076c76d84f5208e2ad439e8381853a3e1a0edc2930536401ca6480c51e1e2ad41548f872a863fca04cc027157e026439f829f261613c204cc027157e411c04c8edb0536076c7c387410f46144a0edc2c11569026682380270582028427a829120821d047c38ab4804f2b0c013806783b60912013c099004e0a54033838107060266013829d00ce0e2404c8ab5075f3a847e38f8704b2186c3c88ff287130a7414a857d0afe16bca64834b2b5a44ac1b2c2d922425b2c76a40998156597c16c402780ce009c04c83650703532416c838d06e20e141bd4365870602621acc3e506b2538401e90a101d659b4afc837a86b3401c8238edb054a02d4b3b88851152173c81f93d92a464c2a04cc02700ce028476d829b0b223f1c7508099157d0d163d796728133411c16c80992992448481182631da902868039047019a02d4152967721e2221c81f883f088646a2013d04700ce0a4c16c8edb004e13d482084b506f647841c0402785263b6c03382d90522411c01384f520822afc221903f013216ac53d8f871da902661ac8ac50d6e2b1a013c0270155019e12a82bd00ce0a5414f829d200e3b6c7e380b5068a0e0c2be857f0b5e16ac1a595ad013202844248625001626ec82482ab04a63fca050d03f2be608e45288875209243ac34b828881330f9412a80a1050609c404c8a69029241147f9903f1e6618343198239075e13bc43f904b112a17b43cf8662868b401c35682551c6a38e41a28389207e508cb06800b22324c2c24983650b56174c787436586ca2b122e9c0c503e20d243eb95b286cb0ac455d8729055a0d921c4c033016a08e443a887d21d620fc144911701ae1a5c787843f2092120c8204163a6160bec820406782c6019c11e85bd1d42401c82382551f8e0a94224887521d659dc05780bb01d63c3c00580492be6204a1c1d60106f63ebc1c0c7150706412461e86ff18a9019e0b183e5208e095414882931f8e3b6cb5c887d10fe22b441a88950b9e40fc1c48ea12c6a3c3c033838109eb110455f40678aae0f94b0085d706f6375c2038faf00ce0a141c1827687130f941418271081241147f990410e4629920b1c163158a0e241c0d0410ba63de20b1d04709ea0d140b18381158913d614d90f11db640fc27a844318390e062de8ea1200e411c15e82551f8e0a94224838110ea21f482490eb115a59dc05780bb01d63c3c0248483207e142c82045bda00e09e413882a51fe653842d0c2a91e1d058e15e825505220a2c1498fc71db600ccb5c887d107e058c91c855b247e175c88b8f0f085e57a406290491fe6150615a903a82c70954b5c887f112a21f441f8875110200cc30983450a823a842b3903f222e3c3c56282552d7221ec4268033071241040b18483208a1c74824416385024c4453d9023009a13b4799818f02c5159e2218abe87130e2455f454184aa09fc1418271204641147f986330a8230545a5831f0cbd1506391871d2082412470a8f0f00b64bb2289d041087a40fa05ec0bd1e1d140e36b8f0e89eb09e413d83d4896f436425b44f1a0823b6c17dc441087e0bea268d5271e1d12c624190b8894303147bc447f8a6614c40368ff2888f0adc82443d5acaa41121dfc5af2b310e9e14a837c8713128c55e43858aae446a1c1c71520920d46378835087030a7c823871d208a555491540ff888e03fa13bc255050209fc13b826f208a3a847e38ff30c1a54aca618a6486ff2b4407e8b0c86f70dec559437d8562401a1bdc1131e1e03f45604365ab060e121afc0c51e1d0d761588f0e86a331543798c40869f55447f941e183c23602122c6e5048a411a1a2cb2709b24102194cc0d183230542718c0b0d6e0e8c17dd0472c1a40fa179cc850d6e323a178c2731fe50ba610b8f7885771bc45a8424597e650bc2b541eba0463f1cb6582632aa23a820eec1dd19d507a6627961d185d078654a8d6683bb33fc35b8cf2838713bc77041ad9bea153c2d59658833704bc7bc417f802e32b20bed05f1ef105ee1b78dd521a5057e0e1943282232dcc687847115e9042e37886ff1ae5028e85a86ec813f05340ab9411175d025e811808b87223de2043c0171a1101ee00b8d0480d3005c6894027842a3de2011cb73002f009c04b801700d2318200bc07b010e1f741bb81cf1b4601a4013809f063e0634011801706f6022c1ae8fb10cf21a24087946102ea042a045c4b111f622840348027013e0c7c9578388810f01a404f8027063e4a7c2f7407b804601a467240738b8a38f2034c06900e6021c03d8009013e009c18f84b111f622841c3836701460634011801706f6022c087946102ae05d4a0c810b18b60afc567410ba41a4d5c092822281170d94a6880090fa21dfc61196bd0d5a1b64363808b13b231cc91184a513fa206a045ca570115021e034807300f6) (ReplayFast.packedGroup 6 0x21d443f8543207e20a444a94e500864ccc47e865f11e6412c95b874f07ea0e5c47240b386f602ca0b1c40721e102ce0b180bd1db63a84014904701660f9413b8f0f12c62afc221903f080e4114278825504d2437c811829106020bac88b90071e66407441c813f0f9d09de0b18ea104ee411413e826904c2408c2748ff284fb02cc13b80270b8e1a448248163208a411c30383e509ea2414875827d195209ac7bc8ff3018a150213ec0bd1db6411c1489679200d02ce05e8edb208e009c2e380b309bd09de05e8edb208e009c3a08329080e159c81f4163817a3b6c823802702c602cc1bd832882c702f476d904707ca0fa423f903e81db1cd413e40bda08e02f4099811d025641047878ea102c6340414d8979200e41141f882a91fe609ac86f903f083610f460e40bda08e009c2e380ef05260a6c8038fc700fe53842de80bd156a03b4822825b069e0df2076d0411d1a40fc21e8abe817b03b405e407f81de0a6c7e38293200e171c7508163005a4104208844910fa20d413b8f0f00aa0ab415890490e72137c1f2807f031a3de482f822284ef03bc14d8fc7089221fc44a86130526401ca718691207e412413b82ab09be3fcc1f2912f09ea41121bec3831e1d06060c09022835f0df482440ed84aa04ac01e8e351c72144c822826504b6408c7f981a51b9601840d795d0817b00f409593f7200e184c2899045017a0f94204903f096e08e4824887f112a13d205ec03d02564fdc8038313017a559c0538f0f00c21b5a05ec03d02564fdc803827105823fcc07682a90179144e3a084130625140e21e85da88233f1c7508e351c7209547c3825904c61d047f99023082256da27ac71d1c3d09de38d87410e72411482483ef1c3d058e7e38ea11c6a38e427a903f04ee09547c3825902c61e8a13bc4931d4200b4224887d10fe20d444a85030bd2187c314904520960fc439186510bc201f47f9902300a609dc127450380923a849dd83cd07ca154403e805300aa015c7878ff3225e462440944f59f8e184c750802d2852142a278c029222e57b451642e99d4218941f28edb07a63f1c01480cf107a21e441985d1208a0ba4787912f19ce3fca174c73d1c26401c7e38edb2c6a0ac412a825905d24122018c0b50d263ccc35e803121c90fa67e38ea100520f9401385c707d2410420390451f0e174443e883f222e3c3c34890490e3a477a1f4cfc70c263a840148e351c7211041f480d9209220f443c908104aa3e1c12c81eb0c3e1cdc49486391fe619dc3d790ba89af189c14e869489a3173c45689130c22009c2e390e10d8202c482486911e1d1336148937889770aac7f982712a8112de34895510a05100614e83d307420f94820841b09561cf413d86152b4e55b43b9904a8143009c2e38401208a174443e883f222e3c3c34895271ef2412480380c5014110061e98e351c72033c41e88792a56095412c82631fe6408c899863f0cee1ebc20044ab887e438223fcfc71d4200d422185cf0bb622bc7c3825910823fcc88b912f1e1d10ee09180a684fb18e413e919485f70bec252958683930fac0e443e981b2438cb3543138272137a0e4c43f038b182c87040b38e363a8401385c708fe41043a08739208a4124059846b09ae0b1c16681291e1e02c40a0903f21e20c4a0a0c60708865b4a059c68f208a18c43038ea1004e38cc71b84ab207e43c47e38f870892531435d91df10ea21f443f8599087654242a183e911d2225447788f30e02197c8cf87890f8a071428e8845028202cc0e444ab8d1e18c4303802908860fbcaf88a6b114a22b447188e91226242c38086b90cc219743c4859b04d21d3ca3d447f88823454220871b00520fc41f69045207e1cdc87890491f8e1a3c3098a7487a702d405884d1200d0d661bd90408653171c26f904108820bee59484a716310ba62c08ff2848b0fc41f690450f4640fa0cdc1351ef1058e20596c68177110421f90470a2a40fa033c73d2089009e600802702c6525c097802702c6525c1f2806709a64104985871b1db602ec08f80991e1e12ac05888d11076035205dcedb004e058ca4b966700ce134c820930b059a049478790a10176110421f9047207e1ccc39e93d920923e1c2368bde82c7009c03384d303363a8409a81210256177c2ee8f0f1db61484292857b02c6122c99f80ba8337019c01382cd09a60d640cd8eda80cf009c0338135027204840959119292e177c99590410bba3b6c29282fb0b5e4cfc5e58c3305d2552c1944067804e019cb339665292e133c2d78125025e41041228f0f21423b6c05d8441208e0a54ad6900714a20e0e1589048817730ac07e8bca80cf019c750802707063b6c0978133023a0384149829f2232410478783c7200e411c81f80bb0a16220cb3b4383804e0afc750835906f704ec7bc4359804e5c0c0b18c1d168601e45ee409983b610fc8238a69207d009e013809917e203bc76d835907060f4c910857f0afa15ec9e482d1042a083c1c6966d06f612dc1a443d387ca1c6c12a867f04f209c48228fc71fe600cc5328907071321dc9934359813203bc76d8bf1004e0e0c2ab84cd208213d482387330e7a41241e9841f0a6257d41ac4383813203bc76d8bf1004e0e0c823873f2616410417d8abe870702640778edb17e2009c27a904109761ce4824837b1f7e0d6656086ff1591)))) (q (q (ReplayFast.packedGroup 6 0x35c30f883d055a40fa061d0b908564514090805d0962030c16c810d08ca0e449db42f1804e012c1228ff304fa3b6c31c873705e23f1c310827b17620d74803833301db3a84076840f08c50cce013843700ae00a4199883d22390d7614886a50fa50cce1f28d8a85e3009c02582451fe609f476d9047059b10dc019917b2d710ab601d82ac84fb074c80385a103a6401c136cf79018a089e153903a83a71a94113404ba092012c0e98ff3044b0adc78795272dc9074e11290450096074c26b829d004e10dc135897721be071676d903f2caa0f4c0e240bda08a009c21b8ea11f0e02f41f8965508a24102112c2452dca012c1228ff32092549c0d741d39f8e012c013843703a64114306826d200e09f47f9825b044a3b6c17d948d2a49089621b845908ba0894820427d809609f4750904904e20ac4aa08f0e84fb009c21b85d110fa20fc45682fb1a8e0b32136cfc703a609b413e804a859b40fc22e8eda84fb3f1c8228027086e0a6487b8edb015e00cc53880d683a7074c80396e504fa41220e9c04b2092549c78781d3142a2a2a156c8792c41074e013804b1f8e09b439e869f239e16d4a938f0f0462186c8248e391d420ab412c83af1fe62e6431f801103a643da156cca9056e0bc2136c04b2092009c21b829f052a1b5476d900705f620f443c82b12dca0abc787903b225e411430685d12a4a3a8412a82650242448481141f184be408c18082eb059a3cca015ce391c6a09b408e80bf204607c4015426d80921bf2015d041208e40fc28583ed115e4e3c41b802b1e6507c689285fd0bf617cc2f58679023a08c405f874108ae0b5c19d83bb072603a400581f081333a8404c903e809741248238027086e012c82286c1122222a413682ad1d420ccc7f996e504f24f3c148862b0c5a32a4825903f04be0ec481183011e650cce13c955c855b09b48248027086e1b04489883f122222a44848e351c72351c81f82ad1fe6194482096e5056a112c2278066855b009c21b826b21ce437c803829b1db602d401480d684db412401384370d82244c41f891110f23f1c2e88ea104da401c1588f0f05f63b6c156922a85f700cc88e42ad84e201744098b992acd09b601384370d82244443c8fc70ba23a841368ff304b65ae415b8edb1e1e0a4c08c426d9f8e174475082712286089c76d80331535089e14994488097411c824826d0c4209ec0258ea1279e401c6e2922a809741240138437055a09ec310868f21ce0a447f982471952437c11386370096097481f8f3320460e54308830305d6412c166d01d07621d0ca29426da0920ab40139049208e09b47508a151fe606bc141812100ba030cae38dd71732378c05380ab27261d04add833305b109b67e3904904da3b6c17d82cd1fe50bee15b82b51e1e0ba6250903a859b3f1c8978f0f0162160a136d04904da0ab680396e504fb44bc1ae426d8c26009c21b8e351c720a4c1228ff304b254ac43f88292cd60ad4820903b0cf2115c19d424584e6550a112c9b9207d06be15b8f0e83570464787418180ba10ea076c41301d902f601480b12c6a57b406840bba13a1c4a050c26d20450266b2a8d47114e13d2033c33b207501861f685da804f018405084d7017606ac820806707ca3f1c03080a103023b6c1e98027017a2fac13e83d70132129481f8ab707722fcc0908803120502ee0d5904100ce0f947e380610142060476d803307a638d471c8295019e401c41e887904fa40fc7468043081a4114306952504aa096c1328ff32046554482482b11e1e048448a81a50c91019e03080a103023b6c0138515017640fc60e84a707d6019c61841ab814204e455b80a1004e171c0308295200e12dc82484bb06b9060614f87a081e306ac11140a180c23a840508627053a200c82480f11db606bc8208f2b044a100481f93d921be154413d826b083e3fcc1ec82ab03021a7c80341af80c20284313829d0e7e569c371869b048a0dec0d74245a4324f620d7c0610e7e0284313829d1006009c2e382ad2b4e2b2c01c93cd0a464bf405080610c4e0a74401904917e61bc45fa40398fc609ec5d88aed048e437c1f2879f0ee6012c81f904b00723cca078c627053a200c680804712ee401c37e826b14fe3c3a050c061004e3f1c050904101e23b6c1e98245208a06bc1f282e9207e09f630c84aa848b3a840788edb00c20f4c13e8fc6835f1cf430d87911c260bec7f990070556412489b82bf216103c60508061053e03bc08e8f0f048a0b3420d80490c4a03c440180bf035d0b36787904100c2009c39e9137209242642368c2b094a30f2122c061053e03bc05090411d42009c1228c1d094a309439e82cd1f0e2f6a050cea11f8e00b403082771db60ab4174903f0c320282189c38910610ab6030873f004e171c1bd84de84fb00b472b85d084ef04cc14f80ee844b43c481f843f07da30720edd53127b10606313822d0ed21b9a05ecbeb092e2fb2030c0bd208e3b6c030904108822fea059c1251ef1018605e8edb208e009c2e380b30272144c82281db1f8e09e40209523207e110c5ee806107ca1342030c0ab014e01847f9825f0301076e01385c70166144c82280bd1db6411c11283e503b61024268903e844b171c28990450272124c189871b0e724124112825504ca060405542258c621a3c112860700e25ae48ef94c52c9e) (q (ReplayFast.packedGroup 6 0x408c39b9049056e3c3c7bc8391024a0cb411141a39fe607140d18ff303e207dc750819b03e2089c7f941f7845a098482287410e6e18844ba904929ce0adc2508f0e838b3fcc0fb81a3834607140cd8ea0838b09641308fc7208a02ec8248f79024a06ba0d1cff303463a8416c81c503f2411412f809683f3188405d81f8838b071416c41a39c7238d412c826104ba3f1c822902315da18f431d8f790722068c11141f7804e005c0fb8229858e0b3c66d41f783e23fcc0fb8ea1044f080c822825f01e2408a101c7370c4207e69e796e483ef009c00b826104ba408c7bc839116262c5c5878545249a23fa0f8cff31f8e5b2c12c825b1d42411439b9049056e3c3c09080f19ef20e4407841418f2a205c0a082d483d71a546cf862b0f71072605f87fa834b19e438a914526f20692074c57d0ffd02fe2be93ae80cf15fc9fd4031806202fc0e98ff32092019c14982d4817f02fc7f99007023a168205fc0311fe6401c16a829b06ca089a023c0f11ef100c601881d31fe641240238067823a06ba023c1d32092411c05f829301de33dc07484371f8e012401e8613207e3a8412c8057013241143a0904109523c3c15a802b2d5e0b42018c0310536011c37e80671fe500c6b7287370e72411c7f990071f8e4114820825b000200c465482a9207e0b1ca718f0e838b022cb6541ab8c721c5438884810d464dbc8814141871605020d2c6430915050676a81411a6a3f9a0a0c14104b25b0c7de41419cfa095c74b4119885654a2086d2f1230903b6126824b0bd2002c12340d994fa036412d82611cf903667e28e9f04b23fba06ac5232b6d034622190e0818f12f490d40bd8c7219040fc40bb8c4224a2057c5c50751029e9a282028007035400180d8814314a42c488148097029c055856119e101067188e2d09de376a01cc63f0f6a0d12018c3eb0a0500be1f283c8804f012c01887330d32010426b829d0c4e3a843708039208a009c12a8261048e3fcc005954e804f012c018873300820a7431386990dc200e482284d71d42009c21b80a11db60f4c014802f1fe6015c057845120820fc406895ed00f902be0138437009600c4020829d09ae1ccc31386990dc200e482280a1038900e631c80388143135c750843708ba25e44bb903f208a09ac6a38ff3114a18cc37c4041809600c43998027086e38d471c8fc7008209540f580a11d4255447f9825b208a186c20190b12a020f9420a8413081e1ebc820903f0a6e02bc01d8619075a401c457884101760bec76d40bb807a04ac0d240a19f8e1a64399807104b23e1c1d78ff30c7244bc05d40419f8e00c40258027086e010475080a1208202bc80380bd1db600cc17d883d10f2420411c860d207e4114141840f216102f6aa88ff30b420a7c08c40af8062012c0138e351c720a5414c90f700a23b6c05785b508b620b481f81c920890286018804b004e10dc71a8e3908a2116422a903f1db6014480382fb291a08e2028c6990e660a5414787d70fba1204370404180e201047f98051200e0176154826d1e1d0146018804b004e38d471c8231052a549c14c90f70cf23c3c76d801f018e02f430d8639273a20b2020c071009600c4013864514a210ac020952904a50106018804b0c8a2944399802708b21cc42568edb1e1e0f9c05e40318096009c21b904700a2411430380011db603b4020805d1d4255447f9825f2046028482084630e4618b49e783010062401a050c04b00ba3a84aa88ff301da010412a810c80cf1cec787405d808203b40258051208a098413480a11fe5010607680270096411c02890450002181c21b80671d42554413c80411fe618cc0a0904108c61c8c31693cf200e1a4c15486bd1e1e2444090805d1212029c1f28660828355447f98279021b04e439c810d1e1e1cec14882d4821b1ce409c8483085e579416c837515c5019e013804b208e014482280011db6181c014810d1fe6019c820872316b1019e0289045021a3fcc013804b208e000476d8e351c7206ac78780b1028240fc225844f05520acc03390068357012c39c8027208e014482280011db600a407684371c6a38e421795e5099a401c88e883d1152351c153903f2076112c22781f71022164a086c04b01da09ac2c040ed80a241140258fc701da3e1c12d834e81db009c025904700a2411400082cd1db5035e39c842f0962579432093a68003181c21b81d3200e08a434980011f8e0a6c06b82551b5e437c825903f072a03b475095511fe618cc0f840ed84aa437c81f82691a8e408c452830105d62234799852f2039035e0008fc70536074c80380d71d4255447f982a90355035e0008fc70536011c21b802f1fe6074c80382a90dfa3c3a017c0710c8a09ac12790df00a640fcb2a8d47005e5482000c1d3200e1a4c21b80c31d4255447f9825b2aa23fcc0e990070d26181c1548f0f00ba204c24190410e461af44878911110221e42dc800125d9030e30384370ba221f443f88ad1052351c35e903f0e46114c8204051a08e012c01387370c7209147f9827d1db60bc40618bb101da012c12a862106ba401c05a8027086e00a4028911c81870bc412a804b048a3fcc13e87371f8e096475080c3200e0a941548f0f02420b52061c2451fe60bc47e382591d42009c025827d1db600cc0f582550c721cdc21b90b901863c3c84e80b10d0e) (ReplayFast.packedGroup 6 0x41240fc8f7880633c3c750805104d63f1c0168273208a0af4164825501de412415890070cf2565c01e9041091a1c84018403d9d423c3c02a8001007a10dc228903f2caa03ca077cf0f00a209cc822826b1f8e183415e82c904aa3a8400086990c8a1c4c04080ef0232094a040c02d0002066c76d952510fa20fc41a81f680bb05e42a3935280a300047f980510e660172028cff300020204078904500a20176112904880a30004028952700ba401a028c0011e1e014415482b3200e417c14c8295027a0b52028cea104c238e471a800105660aa481d90071daa01441b9845518d903c6040800101e2549c0c796e481e33fcc78784471e1e000430d80811fe61a64a8090b10c7203c40d2909d07ae122c401858d05860a740a08890834b18e452840f18002186c15480f11c26401a0cdc45904ed063e000861b0d0a1cba086c0012c4e01f476d802d12ee3f1a040c0810002549c0cd900681033fcc78782bd0102043415982a92076401c1b981a481df41047508001100603bc3128edb207e106c23a410d888e3c3a040cf0f1fe60204223403d807a1b92040cff3057a02040868f0f1c7238d4000818f08aa014439d418f857a200c3138323050904367878001088e186c40186391bda2942040c2c91fe63a8419880812082063c822810d25e20fc458f8b1d13f6127c9098b1a831f3c3c000844722ee1cba040c0010662039c81182bd1e1e09547f98ea1035e0a143dc830b1e66063c22390451d420004401843708a2020481f41af8002111c15e872f2b3e20b20cfc26b053a03b206bc0d7137905f634c86391c9e42c2079d5211a8d03c631c90b1095a294206bc01714b1030e0c381ca81330e741cf86aa81171a7c0454097881e010c3438a0d033e0e6a045c7d7051d00f6884803d0af61634079403d8dc61a74884402b8db22652000c02b0002439c01e407f802e336a01ecfc7000200ac03f803d01160af4234408ba08e000401e81d31db600ac1388ea104aa009c00b822719b60afc061403d805609cc822904720921c7404c802b04e6411482390490e3a1a3c12a8001004e005c1138d7f007a3b6ca6291df19b610dc1f282bf065100f6824871d004e005c149803d0cf204740998f0f208212342368d7280ff00ac2c09047209201fc0d7808b208a1c740788ca905862b82045d543005501fe824802b208e022c03f8027002e332c66d82c715b1022e0158fc702fa408c13a955d1f0d0006000808b0e36411c015826b01ae4124aa88ea12a864114391904103ea08a4134809683eb09ac1bd82d881af09ac03fc71d2a864112000cfc701161c6c823802b01ae09541398271208a3a8438e904900fe0af416480011db6030e101823880ff3f1c01580d704e23a84803904704e641143498027002e336c15282bf018601fc58741af9f8e07d4015408b811602640d7423983c63c3a045c02b035e08a404590232a864114134955d1d4108a676a8ca883f30abc82f41f5812e05f6131826502f906be01580d704d6035c82390070d26009c00b802b1f8e336c152827304e20b0415f90451d4235fc061807e82fb41146e28ea081af00ac2c0900720923de415782b106be40ea02dc5e90bd6369c127403196561bfc59a402b80b63fcc8238031005641140cd900701321c7439190492082035c78782b302f902661658008807b181c84a80ef217a412421b8049007a02620cdc05d1fe5000600080ee80bb0a9c0be402b80b600c416482bd05963fcc823825504f60a0c1408fc71d42184c02e900700563b6c1018f0f26f2270c824402b80ae42540779049005606ba02dd047033641147f98633004e005c018825503f23b6c0fa82791f8e5ae466d887505820afc1528881008e1c74391904920823854787805b049107d67f9819b208a411c0188ea103ea08a438d871d0e4641248208239200e0aa4787842f1f62579211cd045208e1c8c820871b05220dec16b4229804e005c66d82c1057e011a0fac1f91db6066c8228027002e3fcc823803104aa3f1cb5c8cdb10fe0b0415f82a5112a080c3288f0f2082035c824871d008d066e7f98027002e411c018825504f60a0c7e38ea100ae07e476d96b919b621f416082bf054a20d402382031e1e08a4820819b20920ad481d81f51ef108a6b1384a7161d080eb5c887d106a20fc016859703ee41020fccff304061c6c0fc811d0452401c14982d684533fcc13681f983f23c3a101c03104063c3c08e8047044f009c00b82c119b5080e7f981f984fa111a0fbc0b12c6a034c1f2843709bd068e3e894ae833718e42584047958a005c588403180623fcc76d80470336068c0f8904703f23f1c01380171996332466d8291200e02d41548f0f024204a47509041005207dc2208da1106107e6013801700665ae4654887d058620d46658cc903ee3a8409081391e1e165c82041f780ae01f4253835883e30b0c65441eb80ae589a0d1c0471952066c76a82d88337009c00b8229008e03c4013801715b103c61628ca8808f3fcc0d1804703ee3a84078819b03e207dc75081eb0522401c7bc82d9054e417a078cff3008e07dc75096cb033603c20fbc25904c209747e39045204618847bc81f1024a3c3c15b904906ba1cea0f8cf79038b0e4416c404783463fcc0e28ea1033607c47f98203208a097c8118327008d0716130825d208a))) (q (ReplayFast.packedGroup 6 0x1de4082919f140a344468981910f8a4fbc6838109097e1a3412486eb1e02240c2bd843307be2d4a124c779039e069440288090f0a0d9c2ba830d01461b0c1218671078618ba080c85711e2199447780171a22344c68487c502ae04dc1d095911a0a4fbc9a58d070c1e340a057c023022a01d400b8101140a041442b88f5124223bc8cf8017015e344468980091a0a1f143788cf5100a192c3c282488203008c03a81a50b8e215c47a892111e6214c478866511de467c2a380171a22344c0048d090f8a1bc44c68157026e20143a687850a3651840c9831900e21eec3dc80010aba192c3f38d0307da1c92057c5530ef213940e785c5020250444a485b10a720a1492b82c107c202ba18bc32b05ad0c560828972850b1de427285b112920b042ba83ba83231de45048a051a0a0a1492791d506320cac0a68d03032201e4656428b8e9a1dfc4c68c9284db005c65694191a1d09ae2ce801704da0022011c075004505a63e894fa822b005c03a8cda81670c8465e407580ea0b14056c2cf15cd01d60048317057a01d4059831705860dd408a81a5062a2c0ca68898f136a0a2c171885711e623ac47886650b3a2b5c4b78b051b26506449f940324861e140a68af70e9a324c2a8816909ca02b49a2826a862f01d40d28fbe84171d340a682d6816702cc1618aa0816701d40d283750166082c55040b3832a02cc7d8431586ea49aa076c71b01d90c4e29e960286230694822416d92ca05b2187d5b514f1026604c92d0861b0264a5b40f3863603ca014c029222d0c1e0d2834085e315741f1417d975e05f2174c1a518450b860d2831485b7069418842d7834a0c5a16ac1a5061d0b4e0d2830c85a306948e142cb99520b2c66d42cda8ce10d2160c529060d030635280c0856f0694aee416d82da0b82157c1a5085100562758014855b1e5c94142a99b7e4f62138c0171c9101d60048075055e0ab415b8271058254c415442c1856e33b4138c271057a2b9a15bcb0710ae23d449081a516061bc43b98f232a8e4404325872f0d5a1c94249849f094e2beca048af6855f2a84156ccc100e90aa65d782bd013d09c62ce87891b262b5a04fc157283232fa03ac00900ea33ac1618b0480eb09c404f885711de467c03a8b070de24e04581407580ea2c1a04fc271154101d642b88ef233e1f1437888050a361e343c7885711ea24840d388f310a623c433282a90a8e2b9c4b48af9013e064c49b82bd15ae01d403c826915ee1c9c8ea86b30d5e2ebc4718136854f5504125818926ad09c62ce82a7055a0c8c1618b6704e233b2156c20b05860b246548b672b5233a2154c74d0ef226345d742a784160c9c714429f8a76151c5a342999a160a3e00b8c00850b154c27281cf0b8a16c44a483070aea1ef433484f284ff2f5400b8c9084fb322c00b8bd084f315fc9284277a93e23fa13ad49f210509ce00b8c0884e332a46238ce884db32b46898c471a1d09ae11894591245094e03c84a70cb245e2124c779048b154c3db4239893e1bcc32d4237837e49a2114cc13025a2f4202cc1e500b105a62a8816883ab15440ea42278cb222c2112c01716ae32340be8c871bfa0462101c1bf0d9507e613f87be83ef14c4291906a83eb505447387b883e3133cb8141e3863601e42a5885923f1074e12d8e9283973cb437a8fa8835f30fc00b8d74835b361400b8c52834b0d54917835b0079067e00b8c0483374d0c6874197802e2fba0c7ca4f002e26ca0becc89002e2f3a0a0cad1002e2aca08ccc83002e2f22086cb09002e2af2085c55b0b5605bc56681ac81e7063447c8d0e81e350f409b40ef8cb222cc4d240ed82161b3a069c079032d02ce9bc94c08117005c5fc4081846e457c9eb407d917e461cb15405b923e1cb2028c017167900f600b8be88063231c586402d91f23732013c02d04ce016a000c001007a00c405982d8800300f401882d31d42009c8208051208a0fc47878055007a000414e8fc71f0e174456f810c80a300f4018805105a501962528b0a80a300047878295200e550c36b4027807a00c40138017000201441bd82db07022b62028c0011e1e00f4018805120920dec1d382da80a300f40188027002e00040be82db15b20a74208403d80623a840138017000200f4a93900700a209cc13590451f8e00b403e8b11161e0b5c14f85d11db621f41e9883f01a61294820873120920abc1744051800200f4a938ff32dca01448208ea100ae00f412a8031004e005c0008065208a0fc40598b11161e0b5c252829f1db60f4c01480d32bda589a032c0010d32095401380171c6a186c13d86390e5e3f1c3898487090a01f44b98b1112e22c3c91187d9094e129440b85db00ca40fa03ec027002e292a028c001007a549c8038031004e005c0948b0f0b3a0144155904880a304a4588849301ea1ab437584830d220b5c58686dd08ee2c5201ec03d1fe609cc822826b1f8e1834750802d1e1e015412a80512082016e1f8831300f90146013825500623a8400b8a4b010100f67878031004e005c00082a9200e0a5466d403180620b2c1628ca9000200c439e82c5059601440768f86806301440008031007a44bc0cf8f8703e23b5416a403d800238d471c80510062016c01e900680b71a7c14a805b1c261b842da808a807b3c3c1c180310b020142018c051000200c4a93900703c6) (q (ReplayFast.packedGroup 6 0x1e42108cdc82b7483c00441538aa20c9c19181a50d0a17a4548814905da491a0a4c6852272075207bc54702f24b7ca63406f837e01bc1b3837301ed01be164806e820b0ae400481a719bd01be037859d020a4e8c3c282c319522d9c0048d9319d1049e0df859d16c6151c0bc8f77298e4d4c47a89210572002465d8d17195d0416161810198d233b2037c2c900de0d9c8bb81bf01ef3ddc6348b8480df01143bc8553034a0b0c07b81a5058601142a984e5044256dc3bc826d22ee0b9405982d702e2453c1c991650a621e5c08081350276049403781fd0dca337c9728008820325fc09382c081f31db48d240f7a48e1f5416a40b385ea0fea04fc4a519ea27dcac9407f8766475417884c50eca318a039cf630b9901a60828d56808b01a402282c515cd01a61678045808a01a45838373008a01a45d7807f21062c1cacf807311ea248447988eb0a7600244b4896d160a1d5c283815b02a62b9c04f82bd15ad027e32b80f70f4901ce0398045160501fe022814880d300240228baf04ea0522022c04500e601fc1648009064a084404f859d175e14ec84188f10cca04040a585e711ea248447992b701660dcc3ee959f1cd2576c07c8cbd147a01a411c8d3902060594690868b04920ae477d40f9858608445d7859d0a0e053465492152db2195c66e8f55056a0922059ccbf0cae08e469d80b30dd6120468b89291d16348a059ca45020657643668d230966057c697409f858633a203fc073008a0b240048167175e01fc04f959f175e420c478866501f205e492180b328c103e61b98baf210623d449088f311d614ec4c2898916c62e0c32b87570a0e1e940ad815301ef1e1428d878b0f0e206c9a986eb01f203dc54c8726813f027c5c2416780fe2ebc84188f5124223cc42992b711e2217c47790d7037e14ec270859d0b6e355c5c08cbb2b3e055c0bc898d046e4d646aa91af0fca064c12987e701ea21141348d1f0e4e108c23795531a6d01fe00482c900fe052c2f38325034a2ebc011859d02da32044ea89d918b6059c1b986eb0de6206c63a85311c96062a0b6c21100465654652407f975e008c6408c7d16aa567c0ab850718fd0116022807f175d01960d28f26808b01cc5d780230b3a01940a585e7001231f4378804502cf27644ea86570472092463a8c710206059684e915c80cb01cc0118b5500ca002203fc275001101ce5d7807f02ca45dc583859d0a760c9c0a4908311e2199408088ef21ae06fc1b78c6922ae522c07a86eb098e01cc7d08b0482cb0b3c03fc07f22ee2ebc0a4908311de0414583414980462b3a082cfb3001101fe03f8009175e45dc13a82c319d90406119822d055d021e0a482d680ff008c1618c6080e74a3455040698ca63552032cbaf02ae008c63e9419008b0b2462d4031834a3de2011c01100460454b5f81008023045403480310022008c0bb8115002e066c022843702ce2bd2022c04502ce2c2a022c16d02ca25c2018c01109ca008c0bb81cf030604542e2859d0b8e005c01887d70b661a24022807f086e021c0b38b111626019437885450f1204141b3935700e641c423e84da82cf16cc02284e5040a027497382cc810f10dc2d984e502ce31aa03fc01710020c5403f8b0b149e021a018c01102ee200408a8023002e00c453185f90bfe25c452e87111f0609ac076907114a613144498a4e802305dc0e788010046060c08a8017002208cc2fc82310bfe25c452a82051f064acc9198a530e320c1437f81a5065a3cec530967514c50b062fb85fd0e223caa03fd70500fd066e08a80171002281401841779002008c08a801702ee008c08a859d002e066c5298a4912e2126ca85970b11de03d453b419b900200420bbcf8312e200420b3c167059a2bd2082c0650de24682008c1150046005c0cd8023020a045400b80110582005c2ce81151a1e1e2468181771a0d00c600b8115062a008c0188af5010f073c0c18205235a3a64b2d814b004900c608a8105002e344c17f8115002e021c68881150046005c5158030810f045404342ff822a005c011819b9f062bd2018c19b00622c4a0cdc44506ce066a160c14515e9041600b8023022a2bd41968561020a49ea145c16f065a1de486e92ef21e20b5a0b2c16f2565051604e92b30abe060c10291ad2dc605ac0b2814484d7129424f8a5326d2358a0a2c14504d50a162c7848c84db08cc11682d484d7009488f90a28493172425386591ec5064656d96d0828b1714aa0892d2b6d04de90e8f2c822b081c01140afa9be043a03dc4b90c6901d6253865522c5008e08a8075034a171c0e78023015e1f5c6e7813706ee5ab43bb828b2d7a002403d84a5028a088c1d5819529523e520a2c0af022a008c0e781a50fae373c09b83770eee5ab414596bd0ed601d42e28017141200240c8810f0d12051417f879b0e1a47720c8c157057e09b209bc075020204541638075020204540118075026e0afc1354137822a02bc01180750ee65af43b980e310ae23d449088f10cca217c47780171a2600246848d050de2055c09b84a52696340c39486ad08864eac8da857b0ae62dc49f78d06815f171c0578075133902be03a80af0203005c57a40af815e0b1c08a40af80ea02bc01180171a26215c477919f002e343c68891ff001102be08a80af0046215c479885311de01d400b81010aa6) (ReplayFast.packedGroup 6 0x5c66d8ce5004601146308b6f015b02b4675403d97d233a40e5801719b60c9401e84ed037206943d5820719da31840df856b0f8a16ec01e91350726337c1b384388397005c66d8b6703961e143c4917519d9072e2b5803d24861994499801709da06e4578925d1aca0c841658008810305e404041bb863640c20dcd61919b506c6a0581bb101900f60cb803d19b613dc5734197975e065c66d419b9ace005c6174193802e30aa0c8ca5d002e27020c5c23128d9060675782591ffd05de7038e5304ce36ca0aac1551d5105c660d836f178d01fe07285b100fd05ae0df93c52929059e251865918f505967d990cc822f0ecc178401985860062068c797217d006e30880d08033006400d929b022d056e95c94ca8037059408b801b041e2b3a08bc1171572008c57f4117822e056a0b2c11716060064acf81652d0a00245508ab9160e520c868416583ca056e10d801a822f045c00c94f115fd045e00c8ab916de0112055c7d705d1006e00c836300360e4c0558371159d02ae00c80ab22e62bfc00c80ab2ba6011455c40ab80360064162815b29e216bca348ed5057a1a2c0559683053a045c0c8800882b70b14004815b16062ae457f8277160d056eacf801882a7167c105934a826f3fb474982631f710456336947e8147396c72284ef1bc101be85a910d004a0d1c17380a280330af400c8ad680971de48a787b90f2e386a00cc01900de083c10a8ab9022a45dc162804a822b0064037820f042a2ae4162804b0032006c037838d058a083c10a81531542002465c8115160640947f686570566565c8ba8f0d2066571c217868b03ee1a1208ac3211605012e0258aa080df01bc55c811515fd01be55c82c515fe2b3c0378b04824f095c74241179fb640cc1318eae80332ae40bb801b058a006455081a51dd2012e5828b070f8a002408b8ace80333b54093815b22ee43042bc801b034a0e4c2bf857d0af64cac9e182c5040e006409b8167034a16fc2b084dd02d6012a09bc1a52afa04dc0b2416b834a373c2b0816b05f20d2c14681710a6614d42b8849122061efa0b8c5bf0ac20ab48de416b8f761ee429887970d0e1204248404b809606c20b3c01b034a43042bf857d0af216fc2b095b726565bfc0b3829106a5012e2b090392dfe012c2c88863060e090c19c95ad05490596b708dcf0ac206c42b681b902d658140c2802505f20e620adcaff024e2ae42d38044826f044c25a8180824f3b5400d8357024e2ae42aa84e51bf256dc0b2829b02de04da093c17116060b145d781771daa2c1c1b78b050a7e056c093417780361e620b8c207159d05b63ee910d0691059e00d81659eb23d3c12b8f6c82a70d5c1b987dd0019052629085330371049e3c48757227e4d0a069c15701a503de77a81d91e8101ae245848d07ba451200dc01b06ae0e2c162970500d60bbc3be83431c26511a059c301173501ae1ab91e513fe1fda01fc6f11899006e1618391064e0e2c00d832306ae0c9476a80b300d60bb401f924728d25b12059c2eb05220d0a035c01b22322ebc191806b0496002c88c824d1dee17a405983cd039502ce125800b2232093477b85e921260f2c0e5406b80d64ec476a406b803644645d783571d8a424ca348557248e177c1778a79039501a691193a2807f093412582510c8e540c03590c2803f30dc62a86b718b1006e00d82c315fd006e00d802305862ae200dc01b064a007c01f832700d100fe600801f803e0c9400d803f1ab231fc9ad80b2807f007c05682c3159d007e193801b064a00fc00f406998f2353405981791a9606fc3e28d4928ee4b2201fcbc518125ad4602401f98ae31645e986b5169d006e0a482c3058a0c8c01f83250436049c1b9835722ee006c07b87dd2bb630147ce8f5904b63d3c180829b026d006e01f917700d23522006c01f0026003400d8104824f45dc65d40f7a2ee1a2c2a880f680d30114602403f829201a45d791770fba0dcc19182c3064a0194162821b2bb6054c0048657024e4b6434286210c3e4ec401f81ca82b7195c0044153996e01145eb406980d205261c881f280d30c94034412787223e7207bd17706e6049c34282ed248e2a42034c2c50586086c19180f700d20024ae28c5a80d3086c19180092b8a32dc5eb8069197903de8bb837302a61a2a059cb7d167a01a45c14019803225fa056c0f7015a02ca07bc2c5016701a4022806f02922b9c3ee8373064a03dc0b785550bce084419792152db2576c0598781048e354c654414980de040207bc16f0aaa1de414580b3238e14d4b4840b385ae02cc16d406f80d201bc15e82c315ae03dc022816f0a220af4093964d11ea248447988eb0a8a0694004865706e64e8cacb90450f0a1bac45c87a481ef0b0c07b41278d161a142f4814881ef01142888b0280df0b0c0b2406980d202b4162806980de2a8457381670632167407b807102ce0c9c19183190b8e008c037821b037e01142ce8f77298e0174a06836711ea0534490806902b6049c6668ed715c22b7486a415b86461f74aed81a5026e0a6c9d840698b3a531c47780232aae01a4a41815a82cf01bc55085c7004601bc10d81a5037e0e4c1b38f7682cb31a45834137826e3de20afce6d1ce61f9c7384105a9a250aa037c06f06460b0c5b38319037e01142ce8f77298e0174a0680f711ea05344908ca9020a))))) (q (q (q (ReplayFast.packedGroup 6 0xaa409b8d29060e0b6200dc01b05ea06942c5858905220d2a00dc01b0522387200dc1a500360bdc1434041834a0d2a00dc29b0a3e149c020841d08321d0413d81a5053a02b4148801a8083135c0d282970b1213942bc87fd015a028c00b82a103b201046bd8d6b054616242bc81a50ffa005c11f81391629010627283470fce010469241d99b8238bc0ec8ddc81470a5c0d285890af21ff427280a31a4a312472a8347868e110c72187e71c590d1e6dd87e71b850a8e6da84ef1b790a866ef8dc303b238c200dce1d003604ec16c401b87ca36dc6f98df11bd6376405a81d900350a5e2c38579052e0a742334297868e130c116858909ca13ac29585790546037c150834f011a0a5c85683030ffa19cc71a80a31cb639543f38c9318910a5e14b82a114dd0d3e0568347098213141118df6868f161c2bc845f054611821a2cbaf171a005c5a3426d8be617a413643439e163c243908f068387070c75d426d8aa609b21a0c1a50b5e389a0f6c07905bd0626212849706d203f40c481ed0f5a1464a094239a7c649fc068870b04710c262cc96b08583150c184426d84da0b020b8c2fd02e10cce24e932c866302b4238403b80765882091c23102450af60d282bc838302140e0408f8aae023a077c49d01dd0cbe1a880088653005c5fe41a1874606820d8c0fd0dfe06c2193c57d1e6d0c9600b8bfa81e70b1c0798323815a2bd2079c2c7053d00b601686a901e637320b9c17305c103ce0798b90862b309c00b8d60861b02b410c42df9d423adc3f38eb285bb02b468942a5863a0c6c5a6429f802e2ae2145c01719a507ae7fa8fc904b23a8a0adc28302420b62003d0eb111a0b7416f80070bca0a220a3c2530695048e31c815a822f045c09181470549068624a905c8047342c0118bf6812f187c04b4189a1ae23bc43788cb2b4214249944187a0223b44221900881530f940544145846e57d207bc71b094a127c0c980f682471d948ea40f7a116127c6b140dd802e2d4203fd32b070a1a0a035d5ed03d50046163801100fe12cc084842b198a52ec5b883dd00d61c4406e86990d420c342d890ef01ca118a03fc011058e1c52008c0ad2b5e0b1c004807f002e00446c18123034a0c5482480e501ee0c2c83f87e7053a41ea091c6eb0dde3da46b8407f858e002403f86eb1ed20d4203fc315058e0024ad7807f18a2166c091842b16e230a412482bf17cd048e00487151882127c838813b1f4d01fe0568bf7062a0b1c1168437039e01fc2998189030e331414587151dea000c41c90eb05220a7480c967920f501fe00483270b36467447785c900fe0814b2d81fb235a03d40848715028a0a7c1928c2120e2048c0d0429f898a4da4191907080ff00248ce88ef0b3617249ff8b412c6e53a414f807f16990c9ead78c00828b2dfc0a28c1e862b56bc05682c9062a301a192c4a7093e307a191c49f1871073613581fa81bb03740e693ca862b005c0118d80861b1714704822d004a0a2c027846083170c041759322807b062c01e407f80fe00f2183d511007901be037803c85ff238401e40df81be00f2006c00d00790416082803c8347068c01e42ad855a00f2178cf7f007900ae015803c82b3056401e42e7895e00f216dc6c900790b3e363803c85470a8c01e429d853a00f2150c2a100790a5e14b803c85370a6c01e4291852200f214ac29500790a4e149803c851b0a3401e423d847a00f2163c2c700790b3636d803c857f0afc01e40db81b600f2070c0e100790b2e36e803c85935c1401e4101820200f2162cc45002e35e2078c66501e10396072803c85875b2401242c184ee1ef215ec5af0ff90ad618083030a09056e352820e820304040ad418b8202062a03fc10100fd01be080806e81bf040406f4069820201a20a2c101028904160808104814f040405342b382021a020d0c10103410abe08083ba811f040404741d182020742156c1010ccd0a9608084f280570404015428b8202214213bc10123d9030608080c08207040408141478202051a13ac1012c0d09ae080934484a7040488640938202024a123c1012571090e08091bc847304043b742378202488a10dc1010fb1085608090b48423040485b420f8202180a012c1010049082e35b951282db04040b641e98472341a0f0c0091a221adc68241dd990a005c5e5401983ba07a400c801703c1081e1f28686826f0a6c86f4127826e143c12e812683fb005c4d141f7802e27120fac73f008903ae075804483e7005c4e541df802e26a20eac5e929b1072e080823128b107061ef8107206d06e67488feb04c63eda0cbc1010fee039c2d785592d1505a636a803c829b0dac9a14113834a411a080c0ad29d6005c50440ad803200f2022c2a5007b02b46728be9004631845f4801719b600f402295d319d645dc08040ad807a02b4a278be9002e336c01e816921260704056930b0926464c107943909ee15ac1d08451064e4b2c3bc814d0f72192c63085a9037e337408981df10c24adc57583d107e6152c54f4113822637a479087e71e3905a601e8be9002e336c056816926160c9c96587791cdd05a601e944f015b2fa400b81b919b600f41938af107ca4f0c0fa81971f160e8c66f403d99d200f46728be90396008c47f88ef233e005c66d804516ce318405681692b0a33b2056c017015a336a0e5c03d17d2) (q (ReplayFast.packedGroup 6 0xf4432a854914261bcc46488c5256e246c1f9906107421ab417f42df9cc63be41f78efa804702b401142d9815a2fda0a1c14303b10b1615f8172857b1d3415e42a5870e3344469408b81160a920cbc7730656065a152c0ad1a0502e605680b885330c6c0b942338f2a1c2c38682432c09087e0568d0a83ef02b468841e9847a0c5a0bfc0ad1a1607a46844173815a05fc5eb4151815a0a62010c0ad03ca008410f82bf015a00844cd800904e64d241b69367002e2f945b7894f17c100860a88272801f02b43e88233001e008411681f71c1e1dcca7d817284eb1c3413a406993060ddc034820e848f091c8f442a3a04e40bc22188cc839342e402241a5834a07220fac1a503e903660d280d8854306946c4429f834a0b7a14bc1a5064d051e0d28146850f069493e426b834a0f520cbc1a5032d05b60d2816c82030694080406f834a01ba0afc1a502bd00360d2800c820b069408241a3834a068a134c1a505cd09960d289b484c30694b05425f834a389211fc1a529a108c60d28dce845f06949f94227834a4ef2108c1a5042108960d29042808b06940224223834a0d2210cc31b16f1023e216808e842f10ac8574001834a0002107c1a51f61082e1058c1706422cfa105c0170549080e6818d0f1a0e08bc68941f783ee29820fcc40f2a1e3a34927868a83db3acc83a82612001076614f8322814f0ddc05341c587ca13f20d8c1a50fed011e0238e7f03623a2473d41b184ce158a0d7c26b267d004610e8011044501a635280688343523411d41918b5a17720c7c575041d059e96a85872aa5053e1718024828340342778f2e818f33bc71d871d018e3d2a08cc8cd087e3dc481540479cfe09940234115822a1c8c3908fdc822b3f4438e8fd2821b096474d40eb84fa12940ee40df86de06c2069c2611f5503460688fe504b23a52068c26704b63a1a063c26704b63a3a062ce8f04b63aaa060c2611e8502067ed8fb904c23a12023c25f04d239da00ecfb51fae09847404015a2ee030400e80150fba4f84385870d0485005600a879501e6020416c855901a25a5410c83351b5a1efc3258047092647045934047808e04340a08f93158100563ca80f301020b642ac801d0fba4f840ea85f501a2456c06281a50b86005cb4a837f04320cd46d687bf022a005413d8123149a0114063818501be13645938f16818f06942ac801d010203cc16c87dd27c25a5410c8335022a1e543df85f503aa048c6d680c701824f6c17c8211037a011c5868b09119e0502068c5590bbe13741959430818f0a0c0fc40bd834a0efa040c55923fa03cc0408dff22e604ec9af4081834a0efc06080f30f2a15640d280d32656175c09a8125025e15ec2be857f27c20204aa985f503aa02f43df81232a6e011205ec1a50f620c0ca4d804507b200f2040c55901a6175c2be93e1265604bc09a80c1003a0344040830301d5020618c8795261615648fe89af0bae15f49f0915b06ce15e4995820d042e5c0c07985c3017a190c386853702ea031c04081190011020604081a081d70694995812f01d5046600b814f02322e242518b86829f34942518d5c81a31e5406985590bae15f49f0932b025e030400e80f3034a1efc0688bb101d70114352824281a703cc3ca8559034a04cc09d84cf097a43042be93e10bea075406987bf01a2048c5d8804481a7030407984bd027643042be93e1223215e40a784cf027204cc24987950ab206942e1838b0606011485c86430a6e05d419580c7818203cc181832d0f620c6437583670ab247f43a680c70012005c0698b4317ba30740778c2a81a7005c07580d3168e30e40778be081d7005c18a8bdb0d6e1752069c3a30b3e235446d88d9118a230c4a593f91ebe06ba063c55923fa03cc0638c0b181a306460a84e31282303a063c0f301821d342ac91fd018e03ac6b482c51996034c6af40eb81e603043a6855923fa031c0758d251986356c6b18157108503ae07981c52d2a0892063c009068a2d945c48b87044e2e2a060c0f30ab226443a480eb0502063c2be93e122da03042ef9497018d03060c7857d27c21d248ad838b06ce26448b685ab0af60694075855901e60b448fe8dff05020c643ca8135042604ec092812f041a059c33a80c12aa601149ec83010102064400481d917122d5c1018b8a83b307646928d0d03b907660e2817d190e0bcc24c8f38838b34348b38d6e83232f1c6068c15167e303c0bc842501fa12649d04081810206420d6c8cb08f5020600b89bf179602046154191802e07120b3c8e702ce005c0d68191038b26fc5a141ad802e26fc60e4191802e06445f28c351d7a06b403c84a31d49064600b82df00f226fc5ee416782ce302c60c8b3f03da2f620b3c00902ce0d145c48b9304162e1a0b3c119198e35740f68d7a823334340ee811902ce31720c7c0eb0ab2296c86040eb8e922644079828101d615f40e290c081d744848ad401d81e615640d2822d046203ac849818f1bfe011400e812f292d063e3b982d081d702b40ef818f12e10076118822d001e00746ff80ea831f06942ac80f30fea02b40ef8a4903b20644118822d001e17c43ca91fd1bfe0f247b9818f008a295435b84a3074604cc82c41d9938e005c53141a1981e303427181a1181504de47783088147223c297401b847a006c05684e527b2161c29385790a3e) (ReplayFast.packedGroup 6 0x1760ec8017001a050c01187c9243e02b2006c01703ee003401181d9041a487c1ab806500ba52441af4065802e003401181d9243e0d5c379820d06da1c6c8b884cf06be126499b921f041a0ddc132820f241a065404987470a66075409180952935017600b808b0286075c16e400d83b2019402e800d069207dc00b807306a201bc109815102fe31a41ab82dd0f2a01ec47790d71362507c07a817502cd01ee1b69083061246cc9b4835e80e706fc00b92c510e625748cc82dd002a4a340a8406f80ca01741a4801706da02740f8815102fe0d5c700807b065a0d32032c1f7033e01740068349037e005c0328351251a4b140a8886b0cca490c8d985ab06fd01961a48017031a0194088815080cb01742af819f069207dc38d801702fe15141ab81d900de0f5c25c809d01ea1064245909d089a4b941af405d869201740a8808b0a8601bc07a801702fe0d5c0ec80650dd6495404581f70b521c6c00b81e1291e0b12032c017069201740a8800d251a0d4404584a70a8605fc1ab81ad03b1017604581d9001a0d240df81f7002e01741ab86f314261274a2680651196146c0cf8959259a005416e405d811607640068349002e12f402e835f094601cc38d81e1066a0b7482686f12b5a43e48274073802e07dc045835f094606fc00a81c1033e04447b092c5236621b42d5854f011e4f1a02ec4bd001a0d240df81f7002e0db42d6951d08560d4406692c5236621cc4ae9199060e0b72006c349002e0dbc16e805d001a076404581f7002a067c3ee801706da0cc4088806506ae01cc0e891b30862023e15f802c80e7005c00a819f03ee022c1af8f61021e16ac2a784ff05890196379954d05ce0d7a006c1f700ba005c1a4836f05ba00540cf87dd06ce0db42ab8073031a019405c85ad22e20c340788357288221ac436866511d6490c057810f02e6003407280f9011e1b7a078d09d04120edc08140b9802e0d241b782dd00ba0054039818d06be459c1ab80b903b101ce02e801706920dbc08b82dc80bb005c1a4836f05ba0d9c0fb871b02a21d2c0bf86eb06ae0764039864b03ce0d4442b805d11ea03d449081a706be4274078808a83cf076400b817f06ae3a2c0458543094e06b20e0c18d022f005408840738e3636a437581f7002e0db40a8809f06be01cc2a285430a76067c0458117236501ce00b815103ee027c1af85a900de03d484e831500e501be2ce85cd11de435c0ec801703ee31a416e817f06ae0db402e89b106a20d9c3a5870d0382124c25384a501160d7c2af809d07ae380474588dd08320edc30f806e83831bac0d6c59d0b9a23d449080730c963a2c0458c2d058901d600b817f06ae01d432586551d16022a03ac01702fe01d41ab417f893e1bcc0d6407591fe23bc7d9801705ba15142ce815906be129415f80750dd601ca03ace0f033e2dbc38d8c930a7e56c447988eb0b8e168c3e8801702e6195c03a817f06ce2074aed814b0f0a070490787a5020a0c643a682f080eb168c29f80172b6223bc47888f321ae199495b89b1283e03d407e85190a3607641ab81592bb20d7c04590a500e906b607e81ac81db03b400441938b861e6c29b40ab808602ac1504087810e0b52055c0ab2a6229a20b5c37b002e52720abcfd504b23fea08fc19306c503c600481f705b2129c2cd94c711ea248402e928d057e0ae40f340cd82ae168ca4a816b10d6033407840b98172047ca4b41f7980e005c0fb4391896a022a13bc21303b1090e2af808a818b031400e418f848609dc0c7438d8c7a18e42474349978a005c1a4438b802e2cea041c009010603aa197d45d011503b6197801701d90d5620e808a81ef03dc0cd849906430d5400b8c3a81670c0c059411facca133c849855701e6047a161c0c3058502be1909403086202ba1c4c2b11d710e1e14e8462870b469c99d438382f2151c18d8dc687030f5c04542bd8f4a1ab415e435d8aae022a1acc0bd0d5a0b443a690cb070e1e1444d889d25fa23ac49086eb0f4e1ca432a84932626022a1a9c359002e2f32163c2c7001101660c6928d00b20d9c974819e85472d0c00b83528407310400b835c8233046415140ad815a080a105c0ad04150046056801081d702b4075415b815a056a016c0ad0059077605681dc84fb02b413e40f7815a03da0f0c0ad03c1035e05680d6833702b40cd4171815a05c213fc0ad04fd08a6056822880b302b402c40ed815a03b2088c0ad02210dfe0568a8086fb02b4b38437b815a55c21bcc0ad14a50dd605689da843b02b410e4373815a281a1b8c0ad14050db60568a0486cb02b46b64363815a358a1afc0ad1a090d760568d7686b702b45c54359815a321a1abc0ad1a0d0d560568d7086a702b45c44351815a2dca1a7c0ad17290d2e0568a66869302b46374347815a2d5a19bc0ad066d0cd60568378864f4d74245421185ca084215bc0ad056d030667782670181097e12f90728037139400d90ee86470cb40cf4317813a022a18ac4a7011505ee20d808a823f047c85040df81be15cc0bd42ff81ea1d9a0cfc19f05fd079e6168172835b06fc2ce856503ce143428c945f0b9505ee07e80df21a605ec2b7886f0a2e06b2183c7dd03a1047e183811f2c110c1e2ab83d7012a10641de92e30af6502415f892885ff02b468742f988560bcea04808a810702b404142e7893a))) (q (ReplayFast.packedGroup 6 0xcea009c02d01d2039409c81af009e18b41168013279e017e0a393cb029d004e110801b009e18b411680130112017c03180a703ae16c407c82af0326090410ac21d002d03a609c81af009e00b407441af81ca0a740334169841a452421590db04a503a6072822d026a048414882b7279606ba016c02d034e03a20aec17303ee067c32b95aa805b05a40164077863a00c2016c317047a18b402781d7045a0854016863b03a2493c3bc8301229900b611e817300121964016822d042a08f40b984371d5e408403b807901ca3bbc001883d1096057479e8301061605bc819826d041500b62be82eb05ee0bd49319411005a0744819416981ca08cc0b4427184e200c218bc13901d3039414e80e8862b090c1ae821c847720f441c887921d6178c11d400d801a36aa186c00d0b090c1e0069354803f003400f403f801a00fa114c00d045100a6006802885f7003417d42bb801a0aea178c00d1a7d0b9e006858282bb00340ae4161801a0582067c00d019d000e006800285c700345ff42d9801a310a154c00d16910a0e0068c4a84f70034628424186ba153c0eb4231848615540eb4131a6be04c48b9418f8462063a0f7c35d058d01ce3778072814b07f42ec857b0212122c29980a4835b15ec2c693ec832b17a466a41659d621c8c7564117822e022a0adc451005d03d67a68f9904b63d5a05cc5250a660722030c639040d005e00b8031801a0b6200bc0591f2a056c24f81f302ca018405c80170062302407a836b057e3e040848334817305ccb4a87950fba49ac40a8367017203d41a481ef070601420b2cf95094a043a0adc06126560542018c06126563e540798009094e12742518321033610ac0f381f703e605cc32c8f9d006201fe103863d0c724cc2030c059033e0b8c030932f0e363e540b282cb01ee01fc8998195053a07cc1c08173091e056c9d8407f80c21c6c113807e82cb0184113871b02c9018638d819f03ee0b8c018806102cb0e3c03fc1f3125101860fb819f05c600c438d806104825ba434e807e80c307dc0cf82e300623e5421b871b22663d640ca81651f1601844948fa7052a353a030c25504f60a0c7a780611ce9065638d818183e607420b2c165030206540d682a927620b3a171cf9d0cae0b3e0f9817280ff0e3c0cf81f700fe1c6c7ca80f72b5a12241718380806300c430d861d059d0b8e0cf807f0e363e5425384a329aa066c30d861f050e3e8a03fcf950dd217742ef857b0b5a14841ae8655093a128c7ce811f1a4a12243ab86391f52187403f41f984ce05ca04bc09703f1082e006820a859f3e8c3f38fa882e300340b842c78702068c0e0416982d203a2055c1c90156022a162c6f106d620243a287cb2d2e57ec39587290f1e181c35891be857f10ac12b427386ba09ca143c6ad050d0af61c081a3091d065e0cb8172857309dcb1841e781ca079a150c62903ad0a1e072846284eb0e04247427380ea1762132c08b2ad2070212bc3810915076609b8024827b04f40ec41a7834e07620d1c1a303b1025604a81d8811302240ec423f862e0762072c0e503b108ce26581d8842713240ec420d89660762104c4bd03b104c609881d8827704ec0ec412f825e0762094c12903b104ce09981d8823b04740ec4125824a076209ac13503b1081626981d8827304e40ec412b825607620fec20d03b107ce15f81d8820f041c0ec41098212076206dc0db03b1038607081d8810b02140ec41f1840a0762048c09103b1048609081d88107020c0ec41ef865a08ca060c0710181029e0e780a682db08fc0b641e785962eda0f0c2cb050d077e1f283c483af0f941e541d387ca0f1a0e8c3e50d15022e20f808a8393105c04541c18832022a0dfc407011506e6204808a835b0ecc04541a7898a022a0d1c4b901150656205808a812b0254045418187fe022a0bfc3b5011505d6335808a82cf19d40454165881e022a0acc40501150226044808a811b023404541438aa2022a09bc3db0115045e1ec808a82231574045410f864a0d7a028c05106a104361c5834682070d6c00b8b4481eb0ca41ab40f186ca005c61b40dd81ba0d3a06fc27305b903361b88017134d02e60ef836c815f07f41ba40ad86f2005c4db409d83e60d2a04dc373002e26aa03fc0f300fd0206040818104ce074a049c2e3052d023e04590c503b101ee0768b8e80eb022c26781d880e71e241e886550a92139c9dc934711d61f0c15e406f837201bc741825d1f8101be12b810c80cb026c0ec405d8dfe037a02cc0f3001100360ec800d058d00aeb3181d8804729340e4400d802e016416e800d02a2008c02e834906be3ecc09b400d80b200ac00685af03b20194862834880b300ac00680590b5e59940ec40598056003400b815100460d240bf835700ba0d7c18484a511ea24840ec805906a23a2c325806f01ea4454aec406f802e0034011834902a201741af81d900b20d44252836106ce4ba4039405d802e0544011834902fe0d5c006815903b100ae0ec806f00ba0d24006801706da01d42d781a305a202f41af966300560b3c1a8916704ea0d5a03ac06f00ba0d24006801702a201641a88e0f00e701d40cf406f80ba0d24045801705ba0764032816502a1019600b82dd06de06fc03284c9097a0d7c1ab81ef01fa146caaf4065801a005c16e81bf26be067c088837b2631) (q (ReplayFast.packedGroup 6 0x4f42e093310a4214cc29381f302e611cc0174105824a085c215805b002207cc08240f9885616b40c88125064d03be0fe819081ab067c32b83108047008c09a8016818f00441c340a1826e093a011c02305f207cc0b980f3018e05ec0088177010202840768fe11d6a099c83b40a18142034e06a95f4818f008c17c81f301e60394063801102fe034c068804481d30a340c740d183e605cc07980c901da0a3406840d385f205cc16d80d101da0326aa180c881a357d411b87952b95031e17c817308c63fc4063829d01a618ec31f80d081a70a7417c8173227604440e085330a6214b403680d1902a03b4064cfe12006096475a40638c722932011c1f302e603cc072806300be05ec00880230c8a020202fc1d50bea18e40918a4d00be118a031c063057d031e2bc858708c103063da91c08167055c754408d826a05ea02fc0110089016e1ef81070915013e7ea8ffb04b641a2025c63f022d01261b483488027034473c80d31f75002e009800b037206fc09d801103e605cc017ccef0182399a009c00b002607cc00581a704960654126401383e606fc0dc8159002213940b981772b6d002e09d80f30026002c074802f00220544046819f001219542a484930742012c0d8804903ee01c4a6984270059012e2a483a10e9a0324a0281f711e6534a009c00b033e0024074802f092600441d08043002611441e080490e9a016c164819f00121954a0288f30a9207dc00094d30fd24c1416c4049833e002432a81b103ee0004ad581d105020b5a009c043001600bc249801303e6074402481b100bd01260cf80090caa15241d0874d0c52016ca0281df11e61dfc0fb94d30031004e14a800b033e1524074849300220e840258049008a07d4356800900b619543a6872d124a247c45b88eb07e60b5c28b83192415002e0088013009601240fa800a8097023409980448017002407480130022002c0248043008a189422881df03e631ac0b995ad0cb2093c1038cee802703cc0748011009e002c024804300261144227844b03e600240b98659025202cc0258efb01f202c4761404b95ca012a059c22101660b82009c04f0086002c004801103e605cc32c801314f6077c2f4824f19dd004e017801101d2013c0248129052a1354009800918d60f0c0fb80c701de05c48298fcb1dba3c44359830c81df154c27281f30b821d2c386820701dd031e19c80c6802704a40e785c501d2004499f81ff0a560ce419e80c70026077c31482e0818f1de4170404f801203a40088221009e07a40b986590272031c272924f0aa656dc9888cee818f04e4046800903a6075c10685e90c3e075412680c6820b04140b940f99d863d241738f9681d303e40744105849e020207cc04d089e13ec0e940e9809a03a40e984f9262200bc00880f309ca13542e080ef801207cc09c81730cb256dc67740e9838a013404693ab03ee00bc008823303e604e400481730cb2071400095ab0c3e081c31f93b0816737dc19f408d8c4a056a025c7b1024d00be04680090096124c1d080b30d5a1894165802f03be01346359129033e1d3402d40c98c520b2401740b38682012a046d12d0097012c10280088097084c025407d851600c2027c7790541012e0fb849300220e8402580490086013410481f3025205cc32c804f0d6e1cb448e88bf230e3d7c3a6912903be29ec302862500f9016e32a92a900b5012e008802f0c4a04cc02581f70c521814988813b03e604a40b9865900fa1f9c7cd407d9dd63f5c1868f18809707dc24983a104260824025802f008601340f981730cb2013c35b807d2bed013e32c811f214e1bcc0ee80ef12fa0a8a025c71b0c4a187c08986b7023e07cc0b981d50cb21bcc112401b8592076a008c01127b2006c02585ab016609dc085404b819200440ed823d009605cc0cf81f700620544b2688fb11424fd41a4404b80224f6400d816f0c5a013c01781430306012c18181f10369012e00893d90036498c2bf80e90036060c00893d902de18b4027802f028606cc0da96d7011a062c0e5804a81d307c400d40c980224f64288801a80d304947ca404b85d60a5c059401b8022076c11e81f70c5a013c9ec802f0096043c07980090d6e05cc0a18221003601a40b19523053a56dc0f6406983ee043c0798009053a4b940a8404b802208f403493d90b5602cc02540a785ba0c6c06e408584320d5a034c01127b218b4027802f03b6021411e817304163db411e8143045a01a410e85ab00ea175a034c19f03fa01a40b581f702e600c40a8859b2c360162042c23d066d017e004815d000100b61fb850907f9004e2278d868023029c016823d0442013c316801b045a05cc00884510466069c227844b041a084c09c800903ae19642c982e9039e094c0fb8013043a017c3bc815f00f20aa4178859b0491017e0e88f9c8027013c3168231030a498c0b78303036d0046072802d047a0884027862d045a0a74148801300ce088c02f813d010a16b42d881d7026e032410e837700210326027862d00360322042c06700820b94116804f00be0884316801b055e0f8404280c9846258e2042c067027a021400881fd056d0216027862d041e0212053c12900c5021610e82410bad018e09280168027048409c81af002603940168221009e18b400d822d047e052c04281d7020a009402f85b10192) (ReplayFast.packedGroup 6 0x58480b8007108d015e0fb964d0031014e181832b0f6208843d9805300ae05ccadb808080af04d409c801680a70c0c19587b11c0a014c0b98e511c0a096caae8e1080a739440fc8db0804f09bcadb401d826a3e52002c29503e60a4c1488115028e0014765801d1cc2009c02980572a9e3b3a00ec2910526051c0028ecb03e60454aa88ecf04b605ca002c005003a1834186401d8522051c7ef400583e60a4c1488115028e192c0028f05024254cc00e8172800b18340f98293052204540a3800d000a009c0628e65026a3bf2062c1470c960484a9980c502e504560a181470926192c77881150c1a0c340068f1b000a0484013816483ab41ec0b1828282cf058c06f40f381e6059c0ba824680831894020817705e506ae0af80ec80fb16bc00a819f035601f42a6804903a9077e07d80dc82a708f402cc0ed02a60b8a001c00300b1035606a805880c3018402c415d82ba0162000c0012b3507761628058818f031c02c407380e60162078c00101e1074e00081d283b700040ef416582ca0162060c0c100b102ae00080aa817f02fc02c41d7800209920eac35900b10746000956881070004041805881ef016400080f68043008402c41cf80020c1a08ac11500b103ae02c800101d5072e1a18058838b0c2402c40198002006402c40bb817601620dfcc2d00b1066e000819a837315a402c41b78492016200fc001003e016204fc09f00b100fe01f8058815302a402c4097812e01620dac2bb00b106ce189805883633ecc02c409180b2000404841af9f3e01620d5c0011f5d01fe03f805880f701ec02c407180e201620d3c00114e501be037805881f703ec02c41a589ce01620d0c82b00b106669a8805880cf0004033805880cb01640008064832b4c9402c4193976a0162031c0590002018a02fc05f00b10646b118058831f472402c4043808601620c5c0012b490616000830e8083010402c4033800200cc02c40238002008c02c41818e3e01620bfc0011d1905de02c80012a7905be00087c082d754d402c41698cae01620b1c6f100b1057e35b805882b70004889805882b30004692415780020a8a0a7c49900b1052e2518058828f1c8c02c41438e42016209bc4a500b104a6393805882471ca402c411fa2220162087c65900b1042e32a8058820f129c02c410580020d7a080c72b00b103e6396805881e7089c3b18175020103be0008ff88133026407781fb00b7163c02d40ef81320b0a076c001021d03961288de506a903462c0808081970d740e440038e36000a030c71b00c1031e38d820681831c6c07640bf8e360742041c71b0105008638d802080331c6c00c40bb8e3656fa00fc71b003d00fe38d803e81531c6c0d540978e3602ea048c71b0eb901fe38d913880f71c6c49440718e3609a2037c71b14bd019e38d96e880cb1c6cb1d40638e3656b202fc71b2b95010e38d822e80831c6c22640338e3617b2011c71b2b450026ad583108007521c10340018006000416585b501ca002c0d240018046000c119820d00f607cc00181a7046600240b9865901ca008c0058033000204a409c82df1f0a3d247618619061900ce0fb80010006069c11e80330fba000c00580e5034e08cc00481730cb2000414e829104f2010417b95aa8067002c09c826a804704ec00140018006083411980010d5a002432582130926069c165806303ee1cb448d8925118a467c8e59509043e0c8485380fb066609f417f827a8003000c00580e50c96083411981a70426124c05f813903e607440b981e1000207dc01181d500c1008e00493e101da41ec39587e9123609248cf8c97043d000e01180f30012010c00184a7093a0194190400381e6002400182cb03ee00cc30d864b0d5a010c01180e50e5a246c49288c5239654240f9805f052a081c31f806506421bcc11a833280cb00cc001861b01e6008c0f982070c7e05cc072804300be019414e85ad002a03042ee80ed026a01ba032c0f3030100ce018804301e600240118033094e127419082b901de040c1a9854b06d205e40f98173063601e40cc4033800603cc01180e503e6002421b8173018e0a5432c8fcf201e3b9401982fb016a08ea001c2c9004603cc021806501ca07cc018800902e61964063843703ee000c253849d06420ae4077810306a6152c18d807906d205e40cc4003a0ca3b947e786b3000600cc0d0406583e60394231861f01e6031c0228221012e03cc01180e5018e01840688043808603cc01180e500ce118c30f806480cf010c07980230c3601960f9807e808710ac07980090046039407c804308c60a1c230857f0b2a01940f980c7059a0a540b98107291e049406b821704220ab2032c0e50856010c230857f01f204d4090848b0a6607ec10a80e50856010c230857f026a0484245853303f6494c37580f308c6165407c81e703ee016c004802300ca02440b982950492032c06b8229004a5b840cf404381f210ac0f381f700b603cc004802301ca041409a81210086494c24586eb0a4214cc29881f302e602a4038806725c22ecc0fd859505420924114819f06461ef2038c02301e6002408281f302e61964215804301ca0044090821724a609a42458527079e1bac03883a101f21ab4312845b0e4e249445b83f90a86035c10d8168820b041400881078856016c08381f302e6553c017410781ca)))) (q (q (ReplayFast.packedGroup 6 0x43c07c8925116e00b403c805080031f8c002800900161ba4008800103b6001c31482d68003002400586e900220d7400e8001027a025411f80ef010d000600880e1031600040098086803b00740f9800902e60d7400586e9002200640908dd103a2075c02381170141007600482730afe15f42bd835d03e6002c00887e3006a00e41c080410242047404580450c3e18e4074811e802f186c0634013847e052401b400981da00243f180130f2a57d400b80050fc60074076815f206a07cc097813b024a04d42c08ef320de3c747599001029600a412e806a802703b400480ed006200640af87e3000a0cd417e801320a63e042c780e702ee4154060813b024a1232009c0ed006200640af87e3066a0bf48298261002500760738176803300c400c801703fa0a3a00bc0ed0fc600140af80171f463db409c829d03e639d47a7826302e5006607685c700121f8c002801d03e2060c00c401d81da00c43f18005026e007404681f3027606ec0b9408d81da00c409b959311de467c04681de803b03b401881372b2623d449087e3000a02340af8123003a06d2046c0ed0b8e00243ca91dd0dd603b409b815f2b2623d4044c921024502060e280ec80cf03b407e818080bf03b402bc1371f29013e09d808c807b052c7ca403b81da04dc2cc819f00123bfc0fb88f5015624843258100806f022c0058354806b0e442ec857b04ad00ce08480330b1e082495280a480670824084811b014900be0fb9173033d009e05e82d1265e1404356874d09261bac0c7401f82c60dac152401d9eda07cc14c4019a11e08fc01981391f29004e073815a801305440188013001207cc1384013833e04dc2d2815f1dfe23d4490812306921bac4c180c10212064c15e400986d204dc4e64007809a074a002c00503ee00c400387af0c9603b400f80152bea0544375809e800f0014140801303ee001c076815f066e067c83e8757017e02ec02f8173048608fcaa1829f200209647ef86210022025c15a814503a9001600c8011000e07dc0098027005e05cc00e8019001211e4087800b04be022c002812b008900ce0a58107033500be1958027802607dc003819f005e0022011c3810722032a00ec111021e002200cc03103e6006400381f702e600740cf87570065007e18c816701be1f14726401d82e6001c00981f7001211e4087832f022204e40e44019800e004c00c81f305c605cc876815d01a900660f9800700260074317817300320bb4171815d0aa647342be8297280200f43cb8244803300740fb8013000e0c64089815f02b2139489e80d50032154c8e68577003e5bd40ab401f8352009c06c401d803a0c0400981f7000e0a6c14881ab05d641f40a081c3016a007c2778f3e803f044c79a901f014657fa00ec013000e0c0400e823d033e07dc0b981690011004e14e8012803b43b4171401383e600d4312815b0d3e019c005801d006e007c031802300263eec1588f03024a3d22009c1730dd6185c0068ed30712048448a8e5f04b23b32006c30d001a02d40e58121122a004a01ac1f300460a5400f8037003a00ec0338063006900ee30b86151f9900d601a8fcd1dbe015c805403580763b247dd80b5006a013c87980ce807700ec43a90eb202e013e34b82ab05620a2405a8eb9122a3b3200ec01d033e00be0b482ce803b08840338143006e0cac0b9810f0222007400581a72b6e013a00ec173021e044403180e5021e050c00e8139027600ba033c0670c4a05dc0118295006e007c03181f70102067c3aa81f302e605a480a8fd900ae3bb2040c32b049a05cc71d813501e9019e01881f302e6008c14a8037003e018c35681f7000e020403380c902f602e40448095018a048409a820102da012403890548193052c083810f033604a489e891b02b2467c3ab80fb033e005407840c582f608fc0448095024204d419b80b902f654b40e4837d0702005407b408183e605cc01b8063027204ec126802e80cf008c14a801f00ce05dc82d8fd320263b9c30a805680cf07cc0b98023052a00dc3028067021e007600e817a80cf403c7728fcf00af02d40064053829603b201bc02300ce1a7434c869f0bfe186c031828100ca031c159829d006e00e406090191dea3f8483180b50c32003201cc1a305e500de0b9800b02fe0bcc06080c8803f0b3c12a8007003e019c032869f0d32397472d907f203600e40ce401f800e007c83c9005053a096c7f14033833e05a483c401f84aa015a003c74d0632001c3258053033e1e9c49c89211262467c30e828100ca02fc08f807b02e618fc1818037033e07dc019815f003e05340824033825203e42498032806f014c00382810176187403d805f028900ce0608fdf200209d412c81211d65001e0f9800702e600cc181808080671d3418c81f700a6067c0b981690f4e24c48cf800700660d9c9a18303006e007c2ea805780c6093201bc053044216040cf817302d2394406940339972014c0cf817302d241441538170800f00dc181805306320c14177874d02e6067c0b487a71276472c003854f00663cf47ed8057204100de02982ef060a0c0c3a6831902e6067c0b487a71276472c00382ef060a0c0c79e8fdb204200dc02bd075045623b201bc0530c4600cc353930b0b560612003c19f02d23cf47ed9021006e04fc02b90750c4600cc0ad84ed0d3e) (q (ReplayFast.packedGroup 5 0x7dc2e08005091e1484299853100da000c00990668007123424780050b82001c001861d0359004e076810f02963c4c0aa829d052200441588186801303b400780570011003e000932f03ed00260768009027a003413e80d7013200f404a4009800203b40f9817303ee04ac070800f0012004c2cc801b036e006437582852dad006e0f98381002e0af412186eb00750066076800d015e166408781b71f121bac479848f0d9a4adc1e792e7058205f2009c00d002609f2007c00102e607dc006805f002609f408681310b5e09cc05f800e8027038406d80330186035c012805b0399000e29985210c36000a007c0ed0296043c009400d81da07cc0b9800d0296043c0079068802701e4753400f800200340f981f7001e089c003400f81da00340a58068801b00040f9817303ee07941c0800d002604440558175002e048448a811d058e006c00780390af6163409387b123d1003e00081f700361e7c038800f04720c8c10a4017800207dc1c0811101561e7c15e8257015215ec00780f280270004006838103e607dc0f2819f002e0c5400980aa802f020c7ca4013870204d4092806f00250036000800c802701ec15e400d86ba4e440fb40098b5e58f2003c38d018d001629389c8800303b40048001000a0a4c006835d026604bc06d80e1023a04ac0038273006a07040a78093015a0762006c0ed0296001e0028133025e3e52002c00103e6001c006817301da00c40048015017e052c0af87e3021e03e448f88eb000a067c0ca831d0e9a40a489e81ce801b00c40768009000e00540f9800100321f8c03a800502e6067c0b4831d02320194027902d004604b40a78352800f03b40f98001001200640af800700ea0d740b9800d04fe019c10181ef026a048401a400d806203b43f1800500120d742d2815f0f8a03ec0b1895512b2461c49087eb035e1d34325816901964be40cf400781da00c40af814b000e03ec0b1808912b1001e076814b03e60004004801902be1f8c002817304fe019c1018209000e003408c80a704ee3e3a006c063002d001e0768009029607cc003815f003209fc0338203041205cc00087e320ca415c7728063052a0a741d28071001a3f3a003c10f02e5000607680310002002c00883a1001200640af87e303e609dc097813502e60014003835d002605bc1698049003a018c025802c803b09340934013806203b43f1800500220b5c026808709ca002416a83a102e6001c1ae85bf0032057c02495b70026053c00e802d808a0ce40f5401d806200242d583a1000e0d7400585bf00321f8c020809106a6040c04281bd1b49004e00580110165001e076815f0296) (ReplayFast.packedGroup 4 0xc0d184930016014400c8021033e545400281f302e6003c13d82d9007e00a2007c00f02ce06da014c10f037e246c492919f116e202c28b802880430084011827a803300dc00c801d9c1e067a00cc0030926068c0028151006e003c05b801d11e20c6403b866502e62dbc0a940118022156c02840118056014c00c80110412014413b8001004a008c1014011806e014c00c85af000617649af8277033e0374081801100e500ae01b80190b5e00c4139827701ba01740814019806e00641ae80752721006601b85af005600540cf82d10e9a00643bf834480630e44001402f8412000a000c001005d007e00f8030807b01f4018403b806207740764039870a00c2010c021006100de00081f6806b00c40f180ec805b03b40c48030805306cc0764025834203b2011c199006100760e38030803749e40184019832203b200bd5730061004e1d180ec80231094076400f8b3203b2006c31b0061002618f8030800f04dc076400586d200c2001c00302120494007800d01d63e52001c00103e605cc0fb8009026a000c00b82bd04ae00140bd801101a100161c6950100fe06b2001c00101da0024097813503e605cc0fb800d08d6052c0878003000a089c03040059dca3a9c7898055005202c407f4003800203b40f98173021e052c004812f026a))) (q (ReplayFast.packedGroup 3 0x1c00181fd0002023c0298022800f000c2d78036800705440028037001a05cc0018011010223bc47888fb11ea467c33288a11242001c195823d013603340dc803b0692038c02c4007800e037a006c005000e00340a880df000a151c00f4011800600140cf8009059e003c12a83371eda04ec81840038926000c07b4007800a00dc0078007033e00240f98173008605a419b9032800f00dc00292e906ce07cc0b9800d02a2001c01c400f831a00160288005069207c40c1933f259e0424060816b1f4d00160078011000a0aa40168102800b0b3c01b800502a200b404088ef11f606c4450820300360072007c0370022) (q (ReplayFast.packedGroup 2 0x2c0858789002e24c447581a52bde0d4a005c003006e4a6c0cf4007806e000c00280090002001c0cf935f002a002c04e827f040654540bc8283002600d40cb40078012001c0084009805e000a003c00f000a000c01e80368003001c0018037000a023c0fe8001006600240858027001a00460128202801b) (ReplayFast.packedGroup 1 0x1006e000c00293908003000403a8002800b00041ae8002800300240008005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37255 : (runProg 6 (evenMask 217) (s37255,get4 s37255 0) p37255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h27 h64 h78 h87 h88 h90 h91 h93 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3211,(R (R Z7563 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z775,(R Z4366 u22 22),Z775,Z775⟩,⟨Z1869,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1869,Z1869⟩,⟨(R u113 Z2518 113),Z6320,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3498,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1033 88),Z4644,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2029,(R (R Z5257 u27 27) u91 91),Z2029,Z2029⟩,⟨Z2674,Z6789,Z2674,Z2674⟩⟩,⟨⟨Z328,Z3771,Z328,Z328⟩,⟨(R u90 Z1347 90),(R (R (R Z4845 u8 8) u27 27) u91 91),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,(R Z5503 u22 22),Z2203,Z2203⟩,⟨Z2808,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u107 Z542 107),(R Z4048 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z4999 u27 27) u91 91),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u109 Z2319 109),Z5781,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2992 90),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R (R Z7726 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z828,(R (R Z4494 u27 27) u91 91),Z828,Z828⟩,⟨Z1889,(R Z5159 u78 78),Z1889,Z1889⟩,⟨(R u113 Z2552 113),Z6536,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z187,Z3619,Z187,Z187⟩,⟨Z1138,(R (R (R Z4739 u8 8) u27 27) u91 91),Z1138,Z1138⟩,⟨Z2060,Z5309,Z2060,Z2060⟩,⟨(R u113 Z2718 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3829,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1433,(R Z4873 u8 8),Z1433,Z1433⟩,⟨(R u107 Z2228 107),(R (R Z5678 u27 27) u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2846,(R (R Z7172 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z596,Z4120,Z596,Z596⟩,⟨Z1731,Z5030,Z1731,Z1731⟩,⟨(R u45 Z2335 45),Z5960,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3056,(R Z7393 u16 16),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,(R (R Z7786 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u90 Z924 90),(R (R Z4510 u27 27) u91 91),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1959,(R Z5177 u78 78),Z1959,Z1959⟩,⟨(R u113 Z2612 113),Z6638,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3674,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1240 88),(R (R Z4761 u8 8) u78 78),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2086,Z5373,Z2086,Z2086⟩,⟨Z2762,(R Z6926 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z417 1),Z3867,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u93 Z1510 93),(R Z4912 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2246 43),(R (R Z5695 u27 27) u91 91),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u88 Z2885 88),(R (R Z7291 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4174 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1775,Z5055,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6086,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3104 u128 128),Z7450,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3454,(R (R Z7829 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z999,Z4578,Z999,Z999⟩,⟨Z1991,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1991,Z1991⟩,⟨Z2651,Z6727,Z2651,Z2651⟩⟩,⟨⟨Z285,Z3716,Z285,Z285⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z4795 u8 8),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2782,Z7018,Z2782,Z2782⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z3978 u8 8) u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1558 90),Z4936,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u107 Z2278 107),Z5759,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z2972 u26 26),(R Z7349 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z695 u16 16),Z4222,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1830 107),(R Z5082 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2490 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7487 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3235 u64 64),Z7612,(R u1 Z18 1)⟩,⟨Z810,(R (R Z4476 u27 27) u91 91),Z810,Z810⟩,⟨Z1876,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1876,Z1876⟩,⟨(R u49 Z2524 49),Z6352,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z174,Z3536,Z174,Z174⟩,⟨(R (R Z1067 u22 22) u29 29),Z4688,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2043,Z5271,Z2043,Z2043⟩,⟨Z2678,Z6796,Z2678,Z2678⟩⟩,⟨⟨Z335,Z3795,Z335,Z335⟩,⟨(R u90 Z1352 90),(R Z4859 u8 8),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2212 43),(R (R Z5666 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2821,Z7102,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4075 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5013,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2323 109),Z5802,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3005 43),(R Z7381 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,Z7749,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4498 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1913,(R Z5164 u78 78),Z1913,Z1913⟩,⟨(R u113 Z2556 113),Z6560,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z191,Z3635,Z191,Z191⟩,⟨(R u23 Z1160 23),(R Z4745 u8 8),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2072 u8 8),(R (R (R Z5315 u22 22) u27 27) u91 91),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u113 Z2726 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3847,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u90 Z1453 90),(R Z4879 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2233 107),(R (R Z5683 u27 27) u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7184 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z605,(R (R (R Z4142 u27 27) u78 78) u91 91),Z605,Z605⟩,⟨Z1746,Z5039,Z1746,Z1746⟩,⟨(R u45 Z2339 45),Z6000,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3075 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,(R (R Z7795 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R Z960 u27 27),Z4554,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1969,(R Z5181 u78 78),Z1969,Z1969⟩,⟨(R u113 Z2617 113),Z6658,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1244 88),(R (R Z4767 u8 8) u78 78),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2090,Z5377,Z2090,Z2090⟩,⟨Z2770,Z6941,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1516 93),(R Z4916 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u43 Z2250 43),(R (R Z5699 u27 27) u91 91),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2937 113),(R Z7302 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z639 u29 29),(R Z4184 u78 78),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨Z1780,(R Z5064 u78 78),Z1780,Z1780⟩,⟨(R Z2456 u64 64),Z6112,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3113 45),Z7464,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,(R (R Z7836 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1009,Z4588,Z1009,Z1009⟩,⟨Z1995,(R Z5218 u22 22),Z1995,Z1995⟩,⟨Z2659,(R Z6765 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R Z294 u78 78),Z3737,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1334 90),(R (R Z4805 u8 8) u22 22),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5451 u22 22) u27 27) u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2786,(R (R Z7026 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u90 Z495 90),(R (R (R Z4001 u8 8) u27 27) u91 91),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u23 Z1580 23),(R Z4957 u22 22),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2301 45),Z5764,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2978,(R Z7357 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4268 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1847,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z1847,Z1847⟩,⟨(R u113 Z2506 113),(R Z6256 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3178,Z7526,Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3252,Z7619,(R u65 Z23 65)⟩,⟨Z820,(R (R Z4482 u27 27) u91 91),Z820,Z820⟩,⟨Z1880,(R Z5151 u78 78),Z1880,Z1880⟩,⟨(R u49 Z2528 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,Z3599,Z178,Z178⟩,⟨(R u88 Z1122 88),Z4708,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2048,Z5276,Z2048,Z2048⟩,⟨(R u49 Z2687 49),Z6803,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3813,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 Z1356 90),(R Z4864 u8 8),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2217 43),(R (R Z5670 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2835 u87 87),(R (R Z7151 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4088,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u88 Z1668 88),Z5018,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u109 Z2327 109),Z5856,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3021 u27 27),(R Z7385 u16 16),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R (R Z7758 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4502 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1930 109),(R Z5168 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2576 49),Z6594,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3653,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1164 23),(R Z4750 u8 8),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2078,(R (R Z5355 u27 27) u91 91),Z2078,Z2078⟩,⟨Z2737,Z6878,Z2737,Z2737⟩⟩,⟨⟨Z394,Z3858,Z394,Z394⟩,⟨Z1457,(R Z4898 u8 8),Z1457,Z1457⟩,⟨(R u107 Z2238 107),(R (R Z5687 u27 27) u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2869,Z7257,Z2869,Z2869⟩⟩,⟨⟨Z612,(R Z4156 u78 78),Z612,Z612⟩,⟨Z1756,Z5043,Z1756,Z1756⟩,⟨(R u109 Z2360 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3093,Z7405,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z87,Z3433,(R (R Z7811 u64 64) u128 128),Z87⟩,⟨(R Z986 u91 91),Z4560,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1981,(R Z5186 u78 78),Z1981,Z1981⟩,⟨Z2638,(R (R Z6686 u64 64) u128 128),Z2638,Z2638⟩⟩,⟨⟨(R Z269 u8 8),Z3690,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 (R Z1248 u87 87) 88),(R Z4774 u8 8),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2094,Z5383,Z2094,Z2094⟩,⟨Z2774,Z6965,Z2774,Z2774⟩⟩,⟨⟨Z463,Z3880,Z463,Z463⟩,⟨Z1535,(R Z4920 u78 78),Z1535,Z1535⟩,⟨(R u107 Z2270 107),(R (R Z5703 u27 27) u91 91),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2949,(R Z7310 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4196 u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u43 Z1789 43),(R Z5068 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6140,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3134 109),Z7475,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z141,Z3465,(R (R Z7841 u64 64) u128 128),Z141⟩,⟨(R u88 Z1021 88),Z4600,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2015,(R (R Z5249 u27 27) u91 91),Z2015,Z2015⟩,⟨Z2665,(R Z6775 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R Z298 u78 78),Z3759,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1339 90),(R (R Z4811 u8 8) u22 22),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2176,(R Z5478 u22 22),Z2176,Z2176⟩,⟨(R u23 Z2796 23),Z7031,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4010 u8 8),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1601 93),(R Z4965 u22 22),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2310 45),Z5769,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2984,(R Z7364 u16 16),Z2984,Z2984⟩⟩,⟨⟨Z752,(R (R (R Z4324 u22 22) u27 27) u91 91),Z752,Z752⟩,⟨Z1856,(R (R Z5097 u22 22) u78 78),Z1856,Z1856⟩,⟨(R u113 Z2510 113),(R Z6266 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3182 u64 64),Z7536,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3261 u128 128),(R (R Z7631 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z824 u78 78),(R (R Z4490 u27 27) u91 91),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1885,(R Z5155 u78 78),Z1885,Z1885⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z183,Z3615,Z183,Z183⟩,⟨Z1131,Z4732,Z1131,Z1131⟩,⟨Z2052,Z5301,Z2052,Z2052⟩,⟨(R u113 Z2708 113),Z6843,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z3823,Z380,Z380⟩,⟨Z1413,(R Z4868 u8 8),Z1413,Z1413⟩,⟨(R u43 Z2223 43),(R (R Z5674 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2839 u87 87),Z7163,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z590 u16 16),Z4094,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5024,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2331 45),Z5868,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3037 107),(R Z7389 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,Z7774,(R u1 Z44 1)⟩,⟨(R Z906 u22 22),(R (R Z4506 u27 27) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1949,(R Z5172 u78 78),Z1949,Z1949⟩,⟨(R u113 Z2602 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3660,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u23 Z1168 23),(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2082,(R (R Z5359 u27 27) u91 91),Z2082,Z2082⟩,⟨Z2755,Z6896,Z2755,Z2755⟩⟩,⟨⟨(R u88 Z398 88),Z3862,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1503 93),(R Z4903 u8 8),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2242,(R (R Z5691 u27 27) u91 91),Z2242,Z2242⟩,⟨(R u88 Z2876 88),Z7279,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z616,(R Z4166 u78 78),Z616,Z616⟩,⟨Z1771,Z5049,Z1771,Z1771⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6064,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3100 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3439,Z7819,(R u1 Z99 1)⟩,⟨Z992,Z4570,Z992,Z992⟩,⟨Z1985,(R Z5192 u78 78),Z1985,Z1985⟩,⟨Z2647,(R (R Z6708 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3710,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R u88 (R Z1252 u87 87) 88),(R Z4789 u8 8),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2098,Z5410,Z2098,Z2098⟩,⟨Z2778,Z6997,Z2778,Z2778⟩⟩,⟨⟨Z474,Z3884,Z474,Z474⟩,⟨(R u93 Z1549 93),Z4932,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u107 Z2274 107),(R (R Z5707 u27 27) u91 91),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2960,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z688,(R (R Z4208 u27 27) u91 91),Z688,Z688⟩,⟨(R u107 Z1818 107),(R Z5078 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2483,(R Z6170 u16 16),Z2483,Z2483⟩,⟨(R u109 Z3143 109),Z7480,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z161,Z3491,(R (R Z7848 u64 64) u128 128),Z161⟩,⟨(R u88 Z1027 88),Z4624,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2021,(R (R Z5253 u27 27) u91 91),Z2021,Z2021⟩,⟨Z2670,Z6780,Z2670,Z2670⟩⟩,⟨⟨(R u23 Z317 23),Z3763,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u90 Z1343 90),(R (R (R Z4841 u8 8) u27 27) u91 91),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2196,(R Z5495 u22 22),Z2196,Z2196⟩,⟨(R u23 Z2803 23),(R Z7061 u16 16),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4032 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z4995 u27 27) u91 91),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u109 Z2314 109),Z5775,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2988 90),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z767,(R Z4350 u22 22),Z767,Z767⟩,⟨Z1861,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1861,Z1861⟩,⟨(R u113 Z2514 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3207 u128 128),Z7554,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3222,(R (R Z7565 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z776,(R (R Z4473 u27 27) u91 91),Z776,Z776⟩,⟨Z1873,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1873,Z1873⟩,⟨(R u113 Z2521 113),Z6340,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3517,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1034 88),Z4648,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2032,Z5268,Z2032,Z2032⟩,⟨Z2675,Z6790,Z2675,Z2675⟩⟩,⟨⟨Z330,Z3773,Z330,Z330⟩,⟨(R u90 Z1348 90),(R (R (R Z4846 u8 8) u27 27) u91 91),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,(R (R Z5663 u27 27) u91 91),Z2204,Z2204⟩,⟨Z2815,Z7077,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z545 107),Z4054,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5000 u27 27) u91 91),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2320 109),Z5782,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,(R Z7377 u16 16),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R (R Z7740 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z829 u78 78),(R (R Z4495 u27 27) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1890,(R Z5160 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2553 113),Z6540,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z1140,(R Z4742 u8 8),Z1140,Z1140⟩,⟨Z2061,Z5310,Z2061,Z2061⟩,⟨(R u113 Z2719 113),Z6859,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,Z3830,Z386,Z386⟩,⟨(R u90 Z1450 90),(R Z4874 u8 8),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2229 107),(R (R Z5679 u27 27) u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2852,(R Z7181 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z597,(R Z4122 u78 78),Z597,Z597⟩,⟨Z1742,Z5031,Z1742,Z1742⟩,⟨(R u45 Z2336 45),Z5972,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3067,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,Z7788,(R u65 Z65 65)⟩,⟨(R u90 Z926 90),(R (R Z4511 u27 27) u91 91),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1962,(R Z5178 u78 78),Z1962,Z1962⟩,⟨(R u113 Z2613 113),Z6646,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1241 88),(R (R Z4763 u8 8) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2087,Z5374,Z2087,Z2087⟩,⟨Z2764,(R Z6927 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,⟨(R u93 Z1513 93),(R Z4913 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u43 Z2247 43),(R (R Z5696 u27 27) u91 91),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2902 49),(R Z7293 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4176 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1777,Z5056,Z1777,Z1777⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6094,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3105,(R (R Z7452 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3455,(R (R Z7831 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1003,Z4582,Z1003,Z1003⟩,⟨Z1992,(R Z5212 u22 22),Z1992,Z1992⟩,⟨Z2652,(R Z6732 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z286,Z3719,Z286,Z286⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z4797 u8 8),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2783,(R (R Z7021 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z3979 u8 8) u78 78),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1560,(R (R Z4940 u27 27) u91 91),Z1560,Z1560⟩,⟨Z2294,Z5761,Z2294,Z2294⟩,⟨Z2973,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z697 u16 16),Z4224,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1833,(R Z5084 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2491 49),(R Z6236 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3158,(R (R Z7488 u64 64) u128 128),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3236 u64 64),Z7613,(R u65 Z19 65)⟩,⟨Z811,(R (R Z4478 u27 27) u91 91),Z811,Z811⟩,⟨Z1877,(R Z5148 u78 78),Z1877,Z1877⟩,⟨(R u49 Z2525 49),Z6368,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z175,Z3540,Z175,Z175⟩,⟨(R u93 Z1076 93),Z4692,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2044,Z5272,Z2044,Z2044⟩,⟨Z2679,Z6797,Z2679,Z2679⟩⟩,⟨⟨Z344,Z3799,Z344,Z344⟩,⟨(R u90 Z1353 90),(R Z4860 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2213 43),(R (R Z5667 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2827,Z7104,Z2827,Z2827⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4076 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u88 Z1656 88),Z5014,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 Z2324 109),Z5830,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3007 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,Z7750,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4499 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1918 109),(R Z5165 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2557 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z192,Z3637,Z192,Z192⟩,⟨(R u23 Z1161 23),(R Z4747 u8 8),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z2075 u8 8),(R Z5324 u22 22),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2731,Z6874,Z2731,Z2731⟩⟩,⟨⟨(R u88 Z391 88),Z3852,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 Z1454 90),(R Z4885 u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2234 107),(R (R Z5684 u27 27) u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7186 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z608,(R (R (R Z4143 u27 27) u78 78) u91 91),Z608,Z608⟩,⟨Z1749,Z5040,Z1749,Z1749⟩,⟨(R u109 Z2356 109),Z6008,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3077 u64 64),Z7398,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3415,(R (R Z7796 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R (R Z983 u87 87) u91 91),Z4555,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1970,(R Z5182 u78 78),Z1970,Z1970⟩,⟨Z2628,(R (R Z6672 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3684,Z244,Z244⟩,⟨(R u88 Z1245 88),(R Z4768 u8 8),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2091,Z5378,Z2091,Z2091⟩,⟨Z2771,Z6942,Z2771,Z2771⟩⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,⟨(R u93 Z1517 93),(R Z4917 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u43 Z2251 43),(R (R Z5700 u27 27) u91 91),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2942,(R Z7303 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z657 109),(R Z4186 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,(R Z5065 u78 78),Z1781,Z1781⟩,⟨(R Z2457 u16 16),Z6116,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3117 45),(R (R Z7467 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,Z7837,(R u65 Z128 65)⟩,⟨(R u88 Z1016 88),Z4589,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1996,(R Z5219 u22 22),Z1996,Z1996⟩,⟨Z2662,(R Z6769 u16 16),Z2662,Z2662⟩⟩,⟨⟨(R Z295 u78 78),Z3739,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1335 90),(R (R Z4806 u8 8) u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2787,Z7027,Z2787,Z2787⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4002 u8 8) u27 27) u91 91),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u23 Z1581 23),(R Z4960 u22 22),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2307 45),Z5766,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u90 Z2979 90),(R Z7359 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4280,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1849,(R (R Z5094 u22 22) u78 78),Z1849,Z1849⟩,⟨(R u113 Z2507 113),(R Z6258 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3179 u64 64),Z7528,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3255,Z7620,(R u65 Z24 65)⟩,⟨Z821,(R (R Z4484 u27 27) u91 91),Z821,Z821⟩,⟨Z1882,(R Z5152 u78 78),Z1882,Z1882⟩,⟨(R u49 Z2529 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z179,Z3601,Z179,Z179⟩,⟨(R u88 Z1124 88),Z4716,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2049,Z5279,Z2049,Z2049⟩,⟨(R u49 Z2688 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3816,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1357 90),(R Z4865 u8 8),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2218 43),(R (R Z5671 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2836 u87 87),Z7158,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4089,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1674 u128 128),Z5019,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u109 Z2328 109),Z5859,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3028 107),(R Z7386 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,(R (R Z7762 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4503 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1931 109),(R Z5169 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2579 49),(R (R Z6597 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3654,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u23 Z1165 23),(R (R Z4751 u8 8) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2079,(R (R Z5356 u27 27) u91 91),Z2079,Z2079⟩,⟨Z2745,(R (R Z6880 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R u88 Z395 88),Z3859,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1458,(R Z4899 u8 8),Z1458,Z1458⟩,⟨(R u107 Z2239 107),(R (R Z5688 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u88 Z2870 88),(R (R Z7264 u64 64) u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z613,(R Z4158 u78 78),Z613,Z613⟩,⟨Z1768,Z5044,Z1768,Z1768⟩,⟨(R u109 Z2361 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3094,Z7406,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z88,Z3434,(R (R Z7814 u64 64) u128 128),Z88⟩,⟨(R (R Z988 u87 87) u91 91),Z4562,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1982,(R Z5188 u78 78),Z1982,Z1982⟩,⟨Z2639,(R (R Z6688 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3691,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z4776 u8 8),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2095,Z5386,Z2095,Z2095⟩,⟨Z2775,Z6966,Z2775,Z2775⟩⟩,⟨⟨Z466,Z3881,Z466,Z466⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z4922 u22 22),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u107 Z2271 107),(R (R Z5704 u27 27) u91 91),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2952,(R Z7311 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4205 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u43 Z1801 43),(R Z5071 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2476,Z6152,Z2476,Z2476⟩,⟨(R u109 Z3137 109),Z7476,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z149,Z3467,(R (R Z7842 u64 64) u128 128),Z149⟩,⟨(R u88 Z1022 88),Z4608,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2017,(R (R Z5250 u27 27) u91 91),Z2017,Z2017⟩,⟨Z2666,(R Z6777 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R Z299 u78 78),Z3760,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 Z1340 90),(R (R Z4812 u8 8) u22 22),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2177,(R Z5483 u22 22),Z2177,Z2177⟩,⟨(R u23 Z2797 23),(R (R Z7033 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4012 u8 8),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1602 93),(R (R Z4992 u27 27) u91 91),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2311 45),Z5770,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2985 90),(R Z7365 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z756,(R Z4334 u22 22),Z756,Z756⟩,⟨Z1858,(R (R Z5098 u22 22) u78 78),Z1858,Z1858⟩,⟨(R u113 Z2511 113),(R Z6278 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3184 u64 64),(R (R Z7538 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3262 u128 128),(R (R Z7632 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z825 u78 78),(R (R Z4491 u27 27) u91 91),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1886,(R Z5156 u78 78),Z1886,Z1886⟩,⟨(R u113 Z2549 113),Z6440,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z184,Z3616,Z184,Z184⟩,⟨(R u88 Z1133 88),(R (R Z4733 u8 8) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2054,Z5302,Z2054,Z2054⟩,⟨(R u113 Z2712 113),Z6845,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z381,Z3826,Z381,Z381⟩,⟨Z1430,(R Z4869 u8 8),Z1430,Z1430⟩,⟨(R u43 Z2224 43),(R (R Z5675 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2840,Z7167,Z2840,Z2840⟩⟩,⟨⟨(R Z591 u16 16),Z4108,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5025,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2332 45),Z5869,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3042 107),(R Z7390 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R (R Z7775 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z4507 u27 27) u91 91),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1953,(R Z5173 u78 78),Z1953,Z1953⟩,⟨(R u113 Z2603 113),Z6612,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3661,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z4758 u8 8) u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2083,(R (R Z5360 u27 27) u91 91),Z2083,Z2083⟩,⟨(R Z2756 u22 22),Z6913,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u88 Z399 88),Z3863,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u93 Z1506 93),(R Z4904 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2243 43),(R (R Z5692 u27 27) u91 91),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2878,Z7285,Z2878,Z2878⟩⟩,⟨⟨Z617,(R Z4168 u78 78),Z617,Z617⟩,⟨Z1772,Z5050,Z1772,Z1772⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6066,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3101 u128 128),Z7418,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3447,Z7820,(R u1 Z100 1)⟩,⟨Z993,Z4572,Z993,Z993⟩,⟨Z1986,(R (R Z5196 u27 27) u91 91),Z1986,Z1986⟩,⟨Z2648,(R (R Z6710 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z276,Z3712,Z276,Z276⟩,⟨(R u88 Z1253 88),(R Z4790 u8 8),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2099,(R (R (R Z5444 u22 22) u27 27) u91 91),Z2099,Z2099⟩,⟨Z2779,(R (R Z7008 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z477,Z3885,Z477,Z477⟩,⟨(R u93 (R u90 Z1550 90) 93),Z4933,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u107 Z2275 107),Z5753,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2963,(R Z7323 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R Z692 u16 16),Z4214,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5079 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2484 u128 128),Z6198,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 Z3145 109),(R (R Z7482 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3493,(R (R Z7850 u64 64) u128 128),(R Z162 u8 8)⟩,⟨(R u88 Z1028 88),Z4628,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2022,(R (R Z5254 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2671,Z6783,Z2671,Z2671⟩⟩,⟨⟨Z318,Z3764,Z318,Z318⟩,⟨(R u90 Z1344 90),(R (R (R Z4842 u8 8) u27 27) u91 91),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2199,(R Z5496 u22 22),Z2199,Z2199⟩,⟨(R u23 Z2805 23),(R Z7063 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4036 u8 8),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1625,(R (R Z4996 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u109 Z2315 109),Z5777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2989,(R Z7371 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z772,(R Z4352 u22 22),Z772,Z772⟩,⟨Z1862,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z6296,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3208 u128 128),(R (R Z7556 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3232 u64 64),(R (R Z7566 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z808,(R (R Z4474 u27 27) u91 91),Z808,Z808⟩,⟨Z1874,(R (R (R Z5135 u27 27) u78 78) u91 91),Z1874,Z1874⟩,⟨Z2522,(R (R Z6346 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z172,Z3521,Z172,Z172⟩,⟨Z1039,Z4676,Z1039,Z1039⟩,⟨Z2038,Z5269,Z2038,Z2038⟩,⟨Z2676,(R (R Z6792 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,⟨(R u90 Z1349 90),(R (R (R Z4847 u8 8) u27 27) u91 91),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2205,(R (R Z5664 u27 27) u91 91),Z2205,Z2205⟩,⟨Z2818,Z7078,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4073 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5001 u27 27) u91 91),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2321 109),Z5784,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,(R Z7378 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R (R Z7747 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4496 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),(R Z5161 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z1146,(R Z4743 u8 8),Z1146,Z1146⟩,⟨Z2063,Z5311,Z2063,Z2063⟩,⟨(R u113 Z2720 113),Z6863,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u88 Z387 88),Z3831,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u90 Z1451 90),(R Z4875 u8 8),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2230 107),(R (R Z5681 u27 27) u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2861 u64 64),(R Z7182 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4132 u22 22) u78 78),Z599,Z599⟩,⟨Z1743,Z5032,Z1743,Z1743⟩,⟨(R u45 Z2337 45),Z5976,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3073 u64 64),(R Z7395 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3405,(R (R Z7790 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u90 Z927 90),(R (R Z4512 u27 27) u91 91),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1964,(R Z5179 u78 78),Z1964,Z1964⟩,⟨(R u113 Z2614 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1242 88),(R (R Z4764 u8 8) u78 78),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2088,Z5375,Z2088,Z2088⟩,⟨Z2768,(R Z6929 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1514 93),(R Z4914 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u43 Z2248 43),(R (R Z5697 u27 27) u91 91),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2928 113),(R Z7297 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4178 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1778,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6100 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3108 45),Z7456,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,Z7833,(R u65 Z125 65)⟩,⟨Z1004,Z4584,Z1004,Z1004⟩,⟨Z1993,(R Z5213 u22 22),Z1993,Z1993⟩,⟨Z2653,Z6744,Z2653,Z2653⟩⟩,⟨⟨Z289,Z3733,Z289,Z289⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z4798 u8 8),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2784,Z7022,Z2784,Z2784⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z3980 u8 8) u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1563 90),Z4942,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2299 45),Z5762,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2975,(R Z7353 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z724,Z4226,Z724,Z724⟩,⟨Z1837,(R Z5086 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2499 49),(R Z6240 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3165,Z7496,Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3237,Z7614,(R u65 Z20 65)⟩,⟨Z812,(R (R Z4480 u27 27) u91 91),Z812,Z812⟩,⟨Z1878,(R Z5149 u78 78),Z1878,Z1878⟩,⟨(R u49 Z2526 49),Z6372,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z176,Z3553,Z176,Z176⟩,⟨(R u93 Z1077 93),Z4696,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2046,Z5273,Z2046,Z2046⟩,⟨Z2680,Z6801,Z2680,Z2680⟩⟩,⟨⟨(R Z347 u87 87),Z3800,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1354 90),(R Z4861 u8 8),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2214 43),(R (R Z5668 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2830,(R (R Z7136 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,⟨(R u88 Z1659 88),Z5015,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 Z2325 109),Z5845,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3011 43),(R Z7383 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,Z7754,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4500 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1924 109),(R Z5166 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2558 113),Z6574,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z193,Z3639,Z193,Z193⟩,⟨(R u23 Z1162 23),(R Z4748 u8 8),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2076,(R (R Z5353 u27 27) u91 91),Z2076,Z2076⟩,⟨Z2734,Z6875,Z2734,Z2734⟩⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨(R u90 Z1455 90),(R Z4887 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2235 107),(R (R Z5685 u27 27) u91 91),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z610,(R (R (R Z4144 u27 27) u78 78) u91 91),Z610,Z610⟩,⟨Z1754,Z5041,Z1754,Z1754⟩,⟨(R u109 Z2357 109),Z6016,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3078 u64 64),Z7401,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,Z7804,(R u65 Z70 65)⟩,⟨(R (R Z984 u87 87) u91 91),Z4556,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1975,(R Z5183 u78 78),Z1975,Z1975⟩,⟨Z2633,Z6676,Z2633,Z2633⟩⟩,⟨⟨Z247,Z3686,Z247,Z247⟩,⟨(R u88 Z1246 88),(R (R Z4769 u8 8) u22 22),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2092,Z5381,Z2092,Z2092⟩,⟨Z2772,Z6954,Z2772,Z2772⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨(R u93 Z1518 93),(R Z4918 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u43 Z2252 43),(R (R Z5701 u27 27) u91 91),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2946,(R Z7304 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z659 109),(R Z4188 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1782,(R Z5066 u78 78),Z1782,Z1782⟩,⟨(R (R Z2458 u16 16) u64 64),Z6120,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3119 45),Z7469,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3463,Z7838,(R u65 Z130 65)⟩,⟨Z1017,Z4592,Z1017,Z1017⟩,⟨Z2006,(R Z5220 u22 22),Z2006,Z2006⟩,⟨Z2663,(R Z6770 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z296,Z3756,Z296,Z296⟩,⟨(R u90 Z1336 90),(R (R Z4809 u8 8) u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,(R (R (R Z5453 u22 22) u27 27) u91 91),Z2155,Z2155⟩,⟨(R u23 Z2791 23),Z7028,(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨Z500,(R (R (R Z4003 u8 8) u27 27) u91 91),Z500,Z500⟩,⟨Z1582,(R Z4961 u22 22),Z1582,Z1582⟩,⟨(R u45 Z2308 45),Z5767,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2982 90),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4300,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1850,(R (R Z5095 u22 22) u78 78),Z1850,Z1850⟩,⟨(R u113 Z2508 113),(R Z6262 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3180 u64 64),(R (R Z7530 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3258 u128 128),Z7624,(R u65 Z25 65)⟩,⟨Z822,(R (R Z4488 u27 27) u91 91),Z822,Z822⟩,⟨Z1883,(R Z5153 u78 78),Z1883,Z1883⟩,⟨(R u49 Z2530 49),Z6412,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z180,Z3613,Z180,Z180⟩,⟨(R u88 Z1125 88),Z4720,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2050,Z5283,Z2050,Z2050⟩,⟨(R u49 Z2692 49),Z6813,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3817,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1358 90),(R Z4866 u8 8),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2221 43),(R (R Z5672 u27 27) u91 91),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2837 u87 87),Z7160,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z588 u16 16),Z4090,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5020,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2329,Z5861,Z2329,Z2329⟩,⟨(R u107 Z3031 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,(R (R Z7765 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z883,(R (R Z4504 u27 27) u91 91),Z883,Z883⟩,⟨Z1939,(R Z5170 u78 78),Z1939,Z1939⟩,⟨(R u49 Z2586 49),(R (R Z6598 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3656,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1166 23),(R (R Z4752 u8 8) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2080,(R (R Z5357 u27 27) u91 91),Z2080,Z2080⟩,⟨Z2746,(R (R Z6882 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R u88 Z396 88),Z3860,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1459,(R Z4900 u8 8),Z1459,Z1459⟩,⟨(R u107 Z2240 107),(R (R Z5689 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2872,Z7274,Z2872,Z2872⟩⟩,⟨⟨Z614,(R Z4160 u78 78),Z614,Z614⟩,⟨Z1769,Z5047,Z1769,Z1769⟩,⟨(R u109 Z2363 109),Z6034,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3098,Z7407,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3436,(R (R Z7816 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z989,Z4566,Z989,Z989⟩,⟨Z1983,(R Z5189 u78 78),Z1983,Z1983⟩,⟨Z2645,(R (R Z6698 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3707,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u88 (R Z1250 u87 87) 88),(R Z4782 u8 8),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2096,Z5389,Z2096,Z2096⟩,⟨Z2776,Z6994,Z2776,Z2776⟩⟩,⟨⟨Z470,Z3882,Z470,Z470⟩,⟨(R u93 (R u90 Z1546 90) 93),(R (R Z4925 u27 27) u91 91),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u107 Z2272 107),(R (R Z5705 u27 27) u91 91),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2957,(R Z7315 u16 16),Z2957,Z2957⟩⟩,⟨⟨Z677,(R (R Z4206 u27 27) u91 91),Z677,Z677⟩,⟨(R u43 Z1802 43),(R Z5072 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2479,Z6160,Z2479,Z2479⟩,⟨(R u109 Z3139 109),(R (R Z7478 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z155,Z3488,(R (R Z7845 u64 64) u128 128),Z155⟩,⟨Z1024,Z4616,Z1024,Z1024⟩,⟨Z2018,(R (R Z5251 u27 27) u91 91),Z2018,Z2018⟩,⟨Z2668,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z300,Z3761,Z300,Z300⟩,⟨(R u90 Z1341 90),(R (R (R Z4839 u8 8) u27 27) u91 91),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2178,(R Z5490 u22 22),Z2178,Z2178⟩,⟨Z2801,(R (R Z7035 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z512,(R Z4016 u8 8),Z512,Z512⟩,⟨Z1608,(R (R Z4993 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u45 Z2312 45),Z5772,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2986,(R Z7366 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z758,(R Z4342 u22 22),Z758,Z758⟩,⟨Z1859,(R (R Z5101 u22 22) u78 78),Z1859,Z1859⟩,⟨(R u113 Z2512 113),(R Z6284 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3205 u128 128),Z7542,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3263,(R (R Z7704 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z826 u78 78),(R (R Z4492 u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1887,(R Z5157 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2550 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z185,Z3617,Z185,Z185⟩,⟨(R u88 Z1134 88),(R Z4734 u8 8),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2055,Z5306,Z2055,Z2055⟩,⟨(R u113 Z2713 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3827,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1431,(R Z4871 u8 8),Z1431,Z1431⟩,⟨(R u43 Z2225 43),(R (R Z5676 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2841,(R (R Z7169 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z592,Z4114,Z592,Z592⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5027,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2333 45),Z5872,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3047 u91 91),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7776,(R u65 Z62 65)⟩,⟨(R u90 Z920 90),(R (R Z4508 u27 27) u91 91),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1955,(R Z5174 u78 78),Z1955,Z1955⟩,⟨(R u113 Z2604 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1238 88),(R (R Z4759 u8 8) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2084,(R (R Z5361 u27 27) u91 91),Z2084,Z2084⟩,⟨(R Z2757 u22 22),(R Z6923 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z401,Z3864,Z401,Z401⟩,⟨(R u93 Z1507 93),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2244 43),(R (R Z5693 u27 27) u91 91),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u88 Z2879 88),(R (R Z7286 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z618,(R Z4170 u78 78),Z618,Z618⟩,⟨Z1773,Z5053,Z1773,Z1773⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6074,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3102,Z7444,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,(R (R Z7822 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z997,Z4574,Z997,Z997⟩,⟨Z1988,Z5198,Z1988,Z1988⟩,⟨Z2649,(R (R Z6712 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z277,Z3713,Z277,Z277⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z4791 u8 8),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨Z2100,(R (R (R Z5445 u22 22) u27 27) u91 91),Z2100,Z2100⟩,⟨Z2780,(R (R Z7015 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R Z480 u26 26),Z3886,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z4934,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u107 Z2276 107),Z5755,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2968 u26 26),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z693 u16 16),Z4218,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1827 107),(R Z5080 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2485 u128 128),Z6218,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7483,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3495,(R (R Z7851 u64 64) u128 128),(R Z164 u8 8)⟩,⟨Z1031,Z4632,Z1031,Z1031⟩,⟨Z2026,(R (R Z5255 u27 27) u91 91),Z2026,Z2026⟩,⟨Z2672,Z6784,Z2672,Z2672⟩⟩,⟨⟨(R u23 Z320 23),Z3765,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1345 90),(R (R (R Z4843 u8 8) u27 27) u91 91),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2201,(R Z5498 u22 22),Z2201,Z2201⟩,⟨(R u23 Z2806 23),(R Z7064 u16 16),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4042 u8 8),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1626,(R (R Z4997 u27 27) u91 91),Z1626,Z1626⟩,⟨(R u109 Z2316 109),Z5778,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2990 90),(R Z7373 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z773,(R Z4356 u22 22),Z773,Z773⟩,⟨Z1863,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2516 113),Z6312,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3209,Z7558,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3234 u64 64),(R (R Z7604 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z809,(R (R Z4475 u27 27) u91 91),Z809,Z809⟩,⟨Z1875,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1875,Z1875⟩,⟨(R u49 Z2523 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z173,Z3524,Z173,Z173⟩,⟨Z1042,Z4680,Z1042,Z1042⟩,⟨Z2041,Z5270,Z2041,Z2041⟩,⟨Z2677,Z6793,Z2677,Z2677⟩⟩,⟨⟨Z333,Z3794,Z333,Z333⟩,⟨(R u90 Z1351 90),(R (R (R Z4848 u8 8) u27 27) u91 91),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2206,(R (R Z5665 u27 27) u91 91),Z2206,Z2206⟩,⟨Z2819,Z7101,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4074 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5012,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2322 109),Z5792,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3002 43),(R Z7380 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨Z35,Z3327,Z7748,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4497 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1898 45),(R Z5163 u78 78),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z190,Z3633,Z190,Z190⟩,⟨(R u23 Z1159 23),(R Z4744 u8 8),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2066,Z5312,Z2066,Z2066⟩,⟨(R u113 Z2725 113),Z6869,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z388,Z3842,Z388,Z388⟩,⟨(R u90 Z1452 90),(R Z4876 u8 8),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2232 107),(R (R Z5682 u27 27) u91 91),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7183 u16 16),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z602,(R (R (R Z4141 u27 27) u78 78) u91 91),Z602,Z602⟩,⟨Z1745,Z5038,Z1745,Z1745⟩,⟨(R u45 Z2338 45),Z5980,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3074 u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,(R (R Z7793 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z932,Z4553,Z932,Z932⟩,⟨Z1967,(R Z5180 u78 78),Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3682,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1243 88),(R (R Z4766 u8 8) u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2089,Z5376,Z2089,Z2089⟩,⟨Z2769,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1515 93),(R Z4915 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u43 Z2249 43),(R (R Z5698 u27 27) u91 91),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2934 113),(R Z7298 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4182 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1779,(R Z5063 u78 78),Z1779,Z1779⟩,⟨Z2435,(R Z6108 u16 16),Z2435,Z2435⟩,⟨(R u45 Z3111 45),(R (R Z7460 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,Z7834,(R u65 Z126 65)⟩,⟨Z1005,Z4586,Z1005,Z1005⟩,⟨Z1994,(R Z5216 u22 22),Z1994,Z1994⟩,⟨Z2654,(R Z6764 u16 16),Z2654,Z2654⟩⟩,⟨⟨Z292,Z3735,Z292,Z292⟩,⟨(R u93 Z1299 93),(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5450 u22 22) u27 27) u91 91),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2785,Z7024,Z2785,Z2785⟩⟩,⟨⟨Z489,(R Z3988 u8 8),Z489,Z489⟩,⟨Z1572,(R (R (R Z4954 u22 22) u27 27) u91 91),Z1572,Z1572⟩,⟨(R u45 Z2300 45),Z5763,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2976 90),(R Z7356 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z746 u16 16),Z4252,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1841,(R Z5087 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2505 49),(R Z6244 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3176,Z7522,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3250,Z7618,(R u65 Z22 65)⟩,⟨Z813,(R (R Z4481 u27 27) u91 91),Z813,Z813⟩,⟨Z1879,(R Z5150 u78 78),Z1879,Z1879⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z177,Z3560,Z177,Z177⟩,⟨(R Z1091 u87 87),Z4704,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2047,Z5275,Z2047,Z2047⟩,⟨(R u49 Z2682 49),Z6802,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z348,Z3810,Z348,Z348⟩,⟨(R u90 Z1355 90),(R Z4863 u8 8),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2216 43),(R (R Z5669 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2834,(R (R Z7144 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z579,Z4086,Z579,Z579⟩,⟨(R u88 Z1665 88),Z5016,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u109 Z2326 109),Z5854,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3016 43),(R Z7384 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z7755,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4501 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1925 109),(R Z5167 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2574,Z6586,Z2574,Z2574⟩⟩,⟨⟨Z194,Z3641,Z194,Z194⟩,⟨(R u23 Z1163 23),(R Z4749 u8 8),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2077,(R (R Z5354 u27 27) u91 91),Z2077,Z2077⟩,⟨Z2736,(R (R Z6877 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u88 Z393 88),Z3855,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1456,(R Z4896 u8 8),Z1456,Z1456⟩,⟨(R u107 Z2236 107),(R (R Z5686 u27 27) u91 91),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2867,Z7223,Z2867,Z2867⟩⟩,⟨⟨Z611,(R Z4152 u78 78),Z611,Z611⟩,⟨Z1755,Z5042,Z1755,Z1755⟩,⟨(R u109 Z2358 109),Z6020,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3087,Z7402,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,Z7805,(R u65 Z71 65)⟩,⟨(R Z985 u87 87),Z4558,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1980,(R Z5185 u78 78),Z1980,Z1980⟩,⟨Z2636,Z6680,Z2636,Z2636⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3688,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u88 Z1247 88),(R (R (R Z4772 u8 8) u27 27) u91 91),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2093,Z5382,Z2093,Z2093⟩,⟨Z2773,Z6955,Z2773,Z2773⟩⟩,⟨⟨Z460,Z3879,Z460,Z460⟩,⟨Z1519,(R Z4919 u78 78),Z1519,Z1519⟩,⟨(R u107 Z2269 107),(R (R Z5702 u27 27) u91 91),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2947,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4190,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1784,(R Z5067 u78 78),Z1784,Z1784⟩,⟨(R (R Z2459 u16 16) u64 64),Z6132,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3127 u29 29),Z7474,(R Z3127 u29 29),(R Z3127 u29 29)⟩⟩⟩,⟨⟨⟨Z139,Z3464,(R (R Z7839 u64 64) u128 128),Z139⟩,⟨(R u88 Z1020 88),Z4596,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2012,(R (R Z5248 u27 27) u91 91),Z2012,Z2012⟩,⟨Z2664,(R Z6774 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R Z297 u78 78),Z3758,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1337 90),(R (R Z4810 u8 8) u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2175,(R Z5477 u22 22),Z2175,Z2175⟩,⟨Z2795,(R (R Z7030 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u90 Z501 90),(R (R (R Z4004 u8 8) u27 27) u91 91),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u23 Z1592 23),(R Z4963 u22 22),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2309 45),Z5768,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2983,(R Z7363 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z750,(R (R (R Z4322 u22 22) u27 27) u91 91),Z750,Z750⟩,⟨Z1853,(R (R Z5096 u22 22) u78 78),Z1853,Z1853⟩,⟨(R u113 Z2509 113),(R Z6264 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3181 u64 64),Z7534,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3260 u128 128),(R (R Z7626 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z823,(R (R Z4489 u27 27) u91 91),Z823,Z823⟩,⟨Z1884,(R Z5154 u78 78),Z1884,Z1884⟩,⟨(R u49 Z2531 49),Z6420,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z181,Z3614,Z181,Z181⟩,⟨Z1127,Z4722,Z1127,Z1127⟩,⟨Z2051,Z5292,Z2051,Z2051⟩,⟨(R u49 Z2694 49),Z6839,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3818,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1359 90),(R Z4867 u8 8),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2222 43),(R (R Z5673 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2838 u87 87),(R (R Z7162 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z589,Z4092,Z589,Z589⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5023,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2330 45),Z5862,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3033 107),(R Z7388 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z7769,(R u1 Z43 1)⟩,⟨(R (R Z904 u22 22) u26 26),(R (R Z4505 u27 27) u91 91),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1943,(R Z5171 u78 78),Z1943,Z1943⟩,⟨(R u49 Z2588 49),(R (R Z6599 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3658,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1167 23),(R (R (R Z4753 u8 8) u22 22) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2081,(R (R Z5358 u27 27) u91 91),Z2081,Z2081⟩,⟨Z2748,(R (R Z6883 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z397,Z3861,Z397,Z397⟩,⟨(R Z1464 u91 91),(R Z4901 u8 8),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u107 Z2241 107),(R (R Z5690 u27 27) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u88 Z2873 88),Z7276,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z615,(R Z4162 u78 78),Z615,Z615⟩,⟨Z1770,Z5048,Z1770,Z1770⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3099 u128 128),Z7408,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,Z7818,(R u1 Z91 1)⟩,⟨Z991,Z4568,Z991,Z991⟩,⟨Z1984,(R Z5190 u78 78),Z1984,Z1984⟩,⟨Z2646,(R (R Z6700 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R Z272 u22 22),Z3708,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R (R Z4787 u8 8) u27 27) u91 91),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2097,Z5393,Z2097,Z2097⟩,⟨Z2777,Z6995,Z2777,Z2777⟩⟩,⟨⟨Z472,Z3883,Z472,Z472⟩,⟨(R u93 Z1547 93),Z4927,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u107 Z2273 107),(R (R Z5706 u27 27) u91 91),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2958,(R Z7317 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z679,(R (R Z4207 u27 27) u91 91),Z679,Z679⟩,⟨(R u107 Z1815 107),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2482 u128 128),(R (R Z6168 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7479,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z157,Z3489,(R (R Z7847 u64 64) u128 128),Z157⟩,⟨(R u88 Z1026 88),Z4620,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2020,(R (R Z5252 u27 27) u91 91),Z2020,Z2020⟩,⟨Z2669,Z6779,Z2669,Z2669⟩⟩,⟨⟨(R u23 Z314 23),Z3762,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u90 Z1342 90),(R (R (R Z4840 u8 8) u27 27) u91 91),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2195,(R Z5494 u22 22),Z2195,Z2195⟩,⟨(R u23 Z2802 23),(R (R Z7052 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4020 u8 8),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1614 93),(R (R Z4994 u27 27) u91 91),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 Z2313 109),Z5773,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2987 90),(R Z7368 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z764,(R Z4348 u22 22),Z764,Z764⟩,⟨Z1860,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1860,Z1860⟩,⟨(R u113 Z2513 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3206 u128 128),Z7552,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3317,Z7714,(R u65 Z30 65)⟩,⟨(R Z827 u78 78),(R (R Z4493 u27 27) u91 91),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1888,(R Z5158 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2551 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z186,Z3618,Z186,Z186⟩,⟨(R u88 Z1137 88),(R (R Z4736 u8 8) u22 22),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2057,Z5308,Z2057,Z2057⟩,⟨(R u113 Z2714 113),Z6851,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z384,Z3828,Z384,Z384⟩,⟨Z1432,(R Z4872 u8 8),Z1432,Z1432⟩,⟨(R u107 Z2226 107),(R (R Z5677 u27 27) u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2843,(R (R Z7171 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z593,Z4116,Z593,Z593⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5028,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2334 45),Z5956,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3052,(R Z7392 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,(R (R Z7781 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z922,(R (R Z4509 u27 27) u91 91),Z922,Z922⟩,⟨Z1956,(R Z5176 u78 78),Z1956,Z1956⟩,⟨(R u113 Z2605 113),Z6630,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1239 88),(R (R Z4760 u8 8) u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2085,(R (R Z5362 u27 27) u91 91),Z2085,Z2085⟩,⟨(R Z2759 u22 22),(R Z6924 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1509 93),(R Z4911 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2245 43),(R (R Z5694 u27 27) u91 91),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u88 Z2882 88),(R (R Z7289 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4172 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1774,Z5054,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6084,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3103 u128 128),Z7448,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,Z7827,(R u65 Z116 65)⟩,⟨Z998,Z4576,Z998,Z998⟩,⟨Z1990,Z5204,Z1990,Z1990⟩,⟨Z2650,Z6726,Z2650,Z2650⟩⟩,⟨⟨Z283,Z3715,Z283,Z283⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z4792 u8 8),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨Z2101,(R (R (R Z5446 u22 22) u27 27) u91 91),Z2101,Z2101⟩,⟨Z2781,Z7017,Z2781,Z2781⟩⟩,⟨⟨(R Z483 u26 26),(R Z3976 u8 8),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 Z1554 93),Z4935,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u107 Z2277 107),Z5757,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z2970 u26 26),(R Z7344 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z694 u16 16),Z4220,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5081 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2486 u128 128),Z6226,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7485 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z165,Z3496,(R (R Z7852 u64 64) u128 128),Z165⟩,⟨(R u88 Z1032 88),Z4636,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2028,(R (R Z5256 u27 27) u91 91),Z2028,Z2028⟩,⟨Z2673,Z6788,Z2673,Z2673⟩⟩,⟨⟨(R Z322 u8 8),Z3767,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u90 Z1346 90),(R (R (R Z4844 u8 8) u27 27) u91 91),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2202,(R Z5499 u22 22),Z2202,Z2202⟩,⟨(R u23 Z2807 23),(R Z7065 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4044 u8 8),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z4998 u27 27) u91 91),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u109 Z2317 109),Z5779,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2991 90),(R Z7374 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z774,(R Z4360 u22 22),Z774,Z774⟩,⟨Z1866,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1866,Z1866⟩,⟨(R u113 Z2517 113),Z6316,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3210 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37255 ok37255)
